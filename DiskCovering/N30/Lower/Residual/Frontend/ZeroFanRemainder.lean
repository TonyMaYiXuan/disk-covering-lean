module

public import DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
public import DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
public import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
public import DiskCovering.N30.Lower.Residual.CyclicDP.WeightedDispatch
public import DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
meta import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIsoCore
meta import DiskCovering.N30.Lower.Residual.PartitionTree.D3AlignCore
import Mathlib.Tactic.Linarith
meta import DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
meta import DiskCovering.N30.Lower.Residual.CyclicDP.WeightedDispatch

@[expose] public section

/-!
Closes the `3` remaining zero-fan obligations from `Frontend.ZeroFanAndEar`


1. **`ZeroFan151719C1Ge2Tip4 → False`** (`zeroFan151719C1Ge2Tip4_closed`):
   - Proves `pureShell_card_le_two_of_shellCount_eq_nine_of_conn` directly from
     `Frontend.CornerTopoRouting.ob3_pureShell_card_ge_of_conn`.
   - Closes all `9/9` tuples unconditionally (`0` extra hypotheses, `0` K4 certs).

2. **`ZeroFan18C1Ge2Tip4 → False`** (`zeroFan18C1Ge2Tip4_closed`):
   - Closes all `9/9` tuples unconditionally (`0` extra hypotheses, `0` K4 certs).

3. **`ZeroFanFd194ExclCase → False`** (`zeroFanFd194ExclCase_closed`):
   - Specializes directly to `B = 17, K = 10, Kp = 9, d = 3, f = 1, e1 = 1, e2 = 0,
     a = 0, c2 = 0, c1 = 1, gCore ≤ 3, gTip = 0, excl = [[0, 2, 3, 4], [0, 3, 3, 3]]`
     and routes into `cyclicDPAllPayloads[7]` (`g4_b17_e1_c1_f1_psi0`).
   - Uses `centralFaces_card_part` + `dss_chord_step` to force `|sssFaces D| = 1`,
     yields the unique `SSS` ear face `{sPrev, s, sNext}`, forces `s = cd.sCut` via
     a `3`-face star contradiction (`siteDegree ≥ 4`), builds `D3CleanCoreAlign` on
     `D` or `reflectCover D` via `PartitionTree.D3Align.d3CleanCoreAlign_of_base`, calls
     `PartitionTree.D3Align.d3ExcisedGeomAlign_of_core`, and closes via
     `CyclicDP.WeightedDispatch.cyclicDP_excisedEar_e1EdgeIdx_closed`.

Exports `zeroFanTopo151719Route_closed` and `zeroFanTopo18Route_closed` with all `3`
residual obligations completely eliminated.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.ZeroFanRemainder

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation (directed_edge_unique)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (SimpleCycle finRotate_val outgoing incoming)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (residual_graph_conservation)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree deepDegree shellNeighborDegree fanDegree
   deepShellSites pureShellSites singlePocketSites singlePocketCount
   doublePocketCount singleEarCount quadCapCount attachedLeafCount
   oooBoundaryEdges shellBoundaryEdges boundaryEdgeFace boundaryEdgeFace_val
   boundaryEdgeApex boundaryPrev isRawOOOEars
   disjoint_shell_deep disjoint_boundary_shell
   ShellSites_subset_interior DeepSites_subset_interior ShellSites_card DeepSites_card
   shell_union_deep_eq_interior site_trichotomy)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval DomainBox extractDomainPoint gReqByB fMaxPlanarNonOuterplanar
   maxCoreFanDegree maxTipFanDegree dddFaceCount
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (ddsFaces dssFaces dddFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (opCoreCatalog canonAutVec K4OuterplanarCoreMatch classify_outerplanar_deep_core
   coreTupleOfEuler cmpNatArr)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (deepVoronoiEdges deepDssCount deep_dss_run_n2_n3_on_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected DeepRingStarData deepRingEdges deepRingEdges_mem_iff deep_euler_of_connected
   extractDeepCoreRing)
open DiskCovering.N30.Lower.Residual.OneDeep.Realization (deepShellSites_union_pureShellSites)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (shellRing shellRing_inj shellRing_surj dihedralShellIdx
   centralFaces centralFaces_card_eq centralPatch_size_eq_shellCount
   ssoFaces outsideFace_directedEdges supIdx ownerStep_val ownerStep_add)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction (extractSingleEarCutData)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (singleEar_outer_fan_structure)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectFaceEquiv reflectCover_B reflectCover_shellCount
   reflectCover_deepCount reflectCover_residualTarget reflectCover_attachedLeafCount
   reflectCover_singleEarCount reflectCover_quadCapCount
   reflectCover_singlePocketCount reflectCover_doublePocketCount
   reflectCover_directedEdge_swap reflectCover_DeepSites reflectCover_ShellSites
   reflectCover_neighbors reflectCover_fanDegree)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (Skel301 K301FullCert decodeK301FullCert mkSkelMeta301)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralRing)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction (dpShift)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring (singleEar_oooBoundaryEdges_eq_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (earFu0)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (dddFaceCount_le_fMaxPlanarNonOuterplanar unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (m30_deepCount_le_23_sub_B doublePocketCount_le_one_of_m30 attachedLeafCount_le_one_of_m30
   b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover
   TopoB151719K4Route TopoB18K4Route)
open DiskCovering.N30.Lower.Residual.Frontend.Dispatch (ZeroFanEarChordCase)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (K4A0ParamsAt decodeFdBundlePair k4BunPayloads k4PotPayloads k4HintPayload k4BundleLoc
   actualK4FlowShardVerified actualK4AllShardGuards)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (mkK4RouteBoxG)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (FdSliceRouteEntry checkFdSliceRouteReal fdSliceRouteReal_sound)
open DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar
  (K4ShardOnlineParityHyp K4A0BundleOkHyp K4A1SliceClosedHyp
   checkFdSliceRouteStrict checkFdSliceRouteStrict_to_real mkK4RouteBoxG_e1
   maxTipFanDegree_eq_zero_of_zeroFan_c1_one
   coreTupleListOfEulerD3 ZeroFanFd194ExclCase ZeroFan151719C1Ge2Tip4 ZeroFan18C1Ge2Tip4
   zeroFan151719Table zeroFan151719Table_ok fd194ZeroFanBox fd194_zeroFan_verified_ok
   zeroFan18Table zeroFan18Table_ok zeroFan18Table_all_a0_ok)
open DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
  (shellCount_eq_seven_impossible_of_conn pureShell_eq_empty_of_shellCount_eq_eight_of_conn
   deepCoreRing_R_add_pureShell_card ob3_pureShell_card_ge_of_conn hB19Tip4_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch (cyclicDPAllPayloads)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract (sssFaces)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
  (C30 dirE cPatch cRing cBOf checkSkel301D3WF Skel301D3Props skel301D3Props_of_wf
   D3CleanCoreAlign D3ExcisedGeomAlign add_mod_sub_cancel mod_add_sub_eq
   boundaryPrev_eq_ownerPrev cRing_shell cRing_inj checkSkel301D3WF_of_mem_cyclicDP)
open DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
  (D3BaseCycle extractD3BaseCycle dirE_of_val_and_edge dirE_either_of_val
   dirE_owners reflectCover_dirE_symm reflectCover_d3_invariants centralFaces_card_part
   not_adj_bnd_deep' d3_f1_step_len_le_one sideF1Sig D3CoreSig d3Perm3 d3Perm3_lt
   d3RevSig d3RotSig d3RotSig_getD d3PermEq off_inj_mod cRing_eq_shellRing_shift
   reflectCover_shellRing_rev dss_chord_step d3CleanCoreAlign_of_base
   d3ExcisedGeomAlign_of_core)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar (exclTuplesOf)
open DiskCovering.N30.Lower.Residual.CyclicDP.WeightedDispatch
  (cyclicDP_excisedEar_e1EdgeIdx_closed)

open scoped BigOperators Classical

private lemma reflectCover_adj_iff (D : C30) (a b : Fin D.m) :
    VoronoiAdjacent (reflectCover D).center a b ↔ VoronoiAdjacent D.center a b := by
  have hN : b ∈ neighbors (reflectCover D).center a ↔ b ∈ neighbors D.center a := by
    rw [reflectCover_neighbors D a]
  exact ⟨fun h => (mem_neighbors.mp (hN.mp (mem_neighbors.mpr h))),
         fun h => (mem_neighbors.mp (hN.mpr (mem_neighbors.mpr h)))⟩

private lemma reflectCover_maxCore_maxTip (D : C30) (hR : D.rho < DiskCovering.N30.Root.upperRadius) :
    maxCoreFanDegree (reflectCover D) = maxCoreFanDegree D ∧
    maxTipFanDegree (reflectCover D) = maxTipFanDegree D := by
  have hSP : singlePocketSites (reflectCover D) = singlePocketSites D := by
    ext s; simp only [singlePocketSites, pureShellSites, Finset.mem_filter,
      reflectCover_ShellSites, reflectCover_DeepSites, reflectCover_adj_iff D]
  constructor
  · unfold maxCoreFanDegree
    rw [reflectCover_ShellSites, hSP]
    exact Finset.sup_congr rfl fun s _ => reflectCover_fanDegree D hR s
  · unfold maxTipFanDegree
    rw [hSP]
    exact Finset.sup_congr rfl fun s _ => reflectCover_fanDegree D hR s

/-! ## Section 1: Unconditional `OB3` Closure of `ZeroFan151719C1Ge2Tip4` & `ZeroFan18C1Ge2Tip4` -/

/-- **Universal `OB3` Bound at `shellCount D = 9`**:
`R + |pureShell| = 9`, `5 ≤ R`, `R = 5 → 5 ≤ |pureShell|`, `R = 6 → 4 ≤ |pureShell|`,
`R = 7 → 2 ≤ |pureShell|` force `(pureShellSites D).card ≤ 2` unconditionally
(for ALL `m ∈ {29, 30}`, `B`, `d`, `e1`, `e2`, `a`, `c1`, `c2`, `gTip`). -/
theorem pureShell_card_le_two_of_shellCount_eq_nine_of_conn
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) (hK9 : shellCount D = 9) :
    (pureShellSites D).card ≤ 2 := by
  let CR := extractDeepCoreRing D hT hConn
  have hsum := deepCoreRing_R_add_pureShell_card D CR
  have hOB := ob3_pureShell_card_ge_of_conn D hT hConn CR
  by_cases h5 : CR.R = 5
  · have := hOB.2.1 h5; omega
  · by_cases h6 : CR.R = 6
    · have := hOB.2.2.1 h6; omega
    · by_cases h7 : CR.R = 7
      · omega
      · have := hOB.1; omega

/-- **`ZeroFan151719C1Ge2Tip4` CLOSED (unconditional, `0` extra hypotheses, `0` K4 certs!)**. -/
theorem zeroFan151719C1Ge2Tip4_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hC : ZeroFan151719C1Ge2Tip4 D) : False := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  obtain ⟨_, _, hc1, _, hBr⟩ := hC
  rcases hBr with ⟨hB17, ha0, hc2, hd4 | hd5 | hd6⟩ |
                  ⟨hB17, _, _, hd5 | hd6⟩ |
                  ⟨hB17, _, _, hd5 | hd6⟩ |
                  ⟨hB19, _, _, hd3 | hd4⟩
  · have hp := pureShell_card_le_two_of_shellCount_eq_nine_of_conn D hT hConn (by omega)
    have hcons := pureShell_pocket_conservation_of_cover D hT hm30
    omega
  · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
  · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)
  · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
  · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)
  · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
  · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)
  · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
  · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)

/-- **`ZeroFan18C1Ge2Tip4` CLOSED (unconditional, `0` extra hypotheses, `0` K4 certs!)**. -/
theorem zeroFan18C1Ge2Tip4_closed
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hC : ZeroFan18C1Ge2Tip4 D) : False := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  obtain ⟨hB18, _, ha0, _, hc1Ge2, _, _, hBr⟩ := hC
  rcases hBr with ⟨_, hd4 | hd5⟩ | ⟨hc2, hd3 | hd4⟩ | ⟨_, hd5, _⟩
  · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
  · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)
  · have hp := pureShell_card_le_two_of_shellCount_eq_nine_of_conn D hT hConn (by omega)
    have hcons := pureShell_pocket_conservation_of_cover D hT hm30
    omega
  · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
  · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)

/-! ## Section 2: Closure of `ZeroFanFd194ExclCase` via `cyclicDPAllPayloads[7]` (`md[79]`) -/

private def earsMatch1 (Kp : Nat) (mir : Bool) (sh : Nat) (rep : Nat) (skEars : List Nat) : Bool :=
  let r := if mir then (Kp + Kp - 2 - rep) % Kp else rep
  skEars == [(r + sh) % Kp]

private def d3CoreOfSkel' (sk : Skel301) : D3CoreSig :=
  (List.range sk.Kp).map fun u =>
    let fi := sk.i2f.getD u 0
    (sk.dssDeep.getD u 0, (sk.sddEdgeNbrs.getD fi #[]).map fun (a, b, _, _, _) => (a, b))

private def checkSkelMatchesF1Ear1 (sk : Skel301) (modeId : Nat)
    (sig : D3CoreSig) (rep : Nat) : Bool :=
  let Kp := sig.length
  let skEars := sk.ears.toList.map (·.1)
  let c := d3CoreOfSkel' sk
  (modeId == 1 || modeId == 3) && sk.d == 3 && sk.Kp == Kp && sk.K == Kp + 1 &&
  sk.ears.size == 1 && sk.dddEdgeNbrs.size == 1 &&
  (List.range Kp).any fun sh =>
    (earsMatch1 Kp false sh rep skEars &&
      [0, 1, 2].any (fun pk => d3PermEq (d3Perm3 pk) sig (d3RotSig c sh))) ||
    (earsMatch1 Kp true sh rep skEars &&
      [3, 4, 5].any (fun pk => d3PermEq (d3Perm3 pk) (d3RevSig sig) (d3RotSig c sh)))

private def zeroFan194CoreSigs : List D3CoreSig :=
  [sideF1Sig 0 1 2 ++ sideF1Sig 1 2 3 ++ sideF1Sig 2 0 4,
   sideF1Sig 0 1 2 ++ sideF1Sig 1 2 4 ++ sideF1Sig 2 0 3,
   sideF1Sig 0 1 3 ++ sideF1Sig 1 2 3 ++ sideF1Sig 2 0 3]

private def checkShard7CoversZeroFan194 : Bool :=
  match cyclicDPAllPayloads[7]?.bind Payload.decode |>.bind decodeK301FullCert with
  | none => false
  | some c =>
    c.B == 17 && c.e1Flag == 1 && c.c2Flag == 0 && c.psiMode == 0 && c.noOrd00 == 0 &&
    c.gmc == 4 && c.gmt == 3 && c.gBounds.isEmpty &&
    zeroFan194CoreSigs.all fun sig =>
      (List.range 9).all fun rep =>
        c.skels.toList.any fun sk => checkSkelMatchesF1Ear1 sk c.modeId sig rep

private theorem shard7_covers_zeroFan194_ok : checkShard7CoversZeroFan194 = true := by
  native_decide

private def p3Equiv (pk : Nat) : Fin 3 ≃ Fin 3 :=
  match pk with
  | 0 => Equiv.refl _
  | 1 => ⟨fun x => match x with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩,
          fun x => match x with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩,
          by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
  | 2 => ⟨fun x => match x with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩,
          fun x => match x with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩,
          by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
  | 3 => ⟨fun x => match x with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩,
          fun x => match x with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨0, by decide⟩,
          by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
  | 4 => ⟨fun x => match x with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩,
          fun x => match x with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩,
          by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
  | _ => ⟨fun x => match x with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩,
          fun x => match x with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩,
          by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩

private lemma p3Equiv_val {pk k : Nat} (hpk : pk < 6) (hk : k < 3) :
    (p3Equiv pk ⟨k, hk⟩).val = d3Perm3 pk k := by
  interval_cases pk <;> interval_cases k <;> rfl

private lemma d3_coreTuple_f1_perm_of_excl194
    (D : C30) (hd3 : deepCount D = 3) (hF1 : (dddFaces D).card = 1)
    {z0 z1 z2 : Fin D.m} (hz01 : z0 ≠ z1) (hz12 : z1 ≠ z2) (hz20 : z2 ≠ z0)
    (hz0D : z0 ∈ DeepSites D) (hz1D : z1 ∈ DeepSites D) (hz2D : z2 ∈ DeepSites D)
    {a1 a2 a3 : Nat}
    (hD1 : siteDegree D z1 = a1 + 3) (hD2 : siteDegree D z2 = a2 + 3)
    (hD0 : siteDegree D z0 = a3 + 3)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card)
    (hIn : coreTupleListOfEulerD3 D hd3 hEuler ∈ exclTuplesOf 194) :
    [a1, a2, a3].Perm [2, 3, 4] ∨ [a1, a2, a3].Perm [3, 3, 3] := by
  have hExEq : exclTuplesOf 194 = [[0, 2, 3, 4], [0, 3, 3, 3]] := by decide +kernel
  rw [hExEq] at hIn
  let M : K4OuterplanarCoreMatch D :=
    Classical.choice (classify_outerplanar_deep_core D (Or.inr (Or.inl hd3)) hEuler).1
  have hG0 : M.gIdx = 0 := by
    have hDdd := M.ddd_card_eq; rw [hF1] at hDdd
    have hLt : M.gIdx < 2 := by
      have hm := M.hgIdx; rw [hd3] at hm
      exact hm.trans_eq (by decide : (opCoreCatalog 3).size = 2)
    rcases (show M.gIdx = 0 ∨ M.gIdx = 1 by omega) with h0 | h1
    · exact h0
    · exfalso
      have hAux : ∀ (n : Nat) (_hn : n = 3) (idx : Nat) (_hI : idx = 1)
          (hL : idx < (opCoreCatalog n).size),
          ((opCoreCatalog n)[idx]'hL).ddd.size = 0 := by
        rintro _ rfl _ rfl _; rfl
      rw [hAux _ hd3 _ h1 M.hgIdx] at hDdd; omega
  let g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  have hGeq : g = (opCoreCatalog 3)[0]'(by decide) := by
    have hAux : ∀ (n : Nat) (_hn : n = 3) (idx : Nat) (_hI : idx = 0)
        (hL : idx < (opCoreCatalog n).size),
        (opCoreCatalog n)[idx]'hL = (opCoreCatalog 3)[0]'(by decide) := by
      rintro _ rfl _ rfl _; rfl
    exact hAux _ hd3 _ hG0 M.hgIdx
  let tVec : Array Nat := Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val
  have hSz3 : tVec.size = 3 := by simp [tVec, hd3]
  have hDegB (j : Fin (deepCount D)) : tVec.getD j.val 0 = siteDegree D (M.verts j).val - 3 := by
    have hS := (deep_dss_run_n2_n3_on_cover D (M.verts j).property).2.2.1
    rw [M.branch_eq j, M.dddCount_eq j] at hS
    have hB : g.bVec.getD j.val 0 = 1 := by
      have hj : j.val < 3 := hd3 ▸ j.isLt; rw [hGeq]; interval_cases j.val <;> decide
    have hJ : g.jVec.getD j.val 0 = 1 := by
      have hj : j.val < 3 := hd3 ▸ j.isLt; rw [hGeq]; interval_cases j.val <;> decide
    change siteDegree D (M.verts j).val =
      deepDssCount D (M.verts j).val + 2 * g.bVec.getD j.val 0 + g.jVec.getD j.val 0 at hS
    have htJ : tVec.getD j.val 0 = deepDssCount D (M.verts j).val := by
      simp [tVec, Array.getD, j.isLt]
    rw [← htJ, hB, hJ] at hS; omega
  have hAutMem : canonAutVec g.auts tVec = tVec ∨
      ∃ p ∈ g.auts.toList, canonAutVec g.auts tVec =
        Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0 := by
    unfold canonAutVec
    have hFold : ∀ (xs : List (Array Nat)) (init : Array Nat),
        (init = tVec ∨ ∃ p ∈ g.auts.toList, init =
          Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0) →
        (∀ p ∈ xs, p ∈ g.auts.toList) →
        xs.foldl (fun best p =>
          let pv := Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0
          if cmpNatArr pv best == .lt then pv else best) init = tVec ∨
        ∃ p ∈ g.auts.toList,
          xs.foldl (fun best p =>
            let pv := Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0
            if cmpNatArr pv best == .lt then pv else best) init =
          Array.ofFn fun i : Fin tVec.size => tVec.getD (p.getD i.val 0) 0 := by
      intro xs; induction xs with
      | nil => intro init hI _; exact hI
      | cons hd tl ih =>
        intro init hI hSub
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun p hp => hSub p (List.mem_cons_of_mem _ hp))
        by_cases hc : (cmpNatArr (Array.ofFn fun i : Fin tVec.size => tVec.getD (hd.getD i.val 0) 0) init == .lt) = true
        · simp only [hc, ↓reduceIte]; exact Or.inr ⟨hd, hSub hd List.mem_cons_self, rfl⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hI
    rw [← Array.foldl_toList]
    exact hFold g.auts.toList tVec (Or.inl rfl) (fun _ h => h)
  have hCT : coreTupleListOfEulerD3 D hd3 hEuler = 0 :: (canonAutVec g.auts tVec).toList := by
    unfold coreTupleListOfEulerD3 coreTupleOfEuler
    change M.gIdx :: (canonAutVec g.auts tVec).toList = _
    rw [hG0]
  rw [hCT] at hIn
  have hTL : tVec.toList = [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0] := by
    apply List.ext_getElem (by simp [hSz3])
    intro i hi _; have hi3 : i < 3 := by simpa [hSz3] using hi
    simp only [Array.getElem_toList, Array.getD_eq_getD_getElem?]
    interval_cases i <;> simp [Array.getElem?_eq_getElem (by omega : _ < tVec.size)]
  have hCanonPerm : (canonAutVec g.auts tVec).toList.Perm tVec.toList := by
    rcases hAutMem with hId | ⟨p, hp, hEq⟩
    · rw [hId]
    · rw [hGeq] at hp
      have hpCases : p = #[0, 1, 2] ∨ p = #[0, 2, 1] ∨ p = #[1, 0, 2] ∨
          p = #[1, 2, 0] ∨ p = #[2, 0, 1] ∨ p = #[2, 1, 0] := by
        simpa [opCoreCatalog] using hp
      rw [hEq, hTL]
      rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hSz3, Array.toList_ofFn, List.ofFn_succ, Fin.isValue, List.ofFn_zero,
          Fin.val_cast, Fin.val_zero, Fin.val_succ]
      · simp
      · change [tVec.getD 0 0, tVec.getD 2 0, tVec.getD 1 0].Perm [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0]
        exact List.Perm.cons _ (List.Perm.swap _ _ _)
      · change [tVec.getD 1 0, tVec.getD 0 0, tVec.getD 2 0].Perm [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0]
        exact List.Perm.swap _ _ _
      · change [tVec.getD 1 0, tVec.getD 2 0, tVec.getD 0 0].Perm [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0]
        exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      · change [tVec.getD 2 0, tVec.getD 0 0, tVec.getD 1 0].Perm [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      · change [tVec.getD 2 0, tVec.getD 1 0, tVec.getD 0 0].Perm [tVec.getD 0 0, tVec.getD 1 0, tVec.getD 2 0]
        exact ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans
          (List.Perm.swap _ _ _)
  have hVecPerm : tVec.toList.Perm [a1, a2, a3] := by
    let zOf : Fin 3 → {v : Fin D.m // v ∈ DeepSites D} := fun k =>
      match k with
      | ⟨0, _⟩ => ⟨z1, hz1D⟩
      | ⟨1, _⟩ => ⟨z2, hz2D⟩
      | ⟨2, _⟩ => ⟨z0, hz0D⟩
    have hzOfInj : Function.Injective zOf := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [zOf] at hij ⊢
      · exact (hz12 hij).elim
      · exact (hz01 hij.symm).elim
      · exact (hz12 hij.symm).elim
      · exact (hz20 hij).elim
      · exact (hz01 hij).elim
      · exact (hz20 hij.symm).elim
    let fMap : Fin 3 → Fin 3 := fun k =>
      ⟨(M.verts.symm (zOf k)).val, hd3 ▸ (M.verts.symm (zOf k)).isLt⟩
    have hfInj : Function.Injective fMap := fun i j hij =>
      hzOfInj (M.verts.symm.injective (Fin.ext (congrArg (fun x : Fin 3 => x.val) hij)))
    have hfPerm : [fMap 0, fMap 1, fMap 2].Perm [0, 1, 2] := by
      have hNd : ([fMap 0, fMap 1, fMap 2] : List (Fin 3)).Nodup := by
        refine List.Pairwise.cons (fun x hx => ?_)
          (List.Pairwise.cons (fun x hx => ?_) (List.pairwise_singleton _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hfInj.ne (by decide : (0 : Fin 3) ≠ 1)
          · exact hfInj.ne (by decide : (0 : Fin 3) ≠ 2)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact hfInj.ne (by decide : (1 : Fin 3) ≠ 2)
      refine (List.perm_ext_iff_of_nodup hNd (by decide)).mpr fun x => ?_
      have hSub : ({fMap 0, fMap 1, fMap 2} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hfInj.ne (by decide : (0 : Fin 3) ≠ 1), hfInj.ne (by decide : (0 : Fin 3) ≠ 2)⟩),
              Finset.card_pair (hfInj.ne (by decide : (1 : Fin 3) ≠ 2))]; decide)
      have hx : x ∈ ({fMap 0, fMap 1, fMap 2} : Finset (Fin 3)) := hSub ▸ Finset.mem_univ x
      constructor
      · intro _; fin_cases x <;> decide
      · intro _; simpa using hx
    have hMapEq : [fMap 0, fMap 1, fMap 2].map (fun i : Fin 3 => tVec.getD i.val 0) = [a1, a2, a3] := by
      have hVal (k : Fin 3) : tVec.getD (fMap k).val 0 = [a1, a2, a3][k.val]'k.isLt := by
        have hD := hDegB (M.verts.symm (zOf k))
        rw [congrArg Subtype.val (M.verts.apply_symm_apply (zOf k))] at hD
        change tVec.getD (M.verts.symm (zOf k)).val 0 = _ at hD ⊢
        rw [hD]; fin_cases k <;> simp [zOf, hD1, hD2, hD0]
      simp only [List.map_cons, List.map_nil]
      exact congrArg₂ List.cons (hVal 0) (congrArg₂ List.cons (hVal 1) (congrArg₂ List.cons (hVal 2) rfl))
    have hOrig : [0, 1, 2].map (fun i : Fin 3 => tVec.getD i.val 0) = tVec.toList := by
      apply List.ext_getElem (by simp [hSz3])
      intro i hi _; have hi3 : i < 3 := by simpa [hSz3] using hi
      simp only [List.map_cons, List.map_nil, Array.getElem_toList, Array.getD_eq_getD_getElem?]
      interval_cases i <;> simp [Array.getElem?_eq_getElem (by omega : _ < tVec.size)]
    exact (hOrig ▸ (hfPerm.map (fun i : Fin 3 => tVec.getD i.val 0)).symm).trans (by rw [hMapEq])
  have hTotal : [a1, a2, a3].Perm (canonAutVec g.auts tVec).toList :=
    hVecPerm.symm.trans hCanonPerm.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, true_and] at hIn
  rcases hIn with h | h <;> rw [h] at hTotal
  · exact Or.inl hTotal
  · exact Or.inr hTotal

private lemma reflectCover_dirE_tri (D : C30) (f : D.Face) {a b c : Fin D.m}
    (h : dirE f = {(a, b), (b, c), (c, a)}) :
    dirE (reflectFaceEquiv D f) = {(b, a), (a, c), (c, b)} := by
  ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    have hr := reflectCover_dirE_symm he
    rw [show (reflectFaceEquiv D).symm (reflectFaceEquiv D f) = f from
      (reflectFaceEquiv D).symm_apply_apply f, h] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h1 | h1 | h1
    · exact Or.inl (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1))
    · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)))
    · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)))
  · rintro (rfl | rfl | rfl) <;>
      exact reflectCover_directedEdge_swap D f (show _ ∈ dirE f by rw [h]; simp)

private lemma reflect_star_data (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (s : Fin D.m) (st0 : DeepRingStarData D s) :
    let D' := reflectCover D
    ∃ st : DeepRingStarData D' s,
      st.sNext = st0.sPrev ∧ st.sPrev = st0.sNext ∧ st.vR = st0.vL ∧ st.vL = st0.vR ∧
      st.fOut = reflectFaceEquiv D st0.fIn ∧ st.fIn = reflectFaceEquiv D st0.fOut ∧
      st.ddsF = st0.ddsF.reverse.map (reflectFaceEquiv D) ∧ st.ddsV = st0.ddsV.reverse := by
  intro D'
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hConn' := deepGraphConnected_of_m30 D' (reflectCover_residualTarget D hT) hm30
  have hRevEdgeMem (a b : Fin D.m) (h : (a, b) ∈ deepRingEdges D) : (b, a) ∈ deepRingEdges D' := by
    obtain ⟨f, hfDss, h1, h2, hD⟩ := (deepRingEdges_mem_iff D hConn _ _).mp h
    exact (deepRingEdges_mem_iff D' hConn' _ _).mpr ⟨reflectFaceEquiv D f,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        show ((reflectFaceEquiv D f).val ∩ DeepSites D').card = 1
        dsimp only [D']; rw [reflectCover_DeepSites]; exact (Finset.mem_filter.mp hfDss).2⟩,
      by dsimp only [D']; rwa [reflectCover_DeepSites],
      by dsimp only [D']; rwa [reflectCover_DeepSites],
      reflectCover_directedEdge_swap D f hD⟩
  have hRevEdgeMemSymm (a b : Fin D.m) (h : (a, b) ∈ deepRingEdges D') : (b, a) ∈ deepRingEdges D := by
    obtain ⟨f, hfDss, h1, h2, hD⟩ := (deepRingEdges_mem_iff D' hConn' _ _).mp h
    exact (deepRingEdges_mem_iff D hConn _ _).mpr ⟨(reflectFaceEquiv D).symm f,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hfDss).2; dsimp only [D'] at this; rwa [reflectCover_DeepSites] at this⟩,
      by dsimp only [D'] at h2; rwa [reflectCover_DeepSites] at h2,
      by dsimp only [D'] at h1; rwa [reflectCover_DeepSites] at h1,
      reflectCover_dirE_symm hD⟩
  refine ⟨{
    sPrev := st0.sNext
    sNext := st0.sPrev
    vL := st0.vR
    vR := st0.vL
    fIn := reflectFaceEquiv D st0.fOut
    fOut := reflectFaceEquiv D st0.fIn
    ddsF := st0.ddsF.reverse.map (reflectFaceEquiv D)
    ddsV := st0.ddsV.reverse
    hLen := by simp [st0.hLen]
    ddsLen_eq := by
      rw [List.length_map, List.length_reverse, st0.ddsLen_eq]
      dsimp only [D']; unfold deepDegree
      rw [reflectCover_neighbors, reflectCover_DeepSites]
    vL_mem := by dsimp only [D']; rw [reflectCover_DeepSites]; exact st0.vR_mem
    vR_mem := by dsimp only [D']; rw [reflectCover_DeepSites]; exact st0.vL_mem
    fIn_dss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      show ((reflectFaceEquiv D st0.fOut).val ∩ DeepSites D').card = 1
      dsimp only [D']; rw [reflectCover_DeepSites]; exact (Finset.mem_filter.mp st0.fOut_dss).2⟩
    fOut_dss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      show ((reflectFaceEquiv D st0.fIn).val ∩ DeepSites D').card = 1
      dsimp only [D']; rw [reflectCover_DeepSites]; exact (Finset.mem_filter.mp st0.fIn_dss).2⟩
    fIn_val := by change st0.fOut.val = _; rw [st0.fOut_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    fOut_val := by change st0.fIn.val = _; rw [st0.fIn_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    fIn_dir := reflectCover_directedEdge_swap D st0.fOut st0.fOut_dir
    fOut_dir := reflectCover_directedEdge_swap D st0.fIn st0.fIn_dir
    out_eq := by
      ext e; simp only [outgoing, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hE, h1⟩
        have hm : (e.2, e.1) ∈ incoming (deepRingEdges D) s :=
          Finset.mem_filter.mpr ⟨hRevEdgeMemSymm _ _ hE, h1⟩
        rw [st0.in_eq, Finset.mem_singleton] at hm
        exact Prod.ext h1 (congrArg Prod.fst hm)
      · rintro rfl
        have hOrig : (st0.sPrev, s) ∈ deepRingEdges D := by
          have : (st0.sPrev, s) ∈ incoming (deepRingEdges D) s := by
            rw [st0.in_eq]; exact Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp this).1
        exact ⟨hRevEdgeMem _ _ hOrig, rfl⟩
    in_eq := by
      ext e; simp only [incoming, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hE, h2⟩
        have hm : (e.2, e.1) ∈ outgoing (deepRingEdges D) s :=
          Finset.mem_filter.mpr ⟨hRevEdgeMemSymm _ _ hE, h2⟩
        rw [st0.out_eq, Finset.mem_singleton] at hm
        exact Prod.ext (congrArg Prod.snd hm) h2
      · rintro rfl
        have hOrig : (s, st0.sNext) ∈ deepRingEdges D := by
          have : (s, st0.sNext) ∈ outgoing (deepRingEdges D) s := by
            rw [st0.out_eq]; exact Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp this).1
        exact ⟨hRevEdgeMem _ _ hOrig, rfl⟩
    ddsV_mem := fun v hv => by dsimp only [D']; rw [reflectCover_DeepSites]; exact st0.ddsV_mem v (List.mem_reverse.mp hv)
    ddsV_head := by rw [List.head?_reverse]; exact st0.ddsV_last
    ddsV_last := by rw [List.getLast?_reverse]; exact st0.ddsV_head
    ddsF_nodup := List.Nodup.map (reflectFaceEquiv D).injective (List.nodup_reverse.mpr st0.ddsF_nodup)
    ddsF_iff := fun f => by
      simp only [List.mem_map, List.mem_reverse]
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨hvg, hgD⟩ := Finset.mem_inter.mp ((st0.ddsF_iff g).mp hg)
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · change reflectFaceEquiv D g ∈
            (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces D').filter (fun x => s ∈ x.val)
          change g ∈
            (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces D).filter (fun x => s ∈ x.val) at hvg
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvg).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hgD).2
            change ((reflectFaceEquiv D g).val ∩ DeepSites D').card = 2
            dsimp only [D']; rw [reflectCover_DeepSites]; exact this⟩
      · intro hf
        obtain ⟨hvf, hfD⟩ := Finset.mem_inter.mp hf
        refine ⟨(reflectFaceEquiv D).symm f, (st0.ddsF_iff _).mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩),
          (reflectFaceEquiv D).apply_symm_apply f⟩
        · have hVal : ((reflectFaceEquiv D).symm f).val = f.val :=
            congrArg Subtype.val ((reflectFaceEquiv D).apply_symm_apply f)
          change (reflectFaceEquiv D).symm f ∈
            (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces D).filter (fun x => s ∈ x.val)
          change f ∈
            (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces D').filter (fun x => s ∈ x.val) at hvf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hVal]; exact (Finset.mem_filter.mp hvf).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hfD).2
            have hVal : ((reflectFaceEquiv D).symm f).val = f.val :=
              congrArg Subtype.val ((reflectFaceEquiv D).apply_symm_apply f)
            change (((reflectFaceEquiv D).symm f).val ∩ DeepSites D).card = 2
            rw [hVal]; dsimp only [D'] at this; rwa [reflectCover_DeepSites] at this⟩
    ddsF_verts := fun r hr => by
      have hL : r < st0.ddsF.length := by simpa using hr
      let r0 := st0.ddsF.length - 1 - r
      have hR0 : r0 < st0.ddsF.length := by omega
      have hV := st0.ddsF_verts r0 hR0
      simp only [List.getElem_map, List.getElem_reverse]
      have hI1 : st0.ddsV.length - 1 - r = r0 + 1 := by have := st0.hLen; dsimp [r0]; omega
      have hI2 : st0.ddsV.length - 1 - (r + 1) = r0 := by have := st0.hLen; dsimp [r0]; omega
      change (st0.ddsF[r0]'hR0).val = _
      rw [hV]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      have e1 : st0.ddsV[st0.ddsV.length - 1 - r]'(by rw [st0.hLen]; omega) =
          st0.ddsV[r0 + 1]'(by rw [st0.hLen]; omega) := by congr 1
      have e2 : st0.ddsV[st0.ddsV.length - 1 - (r + 1)]'(by rw [st0.hLen]; omega) =
          st0.ddsV[r0]'(by rw [st0.hLen]; omega) := by congr 1
      rw [e1, e2]; tauto }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- Reverse a `D3BaseCycle` under `reflectCover` using `revIdx j = (L - 1 - j) % L`
(matching `PartitionTree.D3Align.d3RevSig`). -/
private lemma reflectD3BaseCycle_f1 (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hd3 : deepCount D = 3) (B : D3BaseCycle D hd3) :
    let D' := reflectCover D
    let hd3' : deepCount D' = 3 := (reflectCover_deepCount D).trans hd3
    ∃ (B' : D3BaseCycle D' hd3') (hL : B'.C.length = B.C.length),
      ∀ i : Fin B.C.length,
        let revIdx : Fin B.C.length → Fin B.C.length := fun j => ⟨B.C.length - 1 - j.val, by omega⟩
        B'.C.vertex (i.cast hL.symm) = B.C.vertex (revIdx i) ∧
        (B'.st (i.cast hL.symm)).vR = (B.st (revIdx i)).vL ∧
        (B'.st (i.cast hL.symm)).ddsF.length = (B.st (revIdx i)).ddsF.length ∧
        (B'.st (i.cast hL.symm)).ddsV = (B.st (revIdx i)).ddsV.reverse := by
  intro D' hd3'
  have hm30' : D'.m = 30 := hm30
  let revIdx : Fin B.C.length → Fin B.C.length := fun j => ⟨B.C.length - 1 - j.val, by omega⟩
  have hRevInv (i : Fin B.C.length) : revIdx (revIdx i) = i := by
    apply Fin.ext; dsimp [revIdx]; omega
  have hRevInj : Function.Injective revIdx := Function.LeftInverse.injective hRevInv
  have hRevFin (i : Fin B.C.length) : revIdx (finRotate B.C.length i) = (finRotate B.C.length).symm (revIdx i) := by
    apply (finRotate B.C.length).injective; rw [Equiv.apply_symm_apply]
    apply Fin.ext; rw [finRotate_val]; dsimp [revIdx]; rw [finRotate_val]
    have hL4 : 4 ≤ B.C.length := B.hGe4
    by_cases hLast : i.val + 1 = B.C.length
    · rw [hLast, Nat.mod_self, Nat.sub_zero,
          show B.C.length - 1 - i.val = 0 by omega,
          show B.C.length - 1 + 1 = B.C.length by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < B.C.length),
          show B.C.length - 1 - (i.val + 1) + 1 = B.C.length - 1 - i.val by omega,
          Nat.mod_eq_of_lt (by omega : B.C.length - 1 - i.val < B.C.length)]
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hConn' := deepGraphConnected_of_m30 D' (reflectCover_residualTarget D hT) hm30'
  have hEqDS : deepShellSites D' = deepShellSites D := by
    ext s; dsimp only [D']
    simp only [deepShellSites, Finset.mem_filter, reflectCover_ShellSites, reflectCover_DeepSites,
      reflectCover_adj_iff D]
  have hRevEdge (i : Fin B.C.length) :
      (B.C.vertex (revIdx i), B.C.vertex (revIdx (finRotate B.C.length i))) ∈ deepRingEdges D' := by
    rw [hRevFin i]
    have hOrig := B.C.edge_mem ((finRotate B.C.length).symm (revIdx i))
    rw [(finRotate B.C.length).apply_symm_apply] at hOrig
    obtain ⟨f, hfDss, h1, h2, hD⟩ := (deepRingEdges_mem_iff D hConn _ _).mp hOrig
    exact (deepRingEdges_mem_iff D' hConn' _ _).mpr ⟨reflectFaceEquiv D f,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        show ((reflectFaceEquiv D f).val ∩ DeepSites D').card = 1
        dsimp only [D']; rw [reflectCover_DeepSites]; exact (Finset.mem_filter.mp hfDss).2⟩,
      by dsimp only [D']; rwa [reflectCover_DeepSites],
      by dsimp only [D']; rwa [reflectCover_DeepSites],
      reflectCover_directedEdge_swap D f hD⟩
  let C' : SimpleCycle (deepRingEdges D') :=
    { length := B.C.length
      length_pos := B.C.length_pos
      vertex := fun i => B.C.vertex (revIdx i)
      vertex_injective := B.C.vertex_injective.comp hRevInj
      edge_mem := hRevEdge }
  have hImgDS' : Finset.univ.image C'.vertex = deepShellSites D' := by
    rw [hEqDS, ← B.hImgDS]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C']
    exact ⟨fun ⟨i, hi⟩ => ⟨revIdx i, hi⟩, fun ⟨j, hj⟩ => ⟨revIdx j, by rw [hRevInv]; exact hj⟩⟩
  have hS' (i : Fin C'.length) : C'.vertex i ∈ ShellSites D' := by
    dsimp only [D']; rw [reflectCover_ShellSites]; exact B.hS (revIdx i)
  have hMkEx (i : Fin C'.length) :
      ∃ st : DeepRingStarData D' (B.C.vertex (revIdx i)),
        st.sNext = (B.st (revIdx i)).sPrev ∧ st.sPrev = (B.st (revIdx i)).sNext ∧
        st.vR = (B.st (revIdx i)).vL ∧ st.vL = (B.st (revIdx i)).vR ∧
        st.fOut = reflectFaceEquiv D (B.st (revIdx i)).fIn ∧
        st.fIn = reflectFaceEquiv D (B.st (revIdx i)).fOut ∧
        st.ddsF = (B.st (revIdx i)).ddsF.reverse.map (reflectFaceEquiv D) ∧
        st.ddsV = (B.st (revIdx i)).ddsV.reverse :=
    reflect_star_data D hT hm30 (B.C.vertex (revIdx i)) (B.st (revIdx i))
  let mkSt (i : Fin C'.length) : DeepRingStarData D' (C'.vertex i) := Classical.choose (hMkEx i)
  have hMk (i : Fin C'.length) :
      (mkSt i).sNext = (B.st (revIdx i)).sPrev ∧ (mkSt i).sPrev = (B.st (revIdx i)).sNext ∧
      (mkSt i).vR = (B.st (revIdx i)).vL ∧ (mkSt i).vL = (B.st (revIdx i)).vR ∧
      (mkSt i).fOut = reflectFaceEquiv D (B.st (revIdx i)).fIn ∧
      (mkSt i).fIn = reflectFaceEquiv D (B.st (revIdx i)).fOut ∧
      (mkSt i).ddsF = (B.st (revIdx i)).ddsF.reverse.map (reflectFaceEquiv D) ∧
      (mkSt i).ddsV = (B.st (revIdx i)).ddsV.reverse := Classical.choose_spec (hMkEx i)
  have hNext' (i : Fin C'.length) : (mkSt i).sNext = C'.vertex (finRotate C'.length i) := by
    rw [(hMk i).1]; dsimp only [C']; rw [hRevFin i, B.hPrev (revIdx i)]
  have hPrev' (i : Fin C'.length) : (mkSt i).sPrev = C'.vertex ((finRotate C'.length).symm i) := by
    rw [(hMk i).2.1]; dsimp only [C']
    have h1 : revIdx ((finRotate B.C.length).symm i) = finRotate B.C.length (revIdx i) := by
      apply hRevInj; rw [hRevInv, hRevFin, hRevInv]
    rw [h1, B.hNext (revIdx i)]
  have hVRL' (i : Fin C'.length) : (mkSt i).vR = (mkSt (finRotate C'.length i)).vL := by
    rw [(hMk i).2.2.1, (hMk (finRotate B.C.length i)).2.2.2.1, hRevFin i]
    have h := B.hVRL ((finRotate B.C.length).symm (revIdx i))
    rw [(finRotate B.C.length).apply_symm_apply] at h; exact h.symm
  have hFOutInj' : Function.Injective (fun i : Fin C'.length => (mkSt i).fOut) := fun i j he =>
    hRevInj (by
      dsimp only at he
      rw [(hMk i).2.2.2.2.1, (hMk j).2.2.2.2.1] at he
      have h1 : (B.st (revIdx i)).fIn = (B.st (revIdx j)).fIn := (reflectFaceEquiv D).injective he
      have hEq (k : Fin B.C.length) : (B.st ((finRotate B.C.length).symm (revIdx k))).fOut = (B.st (revIdx k)).fIn :=
        directed_edge_unique D.normalizedCover _ _
          (B.C.vertex ((finRotate B.C.length).symm (revIdx k)), B.C.vertex (revIdx k))
          (by have h := (B.st ((finRotate B.C.length).symm (revIdx k))).fOut_dir
              rw [← B.hNext, (finRotate B.C.length).apply_symm_apply] at h; exact h)
          (by rw [B.hPrev]; exact (B.st (revIdx k)).fIn_dir)
      exact (finRotate B.C.length).symm.injective (B.hFOutInj ((hEq i).trans (h1.trans (hEq j).symm))))
  have hDdsUniq' (f : D'.Face) (hf : f ∈ ddsFaces D') :
      ∃! i : Fin C'.length, f ∈ (mkSt i).ddsF := by
    have hVal : ((reflectFaceEquiv D).symm f).val = f.val :=
      congrArg Subtype.val ((reflectFaceEquiv D).apply_symm_apply f)
    have hf0 : (reflectFaceEquiv D).symm f ∈ ddsFaces D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hf).2; dsimp only [D'] at this
        rw [hVal]; rwa [reflectCover_DeepSites] at this⟩
    obtain ⟨j, hj, hju⟩ := B.hDdsUniq _ hf0
    refine ⟨revIdx j, ?_, fun i hi => ?_⟩
    · dsimp only; rw [(hMk (revIdx j)).2.2.2.2.2.2.1]; simp only [List.mem_map, List.mem_reverse]
      exact ⟨(reflectFaceEquiv D).symm f, by rwa [hRevInv], (reflectFaceEquiv D).apply_symm_apply f⟩
    · dsimp only at hi; rw [(hMk i).2.2.2.2.2.2.1] at hi; simp only [List.mem_map, List.mem_reverse] at hi
      obtain ⟨g, hg, hgf⟩ := hi
      have hgEq : g = (reflectFaceEquiv D).symm f := by rw [← hgf]; exact (reflectFaceEquiv D).symm_apply_apply g
      rw [hgEq] at hg; rw [← hju _ hg, hRevInv]
  have hDdsCard : (ddsFaces D').card = (ddsFaces D).card :=
    Finset.card_bij (fun f _ => (reflectFaceEquiv D).symm f)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hVal : ((reflectFaceEquiv D).symm f).val = f.val :=
          congrArg Subtype.val ((reflectFaceEquiv D).apply_symm_apply f)
        have := (Finset.mem_filter.mp hf).2; dsimp only [D'] at this
        rw [hVal]; rwa [reflectCover_DeepSites] at this⟩)
      (fun _ _ _ _ he => (reflectFaceEquiv D).symm.injective he)
      (fun g hg => ⟨reflectFaceEquiv D g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        show ((reflectFaceEquiv D g).val ∩ DeepSites D').card = 2
        dsimp only [D']; rw [reflectCover_DeepSites]; exact (Finset.mem_filter.mp hg).2⟩,
        (reflectFaceEquiv D).symm_apply_apply g⟩)
  have hSumDds' : (∑ i : Fin C'.length, (mkSt i).ddsF.length) = (ddsFaces D').card := by
    have hEq : (∑ i : Fin C'.length, (mkSt i).ddsF.length) =
        ∑ i : Fin B.C.length, (B.st (revIdx i)).ddsF.length :=
      Finset.sum_congr rfl fun i _ => by rw [(hMk i).2.2.2.2.2.2.1]; simp
    exact hEq.trans ((Equiv.sum_comp ⟨revIdx, revIdx, hRevInv, hRevInv⟩
      (fun j : Fin B.C.length => (B.st j).ddsF.length)).trans (B.hSumDds.trans hDdsCard.symm))
  have hDddCard : (dddFaces D').card = (dddFaces D).card :=
    (reflectCover_d3_invariants D hT).2.2.2.2.2.2.2.2.2.2.2.1
  have hEulerD' : (ddsFaces D').card + (dddFaces D').card + 2 = 6 := by
    have := B.hEulerD; omega
  have hDddLe1' : (dddFaces D').card ≤ 1 := hDddCard ▸ B.hDddLe1
  have hDssDir' (i : Fin C'.length) : dirE (mkSt i).fOut =
      {(C'.vertex i, C'.vertex (finRotate C'.length i)),
       (C'.vertex (finRotate C'.length i), (mkSt i).vR),
       ((mkSt i).vR, C'.vertex i)} := by
    have hF : (B.st (revIdx i)).fIn = (B.st ((finRotate B.C.length).symm (revIdx i))).fOut :=
      directed_edge_unique D.normalizedCover _ _
        (B.C.vertex ((finRotate B.C.length).symm (revIdx i)), B.C.vertex (revIdx i))
        (by rw [B.hPrev]; exact (B.st (revIdx i)).fIn_dir)
        (by have h := (B.st ((finRotate B.C.length).symm (revIdx i))).fOut_dir
            rw [← B.hNext, (finRotate B.C.length).apply_symm_apply] at h; exact h)
    have hD0 := B.hDssDir ((finRotate B.C.length).symm (revIdx i))
    rw [(finRotate B.C.length).apply_symm_apply, ← hF] at hD0
    have hV := B.hVRL ((finRotate B.C.length).symm (revIdx i))
    rw [(finRotate B.C.length).apply_symm_apply] at hV
    rw [hV] at hD0
    rw [(hMk i).2.2.2.2.1, (hMk i).2.2.1]; dsimp only [C']; rw [hRevFin i]
    have hSw := reflectCover_dirE_tri D _ hD0
    rw [hSw]
  have hSddDir' (i : Fin C'.length) (r : Fin (mkSt i).ddsF.length) :
      let du := (mkSt i).ddsV[r.val + 1]'(by rw [(mkSt i).hLen]; omega)
      let dv := (mkSt i).ddsV[r.val]'(by rw [(mkSt i).hLen]; omega)
      dirE ((mkSt i).ddsF[r.val]'r.isLt) = {(C'.vertex i, du), (du, dv), (dv, C'.vertex i)} := by
    let st0 := B.st (revIdx i)
    have hFEq : (mkSt i).ddsF = st0.ddsF.reverse.map (reflectFaceEquiv D) := (hMk i).2.2.2.2.2.2.1
    have hVEq : (mkSt i).ddsV = st0.ddsV.reverse := (hMk i).2.2.2.2.2.2.2
    have hL : r.val < st0.ddsF.length := by
      have hLenEq : (mkSt i).ddsF.length = st0.ddsF.length := by rw [hFEq]; simp
      exact hLenEq ▸ r.isLt
    let r0 : Fin st0.ddsF.length := ⟨st0.ddsF.length - 1 - r.val, by omega⟩
    have hD0 := B.hSddDir (revIdx i) r0; dsimp only at hD0 ⊢
    have hGetF {l1 l2 : List D'.Face} (he : l1 = l2) {k : Nat} (hk1 : k < l1.length) (hk2 : k < l2.length) :
        l1[k]'hk1 = l2[k]'hk2 := by subst he; rfl
    have hGetV {l1 l2 : List (Fin D.m)} (he : l1 = l2) {k : Nat} (hk1 : k < l1.length) (hk2 : k < l2.length) :
        l1[k]'hk1 = l2[k]'hk2 := by subst he; rfl
    have hF : (mkSt i).ddsF[r.val]'r.isLt = reflectFaceEquiv D (st0.ddsF[r0.val]'r0.isLt) := by
      rw [hGetF hFEq r.isLt (by simp; exact hL), List.getElem_map, List.getElem_reverse]
    have hV1 : (mkSt i).ddsV[r.val + 1]'(by rw [(mkSt i).hLen]; exact Nat.add_lt_add_right r.isLt 1) =
        st0.ddsV[r0.val]'(by rw [st0.hLen]; omega) := by
      rw [hGetV hVEq _ (by simp [st0.hLen]; omega), List.getElem_reverse]
      congr 1; have := st0.hLen; dsimp [r0]; omega
    have hV2 : (mkSt i).ddsV[r.val]'(by rw [(mkSt i).hLen]; exact Nat.lt_trans r.isLt (Nat.lt_succ_self _)) =
        st0.ddsV[r0.val + 1]'(by rw [st0.hLen]; omega) := by
      rw [hGetV hVEq _ (by simp [st0.hLen]; omega), List.getElem_reverse]
      congr 1; have := st0.hLen; dsimp [r0]; omega
    rw [hF, hV1, hV2]
    have hSw := reflectCover_dirE_tri D _ hD0
    dsimp only [C', st0] at hSw ⊢
    rw [hSw]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (h | h | h) <;> simp [h], by rintro (h | h | h) <;> simp [h]⟩
  let B' : D3BaseCycle D' hd3' :=
    { C := C', hGe4 := B.hGe4, st := mkSt, hImgDS := hImgDS', hS := hS',
      hNext := fun i => (hNext' i).symm, hPrev := fun i => (hPrev' i).symm, hVRL := hVRL', hFOutInj := hFOutInj',
      hDdsUniq := hDdsUniq', hSumDds := hSumDds', hEulerD := hEulerD',
      hDddLe1 := hDddLe1', hDssDir := hDssDir', hSddDir := hSddDir' }
  exact ⟨B', rfl, fun i => ⟨rfl, (hMk i).2.2.1,
    by rw [(hMk i).2.2.2.2.2.2.1]; simp [revIdx], (hMk i).2.2.2.2.2.2.2⟩⟩

/-- Pure central-face geometry for `d = 3, K = 10, c1 = 1, c2 = 0, e1 = 1, q0 = 0, a = 0`:
forces `|sssFaces D| = 1`, yields the unique ear face `{sPrev, s, sNext}`, uses
`PartitionTree.D3Align.dss_chord_step` for the chord step, and proves `s = cd.sCut`. -/
private lemma zeroFan194_ear_geometry (D : C30) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3) (hK10 : shellCount D = 10)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (hc1 : singlePocketCount D = 1) (hgT0 : maxTipFanDegree D = 0)
    (B : D3BaseCycle D hd3) :
    let P := cPatch D hT ha0
    let cd := extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) P
      (singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0)
    let rP (t : Nat) := shellRing P ((⟨t % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK10.symm)
    let fP (t : Nat) := P.insideFace ((⟨t % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast
      ((centralPatch_size_eq_shellCount P).trans hK10).symm)
    B.C.length = 9 ∧
    singlePocketSites D = {cd.sCut} ∧
    pureShellSites D = {cd.sCut} ∧
    fanDegree D cd.sCut = 0 ∧
    (Finset.univ.image (fun i => (B.st i).fOut) = dssFaces D) ∧
    (∀ t : Nat, rP t = cd.sCut →
      rP (t + 9) ∈ deepShellSites D ∧ rP (t + 1) ∈ deepShellSites D ∧
      fP (t + 9) = fP t ∧ fP t ∈ sssFaces D ∧
      dirE (fP t) = {(rP (t + 9), rP t), (rP t, rP (t + 1)), (rP (t + 1), rP (t + 9))} ∧
      (∀ iP : Fin B.C.length, B.C.vertex iP = rP (t + 9) →
        B.C.vertex (finRotate B.C.length iP) = rP (t + 1))) ∧
    (∀ t : Nat, rP t ∈ deepShellSites D → rP (t + 1) ∈ deepShellSites D →
      fP t ∈ dssFaces D ∧
      (∀ i : Fin B.C.length, B.C.vertex i = rP t →
        B.C.vertex (finRotate B.C.length i) = rP (t + 1))) := by
  intro P cd rP fP
  have hSzP : P.size = 10 := (centralPatch_size_eq_shellCount P).trans hK10
  obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hc1
  have hsSP : s ∈ singlePocketSites D := hsEq ▸ Finset.mem_singleton_self s
  have hsP : s ∈ pureShellSites D := (Finset.mem_filter.mp hsSP).1
  have hsSh : s ∈ ShellSites D := (Finset.mem_filter.mp hsP).1
  have hfan0 : fanDegree D s = 0 := by
    have := Finset.le_sup (f := fanDegree D) hsSP
    change fanDegree D s ≤ maxTipFanDegree D at this; omega
  have hPureCard : (pureShellSites D).card = 1 := by
    have h := pureShell_pocket_conservation_of_cover D hT hm30; omega
  have hPureEq : pureShellSites D = {s} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hsP)
      (by rw [Finset.card_singleton]; exact hPureCard.le)).symm
  have hDSEq : deepShellSites D = ShellSites D \ pureShellSites D := by
    ext w; simp only [Finset.mem_sdiff]
    exact ⟨fun hw => ⟨(Finset.mem_filter.mp hw).1, fun hp =>
      let ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hw; (Finset.mem_filter.mp hp).2 z hz ha⟩,
      fun ⟨hwS, hnp⟩ => by
        by_contra hN; exact hnp (Finset.mem_filter.mpr ⟨hwS, fun v hv ha =>
          hN (Finset.mem_filter.mpr ⟨hwS, v, hv, ha⟩)⟩)⟩
  have hCLen : B.C.length = 9 := by
    have hPureSub : pureShellSites D ⊆ ShellSites D := fun _ hw => (Finset.mem_filter.mp hw).1
    have := congrArg Finset.card B.hImgDS
    rw [Finset.card_image_of_injective _ B.C.vertex_injective, Finset.card_univ, Fintype.card_fin,
        hDSEq, Finset.card_sdiff_of_subset hPureSub, ShellSites_card, hK10, hPureCard] at this
    exact this
  have hCentCard := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
  have hPartC := centralFaces_card_part D
  have hDssGe : 9 ≤ (dssFaces D).card := by
    have hc := Finset.card_le_card (show Finset.univ.image (fun i => (B.st i).fOut) ⊆ dssFaces D from
      fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  have hSssLe : (sssFaces D).card ≤ 1 := by
    have h1 := hCentCard; rw [hK10, hd3] at h1
    have h2 := hPartC; have h3 := hDssGe; have h4 := B.hEulerD; omega
  have hRP_edge (t : Nat) : (rP t, rP (t + 1)) ∈ dirE (fP t) := by
    have h := P.inside_edge ((⟨t % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hSzP.symm)
    have hN : P.vertex (finRotate P.size ((⟨t % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hSzP.symm)) = rP (t + 1) := by
      unfold rP shellRing; congr 1; exact Fin.ext (by
        rw [finRotate_val]; change (t % 10 + 1) % P.size = (t + 1) % 10; rw [hSzP, Nat.mod_add_mod])
    rwa [hN] at h
  have hRP_inj (x y : Nat) (h : rP x = rP y) : x % 10 = y % 10 := by
    have := congrArg Fin.val (shellRing_inj P h); simpa using this
  have hInSss (t : Nat) (hp : rP t ∈ pureShellSites D ∨ rP (t + 1) ∈ pureShellSites D) :
      fP t ∈ sssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩,
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_)⟩
    obtain ⟨hzF, hzD⟩ := Finset.mem_inter.mp hz
    obtain ⟨hvf, hwf, _⟩ := dirE_owners (hRP_edge t)
    rcases hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2 z hzD (adjacent_of_face D _ (fun he =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h1).1 (he ▸ hzD)) hvf hzF)
    · exact (Finset.mem_filter.mp h2).2 z hzD (adjacent_of_face D _ (fun he =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h2).1 (he ▸ hzD)) hwf hzF)
  have hSssGe : 1 ≤ (sssFaces D).card := by
    obtain ⟨tS, _, htS⟩ := Finset.mem_image.mp (by rw [shellRing_surj P]; exact hsSh)
    have hLt : tS.val < 10 := hK10 ▸ tS.isLt
    have hEqS : rP tS.val = s := by
      dsimp [rP]; convert htS using 2; exact Fin.ext (Nat.mod_eq_of_lt hLt)
    exact Finset.card_pos.mpr ⟨fP tS.val, hInSss tS.val (Or.inl (hEqS ▸ hsP))⟩
  have hDssEqImg : Finset.univ.image (fun i => (B.st i).fOut) = dssFaces D :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (B.st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ B.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen]
          have h1 := hCentCard; rw [hK10, hd3] at h1
          have h2 := hPartC; have h3 := hSssGe; have h4 := B.hEulerD; omega)
  have hPrevSucc (t : Nat) : rP (t + 9 + 1) = rP t := by
    dsimp [rP]; congr 1; exact Fin.ext (by
      change (t + 9 + 1) % 10 = t % 10; rw [show t + 9 + 1 = t + 10 by omega, Nat.add_mod_right])
  have hEarInfo (t : Nat) (ht : rP t = s) :
      rP (t + 9) ∈ deepShellSites D ∧ rP (t + 1) ∈ deepShellSites D ∧
      fP (t + 9) = fP t ∧ fP t ∈ sssFaces D ∧
      dirE (fP t) = {(rP (t + 9), rP t), (rP t, rP (t + 1)), (rP (t + 1), rP (t + 9))} ∧
      (∀ iP : Fin B.C.length, B.C.vertex iP = rP (t + 9) →
        B.C.vertex (finRotate B.C.length iP) = rP (t + 1)) := by
    have hNeP : rP (t + 9) ≠ s := fun he => by
      have := hRP_inj (t + 9) t (he.trans ht.symm); omega
    have hNeN : rP (t + 1) ≠ s := fun he => by
      have := hRP_inj (t + 1) t (he.trans ht.symm); omega
    have hDSm (u : Nat) (hu : rP u ≠ s) : rP u ∈ deepShellSites D := by
      have hU : rP u ∈ deepShellSites D ∪ pureShellSites D :=
        (deepShellSites_union_pureShellSites D).1.symm ▸ (Finset.mem_inter.mp (P.vertex_mem _)).2
      exact (Finset.mem_union.mp hU).resolve_right fun hp => by
        rw [hPureEq, Finset.mem_singleton] at hp; exact hu hp
    have hPrevDS := hDSm (t + 9) hNeP
    have hNextDS := hDSm (t + 1) hNeN
    have hf1 : fP (t + 9) ∈ sssFaces D := hInSss (t + 9) (Or.inr (by rw [hPrevSucc, ht]; exact hsP))
    have hf2 : fP t ∈ sssFaces D := hInSss t (Or.inl (ht ▸ hsP))
    have hfEq : fP (t + 9) = fP t := Finset.card_le_one_iff.mp hSssLe hf1 hf2
    have hEdge1 : (rP (t + 9), rP t) ∈ dirE (fP t) := by
      have h := hRP_edge (t + 9); rwa [hPrevSucc, hfEq] at h
    have hEdge2 : (rP t, rP (t + 1)) ∈ dirE (fP t) := hRP_edge t
    have hNePN : rP (t + 9) ≠ rP (t + 1) := fun he => by
      have := hRP_inj (t + 9) (t + 1) he; omega
    have hVal : (fP t).val = {rP (t + 9), rP t, rP (t + 1)} := by
      have h1 := dirE_owners hEdge1; have h2 := dirE_owners hEdge2
      have hSub : ({rP (t + 9), rP t, rP (t + 1)} : Finset _) ⊆ (fP t).val := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h2.2.1
      have hC3 : ({rP (t + 9), rP t, rP (t + 1)} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ht ▸ hNeP, hNePN]),
            Finset.card_pair (ht ▸ hNeN.symm)]
      exact (Finset.eq_of_subset_of_card_le hSub (by rw [(fP t).card, hC3])).symm
    have hDir : dirE (fP t) = {(rP (t + 9), rP t), (rP t, rP (t + 1)), (rP (t + 1), rP (t + 9))} :=
      dirE_of_val_and_edge hVal hEdge1
    have hNotSso (f : D.Face) (_ : f ≠ fP t) (h1 : rP (t + 9) ∈ f.val) (h2 : rP (t + 1) ∈ f.val) :
        f ∉ ssoFaces P := fun hfSso => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfSso
      have hV := P.outside_vertices j
      rw [hV] at h1 h2
      have hNotB (u : Nat) : rP u ≠ P.support j := fun he => by
        have hSupB : P.support j ∈ BoundarySites D := by
          rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P j]
          exact D.boundary.owner_boundary (supIdx P j)
        exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (he ▸ hSupB) (Finset.mem_inter.mp (P.vertex_mem _)).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have h1' : (t + 9) % 10 = j.val ∨ (t + 9) % 10 = (j.val + 1) % 10 := by
        rcases h1 with e | e | e
        · have := congrArg Fin.val (P.vertex.injective e)
          simp only [Fin.val_cast] at this; exact Or.inl this
        · have := congrArg Fin.val (P.vertex.injective e)
          simp only [Fin.val_cast, finRotate_val, hSzP] at this; exact Or.inr this
        · exact (hNotB _ e).elim
      have h2' : (t + 1) % 10 = j.val ∨ (t + 1) % 10 = (j.val + 1) % 10 := by
        rcases h2 with e | e | e
        · have := congrArg Fin.val (P.vertex.injective e)
          simp only [Fin.val_cast] at this; exact Or.inl this
        · have := congrArg Fin.val (P.vertex.injective e)
          simp only [Fin.val_cast, finRotate_val, hSzP] at this; exact Or.inr this
        · exact (hNotB _ e).elim
      rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2 <;> omega
    have hNotSss (f : D.Face) (hfNe : f ≠ fP t) (_ : rP (t + 9) ∈ f.val) (_ : rP (t + 1) ∈ f.val) :
        f ∉ sssFaces D := fun hm => hfNe (Finset.card_le_one_iff.mp hSssLe hm hf2)
    refine ⟨hPrevDS, hNextDS, hfEq, hf2, hDir, fun iP hiP =>
      dss_chord_step D hT ha0 hm30 hd3 (Or.inr ⟨he1, hq0⟩) B hDssEqImg hPrevDS hNextDS hNePN
        (by rw [hDir]; simp) hNotSso hNotSss hiP⟩
  have hStepDS : ∀ t : Nat, rP t ∈ deepShellSites D → rP (t + 1) ∈ deepShellSites D →
      fP t ∈ dssFaces D ∧ ∀ i : Fin B.C.length, B.C.vertex i = rP t →
        B.C.vertex (finRotate B.C.length i) = rP (t + 1) := fun t h1 h2 => by
    have hfNotSss : fP t ∉ sssFaces D := fun hm => by
      obtain ⟨tS, _, htS⟩ := Finset.mem_image.mp (by rw [shellRing_surj P]; exact hsSh)
      have hLt : tS.val < 10 := hK10 ▸ tS.isLt
      have hEqS : rP tS.val = s := by
        dsimp [rP]; convert htS using 2; exact Fin.ext (Nat.mod_eq_of_lt hLt)
      have hEI := hEarInfo tS.val hEqS
      have hFEq : fP t = fP tS.val := Finset.card_le_one_iff.mp hSssLe hm hEI.2.2.2.1
      have hNe1 : rP t ≠ s := fun he => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 h1 (he ▸ hsP)
      have hNe2 : rP (t + 1) ≠ s := fun he => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 h2 (he ▸ hsP)
      have hm1 : (rP t, rP (t + 1)) ∈ dirE (fP tS.val) := hFEq ▸ hRP_edge t
      rw [hEI.2.2.2.2.1] at hm1; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨_, hEq⟩ | ⟨hEq, _⟩ | ⟨hEq1, hEq2⟩
      · exact hNe2 (hEq.trans hEqS)
      · exact hNe1 (hEq.trans hEqS)
      · have := hRP_inj t (tS.val + 1) hEq1; have := hRP_inj (t + 1) (tS.val + 9) hEq2; omega
    have hfCent : fP t ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩
    have hfDss : fP t ∈ dssFaces D := by
      have hDCard : (fP t).val ∩ DeepSites D ≠ ∅ := fun hemp =>
        hfNotSss (Finset.mem_filter.mpr ⟨hfCent, by rw [hemp, Finset.card_empty]⟩)
      obtain ⟨z, hzM⟩ := Finset.nonempty_iff_ne_empty.mpr hDCard
      obtain ⟨hzF, hzD⟩ := Finset.mem_inter.mp hzM
      have hE : (fP t).val ∩ DeepSites D = {z} := by
        ext w; rw [Finset.mem_inter]; simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hwF, hwD⟩
          by_contra hwz
          have hSub3 : ({rP t, rP (t + 1), z} : Finset _) ⊆ (fP t).val := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact (dirE_owners (hRP_edge t)).1
            · exact (dirE_owners (hRP_edge t)).2.1
            · exact hzF
          have hNe1 : rP t ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h1).1 (h ▸ hzD)
          have hNe2 : rP (t + 1) ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h2).1 (h ▸ hzD)
          have hNe12 : rP t ≠ rP (t + 1) := fun he => by have := hRP_inj t (t + 1) he; omega
          have hFV : (fP t).val = {rP t, rP (t + 1), z} :=
            (Finset.eq_of_subset_of_card_le hSub3 (by
              rw [(fP t).card, Finset.card_insert_of_notMem (by simp [hNe12, hNe1]),
                  Finset.card_pair hNe2])).symm
          rw [hFV] at hwF; simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
          rcases hwF with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h1).1 hwD
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h2).1 hwD
          · exact hwz rfl
        · intro rfl; exact ⟨hzF, hzD⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hE, Finset.card_singleton]⟩
    refine ⟨hfDss, fun i hi => ?_⟩
    have hfIn : fP t ∈ Finset.univ.image (fun j => (B.st j).fOut) := hDssEqImg.symm ▸ hfDss
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hfIn
    have hDssJ := B.hDssDir j
    have hM := hRP_edge t; rw [← hj, hDssJ] at hM
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
    rcases hM with ⟨hA, hB⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
    · have hjEq : j = i := B.C.vertex_injective (hA.symm.trans hi.symm)
      subst hjEq; exact hB.symm
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h2).1 (hB ▸ (B.st j).vR_mem)).elim
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp h1).1 (hA ▸ (B.st j).vR_mem)).elim
  have hsEqCut : s = cd.sCut := by
    obtain ⟨tS, _, htS⟩ := Finset.mem_image.mp (by rw [shellRing_surj P]; exact hsSh)
    have hLt : tS.val < 10 := hK10 ▸ tS.isLt
    have hEqS : rP tS.val = s := by
      dsimp [rP]; convert htS using 2; exact Fin.ext (Nat.mod_eq_of_lt hLt)
    have hEI := hEarInfo tS.val hEqS
    let iCut : Fin P.size := (⟨tS.val % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hSzP.symm
    have hiCut : P.vertex iCut = s := hEqS
    have hSF := singleEar_outer_fan_structure D P cd iCut
    rw [hiCut] at hSF
    by_contra hNe
    have hSt := (hSF.2.1 hNe).1; rw [hfan0, ite_eq_right hNe] at hSt
    let iPrev := (finRotate P.size).symm iCut
    have hiPrevRot : finRotate P.size iPrev = iCut := (finRotate P.size).apply_symm_apply iCut
    let a := supIdx P iPrev; let b := supIdx P iCut
    have hba : b = a := by
      have h0 : ownerStep D 0 a = a := Fin.ext (by rw [ownerStep_val, Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
      exact (h0.symm.trans hSt).symm
    have hViPrev : P.vertex iPrev = rP (tS.val + 9) := by
      unfold rP shellRing; congr 1; apply (finRotate P.size).injective; rw [hiPrevRot]; apply Fin.ext
      rw [finRotate_val]; change tS.val % 10 = ((tS.val + 9) % 10 + 1) % P.size
      rw [hSzP, Nat.mod_add_mod, show tS.val + 9 + 1 = tS.val + 10 by omega, Nat.add_mod_right]
    have hViNext : P.vertex (finRotate P.size iCut) = rP (tS.val + 1) := by
      unfold rP shellRing; congr 1; apply Fin.ext
      rw [finRotate_val]; change (tS.val % 10 + 1) % P.size = (tS.val + 1) % 10; rw [hSzP, Nat.mod_add_mod]
    have hSNb := (mem_interiorSites_iff D s).mp (ShellSites_subset_interior D hsSh)
    obtain ⟨v, F, hcyc⟩ := exists_cycle D.normalizedCover hSNb (k := siteDegree D s) rfl
    have hv_inj : Function.Injective v := fun x y hxy =>
      F.injective (by rw [(hcyc x).2, (hcyc y).2, hxy])
    have hstep_dir (j : Fin (siteDegree D s)) :
        dirE (F j).val = {(s, (v j).val), ((v j).val, (v (finRotate _ j)).val),
                          ((v (finRotate _ j)).val, s)} := by
      unfold dirE; rw [(hcyc j).2, step_edges D.normalizedCover hSNb (v j), (hcyc j).1]
    have hNextOfDir (j : Fin (siteDegree D s)) (f : D.Face) (x y : Fin D.m)
        (hD : dirE f = {(s, x), (x, y), (y, s)}) (hVx : (v j).val = x) :
        (v (finRotate _ j)).val = y := by
      have hFeq : (F j).val = f := directed_edge_unique D.normalizedCover (F j).val f (s, x)
        (by change _ ∈ dirE (F j).val; rw [hstep_dir j, hVx]; simp)
        (by change _ ∈ dirE f; rw [hD]; simp)
      have hYS : (y, s) ∈ dirE (F j).val := by rw [hFeq, hD]; simp
      rw [hstep_dir j] at hYS
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hYS
      rcases hYS with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ((v j).property.1 h2).elim
      · exact ((v (finRotate _ j)).property.1 h2).elim
      · exact h1.symm
    have hsInPrev : s ∈ (P.outsideFace iPrev).val := by
      rw [P.outside_vertices iPrev, hiPrevRot, hiCut]; simp
    let j0 := F.symm ⟨P.outsideFace iPrev, hsInPrev⟩
    have hPrevDir : dirE (P.outsideFace iPrev) =
        {(s, rP (tS.val + 9)), (rP (tS.val + 9), D.boundary.owner a), (D.boundary.owner a, s)} := by
      have h := outsideFace_directedEdges P iPrev
      rw [hiPrevRot, hiCut, hViPrev,
          show P.support iPrev = D.boundary.owner a from
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iPrev).symm] at h
      unfold dirE; rw [h]
    have hVj0 : (v j0).val = rP (tS.val + 9) ∧ (v (finRotate (siteDegree D s) j0)).val = D.boundary.owner a := by
      have hD := hstep_dir j0
      rw [congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace iPrev, hsInPrev⟩), hPrevDir] at hD
      have hm1 : (s, rP (tS.val + 9)) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate (siteDegree D s) j0)).val),
          ((v (finRotate (siteDegree D s) j0)).val, s)} : Finset _) := by rw [← hD]; simp
      have hm2 : (D.boundary.owner a, s) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate (siteDegree D s) j0)).val),
          ((v (finRotate (siteDegree D s) j0)).val, s)} : Finset _) := by rw [← hD]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
      refine ⟨?_, ?_⟩
      · rcases hm1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h.symm
        · exact ((v j0).property.1 h1).elim
        · exact ((v (finRotate (siteDegree D s) j0)).property.1 h1).elim
      · rcases hm2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hSNb (h1.symm ▸ D.boundary.owner_boundary a)).elim
        · exact ((v (finRotate (siteDegree D s) j0)).property.1 h2).elim
        · exact h1.symm
    have hCurDir : dirE (P.outsideFace iCut) =
        {(s, D.boundary.owner a), (D.boundary.owner a, rP (tS.val + 1)), (rP (tS.val + 1), s)} := by
      have h := outsideFace_directedEdges P iCut
      rw [show P.support iCut = D.boundary.owner b from
            (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx P iCut).symm,
          hba, hiCut, hViNext] at h
      unfold dirE; rw [h]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hV2 : (v (finRotate (siteDegree D s) (finRotate (siteDegree D s) j0))).val = rP (tS.val + 1) :=
      hNextOfDir (finRotate (siteDegree D s) j0) (P.outsideFace iCut) (D.boundary.owner a) (rP (tS.val + 1)) hCurDir hVj0.2
    have hEarD' : dirE (fP tS.val) =
        {(s, rP (tS.val + 1)), (rP (tS.val + 1), rP (tS.val + 9)), (rP (tS.val + 9), s)} := by
      rw [hEI.2.2.2.2.1, hEqS]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hV3 : (v (finRotate (siteDegree D s) (finRotate (siteDegree D s) (finRotate (siteDegree D s) j0)))).val = rP (tS.val + 9) :=
      hNextOfDir (finRotate (siteDegree D s) (finRotate (siteDegree D s) j0)) (fP tS.val) (rP (tS.val + 1)) (rP (tS.val + 9)) hEarD' hV2
    have hFinEq : finRotate (siteDegree D s) (finRotate (siteDegree D s) (finRotate (siteDegree D s) j0)) = j0 :=
      hv_inj (Subtype.ext (hV3.trans hVj0.1.symm))
    have hMod := congrArg Fin.val hFinEq
    rw [finRotate_val, finRotate_val, finRotate_val,
        Nat.add_mod ((j0.val + 1) % siteDegree D s) 1, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((j0.val + 1 + 1) % siteDegree D s) 1, Nat.mod_mod, ← Nat.add_mod,
        show j0.val + 1 + 1 + 1 = j0.val + 3 by omega] at hMod
    let deg := siteDegree D s
    have hGe4 : 4 ≤ deg := interior_degree_ge_four D (ShellSites_subset_interior D hsSh)
    have hLt : j0.val < deg := j0.isLt
    have hMod0 : (j0.val + 3) % deg = j0.val := hMod
    by_cases hlt3 : j0.val + 3 < deg
    · rw [Nat.mod_eq_of_lt hlt3] at hMod0; omega
    · have hLt2 : j0.val + 3 - deg < deg := by omega
      rw [show j0.val + 3 = (j0.val + 3 - deg) + deg by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hLt2] at hMod0
      omega
  subst hsEqCut
  exact ⟨hCLen, hsEq, hPureEq, hfan0, hDssEqImg, hEarInfo, hStepDS⟩

/-- Compute shell-ring start `s0_1` from the cut index `tCut1` and preceding core slot `rep1`,
proving `r1 0 = B1.C.vertex 0` and full core/ear alignment around the `10`-cycle. -/
private lemma earPosFromCut (D0 : C30) (hT0 : ResidualTarget D0)
    (hm300 : D0.m = 30) (hd30 : deepCount D0 = 3) (hK0 : shellCount D0 = 10)
    (he10 : singleEarCount D0 = 1) (hq00 : quadCapCount D0 = 0)
    (ha00 : attachedLeafCount D0 = 0) (hc20 : doublePocketCount D0 = 0)
    (hc10 : singlePocketCount D0 = 1) (hgT00 : maxTipFanDegree D0 = 0)
    (B1 : D3BaseCycle D0 hd30) (hB1L : B1.C.length = 9)
    (rep1 : Nat) (hRep1 : rep1 < 9) (tCut1 : Nat) (hTCut1 : tCut1 < 10)
    (hCut1 :
      let P1 := cPatch D0 hT0 ha00
      let cd1 := extractSingleEarCutData D0 hT0 (canonicalCoreCover D0 hT0 ha00) P1
        (singleEar_oooBoundaryEdges_eq_of_cover D0 hT0 he10 hq00)
      shellRing P1 ((⟨tCut1 % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm) = cd1.sCut)
    (hPrev1 :
      let P1 := cPatch D0 hT0 ha00
      B1.C.vertex ((⟨rep1, hRep1⟩ : Fin 9).cast hB1L.symm) =
        shellRing P1 ((⟨(tCut1 + 9) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm)) :
    let s0_1 : Nat := (tCut1 + 10 - (rep1 + 1)) % 10
    s0_1 < 10 ∧
    canonicalDihedralRing D0 hT0 ha00 hK0 s0_1 false ⟨0, by decide⟩ = B1.C.vertex ⟨0, by omega⟩ ∧
    ∀ u : Fin 9,
      let P1 := cPatch D0 hT0 ha00
      let r1 (k : Nat) := shellRing P1 ((⟨(s0_1 + k) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm)
      (u.val = rep1 → r1 (u.val + 1) ∈ pureShellSites D0 ∧
        ∃ fEar : D0.Face, dirE fEar =
          {(B1.C.vertex (u.cast hB1L.symm), r1 (u.val + 1)),
           (r1 (u.val + 1), B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm))),
           (B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm)), B1.C.vertex (u.cast hB1L.symm))}) ∧
      canonicalDihedralRing D0 hT0 ha00 hK0 s0_1 false
        ⟨if u.val ≤ rep1 then u.val else u.val + 1, by split_ifs <;> omega⟩ = B1.C.vertex (u.cast hB1L.symm) := by
  intro s0_1
  let P1 := cPatch D0 hT0 ha00
  let cd1 := extractSingleEarCutData D0 hT0 (canonicalCoreCover D0 hT0 ha00) P1
    (singleEar_oooBoundaryEdges_eq_of_cover D0 hT0 he10 hq00)
  have hG1 := zeroFan194_ear_geometry D0 hT0 hm300 hd30 hK0 he10 hq00 ha00 hc20 hc10 hgT00 B1
  let r1 (k : Nat) := shellRing P1 ((⟨(s0_1 + k) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm)
  have hS0Lt : s0_1 < 10 := Nat.mod_lt _ (by decide)
  have hCutPos : r1 (rep1 + 1) = cd1.sCut := by
    have hMod : (s0_1 + (rep1 + 1)) % 10 = tCut1 % 10 := by
      dsimp [s0_1]; rw [Nat.mod_add_mod, show tCut1 + 10 - (rep1 + 1) + (rep1 + 1) = tCut1 + 10 by omega, Nat.add_mod_right]
    dsimp [r1]; convert hCut1 using 2; exact Fin.ext hMod
  have hPrevPos : r1 rep1 = B1.C.vertex ((⟨rep1, hRep1⟩ : Fin 9).cast hB1L.symm) := by
    have hMod : (s0_1 + rep1) % 10 = (tCut1 + 9) % 10 := by
      dsimp [s0_1]; rw [Nat.mod_add_mod, show tCut1 + 10 - (rep1 + 1) + rep1 = tCut1 + 9 by omega]
    rw [hPrev1]; dsimp [r1]; congr 1; exact Fin.ext hMod
  have hDS_of_ne (k : Nat) (hk : k % 10 ≠ (rep1 + 1) % 10) : r1 k ∈ deepShellSites D0 := by
    have hNe : r1 k ≠ cd1.sCut := fun he => by
      have h := congrArg Fin.val (shellRing_inj P1 (he.trans hCutPos.symm))
      dsimp [r1] at h
      have hSz : P1.size = 10 := (centralPatch_size_eq_shellCount P1).trans hK0
      have hEq : (s0_1 + k) % 10 = (s0_1 + (rep1 + 1)) % 10 := h
      have hE := congrArg (fun x => (x + 10 - s0_1) % 10) hEq
      have hL1 := add_mod_sub_cancel (by decide : 0 < 10) (Nat.mod_lt k (by decide)) (s := s0_1)
      have hL2 := add_mod_sub_cancel (by decide : 0 < 10) (Nat.mod_lt (rep1 + 1) (by decide)) (s := s0_1)
      rw [Nat.mod_eq_of_lt hS0Lt] at hL1 hL2
      rw [Nat.add_mod_mod] at hL1 hL2
      omega
    have hU : r1 k ∈ deepShellSites D0 ∪ pureShellSites D0 :=
      (deepShellSites_union_pureShellSites D0).1.symm ▸ (Finset.mem_inter.mp (P1.vertex_mem _)).2
    exact (Finset.mem_union.mp hU).resolve_right fun hp => by
      rw [hG1.2.2.1, Finset.mem_singleton] at hp; exact hNe hp
  have hR0DS : r1 0 ∈ deepShellSites D0 := hDS_of_ne 0 (by omega)
  rw [← B1.hImgDS] at hR0DS
  obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hR0DS
  have hModB1 (x : Nat) : (x + 1) % B1.C.length = (x + 1) % 9 := by rw [hB1L]
  have hWalk (k : Nat) (hk : k ≤ rep1) :
      B1.C.vertex ((⟨(j0.val + k) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9).cast hB1L.symm) = r1 k := by
    induction k with
    | zero =>
      have : (⟨(j0.val + 0) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9).cast hB1L.symm = j0 :=
        Fin.ext (by simp only [Fin.val_cast, Nat.add_zero]; exact Nat.mod_eq_of_lt (hB1L ▸ j0.isLt))
      rw [this, hj0]
    | succ m ih =>
      have hPrev := ih (by omega)
      have hDSm : r1 m ∈ deepShellSites D0 := hDS_of_ne m (by omega)
      have hDSn : r1 (m + 1) ∈ deepShellSites D0 := hDS_of_ne (m + 1) (by omega)
      have hStep := (hG1.2.2.2.2.2.2 (s0_1 + m) hDSm (by simpa [r1, Nat.add_assoc] using hDSn)).2
        ((⟨(j0.val + m) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9).cast hB1L.symm) hPrev
      have hRotE : finRotate B1.C.length ((⟨(j0.val + m) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9).cast hB1L.symm) =
          (⟨(j0.val + (m + 1)) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9).cast hB1L.symm :=
        Fin.ext (by
          rw [finRotate_val]; simp only [Fin.val_cast]
          rw [hModB1, Nat.mod_add_mod, Nat.add_assoc])
      rw [hRotE] at hStep
      simpa [r1, Nat.add_assoc] using hStep
  have hj0Zero : j0.val = 0 := by
    have hV := congrArg Fin.val (B1.C.vertex_injective ((hWalk rep1 le_rfl).trans hPrevPos))
    have hj0Lt : j0.val < 9 := hB1L ▸ j0.isLt
    simp only [Fin.val_cast] at hV; omega
  have hR0 : canonicalDihedralRing D0 hT0 ha00 hK0 s0_1 false ⟨0, by decide⟩ = B1.C.vertex ⟨0, by omega⟩ := by
    rw [cRing_eq_shellRing_shift]
    have hjEq : j0 = ⟨0, by omega⟩ := Fin.ext hj0Zero
    rw [← hjEq]; exact hj0.symm
  have hPos (u : Nat) (hu : u < 9) :
      r1 (if u ≤ rep1 then u else u + 1) = B1.C.vertex ((⟨u, hu⟩ : Fin 9).cast hB1L.symm) := by
    induction u with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte]
      have h := hR0; rw [cRing_eq_shellRing_shift] at h; exact h
    | succ m ih =>
      have hPrev := ih (by omega)
      have hDSm : r1 (if m ≤ rep1 then m else m + 1) ∈ deepShellSites D0 :=
        hPrev ▸ (B1.hImgDS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      by_cases hm : m = rep1
      · subst hm
        simp only [le_refl, ↓reduceIte, show ¬(m + 1 ≤ m) by omega] at hPrev ⊢
        have hEI := hG1.2.2.2.2.2.1 (s0_1 + m + 1) (by simpa [r1, Nat.add_assoc] using hCutPos)
        have hPrevR : shellRing P1 ((⟨(s0_1 + m + 1 + 9) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm) = r1 m := by
          dsimp [r1]; congr 1; exact Fin.ext (by change (s0_1 + m + 1 + 9) % 10 = (s0_1 + m) % 10; rw [show s0_1 + m + 1 + 9 = s0_1 + m + 10 by omega, Nat.add_mod_right])
        have hStep := hEI.2.2.2.2.2 ((⟨m, by omega⟩ : Fin 9).cast hB1L.symm) (hPrev.symm.trans hPrevR.symm)
        have hRotE : finRotate B1.C.length ((⟨m, by omega⟩ : Fin 9).cast hB1L.symm) = (⟨m + 1, hu⟩ : Fin 9).cast hB1L.symm :=
          Fin.ext (by rw [finRotate_val]; simp only [Fin.val_cast]; rw [hModB1, Nat.mod_eq_of_lt hu])
        rw [hRotE] at hStep
        simpa [r1, Nat.add_assoc] using hStep.symm
      · have hIdx : (if m + 1 ≤ rep1 then m + 1 else m + 1 + 1) = (if m ≤ rep1 then m else m + 1) + 1 := by
          split_ifs <;> omega
        rw [hIdx]
        have hDSn : r1 ((if m ≤ rep1 then m else m + 1) + 1) ∈ deepShellSites D0 :=
          hDS_of_ne ((if m ≤ rep1 then m else m + 1) + 1) (by split_ifs <;> omega)
        have hStep := (hG1.2.2.2.2.2.2 (s0_1 + if m ≤ rep1 then m else m + 1) hDSm (by simpa [r1, Nat.add_assoc] using hDSn)).2
          ((⟨m, by omega⟩ : Fin 9).cast hB1L.symm) hPrev.symm
        have hRotE : finRotate B1.C.length ((⟨m, by omega⟩ : Fin 9).cast hB1L.symm) = (⟨m + 1, hu⟩ : Fin 9).cast hB1L.symm :=
          Fin.ext (by rw [finRotate_val]; simp only [Fin.val_cast]; rw [hModB1, Nat.mod_eq_of_lt hu])
        rw [hRotE] at hStep
        simpa [r1, Nat.add_assoc] using hStep.symm
  refine ⟨hS0Lt, hR0, fun u => ⟨fun huEq => ?_, ?_⟩⟩
  · have hC : r1 (u.val + 1) = cd1.sCut := by
      have : u.val + 1 = rep1 + 1 := congrArg (· + 1) huEq
      exact (congrArg r1 this).trans hCutPos
    have hEI := hG1.2.2.2.2.2.1 (s0_1 + u.val + 1) (by simpa [r1, Nat.add_assoc] using hC)
    have hPrevR : shellRing P1 ((⟨(s0_1 + u.val + 1 + 9) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm) = B1.C.vertex (u.cast hB1L.symm) := by
      have hU := hPos u.val u.isLt
      rw [ite_eq_left (huEq.le : u.val ≤ rep1)] at hU
      have hMod : (s0_1 + u.val + 1 + 9) % 10 = (s0_1 + u.val) % 10 := by omega
      exact (congrArg (fun idx => shellRing P1 ((⟨idx % 10, Nat.mod_lt idx (by decide)⟩ : Fin 10).cast hK0.symm)) (show s0_1 + u.val + 1 + 9 = (s0_1 + u.val) + 10 by omega)).trans
        (by dsimp [r1] at hU ⊢; convert hU using 2; exact Fin.ext (by dsimp; omega))
    have hNextR : shellRing P1 ((⟨(s0_1 + u.val + 1 + 1) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm) = B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm)) :=
      (hEI.2.2.2.2.2 (u.cast hB1L.symm) hPrevR.symm).symm
    have hCurR : shellRing P1 ((⟨(s0_1 + u.val + 1) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm) = r1 (u.val + 1) :=
      congrArg (fun idx => shellRing P1 ((⟨idx % 10, Nat.mod_lt idx (by decide)⟩ : Fin 10).cast hK0.symm)) (Nat.add_assoc s0_1 u.val 1)
    refine ⟨by change r1 (u.val + 1) ∈ pureShellSites D0; rw [hC, hG1.2.2.1]; exact Finset.mem_singleton_self _,
      P1.insideFace ((⟨(s0_1 + u.val + 1) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast
        ((centralPatch_size_eq_shellCount P1).trans hK0).symm), ?_⟩
    have hD := hEI.2.2.2.2.1; dsimp only at hD
    have hD' : dirE _ = _ := hD
    rw [hPrevR, hNextR, hCurR] at hD'
    exact hD'
  · rw [cRing_eq_shellRing_shift]; exact hPos u.val u.isLt

private lemma zeroFan194_close_of_align
    (h7Lt : 7 < cyclicDPAllPayloads.size)
    {data : Array Int} (hDec : (cyclicDPAllPayloads[7]'h7Lt).decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hCB : cert.B = 17) (hCE1 : cert.e1Flag = 1) (hCPsi : cert.psiMode = 0)
    (hCNo00 : cert.noOrd00 = 0) (hCGmc : cert.gmc = 4) (hCGmt : cert.gmt = 3)
    (hGbNil : cert.gBounds = [])
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (sk : Skel301) (hSkEq : cert.skels.getD skIdx default = sk)
    (hSkK : sk.K = 10)
    (hWF : checkSkel301D3WF sk cert.modeId = true)
    (D' : C30) (hT' : ResidualTarget D') (ha0' : attachedLeafCount D' = 0)
    (hM' : D'.m = 30) (hd3' : deepCount D' = 3)
    (hK' : shellCount D' = 10) (he1' : singleEarCount D' = 1) (hq0' : quadCapCount D' = 0)
    (hB17' : D'.B = 17) (hc1' : singlePocketCount D' = 1) (hc2' : doublePocketCount D' = 0)
    (hGC' : maxCoreFanDegree D' ≤ 3) (hGT0' : maxTipFanDegree D' = 0)
    (skShift : Nat)
    (alignC : D3CleanCoreAlign D' hT' ha0' sk cert.modeId (hK'.trans hSkK.symm) skShift hWF)
    (hEarHit : ∀ (e : Fin sk.ears.size),
      cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false)
        ⟨((sk.ears[e]).2 + sk.K - earFu0 sk cert.modeId % sk.K) % sk.K, Nat.mod_lt _ (by omega)⟩ ∈ singlePocketSites D') :
    False := by
  obtain ⟨kEar, hEar, word, tCut, rCut, cutPos, ⟨alignF⟩⟩ :=
    d3ExcisedGeomAlign_of_core D' hT' ha0' sk cert.modeId (hK'.trans hSkK.symm) skShift hWF he1' hq0' alignC
  let P' := cPatch D' hT' ha0'
  let cd' := extractSingleEarCutData D' hT' (canonicalCoreCover D' hT' ha0') P'
    (singleEar_oooBoundaryEdges_eq_of_cover D' hT' he1' hq0')
  have hKe : cd'.kEar = kEar := by
    have h1 := cd'.ooo_eq; rw [alignF.hOOO] at h1
    have hm : kEar ∈ ({boundaryPrev D' cd'.kEar, cd'.kEar} : Finset _) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine hm.elim (fun h => (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_not_next D' hEar ?_).elim) (·.symm)
    rw [h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D' cd'.kEar]; exact cd'.isSingle.1
  have hFBackEq : alignF.chordFace = cd'.fBack := by
    have hTC := alignF.hFanDir ⟨tCut, alignF.hTcutLt⟩ rCut alignF.hRcutLt
    have hDirBack := hTC.2.2; dsimp only at hDirBack; simp only [and_self, ↓reduceIte] at hDirBack
    have hPrevEq := hTC.1 ⟨rfl, rfl⟩; dsimp only at hPrevEq
    have h2 : ownerStep D' 2 (ownerPrev D' kEar) = D'.boundary.next kEar := by
      rw [show (2 : Nat) = 1 + 1 by rfl, ← ownerStep_add]
      have s1 : ownerStep D' 1 (ownerPrev D' kEar) = kEar := by
        show D'.boundary.next (ownerPrev D' kEar) = kEar
        rw [← boundaryPrev_eq_ownerPrev]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D' kEar
      rw [s1]; exact Fin.ext (by rw [ownerStep_val]; rfl)
    have hM1 : (D'.boundary.owner (ownerPrev D' kEar), D'.boundary.owner (D'.boundary.next kEar)) ∈ dirE alignF.chordFace := by
      have hP : ownerStep D' (if tCut = tCut ∧ rCut < rCut then rCut + 1 else rCut)
          (cBOf D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ((tCut + sk.K - 1) % sk.K)) =
          ownerPrev D' kEar := by simpa using hPrevEq
      simp only [lt_irrefl] at hDirBack hP
      rw [hP] at hDirBack
      have hM : (D'.boundary.owner (ownerPrev D' kEar), D'.boundary.owner (ownerStep D' 2 (ownerPrev D' kEar))) ∈ dirE alignF.chordFace := by
        rw [hDirBack]; simp
      rwa [h2] at hM
    have hM2 : (D'.boundary.owner (ownerPrev D' kEar), D'.boundary.owner (D'.boundary.next kEar)) ∈ dirE cd'.fBack := by
      unfold dirE; rw [cd'.fBack_dir, cd'.kPrev_eq, cd'.kNext_eq, hKe]; simp
    exact directed_edge_unique D'.normalizedCover alignF.chordFace cd'.fBack _ hM1 hM2
  have hSCutEq :
      cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false)
        ⟨tCut, alignF.hTcutLt⟩ = cd'.sCut := by
    have hTC := alignF.hFanDir ⟨tCut, alignF.hTcutLt⟩ rCut alignF.hRcutLt
    have hDirBack := hTC.2.2; dsimp only at hDirBack; simp only [and_self, ↓reduceIte] at hDirBack
    have hIn : cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false)
        ⟨tCut, alignF.hTcutLt⟩ ∈ alignF.chordFace.val :=
      (dirE_owners (f := alignF.chordFace) (b := D'.boundary.owner (ownerStep D' (if tCut = tCut ∧ rCut < rCut then rCut + 1 else rCut)
          (cBOf D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ((tCut + sk.K - 1) % sk.K))))
        (by change _ ∈ dirE _; rw [hDirBack]; simp)).1
    rw [hFBackEq, cd'.fBack_val] at hIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
    have hShT := cRing_shell D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false)
      ⟨tCut, alignF.hTcutLt⟩
    rcases hIn with h | h | h
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary cd'.kPrev) hShT).elim
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary cd'.kNext) hShT).elim
    · exact h
  have hWordEq (t : Nat) (ht : t < sk.K) :
      word.getD t 0 =
        fanDegree D' (cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩) +
        if t = tCut then 1 else 0 := by
    have hImg :
        shellBoundaryEdges D' (cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩) =
        ((Finset.univ : Finset (Fin (word.getD t 0))).filter (fun r => ¬(t = tCut ∧ r.val = rCut))).image
          (fun r => ownerStep D' (if t = tCut ∧ rCut < r.val then r.val + 1 else r.val)
            (cBOf D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ((t + sk.K - 1) % sk.K))) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hk
        have hap := (Finset.mem_filter.mp hk).2
        have hNotOOO : k ∉ oooBoundaryEdges D' := fun hm =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D') (Finset.mem_filter.mp hm).2
            (hap ▸ cRing_shell D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩)
        rw [alignF.hOOO, Finset.mem_insert, Finset.mem_singleton, not_or] at hNotOOO
        have hkMem : k ∈ ((Finset.univ : Finset (Fin D'.B)).erase kEar).erase (ownerPrev D' kEar) := by
          simp [boundaryPrev_eq_ownerPrev] at hNotOOO ⊢; exact ⟨hNotOOO.1, hNotOOO.2⟩
        obtain ⟨⟨tq, rq⟩, ⟨hnc, heq⟩, _⟩ := alignF.hSurvBndUniq k hkMem
        have hD := (alignF.hFanDir tq rq.val rq.isLt).2.2; rw [ite_eq_right hnc] at hD
        have hApQ : boundaryEdgeApex D' k =
            cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) tq := by
          have hMemA : cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) tq ∈
              (boundaryEdgeFace D' k).val :=
            (dirE_owners (f := boundaryEdgeFace D' k) (b := D'.boundary.owner (ownerStep D' (if tq.val = tCut ∧ rCut < rq.val then rq.val + 1 else rq.val)
                (cBOf D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ((tq.val + sk.K - 1) % sk.K))))
              (by change _ ∈ dirE _; rw [← heq, hD]; simp)).1
          rw [boundaryEdgeFace_val] at hMemA; simp only [Finset.mem_insert, Finset.mem_singleton] at hMemA
          rcases hMemA with h | h | h
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (cRing_shell D' hT' ha0' _ _ _)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (cRing_shell D' hT' ha0' _ _ _)).elim
          · exact h.symm
        have htEq : tq = ⟨t, ht⟩ :=
          cRing_inj D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) (hApQ.symm.trans hap)
        subst htEq
        exact ⟨rq, hnc, heq⟩
      · rintro ⟨r, hnc, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hD := (alignF.hFanDir ⟨t, ht⟩ r.val r.isLt).2.2; rw [ite_eq_right hnc] at hD
        have hMemA : cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩ ∈
            (boundaryEdgeFace D' _).val :=
          (dirE_owners (f := boundaryEdgeFace D' _) (b := D'.boundary.owner (ownerStep D' (if t = tCut ∧ rCut < r.val then r.val + 1 else r.val)
              (cBOf D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ((t + sk.K - 1) % sk.K))))
            (by change _ ∈ dirE _; rw [hD]; simp)).1
        rw [boundaryEdgeFace_val] at hMemA; simp only [Finset.mem_insert, Finset.mem_singleton] at hMemA
        rcases hMemA with h | h | h
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (cRing_shell D' hT' ha0' _ _ _)).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (h ▸ D'.boundary.owner_boundary _) (cRing_shell D' hT' ha0' _ _ _)).elim
        · exact h.symm
    have hCard :
        fanDegree D' (cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩) +
        (if t = tCut then 1 else 0) = word.getD t 0 := by
      rw [fanDegree, hImg, Finset.card_image_of_injOn (fun r1 hr1 r2 hr2 heq => by
        have hnc1 := (Finset.mem_filter.mp hr1).2; have hnc2 := (Finset.mem_filter.mp hr2).2
        have hNe := (alignF.hFanDir ⟨t, ht⟩ r1.val r1.isLt).2.1 hnc1
        let k1 := ownerStep D' (if t = tCut ∧ rCut < r1.val then r1.val + 1 else r1.val)
          (cBOf D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ((t + sk.K - 1) % sk.K))
        have hk1M : k1 ∈ ((Finset.univ : Finset (Fin D'.B)).erase kEar).erase (ownerPrev D' kEar) :=
          Finset.mem_erase.mpr ⟨hNe.2, Finset.mem_erase.mpr ⟨hNe.1, Finset.mem_univ _⟩⟩
        obtain ⟨_, _, hUniq⟩ := alignF.hSurvBndUniq k1 hk1M
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((hUniq ⟨⟨t, ht⟩, r1⟩ ⟨hnc1, rfl⟩).trans (hUniq ⟨⟨t, ht⟩, r2⟩ ⟨hnc2, heq.symm⟩).symm)).2)]
      by_cases hc : t = tCut
      · rw [hc]; simp only [true_and, ↓reduceIte]
        have hFE : (Finset.univ : Finset (Fin (word.getD tCut 0))).filter (fun r => ¬(r.val = rCut)) =
            Finset.univ.erase ⟨rCut, alignF.hRcutLt⟩ := by ext r; simp [Fin.ext_iff]
        rw [hFE, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have := alignF.hRcutLt; omega
      · simp only [hc, false_and, not_false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact hCard.symm
  have hAllLe3 (w : Fin D'.m) (hw : w ∈ ShellSites D') : fanDegree D' w ≤ 3 := by
    by_cases hSP : w ∈ singlePocketSites D'
    · exact (Finset.le_sup (f := fanDegree D') hSP).trans (by change maxTipFanDegree D' ≤ 3; omega)
    · exact (Finset.le_sup (f := fanDegree D') (Finset.mem_sdiff.mpr ⟨hw, hSP⟩)).trans hGC'
  have hCoreLe (t : Nat) (ht : t < sk.K) : word.getD t 0 ≤ cert.gmc := by
    rw [hCGmc, hWordEq t ht]
    have := hAllLe3 _ (cRing_shell D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩)
    split_ifs <;> omega
  have hG' := zeroFan194_ear_geometry D' hT' hM' hd3' hK' he1' hq0' ha0' hc2' hc1' hGT0'
    (extractD3BaseCycle D' hT' hM' hd3')
  have hTipBounds (t : Nat) (ht : t < sk.K) :
      let meta_ := mkSkelMeta301 sk cert.modeId
      let i := (earFu0 sk cert.modeId + t) % sk.K
      meta_.earFm.contains i = true → 1 ≤ word.getD t 0 ∧ word.getD t 0 ≤ cert.gmt := by
    intro meta_ i hC
    have hFm : i ∈ meta_.earFm := List.contains_iff_mem.mp hC
    have hMem : i ∈ sk.ears.toList.map (·.2) := by
      simp only [meta_, mkSkelMeta301, List.mem_map, Array.toList_map] at hFm
      obtain ⟨_, ⟨p, hp, rfl⟩, hpEq⟩ := hFm
      exact List.mem_map.mpr ⟨p, hp, hpEq⟩
    obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hMem
    obtain ⟨e, he, hE⟩ := List.getElem_of_mem hp
    have heA : e < sk.ears.size := by simpa using he
    have hSub : (sk.ears[e]'heA).2 = i := by
      have : (sk.ears[e]'heA) = p := by simpa using hE
      rw [this, hpf]
    have hRingEq :
        cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩ =
        cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false)
          ⟨((sk.ears[e]'heA).2 + sk.K - earFu0 sk cert.modeId % sk.K) % sk.K, Nat.mod_lt _ (by omega)⟩ := by
      congr 1; apply Fin.ext; rw [hSub]
      exact (add_mod_sub_cancel (by omega : 0 < sk.K) ht (s := earFu0 sk cert.modeId)).symm
    have hSP := hRingEq ▸ hEarHit ⟨e, heA⟩
    rw [hG'.2.1, Finset.mem_singleton] at hSP
    have htEq : t = tCut := congrArg Fin.val (cRing_inj D' hT' ha0' _ _ (hSP.trans hSCutEq.symm))
    have htCutLt' : tCut < sk.K := htEq ▸ ht
    have hW := hWordEq t ht
    have hCRingCut :
        cRing D' hT' ha0' (hK'.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false) ⟨t, ht⟩ = cd'.sCut := by
      convert hSCutEq using 2; exact Fin.ext htEq
    rw [hW, ite_eq_left htEq, hCRingCut, hG'.2.2.2.1, hCGmt]; omega
  have hGBounds (t : Nat) (_ : t < sk.K) :
      ∀ lo hi, cert.gBounds.find? (fun (j, _, _) => j == (earFu0 sk cert.modeId + t) % sk.K) =
        some ((earFu0 sk cert.modeId + t) % sk.K, lo, hi) →
        lo ≤ word.getD t 0 ∧ word.getD t 0 ≤ hi := fun _ _ hF => by rw [hGbNil] at hF; cases hF
  have hKF' : shellCount D' = (cert.skels.getD skIdx default).K := by rw [hSkEq]; exact hK'.trans hSkK.symm
  have hWFF' : checkSkel301D3WF (cert.skels.getD skIdx default) cert.modeId = true := by rw [hSkEq]; exact hWF
  have hGenA : ∀ (s1 s2 : Skel301) (hS : s1 = s2) (h1 : shellCount D' = s1.K) (h2 : shellCount D' = s2.K)
      (hW1 : checkSkel301D3WF s1 cert.modeId = true) (hW2 : checkSkel301D3WF s2 cert.modeId = true),
      D3ExcisedGeomAlign D' hT' ha0' s2 cert.modeId h2 skShift hW2 kEar hEar word tCut rCut cutPos →
      D3ExcisedGeomAlign D' hT' ha0' s1 cert.modeId h1 skShift hW1 kEar hEar word tCut rCut cutPos := by
    rintro _ _ rfl _ _ _ _ a; exact a
  exact cyclicDP_excisedEar_e1EdgeIdx_closed D' hT' ha0' he1' hq0' 7 h7Lt hDec hCert
    hCE1 (Or.inl hCPsi) (hB17'.trans hCB.symm) hSkLt hKF' skShift hWFF' kEar hEar word tCut rCut cutPos
    (hGenA _ _ hSkEq hKF' (hK'.trans hSkK.symm) hWFF' hWF alignF)
    (by simpa [hSkEq] using hCoreLe)
    (by simpa [hSkEq] using hTipBounds)
    (by simpa [hSkEq] using hGBounds)
    (fun h => absurd hCNo00 h)

private lemma zeroFan194_align_of_core
    (h7Lt : 7 < cyclicDPAllPayloads.size)
    {data : Array Int} (hDec : (cyclicDPAllPayloads[7]'h7Lt).decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hCB : cert.B = 17) (hCE1 : cert.e1Flag = 1) (hCPsi : cert.psiMode = 0)
    (hCNo00 : cert.noOrd00 = 0) (hCGmc : cert.gmc = 4) (hCGmt : cert.gmt = 3)
    (hGbNil : cert.gBounds = [])
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (sk : Skel301) (hSkEq : cert.skels.getD skIdx default = sk)
    (hSkKp : sk.Kp = 9) (hSkK : sk.K = 10) (hSkESz : sk.ears.size = 1) (hSkDDDSz : sk.dddEdgeNbrs.size = 1)
    (hWF : checkSkel301D3WF sk cert.modeId = true)
    (sh : Nat) (hShLt : sh < 9)
    (D0 : C30) (hT0 : ResidualTarget D0) (ha00 : attachedLeafCount D0 = 0)
    (hM0 : D0.m = 30) (hd30 : deepCount D0 = 3) (hK0 : shellCount D0 = 10)
    (he10 : singleEarCount D0 = 1) (hq00 : quadCapCount D0 = 0)
    (hB170 : D0.B = 17) (hc10 : singlePocketCount D0 = 1) (hc20 : doublePocketCount D0 = 0)
    (hGC0 : maxCoreFanDegree D0 ≤ 3) (hGT00 : maxTipFanDegree D0 = 0)
    (B1 : D3BaseCycle D0 hd30) (hB1L : B1.C.length = 9)
    (zB0 : Fin 3 ≃ {v : Fin D0.m // v ∈ DeepSites D0})
    (sig0 : D3CoreSig) (hSigL0 : sig0.length = 9)
    (hSigLt0 : ∀ x ∈ sig0, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3)
    (hMatch0 : ∀ u : Fin 9,
      let stU := B1.st (u.cast hB1L.symm); let (zU, eU) := sig0.getD u.val default
      stU.vR = (zB0 ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
      ∀ j (hj : j < stU.ddsF.length),
        stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zB0 ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
        stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zB0 ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val)
    (rep0 : Nat) (hRep0 : rep0 < 9) (s0_0 : Nat) (hS0_0 : s0_0 < 10)
    (_hR0 : canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨0, by decide⟩ = B1.C.vertex ⟨0, by omega⟩)
    (hEar0Pos : ∀ (u : Fin 9),
      let P1 := cPatch D0 hT0 ha00
      let r1 (k : Nat) := shellRing P1 ((⟨(s0_0 + k) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm)
      (u.val = rep0 → r1 (u.val + 1) ∈ pureShellSites D0 ∧
        ∃ fEar : D0.Face, dirE fEar =
          {(B1.C.vertex (u.cast hB1L.symm), r1 (u.val + 1)),
           (r1 (u.val + 1), B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm))),
           (B1.C.vertex (finRotate B1.C.length (u.cast hB1L.symm)), B1.C.vertex (u.cast hB1L.symm))}) ∧
      canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false
        ⟨if u.val ≤ rep0 then u.val else u.val + 1, by split_ifs <;> omega⟩ = B1.C.vertex (u.cast hB1L.symm))
    (hEM0 : sk.ears.toList.map (·.1) = [(rep0 + sh) % 9])
    (pk : Nat) (hPk : pk < 6)
    (hPE0 : d3PermEq (d3Perm3 pk) sig0 (d3RotSig (d3CoreOfSkel' sk) sh) = true)
    (hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size,
      let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
      let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} :=
        ((Fin.castOrderIso (skel301D3Props_of_wf hWF).hd).toEquiv.trans (p3Equiv pk).symm).trans zB0
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; omega)⟩).val
      ∃ g : D0.Face, g ∈ dddFaces D0 ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}) :
    False := by
  let P3 := skel301D3Props_of_wf hWF
  let corePos0 (u : Fin 9) : Nat := if u.val ≤ rep0 then u.val else u.val + 1
  have hCpLt (u : Fin 9) : corePos0 u < 10 := by dsimp [corePos0]; split_ifs <;> omega
  let skShift := (s0_0 + 10 - sk.i2f.getD sh 0) % 10
  let uShift := (9 - sh % 9) % 9
  have hSkEar0 : ∀ e : Fin sk.ears.size, (sk.ears[e]).1 = (rep0 + sh) % 9 := fun e => by
    have hSzPos : 0 < sk.ears.size := by omega
    have h0 : e.val = 0 := by omega
    have hHead := congrArg (fun l => l.getD 0 0) hEM0
    rw [List.getD_eq_getElem _ _ (by simp; exact hSzPos), List.getElem_map, Array.getElem_toList,
        List.getD_cons_zero] at hHead
    simpa [h0] using hHead
  have hEarIff (v : Nat) : v ∈ sk.ears.toList.map (·.1) ↔ v = (rep0 + sh) % 9 := by
    rw [hEM0]; simp
  have hSkStep (v : Nat) (hv : v < 9) :
      (sk.i2f.getD ((v + 1) % 9) 0 + 10 - sk.i2f.getD v 0) % 10 =
        if v = (rep0 + sh) % 9 then 2 else 1 := by
    by_cases hIn : v = (rep0 + sh) % 9
    · rw [ite_eq_left hIn]
      have hM : v ∈ sk.ears.toList.map (·.1) := (hEarIff v).mpr hIn
      obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hM
      have hES := P3.hEars p hp
      have hP1Lt : p.1 < sk.Kp := hES.1
      rw [hSkKp, hSkK] at hES
      rw [← hpf, hES.2.2, hES.2.1]
      have hL : sk.i2f.getD p.1 0 < 10 := hSkK ▸ P3.hI2fLt p.1 hP1Lt
      have h1 := add_mod_sub_cancel (by decide : 0 < 10) (by decide : 2 < 10) (s := sk.i2f.getD p.1 0)
      rw [Nat.mod_eq_of_lt hL] at h1
      simpa only [Nat.mod_add_mod, Nat.add_assoc] using h1
    · rw [ite_eq_right hIn]
      have hFm : (sk.i2f.getD v 0 + 1) % 10 ∉ sk.ears.toList.map (·.2) := fun hm => by
        obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
        have hES := P3.hEars p hp
        have hP1Lt : p.1 < sk.Kp := hES.1
        rw [hSkKp, hSkK] at hES
        have hEqI : sk.i2f.getD p.1 0 = sk.i2f.getD v 0 := by
          have hSub1 (a : Nat) (ha : a < 10) : ((a + 1) % 10 + 10 - 1) % 10 = a := by omega
          have := congrArg (fun x => (x + 10 - 1) % 10) (hES.2.1.symm.trans hpf)
          rwa [hSub1 _ (hSkK ▸ P3.hI2fLt p.1 hP1Lt), hSub1 _ (hSkK ▸ P3.hI2fLt v (hSkKp ▸ hv))] at this
        have hEqR : p.1 = v := by
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
            [exact Nat.ne_of_lt (P3.hI2fMono _ _ h (hSkKp ▸ hv)) hEqI;
             exact Nat.ne_of_gt (P3.hI2fMono _ _ h hP1Lt) hEqI]
        exact hIn ((hEarIff v).mp (hEqR ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hNT : (sk.ears.toList.map (·.2)).contains ((sk.i2f.getD v 0 + 1) % 10) = false :=
        Bool.eq_false_iff.mpr fun hc => hFm (List.contains_iff_mem.mp hc)
      obtain ⟨u2, hu2, hu2E⟩ := P3.hI2fSurj ((sk.i2f.getD v 0 + 1) % 10)
        (by rw [hSkK]; exact Nat.mod_lt _ (by decide)) hNT
      rw [hSkKp] at hu2
      have hu2Eq : u2 = (v + 1) % 9 := by
        by_cases hw : v + 1 < 9
        · rw [Nat.mod_eq_of_lt hw]
          have hgt : sk.i2f.getD v 0 < sk.i2f.getD (v + 1) 0 := P3.hI2fMono v (v + 1) (by omega) (hSkKp ▸ hw)
          have hLtK : sk.i2f.getD v 0 + 1 < 10 := by have := hSkK ▸ P3.hI2fLt (v + 1) (hSkKp ▸ hw); omega
          rw [Nat.mod_eq_of_lt hLtK] at hu2E
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h
          · have := if h0 : u2 = v then h0 ▸ le_rfl else (P3.hI2fMono u2 v (by omega) (hSkKp ▸ hv)).le; omega
          · have := P3.hI2fMono (v + 1) u2 h (hSkKp ▸ hu2); omega
        · rw [show v + 1 = 9 by omega, Nat.mod_self]
          have hMax : sk.i2f.getD v 0 + 1 = 10 := by
            by_contra hlt
            have hLtK : sk.i2f.getD v 0 + 1 < 10 := by have := hSkK ▸ P3.hI2fLt v (hSkKp ▸ hv); omega
            rw [Nat.mod_eq_of_lt hLtK] at hu2E
            have := if h0 : u2 = v then h0 ▸ le_rfl else (P3.hI2fMono u2 v (by omega) (hSkKp ▸ hv)).le; omega
          rw [hMax, Nat.mod_self] at hu2E
          by_contra hn0; have := P3.hI2fMono 0 u2 (by omega) (hSkKp ▸ hu2); omega
      rw [← hu2Eq, hu2E]
      have hL : sk.i2f.getD v 0 < 10 := hSkK ▸ P3.hI2fLt v (hSkKp ▸ hv)
      have h1 := add_mod_sub_cancel (by decide : 0 < 10) (by decide : 1 < 10) (s := sk.i2f.getD v 0)
      rwa [Nat.mod_eq_of_lt hL] at h1
  let posSk (u : Nat) : Nat := (sk.i2f.getD ((sh + u) % 9) 0 + 10 - sk.i2f.getD sh 0) % 10
  have hPosEq (u : Nat) (hu : u < 9) : posSk u = corePos0 ⟨u, hu⟩ := by
    induction u with
    | zero =>
      simp [posSk, corePos0, Nat.mod_eq_of_lt hShLt]
    | succ m ih =>
      have hPrev := ih (by omega)
      have hStepD : corePos0 ⟨m + 1, hu⟩ = corePos0 ⟨m, by omega⟩ + (if m = rep0 then 2 else 1) := by
        dsimp [corePos0]; split_ifs <;> omega
      have hStepS := hSkStep ((sh + m) % 9) (Nat.mod_lt _ (by decide))
      have hIff : ((sh + m) % 9 = (rep0 + sh) % 9) ↔ m = rep0 := by
        constructor
        · intro h; omega
        · intro h; subst h; rw [Nat.add_comm]
      have hS1 : ((sh + m) % 9 + 1) % 9 = (sh + (m + 1)) % 9 := by rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hS1] at hStepS
      have hAdd : posSk (m + 1) = (posSk m + (if m = rep0 then 2 else 1)) % 10 := by
        have hIfEq : (if (sh + m) % 9 = (rep0 + sh) % 9 then 2 else 1) = (if m = rep0 then 2 else 1) :=
          if_congr hIff rfl rfl
        rw [hIfEq] at hStepS
        have hSum : (posSk m + (sk.i2f.getD ((sh + (m + 1)) % 9) 0 + 10 - sk.i2f.getD ((sh + m) % 9) 0) % 10) % 10 = posSk (m + 1) := by
          dsimp [posSk]
          have hL0 : sk.i2f.getD sh 0 < 10 := hSkK ▸ P3.hI2fLt sh (hSkKp ▸ hShLt)
          have hL1 : sk.i2f.getD ((sh + m) % 9) 0 < 10 := hSkK ▸ P3.hI2fLt ((sh + m) % 9) (show (sh + m) % 9 < sk.Kp by rw [hSkKp]; exact Nat.mod_lt _ (by decide))
          have hL2 : sk.i2f.getD ((sh + (m + 1)) % 9) 0 < 10 := hSkK ▸ P3.hI2fLt ((sh + (m + 1)) % 9) (show (sh + (m + 1)) % 9 < sk.Kp by rw [hSkKp]; exact Nat.mod_lt _ (by decide))
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
              show sk.i2f.getD ((sh + m) % 9) 0 + 10 - sk.i2f.getD sh 0 +
                (sk.i2f.getD ((sh + (m + 1)) % 9) 0 + 10 - sk.i2f.getD ((sh + m) % 9) 0) =
                (sk.i2f.getD ((sh + (m + 1)) % 9) 0 + 10 - sk.i2f.getD sh 0) + 10 by omega,
              Nat.add_mod_right]
        rw [← hSum, hStepS]
      rw [hAdd, hPrev, ← hStepD, Nat.mod_eq_of_lt (hCpLt ⟨m + 1, hu⟩)]
  have hI2fShift (v : Fin sk.Kp) :
      canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false
        ⟨sk.i2f.getD v.val 0, P3.hI2fLt v.val v.isLt⟩ =
      B1.C.vertex ⟨(uShift + v.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ := by
    let u : Nat := (uShift + v.val) % 9
    have huLt : u < 9 := Nat.mod_lt _ (by decide)
    have hVLt9 : v.val < 9 := hSkKp ▸ v.isLt
    have hVeq : (sh + u) % 9 = v.val := by
      have hE : u = (v.val + 9 - sh) % 9 := by
        dsimp [u, uShift]; rw [Nat.mod_eq_of_lt hShLt]
        by_cases hs0 : sh = 0
        · simp [hs0]
        · rw [Nat.mod_eq_of_lt (by omega : 9 - sh < 9), show 9 - sh + v.val = v.val + 9 - sh by omega]
      rw [hE]
      have hM := mod_add_sub_eq (by decide : 0 < 9) hVLt9 (s := sh)
      simpa only [Nat.mod_eq_of_lt hShLt] using hM
    have hP := hPosEq u huLt; dsimp [posSk] at hP; rw [hVeq] at hP
    have hEqR : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false
          ⟨sk.i2f.getD v.val 0, P3.hI2fLt v.val v.isLt⟩ =
        canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨corePos0 ⟨u, huLt⟩, hCpLt ⟨u, huLt⟩⟩ := by
      rw [cRing_eq_shellRing_shift D0 hT0 ha00 (hK0.trans hSkK.symm) skShift _ _,
          cRing_eq_shellRing_shift D0 hT0 ha00 hK0 s0_0 _ _]
      congr 1; apply Fin.ext; dsimp [Fin.val_cast, skShift]
      have hL0 : sk.i2f.getD sh 0 < 10 := hSkK ▸ P3.hI2fLt sh (hSkKp ▸ hShLt)
      have hLv : sk.i2f.getD v.val 0 < 10 := hSkK ▸ P3.hI2fLt v.val v.isLt
      rw [hSkK, ← hP, Nat.add_mod ((s0_0 + 10 - sk.i2f.getD sh 0) % 10) _ 10, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod s0_0 _ 10, Nat.mod_mod, ← Nat.add_mod,
          show s0_0 + 10 - sk.i2f.getD sh 0 + sk.i2f.getD v.val 0 =
            s0_0 + (sk.i2f.getD v.val 0 + 10 - sk.i2f.getD sh 0) by omega]
    rw [hEqR, (hEar0Pos ⟨u, huLt⟩).2]; congr 1; exact Fin.ext (by simp [u, hB1L])
  let deepBij : Fin sk.d ≃ {v : Fin D0.m // v ∈ DeepSites D0} :=
    ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zB0
  have hZEq (k1 k2 : Nat) (hk1 : k1 < 3) (hEqP : d3Perm3 pk k1 = k2) :
      (zB0 ⟨k1, hk1⟩).val = (deepBij ⟨k2 % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val := by
    have hLt := d3Perm3_lt pk k1 hk1
    dsimp [deepBij]; symm; congr 1
    exact congrArg zB0 ((p3Equiv pk).injective (by
      rw [(p3Equiv pk).apply_symm_apply]; exact Fin.ext (by
        change k2 % sk.d = (p3Equiv pk ⟨k1, hk1⟩).val
        rw [P3.hd, p3Equiv_val hPk hk1, ← hEqP, Nat.mod_eq_of_lt hLt])))
  have hPE : ∀ i < sig0.length,
      let (z1, e1) := sig0.getD i default
      let (z2, e2) := (d3RotSig (d3CoreOfSkel' sk) sh).getD i default
      d3Perm3 pk z1 = z2 ∧ e1.map (fun (a, b) => (d3Perm3 pk a, d3Perm3 pk b)) = e2 := by
    unfold d3PermEq at hPE0
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hPE0
    exact hPE0.2
  have hUOf (i : Fin sk.Kp) :
      let uK := (uShift + i.val) % 9
      (sh + uK) % 9 = i.val ∧
      (d3RotSig (d3CoreOfSkel' sk) sh).getD uK default = (d3CoreOfSkel' sk).getD i.val default := by
    intro uK
    have hSL : (d3CoreOfSkel' sk).length = 9 := by simp [d3CoreOfSkel']; exact hSkKp
    have h1 : (sh + uK) % 9 = i.val := by
      have hE : uK = (i.val + 9 - sh) % 9 := by
        dsimp [uK, uShift]; rw [Nat.mod_eq_of_lt hShLt]
        by_cases hs0 : sh = 0
        · simp [hs0]
        · rw [Nat.mod_eq_of_lt (by omega : 9 - sh < 9), show 9 - sh + i.val = i.val + 9 - sh by omega]
      rw [hE]; simpa only [Nat.mod_eq_of_lt hShLt] using mod_add_sub_eq (by decide : 0 < 9) (hSkKp ▸ i.isLt) (s := sh)
    have hG := d3RotSig_getD (d3CoreOfSkel' sk) sh uK (by rw [hSL]; exact hShLt) (by rw [hSL]; exact Nat.mod_lt _ (by decide))
    rw [hSL, h1] at hG; exact ⟨h1, hG⟩
  have hSkCoreGet (i : Fin sk.Kp) :
      (d3CoreOfSkel' sk).getD i.val default =
      (sk.dssDeep.getD i.val 0, (sk.sddEdgeNbrs.getD (sk.i2f.getD i.val 0) #[]).map fun (a, b, _, _, _) => (a, b)) := by
    unfold d3CoreOfSkel'
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
  have hEarPosAt (e : Fin sk.ears.size) :
      let (repE, fm) := sk.ears[e]
      repE = (rep0 + sh) % 9 ∧
      canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false
        ⟨fm % sk.K, Nat.mod_lt _ (by omega)⟩ =
      canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(rep0 + 1) % 10, Nat.mod_lt _ (by decide)⟩ := by
    rcases hEp : sk.ears[e] with ⟨repE, fm⟩; dsimp only
    have hRepEq : repE = (rep0 + sh) % 9 := by have := hSkEar0 e; rw [hEp] at this; exact this
    have hES := P3.hEars (repE, fm) (hEp ▸ Array.getElem_mem_toList e.isLt)
    dsimp only at hES
    have hRepLtK : repE < sk.Kp := hES.1
    rw [hSkKp, hSkK] at hES
    refine ⟨hRepEq, ?_⟩
    have hShU : (sh + rep0) % 9 = repE := by rw [hRepEq, Nat.add_comm]
    have hPosR := hPosEq rep0 hRep0; dsimp [posSk, corePos0] at hPosR
    rw [hShU, ite_eq_left le_rfl] at hPosR
    rw [cRing_eq_shellRing_shift D0 hT0 ha00 (hK0.trans hSkK.symm) skShift _ _,
        cRing_eq_shellRing_shift D0 hT0 ha00 hK0 s0_0 _ _]
    congr 1; apply Fin.ext; dsimp [Fin.val_cast, skShift]
    have hL0 : sk.i2f.getD sh 0 < 10 := hSkK ▸ P3.hI2fLt sh (hSkKp ▸ hShLt)
    have hLr : sk.i2f.getD repE 0 < 10 := hSkK ▸ P3.hI2fLt repE hRepLtK
    rw [hSkK, hES.2.1, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), ← hPosR]
    omega
  let earF (e : Fin sk.ears.size) : D0.Face := Classical.choose ((hEar0Pos ⟨rep0, hRep0⟩).1 rfl).2
  have hEarDir (e : Fin sk.ears.size) : let (repE, fm) := sk.ears[e]
      let sAt idx := canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false
        ⟨idx % sk.K, Nat.mod_lt _ (by omega)⟩
      dirE (earF e) = {(sAt (sk.i2f.getD repE 0), sAt fm),
        (sAt fm, sAt (sk.i2f.getD ((repE + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((repE + 1) % sk.Kp) 0), sAt (sk.i2f.getD repE 0))} := by
    rcases hEp : sk.ears[e] with ⟨repE, fm⟩; dsimp only
    have hES := P3.hEars (repE, fm) (hEp ▸ Array.getElem_mem_toList e.isLt)
    have hEP := hEarPosAt e; rw [hEp] at hEP; dsimp only at hEP
    have hSp := Classical.choose_spec ((hEar0Pos ⟨rep0, hRep0⟩).1 rfl).2
    have hURep : (uShift + repE) % 9 = rep0 := by
      rw [hEP.1]; dsimp [uShift]; rw [Nat.mod_eq_of_lt hShLt]; omega
    have hS1 : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false ⟨sk.i2f.getD repE 0 % sk.K, Nat.mod_lt _ (by omega)⟩ =
        B1.C.vertex ((Fin.mk rep0 hRep0).cast hB1L.symm) := by
      have := hI2fShift ⟨repE, hES.1⟩
      have hEqF : (⟨sk.i2f.getD repE 0 % sk.K, Nat.mod_lt _ (by omega)⟩ : Fin sk.K) =
          ⟨sk.i2f.getD repE 0, P3.hI2fLt repE hES.1⟩ := Fin.ext (Nat.mod_eq_of_lt (P3.hI2fLt repE hES.1))
      rw [hEqF, this]
      congr 1; exact Fin.ext (by dsimp; rw [hB1L]; exact hURep)
    have hS2 : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false ⟨sk.i2f.getD ((repE + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ (by omega)⟩ =
        B1.C.vertex (finRotate B1.C.length ((Fin.mk rep0 hRep0).cast hB1L.symm)) := by
      have := hI2fShift ⟨(repE + 1) % sk.Kp, Nat.mod_lt _ (by omega)⟩
      have hEqF : (⟨sk.i2f.getD ((repE + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ (by omega)⟩ : Fin sk.K) =
          ⟨sk.i2f.getD ((repE + 1) % sk.Kp) 0, P3.hI2fLt _ (Nat.mod_lt _ (by omega))⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (P3.hI2fLt _ (Nat.mod_lt _ (by omega))))
      rw [hEqF, this]
      congr 1; apply Fin.ext; rw [finRotate_val]; dsimp; rw [hB1L, hSkKp]
      dsimp [uShift] at hURep ⊢; omega
    have hSFm : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false ⟨fm % sk.K, Nat.mod_lt _ (by omega)⟩ =
        shellRing (cPatch D0 hT0 ha00) ((⟨(s0_0 + (rep0 + 1)) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm) := by
      rw [hEP.2, cRing_eq_shellRing_shift D0 hT0 ha00 hK0 s0_0 _ _]
      congr 1; exact Fin.ext (by dsimp; rw [Nat.add_mod s0_0, Nat.mod_mod, ← Nat.add_mod])
    exact hSp.trans (by rw [hS1, hS2, hSFm])
  have hEarInj : Function.Injective earF := fun e1 e2 _ => Fin.ext (by have := e1.isLt; have := e2.isLt; omega)
  have hStEq (i1 i2 : Fin B1.C.length) (h : i1 = i2) :
      (B1.st i1).ddsF = (B1.st i2).ddsF ∧ (B1.st i1).ddsV = (B1.st i2).ddsV ∧ (B1.st i1).vR = (B1.st i2).vR := by
    subst h; exact ⟨rfl, rfl, rfl⟩
  let align : D3CleanCoreAlign D0 hT0 ha00 sk cert.modeId (hK0.trans hSkK.symm) skShift hWF :=
    d3CleanCoreAlign_of_base D0 hT0 ha00 hd30 hK0 B1 sk cert.modeId hSkK.symm skShift hWF deepBij uShift
      hI2fShift (hB1L.trans hSkKp.symm)
      (fun u => by
        let uK := (uShift + u.val) % 9
        have huKLt : uK < 9 := Nat.mod_lt _ (by decide)
        have hP := hPE uK (by rw [hSigL0]; exact huKLt)
        dsimp only at hP
        rw [(hUOf u).2, hSkCoreGet u] at hP
        have hM := hMatch0 ⟨uK, huKLt⟩
        have hSE := hStEq (Fin.cast hB1L.symm ⟨uK, huKLt⟩)
          ⟨(uShift + u.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ (Fin.ext (by simp [uK, hB1L]))
        rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hM hP; dsimp only at hM hP
        have hSzEq : eU.size = (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).size := by
          have := congrArg Array.size hP.2; simpa using this
        refine ⟨(congrArg List.length hSE.1).symm.trans (hM.2.1.trans hSzEq), fun j hj => ?_⟩
        have hj0 : j < (B1.st (Fin.cast hB1L.symm ⟨uK, huKLt⟩)).ddsF.length := by rw [hSE.1]; exact hj
        have hjS : j < (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).size := by omega
        have hjE : j < eU.size := by omega
        have hPairJ := congrArg (fun a : Array (Nat × Nat) => a.getD j default) hP.2
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < (eU.map _).size by simpa using hjE),
          Array.getElem_map, Option.getD_some] at hPairJ
        rcases hSx : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).getD j default with ⟨du, dv, fd, fsv, fsu⟩
        have hPairJ' : (d3Perm3 pk (eU[j]'hjE).1, d3Perm3 pk (eU[j]'hjE).2) = (du, dv) := by
          have hS' : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[])[j]'hjS = (du, dv, fd, fsv, fsu) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjS, Option.getD_some] at hSx; exact hSx
          have hIdx : (sk.sddEdgeNbrs[sk.i2f[u.val]?.getD 0]?.getD #[])[j]? = some (du, dv, fd, fsv, fsu) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjS, Option.getD_some] at hSx
            rw [Array.getElem?_eq_getElem (by simpa [Array.getD_eq_getD_getElem?] using hjS)]
            exact congrArg some (by simpa [Array.getD_eq_getD_getElem?] using hSx)
          simp only [Array.getElem?_map, hIdx, Option.map_some, Option.getD_some] at hPairJ
          exact hPairJ
        simp only [Prod.mk.injEq] at hPairJ'
        have hmJ := hM.2.2 j hj0; rw [show eU.getD j default = eU[j]'hjE by simp [Array.getD, hjE]] at hmJ
        have hMemS : sig0.getD uK default ∈ sig0 := by
          rw [List.getD_eq_getElem _ _ (by rw [hSigL0]; exact huKLt)]; exact List.getElem_mem _
        rw [hG] at hMemS
        have hD1 := ((hSigLt0 _ hMemS).2 _ (Array.getElem_mem_toList hjE)).1
        have hD2 := ((hSigLt0 _ hMemS).2 _ (Array.getElem_mem_toList hjE)).2
        have hVGet {l1 l2 : List (Fin D0.m)} (he : l1 = l2) {k : Nat} (hk1 : k < l1.length) (hk2 : k < l2.length) :
            l1[k]'hk1 = l2[k]'hk2 := by subst he; rfl
        exact ⟨(hVGet hSE.2.1.symm _ _).trans (hmJ.1.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt hD1]; exact hPairJ'.1))),
               (hVGet hSE.2.1.symm _ _).trans (hmJ.2.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt hD2]; exact hPairJ'.2)))⟩)
      (fun u => by
        let uK := (uShift + u.val) % 9
        have huKLt : uK < 9 := Nat.mod_lt _ (by decide)
        have hP := hPE uK (by rw [hSigL0]; exact huKLt)
        dsimp only at hP
        rw [(hUOf u).2, hSkCoreGet u] at hP
        have hM := hMatch0 ⟨uK, huKLt⟩
        have hSE := hStEq (Fin.cast hB1L.symm ⟨uK, huKLt⟩)
          ⟨(uShift + u.val) % B1.C.length, Nat.mod_lt _ B1.C.length_pos⟩ (Fin.ext (by simp [uK, hB1L]))
        rcases hG : sig0.getD uK default with ⟨zU, eU⟩; rw [hG] at hM hP; dsimp only at hM hP
        have hMemS : sig0.getD uK default ∈ sig0 := by
          rw [List.getD_eq_getElem _ _ (by rw [hSigL0]; exact huKLt)]; exact List.getElem_mem _
        rw [hG] at hMemS
        exact hSE.2.2.symm.trans (hM.1.trans (hZEq _ _ (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_eq_of_lt (hSigLt0 _ hMemS).1]; exact hP.1))))
      hDDD0 (fun h0 => by omega) earF hEarDir hEarInj
  have hEarHit : ∀ e : Fin sk.ears.size,
      cRing D0 hT0 ha00 (hK0.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false)
        ⟨((sk.ears[e]).2 + sk.K - earFu0 sk cert.modeId % sk.K) % sk.K, Nat.mod_lt _ (by omega)⟩ ∈ singlePocketSites D0 := by
    intro e
    have hEP := hEarPosAt e
    have hP1 := ((hEar0Pos ⟨rep0, hRep0⟩).1 rfl).1
    have hG1 := zeroFan194_ear_geometry D0 hT0 hM0 hd30 hK0 he10 hq00 ha00 hc20 hc10 hGT00 B1
    have hEqR : cRing D0 hT0 ha00 (hK0.trans hSkK.symm) (dpShift sk.K (earFu0 sk cert.modeId) skShift false)
        ⟨((sk.ears[e]).2 + sk.K - earFu0 sk cert.modeId % sk.K) % sk.K, Nat.mod_lt _ (by omega)⟩ =
        canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false ⟨(sk.ears[e]).2 % sk.K, Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [cRing, DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing, canonicalDihedralRing, dihedralShellIdx, dpShift]
      congr 1; exact Fin.ext (by dsimp [Fin.val_cast, Fin.getElem_fin]; rw [hSkK]; omega)
    have hEP2 : canonicalDihedralRing D0 hT0 ha00 (hK0.trans hSkK.symm) skShift false ⟨(sk.ears[e]).2 % sk.K, Nat.mod_lt _ (by omega)⟩ =
        canonicalDihedralRing D0 hT0 ha00 hK0 s0_0 false ⟨(rep0 + 1) % 10, Nat.mod_lt _ (by decide)⟩ := hEP.2
    rw [hEqR, hEP2, cRing_eq_shellRing_shift]
    have hPure : pureShellSites D0 = singlePocketSites D0 := hG1.2.2.1.trans hG1.2.1.symm
    have hM' : shellRing (cPatch D0 hT0 ha00) ((⟨(s0_0 + (rep0 + 1)) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm) ∈ singlePocketSites D0 :=
      hPure ▸ hP1
    have hIdxEq : (⟨(s0_0 + (rep0 + 1) % 10) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm =
        (⟨(s0_0 + (rep0 + 1)) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK0.symm := by
      apply Fin.ext; dsimp; omega
    rwa [hIdxEq]
  exact zeroFan194_close_of_align h7Lt hDec hCert hCB hCE1 hCPsi hCNo00 hCGmc hCGmt hGbNil hSkLt sk hSkEq hSkK hWF
    D0 hT0 ha00 hM0 hd30 hK0 he10 hq00 hB170 hc10 hc20 hGC0 hGT00 skShift align hEarHit

set_option maxHeartbeats 600000 in
/-- Closure of `ZeroFanFd194ExclCase D → False` via `cyclicDPAllPayloads[7]` (`md[79]`). -/
theorem zeroFanFd194ExclCase_closed
    (D : C30) (hT : ResidualTarget D) (hC : ZeroFanFd194ExclCase D) : False := by
  classical
  obtain ⟨hm30, hB17, hK10, hd3, he1, hq0, ha0, hc2, hc1, hf1, hgC3, hgT0, hEuler, hEx⟩ := hC
  have hF1 : (dddFaces D).card = 1 := by
    have hEq : dddFaces D = DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces D := by
      ext f; simp only [dddFaces, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h3 x hx; by_contra hxn
        have hSub : f.val ∩ DeepSites D ⊂ f.val := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun he => hxn (Finset.mem_inter.mp (he.symm ▸ hx)).2⟩
        have := Finset.card_lt_card hSub; have := f.card; omega
      · intro hS; rw [Finset.inter_eq_left.mpr hS, f.card]
    rw [hEq]; exact hf1
  let B0 := extractD3BaseCycle D hT hm30 hd3
  have hG0 := zeroFan194_ear_geometry D hT hm30 hd3 hK10 he1 hq0 ha0 hc2 hc1 hgT0 B0
  have hB0L : B0.C.length = 9 := hG0.1
  obtain ⟨fDDD, hfDDD⟩ := Finset.card_pos.mp (by omega : 0 < (dddFaces D).card)
  have hSum3 : (∑ i : Fin B0.C.length, (B0.st i).ddsF.length) = 3 := by
    rw [B0.hSumDds]; have := B0.hEulerD; omega
  have hLe1 (i : Fin B0.C.length) : (B0.st i).ddsF.length ≤ 1 :=
    d3_f1_step_len_le_one D hd3 (B0.hS i) (B0.st i) hfDDD
  let ones := Finset.univ.filter fun i : Fin B0.C.length => (B0.st i).ddsF.length = 1
  have hOnesC : ones.card = 3 := by
    have hEq : ∑ i : Fin B0.C.length, (B0.st i).ddsF.length = ∑ i : Fin B0.C.length, if i ∈ ones then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by
        have := hLe1 i
        by_cases h1 : (B0.st i).ddsF.length = 1
        · simp [ones, h1]
        · simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, h1, ↓reduceIte]; omega
    rw [hEq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter] at hSum3; exact hSum3
  have hDeepCard : (DeepSites D).card = 3 := (DeepSites_card D).trans hd3
  have hDD2 (z : Fin D.m) (hz : z ∈ DeepSites D) : deepDegree D z = 2 := by
    unfold deepDegree
    have hEq : neighbors D.center z ∩ DeepSites D = (DeepSites D).erase z := by
      ext w; simp only [Finset.mem_inter, mem_neighbors, Finset.mem_erase]
      refine ⟨fun ⟨ha, hw⟩ => ⟨ha.1.symm, hw⟩, fun ⟨hn, hw⟩ => ⟨adjacent_of_face D fDDD hn.symm
        ((Finset.eq_of_subset_of_card_le ((mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [hDeepCard, fDDD.card])).symm ▸ hz)
        ((Finset.eq_of_subset_of_card_le ((mem_dddFaces_iff D fDDD).mp hfDDD) (by rw [hDeepCard, fDDD.card])).symm ▸ hw), hw⟩⟩
    rw [hEq, Finset.card_erase_of_mem hz, hDeepCard]
  have hDegEq (z : Fin D.m) (hz : z ∈ DeepSites D) : siteDegree D z = shellNeighborDegree D z + 2 := by
    unfold siteDegree shellNeighborDegree
    have hS' : neighbors D.center z ⊆ D.interiorSites := fun w hw =>
      (site_trichotomy D w).elim (fun hb => (not_adj_bnd_deep' D hz hb (mem_neighbors.mp hw)).elim)
        (fun hs => hs.elim (fun h => ShellSites_subset_interior D h) (fun h => DeepSites_subset_interior D h))
    have hU := Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_shell_deep D).symm) :
      Disjoint (neighbors D.center z ∩ DeepSites D) (neighbors D.center z ∩ ShellSites D))
    rw [← Finset.inter_union_distrib_left, Finset.union_comm, shell_union_deep_eq_interior D,
        Finset.inter_eq_left.mpr hS'] at hU
    have := hDD2 z hz; unfold deepDegree at this; omega
  have hStepEnds (i : Fin B0.C.length) (r : Nat) (hr : r < (B0.st i).ddsF.length) :
      (r = 0 → (B0.st i).ddsV[r]'(by rw [(B0.st i).hLen]; omega) = (B0.st i).vL) ∧
      (r + 1 = (B0.st i).ddsF.length → (B0.st i).ddsV[r + 1]'(by rw [(B0.st i).hLen]; omega) = (B0.st i).vR) := by
    have ha := (B0.st i).ddsV_head; have hb := (B0.st i).ddsV_last; have hl := (B0.st i).hLen
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · subst h0; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha; exact Option.some.inj ha
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      simpa [show (B0.st i).ddsV.length - 1 = r + 1 by omega] using hb
  have hVL_eq_vR (i : Fin B0.C.length) (h0 : (B0.st i).ddsF.length = 0) : (B0.st i).vL = (B0.st i).vR := by
    have hl : (B0.st i).ddsV.length = 1 := by rw [(B0.st i).hLen, h0]
    have ha := (B0.st i).ddsV_head; have hb := (B0.st i).ddsV_last
    cases hv : (B0.st i).ddsV with
    | nil => simp [hv] at hl
    | cons x xs => cases xs with
      | nil => rw [hv] at ha hb; simp at ha hb; exact ha.symm.trans hb
      | cons _ _ => simp [hv] at hl
  have hMemV0 (i : Fin B0.C.length) (h0 : (B0.st i).ddsF.length = 0) (z : Fin D.m) :
      z ∈ (B0.st i).ddsV ↔ z = (B0.st i).vL := by
    have ha := (B0.st i).ddsV_head; have hl : (B0.st i).ddsV.length = 1 := by rw [(B0.st i).hLen, h0]
    cases hv : (B0.st i).ddsV with
    | nil => simp [hv] at hl
    | cons x xs => cases xs with
      | nil => rw [hv] at ha; simp at ha; simp [ha]
      | cons _ _ => simp [hv] at hl
  have hMemV1 (i : Fin B0.C.length) (h1 : (B0.st i).ddsF.length = 1) (z : Fin D.m) :
      z ∈ (B0.st i).ddsV ↔ z = (B0.st i).vL ∨ z = (B0.st i).vR := by
    have ha := (B0.st i).ddsV_head; have hb := (B0.st i).ddsV_last
    have hl : (B0.st i).ddsV.length = 2 := by rw [(B0.st i).hLen, h1]
    cases hv : (B0.st i).ddsV with
    | nil => simp [hv] at hl
    | cons x xs => cases xs with
      | nil => simp [hv] at hl
      | cons y ys => cases ys with
        | nil => rw [hv] at ha hb; simp at ha hb; simp [ha, hb]
        | cons _ _ => simp [hv] at hl
  obtain ⟨p0Fin, hp0M⟩ := Finset.card_pos.mp (by omega : 0 < ones.card)
  let shIdx (u : Nat) : Fin B0.C.length := ⟨(p0Fin.val + u) % B0.C.length, Nat.mod_lt _ B0.C.length_pos⟩
  let off (q : Fin B0.C.length) : Nat := (q.val + B0.C.length - p0Fin.val) % B0.C.length
  have hOffEq (q1 q2 : Fin B0.C.length) : off q1 = off q2 ↔ q1 = q2 :=
    ⟨fun h => Fin.ext (off_inj_mod q1.isLt q2.isLt p0Fin.isLt h), fun h => by subst h; rfl⟩
  let offs := (ones.erase p0Fin).image off
  have hOffsC : offs.card = 2 := by
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => (hOffEq _ _).mp h), Finset.card_erase_of_mem hp0M, hOnesC]
  obtain ⟨u1, v1, huv, hOffsEq⟩ := Finset.card_eq_two.mp hOffsC
  let d1 := min u1 v1; let d2 := max u1 v1
  have hdOrd : 1 ≤ d1 ∧ d1 < d2 ∧ d2 < 9 := by
    have hm (x : Nat) (hx : x ∈ offs) : 1 ≤ x ∧ x < 9 := by
      obtain ⟨q, hqE, rfl⟩ := Finset.mem_image.mp hx
      have hqne := (Finset.mem_erase.mp hqE).1
      have h0 : off p0Fin = 0 := by
        dsimp [off]; rw [show p0Fin.val + B0.C.length - p0Fin.val = B0.C.length by omega, Nat.mod_self]
      have := hOffEq q p0Fin; have : off q < 9 := by rw [← hB0L]; exact Nat.mod_lt _ B0.C.length_pos
      omega
    have h1 := hm u1 (by rw [hOffsEq]; simp); have h2 := hm v1 (by rw [hOffsEq]; simp); omega
  have hLen1 (u : Nat) (hu : u < 9) :
      (B0.st (shIdx u)).ddsF.length = if u = 0 ∨ u = d1 ∨ u = d2 then 1 else 0 := by
    have hQoff : off (shIdx u) = u := by
      dsimp [off, shIdx]
      rw [show (p0Fin.val + u) % B0.C.length + B0.C.length - p0Fin.val =
          (p0Fin.val + u) % B0.C.length + B0.C.length - p0Fin.val % B0.C.length by
          rw [Nat.mod_eq_of_lt p0Fin.isLt]]
      exact add_mod_sub_cancel B0.C.length_pos (by omega)
    have hIff : shIdx u ∈ ones ↔ u = 0 ∨ u = d1 ∨ u = d2 := by
      by_cases h0 : u = 0
      · have hOff0 : off p0Fin = 0 := by
          dsimp [off]; rw [show p0Fin.val + B0.C.length - p0Fin.val = B0.C.length by omega, Nat.mod_self]
        rw [(hOffEq (shIdx u) p0Fin).mp (hQoff.trans (h0.trans hOff0.symm)), h0]
        exact ⟨fun _ => Or.inl rfl, fun _ => hp0M⟩
      · have hne : shIdx u ≠ p0Fin := fun h => h0 (by
          rw [← hQoff, h]; dsimp [off]
          rw [show p0Fin.val + B0.C.length - p0Fin.val = B0.C.length by omega, Nat.mod_self])
        have : shIdx u ∈ ones ↔ off (shIdx u) ∈ offs :=
          ⟨fun h => Finset.mem_image.mpr ⟨shIdx u, Finset.mem_erase.mpr ⟨hne, h⟩, rfl⟩,
           fun h => by obtain ⟨q', hq', he⟩ := Finset.mem_image.mp h
                       rw [← (hOffEq q' _).mp he]; exact (Finset.mem_erase.mp hq').2⟩
        rw [this, hQoff, hOffsEq]; simp only [Finset.mem_insert, Finset.mem_singleton, h0, false_or, d1, d2]; omega
    by_cases hm : shIdx u ∈ ones
    · rw [ite_eq_left (hIff.mp hm)]; exact (Finset.mem_filter.mp hm).2
    · rw [ite_eq_right (mt hIff.mpr hm)]
      have hL := hLe1 (shIdx u)
      have hN : (B0.st (shIdx u)).ddsF.length ≠ 1 := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
  have hShVRL (u : Nat) : (B0.st (shIdx u)).vR = (B0.st (shIdx (u + 1))).vL := by
    have := B0.hVRL (shIdx u)
    have hEq : finRotate B0.C.length (shIdx u) = shIdx (u + 1) := Fin.ext (by
      dsimp [shIdx]; rw [finRotate_val, Nat.mod_add_mod, Nat.add_assoc])
    rwa [hEq] at this
  have hConst {a b : Nat} (hb : b < 9) (hz : ∀ u, a < u → u ≤ b → ¬(u = 0 ∨ u = d1 ∨ u = d2)) :
      ∀ u, a ≤ u → u ≤ b → (B0.st (shIdx u)).vR = (B0.st (shIdx a)).vR := by
    intro u hau hub; induction u with
    | zero => exact congrArg (fun k => (B0.st (shIdx k)).vR) (by omega : 0 = a)
    | succ m ih =>
      by_cases hA : a = m + 1
      · exact congrArg (fun k => (B0.st (shIdx k)).vR) hA.symm
      have h0 : (B0.st (shIdx (m + 1))).ddsF.length = 0 := by
        rw [hLen1 (m + 1) (by omega), ite_eq_right (hz (m + 1) (by omega) hub)]
      exact (hVL_eq_vR (shIdx (m + 1)) h0).symm.trans ((hShVRL m).symm.trans (ih (by omega) (by omega)))
  let z0 := (B0.st (shIdx 0)).vL
  let z1 := (B0.st (shIdx 0)).vR
  let z2 := (B0.st (shIdx d1)).vR
  have h0L : (B0.st (shIdx 0)).ddsF.length = 1 := by simp [hLen1 0 (by decide)]
  have h1L : (B0.st (shIdx d1)).ddsF.length = 1 := by simp [hLen1 d1 (by omega)]
  have h2L : (B0.st (shIdx d2)).ddsF.length = 1 := by simp [hLen1 d2 (by omega)]
  have hV1L : (B0.st (shIdx d1)).vL = z1 := by
    have h := hConst (a := 0) (b := d1 - 1) (by omega) (fun u h1 h2 => by omega) (d1 - 1) (by omega) le_rfl
    have hR := hShVRL (d1 - 1); rw [show d1 - 1 + 1 = d1 by omega] at hR; exact hR.symm.trans h
  have hV2L : (B0.st (shIdx d2)).vL = z2 := by
    have h := hConst (a := d1) (b := d2 - 1) (by omega) (fun u h1 h2 => by omega) (d2 - 1) (by omega) le_rfl
    have hR := hShVRL (d2 - 1); rw [show d2 - 1 + 1 = d2 by omega] at hR; exact hR.symm.trans h
  have hV2R : (B0.st (shIdx d2)).vR = z0 := by
    have h := hConst (a := d2) (b := 8) (by decide) (fun u h1 h2 => by omega) 8 (by omega) le_rfl
    have hR := hShVRL 8
    have h90 : shIdx 9 = shIdx 0 := Fin.ext (by
      dsimp [shIdx]
      rw [show p0Fin.val + 9 = p0Fin.val + B0.C.length by omega, Nat.add_mod_right])
    rw [h90] at hR; exact h.symm.trans hR
  have hz0M := (B0.st (shIdx 0)).vL_mem
  have hz1M := (B0.st (shIdx 0)).vR_mem
  have hz2M := (B0.st (shIdx d1)).vR_mem
  have hz01 : z0 ≠ z1 := fun e => by
    have hc := ((B0.st (shIdx 0)).ddsF[0]'(by omega)).card
    rw [(B0.st (shIdx 0)).ddsF_verts 0 (by omega), (hStepEnds _ 0 (by omega)).1 rfl, (hStepEnds _ 0 (by omega)).2 (by omega)] at hc
    change ({_, z0, z1} : Finset _).card = 3 at hc; rw [e] at hc
    have : ({B0.C.vertex (shIdx 0), z1, z1} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {z1}
    omega
  have hz12 : z1 ≠ z2 := fun e => by
    have hc := ((B0.st (shIdx d1)).ddsF[0]'(by omega)).card
    rw [(B0.st (shIdx d1)).ddsF_verts 0 (by omega), (hStepEnds _ 0 (by omega)).1 rfl, (hStepEnds _ 0 (by omega)).2 (by omega), hV1L] at hc
    change ({_, z1, z2} : Finset _).card = 3 at hc; rw [e] at hc
    have : ({B0.C.vertex (shIdx d1), z2, z2} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {z2}
    omega
  have hz20 : z2 ≠ z0 := fun e => by
    have hc := ((B0.st (shIdx d2)).ddsF[0]'(by omega)).card
    rw [(B0.st (shIdx d2)).ddsF_verts 0 (by omega), (hStepEnds _ 0 (by omega)).1 rfl, (hStepEnds _ 0 (by omega)).2 (by omega), hV2L, hV2R] at hc
    change ({_, z2, z0} : Finset _).card = 3 at hc; rw [e] at hc
    have : ({B0.C.vertex (shIdx d2), z0, z0} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {z0}
    omega
  have hZCard3 : ({z0, z1, z2} : Finset (Fin D.m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hz01, hz20.symm]), Finset.card_pair hz12]
  have hfDDDVal : fDDD.val = {z0, z1, z2} :=
    Finset.eq_of_subset_of_card_le
      (by have hDEq := (Finset.eq_of_subset_of_card_le (show ({z0, z1, z2} : Finset _) ⊆ DeepSites D from fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption) (by rw [hDeepCard, hZCard3])).symm
          rw [← hDEq]; exact (mem_dddFaces_iff D fDDD).mp hfDDD)
      (by rw [hZCard3, fDDD.card])
  have hD0_dir : dirE ((B0.st (shIdx 0)).ddsF[0]'(by omega)) =
      {(B0.C.vertex (shIdx 0), z1), (z1, z0), (z0, B0.C.vertex (shIdx 0))} := by
    have h := B0.hSddDir (shIdx 0) ⟨0, by omega⟩; dsimp only at h
    rw [(hStepEnds _ 0 (by omega)).1 rfl, (hStepEnds _ 0 (by omega)).2 (by omega)] at h; exact h
  have hfDDDDir : dirE fDDD = {(z0, z1), (z1, z2), (z2, z0)} :=
    dirE_of_val_and_edge hfDDDVal ((dirE_either_of_val hfDDDVal).resolve_right fun hr => by
      have hEq := directed_edge_unique D.normalizedCover ((B0.st (shIdx 0)).ddsF[0]'(by omega)) fDDD (z1, z0)
        (by change (z1, z0) ∈ dirE _; rw [hD0_dir]; simp) hr
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((B0.st (shIdx 0)).ddsF_iff _).mp (List.getElem_mem (show 0 < (B0.st (shIdx 0)).ddsF.length by rw [h0L]; decide)))).2).2
      have h3 : (fDDD.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hfDDD).2
      rw [hEq] at h2; omega)
  have hShDeg (z : Fin D.m) (hz : z ∈ DeepSites D) :
      shellNeighborDegree D z = (Finset.univ.filter fun u : Fin 9 => z ∈ (B0.st (shIdx u.val)).ddsV).card := by
    have hMemAdj (q : Fin B0.C.length) (w : Fin D.m) (hwD : w ∈ DeepSites D) :
        w ∈ (B0.st q).ddsV ↔ VoronoiAdjacent D.center (B0.C.vertex q) w := by
      have hL := hLe1 q
      have hSub : (B0.st q).ddsV.toFinset ⊆ neighbors D.center (B0.C.vertex q) ∩ DeepSites D := by
        intro x hx; have hxL := List.mem_toFinset.mp hx
        refine Finset.mem_inter.mpr ⟨mem_neighbors.mpr ?_, (B0.st q).ddsV_mem x hxL⟩
        have hsND : x ≠ B0.C.vertex q := fun e =>
          Finset.disjoint_left.mp (disjoint_shell_deep D) (B0.hS q) (e ▸ (B0.st q).ddsV_mem x hxL)
        by_cases h0 : (B0.st q).ddsF.length = 0
        · rw [hMemV0 q h0] at hxL; subst hxL
          rw [hVL_eq_vR q h0]
          exact adjacent_of_face D (B0.st q).fOut (by rw [← hVL_eq_vR q h0]; exact hsND.symm) (by rw [(B0.st q).fOut_val]; simp) (by rw [(B0.st q).fOut_val]; simp)
        · have h1 : (B0.st q).ddsF.length = 1 := by omega
          rw [hMemV1 q h1] at hxL
          have hV := (B0.st q).ddsF_verts 0 (by omega)
          rw [(hStepEnds q 0 (by omega)).1 rfl, (hStepEnds q 0 (by omega)).2 (by omega)] at hV
          rcases hxL with rfl | rfl <;>
            exact adjacent_of_face D ((B0.st q).ddsF[0]'(by omega)) hsND.symm (by rw [hV]; simp) (by rw [hV]; simp)
      have hND : (B0.st q).ddsV.Nodup := by
        by_cases h0 : (B0.st q).ddsF.length = 0
        · have hl : (B0.st q).ddsV.length = 1 := by rw [(B0.st q).hLen, h0]
          cases hv : (B0.st q).ddsV with
          | nil => simp [hv] at hl
          | cons x xs => cases xs with | nil => exact List.nodup_singleton x | cons _ _ => simp [hv] at hl
        · have h1 : (B0.st q).ddsF.length = 1 := by omega
          have hl : (B0.st q).ddsV.length = 2 := by rw [(B0.st q).hLen, h1]
          have ha := (B0.st q).ddsV_head; have hb := (B0.st q).ddsV_last
          cases hv : (B0.st q).ddsV with
          | nil => simp [hv] at hl
          | cons x xs => cases xs with
            | nil => simp [hv] at hl
            | cons y ys => cases ys with
              | cons _ _ => simp [hv] at hl
              | nil =>
                have hxy : x ≠ y := fun hxy => by
                  have hc := ((B0.st q).ddsF[0]'(by omega)).card
                  have hV := (B0.st q).ddsF_verts 0 (by omega)
                  have h0x : (B0.st q).ddsV[0]'(by omega) = x := by simp [hv]
                  have h1y : (B0.st q).ddsV[1]'(by omega) = y := by simp [hv]
                  rw [h0x, h1y, hxy] at hV; rw [hV] at hc
                  have : ({B0.C.vertex q, y, y} : Finset _).card ≤ 2 := by simpa using Finset.card_insert_le _ {y}
                  omega
                exact List.pairwise_cons.mpr ⟨by simp [hxy], List.pairwise_singleton _ _⟩
      have hEq : (B0.st q).ddsV.toFinset = neighbors D.center (B0.C.vertex q) ∩ DeepSites D :=
        Finset.eq_of_subset_of_card_le hSub (by
          rw [List.toFinset_card_of_nodup hND, (B0.st q).hLen]
          exact (B0.st q).ddsLen_eq.ge)
      constructor
      · intro hw; exact mem_neighbors.mp (Finset.mem_inter.mp (hEq ▸ List.mem_toFinset.mpr hw)).1
      · intro ha; exact List.mem_toFinset.mp (hEq.symm ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr ha, hwD⟩)
    unfold shellNeighborDegree
    have hEq : neighbors D.center z ∩ ShellSites D =
        (Finset.univ.filter fun u : Fin 9 => z ∈ (B0.st (shIdx u.val)).ddsV).image (fun u => B0.C.vertex (shIdx u.val)) := by
      ext w; simp only [Finset.mem_inter, mem_neighbors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, hwSh⟩
        have hwDS : w ∈ deepShellSites D := Finset.mem_filter.mpr ⟨hwSh, z, hz, ha.symm⟩
        rw [← B0.hImgDS] at hwDS
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hwDS
        have hShOff : shIdx (off q) = q := Fin.ext (by
          dsimp [shIdx, off]; rw [Nat.add_mod p0Fin.val, Nat.mod_mod, ← Nat.add_mod,
            show p0Fin.val + (q.val + B0.C.length - p0Fin.val) = q.val + B0.C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt])
        exact ⟨⟨off q, by rw [← hB0L]; exact Nat.mod_lt _ B0.C.length_pos⟩,
          by rw [hShOff]; exact (hMemAdj q z hz).mpr ha.symm, by rw [hShOff]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨((hMemAdj (shIdx u.val) z hz).mp hu).symm, B0.hS (shIdx u.val)⟩
    rw [hEq, Finset.card_image_of_injOn]
    intro u1 _ u2 _ he
    have hV := congrArg Fin.val (B0.C.vertex_injective he); dsimp [shIdx] at hV
    have h1 := congrArg (fun x => (x + B0.C.length - p0Fin.val % B0.C.length) % B0.C.length) hV
    rw [add_mod_sub_cancel B0.C.length_pos (show u1.val < B0.C.length by omega),
        add_mod_sub_cancel B0.C.length_pos (show u2.val < B0.C.length by omega)] at h1
    exact Fin.ext h1
  obtain ⟨hd1Ge, hd12, hd2Lt⟩ := hdOrd
  have hVR_u (u : Nat) (hu : u < 9) :
      (B0.st (shIdx u)).vR = if u < d1 then z1 else if u < d2 then z2 else z0 := by
    by_cases c1 : u < d1
    · rw [ite_eq_left c1]; exact hConst (a := 0) (b := d1 - 1) (by omega) (fun x h1 h2 => by omega) u (by omega) (by omega)
    · rw [ite_eq_right c1]
      by_cases c2 : u < d2
      · rw [ite_eq_left c2]; exact hConst (a := d1) (b := d2 - 1) (by omega) (fun x h1 h2 => by omega) u (by omega) (by omega)
      · rw [ite_eq_right c2]; exact (hConst (a := d2) (b := 8) (by decide) (fun x h1 h2 => by omega) u (by omega) (by omega)).trans hV2R
  have hVL_u (u : Nat) (hu : u < 9) :
      (B0.st (shIdx u)).vL = if u = 0 ∨ d2 < u then z0 else if u ≤ d1 then z1 else z2 := by
    by_cases c0 : u = 0
    · subst c0; simp [z0]
    · have h := hShVRL (u - 1); rw [show u - 1 + 1 = u by omega] at h
      rw [← h, hVR_u (u - 1) (by omega)]; split_ifs <;> first | rfl | omega
  let a1 := d1; let a2 := d2 - d1; let a3 := 9 - d2
  have hMemZ1 (u : Fin 9) : z1 ∈ (B0.st (shIdx u.val)).ddsV ↔ u.val ≤ d1 := by
    have hL := hLen1 u.val u.isLt
    by_cases hE : u.val = 0 ∨ u.val = d1 ∨ u.val = d2
    · rw [ite_eq_left hE] at hL; rw [hMemV1 _ hL, hVL_u u.val u.isLt, hVR_u u.val u.isLt]
      rcases hE with h | h | h
      · rw [h]; split_ifs <;> simp [hz01.symm, hz12] <;> omega
      · rw [h]; split_ifs <;> simp [hz01.symm, hz12] <;> omega
      · rw [h]; split_ifs <;> simp [hz01.symm, hz12] <;> omega
    · rw [ite_eq_right hE] at hL; rw [hMemV0 _ hL, hVL_u u.val u.isLt]
      split_ifs with c1 c2 <;> simp [hz01.symm, hz12] <;> omega
  have hMemZ2 (u : Fin 9) : z2 ∈ (B0.st (shIdx u.val)).ddsV ↔ d1 ≤ u.val ∧ u.val ≤ d2 := by
    have hL := hLen1 u.val u.isLt
    by_cases hE : u.val = 0 ∨ u.val = d1 ∨ u.val = d2
    · rw [ite_eq_left hE] at hL; rw [hMemV1 _ hL, hVL_u u.val u.isLt, hVR_u u.val u.isLt]
      rcases hE with h | h | h
      · rw [h]; split_ifs <;> simp [hz20, hz12.symm] <;> omega
      · rw [h]; split_ifs <;> simp [hz20, hz12.symm] <;> omega
      · rw [h]; split_ifs <;> simp [hz20, hz12.symm] <;> omega
    · rw [ite_eq_right hE] at hL; rw [hMemV0 _ hL, hVL_u u.val u.isLt]
      split_ifs with c1 c2 <;> simp [hz20, hz12.symm] <;> omega
  have hMemZ0 (u : Fin 9) : z0 ∈ (B0.st (shIdx u.val)).ddsV ↔ u.val = 0 ∨ d2 ≤ u.val := by
    have hL := hLen1 u.val u.isLt
    by_cases hE : u.val = 0 ∨ u.val = d1 ∨ u.val = d2
    · rw [ite_eq_left hE] at hL; rw [hMemV1 _ hL, hVL_u u.val u.isLt, hVR_u u.val u.isLt]
      rcases hE with h | h | h
      · simp [h]
      · simp [h, hz01, hz20.symm]; omega
      · simp [h]; omega
    · rw [ite_eq_right hE] at hL; rw [hMemV0 _ hL, hVL_u u.val u.isLt]
      split_ifs with c1 c2 <;> simp [hz01, hz20.symm] <;> omega
  have hCardIcc (lo hi : Nat) (hhi : hi < 9) :
      ((Finset.Icc lo hi).image (fun k => (⟨k % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9))).card = hi + 1 - lo := by
    rw [Finset.card_image_of_injOn (fun x hx y hy he => by
      have hx' := Finset.mem_Icc.mp hx; have hy' := Finset.mem_Icc.mp hy
      have hV := congrArg Fin.val he; dsimp at hV
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hV; exact hV),
      Nat.card_Icc]
  have hD1 : siteDegree D z1 = a1 + 3 := by
    rw [hDegEq z1 hz1M, hShDeg z1 hz1M]
    have hEq : (Finset.univ.filter fun u : Fin 9 => z1 ∈ (B0.st (shIdx u.val)).ddsV) =
        (Finset.Icc 0 d1).image (fun k => ⟨k % 9, Nat.mod_lt _ (by decide)⟩) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemZ1, Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun hu => ⟨u.val, ⟨Nat.zero_le _, hu⟩, Fin.ext (Nat.mod_eq_of_lt u.isLt)⟩,
             fun ⟨k, hk, he⟩ => by have hV := congrArg Fin.val he; dsimp at hV; rw [Nat.mod_eq_of_lt (by omega)] at hV; subst hV; exact hk.2⟩
    rw [hEq, hCardIcc 0 d1 (by omega)]; omega
  have hD2 : siteDegree D z2 = a2 + 3 := by
    rw [hDegEq z2 hz2M, hShDeg z2 hz2M]
    have hEq : (Finset.univ.filter fun u : Fin 9 => z2 ∈ (B0.st (shIdx u.val)).ddsV) =
        (Finset.Icc d1 d2).image (fun k => ⟨k % 9, Nat.mod_lt _ (by decide)⟩) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemZ2, Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun hu => ⟨u.val, hu, Fin.ext (Nat.mod_eq_of_lt u.isLt)⟩,
             fun ⟨k, hk, he⟩ => by have hV := congrArg Fin.val he; dsimp at hV; rw [Nat.mod_eq_of_lt (by omega)] at hV; subst hV; exact hk⟩
    rw [hEq, hCardIcc d1 d2 (by omega)]; omega
  have hD0 : siteDegree D z0 = a3 + 3 := by
    rw [hDegEq z0 hz0M, hShDeg z0 hz0M]
    have hEq : (Finset.univ.filter fun u : Fin 9 => z0 ∈ (B0.st (shIdx u.val)).ddsV) =
        insert ⟨0, by decide⟩ ((Finset.Icc d2 8).image (fun k => ⟨k % 9, Nat.mod_lt _ (by decide)⟩)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemZ0, Finset.mem_insert,
        Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro (h0 | hge)
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr ⟨u.val, ⟨hge, by omega⟩, Fin.ext (Nat.mod_eq_of_lt u.isLt)⟩
      · rintro (rfl | ⟨k, hk, he⟩)
        · exact Or.inl rfl
        · have hV := congrArg Fin.val he; dsimp at hV; rw [Nat.mod_eq_of_lt (by omega)] at hV; subst hV; exact Or.inr hk.1
    rw [hEq, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
      intro k hk he; have hV := congrArg Fin.val he; dsimp at hV; rw [Nat.mod_eq_of_lt (by omega)] at hV; omega),
      hCardIcc d2 8 (by decide)]
  have hPerm := d3_coreTuple_f1_perm_of_excl194 D hd3 hF1 hz01 hz12 hz20 hz0M hz1M hz2M hD1 hD2 hD0 hEuler hEx
  have hSigEx : ∃ (r : Nat) (sig : D3CoreSig), sig ∈ zeroFan194CoreSigs ∧
      ∃ (zB : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D}),
        dirE fDDD = {((zB 0).val, (zB 1).val), ((zB 1).val, (zB 2).val), ((zB 2).val, (zB 0).val)} ∧
        ∀ u : Fin 9,
          let stU := B0.st (shIdx (r + u.val))
          let (zU, eU) := sig.getD u.val default
          stU.vR = (zB ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
          stU.ddsF.length = eU.size ∧
          ∀ (j : Nat) (hj : j < stU.ddsF.length),
            stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) =
              (zB ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
            stU.ddsV[j]'(by rw [stU.hLen]; omega) =
              (zB ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
    let mkZ (w0 w1 w2 : Fin D.m) (h01 : w0 ≠ w1) (h12 : w1 ≠ w2) (h20 : w2 ≠ w0)
        (h0 : w0 ∈ DeepSites D) (h1 : w1 ∈ DeepSites D) (h2 : w2 ∈ DeepSites D) :
        Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D} :=
      Equiv.ofBijective (fun k : Fin 3 => match k with
          | ⟨0, _⟩ => ⟨w0, h0⟩ | ⟨1, _⟩ => ⟨w1, h1⟩ | ⟨2, _⟩ => ⟨w2, h2⟩)
        (by
          have hinj : Function.Injective (fun k : Fin 3 => match k with
              | ⟨0, _⟩ => (⟨w0, h0⟩ : {v : Fin D.m // v ∈ DeepSites D})
              | ⟨1, _⟩ => ⟨w1, h1⟩ | ⟨2, _⟩ => ⟨w2, h2⟩) := fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · exact (h01 hij).elim
            · exact (h20 hij.symm).elim
            · exact (h01 hij.symm).elim
            · exact (h12 hij).elim
            · exact (h20 hij).elim
            · exact (h12 hij.symm).elim
          have hC : Fintype.card {v : Fin D.m // v ∈ DeepSites D} = 3 := by
            rw [Fintype.card_coe]; exact hDeepCard
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hC]⟩)
    have hMake (r b1 b2 b3 : Nat) (w0 w1 w2 : Fin D.m)
        (h01 : w0 ≠ w1) (h12 : w1 ≠ w2) (h20 : w2 ≠ w0)
        (h0 : w0 ∈ DeepSites D) (h1 : w1 ∈ DeepSites D) (h2 : w2 ∈ DeepSites D)
        (hDirW : dirE fDDD = {(w0, w1), (w1, w2), (w2, w0)})
        (hMemS : (sideF1Sig 0 1 b1 ++ sideF1Sig 1 2 b2 ++ sideF1Sig 2 0 b3) ∈ zeroFan194CoreSigs)
        (hbPos : 1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b3 ∧ b1 + b2 + b3 = 9)
        (hM : ∀ u : Fin 9,
          (B0.st (shIdx (r + u.val))).vR = (if u.val < b1 then w1 else if u.val < b1 + b2 then w2 else w0) ∧
          (B0.st (shIdx (r + u.val))).ddsF.length = (if u.val = 0 ∨ u.val = b1 ∨ u.val = b1 + b2 then 1 else 0) ∧
          (u.val = 0 → (B0.st (shIdx (r + u.val))).vL = w0 ∧ (B0.st (shIdx (r + u.val))).vR = w1) ∧
          (u.val = b1 → (B0.st (shIdx (r + u.val))).vL = w1 ∧ (B0.st (shIdx (r + u.val))).vR = w2) ∧
          (u.val = b1 + b2 → (B0.st (shIdx (r + u.val))).vL = w2 ∧ (B0.st (shIdx (r + u.val))).vR = w0)) :
        ∃ (r' : Nat) (sig : D3CoreSig), sig ∈ zeroFan194CoreSigs ∧
          ∃ (zB : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D}),
            dirE fDDD = {((zB 0).val, (zB 1).val), ((zB 1).val, (zB 2).val), ((zB 2).val, (zB 0).val)} ∧
            ∀ u : Fin 9,
              let stU := B0.st (shIdx (r' + u.val))
              let (zU, eU) := sig.getD u.val default
              stU.vR = (zB ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsF.length = eU.size ∧
              ∀ (j : Nat) (hj : j < stU.ddsF.length),
                stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zB ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
                stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zB ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
      let sig := sideF1Sig 0 1 b1 ++ sideF1Sig 1 2 b2 ++ sideF1Sig 2 0 b3
      let zB := mkZ w0 w1 w2 h01 h12 h20 h0 h1 h2
      have hSL : sig.length = 9 := by simp [sig, sideF1Sig]; omega
      have hG (u : Fin 9) : sig.getD u.val default =
          if u.val = 0 then (1, #[(1, 0)])
          else if u.val < b1 then (1, #[])
          else if u.val = b1 then (2, #[(2, 1)])
          else if u.val < b1 + b2 then (2, #[])
          else if u.val = b1 + b2 then (0, #[(0, 2)])
          else (0, #[]) := by
        rw [List.getD_eq_getElem _ _ (by rw [hSL]; exact u.isLt)]
        have hL1 : (sideF1Sig 0 1 b1).length = b1 := by simp [sideF1Sig]; omega
        have hL2 : (sideF1Sig 0 1 b1 ++ sideF1Sig 1 2 b2).length = b1 + b2 := by simp [sideF1Sig]; omega
        have hCR {α : Type} (hd tl : α) (m n : Nat) (hL : n < (hd :: List.replicate m tl).length) (hn : 0 < n) :
            (hd :: List.replicate m tl)[n]'hL = tl := by
          cases n with | zero => omega | succ k => simp
        change (sideF1Sig 0 1 b1 ++ sideF1Sig 1 2 b2 ++ sideF1Sig 2 0 b3)[u.val]'(by change u.val < sig.length; rw [hSL]; exact u.isLt) = _
        by_cases c0 : u.val = 0
        · rw [ite_eq_left c0, List.getElem_append_left (by rw [hL2]; omega), List.getElem_append_left (by rw [hL1]; omega)]
          simp [c0, sideF1Sig]
        · rw [ite_eq_right c0]
          by_cases c1 : u.val < b1
          · rw [ite_eq_left c1, List.getElem_append_left (by rw [hL2]; omega), List.getElem_append_left (by rw [hL1]; exact c1)]
            dsimp only [sideF1Sig]; exact hCR _ _ _ _ _ (by omega)
          · rw [ite_eq_right c1]
            by_cases c2 : u.val = b1
            · rw [ite_eq_left c2, List.getElem_append_left (by rw [hL2]; omega), List.getElem_append_right (by rw [hL1]; omega)]
              simp [c2, sideF1Sig]; have : b1 - (b1 - 1 + 1) = 0 := by omega
              simp [this]
            · rw [ite_eq_right c2]
              by_cases c3 : u.val < b1 + b2
              · rw [ite_eq_left c3, List.getElem_append_left (by rw [hL2]; exact c3), List.getElem_append_right (by rw [hL1]; omega)]
                simp only [hL1]; dsimp only [sideF1Sig]; exact hCR _ _ _ _ _ (by omega)
              · rw [ite_eq_right c3]
                by_cases c4 : u.val = b1 + b2
                · rw [ite_eq_left c4, List.getElem_append_right (by rw [hL2]; omega)]
                  simp [c4, sideF1Sig]; have : b1 + b2 - (b1 - 1 + (b2 - 1 + 1) + 1) = 0 := by omega
                  simp [this]
                · rw [ite_eq_right c4, List.getElem_append_right (by rw [hL2]; omega)]
                  simp only [hL2]; dsimp only [sideF1Sig]; exact hCR _ _ _ _ _ (by omega)
      refine ⟨r, sig, hMemS, zB, hDirW, fun u => ?_⟩
      obtain ⟨hvr, hfl, h0e, h1e, h2e⟩ := hM u
      rw [hG u]
      by_cases c0 : u.val = 0
      · have h0e' := h0e c0
        simp only [c0, true_or, ↓reduceIte] at hvr hfl ⊢
        refine ⟨h0e'.2, hfl, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨(hStepEnds _ 0 (by omega)).2 (by omega) |>.trans h0e'.2,
               (hStepEnds _ 0 (by omega)).1 rfl |>.trans h0e'.1⟩
      · simp only [c0, false_or, ↓reduceIte] at hfl ⊢
        by_cases c1 : u.val < b1
        · simp only [c1, ↓reduceIte] at hvr ⊢
          simp only [show u.val ≠ b1 by omega, show u.val ≠ b1 + b2 by omega, or_self, ↓reduceIte] at hfl
          exact ⟨hvr, hfl, fun j hj => by omega⟩
        · simp only [c1, ↓reduceIte] at hvr ⊢
          by_cases c2 : u.val = b1
          · have h1e' := h1e c2
            simp only [c2, true_or, ↓reduceIte] at hfl ⊢
            refine ⟨h1e'.2, hfl, fun j hj => ?_⟩
            have hj0 : j = 0 := by omega
            subst hj0
            exact ⟨(hStepEnds _ 0 (by omega)).2 (by omega) |>.trans h1e'.2,
                   (hStepEnds _ 0 (by omega)).1 rfl |>.trans h1e'.1⟩
          · simp only [c2, false_or, ↓reduceIte] at hfl ⊢
            by_cases c3 : u.val < b1 + b2
            · simp only [c3, ↓reduceIte] at hvr ⊢
              simp only [show u.val ≠ b1 + b2 by omega, ↓reduceIte] at hfl
              exact ⟨hvr, hfl, fun j hj => by omega⟩
            · simp only [c3, ↓reduceIte] at hvr ⊢
              by_cases c4 : u.val = b1 + b2
              · have h2e' := h2e c4
                simp only [c4, ↓reduceIte] at hfl ⊢
                refine ⟨h2e'.2, hfl, fun j hj => ?_⟩
                have hj0 : j = 0 := by omega
                subst hj0
                exact ⟨(hStepEnds _ 0 (by omega)).2 (by omega) |>.trans h2e'.2,
                       (hStepEnds _ 0 (by omega)).1 rfl |>.trans h2e'.1⟩
              · simp only [c4, ↓reduceIte] at hfl ⊢
                exact ⟨hvr, hfl, fun j hj => by omega⟩
    have hShMod (x y : Nat) (h : x % 9 = y % 9) : shIdx x = shIdx y := by
      have hM9 (k : Nat) : (p0Fin.val + k) % B0.C.length = (p0Fin.val + k) % 9 := by congr 1
      exact Fin.ext (by
        dsimp [shIdx]
        rw [hM9 x, hM9 y, Nat.add_mod p0Fin.val x 9, h, ← Nat.add_mod])
    have hCase3 :
        (a1 = 2 ∧ a2 = 3 ∧ a3 = 4) ∨ (a1 = 2 ∧ a2 = 4 ∧ a3 = 3) ∨
        (a2 = 2 ∧ a3 = 3 ∧ a1 = 4) ∨ (a2 = 2 ∧ a3 = 4 ∧ a1 = 3) ∨
        (a3 = 2 ∧ a1 = 3 ∧ a2 = 4) ∨ (a3 = 2 ∧ a1 = 4 ∧ a2 = 3) ∨
        (a1 = 3 ∧ a2 = 3 ∧ a3 = 3) := by
      have hSum : a1 + a2 + a3 = 9 := by omega
      rcases hPerm with hp | hp
      · have h2 : 2 = a1 ∨ 2 = a2 ∨ 2 = a3 := by simpa using hp.symm.subset (by simp : 2 ∈ [2, 3, 4])
        have h3 : 3 = a1 ∨ 3 = a2 ∨ 3 = a3 := by simpa using hp.symm.subset (by simp : 3 ∈ [2, 3, 4])
        have h4 : 4 = a1 ∨ 4 = a2 ∨ 4 = a3 := by simpa using hp.symm.subset (by simp : 4 ∈ [2, 3, 4])
        rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4
        all_goals first
          | exact Or.inl ⟨h2.symm, h3.symm, h4.symm⟩
          | exact Or.inr (Or.inl ⟨h2.symm, h4.symm, h3.symm⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨h2.symm, h3.symm, h4.symm⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.symm, h4.symm, h3.symm⟩)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.symm, h3.symm, h4.symm⟩))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.symm, h4.symm, h3.symm⟩)))))
          | (exfalso; omega)
      · have hA1 : a1 ∈ [3, 3, 3] := hp.subset (by simp)
        have hA2 : a2 ∈ [3, 3, 3] := hp.subset (by simp)
        have hA3 : a3 ∈ [3, 3, 3] := hp.subset (by simp)
        simp at hA1 hA2 hA3; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA1, hA2, hA3⟩)))))
    have hBuild0 (hMem : sideF1Sig 0 1 a1 ++ sideF1Sig 1 2 a2 ++ sideF1Sig 2 0 a3 ∈ zeroFan194CoreSigs) :=
      hMake 0 a1 a2 a3 z0 z1 z2 hz01 hz12 hz20 hz0M hz1M hz2M hfDDDDir hMem
        (by omega) fun u => by
          have hVr := hVR_u u.val u.isLt; have hFl := hLen1 u.val u.isLt
          exact ⟨by rw [Nat.zero_add, hVr]; split_ifs <;> first | rfl | omega,
            by rw [Nat.zero_add, hFl]; congr 1; simp [a1, a2]; omega,
            fun h0 => by rw [Nat.zero_add, h0]; exact ⟨rfl, rfl⟩,
            fun h1 => by rw [Nat.zero_add, h1]; exact ⟨hV1L, rfl⟩,
            fun h2 => by rw [Nat.zero_add, show u.val = d2 by omega]; exact ⟨hV2L, hV2R⟩⟩
    have hBuild1 (hMem : sideF1Sig 0 1 a2 ++ sideF1Sig 1 2 a3 ++ sideF1Sig 2 0 a1 ∈ zeroFan194CoreSigs) :=
      hMake d1 a2 a3 a1 z1 z2 z0 hz12 hz20 hz01 hz1M hz2M hz0M
        (by rw [hfDDDDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
        hMem (by omega) fun u => by
          have hShE := hShMod (d1 + u.val) ((d1 + u.val) % 9) (Nat.mod_mod _ _).symm
          have hVr := hVR_u ((d1 + u.val) % 9) (Nat.mod_lt _ (by decide))
          have hFl := hLen1 ((d1 + u.val) % 9) (Nat.mod_lt _ (by decide))
          exact ⟨by rw [hShE, hVr]
                    by_cases hLt : d1 + u.val < 9
                    · rw [Nat.mod_eq_of_lt hLt]; split_ifs <;> first | rfl | omega
                    · rw [show (d1 + u.val) % 9 = d1 + u.val - 9 by omega]; split_ifs <;> first | rfl | omega,
            by rw [hShE, hFl]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩,
            fun h0 => by rw [h0, Nat.add_zero]; exact ⟨hV1L, rfl⟩,
            fun h1 => by rw [show d1 + u.val = d2 by omega]; exact ⟨hV2L, hV2R⟩,
            fun h2 => by rw [hShMod (d1 + u.val) 0 (by omega)]; exact ⟨rfl, rfl⟩⟩
    have hBuild2 (hMem : sideF1Sig 0 1 a3 ++ sideF1Sig 1 2 a1 ++ sideF1Sig 2 0 a2 ∈ zeroFan194CoreSigs) :=
      hMake d2 a3 a1 a2 z2 z0 z1 hz20 hz01 hz12 hz2M hz0M hz1M
        (by rw [hfDDDDir]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩)
        hMem (by omega) fun u => by
          have hShE := hShMod (d2 + u.val) ((d2 + u.val) % 9) (Nat.mod_mod _ _).symm
          have hVr := hVR_u ((d2 + u.val) % 9) (Nat.mod_lt _ (by decide))
          have hFl := hLen1 ((d2 + u.val) % 9) (Nat.mod_lt _ (by decide))
          exact ⟨by rw [hShE, hVr]
                    by_cases hLt : d2 + u.val < 9
                    · rw [Nat.mod_eq_of_lt hLt]; split_ifs <;> first | rfl | omega
                    · rw [show (d2 + u.val) % 9 = d2 + u.val - 9 by omega]; split_ifs <;> first | rfl | omega,
            by rw [hShE, hFl]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩,
            fun h0 => by rw [h0, Nat.add_zero]; exact ⟨hV2L, hV2R⟩,
            fun h1 => by rw [hShMod (d2 + u.val) 0 (by omega)]; exact ⟨rfl, rfl⟩,
            fun h2 => by rw [hShMod (d2 + u.val) d1 (by omega)]; exact ⟨hV1L, rfl⟩⟩
    rcases hCase3 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hBuild0 (by simp [h1, h2, h3, zeroFan194CoreSigs])
    · exact hBuild0 (by simp [h1, h2, h3, zeroFan194CoreSigs])
    · exact hBuild1 (by simp [h1, h2, h3, zeroFan194CoreSigs])
    · exact hBuild1 (by simp [h1, h2, h3, zeroFan194CoreSigs])
    · exact hBuild2 (by simp [h1, h2, h3, zeroFan194CoreSigs])
    · exact hBuild2 (by simp [h1, h2, h3, zeroFan194CoreSigs])
    · exact hBuild0 (by simp [h1, h2, h3, zeroFan194CoreSigs])
  obtain ⟨r0, sig, hSigMem, zB, hDirZ, hMatch⟩ := hSigEx
  have hSigLen : sig.length = 9 := by
    simp only [zeroFan194CoreSigs, List.mem_cons, List.not_mem_nil, or_false] at hSigMem
    rcases hSigMem with rfl | rfl | rfl <;> decide
  have hSigLt3 : ∀ x ∈ sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
    simp only [zeroFan194CoreSigs, List.mem_cons, List.not_mem_nil, or_false] at hSigMem
    rcases hSigMem with rfl | rfl | rfl <;> decide
  -- Find the unique ear slot `rep ∈ Fin 9` where `cd0.sCut` sits after `shIdx (r0 + rep)`.
  let P0 := cPatch D hT ha0
  let cd0 := extractSingleEarCutData D hT (canonicalCoreCover D hT ha0) P0
    (singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0)
  obtain ⟨tCut0, _, htCut0⟩ := Finset.mem_image.mp (by rw [shellRing_surj P0]; exact cd0.sCut_shell)
  have htCutLt : tCut0.val < 10 := hK10 ▸ tCut0.isLt
  have hSCutEq0 : shellRing P0 ((⟨tCut0.val % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK10.symm) = cd0.sCut := by
    convert htCut0 using 2; exact Fin.ext (Nat.mod_eq_of_lt htCutLt)
  have hEarI := hG0.2.2.2.2.2.1 tCut0.val hSCutEq0
  have hPrevInDS := hEarI.1
  rw [← B0.hImgDS] at hPrevInDS
  obtain ⟨qPrev, _, hqPrev⟩ := Finset.mem_image.mp hPrevInDS
  let s0Base : Nat := (tCut0.val + 1) % 10
  let rep : Nat := (qPrev.val + 9 - (p0Fin.val + r0) % 9) % 9
  have hRepLt : rep < 9 := Nat.mod_lt _ (by decide)
  have hRepIdx : shIdx (r0 + rep) = qPrev := Fin.ext (by
    dsimp [shIdx, rep]; rw [show (p0Fin.val + (r0 + (qPrev.val + 9 - (p0Fin.val + r0) % 9) % 9)) % B0.C.length =
        (p0Fin.val + (r0 + (qPrev.val + 9 - (p0Fin.val + r0) % 9) % 9)) % 9 by congr 1]
    have hQLt9 : qPrev.val < 9 := hB0L ▸ qPrev.isLt
    omega)
  -- Match `(sig, rep)` against `cyclicDPAllPayloads[7]`.
  have hChk := shard7_covers_zeroFan194_ok
  unfold checkShard7CoversZeroFan194 at hChk
  have h7Lt : 7 < cyclicDPAllPayloads.size := by
    by_contra hGe; rw [Array.getElem?_eq_none (by omega)] at hChk; simp at hChk
  rw [Array.getElem?_eq_getElem h7Lt, Option.bind_some] at hChk
  cases hDec : (cyclicDPAllPayloads[7]'h7Lt).decode with
  | none => rw [hDec, Option.bind_none] at hChk; simp at hChk
  | some data =>
    rw [hDec, Option.bind_some] at hChk
    cases hCert : decodeK301FullCert data with
    | none => rw [hCert] at hChk; simp at hChk
    | some cert =>
      rw [hCert] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at hChk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hCB, hCE1⟩, _⟩, hCPsi⟩, hCNo00⟩, hCGmc⟩, hCGmt⟩, hCGbE⟩, hCovAll⟩ := hChk
      have hGbNil : cert.gBounds = [] := by simpa using hCGbE
      obtain ⟨sk, hSkMem, hSkM⟩ := hCovAll sig hSigMem rep (List.mem_range.mpr hRepLt)
      obtain ⟨skIdx, hSkLt, hSkVal⟩ := List.getElem_of_mem hSkMem
      have hWF : checkSkel301D3WF sk cert.modeId = true := by
        have hSkLtA : skIdx < cert.skels.size := by simpa using hSkLt
        have hEqA : cert.skels[skIdx]'hSkLtA = sk := (Array.getElem_toList hSkLtA).symm.trans hSkVal
        rw [← hEqA]; exact checkSkel301D3WF_of_mem_cyclicDP h7Lt hDec hCert hSkLtA
      let P3 := skel301D3Props_of_wf hWF
      have hSkEq : cert.skels.getD skIdx default = sk := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hSkLt), Option.getD_some]
        exact (Array.getElem_toList (by simpa using hSkLt)).symm.trans hSkVal
      unfold checkSkelMatchesF1Ear1 at hSkM
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, hSigLen] at hSkM
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hSkKp⟩, hSkK⟩, hSkESz⟩, hSkDDDSz⟩, ⟨sh, hShM, hBranch⟩⟩ := hSkM
      have hSkK10 : sk.K = 10 := hSkK
      have hShLt : sh < 9 := List.mem_range.mp hShM
      have hAlignOf := zeroFan194_align_of_core h7Lt hDec hCert hCB hCE1 hCPsi hCNo00 hCGmc hCGmt hGbNil (by simpa using hSkLt) sk hSkEq hSkKp hSkK10 hSkESz hSkDDDSz hWF sh hShLt
      -- Construct `B1` (`shIdx (r0 + ·)`), prove `hEar0Pos`, and dispatch `mir = false / true`.
      have hB1_ex : ∃ (B1 : D3BaseCycle D hd3) (hB1L : B1.C.length = 9),
          (∀ u : Fin 9, B1.C.vertex (u.cast hB1L.symm) = B0.C.vertex (shIdx (r0 + u.val))) ∧
          (∀ u : Fin 9, (B1.st (u.cast hB1L.symm)).vR = (B0.st (shIdx (r0 + u.val))).vR ∧
            (B1.st (u.cast hB1L.symm)).ddsF = (B0.st (shIdx (r0 + u.val))).ddsF ∧
            (B1.st (u.cast hB1L.symm)).ddsV = (B0.st (shIdx (r0 + u.val))).ddsV) := by
        let rotV (i : Fin B0.C.length) : Fin B0.C.length := shIdx (r0 + i.val)
        have hRotRot (i : Fin B0.C.length) : rotV (finRotate B0.C.length i) = finRotate B0.C.length (rotV i) :=
          Fin.ext (by
            dsimp [rotV, shIdx]; rw [finRotate_val, finRotate_val]
            dsimp only
            rw [← Nat.add_assoc p0Fin.val r0, Nat.add_mod_mod, Nat.mod_add_mod,
                show p0Fin.val + r0 + (i.val + 1) = p0Fin.val + (r0 + i.val) + 1 by omega])
        have hRotInj : Function.Injective rotV := fun i j hij => by
          have hV := congrArg Fin.val hij; dsimp [rotV, shIdx] at hV
          have h1 := congrArg (fun x => (x + B0.C.length - (p0Fin.val + r0) % B0.C.length) % B0.C.length) hV
          rw [show p0Fin.val + (r0 + i.val) = (p0Fin.val + r0) + i.val by omega,
              show p0Fin.val + (r0 + j.val) = (p0Fin.val + r0) + j.val by omega,
              add_mod_sub_cancel B0.C.length_pos i.isLt,
              add_mod_sub_cancel B0.C.length_pos j.isLt] at h1
          exact Fin.ext h1
        let C1 : SimpleCycle (deepRingEdges D) :=
          { length := B0.C.length, length_pos := B0.C.length_pos,
            vertex := fun i => B0.C.vertex (rotV i),
            vertex_injective := B0.C.vertex_injective.comp hRotInj,
            edge_mem := fun i => by rw [hRotRot i]; exact B0.C.edge_mem (rotV i) }
        have hImg1 : Finset.univ.image C1.vertex = deepShellSites D := by
          rw [← B0.hImgDS]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C1]
          exact ⟨fun ⟨i, hi⟩ => ⟨rotV i, hi⟩, fun ⟨j, hj⟩ => by
            let i0 : Fin B0.C.length := ⟨(j.val + B0.C.length - (p0Fin.val + r0) % B0.C.length) % B0.C.length, Nat.mod_lt _ B0.C.length_pos⟩
            refine ⟨i0, ?_⟩
            have hE : rotV i0 = j := Fin.ext (by
              dsimp [rotV, shIdx, i0]
              rw [show (p0Fin.val + (r0 + (j.val + B0.C.length - (p0Fin.val + r0) % B0.C.length) % B0.C.length)) % B0.C.length =
                  ((p0Fin.val + r0) + (j.val + B0.C.length - (p0Fin.val + r0) % B0.C.length) % B0.C.length) % B0.C.length by
                  rw [Nat.add_assoc]]
              exact mod_add_sub_eq B0.C.length_pos j.isLt (s := p0Fin.val + r0))
            rw [hE, hj]⟩
        refine ⟨{ C := C1, hGe4 := B0.hGe4, st := fun i => B0.st (rotV i), hImgDS := hImg1,
                  hS := fun i => B0.hS (rotV i),
                  hNext := fun i => by dsimp only [C1]; rw [hRotRot i, B0.hNext (rotV i)],
                  hPrev := fun i => by
                    have h1 : rotV ((finRotate B0.C.length).symm i) = (finRotate B0.C.length).symm (rotV i) :=
                      (finRotate B0.C.length).injective (by rw [← hRotRot, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
                    dsimp only [C1]; rw [h1, B0.hPrev (rotV i)],
                  hVRL := fun i => (B0.hVRL (rotV i)).trans (congrArg (fun x => (B0.st x).vL) (hRotRot i).symm),
                  hFOutInj := fun _ _ h => hRotInj (B0.hFOutInj h),
                  hDdsUniq := fun f hf => by
                    obtain ⟨j, hj, hju⟩ := B0.hDdsUniq f hf
                    let i0 : Fin B0.C.length := ⟨(j.val + B0.C.length - (p0Fin.val + r0) % B0.C.length) % B0.C.length, Nat.mod_lt _ B0.C.length_pos⟩
                    have hE : rotV i0 = j := Fin.ext (by
                      dsimp [rotV, shIdx, i0]; rw [← Nat.add_assoc]
                      exact mod_add_sub_eq B0.C.length_pos j.isLt (s := p0Fin.val + r0))
                    exact ⟨i0, by change f ∈ (B0.st (rotV i0)).ddsF; rw [congrArg (fun x => (B0.st x).ddsF) hE]; exact hj, fun i hi => hRotInj (by rw [hju _ hi, hE])⟩,
                  hSumDds := by
                    have hSurj : Function.Surjective rotV :=
                      Finite.injective_iff_surjective.mp hRotInj
                    have hE := Equiv.sum_comp (Equiv.ofBijective rotV ⟨hRotInj, hSurj⟩) (fun j => (B0.st j).ddsF.length)
                    exact hE.trans B0.hSumDds,
                  hEulerD := B0.hEulerD, hDddLe1 := B0.hDddLe1,
                  hDssDir := fun i => by dsimp only [C1]; rw [hRotRot i]; exact B0.hDssDir (rotV i),
                  hSddDir := fun i r => B0.hSddDir (rotV i) r },
          hB0L, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨B1, hB1L, hB1V, hB1S⟩ := hB1_ex
      have hG1 := zeroFan194_ear_geometry D hT hm30 hd3 hK10 he1 hq0 ha0 hc2 hc1 hgT0 B1
      have hMatch1 (u : Fin 9) :
          let stU := B1.st (u.cast hB1L.symm); let (zU, eU) := sig.getD u.val default
          stU.vR = (zB ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
          ∀ j (hj : j < stU.ddsF.length),
            stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zB ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
            stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zB ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
        have hM := hMatch u; have hS := hB1S u
        rcases hG : sig.getD u.val default with ⟨zU, eU⟩; rw [hG] at hM; dsimp only at hM ⊢
        refine ⟨hS.1.trans hM.1, (congrArg List.length hS.2.1).trans hM.2.1, fun j hj => ?_⟩
        have hj0 : j < (B0.st (shIdx (r0 + u.val))).ddsF.length := by rwa [← hS.2.1]
        have hVGet {l1 l2 : List (Fin D.m)} (he : l1 = l2) {k : Nat} (hk1 : k < l1.length) (hk2 : k < l2.length) :
            l1[k]'hk1 = l2[k]'hk2 := by subst he; rfl
        exact ⟨(hVGet hS.2.2 _ _).trans (hM.2.2 j hj0).1, (hVGet hS.2.2 _ _).trans (hM.2.2 j hj0).2⟩
      have hPrev1F : B1.C.vertex ((⟨rep, hRepLt⟩ : Fin 9).cast hB1L.symm) =
          shellRing P0 ((⟨(tCut0.val + 9) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK10.symm) := by
        have hV := hB1V ⟨rep, hRepLt⟩; rw [hRepIdx] at hV; exact hV.trans hqPrev
      let s0_1 : Nat := (tCut0.val + 10 - (rep + 1)) % 10
      obtain ⟨hS0_1Lt, hR0_1, hEarPosF⟩ :=
        earPosFromCut D hT hm30 hd3 hK10 he1 hq0 ha0 hc2 hc1 hgT0 B1 hB1L rep hRepLt tCut0.val htCutLt hSCutEq0 hPrev1F
      rcases hBranch with ⟨hEM, pk, hPkM, hPE⟩ | ⟨hEM, pk, hPkM, hPE⟩
      · -- `mir = false`
        have hPk : pk = 0 ∨ pk = 1 ∨ pk = 2 := by simpa using hPkM
        have hEMEq : sk.ears.toList.map (·.1) = [(rep + sh) % 9] := by
          unfold earsMatch1 at hEM; simpa using hEM
        have hDDD0 : ∀ j : Fin sk.dddEdgeNbrs.size,
            let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} :=
              ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zB
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D.Face, g ∈ dddFaces D ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 hSkDDDSz
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h0
            simpa only [Fin.getElem_fin, show j.val = 0 by omega] using h0
          rw [hItem]
          have hZ (k v : Nat) (hk : k < 3) (hv : d3Perm3 pk k = v) :
              ((((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zB)
                ⟨v % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zB ⟨k, hk⟩).val := by
            have hLt : v < 3 := hv ▸ d3Perm3_lt pk k hk; dsimp only [Equiv.trans_apply]; congr 1
            exact congrArg zB ((p3Equiv pk).injective (show p3Equiv pk ((p3Equiv pk).symm _) = p3Equiv pk ⟨k, hk⟩ by
              rw [(p3Equiv pk).apply_symm_apply]; exact Fin.ext (by
                change v % sk.d = (p3Equiv pk ⟨k, hk⟩).val
                rw [P3.hd, p3Equiv_val (by omega) hk, hv, Nat.mod_eq_of_lt hLt])))
          refine ⟨fDDD, hfDDD, ?_⟩; rw [hDirZ]
          dsimp only
          rcases hPk with rfl | rfl | rfl
          · rw [hZ 0 0 (by decide) rfl, hZ 1 1 (by decide) rfl, hZ 2 2 (by decide) rfl]; rfl
          · rw [hZ 0 1 (by decide) rfl, hZ 1 2 (by decide) rfl, hZ 2 0 (by decide) rfl]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
          · rw [hZ 0 2 (by decide) rfl, hZ 1 0 (by decide) rfl, hZ 2 1 (by decide) rfl]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
        exact hAlignOf D hT ha0 hm30 hd3 hK10 he1 hq0 hB17 hc1 hc2 hgC3 hgT0
          B1 hB1L zB sig hSigLen hSigLt3 hMatch1 rep hRepLt s0_1 hS0_1Lt hR0_1 hEarPosF
          hEMEq pk (by omega) hPE hDDD0
      · -- `mir = true`
        have hPk : pk = 3 ∨ pk = 4 ∨ pk = 5 := by simpa using hPkM
        let rep' := (9 + 9 - 2 - rep) % 9
        have hRep'Lt : rep' < 9 := Nat.mod_lt _ (by decide)
        have hEMEq : sk.ears.toList.map (·.1) = [(rep' + sh) % 9] := by
          unfold earsMatch1 at hEM; simpa [rep'] using hEM
        have hInv := reflectCover_d3_invariants D hT
        let D' := reflectCover D
        obtain ⟨B', hB'L, hB'⟩ := reflectD3BaseCycle_f1 D hT hm30 (by omega : deepCount D = 3) B1
        have hB'L9 : B'.C.length = 9 := hB'L.trans hB1L
        let zB' : Fin 3 ≃ {v : Fin D'.m // v ∈ DeepSites D'} :=
          zB.trans (Equiv.subtypeEquivRight fun v => by rw [reflectCover_DeepSites])
        have hRevSigL : (d3RevSig sig).length = 9 := by simp [d3RevSig, hSigLen]
        have hRevSigLt : ∀ x ∈ d3RevSig sig, x.1 < 3 ∧ ∀ p ∈ x.2.toList, p.1 < 3 ∧ p.2 < 3 := by
          intro x hx; simp only [d3RevSig, List.mem_map, List.mem_range] at hx
          obtain ⟨k, hk, rfl⟩ := hx
          have hG1 : sig.getD (((sig.length - 1 - k) % sig.length + sig.length - 1) % sig.length) default ∈ sig := by
            rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
          have hG2 : sig.getD ((sig.length - 1 - k) % sig.length) default ∈ sig := by
            rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
          refine ⟨(hSigLt3 _ hG1).1, fun p hp => ?_⟩
          rw [show ((sig.getD ((sig.length - 1 - k) % sig.length) default).2.toList.reverse.map (fun x => (x.2, x.1))).toArray.toList =
              (sig.getD ((sig.length - 1 - k) % sig.length) default).2.toList.reverse.map (fun x => (x.2, x.1)) from by simp] at hp
          simp only [List.mem_map, List.mem_reverse] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          have hQ := (hSigLt3 _ hG2).2 q hq
          exact ⟨hQ.2, hQ.1⟩
        have hRevMatch (u : Fin 9) :
            let stU := B'.st (u.cast hB'L9.symm); let (zU, eU) := (d3RevSig sig).getD u.val default
            stU.vR = (zB' ⟨zU % 3, Nat.mod_lt _ (by decide)⟩).val ∧ stU.ddsF.length = eU.size ∧
            ∀ j (hj : j < stU.ddsF.length),
              stU.ddsV[j + 1]'(by rw [stU.hLen]; omega) = (zB' ⟨(eU.getD j default).1 % 3, Nat.mod_lt _ (by decide)⟩).val ∧
              stU.ddsV[j]'(by rw [stU.hLen]; omega) = (zB' ⟨(eU.getD j default).2 % 3, Nat.mod_lt _ (by decide)⟩).val := by
          let i : Fin 9 := ⟨8 - u.val, by omega⟩
          let iP : Fin 9 := ⟨(i.val + 8) % 9, Nat.mod_lt _ (by decide)⟩
          have hRevEq : (⟨B1.C.length - 1 - (u.cast hB1L.symm).val, by omega⟩ : Fin B1.C.length) = i.cast hB1L.symm :=
            Fin.ext (by dsimp [i]; omega)
          have hSpec := hB' (u.cast hB1L.symm)
          dsimp only at hSpec
          have hB'StEq : ∀ (x y : Fin B'.C.length), x = y →
              (B'.st x).vR = (B'.st y).vR ∧ (B'.st x).ddsF.length = (B'.st y).ddsF.length ∧
              (B'.st x).ddsV = (B'.st y).ddsV := by
            rintro x _ rfl; exact ⟨rfl, rfl, rfl⟩
          have hB1StEq : ∀ (x y : Fin B1.C.length), x = y →
              (B1.st x).vL = (B1.st y).vL ∧ (B1.st x).vR = (B1.st y).vR ∧
              (B1.st x).ddsF.length = (B1.st y).ddsF.length ∧ (B1.st x).ddsV = (B1.st y).ddsV := by
            rintro x _ rfl; exact ⟨rfl, rfl, rfl, rfl⟩
          have hS1 := hB1StEq _ _ hRevEq
          have hG : (d3RevSig sig).getD u.val default =
              ((sig.getD iP.val default).1,
               ((sig.getD i.val default).2.toList.reverse.map Prod.swap).toArray) := by
            unfold d3RevSig
            rw [List.getD_eq_getElem _ _ (by simp [hSigLen, u.isLt]), List.getElem_map, List.getElem_range]
            simp only [hSigLen, iP, i]
            rw [show 9 - 1 - u.val = 8 - u.val by omega,
                Nat.mod_eq_of_lt (show 8 - u.val < 9 by omega),
                show (8 - u.val + 9 - 1) % 9 = (8 - u.val + 8) % 9 by omega]
            rfl
          rw [hG]; dsimp only
          have hMi := hMatch1 i; rcases hGi : sig.getD i.val default with ⟨zi, ei⟩; rw [hGi] at hMi; dsimp only at hMi
          have hMiP := hMatch1 iP; rcases hGiP : sig.getD iP.val default with ⟨ziP, eiP⟩; rw [hGiP] at hMiP; dsimp only at hMiP
          have hPrevVR : (B1.st (i.cast hB1L.symm)).vL = (B1.st (iP.cast hB1L.symm)).vR := by
            have h := B1.hVRL (iP.cast hB1L.symm)
            rw [show finRotate B1.C.length (iP.cast hB1L.symm) = i.cast hB1L.symm from
              Fin.ext (by rw [finRotate_val]; dsimp [iP, i]; rw [hB1L]; omega)] at h
            exact h.symm
          have hVR : (B'.st (u.cast hB'L9.symm)).vR = (zB' ⟨ziP % 3, Nat.mod_lt _ (by decide)⟩).val :=
            hSpec.2.1.trans (hS1.1.trans (hPrevVR.trans hMiP.1))
          have hFL : (B'.st (u.cast hB'L9.symm)).ddsF.length = ((ei.toList.reverse.map Prod.swap).toArray).size := by
            rw [show (B'.st (u.cast hB'L9.symm)).ddsF.length = (B1.st (i.cast hB1L.symm)).ddsF.length from
              hSpec.2.2.1.trans hS1.2.2.1, hMi.2.1]
            simp
          refine ⟨hVR, hFL, fun j hj => ?_⟩
          have hjI : j < (B1.st (i.cast hB1L.symm)).ddsF.length := by
            rw [← hS1.2.2.1, ← hSpec.2.2.1]; exact hj
          have hjE : j < ei.size := by omega
          let j0 := (B1.st (i.cast hB1L.symm)).ddsF.length - 1 - j
          have hj0I : j0 < (B1.st (i.cast hB1L.symm)).ddsF.length := by omega
          have hj0E : j0 < ei.size := by omega
          have hVRev : (B'.st (u.cast hB'L9.symm)).ddsV = (B1.st (i.cast hB1L.symm)).ddsV.reverse :=
            hSpec.2.2.2.trans (congrArg List.reverse hS1.2.2.2)
          have hVGet {l1 l2 : List (Fin D.m)} (he : l1 = l2) {k : Nat} (hk1 : k < l1.length) (hk2 : k < l2.length) :
              l1[k]'hk1 = l2[k]'hk2 := by subst he; rfl
          have hLhs1 : (B'.st (u.cast hB'L9.symm)).ddsV[j + 1]'(by rw [(B'.st _).hLen]; omega) =
              (B1.st (i.cast hB1L.symm)).ddsV[j0]'(by rw [(B1.st _).hLen]; omega) := by
            have := hVGet hVRev (show j + 1 < (B'.st (u.cast hB'L9.symm)).ddsV.length by rw [(B'.st _).hLen]; omega)
              (show j + 1 < (B1.st (i.cast hB1L.symm)).ddsV.reverse.length by simp [(B1.st _).hLen]; omega)
            rw [this, List.getElem_reverse]; congr 1; have := (B1.st (i.cast hB1L.symm)).hLen; omega
          have hLhs2 : (B'.st (u.cast hB'L9.symm)).ddsV[j]'(by rw [(B'.st _).hLen]; omega) =
              (B1.st (i.cast hB1L.symm)).ddsV[j0 + 1]'(by rw [(B1.st _).hLen]; omega) := by
            have := hVGet hVRev (show j < (B'.st (u.cast hB'L9.symm)).ddsV.length by rw [(B'.st _).hLen]; omega)
              (show j < (B1.st (i.cast hB1L.symm)).ddsV.reverse.length by simp [(B1.st _).hLen]; omega)
            rw [this, List.getElem_reverse]; congr 1; have := (B1.st (i.cast hB1L.symm)).hLen; omega
          have hSwapGet : (ei.toList.reverse.map Prod.swap).toArray.getD j default =
              ((ei.getD j0 default).2, (ei.getD j0 default).1) := by
            have hj0Eq : j0 = ei.size - 1 - j := by dsimp [j0]; rw [hMi.2.1]
            have hLenR : j < (ei.toList.reverse.map Prod.swap).length := by simp; omega
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hLenR), Option.getD_some,
                List.getElem_toArray, List.getElem_map, List.getElem_reverse, Array.getElem_toList,
                show ei.getD j0 default = ei[j0]'hj0E by simp [Array.getD, hj0E]]
            have hIdxEq : ei.toList.length - 1 - j = j0 := by rw [Array.length_toList, hj0Eq]
            simp only [Prod.swap, hIdxEq]
          rw [hLhs1, hLhs2, hSwapGet]
          exact ⟨(hMi.2.2 j0 hj0I).2, (hMi.2.2 j0 hj0I).1⟩
        obtain ⟨sh0, hSh0Lt, hRevRing⟩ := reflectCover_shellRing_rev D hT ha0 (Or.inr ⟨he1, hq0⟩) hK10
        let tCut2 := (sh0 + 10 - tCut0.val) % 10
        have hTCut2Lt : tCut2 < 10 := Nat.mod_lt _ (by decide)
        let P' := cPatch D' hInv.1 (hInv.2.2.2.2.2.1.trans ha0)
        let cd' := extractSingleEarCutData D' hInv.1 (canonicalCoreCover D' hInv.1 (hInv.2.2.2.2.2.1.trans ha0)) P'
          (singleEar_oooBoundaryEdges_eq_of_cover D' hInv.1 (hInv.2.2.2.2.2.2.1.trans he1) (hInv.2.2.2.2.2.2.2.1.trans hq0))
        have hPureEq' : pureShellSites D' = pureShellSites D := by
          ext w; dsimp only [D']; simp only [pureShellSites, Finset.mem_filter, reflectCover_ShellSites, reflectCover_DeepSites, reflectCover_adj_iff D]
        have hG' := zeroFan194_ear_geometry D' hInv.1 (hInv.2.1.trans hm30) (hInv.2.2.2.1.trans hd3)
          (hInv.2.2.2.2.1.trans hK10) (hInv.2.2.2.2.2.2.1.trans he1) (hInv.2.2.2.2.2.2.2.1.trans hq0)
          (hInv.2.2.2.2.2.1.trans ha0) (hInv.2.2.2.2.2.2.2.2.2.1.trans hc2)
          (hInv.2.2.2.2.2.2.2.2.1.trans hc1)
          (by rw [(reflectCover_maxCore_maxTip D hT.1).2]; exact hgT0) B'
        have hSCutEq' : cd'.sCut = cd0.sCut := by
          have hm : cd'.sCut ∈ pureShellSites D' := by rw [hG'.2.2.1]; exact Finset.mem_singleton_self _
          rw [hPureEq', hG0.2.2.1, Finset.mem_singleton] at hm; exact hm
        have hCut2 : shellRing P' ((⟨tCut2 % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast (hInv.2.2.2.2.1.trans hK10).symm) = cd'.sCut := by
          have hR := hRevRing ⟨tCut2, hTCut2Lt⟩
          dsimp only at hR
          have hM : (sh0 + 10 - tCut2) % 10 = tCut0.val := by dsimp [tCut2]; omega
          rw [show (⟨tCut2 % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ⟨tCut2, hTCut2Lt⟩ from Fin.ext (Nat.mod_eq_of_lt hTCut2Lt),
              hR, show (⟨(sh0 + 10 - tCut2) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ⟨tCut0.val % 10, Nat.mod_lt _ (by decide)⟩ from
                Fin.ext (by dsimp; rw [hM, Nat.mod_eq_of_lt htCutLt]), hSCutEq0, hSCutEq']
        have hPrev2 : B'.C.vertex ((⟨rep', hRep'Lt⟩ : Fin 9).cast hB'L9.symm) =
            shellRing P' ((⟨(tCut2 + 9) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast (hInv.2.2.2.2.1.trans hK10).symm) := by
          have hR := hRevRing ⟨(tCut2 + 9) % 10, Nat.mod_lt _ (by decide)⟩; dsimp only at hR
          have hM : (sh0 + 10 - (tCut2 + 9) % 10) % 10 = (tCut0.val + 1) % 10 := by dsimp [tCut2]; omega
          rw [hR]
          have hRHS : shellRing P0 ((⟨(sh0 + 10 - (tCut2 + 9) % 10) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK10.symm) =
              shellRing P0 ((⟨(s0_1 + (rep + 2)) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10).cast hK10.symm) := by
            congr 1; exact Fin.ext (by dsimp [s0_1]; omega)
          rw [hRHS]
          have hB'V : B'.C.vertex ((⟨rep', hRep'Lt⟩ : Fin 9).cast hB'L9.symm) =
              B1.C.vertex ((⟨8 - rep', by omega⟩ : Fin 9).cast hB1L.symm) := by
            have hSpec := (hB' ((⟨rep', hRep'Lt⟩ : Fin 9).cast hB1L.symm)).1
            dsimp only at hSpec
            rw [show ((⟨rep', hRep'Lt⟩ : Fin 9).cast hB1L.symm).cast (by omega) =
              (⟨rep', hRep'Lt⟩ : Fin 9).cast hB'L9.symm from rfl] at hSpec
            refine hSpec.trans (congrArg B1.C.vertex (Fin.ext (by dsimp; omega)))
          rw [hB'V]
          by_cases hRep8 : rep = 8
          · have hIdx : 8 - rep' = 0 := by dsimp [rep']; omega
            have hM0 : (s0_1 + (rep + 2)) % 10 = (s0_1 + 0) % 10 := by omega
            have h0 := (hEarPosF ⟨0, by decide⟩).2; simp only [Nat.zero_le, ↓reduceIte] at h0
            rw [cRing_eq_shellRing_shift] at h0
            rw [show (⟨8 - rep', by omega⟩ : Fin 9) = ⟨0, by decide⟩ from Fin.ext hIdx, ← h0]
            congr 1; exact Fin.ext (by dsimp; omega)
          · have hIdx : 8 - rep' = rep + 1 := by dsimp [rep']; omega
            have h1 := (hEarPosF ⟨rep + 1, by omega⟩).2
            simp only [show ¬(rep + 1 ≤ rep) by omega, ↓reduceIte] at h1
            rw [cRing_eq_shellRing_shift] at h1
            rw [show (⟨8 - rep', by omega⟩ : Fin 9) = ⟨rep + 1, by omega⟩ from Fin.ext hIdx, ← h1]
        let s0_2 : Nat := (tCut2 + 10 - (rep' + 1)) % 10
        obtain ⟨hS0_2Lt, hR0_2, hEarPosR⟩ :=
          earPosFromCut D' hInv.1 (hInv.2.1.trans hm30) (hInv.2.2.2.1.trans hd3)
            (hInv.2.2.2.2.1.trans hK10) (hInv.2.2.2.2.2.2.1.trans he1)
            (hInv.2.2.2.2.2.2.2.1.trans hq0) (hInv.2.2.2.2.2.1.trans ha0)
            (hInv.2.2.2.2.2.2.2.2.2.1.trans hc2) (hInv.2.2.2.2.2.2.2.2.1.trans hc1)
            (by rw [(reflectCover_maxCore_maxTip D hT.1).2]; exact hgT0)
            B' hB'L9 rep' hRep'Lt tCut2 hTCut2Lt hCut2 hPrev2
        have hDDD' : ∀ j : Fin sk.dddEdgeNbrs.size,
            let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
            let deepBij : Fin sk.d ≃ {v : Fin D'.m // v ∈ DeepSites D'} :=
              ((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zB'
            let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
            ∃ g : D'.Face, g ∈ dddFaces D' ∧ dirE g = {(z d0, z d1), (z d1, z d2), (z d2, z d0)} := fun j => by
          have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by
            have h0 := P3.hDDD0 hSkDDDSz
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h0
            simpa only [Fin.getElem_fin, show j.val = 0 by omega] using h0
          rw [hItem]
          have hZ (k v : Nat) (hk : k < 3) (hv : d3Perm3 pk k = v) :
              ((((Fin.castOrderIso P3.hd).toEquiv.trans (p3Equiv pk).symm).trans zB')
                ⟨v % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val = (zB ⟨k, hk⟩).val := by
            have hLt : v < 3 := hv ▸ d3Perm3_lt pk k hk
            dsimp only [zB', Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
            have hEq : (p3Equiv pk).symm ((Fin.castOrderIso P3.hd).toEquiv ⟨v % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩) = ⟨k, hk⟩ :=
              (p3Equiv pk).injective (by
                rw [(p3Equiv pk).apply_symm_apply]
                exact Fin.ext (by
                  change v % sk.d = (p3Equiv pk ⟨k, hk⟩).val
                  rw [P3.hd, p3Equiv_val (by omega) hk, hv, Nat.mod_eq_of_lt hLt]))
            exact congrArg (fun x => (zB x).val) hEq
          refine ⟨reflectFaceEquiv D fDDD,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              show ((reflectFaceEquiv D fDDD).val ∩ DeepSites D').card = 3
              dsimp only [D']; rw [reflectCover_DeepSites]
              exact (Finset.mem_filter.mp hfDDD).2⟩, ?_⟩
          have hSwap := reflectCover_dirE_tri D fDDD hDirZ
          rw [hSwap]; dsimp only
          rcases hPk with rfl | rfl | rfl
          · rw [hZ 0 2 (by decide) rfl, hZ 1 1 (by decide) rfl, hZ 2 0 (by decide) rfl]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
          · rw [hZ 0 0 (by decide) rfl, hZ 1 2 (by decide) rfl, hZ 2 1 (by decide) rfl]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
          · rw [hZ 0 1 (by decide) rfl, hZ 1 0 (by decide) rfl, hZ 2 2 (by decide) rfl]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
        exact hAlignOf D' hInv.1 (hInv.2.2.2.2.2.1.trans ha0) (hInv.2.1.trans hm30)
          (hInv.2.2.2.1.trans hd3) (hInv.2.2.2.2.1.trans hK10)
          (hInv.2.2.2.2.2.2.1.trans he1) (hInv.2.2.2.2.2.2.2.1.trans hq0)
          (hInv.2.2.1.trans hB17) (hInv.2.2.2.2.2.2.2.2.1.trans hc1) (hInv.2.2.2.2.2.2.2.2.2.1.trans hc2)
          (by rw [(reflectCover_maxCore_maxTip D hT.1).1]; exact hgC3)
          (by rw [(reflectCover_maxCore_maxTip D hT.1).2]; exact hgT0)
          B' hB'L9 zB' (d3RevSig sig) hRevSigL hRevSigLt hRevMatch rep' (Nat.mod_lt _ (by decide))
          s0_2 hS0_2Lt hR0_2 hEarPosR hEMEq pk (by omega) hPE hDDD'

/-! ## Section 3: Final Zero-Fan Dispatch Exports -/

private theorem decodeFdBundlePair_unpack {fdIdx : Nat} {pi : Fin 20} {bi : Nat}
    {rawBun rawPot : Array Int}
    {bun : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4RawBundle}
    {pots : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4PotSlice}
    (h : decodeFdBundlePair fdIdx = some (pi, bi, rawBun, rawPot, bun, pots)) :
    ∃ (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size),
      (k4BunPayloads pi)[bi].decode = some rawBun ∧
      (k4PotPayloads pi)[bi].decode = some rawPot ∧
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle rawBun = some bun ∧
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot rawPot = some pots := by
  unfold decodeFdBundlePair at h
  cases hLoc : k4BundleLoc fdIdx with
  | none => simp [hLoc] at h
  | some loc =>
    rcases loc with ⟨pi', bi'⟩; simp only [hLoc] at h
    cases hBOpt : (k4BunPayloads pi')[bi']? with
    | none => simp [hBOpt] at h
    | some bPay =>
      cases hPOpt : (k4PotPayloads pi')[bi']? with
      | none => simp [hBOpt, hPOpt] at h
      | some pPay =>
        simp only [hBOpt, hPOpt] at h
        cases hDB : bPay.decode with
        | none => simp [hDB] at h
        | some rb =>
          cases hDP : pPay.decode with
          | none => simp [hDB, hDP] at h
          | some rp =>
            simp only [hDB, hDP] at h
            cases hBun : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle rb with
            | none => simp [hBun] at h
            | some b =>
              cases hPot : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot rp with
              | none => simp [hBun, hPot] at h
              | some p =>
                simp only [hBun, hPot, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                obtain ⟨hbi, hBEq⟩ := Array.getElem?_eq_some_iff.mp hBOpt
                obtain ⟨hpi, hPEq⟩ := Array.getElem?_eq_some_iff.mp hPOpt
                exact ⟨hbi, hpi, by rwa [hBEq], by rwa [hPEq], hBun, hPot⟩

private theorem checkFdSliceRouteStrict_to_real' {fdIdx si : Nat} {box : DomainBox}
    (h : checkFdSliceRouteStrict fdIdx si box = true) :
    checkFdSliceRouteReal fdIdx si box = true := by
  unfold checkFdSliceRouteStrict at h; unfold checkFdSliceRouteReal
  cases hDec : decodeFdBundlePair fdIdx with
  | none => simp [hDec] at h
  | some tup =>
    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
    simp only [hDec, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2.1⟩, h.1.1.1.2⟩, h.1.1.2⟩

private theorem close_m30_a0_slice_direct'
    (hParity : K4ShardOnlineParityHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {pi : Fin 20} {bi si : Nat}
    {rawBun rawPot : Array Int}
    {bun : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4RawBundle}
    {pots : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4PotSlice}
    (hbi : bi < (k4BunPayloads pi).size) (hpi : bi < (k4PotPayloads pi).size)
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hdP : (k4PotPayloads pi)[bi].decode = some rawPot)
    (hB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle rawBun = some bun)
    (hP : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot rawPot = some pots)
    (hsi : si < bun.slices.size) (box : DomainBox)
    (hBox : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkRawSliceMatchesBox
      bun (bun.slices.getD si default) box none = true)
    (hC2Box : DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.checkRawSliceC2PriceBoxGuard
      (bun.slices.getD si default) box = true)
    (hMem : extractDomainPoint D ∈ box)
    (ha0 : (bun.slices.getD si default).a = 0)
    (hA0At : ∀ {cache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache},
      @K4A0ParamsAt D hT
        (DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.nkK2Evaluator
          DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.actualK4_hK2)
        cache bun (bun.slices.getD si default) (pots.getD si default)) : False := by
  obtain ⟨_, cache, hcache, hBunOk⟩ :=
    DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.checkK4OnlineShardPayloads_bundle_ok
      (DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.nkK2Evaluator
        DiskCovering.N30.Lower.Residual.FlowDuality.Dispatch.actualK4_hK2)
      (k4BunPayloads pi) (k4PotPayloads pi) (k4HintPayload pi)
      (hParity pi (actualK4FlowShardVerified pi))
  exact DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.k4_slice_payload_final_closed_a0
    D hT (k4BunPayloads pi)[bi] (k4PotPayloads pi)[bi]
    hcache (hBunOk bi hbi hpi)
    (DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.checkK4BundlePayloadAllGuards_of_shard
      (actualK4AllShardGuards.allGuards pi) hbi)
    hdB hdP hB hP si hsi box hBox hC2Box hMem ha0
    (DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.m30_multiDeep_deepGraphConnected_of_cover D hT hm30)
    (fun hm29 => by omega)
    (hA0At (cache := cache))
    (fun _ _ _ _ _ _ _ hm29 => by omega)

private theorem close_m30_route_table_mem_direct'
    (hParity : K4ShardOnlineParityHyp) (hK4A1 : K4A1SliceClosedHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {tbl : List FdSliceRouteEntry}
    (hTblOk : tbl.all (fun e => checkFdSliceRouteStrict e.fdIdx e.si e.box) = true)
    (hTblExtra : tbl.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, _) =>
        let sl := bun.slices.getD e.si default
        decide (2 ≤ sl.d) && DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuard sl e.box
      | none => false) = true)
    (hHit : ∃ e ∈ tbl, extractDomainPoint D ∈ e.box) : False := by
  obtain ⟨e, he, hMem⟩ := hHit
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hB, hP, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound (checkFdSliceRouteStrict_to_real' (List.all_eq_true.mp hTblOk e he))
  have hDec : decodeFdBundlePair e.fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
    unfold decodeFdBundlePair
    simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]
  have hEx := List.all_eq_true.mp hTblExtra e he
  rw [hDec] at hEx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEx
  have haLe1 : (bun.slices.getD e.si default).a ≤ 1 := by
    have haLe := attachedLeafCount_le_one_of_m30 D hT hm30
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkRawSliceMatchesBox at hBox
    cases hk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
    | none => simp [hk] at hBox
    | some _ =>
      simp only [hk, Bool.and_eq_true, beq_iff_eq] at hBox
      have haEq := hBox.1.1.1.1.1.1.1.2
      rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hMem
      have haM := hMem.2.2.2.2.2.2.1
      rw [haEq, IntInterval.point, IntInterval.mem_iff] at haM
      dsimp [extractDomainPoint] at haM; omega
  by_cases ha0 : (bun.slices.getD e.si default).a = 0
  · exact close_m30_a0_slice_direct' hParity D hT hm30 hbi hpi hdB hdP hB hP hsi e.box hBox hC2 hMem ha0
      (fun {cache} => DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded
        (hParity ⟨4, by decide⟩ (actualK4FlowShardVerified ⟨4, by decide⟩))
        D hT hbi hpi hdB hdP hB hP hsi e.box hBox hC2 hEx.2 hMem ha0 (fun hd1 => by omega))
  · exact hK4A1 D hT hbi hpi hdB hdP hB hP hsi e.box hBox hC2 hMem (by omega)

private theorem close_m30_route_table_mem_a0_only'
    (hParity : K4ShardOnlineParityHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    {tbl : List FdSliceRouteEntry}
    (hTblOk : tbl.all (fun e => checkFdSliceRouteStrict e.fdIdx e.si e.box) = true)
    (hTblExtra : tbl.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, _) =>
        let sl := bun.slices.getD e.si default
        decide (2 ≤ sl.d) && DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.checkA0BoxExtraGuard sl e.box
      | none => false) = true)
    (hA0Tbl : tbl.all (fun e =>
      match decodeFdBundlePair e.fdIdx with
      | some (_, _, _, _, bun, _) => (bun.slices.getD e.si default).a == 0
      | none => false) = true)
    (hHit : ∃ e ∈ tbl, extractDomainPoint D ∈ e.box) : False := by
  obtain ⟨e, he, hMem⟩ := hHit
  have hA0E := List.all_eq_true.mp hA0Tbl e he
  obtain ⟨pi, bi, rawBun, rawPot, bun, pots, hbi, hpi, hLoc, hdB, hdP, hB, hP, hsi, hBox, hC2⟩ :=
    fdSliceRouteReal_sound (checkFdSliceRouteStrict_to_real' (List.all_eq_true.mp hTblOk e he))
  have hDec : decodeFdBundlePair e.fdIdx = some (pi, bi, rawBun, rawPot, bun, pots) := by
    unfold decodeFdBundlePair
    simp [hLoc, Array.getElem?_eq_getElem hbi, Array.getElem?_eq_getElem hpi, hdB, hdP, hB, hP]
  rw [hDec] at hA0E
  have hEx := List.all_eq_true.mp hTblExtra e he
  rw [hDec] at hEx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEx
  have ha0 : (bun.slices.getD e.si default).a = 0 := beq_iff_eq.mp hA0E
  exact close_m30_a0_slice_direct' hParity D hT hm30 hbi hpi hdB hdP hB hP hsi e.box hBox hC2 hMem ha0
    (fun {cache} => DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded
      (hParity ⟨4, by decide⟩ (actualK4FlowShardVerified ⟨4, by decide⟩))
      D hT hbi hpi hdB hdP hB hP hsi e.box hBox hC2 hEx.2 hMem ha0 (fun hd1 => by omega))

/-- **Field #1 (`zeroFanTopo151719Route`) — no `hA0Ok`, ALL 3 Residual Obligations Eliminated!** -/
theorem zeroFanTopo151719Route_closed
    (hParity : K4ShardOnlineParityHyp)
    (hK4A1 : K4A1SliceClosedHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D) (hZ : ZeroFanEarChordCase D)
    (hBne18 : D.B ≠ 18)
    (hRt : TopoB151719K4Route D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) : False := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hdHi := m30_deepCount_le_23_sub_B D hT hm30
  have hc2Le := doublePocketCount_le_one_of_m30 D hT hm30
  have haLe := attachedLeafCount_le_one_of_m30 D hT hm30
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hA1NoC2 : attachedLeafCount D = 1 → doublePocketCount D = 0 := fun ha1 => by
    rcases hRt with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> omega
  have hHit : ∀ e ∈ zeroFan151719Table, extractDomainPoint D ∈ e.box → False := fun e he hm =>
    close_m30_route_table_mem_direct' hParity hK4A1 D hT hm30 zeroFan151719Table_ok
      DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar.zeroFan151719Table_extra_ok ⟨e, he, hm⟩
  have hC1Pos := hZ.2.1; have hC1Le := hZ.2.2.1; have hWl := hZ.2.2.2.2.2.2
  have hMemG : ∀ {m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat},
      D.m = m → D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      quadCapCount D = e2 → attachedLeafCount D = a →
      c1Lo ≤ singlePocketCount D → singlePocketCount D ≤ c1Hi →
      c2Lo ≤ doublePocketCount D → doublePocketCount D ≤ c2Hi →
      fLo ≤ dddFaceCount D → dddFaceCount D ≤ fHi →
      gCLo ≤ maxCoreFanDegree D → maxCoreFanDegree D ≤ gCHi →
      gTLo ≤ maxTipFanDegree D → maxTipFanDegree D ≤ gTHi →
      extractDomainPoint D ∈ mkK4RouteBoxG m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi := by
    intros m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi
      hm hB hK hd he1 he2 ha h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hK]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he1]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha]
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · cases (extractDomainPoint D).regime <;> rfl
  rcases hWl with ⟨_, hq0, ⟨hB16, he1, hc1⟩ | ⟨hB17, he1Lo, he1Hi⟩ | ⟨hB18, _⟩ |
      ⟨hB19, he1Lo, he1Hi, ha0, hc20⟩⟩ | ⟨hB18, _⟩
  · have ha0 := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB16 (by omega)
    have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 ∨
      deepCount D = 5 ∨ deepCount D = 6 ∨ deepCount D = 7 by omega) with hd | hd | hd | hd | hd | hd
    · exact hHit ⟨33, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 1 1 0 0 0 0 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨36, 0, mkK4RouteBoxG 30 16 11 3 1 0 0 1 1 0 0 0 1 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax
      by_cases hf_eq2 : dddFaceCount D = 2
      · exact hHit ⟨12, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 0 0 2 2 0 3 0 0⟩ (by simp [zeroFan151719Table])
          (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (Nat.zero_le _) hgC3 (by omega) (by omega))
      · exact hHit ⟨37, 0, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 0 0 0 1 0 3 0 0⟩ (by simp [zeroFan151719Table])
          (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨37, 1, mkK4RouteBoxG 30 16 9 5 1 0 0 1 1 0 0 0 4 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨37, 2, mkK4RouteBoxG 30 16 8 6 1 0 0 1 1 0 0 0 6 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨37, 3, mkK4RouteBoxG 30 16 7 7 1 0 0 1 1 0 0 0 8 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨33, 0, mkK4RouteBoxG 30 16 12 2 1 0 0 1 1 1 1 0 0 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨33, 1, mkK4RouteBoxG 30 16 11 3 1 0 0 1 1 1 1 0 1 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨33, 2, mkK4RouteBoxG 30 16 10 4 1 0 0 1 1 1 1 0 2 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨34, 0, mkK4RouteBoxG 30 16 9 5 1 0 0 1 1 1 1 0 4 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨34, 1, mkK4RouteBoxG 30 16 8 6 1 0 0 1 1 1 1 0 6 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC3 (by omega) (by omega))
    · exact hHit ⟨34, 2, mkK4RouteBoxG 30 16 7 7 1 0 0 1 1 1 1 0 8 0 3 0 3⟩ (by simp [zeroFan151719Table])
        (hMemG hm30 hB16 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC3 (by omega) (by omega))
  · have hConn := deepGraphConnected_of_m30 D hT hm30
    by_cases hd5 : 5 ≤ deepCount D
    · rcases (show deepCount D = 5 ∨ deepCount D = 6 by omega) with hd | hd
      · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
      · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    have hMemE1 : ∀ {m B K d e1Lo e1Hi e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat},
        D.m = m → D.B = B → shellCount D = K → deepCount D = d →
        e1Lo ≤ singleEarCount D → singleEarCount D ≤ e1Hi →
        quadCapCount D = e2 → attachedLeafCount D = a →
        c1Lo ≤ singlePocketCount D → singlePocketCount D ≤ c1Hi →
        c2Lo ≤ doublePocketCount D → doublePocketCount D ≤ c2Hi →
        fLo ≤ dddFaceCount D → dddFaceCount D ≤ fHi →
        gCLo ≤ maxCoreFanDegree D → maxCoreFanDegree D ≤ gCHi →
        gTLo ≤ maxTipFanDegree D → maxTipFanDegree D ≤ gTHi →
        extractDomainPoint D ∈ mkK4RouteBoxG_e1 m B K d e1Lo e1Hi e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi := by
      intros m B K d e1Lo e1Hi e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi
        hm hB hK hd he1l he1h he2 ha h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm]
      · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB]
      · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hK]
      · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd]
      · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
      · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2]
      · simp [mkK4RouteBoxG_e1, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha]
      · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
      · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
      · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
      · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
      · simp [mkK4RouteBoxG_e1, IntInterval.mem_iff, extractDomainPoint]; omega
      · cases (extractDomainPoint D).regime <;> rfl
    rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1
    · have hc1 : singlePocketCount D = 1 := by omega
      have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
      by_cases ha0 : attachedLeafCount D = 0
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
        · exact hHit ⟨58, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · have hf1 := dddFaceCount_le_one_of_deepCount_eq_three D hd
          by_cases hf0 : dddFaceCount D = 0
          · exact hHit ⟨183, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · have hf_eq1 : dddFaceCount D = 1 := by omega
            by_cases hgC4e : maxCoreFanDegree D = 4
            · exact hHit ⟨179, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 0 0 1 1 4 4 0 0⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            · have hEuler := (deep_euler_of_connected D hT hConn).1
              by_cases hEx : coreTupleListOfEulerD3 D hd hEuler ∈ exclTuplesOf 194
              · exact zeroFanFd194ExclCase_closed D hT
                  ⟨hm30, hB17, by omega, hd, he1, hq0, ha0, hc2, hc1, hf_eq1, by omega, hgT0, hEuler, hEx⟩
              · have h194 := fd194_zeroFan_verified_ok
                cases hL : k4BundleLoc 194 with
                | none => simp [hL] at h194
                | some loc =>
                  rcases loc with ⟨piL, biL⟩
                  cases hD : decodeFdBundlePair 194 with
                  | none => simp [hL, hD] at h194
                  | some tup =>
                    rcases tup with ⟨pi, bi, rawBun, rawPot, bun, pots⟩
                    simp only [hL, hD, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h194
                    obtain ⟨hbi, hpi, hdB, hdP, hB, hP⟩ := decodeFdBundlePair_unpack hD
                    rcases h194 with ⟨_, _, _, _, _, _, hSz, _, hA0S, _, _, hBox, hC2, _, _, hDecSub, _⟩
                    have h0Lt : 0 < bun.slices.size := by omega
                    have hEx194 := DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar.fd194_zeroFan_extra_ok
                    rw [hD] at hEx194
                    simp only [Bool.and_eq_true, beq_iff_eq] at hEx194
                    have hSub : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeExclCoreTuples
                          (bun.slices.getD 0 default).d (bun.slices.getD 0 default).exclCore).all
                          (fun ct => (exclTuplesOf 194).contains (ct.graphId :: ct.degs.toList)) = true := by
                      rw [List.all_eq_true]
                      intro ct hct
                      exact List.all_eq_true.mp hDecSub (ct.graphId :: ct.degs.toList)
                        (List.mem_map.mpr ⟨ct, hct, rfl⟩)
                    have hExclNe :=
                      (DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar.exclCoreTuples_list_ne_and_notMem_of_notMem hSub hEx).1
                    have hMem194 : extractDomainPoint D ∈ fd194ZeroFanBox :=
                      hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                        (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (by omega)
                    exact close_m30_a0_slice_direct' hParity D hT hm30 hbi hpi hdB hdP hB hP
                      h0Lt fd194ZeroFanBox hBox hC2 hMem194 hA0S (fun {cache} =>
                        DiskCovering.N30.Lower.Residual.FlowDuality.ZeroCapExclusion.k4A0BundleOk_guarded_noExcl
                          (hParity ⟨4, by decide⟩ (actualK4FlowShardVerified ⟨4, by decide⟩))
                          D hT hbi hpi hdB hdP hB hP h0Lt fd194ZeroFanBox hBox hC2 hEx194.2 hMem194 hA0S
                          (fun hd1 => by omega)
                          (fun _ hd' hEuler' hMemEx => hExclNe _ hMemEx rfl))
        · exact hHit ⟨63, 0, mkK4RouteBoxG 30 17 9 4 1 0 0 1 1 0 0 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · by_cases hgC3ge : 3 ≤ maxCoreFanDegree D
          · exact hHit ⟨165, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 1 1 0 0 3 4 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC3ge hgC4 (by omega) (by omega))
          · exact hHit ⟨202, 0, mkK4RouteBoxG 30 17 11 2 1 0 0 1 1 1 1 0 0 0 2 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) (by omega) (by omega) (by omega))
        · exact hHit ⟨144, 0, mkK4RouteBoxG 30 17 10 3 1 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨56, 0, mkK4RouteBoxG 30 17 9 4 1 0 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
            (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · have ha1 : attachedLeafCount D = 1 := by omega
        have hc20 := hA1NoC2 ha1
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
        · exact hHit ⟨196, 4, mkK4RouteBoxG_e1 30 17 11 2 0 1 0 1 1 1 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (hMemE1 hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨196, 2, mkK4RouteBoxG_e1 30 17 10 3 0 1 0 1 1 1 0 0 0 1 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (hMemE1 hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨196, 0, mkK4RouteBoxG_e1 30 17 9 4 0 1 0 1 1 1 0 0 0 2 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (hMemE1 hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
    · by_cases ha0 : attachedLeafCount D = 0
      · rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨100, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨180, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 0 0 0 0 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨100, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 0 0 0 0 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨101, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨185, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 0 0 0 1 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨101, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · exact hHit ⟨16, 0, mkK4RouteBoxG 30 17 9 4 2 0 0 1 2 0 0 0 2 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨162, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨207, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 1 1 0 0 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨162, 0, mkK4RouteBoxG 30 17 11 2 2 0 0 2 2 1 1 0 0 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨163, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact hHit ⟨209, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 1 1 0 1 0 4 4 4⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
            · exact hHit ⟨163, 0, mkK4RouteBoxG 30 17 10 3 2 0 0 2 2 1 1 0 1 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · rcases (show singlePocketCount D = 1 ∨ singlePocketCount D = 2 by omega) with hc1 | hc1
          · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
            exact hHit ⟨134, 0, mkK4RouteBoxG 30 17 9 4 2 0 0 1 1 1 1 0 2 0 4 0 0⟩ (by simp [zeroFan151719Table])
              (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC4 (by omega) (by omega))
          · by_cases hg4 : maxTipFanDegree D = 4
            · exact zeroFan151719C1Ge2Tip4_closed D hT hm30
                ⟨he1, hq0, hc1, hg4, Or.inl ⟨hB17, ha0, hc2, Or.inl hd⟩⟩
            · exact hHit ⟨134, 0, mkK4RouteBoxG 30 17 9 4 2 0 0 2 2 1 1 0 2 0 4 0 3⟩ (by simp [zeroFan151719Table])
                (hMemG hm30 hB17 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
                  (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
      · have ha1 : attachedLeafCount D = 1 := by omega
        have hc20 := hA1NoC2 ha1
        rcases (show deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4 by omega) with hd | hd | hd
        · exact hHit ⟨198, 2, mkK4RouteBoxG_e1 30 17 11 2 1 2 0 1 1 2 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (hMemE1 hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨198, 1, mkK4RouteBoxG_e1 30 17 10 3 1 2 0 1 1 2 0 0 0 1 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (hMemE1 hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
        · exact hHit ⟨198, 0, mkK4RouteBoxG_e1 30 17 9 4 1 2 0 1 1 2 0 0 0 2 0 4 0 4⟩ (by simp [zeroFan151719Table])
            (hMemE1 hm30 hB17 (by omega) hd (by omega) (by omega) hq0 ha1 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by simpa [fMaxPlanarNonOuterplanar, hd] using hfMax) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
  · exact (hBne18 hB18).elim
  · by_cases hd2' : deepCount D = 2
    · have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB19, gReqByB] using this
      have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB19, gReqByB] using this
      rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 by omega) with he1 | he1
      · exact hHit ⟨18, 0, mkK4RouteBoxG 30 19 9 2 1 0 0 1 1 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
          (hMemG hm30 hB19 (by omega) hd2' he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
      · exact hHit ⟨19, 0, mkK4RouteBoxG 30 19 9 2 2 0 0 1 2 0 0 0 0 0 4 0 4⟩ (by simp [zeroFan151719Table])
          (hMemG hm30 hB19 (by omega) hd2' he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) hgT4)
    · exact hB19Tip4_closed D hT hm30 hB19 (by omega) hC1Pos
  · exact (hBne18 hB18).elim

/-- **Field #1 (`zeroFanTopo18Route`) — no `hA0Ok`, `ZeroFan18C1Ge2Tip4` Eliminated!**
Depends ONLY on `k4ShardOnlineParity` (no `k4A0BundleOk`, no `k4A1SliceClosed`!). -/
theorem zeroFanTopo18Route_closed
    (hParity : K4ShardOnlineParityHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd2 : 2 ≤ deepCount D) (hZ : ZeroFanEarChordCase D)
    (hB18 : D.B = 18)
    (_hRt : TopoB18K4Route (deepCount D) (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)) : False := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hdHi := m30_deepCount_le_23_sub_B D hT hm30
  have hc2Le := doublePocketCount_le_one_of_m30 D hT hm30
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
  have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB18, gReqByB] using this
  have hC1Pos := hZ.2.1; have hC1Le := hZ.2.2.1; have hWl := hZ.2.2.2.2.2.2
  have hHit : ∀ e ∈ zeroFan18Table, extractDomainPoint D ∈ e.box → False := fun e he hm =>
    close_m30_route_table_mem_a0_only' hParity D hT hm30 zeroFan18Table_ok
      DiskCovering.N30.Lower.Residual.Frontend.ZeroFanAndEar.zeroFan18Table_extra_ok zeroFan18Table_all_a0_ok ⟨e, he, hm⟩
  have hMemG : ∀ {m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat},
      D.m = m → D.B = B → shellCount D = K → deepCount D = d → singleEarCount D = e1 →
      quadCapCount D = e2 → attachedLeafCount D = a →
      c1Lo ≤ singlePocketCount D → singlePocketCount D ≤ c1Hi →
      c2Lo ≤ doublePocketCount D → doublePocketCount D ≤ c2Hi →
      fLo ≤ dddFaceCount D → dddFaceCount D ≤ fHi →
      gCLo ≤ maxCoreFanDegree D → maxCoreFanDegree D ≤ gCHi →
      gTLo ≤ maxTipFanDegree D → maxTipFanDegree D ≤ gTHi →
      extractDomainPoint D ∈ mkK4RouteBoxG m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi := by
    intros m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi
      hm hB hK hd he1 he2 ha h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hK]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he1]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2]
    · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha]
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
    · cases (extractDomainPoint D).regime <;> rfl
  by_cases hd4ge : 4 ≤ deepCount D
  · rcases (show deepCount D = 4 ∨ deepCount D = 5 by omega) with hd | hd
    · have := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1; omega
    · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)
  have hd23 : deepCount D = 2 ∨ deepCount D = 3 := by omega
  rcases hWl with ⟨_, hq0, ⟨hB16, _⟩ | ⟨hB17, _⟩ | ⟨_, he1Lo, he1Hi⟩ | ⟨hB19, _⟩⟩ |
    ⟨_, he0, hq1, ha0, hc1⟩
  · omega
  · omega
  · have ha0 := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB18 (by omega)
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    rcases (show singleEarCount D = 1 ∨ singleEarCount D = 2 ∨ singleEarCount D = 3 by omega) with he1 | he1 | he1 <;>
    rcases hd23 with hd | hd
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨170, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
        (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨84, 0, mkK4RouteBoxG 30 18 9 3 1 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨108, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨189, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 0 0 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨108, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 0 0 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨109, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨186, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 2 2 0 0 0 1 0 4 4 4⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨109, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 2 2 0 0 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨71, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨204, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 0 0 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨71, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 0 0 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨72, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨205, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 2 3 0 0 0 1 0 4 4 4⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨72, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 2 3 0 0 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      by_cases hgC3 : 3 ≤ maxCoreFanDegree D
      · exact hHit ⟨174, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 1 1 0 0 3 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) hgC3 hgC4 (by omega) (by omega))
      · exact hHit ⟨188, 0, mkK4RouteBoxG 30 18 10 2 1 0 0 1 1 1 1 0 0 0 2 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) (by omega) (by omega) (by omega))
    · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ (by omega)
      exact hHit ⟨82, 0, mkK4RouteBoxG 30 18 9 3 1 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨184, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨212, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 1 1 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨184, 0, mkK4RouteBoxG 30 18 10 2 2 0 0 2 2 1 1 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨138, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact zeroFan18C1Ge2Tip4_closed D hT hm30
            ⟨hB18, hq0, ha0, Or.inl he1, by omega, by omega, hg4, Or.inr (Or.inl ⟨hc2, Or.inl hd⟩)⟩
        · exact hHit ⟨138, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 2 2 1 1 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨178, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact hHit ⟨213, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 1 1 0 0 0 4 4 4⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
        · exact hHit ⟨178, 0, mkK4RouteBoxG 30 18 10 2 3 0 0 2 3 1 1 0 0 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
    · by_cases hc1 : singlePocketCount D = 1
      · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
        exact hHit ⟨166, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
          (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hg4 : maxTipFanDegree D = 4
        · exact zeroFan18C1Ge2Tip4_closed D hT hm30
            ⟨hB18, hq0, ha0, Or.inr he1, by omega, by omega, hg4, Or.inr (Or.inl ⟨hc2, Or.inl hd⟩)⟩
        · exact hHit ⟨166, 0, mkK4RouteBoxG 30 18 9 3 3 0 0 2 3 1 1 0 1 0 4 0 3⟩ (by simp [zeroFan18Table])
            (hMemG hm30 hB18 (by omega) hd he1 hq0 ha0 (by omega) (by omega) (by omega) (by omega)
              (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · omega
  · have hgT0 := maxTipFanDegree_eq_zero_of_zeroFan_c1_one D hZ hc1
    rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2 | hc2 <;>
    rcases hd23 with hd | hd
    · exact hHit ⟨87, 2, mkK4RouteBoxG 30 18 10 2 0 1 0 1 1 0 0 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
        (hMemG hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨87, 1, mkK4RouteBoxG 30 18 9 3 0 1 0 1 1 0 0 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (hMemG hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨86, 0, mkK4RouteBoxG 30 18 10 2 0 1 0 1 1 1 1 0 0 0 4 0 0⟩ (by simp [zeroFan18Table])
        (hMemG hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (by rw [dddFaceCount_eq_zero_of_deepCount_le_two D (by omega)]) (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hHit ⟨85, 0, mkK4RouteBoxG 30 18 9 3 0 1 0 1 1 1 1 0 1 0 4 0 0⟩ (by simp [zeroFan18Table])
        (hMemG hm30 hB18 (by omega) hd he0 hq1 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) (dddFaceCount_le_one_of_deepCount_eq_three D hd) (Nat.zero_le _) hgC4 (by omega) (by omega))

end DiskCovering.N30.Lower.Residual.Frontend.ZeroFanRemainder
