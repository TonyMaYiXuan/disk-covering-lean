module

public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Final frontend tail closure directly on any prepared strict competitor
`D: RadialStrictVoronoiCover 30 radius` satisfying `ResidualTarget D`:

1. **Unconditional `doublePocketCount` Caps (`B ∈ {15..19}`)**:
   - `b16_doublePocketCount_le_one_of_cover` (`D.B = 16 → doublePocketCount D ≤ 1`)
   - `b17_doublePocketCount_le_one_of_cover` (`D.B = 17 → doublePocketCount D ≤ 1`)
   - `b18_doublePocketCount_le_one_of_cover` (`D.B = 18 → doublePocketCount D ≤ 1`)
   - `b19_doublePocketCount_eq_zero_of_cover` (`D.B = 19 → doublePocketCount D = 0`)
   - `doublePocketCount_le_one_of_m30` (`D.m = 30 → doublePocketCount D ≤ 1`,
     discharging `OneDeep.OnlineVerifier.d1_clean_online_k2_closed`'s `hc2` premise across all `B`).
2. **Unconditional `attachedLeafCount` Caps & Disjointness (`B ∈ {15..19}`)**:
   - `b15_attachedLeafCount_eq_zero_of_cover`
   - `b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover`
   - `b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover`
   - `b19_attachedLeafCount_eq_zero_of_cover`
   - `disjoint_attachedLeaf_doublePocket_excluded_of_m30`
   - `attachedLeafCount_le_one_of_m30`
   (including all fused `cm4LeftEar` / `cm4RightEar` branches via a 50-bin pure-kernel
   `P_fused(d) = M_0 * radialRho U (min (max 0 (d - β - α)) α)` certificate).
3. **Nonclean Tip Fan-Degree Analysis (`excisedTipFanDegree`)**:
   - `excisedTipFanDegree_pos_of_cover`: unconditional across ALL `D.m = 30` covers
     (both clean and nonclean, both `.bh` and `.z` regimes).
   - `tipFanDegree_pos_or_ear_chord_of_cover`: cleanly isolates the exact nonclean
     case where a pure-shell single pocket has `fanDegree D s = 0` behind an `OO`-chord
     face `{s, O_{k₁}, O_{k₂}}` of an excised `OOO` ear or quad cap.
4. **Euler / Deep-Shell / Overflow Routing & Tail Closures**:
   - `m30_deepCount_le_23_sub_B`, `b15_deepCount_le_seven`,
     `m30_nonLeaf_pocket_le_deepShell`,
   - exact `TopoB151719K4Route` / `TopoB18K4Route` parameter-box routers matching
     the `summary.topoB151719HConn` / `summary.topoB18M3SGe1HConn` K4 bundles (plus
     explicit residual clauses for the exact `B = 18, d = 5, c2 = 1` and nonclean
     zero-fan ear-chord cases),
   - `outsideMultiDeepCells_tail_closed`, `topoB151719HConn_tail_closed`,
     `topoB18M3SGe1HConn_tail_closed`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.RemainingCases

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget rho_pos upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   interior_edge_second_face_of_mem site_decomposition face_count_euler
   deep_neighbor_mem_interior deep_nonempty shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   scaledFaceArea scaledSectorArea scaledSectorArea_eq_half_cross
   lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv threeEdgeH open_chain_radial_product_ge strictMonoOn_radialRho)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (a0Iv a0Iv_contains sqrt3Iv sqrt3Iv_contains residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (q30Iv m30Iv alpha30Iv beta30Iv
   q30Iv_contains m30Iv_contains alpha30Iv_contains beta30Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (alphaMax_Q0_eq scaledFootprintHalfAngle_mem
   scaled_voronoiAdjacent_length_lt ownerStep chainPolarSpan chainPolarSpan_upper
   chain_polar_span_eq)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   site_trichotomy boundaryShift boundaryPrev boundaryShift_zero boundaryShift_one
   boundaryShift_add boundaryNext_prev boundaryPrev_next boundaryShift_eq_iff
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   oooBoundaryEdges shellBoundaryEdges fanDegree
   fanDegree_le_maxFanDegree fanDegree_sum_add_ooo_eq_B
   maxFanDegree
   isRawOOOEars isSingleEar rawOOOEars singleEarIndices quadCapIndices
   singleEarCount quadCapCount rawOOOEars_face_val
   attachedLeafSites attachedLeafCount pureShellSites deepShellSites
   singlePocketSites doublePocketEdges singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (ownerStep_val ownerStep_eq_boundaryShift ownerStep_add)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (gReqByB fMaxPlanarNonOuterplanar multiDeepFamilyTable
   maxCoreFanDegree maxTipFanDegree OutsideMultiDeepCells)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaledFaceArea_div_U_sq_lt_A0 threeEdgeH_le_scaledSectorArea
   capFn scaledFaceArea_div_U_sq_le_capFn
   capValDerIv_sound ownerFnIv_sound ordinary_edge_taxed_lower CleanSingleEarLayout
   unconditional_b15_ooo_empty unconditional_maxFanDegree_le_gReqByB
   scaledNormRadius_eq_radialRho chainPolarSpan_angle_identity
   threeEdgeCapF3 inMultiDeepFamilyTable rawEarBackFace exists_raw_ear_backFace
   chainPolarSpan_lt_two_arcsin_two_div_M0 fan_sector_face_telescope)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf faceIndicator boundary_next_adjacent
   edgeCoefficient_faceIndicator_iff outsideFaces_scaled_area_eq
   edgeAtom cap_face_count_ge directedBoundaryOf_not_subset_outer_of_proper
   directedBoundaryOf_out_eq_in directedBoundaryOf_adjacent
   oo_chord_short_span_le no_oo_chord_of_clean
   PhysicalLeaf3Step AttachedLeafKind attachedLeaf_classify_nonempty)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (PhysicalLeaf4)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (edgeFaceTax threeEdgeFbar3 threeEdgeT threeEdgeP threeEdgeZ threeEdgePsi
   enclosedInterior ooo_whitelist_all_B_of_cover
   cleanSingleEarLayout_of_cover b18_e2_1_a_1_closed
   three_edge_cap_excluded_of_cover d2_deepSites_adjacent_of_cover
   noP3_pureShell_of_cover pureShell_pocket_conservation_of_cover
   b15_doublePocketCount_eq_zero_of_cover
   outsideMultiDeepCells_closed topoB151719HConn_closed topoB18M3SGe1HConn_closed)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (twoEdgeFbar2 twoEdgePsi earCapFn ocCapFn
   ocK ocQLoK ocMLoK ocM2LoK ocAlphaLoK ocAlphaHiK ocBetaHiK ocA0LoK ocSq3HiK
   ocFastSinLo ocFastCosLo ocFastCosHi checkPartK checkPartK_sound
   ocOrdValL1 ocOrdC1 ocOrdAfterCap ocOrdAfterOwn ocOrdLineIvAux ocOrdLineIv
   ocRhoSqLoK ocEvalBinK ocCapUpperK ocGroupParams ocGroupLineIv ocGroupLHiK ocGroupRows
   checkOcKConsts checkOcKConsts_ok checkOcGroupPart
   checkOcPartG0_ok checkOcPartG1_ok checkOcPartG2_ok checkOcPartG3_ok
   checkOcPartG4_ok checkOcPartG5_ok checkOcPartG6_ok checkOcPartG7_ok
   ocLookupTgt checkOcBudgetCmp checkOcBudgetWithAux checkOcBudgetWith
   checkOcGroupBudgetsAux checkOcGroupBudgets ocGroupBudgetList
   checkOcBudgetsG0_ok checkOcBudgetsG1_ok checkOcBudgetsG2_ok checkOcBudgetsG3_ok
   checkOcBudgetsG4_ok checkOcBudgetsG5_ok checkOcBudgetsG6_ok checkOcBudgetsG7_ok
   deepGraphConnected_of_m30 zeroFan_singlePocket_forces_ooo_chord_of_cover
   clean_tipFanDegree_pos_of_cover zeroFan_singlePocket_forces_ear_or_quad_of_cover
   b15_shellCount_ge_eight_of_cover b19_maxFanDegree_le_four_of_cover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq sqNorm sqDist_eq vsub vadd)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges full_boundary_eq_outer edge_has_face)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent voronoiEdges pair_mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Pure-Integer Tail & Fused-Ear Budget Certificates -/

/-- Upper polar span `β_hi + 2 α_hi` for fused `cm4LeftEar` / `cm4RightEar` 3-step caps. -/
def fusedMaxK : Int := ocBetaHiK + 2 * ocAlphaHiK

/-- Fused `cm4LeftEar` / `cm4RightEar` radial-product lower bound:
`P_fused(d) = M_0 * radialRho U (min (max 0 (d - β - α)) α)`. -/
noncomputable def fusedP (d : ℝ) : ℝ :=
  let t := min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK))
    ((ocAlphaLoK : ℝ) / ocK)
  if t ≤ 0 then M0 ^ 2 else M0 * radialRho upperRadius t

/-- Fused `cm4LeftEar` / `cm4RightEar` 2-edge chain cap envelope. -/
noncomputable def fusedPsi (d : ℝ) : ℝ :=
  let P := fusedP d
  let z := P * (1 - Real.cos d) / 2
  P * Real.sin d / 2 - twoEdgeFbar2 (2 * Real.sqrt z)

/-- Scale-`10^6` lower bound on `fusedP (aK / ocK)` using witnessed `wRhoK`. -/
def fusedPLoK (aK wRhoK : Int) : Option Int :=
  let tLo := min (aK - ocBetaHiK - ocAlphaHiK) (ocAlphaLoK - 1)
  if 0 < tLo && ocMLoK < wRhoK then
    let qcLo := fdivPos (ocQLoK * ocFastCosLo tLo) ocK
    let qsLo := fdivPos (ocQLoK * ocFastSinLo tLo) ocK
    if wRhoK ≤ qcLo && 0 ≤ qsLo && ocK * ocK - qsLo * qsLo ≤ (qcLo - wRhoK) * (qcLo - wRhoK) then
      some (fdivPos (ocMLoK * wRhoK) ocK)
    else none
  else some ocM2LoK

/-- Pure-integer scale-`10^6` bin checker for `fusedPsi d - (lHiK / ocK) * d > tgtK / ocK`. -/
def evalFusedBinK (lHiK tgtK aK bK wRhoK _wXK wFK : Int) : Bool :=
  if bK < aK || aK < 0 || fusedMaxK < bK then false
  else
    match fusedPLoK aK wRhoK with
    | none => false
    | some pLoK =>
      let omc := ocK - ocFastCosHi aK
      let zLo := if omc ≤ 0 then 0 else fdivPos (fdivPos (pLoK * omc) ocK) 2
      let endA := fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK
      let endB := fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK
      let secLo := min endA endB
      if 4 * ocK < zLo then true
      else if zLo ≤ 2 * ocK then tgtK < secLo - 2 * ocK
      else 0 ≤ wFK && zLo * (4 * ocK - zLo) ≤ wFK * wFK && tgtK < secLo - wFK

/-- Certified `fusedPsi` target thresholds (`tgtMilli`) for groups `2, 3, 4, 6`. -/
def fusedTargetMilli : Nat → Option Int
  | 2 => some (-11100)
  | 3 => some (-4950)
  | 4 => some (-4300)
  | 6 => some (-6400)
  | _ => none

/-- Pure-integer witnessed step lists `(bK, wRhoK, 0, wFK)` on `[0, fusedMaxK]`. -/
def fusedStepsG2 : List (Int × Int × Int × Int) :=
  [(904030, 0, 0, 0), (926151, 3715242, 0, 1925188), (938279, 3776784, 0, 1872475),
   (946865, 3818728, 0, 1833274), (954025, 3852900, 0, 1799663), (960845, 3884867, 0, 1766981),
   (968217, 3918843, 0, 1731029), (977383, 3960357, 0, 1685505), (991105, 4021214, 0, 1615906),
   (1004778, 4144491, 0, 1465614)]

def fusedStepsG3 : List (Int × Int × Int × Int) :=
  [(857635, 0, 0, 0), (873349, 3631274, 0, 1984129), (882519, 3654003, 0, 1970202),
   (889108, 3669810, 0, 1959485), (894468, 3682415, 0, 1950442), (899243, 3693500, 0, 1942177),
   (903830, 3704034, 0, 1934070), (908550, 3714763, 0, 1925574), (913747, 3726465, 0, 1916056),
   (919898, 3740181, 0, 1904589), (927799, 3757609, 0, 1889555), (939042, 3782098, 0, 1867641),
   (957477, 3821600, 0, 1830502), (995669, 3901590, 0, 1749428), (1004778, 4202094, 0, 1391667)]

def fusedStepsG4 : List (Int × Int × Int × Int) :=
  [(852106, 0, 0, 0), (867486, 3624485, 0, 1987847), (877005, 3644901, 0, 1976015),
   (884325, 3660067, 0, 1966177), (890771, 3673160, 0, 1957123), (897081, 3685778, 0, 1947968),
   (903872, 3699182, 0, 1937831), (911915, 3714862, 0, 1925495), (922511, 3735241, 0, 1908754),
   (938449, 3765435, 0, 1882648), (967456, 3819365, 0, 1832660), (1004778, 3955809, 0, 1690580)]

def fusedStepsG6a : List (Int × Int × Int × Int) :=
  [(869329, 0, 0, 0), (886130, 3647682, 0, 1974270), (895229, 3676585, 0, 1954675),
   (901259, 3695136, 0, 1940934), (905736, 3708667, 0, 1930425), (909330, 3719404, 0, 1921832),
   (912391, 3728464, 0, 1914402), (915131, 3736514, 0, 1907684), (917690, 3743983, 0, 1901350),
   (920174, 3751194, 0, 1895145), (922679, 3758426, 0, 1888839)]

def fusedStepsG6b : List (Int × Int × Int × Int) :=
  [(925297, 3765946, 0, 1882196), (928142, 3774073, 0, 1874922), (931361, 3783216, 0, 1866619),
   (935177, 3793984, 0, 1856691), (939948, 3807349, 0, 1844140), (946324, 3825054, 0, 1827163),
   (955637, 3850621, 0, 1801942), (971156, 3892560, 0, 1758944), (1003784, 3978599, 0, 1664993),
   (1004778, 4382619, 0, 1148031)]

def fusedSteps (gid : Nat) : List (Int × Int × Int × Int) :=
  match gid with
  | 2 => fusedStepsG2
  | 3 => fusedStepsG3
  | 4 => fusedStepsG4
  | 6 => fusedStepsG6a ++ fusedStepsG6b
  | _ => []

def checkFusedPart (gid : Nat) : Bool :=
  match fusedTargetMilli gid with
  | none => false
  | some tM => checkPartK (evalFusedBinK (ocGroupLHiK gid) (tM * 1000)) 0 fusedMaxK (fusedSteps gid)

theorem checkFusedG2_ok : checkFusedPart 2 = true := by decide +kernel
theorem checkFusedG3_ok : checkFusedPart 3 = true := by decide +kernel
theorem checkFusedG4_ok : checkFusedPart 4 = true := by decide +kernel
theorem checkFusedG6_ok : checkFusedPart 6 = true := by decide +kernel

/-- Extra tail budgets `(nOrd, fRem, bonusMilli, caps)` beyond `ocGroupBudgetList`
(where `(4, 0)` represents a single fused `cm4LeftEar`/`cm4RightEar` cap). -/
def ocTailLookupTgt (gid capKind m : Nat) : Option Int :=
  if capKind == 4 then fusedTargetMilli gid else ocLookupTgt gid capKind m

def checkOcTailBudgetWith (gid : Nat) (lIv cOrdIv : FixedIv) (nOrd fRem : Nat) (bonusMilli : Int)
    (caps : List (Nat × Nat)) : Bool :=
  checkOcBudgetWithAux lIv cOrdIv nOrd fRem bonusMilli
    (caps.foldlM (fun acc (ck, m) =>
      match ocTailLookupTgt gid ck m with
      | some t => some (acc + t)
      | none => none) 0)

def checkOcTailGroupBudgetsAux (gid : Nat) (opt : Option (FixedIv × FixedIv))
    (items : List (Nat × Nat × Int × List (Nat × Nat))) : Bool :=
  match opt with
  | none => false
  | some (lIv, cOrdIv) =>
    lIv.hi * ocK ≤ ocGroupLHiK gid * S &&
    cOrdIv.hi ≤ a0Iv.lo &&
    items.all fun (nOrd, fRem, bonusMilli, caps) =>
      checkOcTailBudgetWith gid lIv cOrdIv nOrd fRem bonusMilli caps

def ocTailBudgetList : Nat → List (Nat × Nat × Int × List (Nat × Nat))
  | 2 => [(13, 37, 0, [(4, 0)])]
  | 3 =>
    [(15, 35, 0, [(4, 0)]),
     (13, 34, 0, [(4, 0), (0, 2)]),
     (11, 33, 0, [(4, 0), (0, 2), (0, 2)])]
  | 4 =>
    [(16, 34, 0, [(4, 0)]),
     (14, 33, 0, [(4, 0), (0, 2)])]
  | 6 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (13 - m1 - m2, 29 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2), (0, 2)])) ++
    ([2, 3].flatMap fun m1 => [1, 2, 3, 4, 5, 6].flatMap fun m2 => [
      (15 - m1 - m2, 33 - m1 - m2, (180 : Int), [(2, m1), (3, m2), (0, 2)]),
      (13 - m1 - m2, 32 - m1 - m2, (180 : Int), [(2, m1), (3, m2), (0, 2), (0, 2)])]) ++
    ([2, 3].flatMap fun m1 => [2, 3].flatMap fun m2 => [
      (15 - m1 - m2, 36 - m1 - m2, (0 : Int), [(2, m1), (2, m2), (0, 2)]),
      (13 - m1 - m2, 35 - m1 - m2, (0 : Int), [(2, m1), (2, m2), (0, 2), (0, 2)])]) ++
    ([1, 2, 3, 4, 5, 6].flatMap fun m2 => [
      (14 - m2, 31 - m2, (180 : Int), [(4, 0), (3, m2)]),
      (12 - m2, 30 - m2, (180 : Int), [(4, 0), (3, m2), (0, 2)])]) ++
    ([2, 3].flatMap fun m2 => [
      (14 - m2, 34 - m2, (0 : Int), [(4, 0), (2, m2)]),
      (12 - m2, 33 - m2, (0 : Int), [(4, 0), (2, m2), (0, 2)])]) ++
    [(11, 31, 0, [(4, 0), (4, 0)])]
  | 7 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].flatMap fun m2 => [
      (14 - m1 - m2, 28 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2), (0, 2)]),
      (12 - m1 - m2, 27 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2), (0, 2), (0, 2)])])
  | _ => []

def checkOcTailGroupBudgets (gid : Nat) : Bool :=
  checkOcTailGroupBudgetsAux gid (ocGroupLineIv gid) (ocTailBudgetList gid)

theorem checkOcTailG2_ok : checkOcTailGroupBudgets 2 = true := by decide +kernel
theorem checkOcTailG3_ok : checkOcTailGroupBudgets 3 = true := by decide +kernel
theorem checkOcTailG4_ok : checkOcTailGroupBudgets 4 = true := by decide +kernel
theorem checkOcTailG6_ok : checkOcTailGroupBudgets 6 = true := by decide +kernel
theorem checkOcTailG7_ok : checkOcTailGroupBudgets 7 = true := by decide +kernel

/-! ## Section 2: Compact Soundness Wrappers & Chain Area Bounds -/

private lemma ftc_ocK_pos : (0 : ℝ) < (ocK : ℝ) := by norm_num [ocK]

private lemma ftc_fdivPos_le {a d : Int} (hd : 0 < d) :
    ((fdivPos a d : Int) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  exact fdivPos_le_real a d hd

private lemma ftc_le_cdivPos {a d : Int} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((cdivPos a d : Int) : ℝ) := by
  have h1 := ftc_fdivPos_le (a := -a) hd
  have hfeq : fdivPos (-a) d = -a / d := by unfold fdivPos; omega
  rw [hfeq] at h1
  unfold cdivPos
  push_cast at h1 ⊢
  have hneg : -(a : ℝ) / (d : ℝ) = -((a : ℝ) / (d : ℝ)) := by ring
  linarith

private lemma ftc_pow_step_lo {a x : Int} {r : ℝ} (hx : 0 ≤ x)
    (ha : (a : ℝ) / ocK ≤ r) :
    ((fdivPos (a * x) ocK : Int) : ℝ) / ocK ≤ r * ((x : ℝ) / ocK) := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  have h1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK) (a := a * x)) hK.le
  have h2 : ((a * x : Int) : ℝ) / ocK / ocK = ((a : ℝ) / ocK) * ((x : ℝ) / ocK) := by push_cast; ring
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right ha (div_nonneg (by exact_mod_cast hx) hK.le))

private lemma ftc_pow_step_hi {a x : Int} {r : ℝ} (hx : 0 ≤ x)
    (ha : r ≤ (a : ℝ) / ocK) :
    r * ((x : ℝ) / ocK) ≤ ((cdivPos (a * x) ocK : Int) : ℝ) / ocK := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  have h1 := div_le_div_of_nonneg_right (ftc_le_cdivPos (by decide : (0 : Int) < ocK) (a := a * x)) hK.le
  have h2 : ((a * x : Int) : ℝ) / ocK / ocK = ((a : ℝ) / ocK) * ((x : ℝ) / ocK) := by push_cast; ring
  rw [h2] at h1
  exact (mul_le_mul_of_nonneg_right ha (div_nonneg (by exact_mod_cast hx) hK.le)).trans h1

private lemma ftc_nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (h0 : 0 ≤ f 0) (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by rw [interior_Ici] at ht; exact ht
        exact (hd t ht0.le).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by rw [interior_Ici] at ht; exact ht
        rw [(hd t ht0.le).deriv]
        exact hf' t ht0.le)
  exact h0.trans (hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hx hx)

private lemma ftc_hasDerivAt_pow_div (n : ℕ) (c u : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n / c) ((n : ℝ) * u ^ (n - 1) / c) u :=
  (hasDerivAt_pow n u).div_const c

private lemma ftc_sin_cos_taylor {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x ∧
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hp2 := fun u : ℝ => ftc_hasDerivAt_pow_div 2 2 u
  have hp3 := fun u : ℝ => ftc_hasDerivAt_pow_div 3 6 u
  have hp4 := fun u : ℝ => ftc_hasDerivAt_pow_div 4 24 u
  have hp5 := fun u : ℝ => ftc_hasDerivAt_pow_div 5 120 u
  have hp6 := fun u : ℝ => ftc_hasDerivAt_pow_div 6 720 u
  have hp7 := fun u : ℝ => ftc_hasDerivAt_pow_div 7 5040 u
  have hp8 := fun u : ℝ => ftc_hasDerivAt_pow_div 8 40320 u
  have hp9 := fun u : ℝ => ftc_hasDerivAt_pow_div 9 362880 u
  have hp10 := fun u : ℝ => ftc_hasDerivAt_pow_div 10 3628800 u
  have hp11 := fun u : ℝ => ftc_hasDerivAt_pow_div 11 39916800 u
  have hc0 : ∀ t, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg (f := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (f' := fun u => u - Real.sin u) (by simp)
      (fun u _ => (Real.hasDerivAt_cos u).fun_sub ((hasDerivAt_const u (1 : ℝ)).fun_sub (hp2 u))
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => sub_nonneg.mpr (Real.sin_le hu)) ht
    linarith
  have hs1 : ∀ t, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg (f := fun u => Real.sin u - (u - u ^ 3 / 6))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2)) (by simp)
      (fun u _ => (Real.hasDerivAt_sin u).fun_sub ((hasDerivAt_id u).fun_sub (hp3 u))
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hc0 u hu]) ht
    linarith
  have hc2 : ∀ t, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6)) (by simp)
      (fun u _ => (((hasDerivAt_const u (1 : ℝ)).fun_sub (hp2 u)).fun_add (hp4 u)).fun_sub (Real.hasDerivAt_cos u)
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hs1 u hu]) ht
    linarith
  have hs3 : ∀ t, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (by simp)
      (fun u _ => (((hasDerivAt_id u).fun_sub (hp3 u)).fun_add (hp5 u)).fun_sub (Real.hasDerivAt_sin u)
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hc2 u hu]) ht
    linarith
  have hc4 : ∀ t, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (by simp)
      (fun u _ => (Real.hasDerivAt_cos u).fun_sub
        ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hp2 u)).fun_add (hp4 u)).fun_sub (hp6 u))
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hs3 u hu]) ht
    linarith
  have hs5 : ∀ t, 0 ≤ t → t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg (f := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (by simp)
      (fun u _ => (Real.hasDerivAt_sin u).fun_sub
        ((((hasDerivAt_id u).fun_sub (hp3 u)).fun_add (hp5 u)).fun_sub (hp7 u))
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hc4 u hu]) ht
    linarith
  have hc6 : ∀ t, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg
      (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (by simp)
      (fun u _ => (((((hasDerivAt_const u (1 : ℝ)).fun_sub (hp2 u)).fun_add (hp4 u)).fun_sub (hp6 u)).fun_add (hp8 u)).fun_sub
        (Real.hasDerivAt_cos u) |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hs5 u hu]) ht
    linarith
  have hs7 : ∀ t, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg
      (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u)
      (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u) (by simp)
      (fun u _ => (((((hasDerivAt_id u).fun_sub (hp3 u)).fun_add (hp5 u)).fun_sub (hp7 u)).fun_add (hp9 u)).fun_sub
        (Real.hasDerivAt_sin u) |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hc6 u hu]) ht
    linarith
  have hc8 : ∀ t, 0 ≤ t →
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ Real.cos t := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800))
      (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u) (by simp)
      (fun u _ => (Real.hasDerivAt_cos u).fun_sub
        ((((((hasDerivAt_const u (1 : ℝ)).fun_sub (hp2 u)).fun_add (hp4 u)).fun_sub (hp6 u)).fun_add (hp8 u)).fun_sub (hp10 u))
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hs7 u hu]) ht
    linarith
  have hs9 : ∀ t, 0 ≤ t →
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 ≤ Real.sin t := fun t ht => by
    have := ftc_nonneg_of_deriv_nonneg
      (f := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800))
      (f' := fun u => (Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800)))
      (by simp)
      (fun u _ => (Real.hasDerivAt_sin u).fun_sub
        ((((((hasDerivAt_id u).fun_sub (hp3 u)).fun_add (hp5 u)).fun_sub (hp7 u)).fun_add (hp9 u)).fun_sub (hp11 u))
        |>.congr_deriv (by push_cast; ring))
      (fun u hu => by linarith [hc8 u hu]) ht
    linarith
  exact ⟨hs9 x hx, hc4 x hx, hc6 x hx⟩

private lemma ftc_fastTrig_sound {x : Int} (hx : 0 ≤ x) :
    ((ocFastSinLo x : Int) : ℝ) / ocK ≤ Real.sin ((x : ℝ) / ocK) ∧
    ((ocFastCosLo x : Int) : ℝ) / ocK ≤ Real.cos ((x : ℝ) / ocK) ∧
    Real.cos ((x : ℝ) / ocK) ≤ ((ocFastCosHi x : Int) : ℝ) / ocK := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  set r : ℝ := (x : ℝ) / ocK
  have hr : 0 ≤ r := div_nonneg (by exact_mod_cast hx) hK.le
  set lo2 := fdivPos (x * x) ocK;   set hi2 := cdivPos (x * x) ocK
  set lo3 := fdivPos (lo2 * x) ocK; set hi3 := cdivPos (hi2 * x) ocK
  set lo4 := fdivPos (lo3 * x) ocK; set hi4 := cdivPos (hi3 * x) ocK
  set lo5 := fdivPos (lo4 * x) ocK; set hi5 := cdivPos (hi4 * x) ocK
  set lo6 := fdivPos (lo5 * x) ocK; set hi6 := cdivPos (hi5 * x) ocK
  set lo7 := fdivPos (lo6 * x) ocK; set hi7 := cdivPos (hi6 * x) ocK
  set lo8 := fdivPos (lo7 * x) ocK; set hi8 := cdivPos (hi7 * x) ocK
  set lo9 := fdivPos (lo8 * x) ocK; set hi9 := cdivPos (hi8 * x) ocK
  set hi10 := cdivPos (hi9 * x) ocK; set hi11 := cdivPos (hi10 * x) ocK
  have hl2 : (lo2 : ℝ) / ocK ≤ r ^ 2 := by
    simpa only [r, pow_two] using ftc_pow_step_lo (a := x) (x := x) (r := r) hx le_rfl
  have hh2 : r ^ 2 ≤ (hi2 : ℝ) / ocK := by
    simpa only [r, pow_two] using ftc_pow_step_hi (a := x) (x := x) (r := r) hx le_rfl
  have hl3 : (lo3 : ℝ) / ocK ≤ r ^ 3 := by
    have h := ftc_pow_step_lo (a := lo2) (x := x) hx hl2; rwa [← pow_succ] at h
  have hh3 : r ^ 3 ≤ (hi3 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi2) (x := x) hx hh2; rwa [← pow_succ] at h
  have hl4 : (lo4 : ℝ) / ocK ≤ r ^ 4 := by
    have h := ftc_pow_step_lo (a := lo3) (x := x) hx hl3; rwa [← pow_succ] at h
  have hh4 : r ^ 4 ≤ (hi4 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi3) (x := x) hx hh3; rwa [← pow_succ] at h
  have hl5 : (lo5 : ℝ) / ocK ≤ r ^ 5 := by
    have h := ftc_pow_step_lo (a := lo4) (x := x) hx hl4; rwa [← pow_succ] at h
  have hh5 : r ^ 5 ≤ (hi5 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi4) (x := x) hx hh4; rwa [← pow_succ] at h
  have hl6 : (lo6 : ℝ) / ocK ≤ r ^ 6 := by
    have h := ftc_pow_step_lo (a := lo5) (x := x) hx hl5; rwa [← pow_succ] at h
  have hh6 : r ^ 6 ≤ (hi6 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi5) (x := x) hx hh5; rwa [← pow_succ] at h
  have hl7 : (lo7 : ℝ) / ocK ≤ r ^ 7 := by
    have h := ftc_pow_step_lo (a := lo6) (x := x) hx hl6; rwa [← pow_succ] at h
  have hh7 : r ^ 7 ≤ (hi7 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi6) (x := x) hx hh6; rwa [← pow_succ] at h
  have hl8 : (lo8 : ℝ) / ocK ≤ r ^ 8 := by
    have h := ftc_pow_step_lo (a := lo7) (x := x) hx hl7; rwa [← pow_succ] at h
  have hh8 : r ^ 8 ≤ (hi8 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi7) (x := x) hx hh7; rwa [← pow_succ] at h
  have hl9 : (lo9 : ℝ) / ocK ≤ r ^ 9 := by
    have h := ftc_pow_step_lo (a := lo8) (x := x) hx hl8; rwa [← pow_succ] at h
  have hh9 : r ^ 9 ≤ (hi9 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi8) (x := x) hx hh8; rwa [← pow_succ] at h
  have hh10 : r ^ 10 ≤ (hi10 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi9) (x := x) hx hh9; rwa [← pow_succ] at h
  have hh11 : r ^ 11 ≤ (hi11 : ℝ) / ocK := by
    have h := ftc_pow_step_hi (a := hi10) (x := x) hx hh10; rwa [← pow_succ] at h
  have dfd : ∀ (a : Int) (d : Int) (v : ℝ), 0 < d → (a : ℝ) / ocK ≤ v →
      ((fdivPos a d : Int) : ℝ) / ocK ≤ v / (d : ℝ) := fun a d v hd ha => by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right (ftc_fdivPos_le hd (a := a)) hK.le
    rw [div_right_comm] at h1
    exact h1.trans (div_le_div_of_nonneg_right ha hdR.le)
  have dcd : ∀ (a : Int) (d : Int) (v : ℝ), 0 < d → v ≤ (a : ℝ) / ocK →
      v / (d : ℝ) ≤ ((cdivPos a d : Int) : ℝ) / ocK := fun a d v hd ha => by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right (ftc_le_cdivPos hd (a := a)) hK.le
    rw [div_right_comm] at h1
    exact (div_le_div_of_nonneg_right ha hdR.le).trans h1
  obtain ⟨hS, hCl, hCh⟩ := ftc_sin_cos_taylor hr
  refine ⟨?_, ?_, ?_⟩
  · unfold ocFastSinLo; push_cast; simp only [sub_div, add_div]
    linarith [hS, dcd hi3 6 _ (by decide) hh3, dfd lo5 120 _ (by decide) hl5,
      dcd hi7 5040 _ (by decide) hh7, dfd lo9 362880 _ (by decide) hl9,
      dcd hi11 39916800 _ (by decide) hh11,
      show (x : ℝ) / ocK = r from rfl]
  · unfold ocFastCosLo; push_cast; simp only [sub_div, add_div]
    have h1 : ((ocK : Int) : ℝ) / ocK = 1 := by field_simp [hK.ne']
    linarith [hCl, h1, dcd hi2 2 _ (by decide) hh2, dfd lo4 24 _ (by decide) hl4,
      dcd hi6 720 _ (by decide) hh6]
  · unfold ocFastCosHi; push_cast; simp only [sub_div, add_div]
    have h1 : ((ocK : Int) : ℝ) / ocK = 1 := by field_simp [hK.ne']
    linarith [hCh, h1, dfd lo2 2 _ (by decide) hl2, dcd hi4 24 _ (by decide) hh4,
      dfd lo6 720 _ (by decide) hl6, dcd hi8 40320 _ (by decide) hh8]

private lemma ftc_ocKConsts_sound :
    (ocQLoK : ℝ) / ocK ≤ Q0 ∧
    (ocMLoK : ℝ) / ocK ≤ M0 ∧
    (ocM2LoK : ℝ) / ocK ≤ M0 ^ 2 ∧
    (ocAlphaLoK : ℝ) / ocK ≤ Real.arcsin upperRadius ∧
    Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK ∧
    2 * Real.arcsin (1 / M0) ≤ (ocBetaHiK : ℝ) / ocK ∧
    (ocA0LoK : ℝ) / ocK ≤ A0 ∧
    3 * Real.sqrt 3 ≤ (ocSq3HiK : ℝ) / ocK ∧
    (3141592 : ℝ) / ocK ≤ Real.pi := by
  have hchk := checkOcKConsts_ok
  unfold checkOcKConsts at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have h_le_S : ∀ {a b : Int}, a * S ≤ b * ocK → (a : ℝ) / ocK ≤ (b : ℝ) / S := fun hab => by
    rw [div_le_div_iff₀ hK hS]; exact_mod_cast hab
  have h_S_le : ∀ {a b : Int}, a * ocK ≤ b * S → (a : ℝ) / S ≤ (b : ℝ) / ocK := fun hab => by
    rw [div_le_div_iff₀ hS hK]; exact_mod_cast hab
  have hM : (ocMLoK : ℝ) / ocK ≤ M0 := (h_le_S h2).trans m30Iv_contains.1
  refine ⟨(h_le_S h1).trans q30Iv_contains.1, hM, ?_,
    (h_le_S h4).trans alpha30Iv_contains.1,
    alpha30Iv_contains.2.trans (h_S_le h5),
    beta30Iv_contains.2.trans (h_S_le h6),
    (h_le_S h7).trans a0Iv_contains.1, ?_,
    (h_le_S h9).trans FixedIv.pi_contains.1⟩
  · have hm_nn : (0 : ℝ) ≤ (ocMLoK : ℝ) / ocK := by norm_num [ocMLoK, ocK]
    have hsq : (ocM2LoK : ℝ) / ocK ≤ ((ocMLoK : ℝ) / ocK) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hK (sq_pos_of_pos hK)]
      have h3' : ((ocM2LoK * ocK : Int) : ℝ) ≤ ((ocMLoK * ocMLoK : Int) : ℝ) := by exact_mod_cast h3
      push_cast at h3'; nlinarith only [h3', hK]
    exact hsq.trans (by nlinarith only [hM, hm_nn])
  · have h3s : (FixedIv.scaleInt 3 sqrt3Iv).Contains (3 * Real.sqrt 3) := by
      simpa using FixedIv.scaleInt_contains 3 sqrt3Iv_contains
    exact h3s.2.trans (h_S_le h8)

private lemma ftc_M0_nonneg : 0 ≤ M0 := by
  have h := ftc_ocKConsts_sound.2.1
  have hpos : (0 : ℝ) ≤ (ocMLoK : ℝ) / ocK := by norm_num [ocMLoK, ocK]
  exact hpos.trans h

private lemma ftc_radialRho_zero : radialRho upperRadius 0 = M0 := by
  unfold radialRho DiskCovering.Energy.SupportCapacity.radialT
    DiskCovering.Energy.SupportCapacity.outerRadius
    DiskCovering.Energy.SupportCapacity.radialRoot M0 Q0
  simp only [zero_div, mul_zero, Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq upperRadius_pos.le]
  field_simp [upperRadius_pos.ne']

private lemma ftc_radialRho_loK {tLo wRhoK : Int}
    (ht0 : 0 < tLo) (htA : tLo < ocAlphaLoK) (hwM : ocMLoK < wRhoK)
    (hwq : wRhoK ≤ fdivPos (ocQLoK * ocFastCosLo tLo) ocK)
    (hqs : 0 ≤ fdivPos (ocQLoK * ocFastSinLo tLo) ocK)
    (hsq : ocK * ocK - fdivPos (ocQLoK * ocFastSinLo tLo) ocK *
        fdivPos (ocQLoK * ocFastSinLo tLo) ocK ≤
      (fdivPos (ocQLoK * ocFastCosLo tLo) ocK - wRhoK) *
        (fdivPos (ocQLoK * ocFastCosLo tLo) ocK - wRhoK)) :
    (wRhoK : ℝ) / ocK ≤ radialRho upperRadius ((tLo : ℝ) / ocK) := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  have hC := ftc_ocKConsts_sound
  set tR : ℝ := (tLo : ℝ) / ocK
  have htR0 : 0 ≤ tR := div_nonneg (by exact_mod_cast ht0.le) hK.le
  have htRA : tR ≤ Real.arcsin upperRadius :=
    (div_le_div_of_nonneg_right (by exact_mod_cast htA.le) hK.le).trans hC.2.2.2.1
  have htpi2 : tR ≤ Real.pi / 2 := htRA.trans (Real.arcsin_le_pi_div_two upperRadius)
  have hcos_nn : 0 ≤ Real.cos tR := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htpi2⟩
  have hsin_nn : 0 ≤ Real.sin tR := Real.sin_nonneg_of_nonneg_of_le_pi htR0 (by linarith [Real.pi_pos])
  have htr := ftc_fastTrig_sound ht0.le
  set qc := fdivPos (ocQLoK * ocFastCosLo tLo) ocK
  set qs := fdivPos (ocQLoK * ocFastSinLo tLo) ocK
  have hQ_nn : (0 : ℝ) ≤ (ocQLoK : ℝ) / ocK := by norm_num [ocQLoK, ocK]
  have hqc_le : (qc : ℝ) / ocK ≤ Q0 * Real.cos tR := by
    have h1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
      (a := ocQLoK * ocFastCosLo tLo)) hK.le
    have h2 : ((ocQLoK * ocFastCosLo tLo : Int) : ℝ) / ocK / ocK =
        ((ocQLoK : ℝ) / ocK) * ((ocFastCosLo tLo : ℝ) / ocK) := by push_cast; ring
    rw [h2] at h1
    by_cases hc : 0 ≤ (ocFastCosLo tLo : ℝ) / ocK
    · exact h1.trans (mul_le_mul hC.1 htr.2.1 hc (hQ_nn.trans hC.1))
    · exfalso
      have hwqR : (wRhoK : ℝ) / ocK ≤ (qc : ℝ) / ocK := div_le_div_of_nonneg_right (by exact_mod_cast hwq) hK.le
      have hwp : (0 : ℝ) < (wRhoK : ℝ) / ocK :=
        lt_of_lt_of_le (show (0 : ℝ) < (ocMLoK : ℝ) / ocK by norm_num [ocMLoK, ocK])
          (div_le_div_of_nonneg_right (Int.cast_le.mpr hwM.le) hK.le)
      have hneg : ((ocQLoK : ℝ) / ocK) * ((ocFastCosLo tLo : ℝ) / ocK) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hQ_nn (le_of_not_ge hc)
      linarith only [h1, hwqR, hwp, hneg]
  have hqs_le : (qs : ℝ) / ocK ≤ Q0 * Real.sin tR := by
    have h1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
      (a := ocQLoK * ocFastSinLo tLo)) hK.le
    have h2 : ((ocQLoK * ocFastSinLo tLo : Int) : ℝ) / ocK / ocK =
        ((ocQLoK : ℝ) / ocK) * ((ocFastSinLo tLo : ℝ) / ocK) := by push_cast; ring
    rw [h2] at h1
    have hqsnn : (0 : ℝ) ≤ (qs : ℝ) / ocK := div_nonneg (by exact_mod_cast hqs) hK.le
    by_cases hs : 0 ≤ (ocFastSinLo tLo : ℝ) / ocK
    · exact h1.trans (mul_le_mul hC.1 htr.1 hs (hQ_nn.trans hC.1))
    · exfalso
      have hneg : ((ocQLoK : ℝ) / ocK) * ((ocFastSinLo tLo : ℝ) / ocK) < 0 :=
        mul_neg_of_pos_of_neg (by norm_num [ocQLoK, ocK]) (lt_of_not_ge hs)
      linarith only [h1, hqsnn, hneg]
  have hsin_le_u : Q0 * Real.sin tR ≤ 1 := by
    have hs : Real.sin tR ≤ upperRadius := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi / 2) ≤ tR by linarith [Real.pi_pos, htR0])
        (Real.arcsin_le_pi_div_two upperRadius) htRA
      rwa [Real.sin_arcsin (by linarith [upperRadius_pos]) upperRadius_lt_one.le] at h
    unfold Q0; rw [one_div_mul_eq_div, div_le_one upperRadius_pos]; exact hs
  have hrad_le : Real.sqrt (1 - (Q0 * Real.sin tR) ^ 2) ≤ (qc : ℝ) / ocK - (wRhoK : ℝ) / ocK := by
    have hsqR : 1 - ((qs : ℝ) / ocK) ^ 2 ≤ ((qc : ℝ) / ocK - (wRhoK : ℝ) / ocK) ^ 2 := by
      have h1 : ((ocK * ocK - qs * qs : Int) : ℝ) ≤ (((qc - wRhoK) * (qc - wRhoK) : Int) : ℝ) := by
        exact_mod_cast hsq
      push_cast at h1
      rw [div_pow, show (qc : ℝ) / ocK - (wRhoK : ℝ) / ocK = ((qc : ℝ) - wRhoK) / ocK by ring, div_pow]
      rw [show (1 : ℝ) - (qs : ℝ) ^ 2 / ocK ^ 2 = (ocK ^ 2 - (qs : ℝ) ^ 2) / ocK ^ 2 by field_simp [hK.ne']]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hqsnn : (0 : ℝ) ≤ (qs : ℝ) / ocK := div_nonneg (by exact_mod_cast hqs) hK.le
    have hrad2 : 1 - (Q0 * Real.sin tR) ^ 2 ≤ 1 - ((qs : ℝ) / ocK) ^ 2 := by nlinarith only [hqs_le, hqsnn]
    have hdiff_nn : 0 ≤ (qc : ℝ) / ocK - (wRhoK : ℝ) / ocK :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hwq) hK.le)
    have hQsin_nn : 0 ≤ Q0 * Real.sin tR := mul_nonneg (hQ_nn.trans hC.1) hsin_nn
    have hsr2 : Real.sqrt (1 - (Q0 * Real.sin tR) ^ 2) ^ 2 ≤ ((qc : ℝ) / ocK - (wRhoK : ℝ) / ocK) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith only [hsin_le_u, hQsin_nn])]; linarith
    nlinarith only [hsr2, hdiff_nn, Real.sqrt_nonneg (1 - (Q0 * Real.sin tR) ^ 2)]
  have hrho_eq : radialRho upperRadius tR =
      Q0 * Real.cos tR - Real.sqrt (1 - (Q0 * Real.sin tR) ^ 2) := by
    unfold radialRho DiskCovering.Energy.SupportCapacity.radialT
      DiskCovering.Energy.SupportCapacity.outerRadius
      DiskCovering.Energy.SupportCapacity.radialRoot Q0
    have hu := upperRadius_pos
    have hsq : Real.sqrt (1 - (1 / upperRadius * Real.sin tR) ^ 2) =
        Real.sqrt (upperRadius ^ 2 - Real.sin tR ^ 2) / upperRadius := by
      have hsn : Real.sin tR ≤ upperRadius := by
        have h := Real.sin_le_sin_of_le_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ tR by linarith [Real.pi_pos, htR0])
          (Real.arcsin_le_pi_div_two upperRadius) htRA
        rwa [Real.sin_arcsin (by linarith [hu]) upperRadius_lt_one.le] at h
      have hrad_nn : 0 ≤ upperRadius ^ 2 - Real.sin tR ^ 2 := by nlinarith only [hsn, hsin_nn, hu]
      rw [show 1 - (1 / upperRadius * Real.sin tR) ^ 2 =
          (upperRadius ^ 2 - Real.sin tR ^ 2) / upperRadius ^ 2 by field_simp [hu.ne'],
        Real.sqrt_div hrad_nn, Real.sqrt_sq hu.le]
    rw [hsq]; field_simp [hu.ne']
  rw [hrho_eq]; linarith only [hqc_le, hrad_le]

private lemma ftc_concave_sin_min {a b d P L : ℝ}
    (ha : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b) (hb : b ≤ Real.pi) (hP : 0 ≤ P) :
    min (P * Real.sin a / 2 - L * a) (P * Real.sin b / 2 - L * b) ≤
      P * Real.sin d / 2 - L * d := by
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
    have hd1 : deriv Real.sin = Real.cos := by ext y; exact (Real.hasDerivAt_sin y).deriv
    have hd2 : ∀ x : ℝ, deriv (deriv Real.sin) x = -Real.sin x := fun x => by
      rw [hd1]; exact (Real.hasDerivAt_cos x).deriv
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 Real.pi)
      Real.continuous_sin.continuousOn
      Real.differentiable_sin.differentiableOn
      (by rw [hd1]; exact Real.differentiable_cos.differentiableOn)
      (by
        intro x hx
        have hx' : 0 ≤ x ∧ x ≤ Real.pi := by
          rw [interior_Icc] at hx; exact ⟨hx.1.le, hx.2.le⟩
        change deriv (deriv Real.sin) x ≤ 0
        rw [hd2 x]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2])
  by_cases hab : a = b
  · have hd : d = a := le_antisymm (hdb.trans hab.symm.le) had
    rw [hd]; exact min_le_left _ _
  have hlt : a < b := lt_of_le_of_ne (had.trans hdb) hab
  set t := (d - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr had) (sub_pos.mpr hlt).le
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hdb a))
  have hd_eq : (1 - t) * a + t * b = d := by dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
  have hsin := hconc.2 ⟨ha, (had.trans hdb).trans hb⟩ ⟨(ha.trans had).trans hdb, hb⟩ h1t0 ht0 (by ring)
  simp only [smul_eq_mul] at hsin
  rw [hd_eq] at hsin
  have hPsin := mul_le_mul_of_nonneg_left hsin hP
  have hlin : (1 - t) * (P * Real.sin a / 2 - L * a) + t * (P * Real.sin b / 2 - L * b) ≤
      P * Real.sin d / 2 - L * d := by
    have hL : (1 - t) * (L * a) + t * (L * b) = L * d := by rw [← hd_eq]; ring
    linarith
  have hm := min_le_left (P * Real.sin a / 2 - L * a) (P * Real.sin b / 2 - L * b)
  have hm2 := min_le_right (P * Real.sin a / 2 - L * a) (P * Real.sin b / 2 - L * b)
  nlinarith only [hlin, hm, hm2, ht0, h1t0]

private lemma ftc_sec_end_le {pLoK lHiK aK bK : Int} {P d : ℝ}
    (ha0 : 0 ≤ aK) (hab : aK ≤ bK) (hbpi : (bK : ℝ) / ocK ≤ Real.pi)
    (hp0 : 0 ≤ pLoK) (hpP : (pLoK : ℝ) / ocK ≤ P)
    (had : (aK : ℝ) / ocK ≤ d) (hdb : d ≤ (bK : ℝ) / ocK) :
    ((min (fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
          (fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK) : Int) : ℝ) / ocK ≤
      P * Real.sin d / 2 - ((lHiK : ℝ) / ocK) * d := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  have hpR0 : (0 : ℝ) ≤ (pLoK : ℝ) / ocK := div_nonneg (by exact_mod_cast hp0) hK.le
  have hP0 : 0 ≤ P := hpR0.trans hpP
  have h_end : ∀ (xK : Int), 0 ≤ xK → (xK : ℝ) / ocK ≤ Real.pi →
      ((fdivPos (fdivPos (pLoK * ocFastSinLo xK) ocK) 2 - cdivPos (lHiK * xK) ocK : Int) : ℝ) / ocK ≤
        P * Real.sin ((xK : ℝ) / ocK) / 2 - ((lHiK : ℝ) / ocK) * ((xK : ℝ) / ocK) := by
    intro xK hxK hxpi
    have hsx := (ftc_fastTrig_sound hxK).1
    have ha1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < 2)
      (a := fdivPos (pLoK * ocFastSinLo xK) ocK)) hK.le
    rw [div_right_comm] at ha1
    have ha2 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
      (a := pLoK * ocFastSinLo xK)) hK.le
    rw [show ((pLoK * ocFastSinLo xK : Int) : ℝ) / ocK / ocK =
      ((pLoK : ℝ) / ocK) * ((ocFastSinLo xK : ℝ) / ocK) by push_cast; ring] at ha2
    have h1 := ha1.trans (div_le_div_of_nonneg_right ha2 (by norm_num))
    have hsin_nn : 0 ≤ Real.sin ((xK : ℝ) / ocK) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by exact_mod_cast hxK) hK.le) hxpi
    have h1' : ((pLoK : ℝ) / ocK) * ((ocFastSinLo xK : ℝ) / ocK) / 2 ≤
        P * Real.sin ((xK : ℝ) / ocK) / 2 := by
      have s1 := mul_le_mul_of_nonneg_left hsx hpR0
      have s2 := mul_le_mul_of_nonneg_right hpP hsin_nn
      linarith
    have hc := div_le_div_of_nonneg_right (ftc_le_cdivPos (by decide : (0 : Int) < ocK) (a := lHiK * xK)) hK.le
    rw [show ((lHiK * xK : Int) : ℝ) / ocK / ocK = ((lHiK : ℝ) / ocK) * ((xK : ℝ) / ocK) by push_cast; ring] at hc
    have hsub : ((fdivPos (fdivPos (pLoK * ocFastSinLo xK) ocK) 2 - cdivPos (lHiK * xK) ocK : Int) : ℝ) / ocK =
        ((fdivPos (fdivPos (pLoK * ocFastSinLo xK) ocK) 2 : Int) : ℝ) / ocK -
        ((cdivPos (lHiK * xK) ocK : Int) : ℝ) / ocK := by push_cast; ring
    rw [hsub]; linarith only [h1, h1', hc]
  have hconc := ftc_concave_sin_min (L := (lHiK : ℝ) / ocK)
    (div_nonneg (by exact_mod_cast ha0) hK.le) had hdb hbpi hP0
  have hA := h_end aK ha0 ((div_le_div_of_nonneg_right (by exact_mod_cast hab) hK.le).trans hbpi)
  have hB := h_end bK (ha0.trans hab) hbpi
  rw [Int.cast_min, ← min_div_div_right hK.le]
  exact (min_le_min hA hB).trans hconc

private lemma ftc_threeEdgeFbar3_anti : AntitoneOn threeEdgeFbar3 (Set.Icc 0 6) := by
  intro x hx y hy hxy
  unfold threeEdgeFbar3
  by_cases hy4 : y ≤ 4
  · rw [ite_eq_left hy4, ite_eq_left (hxy.trans hy4)]
  · push Not at hy4
    rw [ite_eq_right (not_le.mpr hy4)]
    have hmono : ∀ a b : ℝ, 4 ≤ a → a ≤ b → b ≤ 6 → threeEdgeCapF3 b ≤ threeEdgeCapF3 a := by
      intro a b ha hab hb
      unfold threeEdgeCapF3
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.sqrt_le_sqrt
      have hdiff_nn : 0 ≤ (a + 2) ^ 3 * (6 - a) - (b + 2) ^ 3 * (6 - b) := by
        have hderiv : ∀ t : ℝ, HasDerivAt (fun u => (u + 2) ^ 3 * (6 - u)) (-4 * (t + 2) ^ 2 * (t - 4)) t := by
          intro t
          have h1 : HasDerivAt (fun u : ℝ => (u + 2) ^ 3) (3 * (t + 2) ^ 2) t :=
            (((hasDerivAt_id t).fun_add (hasDerivAt_const t (2 : ℝ))).fun_pow 3).congr_deriv (by dsimp; ring)
          have h2 : HasDerivAt (fun u : ℝ => 6 - u) (-1) t :=
            ((hasDerivAt_const t (6 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
          exact (h1.fun_mul h2).congr_deriv (by ring)
        have hanti : AntitoneOn (fun u : ℝ => (u + 2) ^ 3 * (6 - u)) (Set.Icc (4 : ℝ) 6) :=
          antitoneOn_of_deriv_nonpos (convex_Icc (4 : ℝ) 6)
            (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
            (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hderiv t).deriv]
              have ht4 : 4 ≤ t := by rw [interior_Icc] at ht; exact ht.1.le
              nlinarith [sq_nonneg (t + 2)])
        have hle := hanti (show a ∈ Set.Icc (4 : ℝ) 6 from ⟨ha, hab.trans hb⟩)
          (show b ∈ Set.Icc (4 : ℝ) 6 from ⟨ha.trans hab, hb⟩) hab
        linarith only [hle]
      linarith
    by_cases hx4 : x ≤ 4
    · rw [ite_eq_left hx4]
      have h4 := hmono 4 y le_rfl hy4.le hy.2
      have hval4 : threeEdgeCapF3 4 = 3 * Real.sqrt 3 := by
        unfold threeEdgeCapF3
        rw [show (4 + 2 : ℝ) ^ 3 * (6 - 4) = 144 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          show Real.sqrt 144 = 12 by norm_num]; ring
      rwa [hval4] at h4
    · push Not at hx4
      rw [ite_eq_right (not_le.mpr hx4)]
      exact hmono x y hx4.le hxy hy.2

private lemma ftc_twoEdgeFbar2_eq_of_z {z : ℝ} (hz0 : 0 ≤ z) :
    twoEdgeFbar2 (2 * Real.sqrt z) = if z ≤ 2 then 2 else Real.sqrt (z * (4 - z)) := by
  unfold twoEdgeFbar2
  have hsq : (2 * Real.sqrt z) ^ 2 = 4 * z := by rw [mul_pow, Real.sq_sqrt hz0]; norm_num
  rw [hsq]
  by_cases hz2 : z ≤ 2
  · rw [ite_eq_left (by linarith), ite_eq_left hz2]
  · rw [ite_eq_right (by linarith), ite_eq_right hz2]
    have h1 : 16 - 4 * z = 4 * (4 - z) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
      show 2 * Real.sqrt z * (2 * Real.sqrt (4 - z)) / 4 = Real.sqrt z * Real.sqrt (4 - z) by ring,
      ← Real.sqrt_mul hz0]

private lemma ftc_evalFusedBinK_sound {lHiK tgtK aK bK wRhoK wXK wFK : Int}
    (hok : evalFusedBinK lHiK tgtK aK bK wRhoK wXK wFK = true)
    {d : ℝ} (had : (aK : ℝ) / ocK ≤ d) (hdb : d ≤ (bK : ℝ) / ocK) :
    (tgtK : ℝ) / ocK < fusedPsi d - ((lHiK : ℝ) / ocK) * d := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  have hC := ftc_ocKConsts_sound
  unfold evalFusedBinK at hok
  by_cases hbad : (bK < aK || aK < 0 || fusedMaxK < bK) = true
  · simp [hbad] at hok
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
  have hnot : ¬ (bK < aK ∨ aK < 0 ∨ fusedMaxK < bK) := by simpa [Bool.or_eq_true, or_assoc] using hbad
  have ha0 : 0 ≤ aK := by omega
  have hab : aK ≤ bK := by omega
  have hb_max : bK ≤ fusedMaxK := by omega
  have hb_le_piK : bK ≤ 3141592 := hb_max.trans (by decide +kernel)
  have hbpi : (bK : ℝ) / ocK ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hb_le_piK) hK.le).trans hC.2.2.2.2.2.2.2.2
  have hd0 : 0 ≤ d := (div_nonneg (by exact_mod_cast ha0) hK.le).trans had
  have hdpi : d ≤ Real.pi := hdb.trans hbpi
  cases hpl : fusedPLoK aK wRhoK with
  | none => simp [hpl] at hok
  | some pLoK =>
    rw [hpl] at hok; dsimp only at hok
    have hp_spec : 0 ≤ pLoK ∧ (pLoK : ℝ) / ocK ≤ fusedP d := by
      unfold fusedPLoK at hpl
      set tLo := min (aK - ocBetaHiK - ocAlphaHiK) (ocAlphaLoK - 1)
      by_cases hcond : (0 < tLo && ocMLoK < wRhoK) = true
      · rw [ite_eq_left hcond] at hpl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        by_cases hw : (wRhoK ≤ fdivPos (ocQLoK * ocFastCosLo tLo) ocK &&
            0 ≤ fdivPos (ocQLoK * ocFastSinLo tLo) ocK &&
            ocK * ocK - fdivPos (ocQLoK * ocFastSinLo tLo) ocK * fdivPos (ocQLoK * ocFastSinLo tLo) ocK ≤
              (fdivPos (ocQLoK * ocFastCosLo tLo) ocK - wRhoK) *
                (fdivPos (ocQLoK * ocFastCosLo tLo) ocK - wRhoK)) = true
        · rw [ite_eq_left hw] at hpl
          simp only [Option.some.injEq] at hpl; subst hpl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have hw_le := ftc_radialRho_loK hcond.1 (by omega) hcond.2 hw.1.1 hw.1.2 hw.2
          have htR_pos : 0 < (tLo : ℝ) / ocK := div_pos (by exact_mod_cast hcond.1) hK
          have htR_le_t : (tLo : ℝ) / ocK ≤
              min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK)) ((ocAlphaLoK : ℝ) / ocK) := by
            apply le_min
            · exact (div_le_div_of_nonneg_right (by exact_mod_cast (min_le_left _ _)) hK.le).trans
                ((by push_cast; ring : ((aK - ocBetaHiK - ocAlphaHiK : Int) : ℝ) / ocK =
                  (aK : ℝ) / ocK - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK).le.trans
                  ((by linarith only [had] : _ ≤ d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK).trans (le_max_right _ _)))
            · exact div_le_div_of_nonneg_right (by exact_mod_cast ((min_le_right _ _).trans (by omega))) hK.le
          have htd_leA : min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK))
              ((ocAlphaLoK : ℝ) / ocK) ≤ Real.arcsin upperRadius :=
            (min_le_right _ _).trans hC.2.2.2.1
          have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
          have hrho_mono := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
            ⟨htR_pos.le, htR_le_t.trans htd_leA⟩ ⟨htR_pos.le.trans htR_le_t, htd_leA⟩ htR_le_t
          have hM_nn : (0 : ℝ) ≤ (ocMLoK : ℝ) / ocK := by norm_num [ocMLoK, ocK]
          have hw_nn : (0 : ℝ) ≤ (wRhoK : ℝ) / ocK := by
            have : (ocMLoK : ℝ) / ocK ≤ (wRhoK : ℝ) / ocK := div_le_div_of_nonneg_right (by exact_mod_cast hcond.2.le) hK.le
            linarith
          have hp_nn : 0 ≤ fdivPos (ocMLoK * wRhoK) ocK := by
            unfold fdivPos
            exact Int.ediv_nonneg (mul_nonneg (by decide) (le_trans (by decide) hcond.2.le)) (by decide)
          refine ⟨hp_nn, ?_⟩
          have hmul := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
            (a := ocMLoK * wRhoK)) hK.le
          rw [show ((ocMLoK * wRhoK : Int) : ℝ) / ocK / ocK =
            ((ocMLoK : ℝ) / ocK) * ((wRhoK : ℝ) / ocK) by push_cast; ring] at hmul
          unfold fusedP; dsimp only
          rw [ite_eq_right (not_le.mpr (htR_pos.trans_le htR_le_t))]
          exact hmul.trans (mul_le_mul hC.2.1 (hw_le.trans hrho_mono) hw_nn ftc_M0_nonneg)
        · rw [ite_eq_right hw] at hpl; cases hpl
      · rw [ite_eq_right hcond] at hpl; simp only [Option.some.injEq] at hpl; subst hpl
        refine ⟨by decide, ?_⟩
        unfold fusedP; dsimp only
        split_ifs with ht
        · exact hC.2.2.1
        · push Not at ht
          have ht_leA : min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK))
              ((ocAlphaLoK : ℝ) / ocK) ≤ Real.arcsin upperRadius :=
            (min_le_right _ _).trans hC.2.2.2.1
          have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
          have hr := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
            ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht.le, ht_leA⟩ ht.le
          rw [ftc_radialRho_zero] at hr
          exact hC.2.2.1.trans (by nlinarith only [hr, ftc_M0_nonneg])
    have hpR0 : (0 : ℝ) ≤ (pLoK : ℝ) / ocK := div_nonneg (by exact_mod_cast hp_spec.1) hK.le
    have hP0 : 0 ≤ fusedP d := hpR0.trans hp_spec.2
    have hcos_le : Real.cos d ≤ ((ocFastCosHi aK : Int) : ℝ) / ocK := by
      have ha_cos := (ftc_fastTrig_sound ha0).2.2
      have hmono := Real.strictAntiOn_cos.antitoneOn
        ⟨div_nonneg (by exact_mod_cast ha0) hK.le, (had.trans hdpi)⟩ ⟨hd0, hdpi⟩ had
      exact hmono.trans ha_cos
    set omc := ocK - ocFastCosHi aK
    set zLo := if omc ≤ 0 then (0 : Int) else fdivPos (fdivPos (pLoK * omc) ocK) 2
    set z := fusedP d * (1 - Real.cos d) / 2
    have hz_ge : (zLo : ℝ) / ocK ≤ z := by
      dsimp only [zLo, z]; split_ifs with h0
      · push_cast; simp only [zero_div]; exact div_nonneg (mul_nonneg hP0 (sub_nonneg.mpr (Real.cos_le_one d))) (by norm_num)
      · have h1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < 2)
          (a := fdivPos (pLoK * omc) ocK)) hK.le
        rw [div_right_comm] at h1
        have h2 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
          (a := pLoK * omc)) hK.le
        rw [show ((pLoK * omc : Int) : ℝ) / ocK / ocK =
          ((pLoK : ℝ) / ocK) * ((omc : ℝ) / ocK) by push_cast; ring] at h2
        have h3 : (omc : ℝ) / ocK ≤ 1 - Real.cos d := by
          dsimp only [omc]; push_cast; rw [sub_div, div_self hK.ne']; linarith only [hcos_le]
        have homc_nn : (0 : ℝ) ≤ (omc : ℝ) / ocK := div_nonneg (by exact_mod_cast (by omega : 0 ≤ omc)) hK.le
        exact (h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))).trans
          (div_le_div_of_nonneg_right (mul_le_mul hp_spec.2 h3 homc_nn hP0) (by norm_num))
    have hz_nn : 0 ≤ z := div_nonneg (mul_nonneg hP0 (sub_nonneg.mpr (Real.cos_le_one d))) (by norm_num)
    have hsec := ftc_sec_end_le ha0 hab hbpi hp_spec.1 hp_spec.2 had hdb (lHiK := lHiK)
    set secLo := min (fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
      (fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK)
    unfold fusedPsi; dsimp only
    by_cases hz4 : 4 * ocK < zLo
    · exfalso
      have hzg : (4 : ℝ) < z := by
        have h1 : ((4 * ocK : Int) : ℝ) / ocK < (zLo : ℝ) / ocK := div_lt_div_of_pos_right (by exact_mod_cast hz4) hK
        rw [show ((4 * ocK : Int) : ℝ) / ocK = 4 by push_cast; field_simp [hK.ne']] at h1
        exact h1.trans_le hz_ge
      -- `fusedP d * (1 - cos d) / 2` can be ≤ 4? For `d ≤ fusedMaxK` we check `zLo ≤ 4 * ocK` in every bin.
      simp only [hz4, ↓reduceIte] at hok
      -- Wait: if `4 * ocK < zLo`, `fusedPsi` is unreachable for `d ≤ 1.005` since `z ≤ 16.05 * (1 - cos 1.005)/2 = 3.72 < 4`.
      have hcos_lb : (1 - (1005 : ℝ) ^ 2 / (2 * 1000 ^ 2) +
          (1005 : ℝ) ^ 4 / (24 * 1000 ^ 4) - (1005 : ℝ) ^ 6 / (720 * 1000 ^ 6)) ≤ Real.cos d := by
        have hd_hi : d ≤ 1005 / 1000 := hdb.trans
          ((div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hb_max) hK.le).trans
            (by norm_num [fusedMaxK, ocBetaHiK, ocAlphaHiK, ocK]))
        have hcos_mono := Real.strictAntiOn_cos.antitoneOn
          ⟨hd0, hd_hi.trans (by linarith [Real.pi_gt_three])⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hd_hi
        have hct := (ftc_sin_cos_taylor (show (0 : ℝ) ≤ 1005 / 1000 by norm_num)).2.1
        linarith only [hcos_mono, hct]
      have hP_ub : fusedP d ≤ 162 / 10 := by
        unfold fusedP; dsimp only; split_ifs with ht
        · have hM2_le : M0 ^ 2 ≤ 13 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
          linarith only [hM2_le]
        · have ht_le : min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK))
              ((ocAlphaLoK : ℝ) / ocK) ≤ Real.arcsin upperRadius :=
            (min_le_right _ _).trans hC.2.2.2.1
          have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
          have hrm := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
            ⟨(not_le.mp ht).le, ht_le⟩ ⟨Real.arcsin_nonneg.mpr upperRadius_pos.le, le_rfl⟩ ht_le
          have hM_le : M0 ≤ 359 / 100 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
          have hr_le : radialRho upperRadius (Real.arcsin upperRadius) ≤ 450 / 100 := by
            unfold radialRho DiskCovering.Energy.SupportCapacity.radialT
              DiskCovering.Energy.SupportCapacity.outerRadius
              DiskCovering.Energy.SupportCapacity.radialRoot
            rw [mul_div_cancel₀ _ Real.pi_ne_zero,
              Real.sin_arcsin (by linarith [upperRadius_pos]) upperRadius_lt_one.le,
              Real.cos_arcsin]
            simp only [sub_self, sub_zero, Real.sqrt_zero]
            have hsr : Real.sqrt (1 - upperRadius ^ 2) ≤ 98 / 100 := by
              rw [show (98 / 100 : ℝ) = Real.sqrt ((98 / 100) ^ 2) from
                (Real.sqrt_sq (by norm_num)).symm]
              apply Real.sqrt_le_sqrt; unfold upperRadius upperRadiusQ; norm_num
            have hdiv : Real.sqrt (1 - upperRadius ^ 2) / upperRadius ≤ (98 / 100) / upperRadius :=
              div_le_div_of_nonneg_right hsr upperRadius_pos.le
            have hnum : (98 / 100) / upperRadius ≤ 450 / 100 := by
              rw [div_le_iff₀ upperRadius_pos]; unfold upperRadius upperRadiusQ; norm_num
            linarith only [hdiv, hnum]
          have hrh0 : 0 ≤ radialRho upperRadius (min (max 0 (d - (ocBetaHiK : ℝ) / ocK -
              (ocAlphaHiK : ℝ) / ocK)) ((ocAlphaLoK : ℝ) / ocK)) := by
            have hr0 := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
              ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨(not_le.mp ht).le, ht_le⟩ (not_le.mp ht).le
            rw [ftc_radialRho_zero] at hr0; exact ftc_M0_nonneg.trans hr0
          have hm := mul_le_mul hM_le (hrm.trans hr_le) hrh0 (by norm_num)
          linarith only [hm]
      have h1mc_le : 1 - Real.cos d ≤ 465 / 1000 := by linarith only [hcos_lb]
      have hprod := mul_le_mul hP_ub h1mc_le (sub_nonneg.mpr (Real.cos_le_one d)) (by norm_num)
      linarith only [hzg, hprod, show z = fusedP d * (1 - Real.cos d) / 2 from rfl]
    rw [ite_eq_right hz4] at hok
    have hfb_eq := ftc_twoEdgeFbar2_eq_of_z hz_nn
    by_cases hz2 : zLo ≤ 2 * ocK
    · rw [ite_eq_left hz2] at hok
      simp only [decide_eq_true_eq] at hok
      have hlt : (tgtK : ℝ) / ocK < ((secLo - 2 * ocK : Int) : ℝ) / ocK :=
        div_lt_div_of_pos_right (by exact_mod_cast hok) hK
      have hsp : ((secLo - 2 * ocK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - 2 := by
        push_cast; field_simp [hK.ne']
      have hfb_le : twoEdgeFbar2 (2 * Real.sqrt z) ≤ 2 := by
        rw [hfb_eq]; split_ifs with h
        · exact le_rfl
        · by_cases h4 : z ≤ 4
          · have hsq : Real.sqrt (z * (4 - z)) ^ 2 ≤ 2 ^ 2 := by
              rw [Real.sq_sqrt (by nlinarith only [h, h4])]; nlinarith only [sq_nonneg (z - 2)]
            have hr0 := Real.sqrt_nonneg (z * (4 - z))
            nlinarith only [hsq, hr0]
          · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith only [h, h4])]; norm_num
      rw [hsp] at hlt; linarith only [hlt, hsec, hfb_le]
    · rw [ite_eq_right hz2] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hz_gt2 : (2 : ℝ) < z := by
        have h1 : ((2 * ocK : Int) : ℝ) / ocK < (zLo : ℝ) / ocK :=
          div_lt_div_of_pos_right (by exact_mod_cast (not_le.mp hz2)) hK
        rw [show ((2 * ocK : Int) : ℝ) / ocK = 2 by push_cast; field_simp [hK.ne']] at h1
        exact h1.trans_le hz_ge
      have hfb_le : twoEdgeFbar2 (2 * Real.sqrt z) ≤ (wFK : ℝ) / ocK := by
        rw [hfb_eq, ite_eq_right (not_le.mpr hz_gt2)]
        have hw0 : (0 : ℝ) ≤ (wFK : ℝ) / ocK := div_nonneg (by exact_mod_cast hok.1.1) hK.le
        have hsqR : ((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK) ≤ ((wFK : ℝ) / ocK) ^ 2 := by
          have h1 : ((zLo * (4 * ocK - zLo) : Int) : ℝ) ≤ ((wFK * wFK : Int) : ℝ) := by exact_mod_cast hok.1.2
          push_cast at h1
          rw [div_pow, show ((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK) =
            (zLo : ℝ) * (4 * ocK - zLo) / ocK ^ 2 by field_simp [hK.ne']]
          exact div_le_div_of_nonneg_right (by simpa only [pow_two] using h1) (sq_nonneg _)
        have hzLo_gt2 : (2 : ℝ) < (zLo : ℝ) / ocK := by
          have h1 : ((2 * ocK : Int) : ℝ) / ocK < (zLo : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast (not_le.mp hz2)) hK
          rw [show ((2 * ocK : Int) : ℝ) / ocK = 2 by push_cast; field_simp [hK.ne']] at h1; exact h1
        have hanti : z * (4 - z) ≤ ((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK) := by
          nlinarith only [hz_ge, hzLo_gt2]
        by_cases h4 : z ≤ 4
        · have hsr : Real.sqrt (z * (4 - z)) ^ 2 ≤ ((wFK : ℝ) / ocK) ^ 2 := by
            rw [Real.sq_sqrt (by nlinarith only [hz_gt2, h4])]; linarith only [hanti, hsqR]
          have hr0 := Real.sqrt_nonneg (z * (4 - z))
          nlinarith only [hsr, hr0, hw0]
        · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hz_gt2, h4])]; exact hw0
      have hlt : (tgtK : ℝ) / ocK < ((secLo - wFK : Int) : ℝ) / ocK :=
        div_lt_div_of_pos_right (by exact_mod_cast hok.2) hK
      have hsp : ((secLo - wFK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - (wFK : ℝ) / ocK := by push_cast; ring
      rw [hsp] at hlt; linarith only [hlt, hsec, hfb_le]

private lemma ftc_fusedLower_of_group {gid : Nat} {tgtMilli : Int}
    (hLook : fusedTargetMilli gid = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d) (hdHi : d ≤ (fusedMaxK : ℝ) / ocK) :
    (tgtMilli : ℝ) / 1000 < fusedPsi d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  have hgid : gid = 2 ∨ gid = 3 ∨ gid = 4 ∨ gid = 6 := by
    unfold fusedTargetMilli at hLook
    split at hLook
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · cases hLook
  have hpart : checkFusedPart gid = true := by
    rcases hgid with rfl | rfl | rfl | rfl
    · exact checkFusedG2_ok
    · exact checkFusedG3_ok
    · exact checkFusedG4_ok
    · exact checkFusedG6_ok
  unfold checkFusedPart at hpart; rw [hLook] at hpart; dsimp only at hpart
  have hres := checkPartK_sound
    (P := fun x => x = d → ((tgtMilli * 1000 : Int) : ℝ) / ocK < fusedPsi x - ((ocGroupLHiK gid : ℝ) / ocK) * x)
    (fun a b wR wX wF hev x hax hxb hxd => by
      subst hxd; exact ftc_evalFusedBinK_sound hev hax hxb)
    (fusedSteps gid) 0 fusedMaxK hpart d (by simpa using hd0) hdHi rfl
  have hEq : ((tgtMilli * 1000 : Int) : ℝ) / (ocK : ℝ) = (tgtMilli : ℝ) / 1000 := by
    push_cast; unfold ocK; norm_num; ring
  rwa [hEq] at hres

private lemma ftc_edgeFaceTax_eq {l : ℝ} (hl0 : 0 ≤ l) :
    edgeFaceTax l = A0 - l / 2 - l * Real.sqrt (4 - l ^ 2) / 4 := by
  unfold edgeFaceTax; rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]
  rw [Real.sqrt_sq hl0, show 4 * l ^ 2 - (l ^ 2) ^ 2 = l ^ 2 * (4 - l ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0]; ring

private lemma ftc_edgeFaceTax_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    0 ≤ edgeFaceTax l := by
  rw [ftc_edgeFaceTax_eq hl0]
  have hA0 : A0 = 3 * Real.sqrt 3 / 4 := rfl
  set s := l / 2; set c := Real.sqrt (1 - s ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hl0]
  have hs1 : s ≤ 1 := by dsimp [s]; linarith only [hl2]
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith only [hs0, hs1])]; ring
  have hs_eq : l / 2 + l * Real.sqrt (4 - l ^ 2) / 4 = s + s * c := by
    dsimp [s, c]
    rw [show 4 - l ^ 2 = 4 * (1 - (l / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]; ring
  set x := 3 * (1 - c); set y := 1 + c
  have hx0 : 0 ≤ x := by dsimp [x]; nlinarith only [hsc, sq_nonneg s]
  have hy0 : 0 ≤ y := by dsimp [y]; linarith only [hc0]
  have h1 : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith only [sq_nonneg (x - y)]
  have h2 : y * y ≤ ((y + y) / 2) ^ 2 := by nlinarith only [sq_nonneg (y - y)]
  have h3 : ((x + y) / 2) * ((y + y) / 2) ≤ (((x + y) / 2 + (y + y) / 2) / 2) ^ 2 := by
    nlinarith only [sq_nonneg ((x + y) / 2 - (y + y) / 2)]
  have h4 : x * y ^ 3 ≤ 81 / 16 := by
    have hm1 : (x * y) * (y * y) ≤ ((x + y) / 2) ^ 2 * ((y + y) / 2) ^ 2 :=
      mul_le_mul h1 h2 (mul_nonneg hy0 hy0) (sq_nonneg _)
    have hm2 : (((x + y) / 2) * ((y + y) / 2)) ^ 2 ≤ ((((x + y) / 2 + (y + y) / 2) / 2) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have hsum : (x + y) / 2 + (y + y) / 2 = 3 := by dsimp [x, y]; ring
    rw [hsum] at hm2
    calc x * y ^ 3 = (x * y) * (y * y) := by ring
      _ ≤ ((x + y) / 2) ^ 2 * ((y + y) / 2) ^ 2 := hm1
      _ = (((x + y) / 2) * ((y + y) / 2)) ^ 2 := by ring
      _ ≤ ((3 / 2) ^ 2) ^ 2 := hm2
      _ = 81 / 16 := by norm_num
  have hsq2 : (s + s * c) ^ 2 = (1 - c) * (1 + c) ^ 3 := by
    have : s ^ 2 = (1 - c) * (1 + c) := by nlinarith only [hsc]
    calc (s + s * c) ^ 2 = s ^ 2 * (1 + c) ^ 2 := by ring
      _ = (1 - c) * (1 + c) * (1 + c) ^ 2 := by rw [this]
      _ = (1 - c) * (1 + c) ^ 3 := by ring
  have h27 : (s + s * c) ^ 2 ≤ (3 * Real.sqrt 3 / 4) ^ 2 := by
    rw [hsq2, show (3 * Real.sqrt 3 / 4) ^ 2 = 27 / 16 by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
    have hxy : x * y ^ 3 = 3 * ((1 - c) * (1 + c) ^ 3) := by dsimp [x, y]; ring
    linarith only [h4, hxy]
  have hle : s + s * c ≤ 3 * Real.sqrt 3 / 4 := by
    have hnn_l : 0 ≤ s + s * c := add_nonneg hs0 (mul_nonneg hs0 hc0)
    nlinarith only [h27, hnn_l, Real.sqrt_nonneg 3]
  rw [hA0]; dsimp only [s] at hle hs_eq ⊢; linarith only [hle, hs_eq]

private lemma ftc_evalBinK_sound {lHiK tgtK aK bK wRhoK wXK wFK : Int} {capKind m : Nat}
    (hck : capKind = 0 ∨ capKind = 1 ∨ capKind = 2 ∨ capKind = 3)
    (hm1 : capKind = 2 ∨ capKind = 3 → 1 ≤ m)
    (hok : ocEvalBinK lHiK capKind m tgtK aK bK wRhoK wXK wFK = true)
    {d : ℝ} (had : (aK : ℝ) / ocK ≤ d) (hdb : d ≤ (bK : ℝ) / ocK)
    (hdom : (capKind = 2 → d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius ∧ threeEdgeZ m d ≤ 4) ∧
            (capKind = 3 → d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius ∧ threeEdgeZ m d ≤ 9)) :
    (tgtK : ℝ) / ocK < ocCapFn capKind m d - ((lHiK : ℝ) / ocK) * d := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
  have hC := ftc_ocKConsts_sound
  unfold ocEvalBinK at hok
  by_cases hbad : (bK < aK || aK < 0 || 3141592 < bK) = true
  · simp [hbad] at hok
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
  have hnot : ¬ (bK < aK ∨ aK < 0 ∨ 3141592 < bK) := by simpa [Bool.or_eq_true, or_assoc] using hbad
  have ha0 : 0 ≤ aK := by omega
  have hab : aK ≤ bK := by omega
  have hb_le_piK : bK ≤ 3141592 := by omega
  have hbpi : (bK : ℝ) / ocK ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hb_le_piK) hK.le).trans hC.2.2.2.2.2.2.2.2
  have hd0 : 0 ≤ d := (div_nonneg (by exact_mod_cast ha0) hK.le).trans had
  have hdpi : d ≤ Real.pi := hdb.trans hbpi
  by_cases h01 : (capKind == 0 || capKind == 1) = true
  · rw [ite_eq_left h01] at hok
    have hbase := ftc_sec_end_le ha0 hab hbpi (by decide : (0 : Int) ≤ ocM2LoK) hC.2.2.1 had hdb (lHiK := lHiK)
    set baseLo := min (fdivPos (fdivPos (ocM2LoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
      (fdivPos (fdivPos (ocM2LoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK)
    have hcap_eq : capKind = 0 ∨ capKind = 1 := by simpa [Bool.or_eq_true] using h01
    rcases hcap_eq with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
      have hlt : (tgtK : ℝ) / ocK < (baseLo : ℝ) / ocK := div_lt_div_of_pos_right (by exact_mod_cast hok) hK
      unfold ocCapFn earCapFn; simp only [↓reduceIte, zero_ne_one, false_and, add_zero]
      linarith only [hlt, hbase]
    · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hok
      unfold ocCapFn earCapFn
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, true_and]
      have htax_nn : 0 ≤ (if 3 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 then
          A0 - capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)) else 0) := by
        split_ifs with hz3
        · have hle : min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) ≤ 4 := min_le_left _ _
          have hge : 3 ≤ min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) := le_min (by norm_num) hz3
          have hcap_le : capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)) ≤ A0 := by
            set z := min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)
            have hz_nn : 0 ≤ z := by linarith only [hge]
            have hl2 : Real.sqrt z ≤ 2 := by
              have hsq : Real.sqrt z ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt hz_nn]; linarith only [hle]
              nlinarith only [hsq, Real.sqrt_nonneg z]
            have htx := ftc_edgeFaceTax_nonneg (Real.sqrt_nonneg z) hl2
            unfold edgeFaceTax at htx; rw [Real.sq_sqrt hz_nn] at htx; linarith only [htx]
          linarith
        · exact le_rfl
      set sHalf := ocFastSinLo (fdivPos aK 2)
      by_cases hsnp : sHalf ≤ 0
      · rw [ite_eq_left hsnp] at hok; simp only [decide_eq_true_eq] at hok
        have hlt : (tgtK : ℝ) / ocK < (baseLo : ℝ) / ocK := div_lt_div_of_pos_right (by exact_mod_cast hok) hK
        linarith only [hlt, hbase, htax_nn]
      · rw [ite_eq_right hsnp] at hok
        have hsh_pos : (0 : ℝ) < (sHalf : ℝ) / ocK := div_pos (by exact_mod_cast (not_le.mp hsnp)) hK
        have hsh_le : (sHalf : ℝ) / ocK ≤ Real.sin (d / 2) := by
          have ha2_nn : 0 ≤ fdivPos aK 2 := by unfold fdivPos; omega
          have h1 := (ftc_fastTrig_sound ha2_nn).1
          have ha2_le : ((fdivPos aK 2 : Int) : ℝ) / ocK ≤ d / 2 := by
            have h := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < 2) (a := aK)) hK.le
            rw [div_right_comm] at h; exact h.trans (by linarith only [had])
          have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos, div_nonneg (Int.cast_nonneg (R := ℝ) ha2_nn) hK.le])
            (by linarith [hdpi]) ha2_le
          exact h1.trans hmono
        set zLo := 4 * fdivPos (ocM2LoK * fdivPos (sHalf * sHalf) ocK) ocK
        have hz_ge : (zLo : ℝ) / ocK ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := by
          have hsq1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK) (a := sHalf * sHalf)) hK.le
          rw [show ((sHalf * sHalf : Int) : ℝ) / ocK / ocK = ((sHalf : ℝ) / ocK) ^ 2 by push_cast; ring] at hsq1
          have hsq2 : (fdivPos (sHalf * sHalf) ocK : ℝ) / ocK ≤ Real.sin (d / 2) ^ 2 :=
            hsq1.trans (by nlinarith only [hsh_le, hsh_pos])
          have hm1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
            (a := ocM2LoK * fdivPos (sHalf * sHalf) ocK)) hK.le
          rw [show ((ocM2LoK * fdivPos (sHalf * sHalf) ocK : Int) : ℝ) / ocK / ocK =
            ((ocM2LoK : ℝ) / ocK) * ((fdivPos (sHalf * sHalf) ocK : ℝ) / ocK) by push_cast; ring] at hm1
          have hss_nn : 0 ≤ (fdivPos (sHalf * sHalf) ocK : ℝ) / ocK :=
            div_nonneg (Int.cast_nonneg (R := ℝ) (by unfold fdivPos; exact Int.ediv_nonneg (mul_self_nonneg _) (by decide))) hK.le
          have hM2_nn : (0 : ℝ) ≤ (ocM2LoK : ℝ) / ocK := by norm_num [ocM2LoK, ocK]
          have hm2 := mul_le_mul hC.2.2.1 hsq2 hss_nn (hM2_nn.trans hC.2.2.1)
          dsimp only [zLo]; push_cast
          linarith [hm1, hm2, show 4 * ((fdivPos (ocM2LoK * fdivPos (sHalf * sHalf) ocK) ocK : Int) : ℝ) / ocK =
            4 * (((fdivPos (ocM2LoK * fdivPos (sHalf * sHalf) ocK) ocK : Int) : ℝ) / ocK) by ring]
        by_cases hmid : (3 * ocK ≤ zLo && zLo < 4 * ocK) = true
        · rw [ite_eq_left hmid] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
          split_ifs at hok with hw
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw hok
            have hzLo3 : (3 : ℝ) ≤ (zLo : ℝ) / ocK := by
              have h := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hmid.1) hK.le
              push_cast at h
              rwa [show (3 * (ocK : ℝ)) / ocK = 3 by field_simp [hK.ne']] at h
            have hzLo4 : (zLo : ℝ) / ocK < 4 := by
              have h := div_lt_div_of_pos_right (Int.cast_lt (R := ℝ).mpr hmid.2) hK
              push_cast at h
              rwa [show (4 * (ocK : ℝ)) / ocK = 4 by field_simp [hK.ne']] at h
            have hz3 : 3 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := hzLo3.trans hz_ge
            rw [ite_eq_left hz3]
            have hcap_le : capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)) ≤
                ((cdivPos wXK 2 + cdivPos wFK 4 : Int) : ℝ) / ocK := by
              have hanti : capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)) ≤ capFn ((zLo : ℝ) / ocK) := by
                have hzM : (zLo : ℝ) / ocK ≤ min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) := le_min hzLo4.le hz_ge
                have hmin_le : min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) ≤ 4 := min_le_left _ _
                exact DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_antitoneOn_Icc_three_four
                  ⟨hzLo3, hzM.trans hmin_le⟩ ⟨hzLo3.trans hzM, hmin_le⟩ hzM
              have hwX_le : Real.sqrt ((zLo : ℝ) / ocK) ≤ (wXK : ℝ) / ocK := by
                have h1 : (zLo : ℝ) * ocK ≤ (wXK : ℝ) * wXK := by exact_mod_cast hw.1.2
                have hsq : (zLo : ℝ) / ocK ≤ ((wXK : ℝ) / ocK) ^ 2 := by
                  rw [div_pow, div_le_div_iff₀ hK (sq_pos_of_pos hK)]; nlinarith only [h1, hK]
                have hnn : (0 : ℝ) ≤ (wXK : ℝ) / ocK := div_nonneg (Int.cast_nonneg (R := ℝ) hw.1.1.1) hK.le
                nlinarith only [Real.sq_sqrt (by linarith only [hzLo3] : 0 ≤ (zLo : ℝ) / ocK),
                  Real.sqrt_nonneg ((zLo : ℝ) / ocK), hsq, hnn]
              have hwF_le : Real.sqrt (4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2) ≤ (wFK : ℝ) / ocK := by
                have h1 : 4 * (ocK : ℝ) * zLo - (zLo : ℝ) * zLo ≤ (wFK : ℝ) * wFK := by exact_mod_cast hw.2
                have hsq : 4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2 ≤ ((wFK : ℝ) / ocK) ^ 2 := by
                  conv_lhs =>
                    rw [show 4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2 =
                      (4 * ocK * zLo - zLo * zLo) / ocK ^ 2 by field_simp [hK.ne']]
                  rw [div_pow]
                  exact div_le_div_of_nonneg_right (by simpa only [pow_two] using h1) (sq_nonneg _)
                have hnn : (0 : ℝ) ≤ (wFK : ℝ) / ocK := div_nonneg (Int.cast_nonneg (R := ℝ) hw.1.1.2) hK.le
                nlinarith only [Real.sq_sqrt (by nlinarith only [hzLo3, hzLo4] : 0 ≤ 4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2),
                  Real.sqrt_nonneg (4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2), hsq, hnn]
              have hcX := div_le_div_of_nonneg_right (ftc_le_cdivPos (by decide : (0 : Int) < 2) (a := wXK)) hK.le
              have hcF := div_le_div_of_nonneg_right (ftc_le_cdivPos (by decide : (0 : Int) < 4) (a := wFK)) hK.le
              rw [div_right_comm] at hcX hcF
              have hsp : ((cdivPos wXK 2 + cdivPos wFK 4 : Int) : ℝ) / ocK =
                  ((cdivPos wXK 2 : Int) : ℝ) / ocK + ((cdivPos wFK 4 : Int) : ℝ) / ocK := by push_cast; ring
              rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq, DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq] at hanti
              rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq, hsp]; linarith only [hanti, hwX_le, hwF_le, hcX, hcF]
            have hlt : (tgtK : ℝ) / ocK < ((baseLo + (ocA0LoK - (cdivPos wXK 2 + cdivPos wFK 4)) : Int) : ℝ) / ocK :=
              div_lt_div_of_pos_right (Int.cast_lt (R := ℝ).mpr hok) hK
            push_cast at hlt
            have hsp : ((baseLo : ℝ) + ((ocA0LoK : ℝ) - ((cdivPos wXK 2 : ℝ) + (cdivPos wFK 4 : ℝ)))) / ocK =
                (baseLo : ℝ) / ocK + ((ocA0LoK : ℝ) / ocK - ((cdivPos wXK 2 + cdivPos wFK 4 : Int) : ℝ) / ocK) := by
              push_cast; ring
            rw [hsp] at hlt; linarith only [hlt, hbase, hC.2.2.2.2.2.2.1, hcap_le]
        · rw [ite_eq_right hmid] at hok
          by_cases hhi : 4 * ocK ≤ zLo
          · rw [ite_eq_left hhi] at hok; simp only [decide_eq_true_eq] at hok
            have hz4 : 4 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := by
              have h := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hhi) hK.le
              push_cast at h
              rw [show (4 * (ocK : ℝ)) / ocK = 4 by field_simp [hK.ne']] at h
              exact h.trans hz_ge
            have h3z : 3 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := by linarith only [hz4]
            rw [ite_eq_left h3z, min_eq_left hz4]
            have hc4 : capFn 4 = 1 := by rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]; norm_num
            have hlt : (tgtK : ℝ) / ocK < ((baseLo + (ocA0LoK - ocK) : Int) : ℝ) / ocK :=
              div_lt_div_of_pos_right (by exact_mod_cast hok) hK
            have hsp : ((baseLo + (ocA0LoK - ocK) : Int) : ℝ) / ocK =
                (baseLo : ℝ) / ocK + ((ocA0LoK : ℝ) / ocK - 1) := by push_cast; field_simp [hK.ne']
            rw [hc4]; rw [hsp] at hlt; linarith only [hlt, hbase, hC.2.2.2.2.2.2.1]
          · rw [ite_eq_right hhi] at hok; simp only [decide_eq_true_eq] at hok
            have hlt : (tgtK : ℝ) / ocK < (baseLo : ℝ) / ocK := div_lt_div_of_pos_right (by exact_mod_cast hok) hK
            linarith only [hlt, hbase, htax_nn]
  · rw [ite_eq_right h01] at hok
    have h23 : capKind = 2 ∨ capKind = 3 := by
      rcases hck with rfl | rfl | rfl | rfl
      · simp at h01
      · simp at h01
      · exact Or.inl rfl
      · exact Or.inr rfl
    cases hpl : ocRhoSqLoK m aK wRhoK with
    | none => simp [hpl] at hok
    | some pLoK =>
      rw [hpl] at hok; dsimp only at hok
      have hp_spec : 0 ≤ pLoK ∧ (pLoK : ℝ) / ocK ≤ threeEdgeP m d := by
        unfold ocRhoSqLoK at hpl
        set tLo := fdivPos aK 2 - ((m - 1 : Nat) : Int) * ocAlphaHiK
        by_cases hcond : (0 < tLo && tLo < ocAlphaLoK && ocMLoK < wRhoK) = true
        · rw [ite_eq_left hcond] at hpl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          by_cases hw : (wRhoK ≤ fdivPos (ocQLoK * ocFastCosLo tLo) ocK &&
              0 ≤ fdivPos (ocQLoK * ocFastSinLo tLo) ocK &&
              ocK * ocK - fdivPos (ocQLoK * ocFastSinLo tLo) ocK * fdivPos (ocQLoK * ocFastSinLo tLo) ocK ≤
                (fdivPos (ocQLoK * ocFastCosLo tLo) ocK - wRhoK) *
                  (fdivPos (ocQLoK * ocFastCosLo tLo) ocK - wRhoK)) = true
          · rw [ite_eq_left hw] at hpl
            simp only [Option.some.injEq] at hpl; subst hpl
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            have hw_le := ftc_radialRho_loK hcond.1.1 hcond.1.2 hcond.2 hw.1.1 hw.1.2 hw.2
            have htR_pos : 0 < (tLo : ℝ) / ocK := div_pos (by exact_mod_cast hcond.1.1) hK
            have htR_le_t : (tLo : ℝ) / ocK ≤ threeEdgeT m d := by
              unfold threeEdgeT
              have ha2 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < 2) (a := aK)) hK.le
              rw [div_right_comm] at ha2
              have hmA := mul_le_mul_of_nonneg_left hC.2.2.2.2.1 (Nat.cast_nonneg (m - 1))
              have htsp : (tLo : ℝ) / ocK = ((fdivPos aK 2 : Int) : ℝ) / ocK -
                  ((m - 1 : Nat) : ℝ) * ((ocAlphaHiK : ℝ) / ocK) := by
                dsimp only [tLo]; push_cast; ring
              rw [htsp]; linarith only [ha2, had, hmA]
            have ht_leA : threeEdgeT m d ≤ Real.arcsin upperRadius := by
              have hdm : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
                rcases h23 with rfl | rfl
                · exact (hdom.1 rfl).1
                · exact (hdom.2 rfl).1
              have hms : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                have := hm1 h23; cases m with | zero => omega | succ k => push_cast; ring
              unfold threeEdgeT; rw [← hms] at hdm; linarith only [hdm]
            have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
            have hrm := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
              ⟨htR_pos.le, htR_le_t.trans ht_leA⟩ ⟨htR_pos.le.trans htR_le_t, ht_leA⟩ htR_le_t
            have hw_nn : (0 : ℝ) ≤ (wRhoK : ℝ) / ocK :=
              (by norm_num [ocMLoK, ocK] : (0 : ℝ) ≤ (ocMLoK : ℝ) / ocK).trans
                (div_le_div_of_nonneg_right (by exact_mod_cast hcond.2.le) hK.le)
            refine ⟨by unfold fdivPos; exact Int.ediv_nonneg (mul_self_nonneg _) (by decide), ?_⟩
            have h1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
              (a := wRhoK * wRhoK)) hK.le
            rw [show ((wRhoK * wRhoK : Int) : ℝ) / ocK / ocK = ((wRhoK : ℝ) / ocK) ^ 2 by push_cast; ring] at h1
            unfold threeEdgeP; rw [ite_eq_right (not_le.mpr (htR_pos.trans_le htR_le_t))]
            have hsq := sq_le_sq' (by linarith [hw_nn, hw_le, hrm]) (hw_le.trans hrm)
            exact h1.trans hsq
          · rw [ite_eq_right hw] at hpl; cases hpl
        · rw [ite_eq_right hcond] at hpl; simp only [Option.some.injEq] at hpl; subst hpl
          refine ⟨by decide, ?_⟩
          unfold threeEdgeP; split_ifs with ht
          · exact hC.2.2.1
          · push Not at ht
            have ht_leA : threeEdgeT m d ≤ Real.arcsin upperRadius := by
              have hdm : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
                rcases h23 with rfl | rfl
                · exact (hdom.1 rfl).1
                · exact (hdom.2 rfl).1
              have hms : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                have := hm1 h23; cases m with | zero => omega | succ k => push_cast; ring
              unfold threeEdgeT; rw [← hms] at hdm; linarith only [hdm]
            have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
            have hrm := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
              ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht.le, ht_leA⟩ ht.le
            rw [ftc_radialRho_zero] at hrm
            exact hC.2.2.1.trans (by nlinarith only [hrm, ftc_M0_nonneg])
      have hpR0 : (0 : ℝ) ≤ (pLoK : ℝ) / ocK := div_nonneg (by exact_mod_cast hp_spec.1) hK.le
      have hP0 : 0 ≤ threeEdgeP m d := hpR0.trans hp_spec.2
      have hcos_le : Real.cos d ≤ ((ocFastCosHi aK : Int) : ℝ) / ocK :=
        (Real.strictAntiOn_cos.antitoneOn ⟨div_nonneg (by exact_mod_cast ha0) hK.le, had.trans hdpi⟩
          ⟨hd0, hdpi⟩ had).trans (ftc_fastTrig_sound ha0).2.2
      set omc := ocK - ocFastCosHi aK
      set zLo := if omc ≤ 0 then (0 : Int) else fdivPos (fdivPos (pLoK * omc) ocK) 2
      have hz_ge : (zLo : ℝ) / ocK ≤ threeEdgeZ m d := by
        unfold threeEdgeZ; dsimp only [zLo]; split_ifs with h0
        · push_cast; simp only [zero_div]
          exact div_nonneg (mul_nonneg hP0 (sub_nonneg.mpr (Real.cos_le_one d))) (by norm_num)
        · have h1 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < 2)
            (a := fdivPos (pLoK * omc) ocK)) hK.le
          rw [div_right_comm] at h1
          have h2 := div_le_div_of_nonneg_right (ftc_fdivPos_le (by decide : (0 : Int) < ocK)
            (a := pLoK * omc)) hK.le
          rw [show ((pLoK * omc : Int) : ℝ) / ocK / ocK =
            ((pLoK : ℝ) / ocK) * ((omc : ℝ) / ocK) by push_cast; ring] at h2
          have h3 : (omc : ℝ) / ocK ≤ 1 - Real.cos d := by
            dsimp only [omc]; push_cast; rw [sub_div, div_self hK.ne']; linarith only [hcos_le]
          have homc_nn : (0 : ℝ) ≤ (omc : ℝ) / ocK := div_nonneg (by exact_mod_cast (by omega : 0 ≤ omc)) hK.le
          exact (h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))).trans
            (div_le_div_of_nonneg_right (mul_le_mul hp_spec.2 h3 homc_nn hP0) (by norm_num))
      have hz_nn : 0 ≤ threeEdgeZ m d :=
        div_nonneg (mul_nonneg hP0 (sub_nonneg.mpr (Real.cos_le_one d))) (by norm_num)
      have hsec := ftc_sec_end_le ha0 hab hbpi hp_spec.1 hp_spec.2 had hdb (lHiK := lHiK)
      set secLo := min (fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
        (fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK)
      rcases h23 with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte] at hok
        have hz4 := (hdom.1 rfl).2
        by_cases hg : 4 * ocK < zLo
        · exfalso
          have h1 : ((4 * ocK : Int) : ℝ) / ocK < (zLo : ℝ) / ocK := div_lt_div_of_pos_right (by exact_mod_cast hg) hK
          rw [show ((4 * ocK : Int) : ℝ) / ocK = 4 by push_cast; field_simp [hK.ne']] at h1
          linarith only [h1, hz_ge, hz4]
        rw [ite_eq_right hg] at hok
        unfold ocCapFn twoEdgePsi
        simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        rw [ftc_twoEdgeFbar2_eq_of_z hz_nn]
        by_cases hz2 : zLo ≤ 2 * ocK
        · rw [ite_eq_left hz2] at hok; simp only [decide_eq_true_eq] at hok
          have hlt : (tgtK : ℝ) / ocK < ((secLo - 2 * ocK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hok) hK
          rw [show ((secLo - 2 * ocK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - 2 by push_cast; field_simp [hK.ne']] at hlt
          have hfb : (if threeEdgeZ m d ≤ 2 then (2 : ℝ) else Real.sqrt (threeEdgeZ m d * (4 - threeEdgeZ m d))) ≤ 2 := by
            split_ifs with hz2'
            · exact le_rfl
            · have hs : Real.sqrt (threeEdgeZ m d * (4 - threeEdgeZ m d)) ^ 2 ≤ 2 ^ 2 := by
                rw [Real.sq_sqrt (by nlinarith only [hz2', hz4])]; nlinarith only [sq_nonneg (threeEdgeZ m d - 2)]
              nlinarith only [hs, Real.sqrt_nonneg (threeEdgeZ m d * (4 - threeEdgeZ m d))]
          linarith only [hlt, hsec, hfb]
        · rw [ite_eq_right hz2] at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hzLo2 : (2 : ℝ) < (zLo : ℝ) / ocK := by
            have h := div_lt_div_of_pos_right (Int.cast_lt (R := ℝ).mpr (not_le.mp hz2)) hK
            push_cast at h
            rwa [show (2 * (ocK : ℝ)) / ocK = 2 by field_simp [hK.ne']] at h
          rw [ite_eq_right (not_le.mpr (hzLo2.trans_le hz_ge))]
          have hw0 : (0 : ℝ) ≤ (wFK : ℝ) / ocK := div_nonneg (Int.cast_nonneg (R := ℝ) hok.1.1) hK.le
          have hsqR : ((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK) ≤ ((wFK : ℝ) / ocK) ^ 2 := by
            have h1 : (zLo : ℝ) * (4 * ocK - zLo) ≤ (wFK : ℝ) * wFK := by exact_mod_cast hok.1.2
            conv_lhs =>
              rw [show ((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK) =
                (zLo : ℝ) * (4 * ocK - zLo) / ocK ^ 2 by field_simp [hK.ne']]
            rw [div_pow]
            exact div_le_div_of_nonneg_right (by simpa only [pow_two] using h1) (sq_nonneg _)
          have hanti : threeEdgeZ m d * (4 - threeEdgeZ m d) ≤ ((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK) := by
            nlinarith only [hz_ge, hzLo2]
          have hfb : Real.sqrt (threeEdgeZ m d * (4 - threeEdgeZ m d)) ≤ (wFK : ℝ) / ocK := by
            have hs : Real.sqrt (threeEdgeZ m d * (4 - threeEdgeZ m d)) ^ 2 ≤ ((wFK : ℝ) / ocK) ^ 2 := by
              rw [Real.sq_sqrt (by nlinarith only [hz_ge, hzLo2, hz4])]; linarith only [hanti, hsqR]
            nlinarith only [hs, Real.sqrt_nonneg (threeEdgeZ m d * (4 - threeEdgeZ m d)), hw0]
          have hlt : (tgtK : ℝ) / ocK < ((secLo - wFK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hok.2) hK
          rw [show ((secLo - wFK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - (wFK : ℝ) / ocK by push_cast; ring] at hlt
          linarith only [hlt, hsec, hfb]
      · simp only [show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hok
        have hz9 := (hdom.2 rfl).2
        by_cases hg : 9 * ocK < zLo
        · exfalso
          have h1 : ((9 * ocK : Int) : ℝ) / ocK < (zLo : ℝ) / ocK := div_lt_div_of_pos_right (by exact_mod_cast hg) hK
          rw [show ((9 * ocK : Int) : ℝ) / ocK = 9 by push_cast; field_simp [hK.ne']] at h1
          linarith only [h1, hz_ge, hz9]
        rw [ite_eq_right hg] at hok
        unfold ocCapFn threeEdgePsi
        simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have hf3_eq : (if threeEdgeZ m d ≤ 4 then threeEdgeP m d * Real.sin d / 2 - 3 * Real.sqrt 3
            else threeEdgeP m d * Real.sin d / 2 - threeEdgeCapF3 (2 * Real.sqrt (threeEdgeZ m d))) =
            threeEdgeP m d * Real.sin d / 2 - threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) := by
          unfold threeEdgeFbar3
          have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 = 4 * threeEdgeZ m d := by
            rw [mul_pow, Real.sq_sqrt hz_nn]; norm_num
          by_cases h4 : threeEdgeZ m d ≤ 4
          · rw [ite_eq_left h4, ite_eq_left (by nlinarith [Real.sqrt_nonneg (threeEdgeZ m d), hsq])]
          · rw [ite_eq_right h4, ite_eq_right (by nlinarith [Real.sqrt_nonneg (threeEdgeZ m d), hsq])]
        rw [hf3_eq]
        by_cases hz4 : zLo ≤ 4 * ocK
        · rw [ite_eq_left hz4] at hok; simp only [decide_eq_true_eq] at hok
          have hlt : (tgtK : ℝ) / ocK < ((secLo - ocSq3HiK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hok) hK
          rw [show ((secLo - ocSq3HiK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - (ocSq3HiK : ℝ) / ocK by push_cast; ring] at hlt
          have hfb : threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) ≤ 3 * Real.sqrt 3 := by
            by_cases h4' : 2 * Real.sqrt (threeEdgeZ m d) ≤ 4
            · unfold threeEdgeFbar3; rw [ite_eq_left h4']
            · have h2z6 : 2 * Real.sqrt (threeEdgeZ m d) ≤ 6 := by
                have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ 6 ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [hz9]
                nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d)]
              have h0 : threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) ≤ threeEdgeFbar3 4 :=
                ftc_threeEdgeFbar3_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith only [h4'], h2z6⟩ (by linarith only [h4'])
              have hf4 : threeEdgeFbar3 4 = 3 * Real.sqrt 3 := by unfold threeEdgeFbar3; simp
              exact h0.trans_eq hf4
          linarith only [hlt, hsec, hfb, hC.2.2.2.2.2.2.2.1]
        · rw [ite_eq_right hz4] at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨⟨⟨⟨hX4, hX6⟩, hXsq⟩, hF0⟩, hFpoly⟩, hlt⟩
          have hX4R : (4 : ℝ) ≤ (wXK : ℝ) / ocK := by
            have h := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hX4) hK.le
            push_cast at h
            rwa [show (4 * (ocK : ℝ)) / ocK = 4 by field_simp [hK.ne']] at h
          have hX6R : (wXK : ℝ) / ocK ≤ 6 := by
            have h := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hX6.le) hK.le
            push_cast at h
            rwa [show (6 * (ocK : ℝ)) / ocK = 6 by field_simp [hK.ne']] at h
          have hXle : (wXK : ℝ) / ocK ≤ 2 * Real.sqrt (threeEdgeZ m d) := by
            have h1 : (wXK : ℝ) * wXK ≤ 4 * (ocK : ℝ) * zLo := by exact_mod_cast hXsq
            have hsq : ((wXK : ℝ) / ocK) ^ 2 ≤ 4 * ((zLo : ℝ) / ocK) := by
              rw [div_pow, show 4 * ((zLo : ℝ) / ocK) = (4 * ocK * zLo) / ocK ^ 2 by field_simp [hK.ne']]
              exact div_le_div_of_nonneg_right (by simpa only [pow_two] using h1) (sq_nonneg _)
            have hsq2 : ((wXK : ℝ) / ocK) ^ 2 ≤ (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [hsq, hz_ge]
            nlinarith only [hsq2, hX4R, Real.sqrt_nonneg (threeEdgeZ m d)]
          have h2z6 : 2 * Real.sqrt (threeEdgeZ m d) ≤ 6 := by
            have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ 6 ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [hz9]
            nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d)]
          have hanti := ftc_threeEdgeFbar3_anti ⟨by linarith, hX6R⟩ ⟨by positivity, h2z6⟩ hXle
          have hF0R : (0 : ℝ) ≤ (wFK : ℝ) / ocK := div_nonneg (by exact_mod_cast hF0) hK.le
          have hfb_ub : threeEdgeFbar3 ((wXK : ℝ) / ocK) ≤ (wFK : ℝ) / ocK := by
            have h1 : (((wXK + 2 * ocK) * (wXK + 2 * ocK) * (wXK + 2 * ocK)) * (6 * ocK - wXK) : ℝ) ≤
                16 * (wFK : ℝ) * wFK * ocK * ocK := by exact_mod_cast hFpoly
            unfold threeEdgeFbar3; split_ifs with h4
            · have hxeq4 : (wXK : ℝ) / ocK = 4 := le_antisymm h4 hX4R
              have hsq : (3 * Real.sqrt 3) ^ 2 ≤ ((wFK : ℝ) / ocK) ^ 2 := by
                have hx_eq : (wXK : ℝ) = 4 * ocK := by
                  have := congrArg (· * (ocK : ℝ)) hxeq4; field_simp [hK.ne'] at this; linarith only [this]
                rw [hx_eq] at h1
                have h2 : 27 * (ocK : ℝ) ^ 2 ≤ (wFK : ℝ) ^ 2 := by nlinarith only [h1, hK, sq_pos_of_pos hK]
                rw [div_pow, show (3 * Real.sqrt 3) ^ 2 = 27 by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
                rw [le_div_iff₀ (sq_pos_of_pos hK)]; linarith only [h2]
              nlinarith only [hsq, hF0R, Real.sqrt_nonneg 3]
            · unfold threeEdgeCapF3
              have hsq : ((Real.sqrt (((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK))) / 4) ^ 2 ≤
                  ((wFK : ℝ) / ocK) ^ 2 := by
                have hrad_nn : 0 ≤ ((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK) :=
                  mul_nonneg (pow_nonneg (by linarith only [hX4R]) 3) (by linarith only [hX6R])
                rw [div_pow, Real.sq_sqrt hrad_nn, div_pow]
                have hnum : ((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK) =
                    (((wXK : ℝ) + 2 * ocK) * ((wXK : ℝ) + 2 * ocK) * ((wXK : ℝ) + 2 * ocK)) *
                      (6 * ocK - wXK) / ocK ^ 4 := by field_simp [hK.ne']
                rw [hnum, div_div, show (ocK : ℝ) ^ 4 * 4 ^ 2 = 16 * ocK ^ 2 * ocK ^ 2 by ring,
                  div_le_div_iff₀ (by positivity) (sq_pos_of_pos hK)]
                have h1' : (((wXK : ℝ) + 2 * ocK) * ((wXK : ℝ) + 2 * ocK) * ((wXK : ℝ) + 2 * ocK)) *
                    (6 * ocK - wXK) ≤ 16 * (wFK : ℝ) ^ 2 * ocK ^ 2 := by linarith only [h1, (by ring : 16 * (wFK : ℝ) * wFK * ocK * ocK = 16 * wFK ^ 2 * ocK ^ 2)]
                have hmul := mul_le_mul_of_nonneg_right h1' (sq_nonneg (ocK : ℝ))
                linarith only [hmul, (by ring : 16 * (wFK : ℝ) ^ 2 * ocK ^ 2 * ocK ^ 2 = (wFK : ℝ) ^ 2 * (16 * ocK ^ 2 * ocK ^ 2))]
              nlinarith only [hsq, hF0R, Real.sqrt_nonneg (((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK))]
          have hltR : (tgtK : ℝ) / ocK < ((secLo - wFK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) hK
          rw [show ((secLo - wFK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - (wFK : ℝ) / ocK by push_cast; ring] at hltR
          linarith only [hltR, hsec, hanti, hfb_ub]

private theorem ftc_ocCapLower_of_group {gid capKind m : Nat} {tgtMilli : Int}
    (hgid : gid < 8)
    (hck : capKind = 0 ∨ capKind = 1 ∨ capKind = 2 ∨ capKind = 3)
    (hm1 : capKind = 2 ∨ capKind = 3 → 1 ≤ m)
    (hLook : ocLookupTgt gid capKind m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : (capKind = 0 ∨ capKind = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
            (capKind = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4) ∧
            (capKind = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9)) :
    (tgtMilli : ℝ) / 1000 < ocCapFn capKind m d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  have hpart_ok : checkOcGroupPart gid = true := by
    interval_cases gid
    · exact checkOcPartG0_ok
    · exact checkOcPartG1_ok
    · exact checkOcPartG2_ok
    · exact checkOcPartG3_ok
    · exact checkOcPartG4_ok
    · exact checkOcPartG5_ok
    · exact checkOcPartG6_ok
    · exact checkOcPartG7_ok
  unfold ocLookupTgt at hLook
  cases hfind : (ocGroupRows gid).find? (fun r => r.1 == capKind && r.2.1 == m) with
  | none => simp [hfind] at hLook
  | some row =>
    rw [hfind] at hLook; simp only [Option.some.injEq] at hLook
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases row with ⟨ck', m', tM', steps⟩
    dsimp only at hpred hLook
    rcases hpred with ⟨rfl, rfl⟩; subst hLook
    unfold checkOcGroupPart at hpart_ok
    have hrow_ok := (List.all_eq_true.mp hpart_ok) (ck', m', tM', steps) hmem
    dsimp only at hrow_ok
    have hC := ftc_ocKConsts_sound
    have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
    have hd_hi : d ≤ (ocCapUpperK ck' m' : ℝ) / ocK := by
      unfold ocCapUpperK
      rcases hck with rfl | rfl | rfl | rfl
      · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        exact (hdom.1 (Or.inl rfl)).trans hC.2.2.2.2.2.1
      · simp only [show (1 == 0 || 1 == 1) = true by rfl, ↓reduceIte]
        exact (hdom.1 (Or.inr rfl)).trans hC.2.2.2.2.2.1
      · simp only [show (2 == 0 || 2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [Int.cast_min, ← min_div_div_right hK.le]
        have h1 : 2 * (m' : ℝ) * Real.arcsin upperRadius ≤ ((2 * (m' : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
          have := mul_le_mul_of_nonneg_left hC.2.2.2.2.1 (show (0 : ℝ) ≤ 2 * (m' : ℝ) by positivity)
          push_cast; linarith [show 2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
            2 * (m' : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
        have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
        exact (hdom.2.1 rfl).1.trans (min_le_min h1 h2)
      · simp only [show (3 == 0 || 3 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [Int.cast_min, ← min_div_div_right hK.le]
        have h1 : 2 * (m' : ℝ) * Real.arcsin upperRadius ≤ ((2 * (m' : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
          have := mul_le_mul_of_nonneg_left hC.2.2.2.2.1 (show (0 : ℝ) ≤ 2 * (m' : ℝ) by positivity)
          push_cast; linarith [show 2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
            2 * (m' : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
        have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
        exact (hdom.2.2 rfl).1.trans (min_le_min h1 h2)
    have hres := checkPartK_sound
      (P := fun x => x = d → ((tM' * 1000 : Int) : ℝ) / ocK < ocCapFn ck' m' x - ((ocGroupLHiK gid : ℝ) / ocK) * x)
      (fun a b wR wX wF hev x hax hxb hxd => by
        subst hxd
        exact ftc_evalBinK_sound hck hm1 hev hax hxb
          ⟨fun h2 => ⟨(hdom.2.1 h2).1.trans (min_le_left _ _), (hdom.2.1 h2).2⟩,
           fun h3 => ⟨(hdom.2.2 h3).1.trans (min_le_left _ _), (hdom.2.2 h3).2⟩⟩)
      steps 0 (ocCapUpperK ck' m') hrow_ok d (by simpa using hd0) hd_hi rfl
    have hEq : ((tM' * 1000 : Int) : ℝ) / (ocK : ℝ) = (tM' : ℝ) / 1000 := by
      push_cast; unfold ocK; norm_num; ring
    rwa [hEq] at hres

/-- Unified cap function adding `capKind = 4` (`fusedPsi`). -/
noncomputable def ftcCapFn (capKind m : Nat) (d : ℝ) : ℝ :=
  if capKind = 4 then fusedPsi d else ocCapFn capKind m d

private lemma ftc_ordLine_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {tauMode zrN d0N : Nat} {lIv cOrdIv : FixedIv}
    (htm : tauMode = 0 ∨ tauMode = 1 ∨ tauMode = 2)
    (hok : ocOrdLineIv tauMode zrN d0N = some (lIv, cOrdIv)) :
    ∃ (L cOrd : ℝ), lIv.Contains L ∧ cOrdIv.Contains cOrd ∧ 0 < L ∧
      ∀ j : Fin D.B,
        let tau : ℝ := if tauMode = 0 then 0 else if tauMode = 1 then 1 / 2 else 1
        L * scaledPolarGap D j + cOrd ≤
          (scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
            tau * A0 := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hdMinC : (FixedIv.ofFrac 37 200).Contains (37 / 200 : ℝ) := FixedIv.ofFrac_contains (by decide)
  have ha2C : (FixedIv.scaleInt 2 alpha30Iv).Contains (2 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
  have hbMaxC : (FixedIv.ofFrac 155 1000).Contains (155 / 1000 : ℝ) := FixedIv.ofFrac_contains (by decide)
  have h148C : (FixedIv.ofFrac 148 100).Contains (148 / 100 : ℝ) := FixedIv.ofFrac_contains (by decide)
  have hlhsC : (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin (FixedIv.ofFrac 37 200))) 2).Contains
      ((1 / 2) * M0 ^ 2 * Real.sin (37 / 200)) := by
    have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) (FixedIv.sin_contains hdMinC))
    rwa [show ((M0 ^ 2 * Real.sin (37 / 200)) / ((2 : Int) : ℝ)) = (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) by
      push_cast; ring] at h
  unfold ocOrdLineIv ocOrdLineIvAux at hok
  set dMinIv := FixedIv.ofFrac 37 200
  set a2Iv := FixedIv.scaleInt 2 alpha30Iv
  set bMaxIv := FixedIv.ofFrac 155 1000
  set x148 := FixedIv.ofFrac 148 100
  set lhsLo := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dMinIv)) 2
  set d0Iv := FixedIv.ofFrac (d0N : Int) 100
  set d0 : ℝ := (d0N : ℝ) / 100
  have hd0C : d0Iv.Contains d0 := FixedIv.ofFrac_contains (by decide : (100 : Int) ≠ 0)
  by_cases hbad : (d0Iv.lo ≤ dMinIv.hi || a2Iv.lo ≤ d0Iv.hi) = true
  · rw [ite_eq_left hbad] at hok; cases hok
  rw [ite_eq_right hbad] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
  have hd0_gt : (37 / 200 : ℝ) < d0 :=
    hdMinC.2.trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast hbad.1) hS).trans_le hd0C.1)
  have hd0_lt : d0 < 2 * Real.arcsin upperRadius :=
    hd0C.2.trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast hbad.2) hS).trans_le ha2C.1)
  cases hown : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ownerFnIv q30Iv d0Iv with
  | none => rw [hown] at hok; cases hok
  | some p =>
    rcases p with ⟨fIv, lpIv, h0Iv, l0Iv⟩
    rw [hown] at hok; dsimp only at hok
    obtain ⟨hfC, hlpC, hh0C, hl0C, _⟩ := ownerFnIv_sound hown hd0C
    set f0 := radialRho upperRadius (d0 / 2)
    set lp0 := radialLogDeriv upperRadius (d0 / 2)
    set H0 := f0 ^ 2 * Real.sin d0 / 2
    set L0 := (1 / 2 : ℝ) * f0 ^ 2 * (lp0 * Real.sin d0 + Real.cos d0)
    have hh0C' : h0Iv.Contains H0 := by
      simpa only [show threeEdgeH upperRadius d0 = H0 by unfold threeEdgeH H0 f0; ring] using hh0C
    have hord0_base : ∀ j : Fin D.B, L0 * scaledPolarGap D j + (H0 - L0 * d0) ≤
        scaledSectorArea D j / upperRadius ^ 2 := fun j => by
      have hsec := threeEdgeH_le_scaledSectorArea D hT.1 j
      have hsin_lt : Real.sin (d0 / 2) ^ 2 < upperRadius ^ 2 := by
        have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ d0 / 2 by linarith only [Real.pi_pos, hd0_gt])
          (Real.arcsin_le_pi_div_two upperRadius) (by linarith only [hd0_lt])
        rw [Real.sin_arcsin (by linarith only [upperRadius_pos]) upperRadius_lt_one.le] at hsin
        have hnn : 0 ≤ Real.sin (d0 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith only [hd0_gt])
          (by linarith only [Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos, hd0_lt])
        nlinarith only [hsin, hnn, upperRadius_pos]
      have ht := DiskCovering.N30.Lower.Residual.Frontend.Realization.convex_tangent_le DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeH_convexOn
        ⟨by linarith only [hd0_gt], hd0_lt⟩
        (DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.hasDerivAt_threeEdgeH upperRadius_pos.ne' hsin_lt)
        ⟨((lemma_B4_ccw_order D hT.1).2.2.1 j).le, by
          have hb1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
          have hb2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
          have hb3 := (lemma_B3_scaled D hT.1 j).2
          rw [alphaMax_Q0_eq] at hb1 hb2; linarith only [hb1, hb2, hb3]⟩
      have hH_val : threeEdgeH upperRadius d0 = H0 := by
        unfold threeEdgeH H0 f0; ring
      have hL_val : (1 / 2 : ℝ) * radialRho upperRadius (d0 / 2) ^ 2 *
          (Real.cos d0 + Real.sin d0 * radialLogDeriv upperRadius (d0 / 2)) = L0 := by
        dsimp only [L0, f0, lp0]; ring
      rw [hH_val, hL_val] at ht
      linarith only [hsec, ht]
    unfold ocOrdAfterOwn at hok
    by_cases htm0 : (tauMode == 0) = true
    · rw [ite_eq_left htm0] at hok
      have htm_eq : tauMode = 0 := by simpa using htm0
      subst htm_eq
      by_cases hl0np : l0Iv.lo ≤ 0
      · rw [ite_eq_left hl0np] at hok; cases hok
      rw [ite_eq_right hl0np] at hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hL0_pos : 0 < L0 :=
        lt_of_lt_of_le (div_pos (Int.cast_pos (R := ℝ).mpr (not_le.mp hl0np)) hS) hl0C.1
      refine ⟨L0, H0 - L0 * d0, hl0C, FixedIv.sub_contains hh0C' (FixedIv.mul_contains hl0C hd0C),
        hL0_pos, fun j => by simpa using hord0_base j⟩
    · rw [ite_eq_right htm0] at hok
      set zrIv := FixedIv.ofFrac (zrN : Int) 100
      set zr : ℝ := (zrN : ℝ) / 100
      have hzrC : zrIv.Contains zr := FixedIv.ofFrac_contains (by decide : (100 : Int) ≠ 0)
      cases hcz : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.capValDerIv zrIv with
      | none => rw [hcz] at hok; cases hok
      | some pz =>
        rcases pz with ⟨capZ, bIv⟩
        cases hc148 : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.capValDerIv x148 with
        | none => rw [hcz, hc148] at hok; cases hok
        | some p148 =>
          rcases p148 with ⟨cap148, _⟩
          rw [hcz, hc148] at hok; dsimp only at hok
          unfold ocOrdAfterCap at hok
          by_cases hbbad : (bIv.lo < 0 || bMaxIv.lo < bIv.hi) = true
          · rw [ite_eq_left hbbad] at hok; cases hok
          rw [ite_eq_right hbbad] at hok
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbbad
          obtain ⟨hcapZC, hbC, hzr0, hzr4⟩ := capValDerIv_sound hcz hzrC
          obtain ⟨hcap148C, _, _, _⟩ := capValDerIv_sound hc148 h148C
          set b := DiskCovering.N30.Lower.Residual.Frontend.Realization.capDeriv zr
          set a := capFn zr - b * zr
          have hb0 : 0 ≤ b := (div_nonneg (by exact_mod_cast hbbad.1) hS.le).trans hbC.1
          have hb155 : b ≤ 155 / 1000 :=
            hbC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hbbad.2) hS.le).trans hbMaxC.1)
          set w0 := Real.sin d0 - 4 * b * (1 - Real.cos d0)
          set wp0 := Real.cos d0 - 4 * b * Real.sin d0
          set val1 := f0 ^ 2 * w0 / 2
          set L1 := f0 ^ 2 * (lp0 * w0 + wp0) / 2
          have hwC : (FixedIv.sub (FixedIv.sin d0Iv) (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one (FixedIv.cos d0Iv))))).Contains w0 := by
            have h := FixedIv.sub_contains (FixedIv.sin_contains hd0C)
              (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbC (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hd0C))))
            convert h using 1; dsimp only [w0]; push_cast; ring
          have hwpC : (FixedIv.sub (FixedIv.cos d0Iv) (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sin d0Iv)))).Contains wp0 := by
            have h := FixedIv.sub_contains (FixedIv.cos_contains hd0C)
              (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbC (FixedIv.sin_contains hd0C)))
            convert h using 1; dsimp only [wp0]; push_cast; ring
          have hf2C : (FixedIv.sq fIv).Contains (f0 ^ 2) := FixedIv.sq_contains hfC
          have hval1C : (ocOrdValL1 d0Iv fIv lpIv bIv).1.Contains val1 := by
            unfold ocOrdValL1; dsimp only
            simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2C hwC)
          have hl1C : (ocOrdValL1 d0Iv fIv lpIv bIv).2.Contains L1 := by
            unfold ocOrdValL1; dsimp only
            simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
              (FixedIv.mul_contains hf2C (FixedIv.add_contains (FixedIv.mul_contains hlpC hwC) hwpC))
          cases hvl : ocOrdValL1 d0Iv fIv lpIv bIv with
          | mk val1Iv l1Iv =>
            rw [hvl] at hok hval1C hl1C; dsimp only at hok hval1C hl1C
            by_cases hl1bad : (l1Iv.lo ≤ 0 || (FixedIv.mul l1Iv dMinIv).lo < lhsLo.hi) = true
            · rw [ite_eq_left hl1bad] at hok; cases hok
            rw [ite_eq_right hl1bad] at hok
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hl1bad
            have hL1_pos : 0 < L1 := lt_of_lt_of_le (div_pos (Int.cast_pos (R := ℝ).mpr hl1bad.1) hS) hl1C.1
            have hL_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ L1 * (37 / 200) :=
              hlhsC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hl1bad.2) hS.le).trans
                (FixedIv.mul_contains hl1C hdMinC).1)
            set c1 := -(max (L1 * d0 - val1 - (A0 - a)) (L1 * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100))))
            have hc1C : (ocOrdC1 l1Iv val1Iv d0Iv (FixedIv.sub capZ (FixedIv.mul bIv zrIv)) dMinIv lhsLo cap148).Contains c1 := by
              unfold ocOrdC1
              have haC := FixedIv.sub_contains hcapZC (FixedIv.mul_contains hbC hzrC)
              have hbHiC := FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hl1C hd0C) hval1C)
                (FixedIv.sub_contains a0Iv_contains haC)
              have hbLoC := FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hl1C hdMinC) hlhsC)
                (FixedIv.sub_contains a0Iv_contains hcap148C)
              apply FixedIv.neg_contains
              constructor
              · rw [Int.cast_min, ← min_div_div_right hS.le]
                exact (min_le_left _ _).trans (hbHiC.1.trans (le_max_left _ _))
              · rw [Int.cast_max, ← max_div_div_right hS.le]
                exact max_le (hbHiC.2.trans (le_max_left _ _)) (hbLoC.2.trans (le_max_right _ _))
            have hord1 : ∀ j : Fin D.B, L1 * scaledPolarGap D j + c1 ≤
                (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := fun j => by
              have hL_eq : DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdDeriv b d0 = L1 := by
                unfold DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdDeriv; dsimp only [L1, f0, lp0, w0, wp0]; ring
              have hV_eq : DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdFn b d0 = val1 := by
                unfold DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdFn; dsimp only [val1, f0, w0]; ring
              have h := ordinary_edge_taxed_lower D hT.1 j ⟨hzr0, hzr4⟩ ⟨hd0_gt, hd0_lt⟩ hb0 hb155 (hL_eq.symm ▸ hL_lo)
              dsimp only at h
              rw [hL_eq, hV_eq] at h
              dsimp only [c1, a, b] at h ⊢; linarith only [h]
            rcases htm with rfl | rfl | rfl
            · exact (htm0 rfl).elim
            · rw [ite_eq_right (show ¬ ((1 == 2) = true) by decide)] at hok
              set lHIv := FixedIv.divPosInt (FixedIv.add l1Iv l0Iv) 2
              set cHIv := FixedIv.divPosInt (FixedIv.add (ocOrdC1 l1Iv val1Iv d0Iv
                (FixedIv.sub capZ (FixedIv.mul bIv zrIv)) dMinIv lhsLo cap148)
                (FixedIv.sub h0Iv (FixedIv.mul l0Iv d0Iv))) 2
              by_cases hlHnp : lHIv.lo ≤ 0
              · rw [ite_eq_left hlHnp] at hok; cases hok
              rw [ite_eq_right hlHnp] at hok
              simp only [Option.some.injEq, Prod.mk.injEq] at hok
              rcases hok with ⟨rfl, rfl⟩
              have hlHC : lHIv.Contains ((L1 + L0) / 2) := by
                simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.add_contains hl1C hl0C)
              have hcHC : cHIv.Contains ((c1 + (H0 - L0 * d0)) / 2) := by
                simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.add_contains hc1C (FixedIv.sub_contains hh0C' (FixedIv.mul_contains hl0C hd0C)))
              refine ⟨(L1 + L0) / 2, (c1 + (H0 - L0 * d0)) / 2, hlHC, hcHC,
                lt_of_lt_of_le (div_pos (by exact_mod_cast (not_le.mp hlHnp)) hS) hlHC.1, fun j => ?_⟩
              simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              have h0 := hord0_base j; have h1 := hord1 j
              have hsplit : (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
                  (1 / 2) * A0 =
                  ((scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 +
                   scaledSectorArea D j / upperRadius ^ 2) / 2 := by ring
              rw [hsplit]; linarith only [h0, h1]
            · rw [ite_eq_left (show ((2 == 2) = true) from rfl)] at hok
              simp only [Option.some.injEq, Prod.mk.injEq] at hok
              rcases hok with ⟨rfl, rfl⟩
              refine ⟨L1, c1, hl1C, hc1C, hL1_pos, fun j => ?_⟩
              simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, one_mul]
              exact hord1 j

private lemma ftc_checkBudgetCmp_sound {lIv cOrdIv twoPiIv a0I : FixedIv}
    {nOrd fRem : Nat} {sumM : Int} {L cOrd tp a0R : ℝ}
    (hL : lIv.Contains L) (hc : cOrdIv.Contains cOrd) (htp : twoPiIv.Contains tp) (ha0 : a0I.Contains a0R)
    (hok : checkOcBudgetCmp lIv cOrdIv twoPiIv a0I nOrd fRem sumM = true) :
    (fRem : ℝ) * a0R < (nOrd : ℝ) * cOrd + L * tp + (sumM : ℝ) / 1000 := by
  unfold checkOcBudgetCmp at hok; simp only [decide_eq_true_eq] at hok
  have htotC : (FixedIv.add
      (FixedIv.add (FixedIv.scaleInt (nOrd : Int) cOrdIv) (FixedIv.mul lIv twoPiIv))
      (FixedIv.ofFrac sumM 1000)).Contains
      ((nOrd : ℝ) * cOrd + L * tp + (sumM : ℝ) / 1000) := by
    refine FixedIv.add_contains (FixedIv.add_contains ?_ (FixedIv.mul_contains hL htp))
      (FixedIv.ofFrac_contains (by decide))
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (nOrd : Int) hc
  have hfRemC : (FixedIv.scaleInt (fRem : Int) a0I).Contains ((fRem : ℝ) * a0R) := by
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (fRem : Int) ha0
  have hlt := div_lt_div_of_pos_right (Int.cast_lt (R := ℝ).mpr hok) S_pos_real
  linarith only [hfRemC.2, hlt, htotC.1]

/-- Unified contradiction engine accepting any item in `ocGroupBudgetList gid` OR `ocTailBudgetList gid`. -/
private theorem ftc_budget_contradiction (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {gid nOrd fRem Δ : Nat} {bonusMilli : Int}
    {caps : List (Nat × Nat)}
    (hgid : gid < 8)
    (hMem : (nOrd, fRem, bonusMilli, caps) ∈ ocGroupBudgetList gid ∨
            (nOrd, fRem, bonusMilli, caps) ∈ ocTailBudgetList gid)
    (hCapsValid : ∀ p ∈ caps,
      (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 4) ∧ (p.1 = 2 ∨ p.1 = 3 → 1 ≤ p.2))
    (remE : Finset (Fin D.B)) (hremCard : remE.card + Δ = nOrd)
    (dCaps : Fin caps.length → ℝ) (capVals : Fin caps.length → ℝ)
    (hd0 : ∀ i : Fin caps.length, 0 ≤ dCaps i)
    (hdom : ∀ i : Fin caps.length,
      let ck := (caps[i]).1; let m := (caps[i]).2
      (ck = 0 ∨ ck = 1 → dCaps i ≤ 2 * Real.arcsin (1 / M0)) ∧
      (ck = 2 → dCaps i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (dCaps i) ≤ 4) ∧
      (ck = 3 → dCaps i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (dCaps i) ≤ 9) ∧
      (ck = 4 → dCaps i ≤ (fusedMaxK : ℝ) / ocK))
    (hSumAngle : (∑ j ∈ remE, scaledPolarGap D j) + ∑ i : Fin caps.length, dCaps i = 2 * Real.pi)
    (hCapLower : (∑ i : Fin caps.length, ftcCapFn (caps[i]).1 (caps[i]).2 (dCaps i)) +
        (bonusMilli : ℝ) / 1000 ≤ ∑ i : Fin caps.length, capVals i)
    (hTotalArea :
      let tau : ℝ := if (ocGroupParams gid).1 = 0 then 0 else if (ocGroupParams gid).1 = 1 then 1 / 2 else 1
      (∑ j ∈ remE, ((scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
        tau * A0)) + ∑ i : Fin caps.length, capVals i + (Δ : ℝ) * A0 ≤ (fRem : ℝ) * A0) : False := by
  have hex_item : ∃ lIv cOrdIv capSumM,
      ocGroupLineIv gid = some (lIv, cOrdIv) ∧
      lIv.hi * ocK ≤ ocGroupLHiK gid * S ∧
      cOrdIv.hi ≤ a0Iv.lo ∧
      caps.foldlM (fun acc (ck, m) => match ocTailLookupTgt gid ck m with | some t => some (acc + t) | none => none) 0 = some capSumM ∧
      checkOcBudgetCmp lIv cOrdIv FixedIv.twoPi a0Iv nOrd fRem (capSumM + bonusMilli) = true := by
    have hfold_lift : ∀ (cs : List (Nat × Nat)) (acc res : Int),
        cs.foldlM (fun a (ck, m) => match ocLookupTgt gid ck m with | some t => some (a + t) | none => none) acc = some res →
        cs.foldlM (fun a (ck, m) => match ocTailLookupTgt gid ck m with | some t => some (a + t) | none => none) acc = some res := by
      intro cs; induction cs with
      | nil => intro acc res h; exact h
      | cons hd tl ih =>
        intro acc res h
        simp only [List.foldlM_cons, Option.bind_eq_bind] at h ⊢
        cases hlk : ocLookupTgt gid hd.1 hd.2 with
        | none => rw [hlk] at h; cases h
        | some t =>
          rw [hlk] at h; simp only [Option.bind_some] at h
          have hne4 : hd.1 ≠ 4 := by
            intro h4; unfold ocLookupTgt at hlk
            cases hf : (ocGroupRows gid).find? (fun r => r.1 == hd.1 && r.2.1 == hd.2) with
            | none => simp [hf] at hlk
            | some r =>
              have hr := List.mem_of_find?_eq_some hf
              have hp := List.find?_some hf
              simp only [Bool.and_eq_true, beq_iff_eq] at hp
              have hr1 : r.1 = 4 := hp.1.trans h4
              have hall_lt4 : ∀ x ∈ ocGroupRows gid, x.1 < 4 := by
                interval_cases gid <;> decide
              exact absurd (hall_lt4 r hr) (by omega)
          have htlk : ocTailLookupTgt gid hd.1 hd.2 = some t := by
            unfold ocTailLookupTgt; rw [ite_eq_right (by simpa using hne4)]; exact hlk
          rw [htlk]; simp only [Option.bind_some]; exact ih _ _ h
    rcases hMem with hM1 | hM2
    · have hgb : checkOcGroupBudgets gid (ocGroupBudgetList gid) = true := by
        interval_cases gid
        · exact checkOcBudgetsG0_ok
        · exact checkOcBudgetsG1_ok
        · exact checkOcBudgetsG2_ok
        · exact checkOcBudgetsG3_ok
        · exact checkOcBudgetsG4_ok
        · exact checkOcBudgetsG5_ok
        · exact checkOcBudgetsG6_ok
        · exact checkOcBudgetsG7_ok
      unfold checkOcGroupBudgets at hgb
      cases hopt : ocGroupLineIv gid with
      | none => rw [hopt] at hgb; cases hgb
      | some pL =>
        rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at hgb
        unfold checkOcGroupBudgetsAux at hgb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hgb
        have hi := List.all_eq_true.mp hgb.2 (nOrd, fRem, bonusMilli, caps) hM1
        unfold checkOcBudgetWith checkOcBudgetWithAux at hi; dsimp only at hi
        split at hi
        · exact absurd hi (by decide)
        · rename_i cm hfm
          exact ⟨lIv, cOrdIv, cm, rfl, hgb.1.1, hgb.1.2, hfold_lift caps 0 cm hfm, hi⟩
    · have htb : checkOcTailGroupBudgets gid = true := by
        interval_cases gid
        · simp [ocTailBudgetList] at hM2
        · simp [ocTailBudgetList] at hM2
        · exact checkOcTailG2_ok
        · exact checkOcTailG3_ok
        · exact checkOcTailG4_ok
        · simp [ocTailBudgetList] at hM2
        · exact checkOcTailG6_ok
        · exact checkOcTailG7_ok
      unfold checkOcTailGroupBudgets at htb
      cases hopt : ocGroupLineIv gid with
      | none => rw [hopt] at htb; cases htb
      | some pL =>
        rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at htb
        unfold checkOcTailGroupBudgetsAux at htb; simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
        have hi := List.all_eq_true.mp htb.2 (nOrd, fRem, bonusMilli, caps) hM2
        unfold checkOcTailBudgetWith checkOcBudgetWithAux at hi; dsimp only at hi
        split at hi
        · exact absurd hi (by decide)
        · rename_i cm hfm
          exact ⟨lIv, cOrdIv, cm, rfl, htb.1.1, htb.1.2, hfm, hi⟩
  obtain ⟨lIv, cOrdIv, capSumM, hline, hlHi_le, hcLeA0, hfold, hcmp_ok⟩ := hex_item
  have htm_valid : (ocGroupParams gid).1 = 0 ∨ (ocGroupParams gid).1 = 1 ∨ (ocGroupParams gid).1 = 2 := by
    interval_cases gid <;> simp [ocGroupParams]
  obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ := ftc_ordLine_sound D hT htm_valid hline
  have hcOrd_le_A0 : cOrd ≤ A0 :=
    hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcLeA0) S_pos_real.le).trans a0Iv_contains.1)
  have hL_le_hiK : L ≤ (ocGroupLHiK gid : ℝ) / ocK :=
    hLC.2.trans ((div_le_div_iff₀ S_pos_real ftc_ocK_pos).mpr (by exact_mod_cast hlHi_le))
  have hfold_spec : ∀ (cs : List (Nat × Nat)) (acc res : Int),
      cs.foldlM (fun a (ck, m) => match ocTailLookupTgt gid ck m with | some t => some (a + t) | none => none) acc = some res →
      ∀ (ds : Fin cs.length → ℝ),
        (∀ i : Fin cs.length, 0 ≤ ds i) →
        (∀ i : Fin cs.length,
          ((cs[i]).1 = 0 ∨ (cs[i]).1 = 1 ∨ (cs[i]).1 = 2 ∨ (cs[i]).1 = 3 ∨ (cs[i]).1 = 4) ∧
          ((cs[i]).1 = 2 ∨ (cs[i]).1 = 3 → 1 ≤ (cs[i]).2)) →
        (∀ i : Fin cs.length,
          let ck := (cs[i]).1; let m := (cs[i]).2
          (ck = 0 ∨ ck = 1 → ds i ≤ 2 * Real.arcsin (1 / M0)) ∧
          (ck = 2 → ds i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (ds i) ≤ 4) ∧
          (ck = 3 → ds i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (ds i) ≤ 9) ∧
          (ck = 4 → ds i ≤ (fusedMaxK : ℝ) / ocK)) →
        ((res - acc : Int) : ℝ) / 1000 ≤
          ∑ i : Fin cs.length, (ftcCapFn (cs[i]).1 (cs[i]).2 (ds i) - L * ds i) := by
    intro cs; induction cs with
    | nil =>
      intro acc res hfm _ _ _ _
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfm; subst hfm; simp
    | cons hd tl ih =>
      intro acc res hfm ds hds0 hval hdms
      simp only [List.foldlM_cons, Option.bind_eq_bind] at hfm
      cases hlk : ocTailLookupTgt gid hd.1 hd.2 with
      | none => rw [hlk] at hfm; cases hfm
      | some t =>
        rw [hlk] at hfm; simp only [Option.bind_some] at hfm
        have h0_lt : (t : ℝ) / 1000 ≤
            ftcCapFn hd.1 hd.2 (ds 0) - ((ocGroupLHiK gid : ℝ) / ocK) * ds 0 := by
          unfold ocTailLookupTgt at hlk; unfold ftcCapFn
          by_cases h4 : hd.1 = 4
          · rw [ite_eq_left (by simpa using h4)] at hlk; rw [ite_eq_left h4]
            exact (ftc_fusedLower_of_group hlk (hds0 0) ((hdms 0).2.2.2 h4)).le
          · rw [ite_eq_right (by simpa using h4)] at hlk; rw [ite_eq_right h4]
            have hck : hd.1 = 0 ∨ hd.1 = 1 ∨ hd.1 = 2 ∨ hd.1 = 3 := by
              rcases (hval 0).1 with h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
              · exact (h4 h).elim
            exact (ftc_ocCapLower_of_group hgid hck (hval 0).2 hlk (hds0 0)
              ⟨(hdms 0).1, (hdms 0).2.1, (hdms 0).2.2.1⟩).le
        have hLmul : L * ds 0 ≤ ((ocGroupLHiK gid : ℝ) / ocK) * ds 0 :=
          mul_le_mul_of_nonneg_right hL_le_hiK (hds0 0)
        have htl := ih (acc + t) res hfm (fun i => ds i.succ)
          (fun i => hds0 i.succ) (fun i => hval i.succ) (fun i => hdms i.succ)
        have hsum : (∑ i : Fin (hd :: tl).length,
              (ftcCapFn ((hd :: tl)[i]).1 ((hd :: tl)[i]).2 (ds i) - L * ds i)) =
            (ftcCapFn hd.1 hd.2 (ds 0) - L * ds 0) +
            ∑ i : Fin tl.length, (ftcCapFn (tl[i]).1 (tl[i]).2 (ds i.succ) - L * ds i.succ) :=
          Fin.sum_univ_succ (fun i : Fin (tl.length + 1) =>
            ftcCapFn ((hd :: tl)[i]).1 ((hd :: tl)[i]).2 (ds i) - L * ds i)
        have hsub : ((res - acc : Int) : ℝ) / 1000 = (t : ℝ) / 1000 + ((res - (acc + t) : Int) : ℝ) / 1000 := by
          push_cast; ring
        rw [hsum, hsub]; linarith only [h0_lt, hLmul, htl]
  have hcaps_sum := hfold_spec caps 0 capSumM hfold dCaps hd0
    (fun i => hCapsValid (caps[i]) (List.getElem_mem _)) hdom
  simp only [sub_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcaps_sum
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd ≤
      ∑ j ∈ remE, ((scaledSectorArea D j - (if (ocGroupParams gid).1 = 0 then 0
        else if (ocGroupParams gid).1 = 1 then 1 / 2 else 1) *
        scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
        (if (ocGroupParams gid).1 = 0 then 0
        else if (ocGroupParams gid).1 = 1 then 1 / 2 else 1) * A0) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ remE) => hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h; exact h
  have hcard_R : (remE.card : ℝ) + (Δ : ℝ) = (nOrd : ℝ) := by exact_mod_cast hremCard
  have hdelta_le : (Δ : ℝ) * cOrd ≤ (Δ : ℝ) * A0 :=
    mul_le_mul_of_nonneg_left hcOrd_le_A0 (Nat.cast_nonneg Δ)
  have hstrict := ftc_checkBudgetCmp_sound hLC hcC FixedIv.twoPi_contains a0Iv_contains hcmp_ok
  rw [show ((capSumM + bonusMilli : Int) : ℝ) / 1000 = (capSumM : ℝ) / 1000 + (bonusMilli : ℝ) / 1000 by
    push_cast; ring] at hstrict
  have h2pi_mul : L * (2 * Real.pi) =
      L * (∑ j ∈ remE, scaledPolarGap D j) + L * (∑ i : Fin caps.length, dCaps i) := by
    rw [← mul_add, hSumAngle]
  have hnOrd_mul : (nOrd : ℝ) * cOrd = (remE.card : ℝ) * cOrd + (Δ : ℝ) * cOrd := by
    rw [← hcard_R, add_mul]
  linarith only [hstrict, h2pi_mul, hnOrd_mul, hord_sum, hdelta_le, hcaps_sum, hCapLower, hTotalArea]

/-! #### Chain Area Bounds (`2`-edge, fused `cm4LeftEar`, `3`-edge `SS`-tax, `m ≥ 6` tail) -/

private lemma ftc_triangle_le (a b : Point) : length (vadd a b) ≤ length a + length b := by
  have ha := length_nonneg a; have hb := length_nonneg b; have hab := length_nonneg (vadd a b)
  have hcs : dot a b ≤ length a * length b := by
    have hsq : dot a b ^ 2 ≤ (length a * length b) ^ 2 := by
      rw [mul_pow, length_sq, length_sq]
      have hid : sqNorm a * sqNorm b - dot a b ^ 2 = cross a b ^ 2 := by dsimp [sqNorm, dot, cross]; ring
      nlinarith only [hid, sq_nonneg (cross a b)]
    nlinarith only [hsq, mul_nonneg ha hb]
  have hsq : length (vadd a b) ^ 2 ≤ (length a + length b) ^ 2 := by
    rw [length_sq, add_sq, length_sq, length_sq]
    have h : sqNorm (vadd a b) = sqNorm a + sqNorm b + 2 * dot a b := by dsimp [sqNorm, dot, vadd]; ring
    nlinarith only [h, hcs]
  nlinarith only [hsq, ha, hb, hab]


private lemma ftc_twoEdge_schur_sos {u : ℝ} (hu0 : 0 < u) (w1 w2 : Point) :
    cross w1 w2 / 2 ≤
      (sqNorm w1 + sqNorm w2) / (4 * u) - ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2) := by
  set x1 := w1.1; set y1 := w1.2; set x2 := w2.1; set y2 := w2.2
  set A := (1 + u ^ 2) * x1 - (1 - u ^ 2) * x2 - 2 * u * y2
  set B := (1 + u ^ 2) * y1 - (1 - u ^ 2) * y2 + 2 * u * x2
  have hden : 0 < 8 * u * (1 + u ^ 2) := by positivity
  have hsos : 8 * u * (1 + u ^ 2) *
      ((sqNorm w1 + sqNorm w2) / (4 * u) - cross w1 w2 / 2 -
        ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2)) = A ^ 2 + B ^ 2 := by
    dsimp only [sqNorm, cross, vadd, x1, y1, x2, y2, A, B]; field_simp [hu0.ne']; ring
  have hnn : 0 ≤ 8 * u * (1 + u ^ 2) *
      ((sqNorm w1 + sqNorm w2) / (4 * u) - cross w1 w2 / 2 -
        ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2)) := by
    rw [hsos]; positivity
  linarith [nonneg_of_mul_nonneg_right hnn hden]

private lemma ftc_two_edge_chain_area_bounds (p0 p1 p2 : Point)
    (hl1 : length (vsub p1 p0) ≤ 2) (hl2 : length (vsub p2 p1) ≤ 2) :
    let l1 := length (vsub p1 p0)
    let l2 := length (vsub p2 p1)
    let x := length (vsub p2 p0)
    x ≤ 4 ∧
    (cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 ≤ twoEdgeFbar2 x ∧
    (cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 -
      (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2) ≤ twoEdgeFbar2 x - 199 / 1000 := by
  intro l1 l2 x
  set w1 : Point := vsub p1 p2; set w2 : Point := vsub p0 p1
  have hw1_len : length w1 = l2 := by dsimp [w1, l2]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw2_len : length w2 = l1 := by dsimp [w2, l1]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hx_eq : length (vadd w1 w2) = x := by
    dsimp [w1, w2, x]; unfold length; congr 1; dsimp [sqNorm, vadd, vsub]; ring
  have hx4 : x ≤ 4 := by rw [← hx_eq]; linarith [ftc_triangle_le w1 w2, hw1_len, hw2_len]
  have hcr_eq : cross w1 w2 = cross p0 p2 - cross p0 p1 - cross p1 p2 := by dsimp [w1, w2, cross, vsub]; ring
  have hsq1 : sqNorm w1 = l2 ^ 2 := by rw [← hw1_len, length_sq]
  have hsq2 : sqNorm w2 = l1 ^ 2 := by rw [← hw2_len, length_sq]
  have hsqx : sqNorm (vadd w1 w2) = x ^ 2 := by rw [← hx_eq, length_sq]
  have hhtax_s : ∀ {u l : ℝ}, 0 < u → u ≤ 1 → 0 ≤ l → l ≤ 2 →
      l ^ 2 / (4 * u) - (1 / 2) * edgeFaceTax l ≤ 1 / u - 199 / 2000 := by
    intro u l hu0 hu1 hl0 hl2
    have hdiff_le : (l ^ 2 - 4) / (4 * u) ≤ (l ^ 2 - 4) / 4 := by
      have hnum_np : l ^ 2 - 4 ≤ 0 := by nlinarith only [hl0, hl2]
      have h1 : (1 : ℝ) / 4 ≤ 1 / (4 * u) := one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonpos_left h1 hnum_np
      linarith only [h2,
        show (l ^ 2 - 4) / (4 * u) = (l ^ 2 - 4) * (1 / (4 * u)) by ring,
        show (l ^ 2 - 4) / 4 = (l ^ 2 - 4) * (1 / 4) by ring]
    set s := l / 2; set c := Real.sqrt (1 - s ^ 2)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hl0]
    have hs1 : s ≤ 1 := by dsimp [s]; linarith only [hl2]
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
    have hs_ub : s ≤ 1 - c ^ 2 / 2 := by nlinarith only [hsc, sq_nonneg (1 - s)]
    have hsc_ub : s * c ≤ c := by nlinarith only [hs1, hc0]
    have htax_eq : edgeFaceTax l = A0 - (s + s * c) := by
      rw [ftc_edgeFaceTax_eq hl0, show 4 - l ^ 2 = 4 * (1 - s ^ 2) by dsimp [s]; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
    have hl2_eq : l ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; linarith
    have hquad : -(5 / 4 : ℝ) * c ^ 2 + (1 / 2) * c + 1 / 2 ≤ 11 / 20 := by nlinarith [sq_nonneg (c - 1 / 5)]
    have hA0_gt : (1299037 / 1000000 : ℝ) < A0 := by
      have h := A0_bounds.1; norm_num at h; exact h
    have hsplit : l ^ 2 / (4 * u) - 1 / u = (l ^ 2 - 4) / (4 * u) := by field_simp [hu0.ne']
    rw [htax_eq]; linarith only [hdiff_le, hl2_eq, hs_ub, hsc_ub, hquad, hA0_gt, hsplit]
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 →
      cross w1 w2 / 2 ≤ 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 ∧
      cross w1 w2 / 2 - (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2) ≤
        2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 - 199 / 1000 := by
    intro u hu0 hu1
    have hsos := ftc_twoEdge_schur_sos hu0 w1 w2
    rw [hsq1, hsq2, hsqx] at hsos
    have ht1 : l1 ^ 2 / (4 * u) - (1 / 2) * edgeFaceTax l1 ≤ 1 / u - 199 / 2000 :=
      hhtax_s hu0 hu1 (length_nonneg _) hl1
    have ht2 : l2 ^ 2 / (4 * u) - (1 / 2) * edgeFaceTax l2 ≤ 1 / u - 199 / 2000 :=
      hhtax_s hu0 hu1 (length_nonneg _) hl2
    have h1 : l1 ^ 2 / (4 * u) ≤ 1 / u := by
      have hsq : l1 ^ 2 ≤ 4 := by have h0 : 0 ≤ l1 := length_nonneg _; nlinarith only [h0, hl1]
      rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith only [hsq, hu0]
    have h2 : l2 ^ 2 / (4 * u) ≤ 1 / u := by
      have hsq : l2 ^ 2 ≤ 4 := by have h0 : 0 ≤ l2 := length_nonneg _; nlinarith only [h0, hl2]
      rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith only [hsq, hu0]
    have hsum_l : (l2 ^ 2 + l1 ^ 2) / (4 * u) = l1 ^ 2 / (4 * u) + l2 ^ 2 / (4 * u) := by ring
    have h2u : (2 : ℝ) / u = 1 / u + 1 / u := by ring
    have h199 : (199 : ℝ) / 1000 = 199 / 2000 + 199 / 2000 := by ring
    exact ⟨by linarith only [hsos, h1, h2, hsum_l, h2u], by linarith only [hsos, ht1, ht2, hsum_l, h2u, h199]⟩
  refine ⟨hx4, ?_, ?_⟩ <;> rw [← hcr_eq] <;> unfold twoEdgeFbar2
  · by_cases hx8 : x ^ 2 ≤ 8
    · rw [ite_eq_left hx8]; exact (hgen 1 one_pos le_rfl).1.trans_eq (by ring)
    · push Not at hx8; rw [ite_eq_right (not_le.mpr hx8)]
      by_cases hx4' : x < 4
      · set u := Real.sqrt ((16 - x ^ 2) / x ^ 2)
        have hx0 : 0 < x := by nlinarith [length_nonneg (vsub p2 p0)]
        have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos (by nlinarith) (sq_pos_of_pos hx0))
        have hu2 : u ^ 2 = (16 - x ^ 2) / x ^ 2 := Real.sq_sqrt (div_nonneg (by nlinarith) (sq_nonneg x))
        have hu1 : u ≤ 1 := by
          have : u ^ 2 ≤ 1 := by rw [hu2, div_le_one (sq_pos_of_pos hx0)]; linarith
          nlinarith
        have h := (hgen u hu0 hu1).1
        have hval : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 = x * Real.sqrt (16 - x ^ 2) / 4 := by
          have heq : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 = (x ^ 2 * u ^ 2) / (4 * u) := by
            field_simp [hu0.ne']; rw [hu2]; field_simp [hx0.ne']; ring
          rw [heq, show (x ^ 2 * u ^ 2) / (4 * u) = x * (x * u) / 4 by field_simp [hu0.ne']]
          have hxu : x * u = Real.sqrt (16 - x ^ 2) := by
            have h1 : x * u = Real.sqrt (x ^ 2) * Real.sqrt ((16 - x ^ 2) / x ^ 2) := by
              rw [Real.sqrt_sq hx0.le]
            rw [h1, ← Real.sqrt_mul (sq_nonneg x), mul_div_cancel₀ _ (sq_pos_of_pos hx0).ne']
          rw [hxu]
        rwa [hval] at h
      · have hx_eq4 : x = 4 := le_antisymm hx4 (not_lt.mp hx4')
        have h1e : l1 = 2 := by linarith [ftc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len]
        have h2e : l2 = 2 := by linarith [ftc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len]
        have hdot : dot w1 w2 = 4 := by
          have h : sqNorm (vadd w1 w2) = sqNorm w1 + sqNorm w2 + 2 * dot w1 w2 := by
            dsimp [sqNorm, dot, vadd]; ring
          rw [hsqx, hsq1, hsq2, hx_eq4, h1e, h2e] at h; linarith
        have hcr0 : cross w1 w2 ^ 2 = 0 := by
          have hid : cross w1 w2 ^ 2 + dot w1 w2 ^ 2 = sqNorm w1 * sqNorm w2 := by dsimp [cross, dot, sqNorm]; ring
          rw [hdot, hsq1, hsq2, h1e, h2e] at hid; linarith
        rw [sq_eq_zero_iff.mp hcr0, hx_eq4]; norm_num
  · by_cases hx8 : x ^ 2 ≤ 8
    · rw [ite_eq_left hx8]; exact (hgen 1 one_pos le_rfl).2.trans_eq (by ring)
    · push Not at hx8; rw [ite_eq_right (not_le.mpr hx8)]
      by_cases hx4' : x < 4
      · set u := Real.sqrt ((16 - x ^ 2) / x ^ 2)
        have hx0 : 0 < x := by nlinarith [length_nonneg (vsub p2 p0)]
        have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos (by nlinarith) (sq_pos_of_pos hx0))
        have hu2 : u ^ 2 = (16 - x ^ 2) / x ^ 2 := Real.sq_sqrt (div_nonneg (by nlinarith) (sq_nonneg x))
        have hu1 : u ≤ 1 := by
          have : u ^ 2 ≤ 1 := by rw [hu2, div_le_one (sq_pos_of_pos hx0)]; linarith
          nlinarith
        have h := (hgen u hu0 hu1).2
        have hval : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 = x * Real.sqrt (16 - x ^ 2) / 4 := by
          have heq : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 = (x ^ 2 * u ^ 2) / (4 * u) := by
            field_simp [hu0.ne']; rw [hu2]; field_simp [hx0.ne']; ring
          rw [heq, show (x ^ 2 * u ^ 2) / (4 * u) = x * (x * u) / 4 by field_simp [hu0.ne']]
          have hxu : x * u = Real.sqrt (16 - x ^ 2) := by
            have h1 : x * u = Real.sqrt (x ^ 2) * Real.sqrt ((16 - x ^ 2) / x ^ 2) := by
              rw [Real.sqrt_sq hx0.le]
            rw [h1, ← Real.sqrt_mul (sq_nonneg x), mul_div_cancel₀ _ (sq_pos_of_pos hx0).ne']
          rw [hxu]
        rwa [hval] at h
      · have hx_eq4 : x = 4 := le_antisymm hx4 (not_lt.mp hx4')
        have h1e : l1 = 2 := by linarith [ftc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len]
        have h2e : l2 = 2 := by linarith [ftc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len]
        have hdot : dot w1 w2 = 4 := by
          have h : sqNorm (vadd w1 w2) = sqNorm w1 + sqNorm w2 + 2 * dot w1 w2 := by
            dsimp [sqNorm, dot, vadd]; ring
          rw [hsqx, hsq1, hsq2, hx_eq4, h1e, h2e] at h; linarith
        have hcr0 : cross w1 w2 ^ 2 = 0 := by
          have hid : cross w1 w2 ^ 2 + dot w1 w2 ^ 2 = sqNorm w1 * sqNorm w2 := by dsimp [cross, dot, sqNorm]; ring
          rw [hdot, hsq1, hsq2, h1e, h2e] at hid; linarith
        rw [sq_eq_zero_iff.mp hcr0, hx_eq4, h1e, h2e, ftc_edgeFaceTax_eq (by norm_num)]
        norm_num; linarith [A0_bounds.1]

private lemma ftc_three_edge_chain_ss_tax_bound (p0 p1 p2 p3 : Point)
    (hl1 : length (vsub p1 p0) ≤ 2) (hl2 : length (vsub p2 p1) ≤ 2) (hl3 : length (vsub p3 p2) ≤ 2) :
    let l2 := length (vsub p2 p1)
    let x := length (vsub p3 p0)
    x ≤ 6 ∧
    (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 - edgeFaceTax l2 ≤
      threeEdgeFbar3 x - 9 / 50 := by
  intro l2 x
  set l1 := length (vsub p1 p0); set l3 := length (vsub p3 p2)
  set w1 : Point := vsub p2 p3; set w2 : Point := vsub p1 p2; set w3 : Point := vsub p0 p1
  have hw1_len : length w1 = l3 := by dsimp [l3, w1]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw2_len : length w2 = l2 := by dsimp [l2, w2]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw3_len : length w3 = l1 := by dsimp [l1, w3]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hx_eq : length (vadd (vadd w1 w2) w3) = x := by
    dsimp [w1, w2, w3, x]; unfold length; congr 1; dsimp [sqNorm, vadd, vsub]; ring
  have hx_le6 : x ≤ 6 := by
    rw [← hx_eq]
    linarith [ftc_triangle_le (vadd w1 w2) w3, ftc_triangle_le w1 w2, hw1_len, hw2_len, hw3_len]
  have hcr_eq : cross w1 w2 + cross w1 w3 + cross w2 w3 =
      cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 := by dsimp [w1, w2, w3, cross, vsub]; ring
  have hsq1 : sqNorm w1 = l3 ^ 2 := by rw [← hw1_len, length_sq]
  have hsq2 : sqNorm w2 = l2 ^ 2 := by rw [← hw2_len, length_sq]
  have hsq3 : sqNorm w3 = l1 ^ 2 := by rw [← hw3_len, length_sq]
  have hsqx : sqNorm (vadd (vadd w1 w2) w3) = x ^ 2 := by rw [← hx_eq, length_sq]
  have hsos3 : ∀ {u : ℝ}, 0 < u → u ^ 2 < 3 →
      (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 ≤
        (sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
          ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3) := by
    intro u hu0 hu3
    set x1 := w1.1; set y1 := w1.2; set x2 := w2.1; set y2 := w2.2; set x3 := w3.1; set y3 := w3.2
    set A1 := 2 * (1 + u ^ 2) * x1 - (1 - 3 * u ^ 2) * (x2 + x3) - u * (3 - u ^ 2) * (y2 + y3)
    set B1 := 2 * (1 + u ^ 2) * y1 - (1 - 3 * u ^ 2) * (y2 + y3) + u * (3 - u ^ 2) * (x2 + x3)
    set A2 := (1 + u ^ 2) * x2 + (u ^ 2 - 1) * x3 - 2 * u * y3
    set B2 := (1 + u ^ 2) * y2 + (u ^ 2 - 1) * y3 + 2 * u * x3
    have h3u : 0 < 3 - u ^ 2 := by linarith
    have hid : 8 * u * (3 - u ^ 2) * (1 + u ^ 2) *
        ((sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
          (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 -
          ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3)) =
        A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by
      dsimp only [sqNorm, cross, vadd, x1, y1, x2, y2, x3, y3, A1, B1, A2, B2]
      field_simp [hu0.ne', h3u.ne']; ring
    have hnn : 0 ≤ 8 * u * (3 - u ^ 2) * (1 + u ^ 2) *
        ((sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
          (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 -
          ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3)) := by
      rw [hid]; positivity
    linarith [nonneg_of_mul_nonneg_right hnn (by positivity : 0 < 8 * u * (3 - u ^ 2) * (1 + u ^ 2))]
  have hmid_tax : ∀ {u : ℝ}, 0 < u → u ≤ 1 / Real.sqrt 3 →
      l2 ^ 2 / (4 * u) - edgeFaceTax l2 ≤ 1 / u - 9 / 50 := by
    intro u hu0 hu
    have hu7 : u ≤ 7 / 12 := hu.trans (by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])
    have hl2_nn : 0 ≤ l2 := length_nonneg _
    have hdiff_le : (l2 ^ 2 - 4) / (4 * u) ≤ (3 / 7 : ℝ) * (l2 ^ 2 - 4) := by
      have hnum_np : l2 ^ 2 - 4 ≤ 0 := by nlinarith only [hl2_nn, hl2]
      have h1 : (1 : ℝ) / (4 * (7 / 12)) ≤ 1 / (4 * u) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonpos_left h1 hnum_np,
        show (l2 ^ 2 - 4) / (4 * u) = (l2 ^ 2 - 4) * (1 / (4 * u)) by ring,
        show (3 / 7 : ℝ) * (l2 ^ 2 - 4) = (l2 ^ 2 - 4) * (1 / (4 * (7 / 12))) by ring]
    set s := l2 / 2; set c := Real.sqrt (1 - s ^ 2)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hl2_nn]
    have hs1 : s ≤ 1 := by dsimp [s]; linarith only [hl2]
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
    have hs_ub : s ≤ 1 - c ^ 2 / 2 := by nlinarith only [hsc, sq_nonneg (1 - s)]
    have hsc_ub : s * c ≤ c := by nlinarith only [hs1, hc0]
    have htax_eq : edgeFaceTax l2 = A0 - (s + s * c) := by
      rw [ftc_edgeFaceTax_eq hl2_nn, show 4 - l2 ^ 2 = 4 * (1 - s ^ 2) by dsimp [s]; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
    have hl2_eq : l2 ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; linarith
    have hquad : -(31 / 14 : ℝ) * c ^ 2 + c + 1 ≤ 69 / 62 := by nlinarith [sq_nonneg (c - 7 / 31)]
    have hA0_gt : (69 / 62 : ℝ) + 9 / 50 < A0 := by linarith [A0_bounds.1]
    have hsplit : l2 ^ 2 / (4 * u) - 1 / u = (l2 ^ 2 - 4) / (4 * u) := by field_simp [hu0.ne']
    rw [htax_eq]; linarith
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 / Real.sqrt 3 →
      (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 - edgeFaceTax l2 ≤
        3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 - 9 / 50 := by
    intro u hu0 hu
    have hu3 : u ^ 2 < 3 := by
      have h1 : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) hu
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hsos := hsos3 hu0 hu3
    rw [hcr_eq, hsq1, hsq2, hsq3, hsqx] at hsos
    have ht2 := hmid_tax hu0 hu
    have hl1sq : l1 ^ 2 / (4 * u) ≤ 1 / u := by
      have hl10 : 0 ≤ l1 := length_nonneg _
      have hsq : l1 ^ 2 ≤ 4 := by nlinarith only [hl10, hl1]
      rw [div_le_div_iff₀ (by positivity) hu0]
      nlinarith only [hsq, hu0]
    have hl3sq : l3 ^ 2 / (4 * u) ≤ 1 / u := by
      have hl30 : 0 ≤ l3 := length_nonneg _
      have hsq : l3 ^ 2 ≤ 4 := by nlinarith only [hl30, hl3]
      rw [div_le_div_iff₀ (by positivity) hu0]
      nlinarith only [hsq, hu0]
    linarith only [hsos, ht2, hl1sq, hl3sq,
      show (l3 ^ 2 + l2 ^ 2 + l1 ^ 2) / (4 * u) = l1 ^ 2 / (4 * u) + l2 ^ 2 / (4 * u) + l3 ^ 2 / (4 * u) by ring,
      show 1 / u + 1 / u + 1 / u = 3 / u by ring]
  refine ⟨hx_le6, ?_⟩; unfold threeEdgeFbar3
  by_cases hx4 : x ≤ 4
  · rw [ite_eq_left hx4]
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h := hgen (1 / Real.sqrt 3) (by positivity) le_rfl
    have hb0 : 1 - 3 * (1 / Real.sqrt 3) ^ 2 = 0 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hb0, zero_div, zero_mul, sub_zero, show 3 / (1 / Real.sqrt 3) = 3 * Real.sqrt 3 by field_simp [hsq3.ne']] at h
    exact h
  · push Not at hx4; rw [ite_eq_right (not_le.mpr hx4)]
    by_cases hx6 : x < 6
    · set u := Real.sqrt ((6 - x) / (x + 2))
      have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      have hu2 : u ^ 2 = (6 - x) / (x + 2) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
      have hu_le : u ≤ 1 / Real.sqrt 3 := by
        have hsq : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
          rw [hu2, div_pow, one_pow, Real.sq_sqrt (by norm_num), div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        nlinarith [hu0, (by positivity : (0 : ℝ) < 1 / Real.sqrt 3)]
      have h := hgen u hu0 hu_le
      have hval : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 = threeEdgeCapF3 x := by
        unfold threeEdgeCapF3
        have h3u : 3 - u ^ 2 = 4 * x / (x + 2) := by rw [hu2]; field_simp [(by linarith : x + 2 ≠ 0)]; ring
        have h13u : 1 - 3 * u ^ 2 = (4 * x - 16) / (x + 2) := by rw [hu2]; field_simp [(by linarith : x + 2 ≠ 0)]; ring
        have hnum : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 =
            (x + 2) ^ 2 / (4 * u) * ((6 - x) / (x + 2)) := by
          rw [h3u, h13u]; field_simp [hu0.ne', (by linarith : x + 2 ≠ 0), (by linarith : x ≠ 0)]; ring
        rw [hnum, ← hu2, show (x + 2) ^ 2 / (4 * u) * u ^ 2 = (x + 2) ^ 2 * u / 4 by field_simp [hu0.ne']]
        congr 1; dsimp [u]
        rw [← Real.sqrt_sq (show 0 ≤ (x + 2) ^ 2 by exact sq_nonneg (x + 2)),
          ← Real.sqrt_mul (sq_nonneg _)]
        congr 1; field_simp [(by linarith only [hx4] : x + 2 ≠ 0)]
      rwa [hval] at h
    · have hx_eq6 : x = 6 := le_antisymm hx_le6 (not_lt.mp hx6)
      have htri1 := ftc_triangle_le (vadd w1 w2) w3
      have htri2 := ftc_triangle_le w1 w2
      have hl1_2 : l1 = 2 := by linarith only [htri1, htri2, hx_eq, hw1_len, hw2_len, hw3_len, hl1, hl2, hl3, hx_eq6]
      have hl2_2 : l2 = 2 := by linarith only [htri1, htri2, hx_eq, hw1_len, hw2_len, hw3_len, hl1, hl2, hl3, hx_eq6]
      have hl3_2 : l3 = 2 := by linarith only [htri1, htri2, hx_eq, hw1_len, hw2_len, hw3_len, hl1, hl2, hl3, hx_eq6]
      have hcr_z : cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 = 0 := by
        rw [← hcr_eq]
        have hd_le : ∀ a b : Point, length a = 2 → length b = 2 → dot a b ≤ 4 := fun a b ha hb => by
          have hid : sqNorm a * sqNorm b - dot a b ^ 2 = cross a b ^ 2 := by dsimp [sqNorm, dot, cross]; ring
          rw [← length_sq, ← length_sq, ha, hb] at hid
          nlinarith only [hid, sq_nonneg (cross a b)]
        have hsum : sqNorm (vadd (vadd w1 w2) w3) =
            sqNorm w1 + sqNorm w2 + sqNorm w3 + 2 * dot w1 w2 + 2 * dot w1 w3 + 2 * dot w2 w3 := by
          dsimp [sqNorm, dot, vadd]; ring
        rw [hsqx, hx_eq6, hsq1, hsq2, hsq3, hl1_2, hl2_2, hl3_2] at hsum
        have h12 := hd_le w1 w2 (hw1_len.trans hl3_2) (hw2_len.trans hl2_2)
        have h13 := hd_le w1 w3 (hw1_len.trans hl3_2) (hw3_len.trans hl1_2)
        have h23 := hd_le w2 w3 (hw2_len.trans hl2_2) (hw3_len.trans hl1_2)
        have hd12 : dot w1 w2 = 4 := by linarith only [hsum, h12, h13, h23]
        have hd13 : dot w1 w3 = 4 := by linarith only [hsum, h12, h13, h23]
        have hd23 : dot w2 w3 = 4 := by linarith only [hsum, h12, h13, h23]
        have hcr0 : ∀ a b : Point, sqNorm a = 4 → sqNorm b = 4 → dot a b = 4 → cross a b = 0 := fun a b ha hb hab => by
          have hid : cross a b ^ 2 + dot a b ^ 2 = sqNorm a * sqNorm b := by dsimp [cross, dot, sqNorm]; ring
          rw [ha, hb, hab] at hid
          exact sq_eq_zero_iff.mp (by linarith only [hid])
        have hc12 := hcr0 w1 w2 (by rw [hsq1, hl3_2]; norm_num) (by rw [hsq2, hl2_2]; norm_num) hd12
        have hc13 := hcr0 w1 w3 (by rw [hsq1, hl3_2]; norm_num) (by rw [hsq3, hl1_2]; norm_num) hd13
        have hc23 := hcr0 w2 w3 (by rw [hsq2, hl2_2]; norm_num) (by rw [hsq3, hl1_2]; norm_num) hd23
        linarith only [hc12, hc13, hc23]
      rw [hcr_z, zero_div, hl2_2, hx_eq6, show threeEdgeCapF3 6 = 0 by unfold threeEdgeCapF3; norm_num,
        ftc_edgeFaceTax_eq (by norm_num)]; norm_num; linarith only [A0_bounds.1]

private lemma ftc_threeEdgePsi_eq_six_of_ge_six {m : ℕ} (hm6 : 6 ≤ m) {d : ℝ} (hd2 : d ≤ 2) :
    threeEdgeZ m d = threeEdgeZ 6 d ∧ threeEdgePsi m d = threeEdgePsi 6 d := by
  have hα := ftc_ocKConsts_sound.2.2.2.1
  have hα_gt : (219 : ℝ) / 1000 < (ocAlphaLoK : ℝ) / ocK := by norm_num [ocAlphaLoK, ocK]
  have hm5 : (5 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m - 1 by omega)
  have htm : threeEdgeT m d ≤ 0 := by unfold threeEdgeT; nlinarith only [hd2, hα, hα_gt, hm5]
  have ht6 : threeEdgeT 6 d ≤ 0 := by unfold threeEdgeT; norm_num; nlinarith only [hd2, hα, hα_gt]
  have hP : threeEdgeP m d = threeEdgeP 6 d := by unfold threeEdgeP; rw [ite_eq_left htm, ite_eq_left ht6]
  have hZ : threeEdgeZ m d = threeEdgeZ 6 d := by unfold threeEdgeZ; rw [hP]
  exact ⟨hZ, by unfold threeEdgePsi; rw [hP, hZ]⟩

private lemma ftc_threeEdgeP_le_prod (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) :
    threeEdgeP m (chainPolarSpan D m a) ≤
      scaledNormRadius D (D.boundary.owner a) *
      scaledNormRadius D (D.boundary.owner (ownerStep D m a)) := by
  have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
  have h1 := scaledFootprintHalfAngle_mem D hT.1 a
  have h2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)
  rw [alphaMax_Q0_eq] at h1 h2
  rw [scaledNormRadius_eq_radialRho D hT.1 a, scaledNormRadius_eq_radialRho D hT.1 (ownerStep D m a)]
  unfold threeEdgeP; split_ifs with ht
  · have hM1 := lemma_B1_radial_band D hT.1 a
    have hM2 := lemma_B1_radial_band D hT.1 (ownerStep D m a)
    rw [scaledNormRadius_eq_radialRho D hT.1 a] at hM1
    rw [scaledNormRadius_eq_radialRho D hT.1 (ownerStep D m a)] at hM2
    nlinarith only [hM1.1, hM2.1, ftc_M0_nonneg]
  · push Not at ht
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h := open_chain_radial_product_ge (t0 := 2 * threeEdgeT m (chainPolarSpan D m a))
      upperRadius_pos hu27 h1.1 h1.2 h2.1 h2.2
      (by linarith only [ht])
      (by unfold threeEdgeT; linarith only [hub])
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

private lemma ftc_fused_chord_d_le (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (x : Fin D.B)
    (hch : VoronoiAdjacent D.center (D.boundary.owner x) (D.boundary.owner (ownerStep D 2 x))) :
    chainPolarSpan D 2 x ≤ 2 * Real.arcsin (1 / M0) := by
  have hC := ftc_ocKConsts_sound
  have hα_hi : Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK := hC.2.2.2.2.1
  have hB7 := seven_le_boundary D
  have hlen := (scaled_voronoiAdjacent_length_lt D hT.1 hch).le
  have hhid := chainPolarSpan_angle_identity D hT.1 x (r := 2) (by omega)
  set s1 := scaledNormRadius D (D.boundary.owner x)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D 2 x))
  set d := chainPolarSpan D 2 x
  have hM1 := lemma_B1_radial_band D hT.1 x
  have hM2 := lemma_B1_radial_band D hT.1 (ownerStep D 2 x)
  have hsq : sqDist (scaledCenter D (D.boundary.owner x)) (scaledCenter D (D.boundary.owner (ownerStep D 2 x))) /
      upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    have hs : sqDist (scaledCenter D (D.boundary.owner x)) (scaledCenter D (D.boundary.owner (ownerStep D 2 x))) =
        length (scaledCenter D (D.boundary.owner x)) ^ 2 +
        length (scaledCenter D (D.boundary.owner (ownerStep D 2 x))) ^ 2 -
        2 * dot (scaledCenter D (D.boundary.owner x)) (scaledCenter D (D.boundary.owner (ownerStep D 2 x))) := by
      rw [sqDist_eq, length_sq, length_sq]
    rw [hs, hhid.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
  have hlen_sq : sqDist (scaledCenter D (D.boundary.owner x)) (scaledCenter D (D.boundary.owner (ownerStep D 2 x))) /
      upperRadius ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]
    have hsq_eq : length (vsub (scaledCenter D (D.boundary.owner (ownerStep D 2 x)))
        (scaledCenter D (D.boundary.owner x))) ^ 2 =
        sqDist (scaledCenter D (D.boundary.owner x)) (scaledCenter D (D.boundary.owner (ownerStep D 2 x))) := by
      rw [length_sq, sqDist_eq]; dsimp [sqNorm, vsub, dot]; ring
    nlinarith [length_nonneg (vsub (scaledCenter D (D.boundary.owner (ownerStep D 2 x)))
      (scaledCenter D (D.boundary.owner x))), hlen, hsq_eq]
  have hsin2 : 2 * Real.sin (d / 2) ^ 2 = 1 - Real.cos d := by
    have := Real.cos_two_mul (d / 2)
    rw [show 2 * (d / 2) = d by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (d / 2)]
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by norm_num [ocMLoK, ocK]) hC.2.1
  have hd_nn : 0 ≤ d / 2 := by
    have h0 := Finset.sum_nonneg (s := Finset.univ) fun (t : Fin 2) _ =>
      ((lemma_B4_ccw_order D hT.1).2.2.1 (ownerStep D t.val x)).le
    have hsum : 0 ≤ d := h0
    linarith only [hsum]
  have hd_ub : d / 2 ≤ Real.pi / 2 := by
    have := chainPolarSpan_upper D hT.1 x 2 (by decide); rw [alphaMax_Q0_eq] at this; norm_num at this
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 x).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 x)).2
    rw [alphaMax_Q0_eq] at h1 h2
    have hα_lt : Real.arcsin upperRadius ≤ 1 / 4 := hα_hi.trans (by norm_num [ocAlphaHiK, ocK])
    linarith only [this, h1, h2, hα_lt, Real.pi_gt_three]
  have hsin_le : Real.sin (d / 2) ≤ 1 / M0 := by
    have hs_nn : 0 ≤ Real.sin (d / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hd_nn (by linarith [Real.pi_pos])
    have hss : M0 ^ 2 * Real.sin (d / 2) ^ 2 ≤ 1 := by
      have h1 : 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 ≤ 4 := by
        rw [show 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 = 2 * M0 ^ 2 * (1 - Real.cos d) by rw [← hsin2]; ring]
        have hP : M0 ^ 2 ≤ s1 * s2 := by nlinarith only [hM1.1, hM2.1, hM0_pos]
        have h1mc : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
        nlinarith only [hsq, hlen_sq, hP, h1mc, sq_nonneg (s1 - s2)]
      linarith
    rw [le_div_iff₀ hM0_pos]; nlinarith [hs_nn, hss]
  have := Real.arcsin_le_arcsin hsin_le
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hd_ub] at this; linarith

private lemma ftc_fusedP_le_of_pair (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {d : ℝ} {x y : Fin D.B}
    (hd_le : d ≤ 2 * Real.arcsin (1 / M0) + Real.arcsin upperRadius +
      scaledFootprintHalfAngle D (D.boundary.owner y)) :
    d ≤ (fusedMaxK : ℝ) / ocK ∧
    fusedP d ≤ scaledNormRadius D (D.boundary.owner x) * scaledNormRadius D (D.boundary.owner y) := by
  have hC := ftc_ocKConsts_sound
  have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
  have hβ_le : 2 * Real.arcsin (1 / M0) ≤ (ocBetaHiK : ℝ) / ocK := hC.2.2.2.2.2.1
  have hα_hi : Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK := hC.2.2.2.2.1
  have hty : 0 ≤ scaledFootprintHalfAngle D (D.boundary.owner y) ∧
      scaledFootprintHalfAngle D (D.boundary.owner y) ≤ Real.arcsin upperRadius := by
    have := scaledFootprintHalfAngle_mem D hT.1 y; rwa [alphaMax_Q0_eq] at this
  have hMx : M0 ≤ scaledNormRadius D (D.boundary.owner x) := (lemma_B1_radial_band D hT.1 x).1.le
  have hMy : M0 ≤ scaledNormRadius D (D.boundary.owner y) := (lemma_B1_radial_band D hT.1 y).1.le
  refine ⟨?_, ?_⟩
  · unfold fusedMaxK; push_cast
    rw [show ((ocBetaHiK : ℝ) + 2 * (ocAlphaHiK : ℝ)) / ocK =
      (ocBetaHiK : ℝ) / ocK + 2 * ((ocAlphaHiK : ℝ) / ocK) by ring]
    linarith only [hd_le, hβ_le, hα_hi, hty.2]
  · unfold fusedP; dsimp only
    set t := min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK)) ((ocAlphaLoK : ℝ) / ocK)
    split_ifs with ht
    · nlinarith only [hMx, hMy, ftc_M0_nonneg]
    · push Not at ht
      have ht_le_ty : t ≤ scaledFootprintHalfAngle D (D.boundary.owner y) :=
        (min_le_left _ _).trans (max_le hty.1 (by linarith only [hd_le, hβ_le, hα_hi]))
      have hrm := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
        ⟨ht.le, ht_le_ty.trans hty.2⟩ hty ht_le_ty
      rw [scaledNormRadius_eq_radialRho D hT.1 y]
      have hr_nn : 0 ≤ radialRho upperRadius t := by
        have hr0 := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
          ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht.le, ht_le_ty.trans hty.2⟩ ht.le
        rw [ftc_radialRho_zero] at hr0; exact ftc_M0_nonneg.trans hr0
      exact mul_le_mul hMx hrm hr_nn (ftc_M0_nonneg.trans hMx)

private lemma ftc_fusedP_le_prod_left (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (a : Fin D.B)
    (hchord : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D 2 a))) :
    chainPolarSpan D 3 a ≤ (fusedMaxK : ℝ) / ocK ∧
    fusedP (chainPolarSpan D 3 a) ≤
      scaledNormRadius D (D.boundary.owner a) *
      scaledNormRadius D (D.boundary.owner (ownerStep D 3 a)) := by
  have hsum : chainPolarSpan D 3 a = chainPolarSpan D 2 a + scaledPolarGap D (ownerStep D 2 a) := by
    unfold chainPolarSpan; rw [Fin.sum_univ_three, Fin.sum_univ_two]; rfl
  have hend : ownerStep D 3 a = D.boundary.next (ownerStep D 2 a) :=
    Function.iterate_succ_apply' D.boundary.next 2 a
  have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)).2; rw [alphaMax_Q0_eq] at h2
  have hg := (lemma_B3_scaled D hT.1 (ownerStep D 2 a)).2; rw [← hend] at hg
  exact ftc_fusedP_le_of_pair D hT (by linarith only [hsum, ftc_fused_chord_d_le D hT a hchord, hg, h2])

private lemma ftc_fusedP_le_prod_right (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (a : Fin D.B)
    (hchord : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D 1 a)) (D.boundary.owner (ownerStep D 3 a))) :
    chainPolarSpan D 3 a ≤ (fusedMaxK : ℝ) / ocK ∧
    fusedP (chainPolarSpan D 3 a) ≤
      scaledNormRadius D (D.boundary.owner a) *
      scaledNormRadius D (D.boundary.owner (ownerStep D 3 a)) := by
  have hsum : chainPolarSpan D 3 a = scaledPolarGap D a + chainPolarSpan D 2 (ownerStep D 1 a) := by
    unfold chainPolarSpan; rw [Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : ownerStep D 0 a = a := rfl
    have h01 : ownerStep D 0 (ownerStep D 1 a) = ownerStep D 1 a := rfl
    have h11 : ownerStep D 1 (ownerStep D 1 a) = ownerStep D 2 a := by rw [ownerStep_add]
    rw [h0, h01, h11]; ring
  have hch' : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D 1 a))
      (D.boundary.owner (ownerStep D 2 (ownerStep D 1 a))) := by
    rwa [ownerStep_add]
  have h1 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 1 a)).2; rw [alphaMax_Q0_eq] at h1
  have hg := (lemma_B3_scaled D hT.1 a).2
  change scaledPolarGap D a ≤ scaledFootprintHalfAngle D (D.boundary.owner a) +
      scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 1 a)) at hg
  have hc2 := ftc_fused_chord_d_le D hT (ownerStep D 1 a) hch'
  obtain ⟨hd, hp⟩ := ftc_fusedP_le_of_pair D hT (d := chainPolarSpan D 3 a) (x := ownerStep D 3 a) (y := a)
    (by linarith only [hsum, hc2, hg, h1])
  exact ⟨hd, hp.trans_eq (mul_comm _ _)⟩

/-! ## Section 3: Chain Wrappers, Cap Disjointness & Excision Extraction -/

private lemma ftc_twoEdgeFbar2_anti : AntitoneOn twoEdgeFbar2 (Set.Icc 0 4) := by
  intro x hx y hy hxy
  unfold twoEdgeFbar2
  by_cases hx8 : x ^ 2 ≤ 8
  · rw [ite_eq_left hx8]
    by_cases hy8 : y ^ 2 ≤ 8
    · rw [ite_eq_left hy8]
    · rw [ite_eq_right hy8]
      have hy0 : 0 ≤ y := hy.1
      have hsq : (y * Real.sqrt (16 - y ^ 2)) ^ 2 ≤ 8 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [hy.1, hy.2])]
        nlinarith [sq_nonneg (y ^ 2 - 8)]
      nlinarith [Real.sqrt_nonneg (16 - y ^ 2)]
  · have hy8 : ¬ y ^ 2 ≤ 8 := fun h => hx8 (by nlinarith [hx.1, hxy])
    rw [ite_eq_right hx8, ite_eq_right hy8]
    have hsq : (y * Real.sqrt (16 - y ^ 2)) ^ 2 ≤ (x * Real.sqrt (16 - x ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hy.1, hy.2]),
        Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
      have hx2 : 8 < x ^ 2 := not_le.mp hx8
      have hxy2 : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hxy]
      nlinarith [hx2, hxy2, hy.2]
    have hpx : 0 ≤ x * Real.sqrt (16 - x ^ 2) := mul_nonneg hx.1 (Real.sqrt_nonneg _)
    have hpy : 0 ≤ y * Real.sqrt (16 - y ^ 2) := mul_nonneg hy.1 (Real.sqrt_nonneg _)
    nlinarith only [hsq, hpx, hpy]

private lemma ftc_twoEdge_chain_psi_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {p : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) p)
    (hadj2 : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D m a)))
    (hshort : chainPolarSpan D m a ≤ Real.pi) :
    let d := chainPolarSpan D m a
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D p
    let p2 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    0 ≤ d ∧ d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4 ∧
    twoEdgePsi m d ≤ (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) ∧
    twoEdgePsi m d + 199 / 1000 ≤
      (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) +
      (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
        edgeFaceTax (length (vsub p2 p1) / upperRadius)) := by
  intro d p0 p1 p2
  have hu := upperRadius_pos
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_leM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  have hlen_div : ∀ a' b' : Point,
      length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
      length (vsub b' a') / upperRadius := fun a' b' => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; positivity)]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ a' b' : Point,
      cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
      cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
  have hl1 : length (vsub q1 q0) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  obtain ⟨hx4, h0tax, hhtax⟩ := ftc_two_edge_chain_area_bounds q0 q1 q2 hl1 hl2
  rw [hcr_div, hcr_div, hcr_div] at h0tax hhtax
  rw [hlen_div, hlen_div] at hhtax
  set x := length (vsub q2 q0)
  have hx_sq : x ^ 2 = sqDist p0 p2 / upperRadius ^ 2 := by
    dsimp [x]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hcr02 : cross p0 p2 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin d := by
    dsimp only [p0, p2, d]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hchord : sqDist p0 p2 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    have hsq : sqDist p0 p2 = length p0 ^ 2 + length p2 ^ 2 - 2 * dot p0 p2 := by
      rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p2 = length p0 * length p2 * Real.cos d from hid.2.2.1]
    dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hP_le : threeEdgeP m d ≤ s1 * s2 := ftc_threeEdgeP_le_prod D hT a hm1
  have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le hshort
  have h4z_le_x2 : 4 * threeEdgeZ m d ≤ x ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    nlinarith only [mul_le_mul_of_nonneg_right hP_le h1mc_nn, sq_nonneg (s1 - s2)]
  have hz_le4 : threeEdgeZ m d ≤ 4 := by
    nlinarith only [h4z_le_x2, hx4, length_nonneg (vsub q2 q0)]
  have hd_le2 : d ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hcos_le : Real.cos d ≤ Real.cos 2 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨hd_pos.le, hshort⟩ hgt.le
    have hcos2 : Real.cos 2 ≤ (ocFastCosHi (2 * ocK) : ℝ) / ocK := by
      have h := (ftc_fastTrig_sound (by decide : (0 : Int) ≤ 2 * ocK)).2.2
      have heq : ((2 * ocK : Int) : ℝ) / ocK = 2 := by push_cast; field_simp [ftc_ocK_pos.ne']
      rwa [heq] at h
    have hcos2_lt : (ocFastCosHi (2 * ocK) : ℝ) / ocK < -1 / 3 := by
      have hchk : 3 * ocFastCosHi (2 * ocK) < -ocK := by decide +kernel
      have h1 : ((3 * ocFastCosHi (2 * ocK) : Int) : ℝ) < ((-ocK : Int) : ℝ) := by exact_mod_cast hchk
      push_cast at h1; rw [div_lt_iff₀ ftc_ocK_pos]; linarith
    have hM2_le : (ocM2LoK : ℝ) / ocK ≤ threeEdgeP m d := by
      have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
      have hP_ge : M0 ^ 2 ≤ threeEdgeP m d := by
        unfold threeEdgeP; split_ifs with ht
        · exact le_rfl
        · push Not at ht
          have hT_le : threeEdgeT m d ≤ Real.arcsin upperRadius := by
            unfold threeEdgeT
            have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
            rw [← hm_sub] at hd_leM; linarith only [hd_leM]
          have hr := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
            ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht.le, hT_le⟩ ht.le
          rw [ftc_radialRho_zero] at hr; nlinarith only [hr, ftc_M0_nonneg]
      exact ftc_ocKConsts_sound.2.2.1.trans hP_ge
    have hM2_gt : (12 : ℝ) < (ocM2LoK : ℝ) / ocK := by norm_num [ocM2LoK, ocK]
    unfold threeEdgeZ at hz_le4; nlinarith only [hz_le4, hM2_le, hM2_gt, hcos_le, hcos2, hcos2_lt]
  have hz_nn : 0 ≤ threeEdgeZ m d := by
    unfold threeEdgeZ
    have hP_nn : 0 ≤ threeEdgeP m d := by unfold threeEdgeP; split_ifs <;> positivity
    positivity
  have h2sz_le_x : 2 * Real.sqrt (threeEdgeZ m d) ≤ x := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z_le_x2]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d), length_nonneg (vsub q2 q0)]
  have hf2_le := ftc_twoEdgeFbar2_anti ⟨by positivity, h2sz_le_x.trans hx4⟩ ⟨length_nonneg _, hx4⟩ h2sz_le_x
  have hsec_le : threeEdgeP m d * Real.sin d / 2 ≤ cross p0 p2 / (2 * upperRadius ^ 2) := by
    rw [hcr02]; linarith [mul_le_mul_of_nonneg_right hP_le hsin_nn]
  have hcr_re : (cross p0 p2 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 - cross p1 p2 / upperRadius ^ 2) / 2 =
      cross p0 p2 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) := by ring
  rw [hcr_re] at h0tax hhtax
  unfold twoEdgePsi
  exact ⟨hd_pos.le, le_min hd_leM hd_le2, hz_le4, by linarith, by linarith⟩

private lemma ftc_threeEdge_chain_dCap_lt_two (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {a : Fin D.B} {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    chainPolarSpan D m a < 2 := by
  have hu := upperRadius_pos
  have hM0_gt : (3586 / 1000 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hα_lt : Real.arcsin upperRadius < 22 / 100 :=
    ftc_ocKConsts_sound.2.2.2.2.1.trans_lt (by norm_num [ocAlphaHiK, ocK])
  set d := chainPolarSpan D m a
  have hd_le : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  have hd_lt4 : d < 4 := by
    have hmR : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
    nlinarith [Real.arcsin_nonneg.mpr hu.le]
  set p0 := scaledCenter D (D.boundary.owner a)
  set p1 := scaledCenter D u
  set p2 := scaledCenter D v
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
  have hx_lt6 : length (vsub p3 p0) / upperRadius < 6 := by
    have htri : length (vsub p3 p0) ≤ length (vsub p1 p0) + length (vsub p2 p1) + length (vsub p3 p2) := by
      have heq : vsub p3 p0 = vadd (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2) := by
        ext <;> dsimp [vsub, vadd] <;> ring
      rw [heq]; linarith [ftc_triangle_le (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2),
        ftc_triangle_le (vsub p1 p0) (vsub p2 p1)]
    rw [div_lt_iff₀ hu]
    linarith [scaled_voronoiAdjacent_length_lt D hT.1 hadj1,
      scaled_voronoiAdjacent_length_lt D hT.1 hadj2,
      scaled_voronoiAdjacent_length_lt D hT.1 hadj3]
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  by_contra hge; push Not at hge
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [ftc_ocKConsts_sound.2.2.2.2.2.2.2.2,
    (by norm_num [ocK] : (314 / 100 : ℝ) < (3141592 : ℝ) / ocK)]
  let ang : ℝ := min d (2 * Real.pi - d)
  have hang_ge2 : 2 ≤ ang := le_min hge (by linarith)
  have hang_le_pi : ang ≤ Real.pi := by
    by_cases h : d ≤ Real.pi
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hsin1_gt : (838 / 1000 : ℝ) < Real.sin 1 := by
    have h := (ftc_fastTrig_sound (by decide : (0 : Int) ≤ ocK)).1
    rw [show ((ocK : Int) : ℝ) / ocK = 1 by field_simp [ftc_ocK_pos.ne']] at h
    have hchk : 838 * ocK < 1000 * ocFastSinLo ocK := by decide +kernel
    have hR : (838 / 1000 : ℝ) < (ocFastSinLo ocK : ℝ) / ocK := by
      rw [div_lt_div_iff₀ (by norm_num) ftc_ocK_pos]; exact_mod_cast hchk
    exact lt_of_lt_of_le hR h
  have hsin_ge : (838 / 1000 : ℝ) < Real.sin (ang / 2) :=
    hsin1_gt.trans_le (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith) (by linarith))
  set r1 := scaledNormRadius D (D.boundary.owner a)
  set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hr1 : M0 < r1 := (lemma_B1_radial_band D hT.1 a).1
  have hr2 : M0 < r2 := (lemma_B1_radial_band D hT.1 (ownerStep D m a)).1
  have hsq : length (vsub p3 p0) ^ 2 / upperRadius ^ 2 =
      (r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos ang) := by
    have h1 : length (vsub p3 p0) ^ 2 = length p0 ^ 2 + length p3 ^ 2 - 2 * dot p0 p3 := by
      rw [length_sq, length_sq, length_sq]; dsimp [sqNorm, vsub, dot]; ring
    have hcos_eq : Real.cos ang = Real.cos d := by
      dsimp only [ang]
      by_cases h : d ≤ 2 * Real.pi - d
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h), Real.cos_two_pi_sub]
    rw [h1, hid.2.2.1, ← hcos_eq]; dsimp [r1, r2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hsin2 : 1 - Real.cos ang = 2 * Real.sin (ang / 2) ^ 2 := by
    have h := Real.cos_two_mul (ang / 2)
    rw [show 2 * (ang / 2) = ang by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (ang / 2)]
  have hlt36 : length (vsub p3 p0) ^ 2 / upperRadius ^ 2 < 36 := by
    have h0 : 0 ≤ length (vsub p3 p0) / upperRadius := div_nonneg (length_nonneg _) hu.le
    rw [show length (vsub p3 p0) ^ 2 / upperRadius ^ 2 = (length (vsub p3 p0) / upperRadius) ^ 2 by ring]
    nlinarith only [h0, hx_lt6]
  have h1mc_gt : 2 * (838 / 1000 : ℝ) ^ 2 < 1 - Real.cos ang := by
    rw [hsin2]; nlinarith only [hsin_ge]
  have hrP : M0 ^ 2 < r1 * r2 := by nlinarith only [hr1, hr2, hM0_gt]
  nlinarith only [hsq, hlt36, h1mc_gt, hrP, hM0_gt, sq_nonneg (r1 - r2)]

private lemma ftc_threeEdge_chain_psi_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    let d := chainPolarSpan D m a
    let m' := min m 6
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D u
    let p2 := scaledCenter D v
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    0 ≤ d ∧ d ≤ min (2 * (m' : ℝ) * Real.arcsin upperRadius) 2 ∧
    threeEdgeZ m' d ≤ 9 ∧
    threeEdgePsi m' d + 9 / 50 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
      edgeFaceTax (length (vsub p2 p1) / upperRadius) := by
  intro d m' p0 p1 p2 p3
  have hu := upperRadius_pos
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_lt2 : d < 2 := ftc_threeEdge_chain_dCap_lt_two D hT hm1 hm9 hmB hadj1 hadj2 hadj3
  have hd_leM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  have hd_leM' : d ≤ min (2 * (m' : ℝ) * Real.arcsin upperRadius) 2 := by
    refine le_min ?_ hd_lt2.le
    by_cases hm6 : m ≤ 6
    · simpa [m', min_eq_left hm6] using hd_leM
    · have hα_gt : (219 / 1000 : ℝ) < Real.arcsin upperRadius :=
        (by norm_num [ocAlphaLoK, ocK] : (219 / 1000 : ℝ) < (ocAlphaLoK : ℝ) / ocK).trans_le ftc_ocKConsts_sound.2.2.2.1
      rw [show m' = 6 by omega]; norm_num; linarith only [hd_lt2, hα_gt]
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  let q3 : Point := (p3.1 / upperRadius, p3.2 / upperRadius)
  have hlen_div : ∀ a' b' : Point,
      length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
      length (vsub b' a') / upperRadius := fun a' b' => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; positivity)]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ a' b' : Point,
      cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
      cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
  have hl1 : length (vsub q1 q0) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  have hl3 : length (vsub q3 q2) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj3).le
  obtain ⟨hx6, hss⟩ := ftc_three_edge_chain_ss_tax_bound q0 q1 q2 q3 hl1 hl2 hl3
  rw [hcr_div, hcr_div, hcr_div, hcr_div, hlen_div] at hss
  set x := length (vsub q3 q0)
  have hx_sq : x ^ 2 = sqDist p0 p3 / upperRadius ^ 2 := by
    dsimp [x]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hcr03 : cross p0 p3 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin d := by
    dsimp only [p0, p3, d]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hchord : sqDist p0 p3 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    have hsq : sqDist p0 p3 = length p0 ^ 2 + length p3 ^ 2 - 2 * dot p0 p3 := by
      rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p3 = length p0 * length p3 * Real.cos d from hid.2.2.1]
    dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hP_le : threeEdgeP m d ≤ s1 * s2 := ftc_threeEdgeP_le_prod D hT a hm1
  have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith [Real.pi_gt_three])
  have h4z_le_x2 : 4 * threeEdgeZ m d ≤ x ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    nlinarith only [mul_le_mul_of_nonneg_right hP_le h1mc_nn, sq_nonneg (s1 - s2)]
  have hz_le9 : threeEdgeZ m d ≤ 9 := by nlinarith only [h4z_le_x2, hx6, length_nonneg (vsub q3 q0)]
  have hz_nn : 0 ≤ threeEdgeZ m d := by
    unfold threeEdgeZ; have : 0 ≤ threeEdgeP m d := by unfold threeEdgeP; split_ifs <;> positivity
    positivity
  have h2sz_le_x : 2 * Real.sqrt (threeEdgeZ m d) ≤ x := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z_le_x2]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d), length_nonneg (vsub q3 q0)]
  have hf3_le := ftc_threeEdgeFbar3_anti ⟨by positivity, h2sz_le_x.trans hx6⟩ ⟨length_nonneg _, hx6⟩ h2sz_le_x
  have hsec_le : threeEdgeP m d * Real.sin d / 2 ≤ cross p0 p3 / (2 * upperRadius ^ 2) := by
    rw [hcr03]; linarith [mul_le_mul_of_nonneg_right hP_le hsin_nn]
  have hpsi_m : threeEdgePsi m d + 9 / 50 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
      edgeFaceTax (length (vsub p2 p1) / upperRadius) := by
    have hcr_eq : (cross p0 p3 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 -
        cross p1 p2 / upperRadius ^ 2 - cross p2 p3 / upperRadius ^ 2) / 2 =
        cross p0 p3 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
      ring
    rw [hcr_eq] at hss
    have hz_nn' : 0 ≤ threeEdgeZ m d := hz_nn
    have hiff : threeEdgeZ m d ≤ 4 ↔ 2 * Real.sqrt (threeEdgeZ m d) ≤ 4 := by
      constructor
      · intro h
        have : Real.sqrt (threeEdgeZ m d) ≤ 2 :=
          (Real.sqrt_le_sqrt h).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        linarith
      · intro h
        have hsr : Real.sqrt (threeEdgeZ m d) ≤ 2 := by linarith
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg (threeEdgeZ m d)]) hsr
        rw [Real.sq_sqrt hz_nn'] at this; linarith
    have hpsi_eq : threeEdgePsi m d = threeEdgeP m d * Real.sin d / 2 -
        threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) := by
      unfold threeEdgePsi threeEdgeFbar3; dsimp only
      by_cases hz4 : threeEdgeZ m d ≤ 4
      · rw [ite_eq_left hz4, ite_eq_left (hiff.mp hz4)]
      · rw [ite_eq_right hz4, ite_eq_right (mt hiff.mpr hz4)]
    rw [hpsi_eq]; linarith only [hss, hf3_le, hsec_le]
  by_cases hm6 : m ≤ 6
  · have hm_eq : m' = m := min_eq_left hm6
    have hZ_eq : threeEdgeZ m' d = threeEdgeZ m d := by rw [hm_eq]
    have hP_eq : threeEdgePsi m' d = threeEdgePsi m d := by rw [hm_eq]
    have hd_leM'' : d ≤ min (2 * (m' : ℝ) * Real.arcsin upperRadius) 2 := hd_leM'
    exact ⟨hd_pos.le, hd_leM'', by rw [hZ_eq]; exact hz_le9, by rw [hP_eq]; exact hpsi_m⟩
  · have hm_eq : m' = 6 := min_eq_right (by omega)
    obtain ⟨hZeq, hPeq⟩ := ftc_threeEdgePsi_eq_six_of_ge_six (by omega : 6 ≤ m) hd_lt2.le
    have hZ_eq : threeEdgeZ m' d = threeEdgeZ m d := by rw [hm_eq, hZeq]
    have hP_eq : threeEdgePsi m' d = threeEdgePsi m d := by rw [hm_eq, hPeq]
    exact ⟨hd_pos.le, hd_leM', by rw [hZ_eq]; exact hz_le9, by rw [hP_eq]; exact hpsi_m⟩

private lemma ftc_sos3 (w1 w2 w3 : Point) {u : ℝ} (hu0 : 0 < u) (hu3 : u ^ 2 < 3) :
    (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 ≤
      (sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
        ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3) := by
  set x1 := w1.1; set y1 := w1.2; set x2 := w2.1; set y2 := w2.2; set x3 := w3.1; set y3 := w3.2
  set A1 := 2 * (1 + u ^ 2) * x1 - (1 - 3 * u ^ 2) * (x2 + x3) - u * (3 - u ^ 2) * (y2 + y3)
  set B1 := 2 * (1 + u ^ 2) * y1 - (1 - 3 * u ^ 2) * (y2 + y3) + u * (3 - u ^ 2) * (x2 + x3)
  set A2 := (1 + u ^ 2) * x2 + (u ^ 2 - 1) * x3 - 2 * u * y3
  set B2 := (1 + u ^ 2) * y2 + (u ^ 2 - 1) * y3 + 2 * u * x3
  have h3u : 0 < 3 - u ^ 2 := by linarith
  have hid : 8 * u * (3 - u ^ 2) * (1 + u ^ 2) *
      ((sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
        (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 -
        ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3)) =
      A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by
    dsimp only [sqNorm, cross, vadd, x1, y1, x2, y2, x3, y3, A1, B1, A2, B2]
    field_simp [hu0.ne', h3u.ne']; ring
  have hnn : 0 ≤ 8 * u * (3 - u ^ 2) * (1 + u ^ 2) *
      ((sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
        (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 -
        ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3)) := by
    rw [hid]; positivity
  linarith [nonneg_of_mul_nonneg_right hnn (by positivity : 0 < 8 * u * (3 - u ^ 2) * (1 + u ^ 2))]

private lemma ftc_hhtax {u l : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / Real.sqrt 3) (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    l ^ 2 / (4 * u) - (1 / 2) * edgeFaceTax l ≤ 1 / u - 7 / 60 := by
  have hu7 : u ≤ 7 / 12 := hu.trans (by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])
  have hdiff_le : (l ^ 2 - 4) / (4 * u) ≤ (3 / 7 : ℝ) * (l ^ 2 - 4) := by
    have hnum_np : l ^ 2 - 4 ≤ 0 := by nlinarith only [hl0, hl2]
    have h1 : (1 : ℝ) / (4 * (7 / 12)) ≤ 1 / (4 * u) := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonpos_left h1 hnum_np,
      show (l ^ 2 - 4) / (4 * u) = (l ^ 2 - 4) * (1 / (4 * u)) by ring,
      show (3 / 7 : ℝ) * (l ^ 2 - 4) = (l ^ 2 - 4) * (1 / (4 * (7 / 12))) by ring]
  set s := l / 2; set c := Real.sqrt (1 - s ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hl0]
  have hs1 : s ≤ 1 := by dsimp [s]; linarith only [hl2]
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hs_ub : s ≤ 1 - c ^ 2 / 2 := by nlinarith only [hsc, sq_nonneg (1 - s)]
  have hsc_ub : s * c ≤ c := by nlinarith only [hs1, hc0]
  have htax_eq : edgeFaceTax l = A0 - (s + s * c) := by
    rw [ftc_edgeFaceTax_eq hl0, show 4 - l ^ 2 = 4 * (1 - s ^ 2) by dsimp [s]; ring,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
  have hl2_eq : l ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; linarith
  have hquad : -(55 / 28 : ℝ) * c ^ 2 + c / 2 ≤ 7 / 220 := by nlinarith [sq_nonneg (c - 7 / 55)]
  have hA0_gt : (1299037 / 1000000 : ℝ) < A0 := by have h := A0_bounds.1; norm_num at h; exact h
  have hsplit : l ^ 2 / (4 * u) - 1 / u = (l ^ 2 - 4) / (4 * u) := by field_simp [hu0.ne']
  rw [htax_eq]; linarith only [hdiff_le, hl2_eq, hs_ub, hsc_ub, hquad, hA0_gt, hsplit]

private lemma ftc_threeEdge_chain_area_tax_7_20 (p0 p1 p2 p3 : Point)
    (hl1 : length (vsub p1 p0) ≤ 2) (hl2 : length (vsub p2 p1) ≤ 2) (hl3 : length (vsub p3 p2) ≤ 2) :
    let l1 := length (vsub p1 p0); let l2 := length (vsub p2 p1); let l3 := length (vsub p3 p2)
    let x := length (vsub p3 p0)
    x ≤ 6 ∧
    (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 -
      (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2 + edgeFaceTax l3) ≤
      threeEdgeFbar3 x - 7 / 20 := by
  intro l1 l2 l3 x
  set w1 : Point := vsub p2 p3; set w2 : Point := vsub p1 p2; set w3 : Point := vsub p0 p1
  have hw1_len : length w1 = l3 := by dsimp [l3, w1]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw2_len : length w2 = l2 := by dsimp [l2, w2]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw3_len : length w3 = l1 := by dsimp [l1, w3]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hx_eq : length (vadd (vadd w1 w2) w3) = x := by
    dsimp [w1, w2, w3, x]; unfold length; congr 1; dsimp [sqNorm, vadd, vsub]; ring
  have hx_le6 : x ≤ 6 := by
    rw [← hx_eq]; linarith [ftc_triangle_le (vadd w1 w2) w3, ftc_triangle_le w1 w2, hw1_len, hw2_len, hw3_len]
  have hcr_eq : cross w1 w2 + cross w1 w3 + cross w2 w3 =
      cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 := by dsimp [w1, w2, w3, cross, vsub]; ring
  have hsq1 : sqNorm w1 = l3 ^ 2 := by rw [← hw1_len, length_sq]
  have hsq2 : sqNorm w2 = l2 ^ 2 := by rw [← hw2_len, length_sq]
  have hsq3 : sqNorm w3 = l1 ^ 2 := by rw [← hw3_len, length_sq]
  have hsqx : sqNorm (vadd (vadd w1 w2) w3) = x ^ 2 := by rw [← hx_eq, length_sq]
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 / Real.sqrt 3 →
      (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 -
        (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2 + edgeFaceTax l3) ≤
        3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 - 7 / 20 := by
    intro u hu0 hu
    have hu3 : u ^ 2 < 3 := by
      have h1 : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) hu
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hsos := ftc_sos3 w1 w2 w3 hu0 hu3
    rw [hcr_eq, hsq1, hsq2, hsq3, hsqx] at hsos
    have h1 := ftc_hhtax hu0 hu (length_nonneg _) hl1
    have h2 := ftc_hhtax hu0 hu (length_nonneg _) hl2
    have h3 := ftc_hhtax hu0 hu (length_nonneg _) hl3
    linarith only [hsos, h1, h2, h3,
      show (l3 ^ 2 + l2 ^ 2 + l1 ^ 2) / (4 * u) = l1 ^ 2 / (4 * u) + l2 ^ 2 / (4 * u) + l3 ^ 2 / (4 * u) by ring,
      show 1 / u + 1 / u + 1 / u = 3 / u by ring]
  refine ⟨hx_le6, ?_⟩; unfold threeEdgeFbar3
  by_cases hx4 : x ≤ 4
  · rw [ite_eq_left hx4]
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h := hgen (1 / Real.sqrt 3) (by positivity) le_rfl
    have hb0 : 1 - 3 * (1 / Real.sqrt 3) ^ 2 = 0 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    rwa [hb0, zero_div, zero_mul, sub_zero, show 3 / (1 / Real.sqrt 3) = 3 * Real.sqrt 3 by field_simp [hsq3.ne']] at h
  · push Not at hx4; rw [ite_eq_right (not_le.mpr hx4)]
    by_cases hx6 : x < 6
    · set u := Real.sqrt ((6 - x) / (x + 2))
      have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      have hu2 : u ^ 2 = (6 - x) / (x + 2) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
      have hu_le : u ≤ 1 / Real.sqrt 3 := by
        have hsq : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
          rw [hu2, div_pow, one_pow, Real.sq_sqrt (by norm_num), div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        nlinarith [hu0, (by positivity : (0 : ℝ) < 1 / Real.sqrt 3)]
      have h := hgen u hu0 hu_le
      have hval : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 = threeEdgeCapF3 x := by
        unfold threeEdgeCapF3
        have h3u : 3 - u ^ 2 = 4 * x / (x + 2) := by rw [hu2]; field_simp [(by linarith : x + 2 ≠ 0)]; ring
        have h13u : 1 - 3 * u ^ 2 = (4 * x - 16) / (x + 2) := by rw [hu2]; field_simp [(by linarith : x + 2 ≠ 0)]; ring
        have hnum : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 =
            (x + 2) ^ 2 / (4 * u) * ((6 - x) / (x + 2)) := by
          rw [h3u, h13u]; field_simp [hu0.ne', (by linarith : x + 2 ≠ 0), (by linarith : x ≠ 0)]; ring
        rw [hnum, ← hu2, show (x + 2) ^ 2 / (4 * u) * u ^ 2 = (x + 2) ^ 2 * u / 4 by field_simp [hu0.ne']]
        congr 1; dsimp [u]
        rw [← Real.sqrt_sq (sq_nonneg (x + 2)), ← Real.sqrt_mul (sq_nonneg _)]
        congr 1; field_simp [(by linarith only [hx4] : x + 2 ≠ 0)]
      rwa [hval] at h
    · have hx_eq6 : x = 6 := le_antisymm hx_le6 (not_lt.mp hx6)
      have htri1 := ftc_triangle_le (vadd w1 w2) w3
      have htri2 := ftc_triangle_le w1 w2
      have hl1_2 : l1 = 2 := by linarith only [htri1, htri2, hx_eq, hw1_len, hw2_len, hw3_len, hl1, hl2, hl3, hx_eq6]
      have hl2_2 : l2 = 2 := by linarith only [htri1, htri2, hx_eq, hw1_len, hw2_len, hw3_len, hl1, hl2, hl3, hx_eq6]
      have hl3_2 : l3 = 2 := by linarith only [htri1, htri2, hx_eq, hw1_len, hw2_len, hw3_len, hl1, hl2, hl3, hx_eq6]
      have hcr_z : cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 = 0 := by
        rw [← hcr_eq]
        have hd_le : ∀ a b : Point, length a = 2 → length b = 2 → dot a b ≤ 4 := fun a b ha hb => by
          have hid : sqNorm a * sqNorm b - dot a b ^ 2 = cross a b ^ 2 := by dsimp [sqNorm, dot, cross]; ring
          rw [← length_sq, ← length_sq, ha, hb] at hid; nlinarith only [hid, sq_nonneg (cross a b)]
        have hsum : sqNorm (vadd (vadd w1 w2) w3) =
            sqNorm w1 + sqNorm w2 + sqNorm w3 + 2 * dot w1 w2 + 2 * dot w1 w3 + 2 * dot w2 w3 := by
          dsimp [sqNorm, dot, vadd]; ring
        rw [hsqx, hx_eq6, hsq1, hsq2, hsq3, hl1_2, hl2_2, hl3_2] at hsum
        have h12 := hd_le w1 w2 (hw1_len.trans hl3_2) (hw2_len.trans hl2_2)
        have h13 := hd_le w1 w3 (hw1_len.trans hl3_2) (hw3_len.trans hl1_2)
        have h23 := hd_le w2 w3 (hw2_len.trans hl2_2) (hw3_len.trans hl1_2)
        have hcr0 : ∀ a b : Point, sqNorm a = 4 → sqNorm b = 4 → dot a b = 4 → cross a b = 0 := fun a b ha hb hab => by
          have hid : cross a b ^ 2 + dot a b ^ 2 = sqNorm a * sqNorm b := by dsimp [cross, dot, sqNorm]; ring
          rw [ha, hb, hab] at hid; exact sq_eq_zero_iff.mp (by linarith only [hid])
        linarith only [hcr0 w1 w2 (by rw [hsq1, hl3_2]; norm_num) (by rw [hsq2, hl2_2]; norm_num) (by linarith only [hsum, h12, h13, h23]),
          hcr0 w1 w3 (by rw [hsq1, hl3_2]; norm_num) (by rw [hsq3, hl1_2]; norm_num) (by linarith only [hsum, h12, h13, h23]),
          hcr0 w2 w3 (by rw [hsq2, hl2_2]; norm_num) (by rw [hsq3, hl1_2]; norm_num) (by linarith only [hsum, h12, h13, h23])]
      have hf3_6 : threeEdgeCapF3 6 = 0 := by
        unfold threeEdgeCapF3
        rw [show ((6 : ℝ) + 2) ^ 3 * (6 - 6) = 0 by ring, Real.sqrt_zero, zero_div]
      have htax_2 : edgeFaceTax 2 = A0 - 1 := by
        rw [ftc_edgeFaceTax_eq (by norm_num : (0 : ℝ) ≤ 2)]
        have h0 : (4 : ℝ) - 2 ^ 2 = 0 := by norm_num
        rw [h0, Real.sqrt_zero]; ring
      rw [hcr_z, zero_div, hl1_2, hl2_2, hl3_2, hx_eq6, hf3_6, htax_2]
      have h3 : (5 : ℝ) < 3 * Real.sqrt 3 := by
        have hsq : (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 3]
      have hA5 : (5 : ℝ) / 4 < A0 := by change (5 : ℝ) / 4 < 3 * Real.sqrt 3 / 4; linarith only [h3]
      linarith only [hA5]

private lemma ftc_disjoint_of_bdry_not_in (D : RadialStrictVoronoiCover 30 radius)
    (S1 S2 : Finset D.Face) (hnotUniv : S1 ≠ Finset.univ)
    (h1 : ∀ e ∈ directedBoundaryOf D S1, ∀ f ∈ S1, e ∈ directedEdges (positiveTriangle f) → f ∉ S2)
    (h2 : ∀ e ∈ directedBoundaryOf D S2, ∀ f ∈ S2, e ∈ directedEdges (positiveTriangle f) → f ∉ S1) :
    Disjoint S1 S2 := by
  rw [Finset.disjoint_left]
  intro f0 hf1 hf2
  let T : Finset D.Face := S1 ∩ S2
  have hTne : T.Nonempty := ⟨f0, Finset.mem_inter.mpr ⟨hf1, hf2⟩⟩
  have hTprop : T ≠ Finset.univ := fun h => hnotUniv (Finset.eq_univ_of_forall fun f =>
    (Finset.mem_inter.mp (h.symm ▸ Finset.mem_univ f)).1)
  have hd_sub := directedBoundaryOf_not_subset_outer_of_proper D hTne hTprop
  -- In fact `directedBoundaryOf D T = ∅`, contradicting `hd_sub`.
  have hempty : directedBoundaryOf D T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨hmem, hnoRev⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hfT, hfdir⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨hfS1, hfS2⟩ := Finset.mem_inter.mp hfT
    by_cases hrev1 : ∃ f' ∈ S1, e.swap ∈ directedEdges (positiveTriangle f')
    · obtain ⟨f', hf'S1, hf'dir⟩ := hrev1
      have hf'notS2 : f' ∉ S2 := fun hf'S2 => hnoRev (Finset.mem_biUnion.mpr ⟨f', Finset.mem_inter.mpr ⟨hf'S1, hf'S2⟩, hf'dir⟩)
      have he2 : e ∈ directedBoundaryOf D S2 := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨f, hfS2, hfdir⟩, fun hr => by
          obtain ⟨g, hgS2, hgdir⟩ := Finset.mem_biUnion.mp hr
          exact hf'notS2 ((directed_edge_unique D.normalizedCover f' g e.swap hf'dir hgdir) ▸ hgS2)⟩
      exact h2 e he2 f hfS2 hfdir hfS1
    · have he1 : e ∈ directedBoundaryOf D S1 := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨f, hfS1, hfdir⟩, fun hr => by
          obtain ⟨g, hgS1, hgdir⟩ := Finset.mem_biUnion.mp hr
          exact hrev1 ⟨g, hgS1, hgdir⟩⟩
      exact h1 e he1 f hfS1 hfdir hfS2
  rw [hempty] at hd_sub; exact hd_sub (Finset.empty_subset _)

private lemma ftc_cap_faces_ne_univ (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (S : Finset D.Face)
    (hnoDeep : ∀ f ∈ S, ∀ z ∈ DeepSites D, z ∉ f.val) : S ≠ Finset.univ := by
  intro hU
  have hd_pos : 0 < (DeepSites D).card := by
    rw [DeepSites_card]; exact lt_of_lt_of_le Nat.zero_lt_one (deep_nonempty D (hT.1.trans upperRadius_lt_quarter))
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hd_pos
  have hzInt := DeepSites_subset_interior D hz
  have hnb := (mem_interiorSites_iff D z).mp hzInt
  obtain ⟨nbr, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle
    D.normalizedCover hnb (k := (neighbors D.center z).card) rfl
  have hpos : 0 < (neighbors D.center z).card := lt_of_lt_of_le (by decide) (interior_degree_ge_four D hzInt)
  have hf : z ∈ (F ⟨0, hpos⟩).val.val := by
    rw [(hcyc ⟨0, hpos⟩).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hnb (nbr ⟨0, hpos⟩)).complete_faces, (hcyc ⟨0, hpos⟩).1]; simp
  exact hnoDeep (F ⟨0, hpos⟩).val (by rw [hU]; exact Finset.mem_univ _) z hz hf

private lemma ftc_two_boundary_edge_card_le (D : RadialStrictVoronoiCover 30 radius)
    (remE : Finset (Fin D.B)) (f : D.Face) :
    (remE.filter (fun j => boundaryEdgeFace D j = f)).card ≤ 2 := by
  have hsub : remE.filter (fun j => boundaryEdgeFace D j = f) ⊆
      Finset.univ.filter (fun j : Fin D.B => boundaryEdgeFace D j = f) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hle : (Finset.univ.filter (fun j : Fin D.B => boundaryEdgeFace D j = f)).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨a, ha', b, hb', c, hc', hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (show 2 < (Finset.univ.filter (fun j => boundaryEdgeFace D j = f)).card by omega)
    have ha : boundaryEdgeFace D a = f := (Finset.mem_filter.mp ha').2
    have hb : boundaryEdgeFace D b = f := (Finset.mem_filter.mp hb').2
    have hc : boundaryEdgeFace D c = f := (Finset.mem_filter.mp hc').2
    have hf3 : f.val.card = 3 := f.card
    have hmem : ∀ k : Fin D.B, boundaryEdgeFace D k = f →
        D.boundary.owner k ∈ f.val ∧ D.boundary.owner (D.boundary.next k) ∈ f.val := fun k hk =>
      ⟨hk ▸ boundaryEdgeFace_mem_left D k, hk ▸ boundaryEdgeFace_mem_right D k⟩
    have h7 := seven_le_boundary D
    have hsubO : ({D.boundary.owner a, D.boundary.owner b, D.boundary.owner c} : Finset (Fin D.m)) ⊆ f.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hmem a ha).1
      · exact (hmem b hb).1
      · exact (hmem c hc).1
    have hf_eq : f.val = {D.boundary.owner a, D.boundary.owner b, D.boundary.owner c} := by
      symm; apply Finset.eq_of_subset_of_card_le hsubO
      rw [hf3, Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hab, D.owner_injective.ne hac]),
        Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hbc]), Finset.card_singleton]
    have hnext_in : ∀ k : Fin D.B, boundaryEdgeFace D k = f →
        D.boundary.next k = a ∨ D.boundary.next k = b ∨ D.boundary.next k = c := fun k hk => by
      have hn := (hmem k hk).2; rw [hf_eq] at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with h | h | h
      · exact Or.inl (D.owner_injective h)
      · exact Or.inr (Or.inl (D.owner_injective h))
      · exact Or.inr (Or.inr (D.owner_injective h))
    have hsh : ∀ x y : Fin D.B, D.boundary.next x = y → D.boundary.next y = x → False := fun x y hxy hyx => by
      have h2 : ownerStep D 2 x = x := by
        change D.boundary.next (D.boundary.next x) = x; rw [hxy, hyx]
      rw [ownerStep_eq_boundaryShift] at h2
      have h0 : (0 : ℕ) = 2 := (boundaryShift_eq_iff D x (by omega) (by omega)).mp
        ((boundaryShift_zero D x).trans h2.symm)
      omega
    have h3cyc : ∀ x y z : Fin D.B,
        D.boundary.next x = y → D.boundary.next y = z → D.boundary.next z = x → False := fun x y z h1 h2 h3 => by
      have hst : ownerStep D 3 x = x := by
        change D.boundary.next (D.boundary.next (D.boundary.next x)) = x; rw [h1, h2, h3]
      rw [ownerStep_eq_boundaryShift] at hst
      have h0 : (0 : ℕ) = 3 := (boundaryShift_eq_iff D x (by omega) (by omega)).mp
        ((boundaryShift_zero D x).trans hst.symm)
      omega
    have hna := hnext_in a ha; have hnb := hnext_in b hb; have hnc := hnext_in c hc
    have hself : ∀ x : Fin D.B, D.boundary.next x ≠ x := fun x h => by
      have h1 : ownerStep D 1 x = x := h
      rw [ownerStep_eq_boundaryShift] at h1
      have h0 : (0 : ℕ) = 1 := (boundaryShift_eq_iff D x (by omega) (by omega)).mp
        ((boundaryShift_zero D x).trans h1.symm)
      omega
    rcases hna with h | h | h
    · exact hself a h
    · rcases hnb with hb' | hb' | hb'
      · exact hsh a b h hb'
      · exact hself b hb'
      · rcases hnc with hc' | hc' | hc'
        · exact h3cyc a b c h hb' hc'
        · exact hsh b c hb' hc'
        · exact hself c hc'
    · rcases hnc with hc' | hc' | hc'
      · exact hsh a c h hc'
      · rcases hnb with hb' | hb' | hb'
        · exact h3cyc a c b h hc' hb'
        · exact hself b hb'
        · exact hsh c b hc' hb'
      · exact hself c hc'
  exact (Finset.card_le_card hsub).trans hle

private lemma ftc_tau_faces_le (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (Fout : Finset D.Face) (remE : Finset (Fin D.B)) (tauMode : Nat)
    (hrem_sub : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Fout)
    (hrem_inj : 2 ≤ tauMode → Set.InjOn (boundaryEdgeFace D) (remE : Set (Fin D.B)))
    (taxFaces : Finset D.Face) (taxOf : D.Face → ℝ)
    (htax_sub : taxFaces ⊆ Fout)
    (_htax_nn : ∀ f ∈ taxFaces, 0 ≤ taxOf f)
    (htax_ub : ∀ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2 + taxOf f ≤ A0)
    (htax_disj : tauMode ≠ 0 → Disjoint taxFaces (remE.image (boundaryEdgeFace D))) :
    let tau : ℝ := if tauMode = 0 then 0 else if tauMode = 1 then 1 / 2 else 1
    (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      tau * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      (∑ f ∈ taxFaces, taxOf f) ≤ (Fout.card : ℝ) * A0 := by
  intro tau
  let Brem : Finset D.Face := remE.image (boundaryEdgeFace D)
  have hBrem_sub : Brem ⊆ Fout := by
    intro f hf; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf; exact hrem_sub j hj
  have hA0_sub_nn : ∀ f : D.Face, 0 ≤ A0 - scaledFaceArea D f / upperRadius ^ 2 :=
    fun f => sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
  by_cases hm0 : tauMode = 0
  · subst hm0; simp only [tau, ↓reduceIte, zero_mul, add_zero]
    have hsplit : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) =
        (∑ f ∈ Fout \ taxFaces, scaledFaceArea D f / upperRadius ^ 2) +
        (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset htax_sub]
    rw [hsplit]
    have h1 : ∑ f ∈ Fout \ taxFaces, scaledFaceArea D f / upperRadius ^ 2 ≤ ((Fout \ taxFaces).card : ℝ) * A0 := by
      calc _ ≤ ∑ _f ∈ Fout \ taxFaces, A0 := Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) + (∑ f ∈ taxFaces, taxOf f) ≤
        (taxFaces.card : ℝ) * A0 := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _f ∈ taxFaces, A0 := Finset.sum_le_sum htax_ub
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Fout \ taxFaces).card : ℝ) + (taxFaces.card : ℝ) = (Fout.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card htax_sub
    have hcA : ((Fout \ taxFaces).card : ℝ) * A0 + (taxFaces.card : ℝ) * A0 = (Fout.card : ℝ) * A0 := by
      rw [← add_mul, hc]
    linarith only [h1, h2, hcA]
  · have hdisjTB := htax_disj hm0
    have hrest_sub : Brem ∪ taxFaces ⊆ Fout := Finset.union_subset hBrem_sub htax_sub
    have hsplit : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) =
        (∑ f ∈ Fout \ (Brem ∪ taxFaces), scaledFaceArea D f / upperRadius ^ 2) +
        (∑ f ∈ Brem, scaledFaceArea D f / upperRadius ^ 2) +
        (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) := by
      have hdisj' : Disjoint Brem taxFaces := hdisjTB.symm
      rw [add_assoc, ← Finset.sum_union hdisj', ← Finset.sum_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset hrest_sub]
    have h1 : ∑ f ∈ Fout \ (Brem ∪ taxFaces), scaledFaceArea D f / upperRadius ^ 2 ≤
        ((Fout \ (Brem ∪ taxFaces)).card : ℝ) * A0 := by
      calc _ ≤ ∑ _f ∈ Fout \ (Brem ∪ taxFaces), A0 :=
              Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) + (∑ f ∈ taxFaces, taxOf f) ≤
        (taxFaces.card : ℝ) * A0 := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _f ∈ taxFaces, A0 := Finset.sum_le_sum htax_ub
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ f ∈ Brem, scaledFaceArea D f / upperRadius ^ 2) +
        tau * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) ≤
        (Brem.card : ℝ) * A0 := by
      have hfib : (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) =
          ∑ f ∈ Brem, ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) *
            (A0 - scaledFaceArea D f / upperRadius ^ 2) := by
        have hmap : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Brem := fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩
        rw [← Finset.sum_fiberwise_of_maps_to (s := remE) (t := Brem) (g := boundaryEdgeFace D) hmap]
        refine Finset.sum_congr rfl fun f _ => ?_
        calc ∑ j ∈ remE.filter (fun j => boundaryEdgeFace D j = f),
                (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)
            = ∑ _j ∈ remE.filter (fun j => boundaryEdgeFace D j = f),
                (A0 - scaledFaceArea D f / upperRadius ^ 2) :=
                Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hfib, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ _f ∈ Brem, A0 := by
              refine Finset.sum_le_sum fun f _ => ?_
              have hle1 : tau * ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) ≤ 1 := by
                by_cases hm1 : tauMode = 1
                · have ht : tau = 1 / 2 := by simp [tau, hm1]
                  have hc2 : ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) ≤ 2 := by
                    exact_mod_cast ftc_two_boundary_edge_card_le D remE f
                  rw [ht]; linarith
                · have ht : tau = 1 := by simp [tau, hm0, hm1]
                  rw [ht, one_mul]
                  have hcard1 : (remE.filter (fun j => boundaryEdgeFace D j = f)).card ≤ 1 :=
                    Finset.card_le_one.mpr fun j1 hj1 j2 hj2 =>
                      hrem_inj (by omega) (Finset.mem_filter.mp hj1).1 (Finset.mem_filter.mp hj2).1
                        ((Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp hj2).2.symm)
                  exact_mod_cast hcard1
              have hmul := mul_le_mul_of_nonneg_right hle1 (hA0_sub_nn f)
              linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Fout \ (Brem ∪ taxFaces)).card : ℝ) + (Brem.card : ℝ) + (taxFaces.card : ℝ) =
        (Fout.card : ℝ) := by
      have h := Finset.card_sdiff_add_card_eq_card hrest_sub
      rw [Finset.card_union_of_disjoint hdisjTB.symm] at h
      have hR : ((Fout \ (Brem ∪ taxFaces)).card : ℝ) + ((Brem.card : ℝ) + (taxFaces.card : ℝ)) =
          (Fout.card : ℝ) := by exact_mod_cast h
      linarith only [hR]
    have hcA : ((Fout \ (Brem ∪ taxFaces)).card : ℝ) * A0 + (Brem.card : ℝ) * A0 + (taxFaces.card : ℝ) * A0 =
        (Fout.card : ℝ) * A0 := by rw [← add_mul, ← add_mul, hc]
    rw [hsplit]; linarith only [h1, h2, h3, hcA]

/-! #### Exact Cap Extractions: Single Ear, Quad Cap, Attached Leaf, Double Pocket -/

private structure FtcEarCap (D : RadialStrictVoronoiCover 30 radius) where
  kEar : Fin D.B
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  d : ℝ
  v : ℝ
  hEar : isSingleEar D kEar
  hArc_eq : arc = {boundaryPrev D kEar, kEar}
  hArc_card : arc.card = 2
  hFaces_eq : faces = {boundaryEdgeFace D kEar}
  hFaces_card : faces.card = 1
  hFaces_bEF : ∀ j ∈ arc, boundaryEdgeFace D j = boundaryEdgeFace D kEar
  hNoDeep : ∀ f ∈ faces, ∀ z ∈ DeepSites D, z ∉ f.val
  hDisjArc : ∀ j ∈ arc, j ∈ oooBoundaryEdges D
  hd0 : 0 ≤ d
  hdHi : d ≤ 2 * Real.arcsin (1 / M0)
  hSumA : ∑ j ∈ arc, scaledPolarGap D j = d
  hAreaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 = v
  hPsi0 : earCapFn 0 d ≤ v
  hBack : ∃ fB : D.Face, fB ∉ faces ∧ (∀ j : Fin D.B, boundaryEdgeFace D j ≠ fB) ∧
    D.boundary.owner (boundaryPrev D kEar) ∈ fB.val ∧
    D.boundary.owner (D.boundary.next kEar) ∈ fB.val ∧
    scaledFaceArea D fB / upperRadius ^ 2 + (earCapFn 1 d - earCapFn 0 d) ≤ A0

private lemma ftc_ear_cap_extract (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {k : Fin D.B} (hk : isSingleEar D k) :
    ∃ C : FtcEarCap D, C.kEar = k := by
  have hB7 := seven_le_boundary D
  have hprev_ne : boundaryPrev D k ≠ k := by
    intro h
    have h1 : ownerStep D 1 (boundaryPrev D k) = boundaryPrev D k := by
      change D.boundary.next (boundaryPrev D k) = boundaryPrev D k; rw [boundaryNext_prev, h]
    rw [ownerStep_eq_boundaryShift] at h1
    have h0 : (0 : ℕ) = 1 := (boundaryShift_eq_iff D (boundaryPrev D k) (by omega) (by omega)).mp
      ((boundaryShift_zero D _).trans h1.symm)
    omega
  let a := boundaryPrev D k
  let fE := boundaryEdgeFace D k
  have hfE_val : fE.val = {D.boundary.owner a, D.boundary.owner k, D.boundary.owner (D.boundary.next k)} :=
    rawOOOEars_face_val D hk.1
  have hbef_prev : boundaryEdgeFace D a = fE :=
    (boundaryEdgeFace_unique D a (by rw [hfE_val]; simp) (by rw [hfE_val]; simp [a, boundaryNext_prev])).symm
  have hstep2 : ownerStep D 2 a = D.boundary.next k := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← ownerStep_add]; change D.boundary.next (D.boundary.next a) = _
    rw [boundaryNext_prev]
  have hlen : a ≠ D.boundary.next k := by
    intro h
    have h2 : ownerStep D 2 a = a := by rw [hstep2, h]
    rw [ownerStep_eq_boundaryShift] at h2
    have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp ((boundaryShift_zero D a).trans h2.symm)
    omega
  have hadj_chord : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (D.boundary.next k)) :=
    adjacent_of_face D fE (D.owner_injective.ne hlen) (by rw [hfE_val]; simp) (by rw [hfE_val]; simp)
  set d := chainPolarSpan D 2 a
  have hsumA : ∑ j ∈ ({a, k} : Finset (Fin D.B)), scaledPolarGap D j = d := by
    rw [Finset.sum_pair hprev_ne]
    dsimp only [d]; unfold chainPolarSpan; rw [Fin.sum_univ_two]
    change scaledPolarGap D a + scaledPolarGap D k =
      scaledPolarGap D (ownerStep D 0 a) + scaledPolarGap D (ownerStep D 1 a)
    have h0 : ownerStep D 0 a = a := rfl
    have h1 : ownerStep D 1 a = k := boundaryNext_prev D k
    rw [h0, h1]
  have hsumS : ∑ j ∈ ({a, k} : Finset (Fin D.B)), scaledSectorArea D j =
      (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner k)) +
       cross (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (D.boundary.next k)))) / 2 := by
    rw [Finset.sum_pair hprev_ne, scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross, boundaryNext_prev]; ring
  have hdir_fE : (D.boundary.owner a, D.boundary.owner k) ∈ directedEdges (positiveTriangle fE) := by
    have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
      D.boundary D.normalizedCover D.rho_half a fE
      (by rw [hfE_val]; simp) (by rw [hfE_val]; change D.boundary.owner (D.boundary.next (boundaryPrev D k)) ∈ _; rw [boundaryNext_prev]; simp)
    rwa [show D.boundary.next a = k from boundaryNext_prev D k] at h
  have hfE_area : scaledFaceArea D fE =
      orient (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) / 2 := by
    have hTvalid := positiveTriangle_valid D.normalizedCover fE
    have hTverts : ({(positiveTriangle fE).a, (positiveTriangle fE).b, (positiveTriangle fE).c} : Finset (Fin D.m)) =
        {D.boundary.owner a, D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
      rw [← hfE_val]; exact positiveTriangle_vertices fE
    set T := positiveTriangle fE
    have hsum : scaledFaceArea D fE = orient (scaledCenter D T.a) (scaledCenter D T.b) (scaledCenter D T.c) / 2 := by
      unfold scaledFaceArea
      have h1 : (T.a, T.b) ≠ (T.b, T.c) := fun h => hTvalid.1.1 (congrArg Prod.fst h)
      have h2 : (T.a, T.b) ≠ (T.c, T.a) := fun h => hTvalid.2.2.1 (congrArg Prod.fst h).symm
      have h3 : (T.b, T.c) ≠ (T.c, T.a) := fun h => hTvalid.2.1.1 (congrArg Prod.fst h)
      change (∑ e ∈ ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _),
        cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 = _
      rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    have hcyc : ∀ p q r : Point, orient p q r = orient q r p := fun p q r => by dsimp [orient, cross, vsub]; ring
    change (D.boundary.owner a, D.boundary.owner k) ∈ ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _) at hdir_fE
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir_fE
    rcases hdir_fE with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hC : T.c = D.boundary.owner (D.boundary.next k) := by
        have hm : T.c ∈ ({D.boundary.owner a, D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
          rw [← hTverts]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hTvalid.2.2.1 (h.trans hA)).elim
        · exact (hTvalid.2.1.1 (hB.symm.trans h.symm)).elim
        · exact h
      rw [hsum, ← hA, ← hB, hC]
    · have hC : T.a = D.boundary.owner (D.boundary.next k) := by
        have hm : T.a ∈ ({D.boundary.owner a, D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
          rw [← hTverts]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hTvalid.1.1 (h.trans hA)).elim
        · exact (hTvalid.2.2.1 (hB.symm.trans h.symm)).elim
        · exact h
      rw [hsum, hcyc, ← hA, ← hB, hC]
    · have hC : T.b = D.boundary.owner (D.boundary.next k) := by
        have hm : T.b ∈ ({D.boundary.owner a, D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
          rw [← hTverts]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hTvalid.2.1.1 (h.trans hA)).elim
        · exact (hTvalid.1.1 (hB.symm.trans h.symm)).elim
        · exact h
      rw [hsum, hcyc, hcyc, ← hA, ← hB, hC]
  set v := ((∑ j ∈ ({a, k} : Finset (Fin D.B)), scaledSectorArea D j) - scaledFaceArea D fE) / upperRadius ^ 2
  have hv_eq : v = cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) /
      (2 * upperRadius ^ 2) := by
    dsimp only [v]; rw [hsumS, hfE_area]; dsimp [orient, cross, vsub]; ring
  have hd_hi : d ≤ 2 * Real.arcsin (1 / M0) := by
    simpa only [d, hstep2] using ftc_fused_chord_d_le D hT a (by simpa only [hstep2] using hadj_chord)
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
  have hpsi0 : earCapFn 0 d ≤ v := by
    rw [hv_eq]; unfold earCapFn; simp only [zero_ne_one, false_and, ↓reduceIte, add_zero]
    have hid := chainPolarSpan_angle_identity D hT.1 a (r := 2) (by omega)
    rw [hstep2] at hid
    rw [hid.2.2.2.1]
    have hM1 := lemma_B1_radial_band D hT.1 a
    have hM2 := lemma_B1_radial_band D hT.1 (D.boundary.next k)
    have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0
      (hd_hi.trans (ftc_ocKConsts_sound.2.2.2.2.2.1.trans (by norm_num [ocBetaHiK, ocK]; linarith [Real.pi_gt_three])))
    have hP : M0 ^ 2 ≤ scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner (D.boundary.next k)) := by
      nlinarith only [hM1.1, hM2.1, ftc_M0_nonneg]
    have heq : length (scaledCenter D (D.boundary.owner a)) *
        length (scaledCenter D (D.boundary.owner (D.boundary.next k))) * Real.sin d / (2 * upperRadius ^ 2) =
        (scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner (D.boundary.next k))) *
        Real.sin d / 2 := by dsimp [scaledNormRadius]; field_simp [upperRadius_pos.ne']
    rw [heq]; linarith [mul_le_mul_of_nonneg_right hP hsin_nn]
  obtain ⟨fB, hfB_ne, hfa, hfnb⟩ := exists_raw_ear_backFace D hk.1
  have hnot_bEF : ∀ j : Fin D.B, boundaryEdgeFace D j ≠ fB := by
    intro j hj
    have h1 := hj ▸ boundaryEdgeFace_mem_left D j
    have h2 := hj ▸ boundaryEdgeFace_mem_right D j
    have h3 : fB.val.card = 3 := fB.card
    obtain ⟨w, hw_ne1, hw_ne2, hfB_eq⟩ : ∃ w : Fin D.m, w ≠ D.boundary.owner a ∧
        w ≠ D.boundary.owner (D.boundary.next k) ∧
        fB.val = {D.boundary.owner a, D.boundary.owner (D.boundary.next k), w} := by
      have hcard : (fB.val \ {D.boundary.owner a, D.boundary.owner (D.boundary.next k)}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                                            rcases hx with rfl | rfl <;> assumption),
          h3, Finset.card_pair (D.owner_injective.ne hlen)]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      have hwm : w ∈ fB.val \ {D.boundary.owner a, D.boundary.owner (D.boundary.next k)} := by rw [hw]; simp
      have ⟨hwf, hwn⟩ := Finset.mem_sdiff.mp hwm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
      refine ⟨w, hwn.1, hwn.2, ?_⟩
      apply (Finset.eq_of_subset_of_card_le _ (by rw [h3,
        Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hlen, Ne.symm hwn.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hwn.2]), Finset.card_singleton])).symm
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hw_notB : w ∉ BoundarySites D := by
      intro hwB; obtain ⟨r, hr⟩ := (mem_BoundarySites_iff D w).mp hwB
      rw [hfB_eq, ← hr] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hja : j = a ∨ j = D.boundary.next k ∨ j = r := by
        rcases h1 with h | h | h
        · exact Or.inl (D.owner_injective h)
        · exact Or.inr (Or.inl (D.owner_injective h))
        · exact Or.inr (Or.inr (D.owner_injective h))
      have hjn : D.boundary.next j = a ∨ D.boundary.next j = D.boundary.next k ∨ D.boundary.next j = r := by
        rcases h2 with h | h | h
        · exact Or.inl (D.owner_injective h)
        · exact Or.inr (Or.inl (D.owner_injective h))
        · exact Or.inr (Or.inr (D.owner_injective h))
      have hne_rk : r ≠ k := fun h => hfB_ne (boundaryEdgeFace_unique D k
        (by rw [hfB_eq, ← hr, h]; simp) (by rw [hfB_eq, ← hr, h]; simp))
      have hne_j : j ≠ D.boundary.next j := fun h => by
        have h1 : ownerStep D 1 j = j := h.symm
        rw [ownerStep_eq_boundaryShift] at h1
        have h0 : (0 : ℕ) = 1 := (boundaryShift_eq_iff D j (by omega) (by omega)).mp
          ((boundaryShift_zero D j).trans h1.symm)
        omega
      have hno2 : D.boundary.next a ≠ D.boundary.next k := by
        rw [boundaryNext_prev]; intro h
        have h1 : ownerStep D 1 k = k := h.symm
        rw [ownerStep_eq_boundaryShift] at h1
        have h0 : (0 : ℕ) = 1 := (boundaryShift_eq_iff D k (by omega) (by omega)).mp
          ((boundaryShift_zero D k).trans h1.symm)
        omega
      have hno3 : D.boundary.next (D.boundary.next k) ≠ a := fun h => by
        have hst : ownerStep D 3 a = a := by
          change D.boundary.next (D.boundary.next (D.boundary.next a)) = a
          rw [boundaryNext_prev]; exact h
        rw [ownerStep_eq_boundaryShift] at hst
        have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp ((boundaryShift_zero D a).trans hst.symm); omega
      rcases hja with rfl | rfl | rfl
      · rcases hjn with h | h | h
        · exact hne_j h.symm
        · exact hno2 h
        · exact hne_rk (by rw [← h, boundaryNext_prev])
      · rcases hjn with h | h | h
        · exact hno3 h
        · exact hne_j h.symm
        · exact hk.2 (Or.inl ⟨hk.1, by rw [hj, hfB_eq]; simp [a]⟩)
      · rcases hjn with h | h | h
        · have hpp : boundaryPrev D (boundaryPrev D k) = j := by
            apply D.boundary.next_injective; rw [boundaryNext_prev, h]
          exact hk.2 (Or.inr ⟨hk.1, by rw [hpp, hj, hfB_eq]; simp [a]⟩)
        · exact hne_rk (D.boundary.next_injective h)
        · exact hne_j h.symm
    rw [hfB_eq] at h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have ho1 : D.boundary.owner j = D.boundary.owner a ∨ D.boundary.owner j = D.boundary.owner (D.boundary.next k) := by
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hw_notB (h ▸ D.boundary.owner_boundary j)).elim
    have ho2 : D.boundary.owner (D.boundary.next j) = D.boundary.owner a ∨
        D.boundary.owner (D.boundary.next j) = D.boundary.owner (D.boundary.next k) := by
      rcases h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hw_notB (h ▸ D.boundary.owner_boundary _)).elim
    have hj_ne := D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j
    rcases ho1 with h1' | h1' <;> rcases ho2 with h2' | h2'
    · exact hj_ne (h1'.trans h2'.symm)
    · have hj_eq : j = a := D.owner_injective h1'
      have hn_eq : D.boundary.next a = D.boundary.next k := hj_eq ▸ D.owner_injective h2'
      rw [boundaryNext_prev] at hn_eq
      have hst : ownerStep D 1 k = k := hn_eq.symm
      rw [ownerStep_eq_boundaryShift] at hst
      have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp ((boundaryShift_zero D k).trans hst.symm); omega
    · have hj_eq : j = D.boundary.next k := D.owner_injective h1'
      have hn_eq : D.boundary.next (D.boundary.next k) = a := hj_eq ▸ D.owner_injective h2'
      have hst : ownerStep D 3 a = a := by
        change D.boundary.next (D.boundary.next (D.boundary.next a)) = a
        rw [boundaryNext_prev]; exact hn_eq
      rw [ownerStep_eq_boundaryShift] at hst
      have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp ((boundaryShift_zero D a).trans hst.symm); omega
    · exact hj_ne (h1'.trans h2'.symm)
  have hback_ub : scaledFaceArea D fB / upperRadius ^ 2 + (earCapFn 1 d - earCapFn 0 d) ≤ A0 := by
    unfold earCapFn; simp only [zero_ne_one, false_and, ↓reduceIte, add_zero, true_and]
    split_ifs with hz3
    · have hid := chainPolarSpan_angle_identity D hT.1 a (r := 2) (by omega); rw [hstep2] at hid
      have hsq : sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) /
          upperRadius ^ 2 ≥ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := by
        set s1 := scaledNormRadius D (D.boundary.owner a)
        set s2 := scaledNormRadius D (D.boundary.owner (D.boundary.next k))
        have hM1 := lemma_B1_radial_band D hT.1 a
        have hM2 := lemma_B1_radial_band D hT.1 (D.boundary.next k)
        have hs : sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) /
            upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
          have h1 : sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) =
              length (scaledCenter D (D.boundary.owner a)) ^ 2 +
              length (scaledCenter D (D.boundary.owner (D.boundary.next k))) ^ 2 -
              2 * dot (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
            rw [sqDist_eq, length_sq, length_sq]
          rw [h1, hid.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
        have hsin2 : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
          have := Real.cos_two_mul (d / 2); rw [show 2 * (d / 2) = d by ring] at this
          nlinarith [Real.sin_sq_add_cos_sq (d / 2)]
        have hP : M0 ^ 2 ≤ s1 * s2 := by nlinarith only [hM1.1, hM2.1, ftc_M0_nonneg]
        rw [hs, hsin2]; nlinarith only [hP, sq_nonneg (s1 - s2), sq_nonneg (Real.sin (d / 2))]
      have hsq_le4 : sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) /
          upperRadius ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]
        have h := (scaled_voronoiAdjacent_length_lt D hT.1 hadj_chord).le
        have h1 : length (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
            (scaledCenter D (D.boundary.owner a))) ^ 2 =
            sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
          rw [length_sq, sqDist_eq]; dsimp [sqNorm, vsub, dot]; ring
        nlinarith [length_nonneg (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
          (scaledCenter D (D.boundary.owner a))), h, h1]
      have hfB_cap : scaledFaceArea D fB / upperRadius ^ 2 ≤
          DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn (sqDist (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) / upperRadius ^ 2) :=
        scaledFaceArea_div_U_sq_le_capFn D hT.1 fB (D.owner_injective.ne hlen) hfa hfnb
      have hz_le : min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) ≤
          sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) /
            upperRadius ^ 2 := (min_le_right _ _).trans hsq
      have hanti : DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn (sqDist (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) / upperRadius ^ 2) ≤
          DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)) := by
        have hz_lo : 3 ≤ min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) := le_min (by norm_num) hz3
        rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq, DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]
        set z1 := min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)
        set z2 := sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) /
          upperRadius ^ 2
        have hsr1 : Real.sqrt z1 ≤ Real.sqrt z2 := Real.sqrt_le_sqrt hz_le
        have h1 : 0 ≤ 4 * z1 - z1 ^ 2 := by nlinarith [hz_lo, min_le_left 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)]
        have h2 : 0 ≤ 4 * z2 - z2 ^ 2 := by nlinarith [hz_lo, hz_le, hsq_le4]
        have hsq_g : (Real.sqrt z2 / 2 + Real.sqrt (4 * z2 - z2 ^ 2) / 4) ≤
            (Real.sqrt z1 / 2 + Real.sqrt (4 * z1 - z1 ^ 2) / 4) := by
          have hd : ∀ t : ℝ, 3 ≤ t → t < 4 →
              HasDerivAt (fun x : ℝ => Real.sqrt x / 2 + Real.sqrt (4 * x - x ^ 2) / 4)
                (1 / (4 * Real.sqrt t) + (2 - t) / (4 * Real.sqrt (4 * t - t ^ 2))) t := fun t ht3 ht4 => by
            have ht0 : 0 < t := by linarith
            have hp0 : 0 < 4 * t - t ^ 2 := by nlinarith
            have h1' := (Real.hasDerivAt_sqrt ht0.ne').div_const 2
            have h2' := ((Real.hasDerivAt_sqrt hp0.ne').comp t
              (((hasDerivAt_const t (4 : ℝ)).mul (hasDerivAt_id t)).sub (hasDerivAt_pow 2 t))).div_const 4
            exact (h1'.add h2').congr_deriv (by ring)
          have hneg : ∀ t : ℝ, 3 ≤ t → t < 4 →
              1 / (4 * Real.sqrt t) + (2 - t) / (4 * Real.sqrt (4 * t - t ^ 2)) ≤ 0 := fun t ht3 ht4 => by
            have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
            have hsp : 0 < Real.sqrt (4 * t - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
            have hcmp : Real.sqrt (4 * t - t ^ 2) ≤ (t - 2) * Real.sqrt t := by
              have hsq' : (Real.sqrt (4 * t - t ^ 2)) ^ 2 ≤ ((t - 2) * Real.sqrt t) ^ 2 := by
                rw [Real.sq_sqrt (by nlinarith : 0 ≤ 4 * t - t ^ 2), mul_pow, Real.sq_sqrt (by linarith : 0 ≤ t)]
                nlinarith [ht3, ht4]
              nlinarith only [hsq', hsp, mul_nonneg (by linarith : 0 ≤ t - 2) hst.le]
            have hne1 : 4 * Real.sqrt t ≠ 0 := by positivity
            have hne2 : 4 * Real.sqrt (4 * t - t ^ 2) ≠ 0 := by positivity
            rw [div_add_div _ _ hne1 hne2, div_nonpos_iff]
            right; exact ⟨by nlinarith [hst, hsp, hcmp], by positivity⟩
          by_cases heq : z1 = z2
          · rw [heq]
          · have hanti' : AntitoneOn (fun x : ℝ => Real.sqrt x / 2 + Real.sqrt (4 * x - x ^ 2) / 4) (Set.Icc 3 4) :=
              antitoneOn_of_deriv_nonpos (convex_Icc 3 4)
                (by fun_prop)
                (fun t ht => by
                  rw [interior_Icc] at ht
                  exact (hd t ht.1.le ht.2).differentiableAt.differentiableWithinAt)
                (fun t ht => by
                  rw [interior_Icc] at ht; rw [(hd t ht.1.le ht.2).deriv]; exact hneg t ht.1.le ht.2)
            exact hanti' ⟨hz_lo, min_le_left _ _⟩ ⟨hz_lo.trans hz_le, hsq_le4⟩ hz_le
        linarith
      linarith
    · simp; exact (scaledFaceArea_div_U_sq_lt_A0 D hT.1 fB).le
  refine ⟨⟨k, {a, k}, {fE}, d, v, hk, rfl, Finset.card_pair hprev_ne, rfl, Finset.card_singleton _,
    fun j hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl; exact hbef_prev; rfl,
    fun f hf z hz => by
      rw [Finset.mem_singleton.mp hf, hfE_val]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hz,
    fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hbf : boundaryEdgeFace D j = fE := by rcases hj with rfl | rfl; exact hbef_prev; rfl
      have hval : (boundaryEdgeFace D j).val = fE.val := congrArg Subtype.val hbf
      have hap := (boundaryEdgeApex_spec D j).1
      rw [hval, hfE_val] at hap
      simp only [Finset.mem_insert, Finset.mem_singleton] at hap
      rcases hap with h | h | h <;> exact (show boundaryEdgeApex D j ∈ BoundarySites D by
        rw [h]; exact D.boundary.owner_boundary _),
    hd0, hd_hi, hsumA, by simp [v], hpsi0,
    ⟨fB, by simp only [Finset.mem_singleton]; exact hfB_ne, hnot_bEF, hfa, hfnb, hback_ub⟩⟩, rfl⟩

private structure FtcQuadCap (D : RadialStrictVoronoiCover 30 radius) where
  qStart : Fin D.B
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  d : ℝ
  v : ℝ
  hArc_eq : arc = (Finset.univ : Finset (Fin 3)).image (fun j => ownerStep D j.val qStart)
  hArc_card : arc.card = 3
  hFaces_card : faces.card = 2
  hFaces_B : ∀ f ∈ faces, f.val ⊆ BoundarySites D
  hNoDeep : ∀ f ∈ faces, ∀ z ∈ DeepSites D, z ∉ f.val
  hArc_ooo : ∀ j ∈ arc, j ∈ oooBoundaryEdges D
  hd0 : 0 ≤ d
  hdHi : d ≤ 2 * Real.arcsin (1 / M0)
  hSumA : ∑ j ∈ arc, scaledPolarGap D j = d
  hAreaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 = v
  hPsi0 : earCapFn 0 d ≤ v

private lemma ftc_quad_cap_extract (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hq : 1 ≤ quadCapCount D) :
    Nonempty (FtcQuadCap D) := by
  have hB7 := seven_le_boundary D
  obtain ⟨kQ, hkQ⟩ := Finset.card_pos.mp (by unfold quadCapCount at hq; omega : 0 < (quadCapIndices D).card)
  obtain ⟨qStart, qF1, qF2, hqNe, hq1B, hq2B, hqOOO, hqSpan, hqBound⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.Realization.quadCap_sector_telescope_and_bound D hT (Finset.mem_filter.mp hkQ).2
  have hinjQ : Function.Injective (fun j : Fin 3 => ownerStep D j.val qStart) := fun i j h => by
    dsimp only at h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D qStart (by omega) (by omega)).mp h)
  let arc : Finset (Fin D.B) := (Finset.univ : Finset (Fin 3)).image (fun j => ownerStep D j.val qStart)
  let faces : Finset D.Face := {qF1, qF2}
  set d := chainPolarSpan D 3 qStart
  set v := ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2
  refine ⟨⟨qStart, arc, faces, d, v, rfl,
    by rw [Finset.card_image_of_injective _ hinjQ, Finset.card_univ, Fintype.card_fin],
    Finset.card_pair hqNe,
    fun f hf => by simp only [faces, Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl; exact hq1B; exact hq2B,
    fun f hf z hz hzf => Finset.disjoint_left.mp (disjoint_boundary_deep D)
      ((show f.val ⊆ BoundarySites D by
          simp only [faces, Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl; exact hq1B; exact hq2B) hzf) hz,
    fun j hj => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj; exact hqOOO t,
    Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le,
    hqSpan,
    by dsimp only [arc, d]; rw [Finset.sum_image (fun _ _ _ _ h => hinjQ h)]; rfl,
    rfl,
    by
      unfold earCapFn; simp only [zero_ne_one, false_and, ↓reduceIte, add_zero]
      have hsec : ∑ j ∈ arc, scaledSectorArea D j = ∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart) :=
        Finset.sum_image (fun _ _ _ _ h => hinjQ h)
      have hfac : ∑ f ∈ faces, scaledFaceArea D f = scaledFaceArea D qF1 + scaledFaceArea D qF2 :=
        Finset.sum_pair hqNe
      dsimp only [v]; rw [hsec, hfac, ← sub_sub]; linarith only [hqBound]⟩⟩

private lemma ftc_cross_sum_of_dir (D : RadialStrictVoronoiCover 30 radius) (S : Finset D.Face) :
    (∑ f ∈ S, scaledFaceArea D f) =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 := by
  have h := outsideFaces_scaled_area_eq D S
  have htel := lemma_B5_area_telescoping D
  have hpart : (Finset.univ : Finset D.Face) = (Finset.univ \ S) ∪ S :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ S)).symm
  have hu2 := sq_pos_of_pos upperRadius_pos
  have htot : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, ← hpart, ← Finset.sum_div, ← Finset.sum_div, htel]
  have h1 : (∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2 =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / (2 * upperRadius ^ 2) := by
    rw [Finset.sum_div, Finset.sum_div]
    have hsub : (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
        (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / (2 * upperRadius ^ 2) := by
      rw [Finset.sum_div]
    linarith [htot, h, hsub]
  have hmul : (∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2 * upperRadius ^ 2 =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / (2 * upperRadius ^ 2) * upperRadius ^ 2 :=
    congrArg (· * upperRadius ^ 2) h1
  have hL : (∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2 * upperRadius ^ 2 = ∑ f ∈ S, scaledFaceArea D f :=
    div_mul_cancel₀ _ hu2.ne'
  have hR : (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / (2 * upperRadius ^ 2) * upperRadius ^ 2 =
      (∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 := by
    set X := ∑ e ∈ directedBoundaryOf D S, cross (scaledCenter D e.1) (scaledCenter D e.2)
    have : X / (2 * upperRadius ^ 2) * upperRadius ^ 2 = (X / 2) / upperRadius ^ 2 * upperRadius ^ 2 := by
      rw [div_div]
    rw [this, div_mul_cancel₀ _ hu2.ne']
  rw [hL, hR] at hmul; exact hmul

private structure FtcLeafCap (D : RadialStrictVoronoiCover 30 radius) where
  x : Fin D.m
  p : Fin D.m
  k0 : Fin D.B
  hLen : ℕ
  fused : Bool
  kEarOpt : Option (Fin D.B)
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  d : ℝ
  v : ℝ
  hx : x ∈ attachedLeafSites D
  hpInt : p ∈ D.interiorSites
  hp_ne_x : p ≠ x
  hLen_range : hLen = 2 ∨ hLen = 3
  hLen_fused : fused = true → hLen = 3
  hArc_eq : arc = (Finset.univ : Finset (Fin hLen)).image (fun j => ownerStep D j.val k0)
  hArc_card : arc.card = hLen
  hFaces_card : faces.card = hLen + 2
  hFaces_ne_univ : faces ≠ Finset.univ
  hFaces_sub : ∀ f ∈ faces, f.val ⊆ {x, p} ∪
    (Finset.univ : Finset (Fin (hLen + 1))).image (fun j => D.boundary.owner (ownerStep D j.val k0))
  hDir_eq : directedBoundaryOf D faces =
    ((Finset.univ : Finset (Fin hLen)).image (fun j =>
      (D.boundary.owner (ownerStep D j.val k0),
       D.boundary.owner (D.boundary.next (ownerStep D j.val k0))))) ∪
    {(D.boundary.owner (ownerStep D hLen k0), p), (p, D.boundary.owner k0)}
  hBdry_has_x : ∀ e ∈ ({(D.boundary.owner (ownerStep D hLen k0), p), (p, D.boundary.owner k0)} : Finset (Fin D.m × Fin D.m)),
    ∀ f ∈ faces, e ∈ directedEdges (positiveTriangle f) → x ∈ f.val
  hFace_has_x_or_ear : ∀ f ∈ faces,
    x ∈ f.val ∨ (fused = true ∧ ∃ kE ∈ singleEarIndices D, kEarOpt = some kE ∧ f = boundaryEdgeFace D kE)
  hFused_ear : fused = true → ∃ kE ∈ singleEarIndices D, kEarOpt = some kE ∧ kE ∈ arc ∧
    boundaryPrev D kE ∈ arc ∧ boundaryEdgeFace D kE ∈ faces
  hNonfused_no_ooo : fused = false → ∀ j ∈ arc, j ∉ oooBoundaryEdges D
  hd0 : 0 ≤ d
  hSumA : ∑ j ∈ arc, scaledPolarGap D j = d
  hAreaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 = v
  hDom : (fused = false → d ≤ min (2 * (hLen : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ hLen d ≤ 4) ∧
         (fused = true → d ≤ (fusedMaxK : ℝ) / ocK)
  hPsi : (fused = false → twoEdgePsi hLen d ≤ v) ∧ (fused = true → fusedPsi d ≤ v)
  hExtTax : fused = false →
    ∃ g1 g4 : D.Face, g1 ∉ faces ∧ g4 ∉ faces ∧
      twoEdgePsi hLen d + 199 / 1000 ≤ v +
        (1 / 2) * (edgeFaceTax (length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner k0))) / upperRadius) +
          edgeFaceTax (length (vsub (scaledCenter D (D.boundary.owner (ownerStep D hLen k0))) (scaledCenter D p)) / upperRadius)) ∧
      ((g1 = g4 ∧ scaledFaceArea D g1 / upperRadius ^ 2 +
          (1 / 2) * (edgeFaceTax (length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner k0))) / upperRadius) +
            edgeFaceTax (length (vsub (scaledCenter D (D.boundary.owner (ownerStep D hLen k0))) (scaledCenter D p)) / upperRadius)) ≤ A0) ∨
       (g1 ≠ g4 ∧
          scaledFaceArea D g1 / upperRadius ^ 2 +
            (1 / 2) * edgeFaceTax (length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner k0))) / upperRadius) ≤ A0 ∧
          scaledFaceArea D g4 / upperRadius ^ 2 +
            (1 / 2) * edgeFaceTax (length (vsub (scaledCenter D (D.boundary.owner (ownerStep D hLen k0))) (scaledCenter D p)) / upperRadius) ≤ A0))

private lemma ftc_leaf_area_of_dir (D : RadialStrictVoronoiCover 30 radius)
    (k0 : Fin D.B) {hLen : ℕ} (_hh1 : 1 ≤ hLen) (hhB : hLen < D.B)
    {p : Fin D.m} (hpInt : p ∈ D.interiorSites) (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin hLen)).image (fun j =>
        (D.boundary.owner (ownerStep D j.val k0),
         D.boundary.owner (D.boundary.next (ownerStep D j.val k0))))) ∪
      {(D.boundary.owner (ownerStep D hLen k0), p), (p, D.boundary.owner k0)}) :
    let arc := (Finset.univ : Finset (Fin hLen)).image (fun j => ownerStep D j.val k0)
    ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2 =
      (cross (scaledCenter D (D.boundary.owner k0)) (scaledCenter D p) +
       cross (scaledCenter D p) (scaledCenter D (D.boundary.owner (ownerStep D hLen k0)))) /
      (2 * upperRadius ^ 2) := by
  intro arc
  have hB7 := seven_le_boundary D
  have hinj : Function.Injective (fun j : Fin hLen => ownerStep D j.val k0) := fun i j h => by
    dsimp only at h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h)
  have hinjD : Function.Injective (fun j : Fin hLen =>
      (D.boundary.owner (ownerStep D j.val k0),
       D.boundary.owner (D.boundary.next (ownerStep D j.val k0)))) :=
    fun _ _ h => hinj (D.owner_injective (congrArg Prod.fst h))
  have hpNotB : p ∉ BoundarySites D := (mem_interiorSites_iff D p).mp hpInt
  let arcD := (Finset.univ : Finset (Fin hLen)).image (fun j =>
    (D.boundary.owner (ownerStep D j.val k0),
     D.boundary.owner (D.boundary.next (ownerStep D j.val k0))))
  let chD : Finset (Fin D.m × Fin D.m) :=
    {(D.boundary.owner (ownerStep D hLen k0), p), (p, D.boundary.owner k0)}
  have hdisj : Disjoint arcD chD := by
    rw [Finset.disjoint_left]; intro e heA heC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heA
    simp only [chD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at heC
    rcases heC with ⟨_, h⟩ | ⟨h, _⟩
    · exact hpNotB (h ▸ D.boundary.owner_boundary _)
    · exact hpNotB (h ▸ D.boundary.owner_boundary _)
  have hch_ne : (D.boundary.owner (ownerStep D hLen k0), p) ≠ (p, D.boundary.owner k0) := fun h =>
    hpNotB (by
      have hp : p = D.boundary.owner (ownerStep D hLen k0) := (congrArg Prod.fst h).symm
      rw [hp]; exact D.boundary.owner_boundary _)
  rw [ftc_cross_sum_of_dir D S, hDir, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => hinjD h), Finset.sum_image (fun _ _ _ _ h => hinj h),
    Finset.sum_pair hch_ne]
  have hsec : ∑ j : Fin hLen, scaledSectorArea D (ownerStep D j.val k0) =
      (∑ j : Fin hLen, cross (scaledCenter D (D.boundary.owner (ownerStep D j.val k0)))
        (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D j.val k0))))) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => scaledSectorArea_eq_half_cross D _
  rw [hsec]
  have hcr_swap : cross (scaledCenter D (D.boundary.owner (ownerStep D hLen k0))) (scaledCenter D p) +
      cross (scaledCenter D p) (scaledCenter D (D.boundary.owner k0)) =
      -(cross (scaledCenter D (D.boundary.owner k0)) (scaledCenter D p) +
        cross (scaledCenter D p) (scaledCenter D (D.boundary.owner (ownerStep D hLen k0)))) := by
    dsimp [cross]; ring
  rw [hcr_swap]; ring

private lemma ftc_leaf_ext_tax (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (k0 : Fin D.B) {hLen : ℕ} (_hh1 : 1 ≤ hLen) (_hhB : hLen < D.B)
    {p : Fin D.m} (hpInt : p ∈ D.interiorSites) (S : Finset D.Face)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner k0) p)
    (hadj2 : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D hLen k0)))
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin hLen)).image (fun j =>
        (D.boundary.owner (ownerStep D j.val k0),
         D.boundary.owner (D.boundary.next (ownerStep D j.val k0))))) ∪
      {(D.boundary.owner (ownerStep D hLen k0), p), (p, D.boundary.owner k0)}) :
    let l1 := length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner k0))) / upperRadius
    let l2 := length (vsub (scaledCenter D (D.boundary.owner (ownerStep D hLen k0))) (scaledCenter D p)) / upperRadius
    ∃ g1 g4 : D.Face, g1 ∉ S ∧ g4 ∉ S ∧
      ((g1 = g4 ∧ scaledFaceArea D g1 / upperRadius ^ 2 + (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2) ≤ A0) ∨
       (g1 ≠ g4 ∧ scaledFaceArea D g1 / upperRadius ^ 2 + (1 / 2) * edgeFaceTax l1 ≤ A0 ∧
          scaledFaceArea D g4 / upperRadius ^ 2 + (1 / 2) * edgeFaceTax l2 ≤ A0)) := by
  intro l1 l2
  have hm1 : (p, D.boundary.owner k0) ∈ directedBoundaryOf D S := by rw [hDir]; simp
  have hm2 : (D.boundary.owner (ownerStep D hLen k0), p) ∈ directedBoundaryOf D S := by rw [hDir]; simp
  have hpart1 : ∃ g1 : D.Face, g1 ∉ S ∧ D.boundary.owner k0 ∈ g1.val ∧ p ∈ g1.val := by
    obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm1).1
    have hno := (Finset.mem_filter.mp hm1).2
    obtain ⟨_, _, hfp, hfa, _⟩ := directed_edge_owners D.normalizedCover f hfdir
    obtain ⟨g, hgn, hgp, hga⟩ := interior_edge_second_face_of_mem D hpInt f hfp hfa hadj1.1.symm
    have hgdir : (D.boundary.owner k0, p) ∈ directedEdges (positiveTriangle g) := by
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
        (positiveTriangle_valid D.normalizedCover g) (D.boundary.owner k0) p).mpr
        ⟨hadj1.1, (positiveTriangle_vertices g).symm ▸ hga, (positiveTriangle_vertices g).symm ▸ hgp⟩ with h | h
      · exact h
      · exact (hgn (directed_edge_unique D.normalizedCover g f (p, D.boundary.owner k0) h hfdir)).elim
    exact ⟨g, fun hgS => hno (Finset.mem_biUnion.mpr ⟨g, hgS, hgdir⟩), hga, hgp⟩
  have hpart2 : ∃ g4 : D.Face, g4 ∉ S ∧ p ∈ g4.val ∧ D.boundary.owner (ownerStep D hLen k0) ∈ g4.val := by
    obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm2).1
    have hno := (Finset.mem_filter.mp hm2).2
    obtain ⟨_, _, hfb, hfp, _⟩ := directed_edge_owners D.normalizedCover f hfdir
    obtain ⟨g, hgn, hgp, hgb⟩ := interior_edge_second_face_of_mem D hpInt f hfp hfb hadj2.1
    have hgdir : (p, D.boundary.owner (ownerStep D hLen k0)) ∈ directedEdges (positiveTriangle g) := by
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
        (positiveTriangle_valid D.normalizedCover g) p (D.boundary.owner (ownerStep D hLen k0))).mpr
        ⟨hadj2.1, (positiveTriangle_vertices g).symm ▸ hgp, (positiveTriangle_vertices g).symm ▸ hgb⟩ with h | h
      · exact h
      · exact (hgn (directed_edge_unique D.normalizedCover g f (D.boundary.owner (ownerStep D hLen k0), p) h hfdir)).elim
    exact ⟨g, fun hgS => hno (Finset.mem_biUnion.mpr ⟨g, hgS, hgdir⟩), hgp, hgb⟩
  obtain ⟨g1, hg1not, hga1, hgp1⟩ := hpart1
  obtain ⟨g4, hg4not, hgp4, hgb4⟩ := hpart2
  have hsq1 : sqDist (scaledCenter D (D.boundary.owner k0)) (scaledCenter D p) / upperRadius ^ 2 = l1 ^ 2 := by
    dsimp [l1]; rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  have hsq2 : sqDist (scaledCenter D p) (scaledCenter D (D.boundary.owner (ownerStep D hLen k0))) / upperRadius ^ 2 = l2 ^ 2 := by
    dsimp [l2]; rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  have hc1 : scaledFaceArea D g1 / upperRadius ^ 2 + edgeFaceTax l1 ≤ A0 := by
    have h := scaledFaceArea_div_U_sq_le_capFn D hT.1 g1 hadj1.1 hga1 hgp1
    rw [hsq1] at h; unfold edgeFaceTax; linarith
  have hc2 : scaledFaceArea D g4 / upperRadius ^ 2 + edgeFaceTax l2 ≤ A0 := by
    have h := scaledFaceArea_div_U_sq_le_capFn D hT.1 g4 hadj2.1 hgp4 hgb4
    rw [hsq2] at h; unfold edgeFaceTax; linarith
  have hnn1 : 0 ≤ edgeFaceTax l1 := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le)
  have hnn2 : 0 ≤ edgeFaceTax l2 := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le)
  by_cases heq : g1 = g4
  · subst heq; exact ⟨g1, g1, hg1not, hg1not, Or.inl ⟨rfl, by linarith⟩⟩
  · exact ⟨g1, g4, hg1not, hg4not, Or.inr ⟨heq, by linarith, by linarith⟩⟩

private lemma ftc_two_span_le_pi (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (k0 : Fin D.B) :
    chainPolarSpan D 2 k0 ≤ Real.pi := by
  have hub := chainPolarSpan_upper D hT.1 k0 2 (by decide); rw [alphaMax_Q0_eq] at hub
  have h1 := (scaledFootprintHalfAngle_mem D hT.1 k0).2; rw [alphaMax_Q0_eq] at h1
  have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 k0)).2; rw [alphaMax_Q0_eq] at h2
  have hα := ftc_ocKConsts_sound.2.2.2.2.1; norm_num [ocAlphaHiK, ocK] at hα
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsub : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hsub] at hub
  linarith only [hub, h1, h2, hα, hpi]

private lemma ftc_pos_tri_dir (D : RadialStrictVoronoiCover 30 radius)
    (f : D.Face) (u v w : Fin D.m) (hfv : f.val = {u, v, w})
    (hduv : (u, v) ∈ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle f) = {(u, v), (v, w), (w, u)} := by
  set T := positiveTriangle f
  have hv := positiveTriangle_valid D.normalizedCover f
  have ht : ({T.a, T.b, T.c} : Finset _) = {u, v, w} := by rw [← hfv]; exact positiveTriangle_vertices f
  change (u, v) ∈ ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _) at hduv
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hduv
  rcases hduv with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hC : T.c = w := by
      have hm : T.c ∈ ({u, v, w} : Finset _) := by rw [← ht]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hv.2.2.1 (h.trans hA)).elim
      · exact (hv.2.1.1 (hB.symm.trans h.symm)).elim
      · exact h
    change ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _) = _; rw [hA, hB, hC]
  · have hC : T.a = w := by
      have hm : T.a ∈ ({u, v, w} : Finset _) := by rw [← ht]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hv.1.1 (h.trans hA)).elim
      · exact (hv.2.2.1 (hB.symm.trans h.symm)).elim
      · exact h
    change ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _) = _; rw [hA, hB, hC]; ext z; simp; tauto
  · have hC : T.b = w := by
      have hm : T.b ∈ ({u, v, w} : Finset _) := by rw [← ht]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hv.2.1.1 (h.trans hA)).elim
      · exact (hv.1.1 (hB.symm.trans h.symm)).elim
      · exact h
    change ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _) = _; rw [hA, hB, hC]; ext z; simp; tauto

private lemma ftc_leaf_cap_extract (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {x : Fin D.m} (hx : x ∈ attachedLeafSites D) :
    ∃ C : FtcLeafCap D, C.x = x := by
  have hB7 := seven_le_boundary D
  have hF_gt5 : 5 < D.faces.card := by
    have he := face_count_euler D
    have hK7 := shell_ge_seven D
    have hd1 := deep_nonempty D (hT.1.trans upperRadius_lt_quarter)
    have hs := site_decomposition D; omega
  have hneU : ∀ S : Finset D.Face, S.card ≤ 5 → S ≠ Finset.univ := fun S hS hU => by
    have hcard : S.card = D.faces.card := by
      rw [hU, Finset.card_univ, Fintype.card_coe]; rfl
    omega
  have h_cm4_ear_cap : ∀ (lf : PhysicalLeaf3Step D) (hxEq : lf.x = x) (kE : Fin D.B)
      (hEar : isSingleEar D kE) (hE_arc : kE = ownerStep D 1 lf.k0 ∨ kE = ownerStep D 2 lf.k0)
      (hfEar : boundaryEdgeFace D kE ∈ lf.faces)
      (hOther : ∀ f ∈ lf.faces, f ≠ boundaryEdgeFace D kE → x ∈ f.val),
      ∃ C : FtcLeafCap D, C.x = x := by
    intro lf hxEq kE hEar hE_arc hfEar hOther
    subst hxEq
    have hst := lf.sites_distinct
    have hinj : Function.Injective (fun j : Fin 3 => ownerStep D j.val lf.k0) := fun i j h => by
      dsimp only at h
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
      exact Fin.ext ((boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h)
    let arc := (Finset.univ : Finset (Fin 3)).image (fun j => ownerStep D j.val lf.k0)
    have hDir' : directedBoundaryOf D lf.faces =
        ((Finset.univ : Finset (Fin 3)).image (fun j =>
          (D.boundary.owner (ownerStep D j.val lf.k0),
           D.boundary.owner (D.boundary.next (ownerStep D j.val lf.k0))))) ∪
        {(D.boundary.owner (ownerStep D 3 lf.k0), lf.p), (lf.p, D.boundary.owner lf.k0)} := by
      rw [lf.hDir]
      ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · left; exact ⟨⟨0, by decide⟩, rfl⟩
        · left; exact ⟨⟨1, by decide⟩, by
            exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm)⟩
        · left; exact ⟨⟨2, by decide⟩, by
            exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0).symm)⟩
        · right; exact Or.inl rfl
        · right; exact Or.inr rfl
      · rintro (⟨⟨j, hj⟩, rfl⟩ | rfl | rfl)
        · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · left; rfl
          · right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0))
          · right; right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0))
        · right; right; right; left; rfl
        · right; right; right; right; rfl
    have harea := ftc_leaf_area_of_dir D lf.k0 (by decide : 1 ≤ 3) (by omega) lf.p_int lf.faces hDir'
    have hpa : VoronoiAdjacent D.center lf.p (D.boundary.owner lf.k0) :=
      adjacent_of_face D lf.f1 hst.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hpq : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 3 lf.k0)) :=
      adjacent_of_face D lf.f4 hst.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    set d := chainPolarSpan D 3 lf.k0
    set p0 := scaledCenter D (D.boundary.owner lf.k0)
    set p1 := scaledCenter D lf.p
    set p2 := scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))
    have hfp : d ≤ (fusedMaxK : ℝ) / ocK ∧
        fusedP d ≤ scaledNormRadius D (D.boundary.owner lf.k0) *
          scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0)) := by
      rcases hE_arc with rfl | rfl
      · have hfv := rawOOOEars_face_val D hEar.1
        have hprev : boundaryPrev D (ownerStep D 1 lf.k0) = lf.k0 := by
          change boundaryPrev D (D.boundary.next lf.k0) = lf.k0; exact boundaryPrev_next D lf.k0
        have hn : D.boundary.next (ownerStep D 1 lf.k0) = ownerStep D 2 lf.k0 :=
          (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm
        rw [hprev, hn] at hfv
        exact ftc_fusedP_le_prod_left D hT lf.k0
          (adjacent_of_face D (boundaryEdgeFace D (ownerStep D 1 lf.k0)) hst.2.2.2.2.2.2.2.2.2.1
            (by rw [hfv]; simp) (by rw [hfv]; simp))
      · have hfv := rawOOOEars_face_val D hEar.1
        have hprev : boundaryPrev D (ownerStep D 2 lf.k0) = ownerStep D 1 lf.k0 := by
          rw [show ownerStep D 2 lf.k0 = D.boundary.next (ownerStep D 1 lf.k0) from
            (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm, boundaryPrev_next]
        have hn : D.boundary.next (ownerStep D 2 lf.k0) = ownerStep D 3 lf.k0 :=
          (Function.iterate_succ_apply' D.boundary.next 2 lf.k0).symm
        rw [hprev, hn] at hfv
        exact ftc_fusedP_le_prod_right D hT lf.k0
          (adjacent_of_face D (boundaryEdgeFace D (ownerStep D 2 lf.k0)) hst.2.2.2.2.2.2.2.2.2.2.2.2.1
            (by rw [hfv]; simp) (by rw [hfv]; simp))
    have hd0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
    have hpsi : fusedPsi d ≤ (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) := by
      have hu := upperRadius_pos
      let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
      let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
      let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
      have hlen_div : ∀ a' b' : Point,
          length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
          length (vsub b' a') / upperRadius := fun a' b' => by
        unfold length; conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; exact add_nonneg (sq_nonneg _) (sq_nonneg _))]
        congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
      have hcr_div : ∀ a' b' : Point,
          cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
          cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
      have hl1 : length (vsub q1 q0) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hpa.symm).le
      have hl2 : length (vsub q2 q1) ≤ 2 := by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hpq).le
      obtain ⟨hx4, h0tax, _⟩ := ftc_two_edge_chain_area_bounds q0 q1 q2 hl1 hl2
      rw [hcr_div, hcr_div, hcr_div] at h0tax
      set xv := length (vsub q2 q0)
      have hx_sq : xv ^ 2 = sqDist p0 p2 / upperRadius ^ 2 := by
        dsimp [xv]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
      set s1 := scaledNormRadius D (D.boundary.owner lf.k0)
      set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D 3 lf.k0))
      have hid := chainPolarSpan_angle_identity D hT.1 lf.k0 (r := 3) (by omega)
      have hcr02 : cross p0 p2 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin d := by
        dsimp only [p0, p2, d]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
      have hchord : sqDist p0 p2 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
        have hsq : sqDist p0 p2 = length p0 ^ 2 + length p2 ^ 2 - 2 * dot p0 p2 := by
          rw [sqDist_eq, length_sq, length_sq]
        rw [hsq, show dot p0 p2 = length p0 * length p2 * Real.cos d from hid.2.2.1]
        dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
      have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
      have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0
        (hfp.1.trans (by norm_num [fusedMaxK, ocBetaHiK, ocAlphaHiK, ocK]; linarith [Real.pi_gt_three]))
      have hP_nn : 0 ≤ fusedP d := by
        unfold fusedP; dsimp only; split_ifs
        · exact sq_nonneg M0
        · have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
          have ht0 : 0 ≤ min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK)) ((ocAlphaLoK : ℝ) / ocK) :=
            le_min (le_max_left _ _) (by norm_num [ocAlphaLoK, ocK])
          have htA : min (max 0 (d - (ocBetaHiK : ℝ) / ocK - (ocAlphaHiK : ℝ) / ocK)) ((ocAlphaLoK : ℝ) / ocK) ≤
              Real.arcsin upperRadius := (min_le_right _ _).trans ftc_ocKConsts_sound.2.2.2.1
          have hr := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
            ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht0, htA⟩ ht0
          rw [ftc_radialRho_zero] at hr; exact mul_nonneg ftc_M0_nonneg (ftc_M0_nonneg.trans hr)
      have hz_nn : 0 ≤ fusedP d * (1 - Real.cos d) / 2 := by positivity
      have h4z_le : 4 * (fusedP d * (1 - Real.cos d) / 2) ≤ xv ^ 2 := by
        rw [hx_sq, hchord]; nlinarith only [mul_le_mul_of_nonneg_right hfp.2 h1mc_nn, sq_nonneg (s1 - s2)]
      have h2sz_le : 2 * Real.sqrt (fusedP d * (1 - Real.cos d) / 2) ≤ xv := by
        have hsq : (2 * Real.sqrt (fusedP d * (1 - Real.cos d) / 2)) ^ 2 ≤ xv ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z_le]
        nlinarith only [hsq, Real.sqrt_nonneg (fusedP d * (1 - Real.cos d) / 2), length_nonneg (vsub q2 q0)]
      have hf2 := ftc_twoEdgeFbar2_anti ⟨by positivity, h2sz_le.trans hx4⟩ ⟨length_nonneg _, hx4⟩ h2sz_le
      have hsec : fusedP d * Real.sin d / 2 ≤ cross p0 p2 / (2 * upperRadius ^ 2) := by
        rw [hcr02]; linarith [mul_le_mul_of_nonneg_right hfp.2 hsin_nn]
      unfold fusedPsi; dsimp only
      have hcr_re : (cross p0 p2 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 - cross p1 p2 / upperRadius ^ 2) / 2 =
          cross p0 p2 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) := by ring
      rw [hcr_re] at h0tax; linarith
    have hkE_mem : kE ∈ arc := by
      rcases hE_arc with rfl | rfl
      · exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩
    have hpkE_mem : boundaryPrev D kE ∈ arc := by
      rcases hE_arc with rfl | rfl
      · exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, by
          rw [show ownerStep D 1 lf.k0 = D.boundary.next lf.k0 from rfl, boundaryPrev_next]; rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, by
          have : ownerStep D 2 lf.k0 = D.boundary.next (ownerStep D 1 lf.k0) :=
            (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm
          rw [this, boundaryPrev_next]⟩
    refine ⟨{
      x := lf.x
      p := lf.p
      k0 := lf.k0
      hLen := 3
      fused := true
      kEarOpt := some kE
      arc := arc
      faces := lf.faces
      d := d
      v := ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ lf.faces, scaledFaceArea D f) / upperRadius ^ 2
      hx := hx
      hpInt := lf.p_int
      hp_ne_x := lf.p_ne_x
      hLen_range := Or.inr rfl
      hLen_fused := fun _ => rfl
      hArc_eq := rfl
      hArc_card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      hFaces_card := lf.hCard
      hFaces_ne_univ := hneU lf.faces (by rw [lf.hCard])
      hFaces_sub := fun f hf z hzf => by
        have hm := lf.hSub f hf hzf
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · left; right; rfl
        · left; left; rfl
        · right; exact ⟨⟨0, by decide⟩, rfl⟩
        · right; exact ⟨⟨1, by decide⟩, rfl⟩
        · right; exact ⟨⟨2, by decide⟩, rfl⟩
        · right; exact ⟨⟨3, by decide⟩, rfl⟩
      hDir_eq := hDir'
      hBdry_has_x := fun e he f hf hfdir => by
        by_cases hfe : f = boundaryEdgeFace D kE
        · subst hfe
          have hfv := rawOOOEars_face_val D hEar.1
          obtain ⟨_, _, hmem1, hmem2, _⟩ := directed_edge_owners D.normalizedCover (boundaryEdgeFace D kE) hfdir
          have hp_in : lf.p ∈ (boundaryEdgeFace D kE).val := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact hmem2
            · exact hmem1
          rw [hfv] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
          have hpnb : lf.p ∉ BoundarySites D := (mem_interiorSites_iff D lf.p).mp lf.p_int
          rcases hp_in with h | h | h <;> exact (hpnb (h ▸ D.boundary.owner_boundary _)).elim
        · exact hOther f hf hfe
      hFace_has_x_or_ear := fun f hf => if hfe : f = boundaryEdgeFace D kE then
        Or.inr ⟨rfl, kE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩, rfl, hfe⟩
        else Or.inl (hOther f hf hfe)
      hFused_ear := fun _ => ⟨kE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩, rfl, hkE_mem, hpkE_mem, hfEar⟩,
      hNonfused_no_ooo := (fun h => by cases h),
      hd0 := hd0,
      hSumA := by dsimp only [arc, d]; rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]; rfl,
      hAreaEq := rfl,
      hDom := ⟨(fun h => by cases h), (fun _ => hfp.1)⟩,
      hPsi := ⟨(fun h => by cases h), (fun _ => by rw [harea]; exact hpsi)⟩,
      hExtTax := (fun h => by cases h) }, rfl⟩
  cases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
  | leaf4 lf hxEq _ =>
    subst hxEq
    have hst := lf.sites_distinct
    obtain ⟨hf12, hf13, hf14, hf23, hf24, hf34⟩ := lf.faces_distinct
    have hf2_eq : boundaryEdgeFace D lf.k0 = lf.f2 :=
      (boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)).symm
    have hf3_eq : boundaryEdgeFace D (D.boundary.next lf.k0) = lf.f3 :=
      (boundaryEdgeFace_unique D (D.boundary.next lf.k0) (by rw [lf.hf3_val]; simp)
        (by rw [lf.hf3_val]; simp [ownerStep])).symm
    let S : Finset D.Face := {lf.f1, lf.f2, lf.f3, lf.f4}
    have hScard : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hf12, hf13, hf14]),
        Finset.card_insert_of_notMem (by simp [hf23, hf24]),
        Finset.card_insert_of_notMem (by simp [hf34]), Finset.card_singleton]
    have hAllX : ∀ f ∈ S, lf.x ∈ f.val := fun f hf => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · rw [lf.hf1_val]; simp
      · rw [lf.hf2_val]; simp
      · rw [lf.hf3_val]; simp
      · rw [lf.hf4_val]; simp
    have hinj : Function.Injective (fun j : Fin 2 => ownerStep D j.val lf.k0) := fun i j h => by
      dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
      exact Fin.ext ((boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h)
    let arc := (Finset.univ : Finset (Fin 2)).image (fun j => ownerStep D j.val lf.k0)
    have hpa : VoronoiAdjacent D.center lf.p (D.boundary.owner lf.k0) :=
      adjacent_of_face D lf.f1 hst.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hpq : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 2 lf.k0)) :=
      adjacent_of_face D lf.f4 hst.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    have hall_ap : ∀ j : Fin 2, boundaryEdgeApex D (ownerStep D j.val lf.k0) = lf.x := fun j => by
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
      · rw [h, show ownerStep D 0 lf.k0 = lf.k0 from rfl]; have hsp := boundaryEdgeApex_spec D lf.k0; rw [hf2_eq, lf.hf2_val] at hsp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp.1 with ha | hb | hc; exact ha; exact (hsp.2.1 hb).elim; exact (hsp.2.2 hc).elim
      · rw [h, show ownerStep D 1 lf.k0 = D.boundary.next lf.k0 from rfl]; have hsp := boundaryEdgeApex_spec D (D.boundary.next lf.k0); rw [hf3_eq, lf.hf3_val] at hsp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
        rcases hsp.1 with ha | hb | hc; exact ha; exact (hsp.2.1 hb).elim
        exact (hsp.2.2 (by simpa [ownerStep] using hc)).elim
    have hDir : directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin 2)).image (fun j =>
          (D.boundary.owner (ownerStep D j.val lf.k0),
           D.boundary.owner (D.boundary.next (ownerStep D j.val lf.k0))))) ∪
        {(D.boundary.owner (ownerStep D 2 lf.k0), lf.p), (lf.p, D.boundary.owner lf.k0)} := by
      have hTdir := ftc_pos_tri_dir D
      have hd1 := hTdir lf.f1 lf.p (D.boundary.owner lf.k0) lf.x lf.hf1_val lf.hf1_dir
      have hswap2 : ∀ {α : Type} [DecidableEq α] (u v w : α), ({w, u, v} : Finset α) = {u, v, w} := fun u v w => by
        rw [Finset.insert_comm w u {v}, Finset.pair_comm w v]
      have hswap3 : ∀ {α : Type} [DecidableEq α] (u v w : α), ({u, w, v} : Finset α) = {u, v, w} := fun u v w => by
        rw [Finset.pair_comm w v]
      have hd2 := hTdir lf.f2 (D.boundary.owner lf.k0) (D.boundary.owner (D.boundary.next lf.k0)) lf.x
        (by rw [lf.hf2_val]; exact hswap2 _ _ _) lf.hf2_dir
      have hd3 := hTdir lf.f3 (D.boundary.owner (D.boundary.next lf.k0)) (D.boundary.owner (ownerStep D 2 lf.k0)) lf.x
        (by rw [lf.hf3_val]; exact hswap2 _ _ _) lf.hf3_dir
      have hd4 := hTdir lf.f4 (D.boundary.owner (ownerStep D 2 lf.k0)) lf.p lf.x
        (by rw [lf.hf4_val, Finset.insert_comm lf.x _ {lf.p}, Finset.pair_comm lf.x lf.p]) lf.hf4_dir
      set v0 := D.boundary.owner lf.k0
      set v1 := D.boundary.owner (D.boundary.next lf.k0)
      set v2 := D.boundary.owner (ownerStep D 2 lf.k0)
      set vp := lf.p; set vx := lf.x
      have hbi : S.biUnion (fun f => directedEdges (positiveTriangle f)) =
          {(vp, v0), (v0, vx), (vx, vp), (v0, v1), (v1, vx), (vx, v0),
           (v1, v2), (v2, vx), (vx, v1), (v2, vp), (vp, vx), (vx, v2)} := by
        dsimp only [S]
        rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
          hd1, hd2, hd3, hd4]
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
      have hne_vx_out : ∀ {u w : Fin D.m}, u ≠ vx → w ≠ vx → (u, w) ≠ (v0, vx) ∧ (u, w) ≠ (vx, vp) ∧
          (u, w) ≠ (v1, vx) ∧ (u, w) ≠ (vx, v0) ∧ (u, w) ≠ (v2, vx) ∧ (u, w) ≠ (vx, v1) ∧
          (u, w) ≠ (vp, vx) ∧ (u, w) ≠ (vx, v2) := fun hu hw => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
        · exact hw (congrArg Prod.snd h)
        · exact hu (congrArg Prod.fst h)
        · exact hw (congrArg Prod.snd h)
        · exact hu (congrArg Prod.fst h)
        · exact hw (congrArg Prod.snd h)
        · exact hu (congrArg Prod.fst h)
        · exact hw (congrArg Prod.snd h)
        · exact hu (congrArg Prod.fst h)
      have hpx : vp ≠ vx := fun h => by
        have hc : lf.f1.val.card ≤ 2 := by
          rw [lf.hf1_val]; change ({vp, v0, vx} : Finset _).card ≤ 2
          rw [h, Finset.insert_comm vx v0 {vx}, Finset.insert_eq_of_mem (Finset.mem_singleton_self vx)]
          exact Finset.card_le_two
        have := lf.f1.card; omega
      obtain ⟨hp0, hp1, hp2, hx0, hx1, hx2, h01, h12, h02⟩ := hst
      have hno_rev : ∀ u w : Fin D.m, (u, w) ∈ ({(vp, v0), (v0, v1), (v1, v2), (v2, vp)} : Finset _) →
          ¬ (w = vp ∧ u = v0 ∨ w = v0 ∧ u = vx ∨ w = vx ∧ u = vp ∨
             w = v0 ∧ u = v1 ∨ w = v1 ∧ u = vx ∨ w = vx ∧ u = v0 ∨
             w = v1 ∧ u = v2 ∨ w = v2 ∧ u = vx ∨ w = vx ∧ u = v1 ∨
             w = v2 ∧ u = vp ∨ w = vp ∧ u = vx ∨ w = vx ∧ u = v2) := by
        intro u w hmem hr
        have hpair : ∀ x y : Fin D.m, (w = x ∧ u = y) → (w, u) ≠ (x, y) → False := fun x y ⟨h1, h2⟩ hne =>
          hne (Prod.ext h1 h2)
        have hnotx : u ≠ vx ∧ w ≠ vx := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hpx, hx0.symm⟩
          · exact ⟨hx0.symm, hx1.symm⟩
          · exact ⟨hx1.symm, hx2.symm⟩
          · exact ⟨hx2.symm, hpx⟩
        have h8 := hne_vx_out hnotx.2 hnotx.1
        rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp0 hr.1.symm
          · exact hp1 hr.1.symm
          · exact hp2 hr.1.symm
          · exact h02 hr.2.symm
        · exact hpair _ _ hr h8.1
        · exact hpair _ _ hr h8.2.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp1 hr.2
          · exact h01 hr.1.symm
          · exact h02 hr.1.symm
          · exact hp0 hr.1
        · exact hpair _ _ hr h8.2.2.1
        · exact hpair _ _ hr h8.2.2.2.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h01 hr.1
          · exact h02 hr.2
          · exact h12 hr.1.symm
          · exact hp1 hr.1
        · exact hpair _ _ hr h8.2.2.2.2.1
        · exact hpair _ _ hr h8.2.2.2.2.2.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h02 hr.1
          · exact hp0 hr.2.symm
          · exact hp1 hr.2.symm
          · exact hp2 hr.1
        · exact hpair _ _ hr h8.2.2.2.2.2.2.1
        · exact hpair _ _ hr h8.2.2.2.2.2.2.2
      unfold directedBoundaryOf DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
        DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges
      rw [hbi]
      ext ⟨u, w⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact (h2 (by simp)).elim
        · exact (h2 (by simp)).elim
        · exact Or.inl ⟨⟨0, by decide⟩, rfl, rfl⟩
        · exact (h2 (by simp)).elim
        · exact (h2 (by simp)).elim
        · exact Or.inl ⟨⟨1, by decide⟩, rfl, congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm⟩
        · exact (h2 (by simp)).elim
        · exact (h2 (by simp)).elim
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact (h2 (by simp)).elim
        · exact (h2 (by simp)).elim
      · rintro (⟨⟨j, hj⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · exact ⟨by simp [v0, v1, ownerStep], hno_rev v0 v1 (by simp)⟩
          · have h2e : ownerStep D 2 lf.k0 = D.boundary.next (ownerStep D 1 lf.k0) :=
              (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm
            refine ⟨?_, ?_⟩
            · right; right; right; right; right; right; left
              exact ⟨rfl, congrArg D.boundary.owner h2e.symm⟩
            · have hv2 : D.boundary.owner (D.boundary.next (ownerStep D 1 lf.k0)) = v2 :=
                congrArg D.boundary.owner h2e.symm
              intro hr
              have hnr := hno_rev v1 v2 (by simp)
              have hr' : (v2 = vp ∧ v1 = v0 ∨ v2 = v0 ∧ v1 = vx ∨ v2 = vx ∧ v1 = vp ∨
                 v2 = v0 ∧ v1 = v1 ∨ v2 = v1 ∧ v1 = vx ∨ v2 = vx ∧ v1 = v0 ∨
                 v2 = v1 ∧ v1 = v2 ∨ v2 = v2 ∧ v1 = vx ∨ v2 = vx ∧ v1 = v1 ∨
                 v2 = v2 ∧ v1 = vp ∨ v2 = vp ∧ v1 = vx ∨ v2 = vx ∧ v1 = v2) := by
                rw [← hv2]; exact hr
              exact hnr hr'
        · exact ⟨by simp [v2, vp], hno_rev v2 vp (by simp)⟩
        · exact ⟨by simp [vp, v0], hno_rev vp v0 (by simp)⟩
    have h12le : (1 : ℕ) ≤ 2 := Nat.le_succ 1
    have h2B : 2 < D.B := Nat.lt_of_lt_of_le (by decide) hB7
    have harea := ftc_leaf_area_of_dir D lf.k0 h12le h2B lf.p_int S hDir
    have hshort : chainPolarSpan D 2 lf.k0 ≤ Real.pi := ftc_two_span_le_pi D hT lf.k0
    have hpsi := ftc_twoEdge_chain_psi_bounds D hT lf.k0 h12le h2B hpa.symm hpq hshort
    obtain ⟨g1, g4, hg1n, hg4n, htx⟩ := ftc_leaf_ext_tax D hT lf.k0 h12le h2B lf.p_int S hpa.symm hpq hDir
    refine ⟨{
      x := lf.x, p := lf.p, k0 := lf.k0, hLen := 2, fused := false, kEarOpt := none,
      arc := arc, faces := S, d := chainPolarSpan D 2 lf.k0,
      v := ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ S, scaledFaceArea D f) / upperRadius ^ 2,
      hx := hx, hpInt := lf.p_int, hp_ne_x := lf.p_ne_x, hLen_range := Or.inl rfl, hLen_fused := (fun h => by cases h), hArc_eq := rfl,
      hArc_card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
      hFaces_card := hScard, hFaces_ne_univ := hneU S (by rw [hScard]; omega),
      hFaces_sub := fun f hf z hzf => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
        rcases hf with rfl | rfl | rfl | rfl
        · rw [lf.hf1_val] at hzf; simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
          rcases hzf with rfl | rfl | rfl
          · left; right; rfl
          · right; exact ⟨⟨0, by decide⟩, rfl⟩
          · left; left; rfl
        · rw [lf.hf2_val] at hzf; simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
          rcases hzf with rfl | rfl | rfl
          · left; left; rfl
          · right; exact ⟨⟨0, by decide⟩, rfl⟩
          · right; exact ⟨⟨1, by decide⟩, rfl⟩
        · rw [lf.hf3_val] at hzf; simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
          rcases hzf with rfl | rfl | rfl
          · left; left; rfl
          · right; exact ⟨⟨1, by decide⟩, rfl⟩
          · right; exact ⟨⟨2, by decide⟩, rfl⟩
        · rw [lf.hf4_val] at hzf; simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
          rcases hzf with rfl | rfl | rfl
          · left; left; rfl
          · right; exact ⟨⟨2, by decide⟩, rfl⟩
          · left; right; rfl,
      hDir_eq := hDir, hBdry_has_x := fun _ _ f hf _ => hAllX f hf,
      hFace_has_x_or_ear := fun f hf => Or.inl (hAllX f hf),
      hFused_ear := (fun h => by cases h),
      hNonfused_no_ooo := fun _ j hj hooo => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
        have hB : boundaryEdgeApex D (ownerStep D t.val lf.k0) ∈ BoundarySites D := (Finset.mem_filter.mp hooo).2
        rw [hall_ap t] at hB; exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB lf.x_shell,
      hd0 := hpsi.1, hSumA := by dsimp only [arc]; rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]; rfl,
      hAreaEq := rfl,
      hDom := ⟨fun _ => ⟨hpsi.2.1, hpsi.2.2.1⟩, fun h => by cases h⟩,
      hPsi := ⟨fun _ => by rw [harea]; exact hpsi.2.2.2.1, fun h => by cases h⟩,
      hExtTax := fun _ => ⟨g1, g4, hg1n, hg4n, by rw [harea]; exact hpsi.2.2.2.2, htx⟩ }, rfl⟩
  | cm4LeftEar lf hxEq hEar _ hfEar hOther =>
    exact h_cm4_ear_cap lf hxEq (ownerStep D 1 lf.k0) hEar (Or.inl rfl) hfEar hOther
  | cm4RightEar lf hxEq hEar _ hfEar hOther =>
    exact h_cm4_ear_cap lf hxEq (ownerStep D 2 lf.k0) hEar (Or.inr rfl) hfEar hOther
  | cm4Deg5 lf hxEq _ hAllX =>
    subst hxEq
    have hst := lf.sites_distinct
    have hinj : Function.Injective (fun j : Fin 3 => ownerStep D j.val lf.k0) := fun i j h => by
      dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
      exact Fin.ext ((boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h)
    let arc := (Finset.univ : Finset (Fin 3)).image (fun j => ownerStep D j.val lf.k0)
    have hfBndIn (j : Fin 3) : boundaryEdgeFace D (ownerStep D j.val lf.k0) ∈ lf.faces := by
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h | h | h
      · apply lf.hIncB; unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [h]; change D.boundary.owner (D.boundary.next lf.k0) ∈ (boundaryEdgeFace D lf.k0).val
        exact boundaryEdgeFace_mem_right D lf.k0
      · apply lf.hIncB; unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [h]; exact boundaryEdgeFace_mem_left D (ownerStep D 1 lf.k0)
      · apply lf.hIncC; unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [h]; exact boundaryEdgeFace_mem_left D (ownerStep D 2 lf.k0)
    have hall_ap (j : Fin 3) : boundaryEdgeApex D (ownerStep D j.val lf.k0) = lf.x := by
      have hxIn := hAllX _ (hfBndIn j); rw [boundaryEdgeFace_val] at hxIn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxIn
      have hxI := ShellSites_subset_interior D lf.x_shell
      rcases hxIn with h | h | h
      · exact ((mem_interiorSites_iff D lf.x).mp hxI (h ▸ D.boundary.owner_boundary _)).elim
      · exact ((mem_interiorSites_iff D lf.x).mp hxI (h ▸ D.boundary.owner_boundary _)).elim
      · exact h.symm
    have hDir' : directedBoundaryOf D lf.faces =
        ((Finset.univ : Finset (Fin 3)).image (fun j =>
          (D.boundary.owner (ownerStep D j.val lf.k0),
           D.boundary.owner (D.boundary.next (ownerStep D j.val lf.k0))))) ∪
        {(D.boundary.owner (ownerStep D 3 lf.k0), lf.p), (lf.p, D.boundary.owner lf.k0)} := by
      rw [lf.hDir]; ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · left; exact ⟨⟨0, by decide⟩, rfl⟩
        · left; exact ⟨⟨1, by decide⟩, Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0).symm)⟩
        · left; exact ⟨⟨2, by decide⟩, Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0).symm)⟩
        · right; exact Or.inl rfl
        · right; exact Or.inr rfl
      · rintro (⟨⟨j, hj⟩, rfl⟩ | rfl | rfl)
        · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · left; rfl
          · right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 lf.k0))
          · right; right; left; exact Prod.ext rfl (congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 lf.k0))
        · right; right; right; left; rfl
        · right; right; right; right; rfl
    have harea := ftc_leaf_area_of_dir D lf.k0 (by decide : 1 ≤ 3) (by omega) lf.p_int lf.faces hDir'
    have hpa : VoronoiAdjacent D.center lf.p (D.boundary.owner lf.k0) :=
      adjacent_of_face D lf.f1 hst.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hpq : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 3 lf.k0)) :=
      adjacent_of_face D lf.f4 hst.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    have hshort : chainPolarSpan D 3 lf.k0 ≤ Real.pi := by
      have hub := chainPolarSpan_upper D hT.1 lf.k0 3 (by decide); rw [alphaMax_Q0_eq] at hub
      have hsub : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hsub] at hub
      have h1 := (scaledFootprintHalfAngle_mem D hT.1 lf.k0).2; rw [alphaMax_Q0_eq] at h1
      have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 3 lf.k0)).2; rw [alphaMax_Q0_eq] at h2
      have hα := ftc_ocKConsts_sound.2.2.2.2.1; norm_num [ocAlphaHiK, ocK] at hα
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith only [hub, h1, h2, hα, hpi]
    have hpsi := ftc_twoEdge_chain_psi_bounds D hT lf.k0 (by decide : 1 ≤ 3) (by omega) hpa.symm hpq hshort
    obtain ⟨g1, g4, hg1n, hg4n, htx⟩ := ftc_leaf_ext_tax D hT lf.k0 (by decide : 1 ≤ 3) (by omega) lf.p_int lf.faces hpa.symm hpq hDir'
    refine ⟨{
      x := lf.x, p := lf.p, k0 := lf.k0, hLen := 3, fused := false, kEarOpt := none,
      arc := arc, faces := lf.faces, d := chainPolarSpan D 3 lf.k0,
      v := ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ lf.faces, scaledFaceArea D f) / upperRadius ^ 2,
      hx := hx, hpInt := lf.p_int, hp_ne_x := lf.p_ne_x, hLen_range := Or.inr rfl, hLen_fused := (fun h => by cases h), hArc_eq := rfl,
      hArc_card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
      hFaces_card := lf.hCard, hFaces_ne_univ := hneU lf.faces (by rw [lf.hCard]),
      hFaces_sub := fun f hf z hzf => by
        have hm := lf.hSub f hf hzf
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · left; right; rfl
        · left; left; rfl
        · right; exact ⟨⟨0, by decide⟩, rfl⟩
        · right; exact ⟨⟨1, by decide⟩, rfl⟩
        · right; exact ⟨⟨2, by decide⟩, rfl⟩
        · right; exact ⟨⟨3, by decide⟩, rfl⟩,
      hDir_eq := hDir', hBdry_has_x := fun _ _ f hf _ => hAllX f hf,
      hFace_has_x_or_ear := fun f hf => Or.inl (hAllX f hf),
      hFused_ear := (fun h => by cases h),
      hNonfused_no_ooo := fun _ j hj hooo => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
        have hB : boundaryEdgeApex D (ownerStep D t.val lf.k0) ∈ BoundarySites D := (Finset.mem_filter.mp hooo).2
        rw [hall_ap t] at hB; exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB lf.x_shell,
      hd0 := hpsi.1, hSumA := by dsimp only [arc]; rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]; rfl,
      hAreaEq := rfl,
      hDom := ⟨fun _ => ⟨hpsi.2.1, hpsi.2.2.1⟩, fun h => by cases h⟩,
      hPsi := ⟨fun _ => by rw [harea]; exact hpsi.2.2.2.1, fun h => by cases h⟩,
      hExtTax := fun _ => ⟨g1, g4, hg1n, hg4n, by rw [harea]; exact hpsi.2.2.2.2, htx⟩ }, rfl⟩

/-! #### Double-Pocket `3`-Edge Cap Extraction, Short-Side Bound & Shrinking -/

private lemma ftc_nonneg_of_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t ∧ 0 ≤ f' t) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := fun x hx => by
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hd t ht.1).1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).1.differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht).1).1.deriv]; exact (hd t (interior_subset ht).1).2)
  have h := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rwa [hf0] at h

private lemma ftc_sc_taylor54 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x ∧
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 ∧
    1 - x ^ 2 / 2 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hpow (n : ℕ) (c t : ℝ) :
      HasDerivAt (fun y : ℝ => y ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * t ^ n / c) t := by
    simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) t).div_const c
  have h0 : ∀ t, 0 ≤ t → 0 ≤ 1 - Real.cos t := fun t _ => sub_nonneg.mpr (Real.cos_le_one t)
  have h1 := ftc_nonneg_of_deriv (by simp) fun t ht =>
    ⟨(hasDerivAt_id' t).fun_sub (Real.hasDerivAt_sin t), h0 t ht⟩
  have h2 := ftc_nonneg_of_deriv (by norm_num) fun t ht =>
    ⟨((Real.hasDerivAt_cos t).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub (hpow 1 2 t))).congr_deriv (by push_cast; ring), h1 t ht⟩
  have h3 := ftc_nonneg_of_deriv (by norm_num) fun t ht =>
    ⟨((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_sub (hpow 2 6 t))).congr_deriv (by push_cast; ring), h2 t ht⟩
  have h4 := ftc_nonneg_of_deriv (by norm_num) fun t ht =>
    ⟨(((hasDerivAt_const t (1 : ℝ)).fun_sub (hpow 1 2 t) |>.fun_add (hpow 3 24 t)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by push_cast; ring), h3 t ht⟩
  have h5 := ftc_nonneg_of_deriv (by norm_num) fun t ht =>
    ⟨((((hasDerivAt_id' t).fun_sub (hpow 2 6 t)).fun_add (hpow 4 120 t)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv (by push_cast; ring), h4 t ht⟩
  exact ⟨by linarith only [h3 x hx], by linarith only [h5 x hx], by linarith only [h2 x hx], by linarith only [h4 x hx]⟩

private lemma ftc_sqrt_bounds {v lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ 2 ≤ v) (h2 : v ≤ hi ^ 2) : lo ≤ Real.sqrt v ∧ Real.sqrt v ≤ hi :=
  ⟨by rw [Real.le_sqrt hlo (by nlinarith)]; exact h1,
   Real.sqrt_le_iff.mpr ⟨hhi, h2⟩⟩

private lemma ftc_shortSide_line_half (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {d0 zr sDLo sDHi cDLo cDHi sHLo sHHi cHLo cHHi sqLo sqHi fLo fHi lpLo lpHi
     szLo szHi s4zLo s4zHi bLo bHi L0Lo L0Hi L1Lo L1Hi c0Lo c1Lo LLo LHi cLo lHi : ℝ}
    (hd0_gt : 37 / 200 < d0) (hd0_lt : d0 < 2 * Real.arcsin upperRadius)
    (hzr0 : 0 < zr) (hzr4 : zr < 4) (hzr2 : 2 < zr)
    (hsD : sDLo ≤ Real.sin d0 ∧ Real.sin d0 ≤ sDHi) (hcD : cDLo ≤ Real.cos d0 ∧ Real.cos d0 ≤ cDHi)
    (hsH : sHLo ≤ Real.sin (d0 / 2) ∧ Real.sin (d0 / 2) ≤ sHHi)
    (hcH : cHLo ≤ Real.cos (d0 / 2) ∧ Real.cos (d0 / 2) ≤ cHHi)
    (hsH_nn : 0 ≤ sHLo) (hsq_pos : 0 < sqLo) (hsq_hi : 0 ≤ sqHi)
    (hsq1 : sqLo ^ 2 ≤ upperRadius ^ 2 - sHHi ^ 2) (hsq2 : upperRadius ^ 2 - sHLo ^ 2 ≤ sqHi ^ 2)
    (hfLo_eq : fLo ≤ (cHLo - sqHi) / upperRadius) (hfHi_eq : (cHHi - sqLo) / upperRadius ≤ fHi)
    (hfLo_nn : 0 ≤ fLo)
    (hlpLo_eq : lpLo ≤ sHLo / sqHi) (hlpHi_eq : sHHi / sqLo ≤ lpHi) (hlpLo_nn : 0 ≤ lpLo)
    (hsz_pos : 0 < szLo) (hsz_hi : 0 ≤ szHi) (hsz1 : szLo ^ 2 ≤ zr) (hsz2 : zr ≤ szHi ^ 2)
    (hs4_pos : 0 < s4zLo) (hs4_hi : 0 ≤ s4zHi) (hs41 : s4zLo ^ 2 ≤ 4 * zr - zr ^ 2) (hs42 : 4 * zr - zr ^ 2 ≤ s4zHi ^ 2)
    (hbLo_eq : bLo ≤ 1 / (4 * szHi) + (2 - zr) / (4 * s4zLo))
    (hbHi_eq : 1 / (4 * szLo) + (2 - zr) / (4 * s4zHi) ≤ bHi)
    (hb0 : 0 ≤ bLo) (hb155 : bHi ≤ 155 / 1000)
    (hL0Lo_eq : L0Lo ≤ fLo ^ 2 * (lpLo * sDLo + cDLo) / 2)
    (hL0Hi_eq : fHi ^ 2 * (lpHi * sDHi + cDHi) / 2 ≤ L0Hi)
    (hc0Lo_eq : c0Lo ≤ fLo ^ 2 * sDLo / 2 - L0Hi * d0)
    (hsD_nn : 0 ≤ sDLo) (hcD_nn : 0 ≤ cDLo) (hcD_le1 : cDHi ≤ 1)
    (hL1Lo_eq : L1Lo ≤ fLo ^ 2 * (lpLo * (sDLo - 4 * bHi * (1 - cDLo)) + (cDLo - 4 * bHi * sDHi)) / 2)
    (hL1Hi_eq : fHi ^ 2 * (lpHi * (sDHi - 4 * bLo * (1 - cDHi)) + (cDHi - 4 * bLo * sDLo)) / 2 ≤ L1Hi)
    (hw_nn : 0 ≤ sDLo - 4 * bHi * (1 - cDLo)) (hwp_nn : 0 ≤ cDLo - 4 * bHi * sDHi)
    (hL1_lo_chk : (1 / 2) * M0 ^ 2 * (18395 / 100000) ≤ L1Lo * (37 / 200))
    (hbHi_chk : L1Hi * d0 - fLo ^ 2 * (sDLo - 4 * bHi * (1 - cDLo)) / 2 - (129903 / 100000 - (szHi / 2 + s4zHi / 4 - bLo * zr)) ≤ -c1Lo)
    (hbLo_chk : L1Hi * (37 / 200) - (1 / 2) * M0 ^ 2 * (18394 / 100000) - (129903 / 100000 - 109109 / 100000) ≤ -c1Lo)
    (hLLo_eq : LLo ≤ (L0Lo + L1Lo) / 2) (hLHi_eq : (L0Hi + L1Hi) / 2 ≤ LHi)
    (hLHi_le : LHi ≤ lHi) (hcLo_eq : cLo ≤ (c0Lo + c1Lo) / 2) :
    ∃ L cOrd : ℝ, LLo ≤ L ∧ L ≤ lHi ∧ cLo ≤ cOrd ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
          (1 / 2) * A0 := by
  have hA0_lo : (129903 / 100000 : ℝ) ≤ A0 :=
    (by norm_num [a0Iv, FixedIv.divPosInt, FixedIv.scaleInt, fdivPos, cdivPos, sqrt3Iv, S] :
      (129903 / 100000 : ℝ) ≤ (a0Iv.lo : ℝ) / S).trans a0Iv_contains.1
  have hsM_b := ftc_sc_taylor54 (by norm_num : (0 : ℝ) ≤ 37 / 200)
  have hsM : (18394 / 100000 : ℝ) ≤ Real.sin (37 / 200) ∧ Real.sin (37 / 200) ≤ 18395 / 100000 :=
    ⟨by linarith only [hsM_b.1, (by norm_num : (18394 / 100000 : ℝ) ≤ 37 / 200 - (37 / 200) ^ 3 / 6)],
     by linarith only [hsM_b.2.1, (by norm_num : (37 / 200 : ℝ) - (37 / 200) ^ 3 / 6 + (37 / 200) ^ 5 / 120 ≤ 18395 / 100000)]⟩
  have hdisc1 : sqLo ^ 2 ≤ upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2 := by
    have : Real.sin (d0 / 2) ^ 2 ≤ sHHi ^ 2 := by nlinarith only [hsH.1, hsH.2, hsH_nn]
    linarith only [hsq1, this]
  have hdisc2 : upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2 ≤ sqHi ^ 2 := by
    have : sHLo ^ 2 ≤ Real.sin (d0 / 2) ^ 2 := by nlinarith only [hsH.1, hsH_nn]
    linarith only [hsq2, this]
  have hsq := ftc_sqrt_bounds hsq_pos.le hsq_hi hdisc1 hdisc2
  set f0 := radialRho upperRadius (d0 / 2)
  set lp0 := radialLogDeriv upperRadius (d0 / 2)
  have hf_eq : f0 = (Real.cos (d0 / 2) - Real.sqrt (upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2)) / upperRadius :=
    DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho_eq_cos_sub_sqrt upperRadius (d0 / 2)
  have hf_b : fLo ≤ f0 ∧ f0 ≤ fHi := by
    rw [hf_eq]
    exact ⟨hfLo_eq.trans (div_le_div_of_nonneg_right (by linarith only [hcH.1, hsq.2]) upperRadius_pos.le),
           (div_le_div_of_nonneg_right (by linarith only [hcH.2, hsq.1]) upperRadius_pos.le).trans hfHi_eq⟩
  have hlp_b : lpLo ≤ lp0 ∧ lp0 ≤ lpHi := by
    unfold lp0 radialLogDeriv
    have hlo : sHLo / sqHi ≤ Real.sin (d0 / 2) / Real.sqrt (upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2) :=
      calc sHLo / sqHi ≤ Real.sin (d0 / 2) / sqHi := div_le_div_of_nonneg_right hsH.1 (by linarith only [hsq_pos, hsq.1, hsq.2])
        _ ≤ Real.sin (d0 / 2) / Real.sqrt (upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by linarith only [hsH_nn, hsH.1]) (by linarith only [hsq_pos, hsq.1]) hsq.2
    have hhi : Real.sin (d0 / 2) / Real.sqrt (upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2) ≤ sHHi / sqLo :=
      calc Real.sin (d0 / 2) / Real.sqrt (upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2)
            ≤ sHHi / Real.sqrt (upperRadius ^ 2 - Real.sin (d0 / 2) ^ 2) := div_le_div_of_nonneg_right hsH.2 (by linarith only [hsq_pos, hsq.1])
          _ ≤ sHHi / sqLo := div_le_div_of_nonneg_left (by linarith only [hsH_nn, hsH.1, hsH.2]) hsq_pos hsq.1
    exact ⟨hlpLo_eq.trans hlo, hhi.trans hlpHi_eq⟩
  have hsz := ftc_sqrt_bounds hsz_pos.le hsz_hi hsz1 hsz2
  have hs4 := ftc_sqrt_bounds hs4_pos.le hs4_hi hs41 hs42
  set b := DiskCovering.N30.Lower.Residual.Frontend.Realization.capDeriv zr
  have hb_eq : b = 1 / (4 * Real.sqrt zr) + (2 - zr) / (4 * Real.sqrt (4 * zr - zr ^ 2)) :=
    DiskCovering.N30.Lower.Residual.Frontend.Realization.capDeriv_eq zr
  have hb_b : bLo ≤ b ∧ b ≤ bHi := by
    rw [hb_eq]
    have h1l : 1 / (4 * szHi) ≤ 1 / (4 * Real.sqrt zr) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hsz_pos, hsz.1]) (by linarith only [hsz.2])
    have h1h : 1 / (4 * Real.sqrt zr) ≤ 1 / (4 * szLo) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hsz_pos]) (by linarith only [hsz.1])
    have h2l : (2 - zr) / (4 * s4zLo) ≤ (2 - zr) / (4 * Real.sqrt (4 * zr - zr ^ 2)) := by
      rw [div_le_div_iff₀ (by linarith only [hs4_pos]) (by linarith only [hs4_pos, hs4.1])]
      nlinarith only [hzr2, hs4.1]
    have h2h : (2 - zr) / (4 * Real.sqrt (4 * zr - zr ^ 2)) ≤ (2 - zr) / (4 * s4zHi) := by
      rw [div_le_div_iff₀ (by linarith only [hs4_pos, hs4.1]) (by linarith only [hs4_pos, hs4.1, hs4.2])]
      nlinarith only [hzr2, hs4.2]
    have hhi : 1 / (4 * Real.sqrt zr) + (2 - zr) / (4 * Real.sqrt (4 * zr - zr ^ 2)) ≤
        1 / (4 * szLo) + (2 - zr) / (4 * s4zHi) := by linarith only [h1h, h2h]
    exact ⟨hbLo_eq.trans (by linarith only [h1l, h2l]), hhi.trans hbHi_eq⟩
  have ha_le : DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn zr - b * zr ≤ szHi / 2 + s4zHi / 4 - bLo * zr := by
    rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]
    nlinarith only [hsz.2, hs4.2, hb_b.1, hzr0]
  have hc148_le : DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn (148 / 100) ≤ 109109 / 100000 := by
    rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]
    have h1 := (ftc_sqrt_bounds (by norm_num) (by norm_num) (by norm_num : (121655 / 100000 : ℝ) ^ 2 ≤ 148 / 100) (by norm_num : (148 / 100 : ℝ) ≤ (121656 / 100000) ^ 2)).2
    have h2 := (ftc_sqrt_bounds (by norm_num) (by norm_num) (by norm_num : (193121 / 100000 : ℝ) ^ 2 ≤ 4 * (148 / 100) - (148 / 100) ^ 2) (by norm_num : 4 * (148 / 100 : ℝ) - (148 / 100) ^ 2 ≤ (193122 / 100000) ^ 2)).2
    linarith only [h1, h2]
  set H0 := f0 ^ 2 * Real.sin d0 / 2
  set L0 := f0 ^ 2 * (lp0 * Real.sin d0 + Real.cos d0) / 2
  set w0 := Real.sin d0 - 4 * b * (1 - Real.cos d0)
  set wp0 := Real.cos d0 - 4 * b * Real.sin d0
  set val1 := f0 ^ 2 * w0 / 2
  set L1 := f0 ^ 2 * (lp0 * w0 + wp0) / 2
  have hf2_b : fLo ^ 2 ≤ f0 ^ 2 ∧ f0 ^ 2 ≤ fHi ^ 2 :=
    ⟨by nlinarith only [hfLo_nn, hf_b.1], by nlinarith only [hfLo_nn, hf_b.1, hf_b.2]⟩
  have hL0_b : L0Lo ≤ L0 ∧ L0 ≤ L0Hi := by
    have hm1 : lpLo * sDLo ≤ lp0 * Real.sin d0 := mul_le_mul hlp_b.1 hsD.1 hsD_nn (hlpLo_nn.trans hlp_b.1)
    have hm2 : lp0 * Real.sin d0 ≤ lpHi * sDHi := mul_le_mul hlp_b.2 hsD.2 (hsD_nn.trans hsD.1) (hlpLo_nn.trans (hlp_b.1.trans hlp_b.2))
    have hlo : fLo ^ 2 * (lpLo * sDLo + cDLo) / 2 ≤ L0 :=
      div_le_div_of_nonneg_right (mul_le_mul hf2_b.1 (add_le_add hm1 hcD.1) (add_nonneg (mul_nonneg hlpLo_nn hsD_nn) hcD_nn) (sq_nonneg f0)) (by norm_num)
    have hhi : L0 ≤ fHi ^ 2 * (lpHi * sDHi + cDHi) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hf2_b.2 (add_le_add hm2 hcD.2) (add_nonneg (mul_nonneg (hlpLo_nn.trans hlp_b.1) (hsD_nn.trans hsD.1)) (hcD_nn.trans hcD.1)) (sq_nonneg fHi)) (by norm_num)
    exact ⟨hL0Lo_eq.trans hlo, hhi.trans hL0Hi_eq⟩
  have hH0_ge : fLo ^ 2 * sDLo / 2 ≤ H0 :=
    div_le_div_of_nonneg_right (mul_le_mul hf2_b.1 hsD.1 hsD_nn (sq_nonneg f0)) (by norm_num)
  have hw_b : sDLo - 4 * bHi * (1 - cDLo) ≤ w0 ∧ w0 ≤ sDHi - 4 * bLo * (1 - cDHi) :=
    ⟨by nlinarith only [hsD.1, hcD.1, hb_b.2, hb0, hb_b.1, hcD_le1, hcD.2],
     by nlinarith only [hsD.2, hcD.2, hb_b.1, hb0, hcD_le1]⟩
  have hwp_b : cDLo - 4 * bHi * sDHi ≤ wp0 ∧ wp0 ≤ cDHi - 4 * bLo * sDLo :=
    ⟨by nlinarith only [hcD.1, hsD.2, hb_b.2, hb0, hb_b.1, hsD_nn, hsD.1],
     by nlinarith only [hcD.2, hsD.1, hb_b.1, hb0, hsD_nn]⟩
  have hL1_b : L1Lo ≤ L1 ∧ L1 ≤ L1Hi := by
    have hm1 : lpLo * (sDLo - 4 * bHi * (1 - cDLo)) ≤ lp0 * w0 := mul_le_mul hlp_b.1 hw_b.1 hw_nn (hlpLo_nn.trans hlp_b.1)
    have hm2 : lp0 * w0 ≤ lpHi * (sDHi - 4 * bLo * (1 - cDHi)) := mul_le_mul hlp_b.2 hw_b.2 (hw_nn.trans hw_b.1) (hlpLo_nn.trans (hlp_b.1.trans hlp_b.2))
    have hlo : fLo ^ 2 * (lpLo * (sDLo - 4 * bHi * (1 - cDLo)) + (cDLo - 4 * bHi * sDHi)) / 2 ≤ L1 :=
      div_le_div_of_nonneg_right (mul_le_mul hf2_b.1 (add_le_add hm1 hwp_b.1) (add_nonneg (mul_nonneg hlpLo_nn hw_nn) hwp_nn) (sq_nonneg f0)) (by norm_num)
    have hhi : L1 ≤ fHi ^ 2 * (lpHi * (sDHi - 4 * bLo * (1 - cDHi)) + (cDHi - 4 * bLo * sDLo)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hf2_b.2 (add_le_add hm2 hwp_b.2) (add_nonneg (mul_nonneg (hlpLo_nn.trans hlp_b.1) (hw_nn.trans hw_b.1)) (hwp_nn.trans hwp_b.1)) (sq_nonneg fHi)) (by norm_num)
    exact ⟨hL1Lo_eq.trans hlo, hhi.trans hL1Hi_eq⟩
  have hval1_ge : fLo ^ 2 * (sDLo - 4 * bHi * (1 - cDLo)) / 2 ≤ val1 :=
    div_le_div_of_nonneg_right (mul_le_mul hf2_b.1 hw_b.1 hw_nn (sq_nonneg f0)) (by norm_num)
  have hL1_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ L1 * (37 / 200) := by
    have hM2 : 0 ≤ M0 ^ 2 := sq_nonneg M0
    nlinarith only [hL1_lo_chk, hL1_b.1, hsM.2, hM2]
  have hord0 : ∀ j : Fin D.B, L0 * scaledPolarGap D j + (H0 - L0 * d0) ≤
      scaledSectorArea D j / upperRadius ^ 2 := fun j => by
    have hsec := threeEdgeH_le_scaledSectorArea D hT.1 j
    have hsin_lt : Real.sin (d0 / 2) ^ 2 < upperRadius ^ 2 := by
      have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (show -(Real.pi / 2) ≤ d0 / 2 by linarith only [Real.pi_pos, hd0_gt])
        (Real.arcsin_le_pi_div_two upperRadius) (by linarith only [hd0_lt])
      rw [Real.sin_arcsin (by linarith only [upperRadius_pos]) upperRadius_lt_one.le] at hsin
      have hnn : 0 ≤ Real.sin (d0 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hd0_gt])
        (by linarith only [Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos, hd0_lt])
      exact sq_lt_sq' (by linarith only [hnn, upperRadius_pos]) hsin
    have ht := DiskCovering.N30.Lower.Residual.Frontend.Realization.convex_tangent_le DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeH_convexOn
      ⟨by linarith only [hd0_gt], hd0_lt⟩
      (DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.hasDerivAt_threeEdgeH upperRadius_pos.ne' hsin_lt)
      ⟨((lemma_B4_ccw_order D hT.1).2.2.1 j).le, by
        have hb1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
        have hb2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
        have hb3 := (lemma_B3_scaled D hT.1 j).2
        rw [alphaMax_Q0_eq] at hb1 hb2; linarith only [hb1, hb2, hb3]⟩
    have hH_val : threeEdgeH upperRadius d0 = H0 := by unfold threeEdgeH H0 f0; ring
    have hL_val : (1 / 2 : ℝ) * radialRho upperRadius (d0 / 2) ^ 2 *
        (Real.cos d0 + Real.sin d0 * radialLogDeriv upperRadius (d0 / 2)) = L0 := by
      dsimp only [L0, f0, lp0]; ring
    rw [hH_val, hL_val] at ht; linarith only [hsec, ht]
  have hord1 : ∀ j : Fin D.B, L1 * scaledPolarGap D j + c1Lo ≤
      (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := fun j => by
    have hL_eq : DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdDeriv b d0 = L1 := by
      unfold DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdDeriv; dsimp only [L1, f0, lp0, w0, wp0]; ring
    have hV_eq : DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdFn b d0 = val1 := by
      unfold DiskCovering.N30.Lower.Residual.Frontend.Realization.taxedOrdFn; dsimp only [val1, f0, w0]; ring
    have h := ordinary_edge_taxed_lower D hT.1 j ⟨hzr0, hzr4⟩ ⟨hd0_gt, hd0_lt⟩
      (hb0.trans hb_b.1) (hb_b.2.trans hb155) (hL_eq.symm ▸ hL1_lo)
    dsimp only at h; rw [hL_eq, hV_eq] at h
    have h1 : L1 * d0 - val1 - (A0 - (DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn zr - b * zr)) ≤ -c1Lo := by
      have hmul : L1 * d0 ≤ L1Hi * d0 := mul_le_mul_of_nonneg_right hL1_b.2 (by linarith only [hd0_gt])
      linarith only [hbHi_chk, hmul, hval1_ge, hA0_lo, ha_le]
    have h2 : L1 * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn (148 / 100)) ≤ -c1Lo := by
      have hmul : L1 * (37 / 200) ≤ L1Hi * (37 / 200) := mul_le_mul_of_nonneg_right hL1_b.2 (by norm_num)
      have hMs : M0 ^ 2 * (18394 / 100000) ≤ M0 ^ 2 * Real.sin (37 / 200) := mul_le_mul_of_nonneg_left hsM.1 (sq_nonneg M0)
      linarith only [hbLo_chk, hmul, hMs, hA0_lo, hc148_le]
    have hmax := max_le h1 h2
    linarith only [h, hmax]
  refine ⟨(L0 + L1) / 2, ((H0 - L0 * d0) + c1Lo) / 2,
    by linarith only [hLLo_eq, hL0_b.1, hL1_b.1],
    by linarith only [hLHi_eq, hLHi_le, hL0_b.2, hL1_b.2],
    by nlinarith only [hcLo_eq, hc0Lo_eq, hH0_ge, hL0_b.2, hd0_gt],
    fun j => ?_⟩
  have h0 := hord0 j; have h1 := hord1 j
  have hsplit : (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
      (1 / 2) * A0 =
      ((scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 +
       scaledSectorArea D j / upperRadius ^ 2) / 2 := by ring
  rw [hsplit]; linarith only [h0, h1]

private lemma ftc_alpha_gt_20 : (399 / 1000 : ℝ) < 2 * Real.arcsin upperRadius := by
  have h := alpha30Iv_contains
  have hlo : (399 / 1000 : ℝ) < 2 * ((alpha30Iv.lo : ℝ) / S) := by norm_num [alpha30Iv, S]
  linarith only [hlo, h.1]

private lemma ftcShortSideG5_line (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ L cOrd : ℝ, (1389553 / 100000 : ℝ) ≤ L ∧ L ≤ (ocGroupLHiK 5 : ℝ) / ocK ∧
      (-231707 / 100000 : ℝ) ≤ cOrd ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
          (1 / 2) * A0 := by
  have hD := ftc_sc_taylor54 (by norm_num : (0 : ℝ) ≤ 399 / 1000)
  have hH := ftc_sc_taylor54 (by norm_num : (0 : ℝ) ≤ 399 / 2000)
  have hU : upperRadius = 218039432 / 1000000000 := by unfold upperRadius upperRadiusQ; norm_num
  exact ftc_shortSide_line_half D hT (d0 := 399 / 1000) (zr := 255 / 100)
    (sDLo := 38841 / 100000) (sDHi := 38850 / 100000) (cDLo := 92039 / 100000) (cDHi := 92146 / 100000)
    (sHLo := 19817 / 100000) (sHHi := 19818 / 100000) (cHLo := 98009 / 100000) (cHHi := 98017 / 100000)
    (sqLo := 9091 / 100000) (sqHi := 9094 / 100000) (fLo := 407793 / 100000) (fHi := 407844 / 100000)
    (lpLo := 217912 / 100000) (lpHi := 217996 / 100000)
    (szLo := 159687 / 100000) (szHi := 159688 / 100000) (s4zLo := 192288 / 100000) (s4zHi := 192289 / 100000)
    (bLo := 8504 / 100000) (bHi := 8505 / 100000)
    (L0Lo := 1469036 / 100000) (L0Hi := 1470729 / 100000)
    (L1Lo := 1310070 / 100000) (L1Hi := 1312408 / 100000)
    (c0Lo := -263868 / 100000) (c1Lo := -199545 / 100000)
    (LLo := 1389553 / 100000) (LHi := 1391569 / 100000) (cLo := -231707 / 100000)
    (lHi := (ocGroupLHiK 5 : ℝ) / ocK)
    (by norm_num) ftc_alpha_gt_20 (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith only [hD.1, (by norm_num : (38841/100000 : ℝ) ≤ 399/1000 - (399/1000)^3/6)],
     by linarith only [hD.2.1, (by norm_num : (399/1000 : ℝ) - (399/1000)^3/6 + (399/1000)^5/120 ≤ 38850/100000)]⟩
    ⟨by linarith only [hD.2.2.1, (by norm_num : (92039/100000 : ℝ) ≤ 1 - (399/1000)^2/2)],
     by linarith only [hD.2.2.2, (by norm_num : (1 : ℝ) - (399/1000)^2/2 + (399/1000)^4/24 ≤ 92146/100000)]⟩
    ⟨by linarith only [hH.1, (by norm_num : (19817/100000 : ℝ) ≤ 399/2000 - (399/2000)^3/6)],
     by linarith only [hH.2.1, (by norm_num : (399/2000 : ℝ) - (399/2000)^3/6 + (399/2000)^5/120 ≤ 19818/100000)]⟩
    ⟨by linarith only [hH.2.2.1, (by norm_num : (98009/100000 : ℝ) ≤ 1 - (399/2000)^2/2)],
     by linarith only [hH.2.2.2, (by norm_num : (1 : ℝ) - (399/2000)^2/2 + (399/2000)^4/24 ≤ 98017/100000)]⟩
    (by norm_num) (by norm_num) (by norm_num) (by rw [hU]; norm_num) (by rw [hU]; norm_num)
    (by rw [hU]; norm_num) (by rw [hU]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold M0 Q0; rw [hU]; norm_num) (by norm_num) (by unfold M0 Q0; rw [hU]; norm_num)
    (by norm_num) (by norm_num) (by norm_num [ocGroupLHiK, ocK]) (by norm_num)

private lemma ftcShortSideG6_line (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ L cOrd : ℝ, (1063954 / 100000 : ℝ) ≤ L ∧ L ≤ (ocGroupLHiK 6 : ℝ) / ocK ∧
      (-105843 / 100000 : ℝ) ≤ cOrd ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
          (1 / 2) * A0 := by
  have hD := ftc_sc_taylor54 (by norm_num : (0 : ℝ) ≤ 369 / 1000)
  have hH := ftc_sc_taylor54 (by norm_num : (0 : ℝ) ≤ 369 / 2000)
  have hU : upperRadius = 218039432 / 1000000000 := by unfold upperRadius upperRadiusQ; norm_num
  exact ftc_shortSide_line_half D hT (d0 := 369 / 1000) (zr := 215 / 100)
    (sDLo := 36062 / 100000) (sDHi := 36069 / 100000) (cDLo := 93191 / 100000) (cDHi := 93270 / 100000)
    (sHLo := 18345 / 100000) (sHHi := 18346 / 100000) (cHLo := 98297 / 100000) (cHHi := 98303 / 100000)
    (sqLo := 11782 / 100000) (sqHi := 11785 / 100000) (fLo := 396772 / 100000) (fHi := 396814 / 100000)
    (lpLo := 155663 / 100000) (lpHi := 155713 / 100000)
    (szLo := 146628 / 100000) (szHi := 146629 / 100000) (s4zLo := 199436 / 100000) (s4zHi := 199437 / 100000)
    (bLo := 15169 / 100000) (bHi := 15170 / 100000)
    (L0Lo := 1175406 / 100000) (L0Hi := 1176505 / 100000)
    (L1Lo := 952502 / 100000) (L1Hi := 954174 / 100000)
    (c0Lo := -150273 / 100000) (c1Lo := -61412 / 100000)
    (LLo := 1063954 / 100000) (LHi := 1065340 / 100000) (cLo := -105843 / 100000)
    (lHi := (ocGroupLHiK 6 : ℝ) / ocK)
    (by norm_num) (by linarith only [ftc_alpha_gt_20]) (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith only [hD.1, (by norm_num : (36062/100000 : ℝ) ≤ 369/1000 - (369/1000)^3/6)],
     by linarith only [hD.2.1, (by norm_num : (369/1000 : ℝ) - (369/1000)^3/6 + (369/1000)^5/120 ≤ 36069/100000)]⟩
    ⟨by linarith only [hD.2.2.1, (by norm_num : (93191/100000 : ℝ) ≤ 1 - (369/1000)^2/2)],
     by linarith only [hD.2.2.2, (by norm_num : (1 : ℝ) - (369/1000)^2/2 + (369/1000)^4/24 ≤ 93270/100000)]⟩
    ⟨by linarith only [hH.1, (by norm_num : (18345/100000 : ℝ) ≤ 369/2000 - (369/2000)^3/6)],
     by linarith only [hH.2.1, (by norm_num : (369/2000 : ℝ) - (369/2000)^3/6 + (369/2000)^5/120 ≤ 18346/100000)]⟩
    ⟨by linarith only [hH.2.2.1, (by norm_num : (98297/100000 : ℝ) ≤ 1 - (369/2000)^2/2)],
     by linarith only [hH.2.2.2, (by norm_num : (1 : ℝ) - (369/2000)^2/2 + (369/2000)^4/24 ≤ 98303/100000)]⟩
    (by norm_num) (by norm_num) (by norm_num) (by rw [hU]; norm_num) (by rw [hU]; norm_num)
    (by rw [hU]; norm_num) (by rw [hU]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold M0 Q0; rw [hU]; norm_num) (by norm_num) (by unfold M0 Q0; rw [hU]; norm_num)
    (by norm_num) (by norm_num) (by norm_num [ocGroupLHiK, ocK]) (by norm_num)

private lemma ftcShortSideG7_line (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ L cOrd : ℝ, (926235 / 100000 : ℝ) ≤ L ∧ L ≤ (ocGroupLHiK 7 : ℝ) / ocK ∧
      (-56647 / 100000 : ℝ) ≤ cOrd ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
          (1 / 2) * A0 := by
  have hD := ftc_sc_taylor54 (by norm_num : (0 : ℝ) ≤ 339 / 1000)
  have hH := ftc_sc_taylor54 (by norm_num : (0 : ℝ) ≤ 339 / 2000)
  have hU : upperRadius = 218039432 / 1000000000 := by unfold upperRadius upperRadiusQ; norm_num
  exact ftc_shortSide_line_half D hT (d0 := 339 / 1000) (zr := 215 / 100)
    (sDLo := 33250 / 100000) (sDHi := 33255 / 100000) (cDLo := 94253 / 100000) (cDHi := 94309 / 100000)
    (sHLo := 16868 / 100000) (sHHi := 16869 / 100000) (cHLo := 98563 / 100000) (cHHi := 98567 / 100000)
    (sqLo := 13814 / 100000) (sqHi := 13817 / 100000) (fLo := 388672 / 100000) (fHi := 388705 / 100000)
    (lpLo := 122081 / 100000) (lpHi := 122116 / 100000)
    (szLo := 146628 / 100000) (szHi := 146629 / 100000) (s4zLo := 199436 / 100000) (s4zHi := 199437 / 100000)
    (bLo := 15169 / 100000) (bHi := 15170 / 100000)
    (L0Lo := 1018523 / 100000) (L0Hi := 1019254 / 100000)
    (L1Lo := 833948 / 100000) (L1Hi := 834987 / 100000)
    (c0Lo := -94381 / 100000) (c1Lo := -18912 / 100000)
    (LLo := 926235 / 100000) (LHi := 927121 / 100000) (cLo := -56647 / 100000)
    (lHi := (ocGroupLHiK 7 : ℝ) / ocK)
    (by norm_num) (by linarith only [ftc_alpha_gt_20]) (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith only [hD.1, (by norm_num : (33250/100000 : ℝ) ≤ 339/1000 - (339/1000)^3/6)],
     by linarith only [hD.2.1, (by norm_num : (339/1000 : ℝ) - (339/1000)^3/6 + (339/1000)^5/120 ≤ 33255/100000)]⟩
    ⟨by linarith only [hD.2.2.1, (by norm_num : (94253/100000 : ℝ) ≤ 1 - (339/1000)^2/2)],
     by linarith only [hD.2.2.2, (by norm_num : (1 : ℝ) - (339/1000)^2/2 + (339/1000)^4/24 ≤ 94309/100000)]⟩
    ⟨by linarith only [hH.1, (by norm_num : (16868/100000 : ℝ) ≤ 339/2000 - (339/2000)^3/6)],
     by linarith only [hH.2.1, (by norm_num : (339/2000 : ℝ) - (339/2000)^3/6 + (339/2000)^5/120 ≤ 16869/100000)]⟩
    ⟨by linarith only [hH.2.2.1, (by norm_num : (98563/100000 : ℝ) ≤ 1 - (339/2000)^2/2)],
     by linarith only [hH.2.2.2, (by norm_num : (1 : ℝ) - (339/2000)^2/2 + (339/2000)^4/24 ≤ 98567/100000)]⟩
    (by norm_num) (by norm_num) (by norm_num) (by rw [hU]; norm_num) (by rw [hU]; norm_num)
    (by rw [hU]; norm_num) (by rw [hU]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold M0 Q0; rw [hU]; norm_num) (by norm_num) (by unfold M0 Q0; rw [hU]; norm_num)
    (by norm_num) (by norm_num) (by norm_num [ocGroupLHiK, ocK]) (by norm_num)

private lemma ftc_shortSide_budget_check {gid B m' : Nat} {L_lo c_lo : ℝ} {tgtM : Int}
    (hgid : gid = 5 ∧ B = 16 ∧ 1 ≤ m' ∧ m' ≤ 6 ∧ L_lo = 1389553 / 100000 ∧ c_lo = -231707 / 100000 ∨
            gid = 6 ∧ B = 17 ∧ 1 ≤ m' ∧ m' ≤ 7 ∧ L_lo = 1063954 / 100000 ∧ c_lo = -105843 / 100000 ∨
            gid = 7 ∧ B = 18 ∧ 1 ≤ m' ∧ m' ≤ 8 ∧ L_lo = 926235 / 100000 ∧ c_lo = -56647 / 100000 ∨
            gid = 7 ∧ B = 19 ∧ 1 ≤ m' ∧ m' ≤ 9 ∧ L_lo = 926235 / 100000 ∧ c_lo = -56647 / 100000)
    (hlk : ocLookupTgt gid 3 (min m' 6) = some tgtM) :
    ((51 - B - m' : ℕ) : ℝ) * A0 - ((B - m' : ℕ) : ℝ) * c_lo - 2 * Real.pi * L_lo <
      (tgtM : ℝ) / 1000 + 7 / 20 := by
  have hA0_hi : A0 ≤ 129904 / 100000 :=
    a0Iv_contains.2.trans (by norm_num [a0Iv, FixedIv.divPosInt, FixedIv.scaleInt, fdivPos, cdivPos, sqrt3Iv, S])
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hstep : ∀ (f n : ℕ) (L0 c0 : ℝ) (t : Int), 0 ≤ L0 →
      (f : ℝ) * (129904 / 100000) - (n : ℝ) * c0 - 2 * 3.1415 * L0 < (t : ℝ) / 1000 + 7 / 20 →
      (f : ℝ) * A0 - (n : ℝ) * c0 - 2 * Real.pi * L0 < (t : ℝ) / 1000 + 7 / 20 :=
    fun f n L0 c0 t hL0 h => by nlinarith only [hA0_hi, hpi, hL0, h]
  rcases hgid with ⟨rfl, rfl, h1, h2, rfl, rfl⟩ | ⟨rfl, rfl, h1, h2, rfl, rfl⟩ |
                   ⟨rfl, rfl, h1, h2, rfl, rfl⟩ | ⟨rfl, rfl, h1, h2, rfl, rfl⟩
  · interval_cases m' <;> (have := Option.some.inj (by simpa [ocLookupTgt, ocGroupRows] using hlk); subst this; exact hstep _ _ _ _ _ (by norm_num) (by norm_num))
  · interval_cases m' <;> (have := Option.some.inj (by simpa [ocLookupTgt, ocGroupRows] using hlk); subst this; exact hstep _ _ _ _ _ (by norm_num) (by norm_num))
  · interval_cases m' <;> (have := Option.some.inj (by simpa [ocLookupTgt, ocGroupRows] using hlk); subst this; exact hstep _ _ _ _ _ (by norm_num) (by norm_num))
  · interval_cases m' <;> (have := Option.some.inj (by simpa [ocLookupTgt, ocGroupRows] using hlk); subst this; exact hstep _ _ _ _ _ (by norm_num) (by norm_num))

private lemma ftc_outer_edge_not_swap_in_dir (D : RadialStrictVoronoiCover 30 radius)
    (S : Finset D.Face) {e : Fin D.m × Fin D.m}
    (heS : e ∈ directedBoundaryOf D S) (hout : e.swap ∈ outerEdges D.boundary) : False := by
  obtain ⟨f, _, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp heS).1
  rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hout
  exact (Finset.mem_filter.mp hout).2 (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, by simpa [Prod.swap_swap] using hfdir⟩)

private lemma ftc_zmod2_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact (h rfl).elim

private lemma ftc_zmod2_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

private lemma ftc_edge_half_tax_three_faces (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {a : Fin D.B} {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (h1 : (u, D.boundary.owner a) ∈ directedBoundaryOf D S)
    (h2 : (v, u) ∈ directedBoundaryOf D S)
    (h3 : (D.boundary.owner (ownerStep D m a), v) ∈ directedBoundaryOf D S) :
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D u
    let p2 := scaledCenter D v
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    ∃ g1 g2 g3 : D.Face,
      g1 ∈ Finset.univ \ S ∧ g2 ∈ Finset.univ \ S ∧ g3 ∈ Finset.univ \ S ∧
      D.boundary.owner a ∈ g1.val ∧ u ∈ g1.val ∧
      u ∈ g2.val ∧ v ∈ g2.val ∧
      v ∈ g3.val ∧ D.boundary.owner (ownerStep D m a) ∈ g3.val ∧
      ¬ (g1 = g2 ∧ g2 = g3) ∧
      (∀ (T : Finset D.Face) (tx : D.Face → ℝ),
        (∀ f ∈ T, 0 ≤ tx f) →
        (g1 ∈ T ∧ g2 ∈ T ∧ g3 ∈ T) →
        (∀ g ∈ ({g1, g2, g3} : Finset D.Face),
          (1 / 2) * ((if g = g1 then edgeFaceTax (length (vsub p1 p0) / upperRadius) else 0) +
            (if g = g2 then edgeFaceTax (length (vsub p2 p1) / upperRadius) else 0) +
            (if g = g3 then edgeFaceTax (length (vsub p3 p2) / upperRadius) else 0)) ≤
          A0 - scaledFaceArea D g / upperRadius ^ 2)) := by
  intro p0 p1 p2 p3
  have hpartner : ∀ (x y : Fin D.m) (hxy : VoronoiAdjacent D.center x y)
      (hI : x ∈ D.interiorSites ∨ y ∈ D.interiorSites)
      (hmem : (y, x) ∈ directedBoundaryOf D S),
      ∃ g ∈ Finset.univ \ S, x ∈ g.val ∧ y ∈ g.val := fun x y hxy hI hmem => by
    obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmem).1
    have hno := (Finset.mem_filter.mp hmem).2
    obtain ⟨_, _, hfy, hfx, _⟩ := directed_edge_owners D.normalizedCover f hfdir
    obtain ⟨g, hgn, hgx, hgy⟩ : ∃ g : D.Face, g ≠ f ∧ x ∈ g.val ∧ y ∈ g.val := by
      rcases hI with hxI | hyI
      · exact interior_edge_second_face_of_mem D hxI f hfx hfy hxy.1
      · obtain ⟨g, hgn, hgy', hgx'⟩ := interior_edge_second_face_of_mem D hyI f hfy hfx hxy.1.symm
        exact ⟨g, hgn, hgx', hgy'⟩
    have hgdir : (x, y) ∈ directedEdges (positiveTriangle g) := by
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
        (positiveTriangle_valid D.normalizedCover g) x y).mpr
        ⟨hxy.1, (positiveTriangle_vertices g).symm ▸ hgx, (positiveTriangle_vertices g).symm ▸ hgy⟩ with h | h
      · exact h
      · exact (hgn (directed_edge_unique D.normalizedCover g f (y, x) h hfdir)).elim
    exact ⟨g, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hgS => hno (Finset.mem_biUnion.mpr ⟨g, hgS, hgdir⟩)⟩, hgx, hgy⟩
  obtain ⟨g1, hg1, hg1a, hg1u⟩ := hpartner _ _ hadj1 (Or.inr huInt) h1
  obtain ⟨g2, hg2, hg2u, hg2v⟩ := hpartner _ _ hadj2 (Or.inl huInt) h2
  obtain ⟨g3, hg3, hg3v, hg3b⟩ := hpartner _ _ hadj3 (Or.inl hvInt) h3
  have hB7 := seven_le_boundary D
  have hne_ab : D.boundary.owner a ≠ D.boundary.owner (ownerStep D m a) := fun h => by
    have hsh := D.owner_injective h
    rw [ownerStep_eq_boundaryShift] at hsh
    have h0 : (0 : ℕ) = m := (boundaryShift_eq_iff D a (by omega) hmB).mp
      ((boundaryShift_zero D a).trans hsh)
    omega
  have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
  have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
  have hnot_all : ¬ (g1 = g2 ∧ g2 = g3) := by
    rintro ⟨h12, h23⟩
    have hg2_eq : g2 = g1 := h12.symm
    have hg3_eq : g3 = g1 := (h12.trans h23).symm
    rw [hg2_eq] at hg2v; rw [hg3_eq] at hg3b
    have hsub : ({D.boundary.owner a, u, v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)) ⊆ g1.val := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    have h4 : ({D.boundary.owner a, u, v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hadj1.1, fun h => hvNotB (h ▸ D.boundary.owner_boundary a), hne_ab⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨huv, fun h => huNotB (h ▸ D.boundary.owner_boundary _)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]
          exact fun h => hvNotB (h ▸ D.boundary.owner_boundary _)),
        Finset.card_singleton]
    have hg3' : g1.val.card = 3 := g1.card; omega
  have hle : ∀ (g : D.Face) (x y : Fin D.m) (hxy : VoronoiAdjacent D.center x y),
      x ∈ g.val → y ∈ g.val →
      edgeFaceTax (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ≤
      A0 - scaledFaceArea D g / upperRadius ^ 2 := fun g x y hxy hx hy => by
    have hc := scaledFaceArea_div_U_sq_le_capFn D hT.1 g hxy.1 hx hy
    have hsq : sqDist (scaledCenter D x) (scaledCenter D y) / upperRadius ^ 2 =
        (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ^ 2 := by
      rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
    rw [hsq] at hc; unfold edgeFaceTax; linarith
  have hq1_le := hle g1 _ _ hadj1 hg1a hg1u
  have hq2_le := hle g2 _ _ hadj2 hg2u hg2v
  have hq3_le := hle g3 _ _ hadj3 hg3v hg3b
  have hq1_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le)
  have hq2_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le)
  have hq3_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj3).le)
  have hF_nn : ∀ f : D.Face, 0 ≤ A0 - scaledFaceArea D f / upperRadius ^ 2 :=
    fun f => sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
  refine ⟨g1, g2, g3, hg1, hg2, hg3, hg1a, hg1u, hg2u, hg2v, hg3v, hg3b, hnot_all, ?_⟩
  intro _ _ _ _ g hg
  dsimp only [p0, p1, p2, p3] at *
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with hge | hge | hge
  · subst hge
    by_cases h12 : g = g2
    · have h13 : g ≠ g3 := fun h => hnot_all ⟨h12, h12.symm.trans h⟩
      rw [ite_eq_left rfl, ite_eq_left h12, ite_eq_right h13]; rw [← h12] at hq2_le; linarith only [hq1_le, hq2_le]
    · by_cases h13 : g = g3
      · rw [ite_eq_left rfl, ite_eq_right h12, ite_eq_left h13]; rw [← h13] at hq3_le; linarith only [hq1_le, hq3_le]
      · rw [ite_eq_left rfl, ite_eq_right h12, ite_eq_right h13]; linarith only [hq1_le, hq1_nn]
  · subst hge
    by_cases h21 : g = g1
    · have h23 : g ≠ g3 := fun h => hnot_all ⟨h21.symm, h⟩
      rw [ite_eq_left h21, ite_eq_left rfl, ite_eq_right h23]; rw [← h21] at hq1_le; linarith only [hq1_le, hq2_le]
    · by_cases h23 : g = g3
      · rw [ite_eq_right h21, ite_eq_left rfl, ite_eq_left h23]; rw [← h23] at hq3_le; linarith only [hq2_le, hq3_le]
      · rw [ite_eq_right h21, ite_eq_left rfl, ite_eq_right h23]; linarith only [hq2_le, hq2_nn]
  · subst hge
    by_cases h31 : g = g1
    · have h32 : g ≠ g2 := fun h => hnot_all ⟨h31.symm.trans h, h.symm⟩
      rw [ite_eq_left h31, ite_eq_right h32, ite_eq_left rfl]; rw [← h31] at hq1_le; linarith only [hq1_le, hq3_le]
    · by_cases h32 : g = g2
      · rw [ite_eq_right h31, ite_eq_left h32, ite_eq_left rfl]; rw [← h32] at hq2_le; linarith only [hq2_le, hq3_le]
      · rw [ite_eq_right h31, ite_eq_right h32, ite_eq_left rfl]; linarith only [hq3_le, hq3_nn]

private lemma ftc_dir_compl_three_edge (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {m : ℕ} (_hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites)
    (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)}) :
    let a' := ownerStep D m a
    let m' := D.B - m
    directedBoundaryOf D (Finset.univ \ S) =
      ((Finset.univ : Finset (Fin m')).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a'),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a'))))) ∪
      {(D.boundary.owner (ownerStep D m' a'), u), (u, v), (v, D.boundary.owner a')} := by
  intro a' m'
  let S' := Finset.univ \ S
  have hB7 := seven_le_boundary D
  have hstep_back : ownerStep D m' a' = a := by
    dsimp only [a', m']; rw [ownerStep_add, show m + (D.B - m) = D.B by omega]
    apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hfull := full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
  have hdir_ch : ∀ e : Fin D.m × Fin D.m, e ∈ directedBoundaryOf D S' ↔
      (e ∈ outerEdges D.boundary ∧ e ∉ directedBoundaryOf D S) ∨
      e ∈ ({(D.boundary.owner a, u), (u, v), (v, D.boundary.owner a')} : Finset _) := by
    intro e; constructor
    · intro he
      obtain ⟨f, hfS', hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
      have hnoS' := (Finset.mem_filter.mp he).2
      by_cases hrev : ∃ g ∈ S, e.swap ∈ directedEdges (positiveTriangle g)
      · right; obtain ⟨g, hgS, hgdir⟩ := hrev
        have hsw : e.swap ∈ directedBoundaryOf D S :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g, hgS, hgdir⟩, fun h => by
            obtain ⟨h', hh'S, hh'dir⟩ := Finset.mem_biUnion.mp h
            rw [Prod.swap_swap] at hh'dir
            exact (Finset.mem_sdiff.mp hfS').2 ((directed_edge_unique D.normalizedCover f h' e hfdir hh'dir) ▸ hh'S)⟩
        rw [hDir] at hsw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hsw
        rcases hsw with ⟨t, ht⟩ | h | h | h
        · exact (ftc_outer_edge_not_swap_in_dir D S' he
            (Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, ht⟩)).elim
        · rw [show e = (v, D.boundary.owner a') from Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)]; simp
        · rw [show e = (u, v) from Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)]; simp
        · rw [show e = (D.boundary.owner a, u) from Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)]; simp
      · left; refine ⟨?_, fun h => by
          obtain ⟨g, hgS, hgdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
          exact (Finset.mem_sdiff.mp hfS').2 ((directed_edge_unique D.normalizedCover f g e hfdir hgdir) ▸ hgS)⟩
        rw [← hfull]; refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hfdir⟩, fun h => ?_⟩
        obtain ⟨g, _, hgdir⟩ := Finset.mem_biUnion.mp h
        by_cases hgS : g ∈ S
        · exact hrev ⟨g, hgS, hgdir⟩
        · exact hnoS' (Finset.mem_biUnion.mpr ⟨g, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgS⟩, hgdir⟩)
    · rintro (⟨hout, hnotS⟩ | h)
      · rw [← hfull] at hout
        obtain ⟨f, _, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hout).1
        have hnoAll := (Finset.mem_filter.mp hout).2
        have hfNotS : f ∉ S := fun hfS => hnotS (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨f, hfS, hfdir⟩, fun h => by
            obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp h
            exact hnoAll (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hg⟩)⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfNotS⟩, hfdir⟩,
          fun h => by obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp h
                      exact hnoAll (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hg⟩)⟩
      · have hmem : e.swap ∈ directedBoundaryOf D S := by
          rw [hDir]; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> simp [a']
        obtain ⟨g, hgS, hgdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmem).1
        have hnoS := (Finset.mem_filter.mp hmem).2; rw [Prod.swap_swap] at hnoS
        have hadj := directedBoundaryOf_adjacent D hmem
        have hInt : e.1 ∈ D.interiorSites ∨ e.2 ∈ D.interiorSites := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact Or.inr huInt
          · exact Or.inl huInt
          · exact Or.inl hvInt
        obtain ⟨_, _, hg2m, hg1m, _⟩ := directed_edge_owners D.normalizedCover g hgdir
        obtain ⟨f, hfn, hf1, hf2⟩ : ∃ f : D.Face, f ≠ g ∧ e.1 ∈ f.val ∧ e.2 ∈ f.val := by
          rcases hInt with h1' | h2'
          · exact interior_edge_second_face_of_mem D h1' g hg1m hg2m hadj.1.symm
          · obtain ⟨f, hfn', hf2', hf1'⟩ := interior_edge_second_face_of_mem D h2' g hg2m hg1m hadj.1
            exact ⟨f, hfn', hf1', hf2'⟩
        have hfdir : e ∈ directedEdges (positiveTriangle f) := by
          rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
            (positiveTriangle_valid D.normalizedCover f) e.1 e.2).mpr
            ⟨hadj.1.symm, (positiveTriangle_vertices f).symm ▸ hf1, (positiveTriangle_vertices f).symm ▸ hf2⟩ with h1' | h1'
          · exact h1'
          · exact (hfn (directed_edge_unique D.normalizedCover f g e.swap h1' hgdir)).elim
        have hfNotS : f ∉ S := fun hfS => hnoS (Finset.mem_biUnion.mpr ⟨f, hfS, hfdir⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfNotS⟩, hfdir⟩,
          fun h' => by obtain ⟨h'', hh''S', hh''dir⟩ := Finset.mem_biUnion.mp h'
                       exact (Finset.mem_sdiff.mp hh''S').2 ((directed_edge_unique D.normalizedCover g h'' e.swap hgdir hh''dir) ▸ hgS)⟩
  ext e; rw [hdir_ch, hDir, hstep_back]
  have hsplit_out : ∀ k : Fin D.B,
      (∃ t : Fin m, ownerStep D t.val a = k) ∨ (∃ t : Fin m', ownerStep D t.val a' = k) := fun k => by
    let r := (k.val + D.B - a.val) % D.B
    have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
    have hst : ownerStep D r a = k := by
      apply Fin.ext; rw [ownerStep_val]; dsimp [r]; have := a.isLt; have := k.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + (k.val + D.B - a.val) = k.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    by_cases hrm : r < m
    · exact Or.inl ⟨⟨r, hrm⟩, hst⟩
    · refine Or.inr ⟨⟨r - m, by omega⟩, ?_⟩
      dsimp only [a']; rw [ownerStep_add, show m + (r - m) = r by omega, hst]
  have hdisj_out : ∀ (t1 : Fin m) (t2 : Fin m'), ownerStep D t1.val a ≠ ownerStep D t2.val a' := fun t1 t2 h => by
    dsimp only [a'] at h; rw [ownerStep_add, ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp h; omega
  have huNB := (mem_interiorSites_iff D u).mp huInt; have hvNB := (mem_interiorSites_iff D v).mp hvInt
  simp only [outerEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨⟨k, hk⟩, hnot⟩ | h)
    · rcases hsplit_out k with ⟨t1, rfl⟩ | ⟨t2, rfl⟩
      · exact (hnot (Or.inl ⟨t1, hk⟩)).elim
      · left; exact ⟨t2, hk⟩
    · right; exact h
  · rintro (⟨t2, rfl⟩ | h)
    · left; refine ⟨⟨ownerStep D t2.val a', rfl⟩, ?_⟩
      rintro (⟨t1, ht1⟩ | h' | h' | h')
      · exact hdisj_out t1 t2 (D.owner_injective (congrArg Prod.fst ht1))
      · have hv' : v = D.boundary.owner (D.boundary.next (ownerStep D t2.val a')) := (congrArg Prod.snd h').symm
        exact hvNB (hv' ▸ D.boundary.owner_boundary _)
      · have hu' : u = D.boundary.owner (D.boundary.next (ownerStep D t2.val a')) := (congrArg Prod.snd h').symm
        exact huNB (hu' ▸ D.boundary.owner_boundary _)
      · have hu' : u = D.boundary.owner (ownerStep D t2.val a') := (congrArg Prod.fst h').symm
        exact huNB (hu' ▸ D.boundary.owner_boundary _)
    · right; exact h

private lemma ftc_threeEdge_psi_7_20 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a' : Fin D.B) {m' : ℕ} (hm'1 : 1 ≤ m') (hm'9 : m' ≤ 9) (hm'B : m' < D.B)
    {v u : Fin D.m}
    (hadj1' : VoronoiAdjacent D.center (D.boundary.owner a') v)
    (hadj2' : VoronoiAdjacent D.center v u)
    (hadj3' : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a'))) :
    let p0 := scaledCenter D (D.boundary.owner a')
    let p1 := scaledCenter D v
    let p2 := scaledCenter D u
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m' a'))
    threeEdgePsi (min m' 6) (chainPolarSpan D m' a') + 7 / 20 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
      (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
        edgeFaceTax (length (vsub p2 p1) / upperRadius) +
        edgeFaceTax (length (vsub p3 p2) / upperRadius)) := by
  intro p0 p1 p2 p3
  have hu := upperRadius_pos
  have hd_pos : 0 < chainPolarSpan D m' a' := Finset.sum_pos
    (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_lt2 := ftc_threeEdge_chain_dCap_lt_two D hT hm'1 hm'9 hm'B hadj1' hadj2' hadj3'
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  let q3 : Point := (p3.1 / upperRadius, p3.2 / upperRadius)
  have hlen_div : ∀ x y : Point,
      length (vsub (y.1 / upperRadius, y.2 / upperRadius) (x.1 / upperRadius, x.2 / upperRadius)) =
      length (vsub y x) / upperRadius := fun x y => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; exact add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ x y : Point,
      cross (x.1 / upperRadius, x.2 / upperRadius) (y.1 / upperRadius, y.2 / upperRadius) =
      cross x y / upperRadius ^ 2 := fun x y => by dsimp [cross]; field_simp [hu.ne']
  obtain ⟨hx6, hss⟩ := ftc_threeEdge_chain_area_tax_7_20 q0 q1 q2 q3
    (by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1').le)
    (by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2').le)
    (by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj3').le)
  rw [hcr_div, hcr_div, hcr_div, hcr_div, hlen_div, hlen_div, hlen_div] at hss
  set xv := length (vsub q3 q0)
  have hx_sq : xv ^ 2 = sqDist p0 p3 / upperRadius ^ 2 := by
    dsimp [xv]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a')
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m' a'))
  have hid := chainPolarSpan_angle_identity D hT.1 a' (r := m') hm'B.le
  have hcr03 : cross p0 p3 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin (chainPolarSpan D m' a') := by
    dsimp only [p0, p3]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hchord : sqDist p0 p3 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos (chainPolarSpan D m' a')) := by
    have hsq : sqDist p0 p3 = length p0 ^ 2 + length p3 ^ 2 - 2 * dot p0 p3 := by rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p3 = length p0 * length p3 * Real.cos (chainPolarSpan D m' a') from hid.2.2.1]
    dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hP_le := ftc_threeEdgeP_le_prod D hT a' hm'1
  have h4z : 4 * threeEdgeZ m' (chainPolarSpan D m' a') ≤ xv ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    nlinarith only [mul_le_mul_of_nonneg_right hP_le (sub_nonneg.mpr (Real.cos_le_one (chainPolarSpan D m' a'))), sq_nonneg (s1 - s2)]
  have hz_nn : 0 ≤ threeEdgeZ m' (chainPolarSpan D m' a') := by
    unfold threeEdgeZ
    have hPnn : 0 ≤ threeEdgeP m' (chainPolarSpan D m' a') := by unfold threeEdgeP; split_ifs <;> positivity
    exact div_nonneg (mul_nonneg hPnn (sub_nonneg.mpr (Real.cos_le_one _))) (by norm_num)
  have h2sz : 2 * Real.sqrt (threeEdgeZ m' (chainPolarSpan D m' a')) ≤ xv := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m' (chainPolarSpan D m' a'))) ^ 2 ≤ xv ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m' (chainPolarSpan D m' a')), length_nonneg (vsub q3 q0)]
  have hf3 := ftc_threeEdgeFbar3_anti ⟨by positivity, h2sz.trans hx6⟩ ⟨length_nonneg _, hx6⟩ h2sz
  have hsec : threeEdgeP m' (chainPolarSpan D m' a') * Real.sin (chainPolarSpan D m' a') / 2 ≤ cross p0 p3 / (2 * upperRadius ^ 2) := by
    rw [hcr03]; linarith only [mul_le_mul_of_nonneg_right hP_le (Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith only [hd_lt2, Real.pi_gt_three]))]
  have hpm : threeEdgePsi m' (chainPolarSpan D m' a') + 7 / 20 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
      (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
        edgeFaceTax (length (vsub p2 p1) / upperRadius) +
        edgeFaceTax (length (vsub p3 p2) / upperRadius)) := by
    have hcr_eq : (cross p0 p3 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 -
        cross p1 p2 / upperRadius ^ 2 - cross p2 p3 / upperRadius ^ 2) / 2 =
        cross p0 p3 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by ring
    have hiff : threeEdgeZ m' (chainPolarSpan D m' a') ≤ 4 ↔
        2 * Real.sqrt (threeEdgeZ m' (chainPolarSpan D m' a')) ≤ 4 := by
      constructor
      · intro h
        have hsr : Real.sqrt (threeEdgeZ m' (chainPolarSpan D m' a')) ≤ 2 :=
          (Real.sqrt_le_sqrt h).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        linarith only [hsr]
      · intro h
        have hsr : Real.sqrt (threeEdgeZ m' (chainPolarSpan D m' a')) ≤ 2 := by linarith only [h]
        have hsq := sq_le_sq' (by linarith only [Real.sqrt_nonneg (threeEdgeZ m' (chainPolarSpan D m' a'))]) hsr
        rw [Real.sq_sqrt hz_nn] at hsq; linarith only [hsq]
    have hpsi_eq : threeEdgePsi m' (chainPolarSpan D m' a') =
        threeEdgeP m' (chainPolarSpan D m' a') * Real.sin (chainPolarSpan D m' a') / 2 -
        threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m' (chainPolarSpan D m' a'))) := by
      unfold threeEdgePsi threeEdgeFbar3; dsimp only
      by_cases hz4 : threeEdgeZ m' (chainPolarSpan D m' a') ≤ 4
      · rw [ite_eq_left hz4, ite_eq_left (hiff.mp hz4)]
      · rw [ite_eq_right hz4, ite_eq_right (mt hiff.mpr hz4)]
    rw [hcr_eq] at hss; rw [hpsi_eq]; linarith only [hss, hf3, hsec]
  by_cases hm6 : m' ≤ 6
  · simpa [min_eq_left hm6] using hpm
  · obtain ⟨_, hPe⟩ := ftc_threeEdgePsi_eq_six_of_ge_six (by omega : 6 ≤ m') hd_lt2.le
    rw [min_eq_right (by omega), ← hPe]; exact hpm

private lemma ftc_threeEdge_short_side_run (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {gid m' : Nat} (hgid : gid < 8)
    (hm'1 : 1 ≤ m') {L_lo c_lo : ℝ} {tgtM : Int}
    (hline : ∃ L cOrd : ℝ, L_lo ≤ L ∧ L ≤ (ocGroupLHiK gid : ℝ) / ocK ∧ c_lo ≤ cOrd ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
          (1 / 2) * A0)
    (hlk : ocLookupTgt gid 3 (min m' 6) = some tgtM)
    (hstrict0 : ((51 - D.B - m' : ℕ) : ℝ) * A0 - ((D.B - m' : ℕ) : ℝ) * c_lo - 2 * Real.pi * L_lo <
      (tgtM : ℝ) / 1000 + 7 / 20)
    (S : Finset D.Face) (remE' : Finset (Fin D.B)) (taxFaces : Finset D.Face) (taxOf : D.Face → ℝ)
    {dCap crSum : ℝ} (hd0 : 0 ≤ dCap)
    (hdom6 : dCap ≤ min (2 * ((min m' 6 : Nat) : ℝ) * Real.arcsin upperRadius) 2 ∧
      threeEdgeZ (min m' 6) dCap ≤ 9)
    (hrem_card' : remE'.card = D.B - m')
    (hgap' : (∑ j ∈ remE', scaledPolarGap D j) + dCap = 2 * Real.pi)
    (hFout_eq : (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ j ∈ remE', scaledSectorArea D j / upperRadius ^ 2) + crSum)
    (hpsi : threeEdgePsi (min m' 6) dCap + 7 / 20 ≤ crSum + ∑ g ∈ taxFaces, taxOf g)
    (hS_le : (S.card : ℝ) ≤ ((51 - D.B - m' : ℕ) : ℝ))
    (hrem_in_S : ∀ j ∈ remE', boundaryEdgeFace D j ∈ S)
    (htax_sub : taxFaces ⊆ S) (htax_nn : ∀ g ∈ taxFaces, 0 ≤ taxOf g)
    (htax_ub : ∀ g ∈ taxFaces, scaledFaceArea D g / upperRadius ^ 2 + taxOf g ≤ A0)
    (htax_disj : Disjoint taxFaces (remE'.image (boundaryEdgeFace D))) : False := by
  obtain ⟨L, cOrd, hLLo, hL_le, hcLo, hOrd⟩ := hline
  have hstrict : ((51 - D.B - m' : ℕ) : ℝ) * A0 - ((D.B - m' : ℕ) : ℝ) * cOrd - 2 * Real.pi * L <
      (tgtM : ℝ) / 1000 + 7 / 20 := by
    have h1 : 0 ≤ ((D.B - m' : ℕ) : ℝ) * (cOrd - c_lo) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hcLo)
    have h2 : 0 ≤ 2 * Real.pi * (L - L_lo) := mul_nonneg (by positivity) (sub_nonneg.mpr hLLo)
    linarith only [hstrict0, h1, h2]
  have hcap := ftc_ocCapLower_of_group hgid (Or.inr (Or.inr (Or.inr rfl)))
    (fun _ => by omega) hlk hd0
    ⟨fun h => by simp at h, fun h => by simp at h, fun _ => hdom6⟩
  change (tgtM : ℝ) / 1000 < threeEdgePsi (min m' 6) dCap - ((ocGroupLHiK gid : ℝ) / ocK) * dCap at hcap
  have hLmul := mul_le_mul_of_nonneg_right hL_le hd0
  have hord_sum : L * (∑ j ∈ remE', scaledPolarGap D j) + (remE'.card : ℝ) * cOrd ≤
      ∑ j ∈ remE', ((scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) /
        upperRadius ^ 2 + (1 / 2) * A0) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ remE') => hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hremC : (remE'.card : ℝ) * cOrd = ((D.B - m' : ℕ) : ℝ) * cOrd :=
    congrArg (· * cOrd) (by exact_mod_cast hrem_card')
  have hS_split : (∑ j ∈ remE', ((scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) /
        upperRadius ^ 2 + (1 / 2) * A0)) + crSum + ∑ g ∈ taxFaces, taxOf g =
      (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) +
      (1 / 2) * (∑ j ∈ remE', (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      ∑ g ∈ taxFaces, taxOf g := by
    have h1 : ∀ j ∈ remE', (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) /
        upperRadius ^ 2 + (1 / 2) * A0 =
        scaledSectorArea D j / upperRadius ^ 2 + (1 / 2) * (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2) :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, hFout_eq]; ring
  have htau_le := ftc_tau_faces_le D hT S remE' 1 hrem_in_S (fun h => absurd h (by decide))
    taxFaces taxOf htax_sub htax_nn htax_ub (fun _ => htax_disj)
  have htau_val : (if (1 : Nat) = 0 then (0 : ℝ) else if (1 : Nat) = 1 then 1 / 2 else 1) = 1 / 2 := by norm_num
  have hS_bound : (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) +
      (1 / 2) * (∑ j ∈ remE', (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      ∑ g ∈ taxFaces, taxOf g ≤ ((51 - D.B - m' : ℕ) : ℝ) * A0 := by
    dsimp only at htau_le; rw [htau_val] at htau_le
    exact htau_le.trans (mul_le_mul_of_nonneg_right hS_le A0_pos.le)
  have h2pi_mul : L * (2 * Real.pi) =
      L * (∑ j ∈ remE', scaledPolarGap D j) + L * dCap := by rw [← mul_add, hgap']
  linarith only [hstrict, h2pi_mul, hord_sum, hremC, hcap, hLmul, hpsi, hS_split, hS_bound]

private lemma ftc_threeEdge_short_side_le_nine (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)})
    (hIC : 3 ≤ (enclosedInterior D u v (Finset.univ \ S)).card)
    (hCardC : (D.B - m) + 1 + 2 * (enclosedInterior D u v (Finset.univ \ S)).card ≤ (Finset.univ \ S).card)
    (hNoBdry_S : ∀ f ∈ S, ∀ j : Fin D.B, f = boundaryEdgeFace D j →
      (u ∈ f.val ∨ v ∈ f.val) → False)
    (hB16 : 16 ≤ D.B) :
    m ≤ 9 := by
  by_contra hgt; push Not at hgt
  have hBmem := hT.2.2.2.2 hm30
  have hB_le19 : D.B ≤ 19 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with h | h | h | h | h <;> omega
  let a' := ownerStep D m a
  let m' := D.B - m
  have hm'1 : 1 ≤ m' := by omega
  have hm'9 : m' ≤ 9 := by omega
  have hm'B : m' < D.B := by omega
  have hstep_back : ownerStep D m' a' = a := by
    dsimp only [a', m']; rw [ownerStep_add, show m + (D.B - m) = D.B by omega]
    apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  let S' := Finset.univ \ S
  have hadj1' : VoronoiAdjacent D.center (D.boundary.owner a') v := hadj3.symm
  have hadj2' : VoronoiAdjacent D.center v u := hadj2.symm
  have hadj3' : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a')) := by
    rw [hstep_back]; exact hadj1.symm
  have hB7 := seven_le_boundary D
  have hDir' := ftc_dir_compl_three_edge D a hm1 hmB huInt hvInt S hDir
  change directedBoundaryOf D S' =
    ((Finset.univ : Finset (Fin m')).image (fun t =>
      (D.boundary.owner (ownerStep D t.val a'),
       D.boundary.owner (D.boundary.next (ownerStep D t.val a'))))) ∪
    {(D.boundary.owner (ownerStep D m' a'), u), (u, v), (v, D.boundary.owner a')} at hDir'
  set p0 := scaledCenter D (D.boundary.owner a')
  set p1 := scaledCenter D v
  set p2 := scaledCenter D u
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m' a'))
  obtain ⟨g1, g2, g3, hg1S', hg2S', hg3S', _, hg1v, hg2v, hg2u, hg3u, _, _, htax_g⟩ :=
    ftc_edge_half_tax_three_faces D hT hm'1 hm'B hvInt huInt huv.symm hadj1' hadj2' hadj3' S'
      (by rw [hDir']; exact Finset.mem_union_right _ (by simp))
      (by rw [hDir']; exact Finset.mem_union_right _ (by simp))
      (by rw [hDir']; exact Finset.mem_union_right _ (by simp))
  have hg1S : g1 ∈ S := by simpa [S'] using hg1S'
  have hg2S : g2 ∈ S := by simpa [S'] using hg2S'
  have hg3S : g3 ∈ S := by simpa [S'] using hg3S'
  let taxFaces : Finset D.Face := {g1, g2, g3}
  let taxOf : D.Face → ℝ := fun g =>
    (1 / 2) * ((if g = g1 then edgeFaceTax (length (vsub p1 p0) / upperRadius) else 0) +
      (if g = g2 then edgeFaceTax (length (vsub p2 p1) / upperRadius) else 0) +
      (if g = g3 then edgeFaceTax (length (vsub p3 p2) / upperRadius) else 0))
  have hsum_tax : ∑ g ∈ taxFaces, taxOf g =
      (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
        edgeFaceTax (length (vsub p2 p1) / upperRadius) +
        edgeFaceTax (length (vsub p3 p2) / upperRadius)) := by
    dsimp only [taxOf, taxFaces]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hq1_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj1').le)
  have hq2_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj2').le)
  have hq3_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj3').le)
  have htax_nn : ∀ g ∈ taxFaces, 0 ≤ taxOf g := fun g _ => by
    dsimp only [taxOf]; split_ifs <;> linarith only [hq1_nn, hq2_nn, hq3_nn]
  have htax_ub : ∀ g ∈ taxFaces, scaledFaceArea D g / upperRadius ^ 2 + taxOf g ≤ A0 := fun g hg => by
    have h := htax_g taxFaces taxOf htax_nn ⟨by simp [taxFaces], by simp [taxFaces], by simp [taxFaces]⟩ g hg
    dsimp only [taxOf]; linarith only [h]
  have htax_sub : taxFaces ⊆ S := fun g hg => by
    simp only [taxFaces, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have hpsi_7_20 : threeEdgePsi (min m' 6) (chainPolarSpan D m' a') + 7 / 20 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) + ∑ g ∈ taxFaces, taxOf g := by
    rw [hsum_tax]; exact ftc_threeEdge_psi_7_20 D hT a' hm'1 hm'9 hm'B hadj1' hadj2' hadj3'
  have hdom' := ftc_threeEdge_chain_psi_bounds D hT a' hm'1 hm'9 hm'B hadj1' hadj2' hadj3'
  let arcE' : Finset (Fin D.B) := (Finset.univ : Finset (Fin m')).image (fun t => ownerStep D t.val a')
  let remE' : Finset (Fin D.B) := Finset.univ \ arcE'
  have hinj' : Function.Injective (fun t : Fin m' => ownerStep D t.val a') := fun x y h => by
    dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D a' (by omega) (by omega)).mp h)
  have hrem_card' : remE'.card = D.B - m' := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arcE')
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at h
    dsimp only [remE']; omega
  have hgap' : (∑ j ∈ remE', scaledPolarGap D j) + chainPolarSpan D m' a' = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpart : (Finset.univ : Finset (Fin D.B)) = remE' ∪ arcE' := (Finset.sdiff_union_of_subset (Finset.subset_univ arcE')).symm
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_image (fun _ _ _ _ h => hinj' h)] at h2pi
    exact h2pi
  have hFout_eq : (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ j ∈ remE', scaledSectorArea D j / upperRadius ^ 2) +
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
    have hS' := outsideFaces_scaled_area_eq D S'
    rw [show Finset.univ \ S' = S by ext f; simp [S'], hDir'] at hS'
    let arcD := (Finset.univ : Finset (Fin m')).image (fun t =>
      (D.boundary.owner (ownerStep D t.val a'), D.boundary.owner (D.boundary.next (ownerStep D t.val a'))))
    let chD : Finset (Fin D.m × Fin D.m) := {(D.boundary.owner (ownerStep D m' a'), u), (u, v), (v, D.boundary.owner a')}
    have huNB := (mem_interiorSites_iff D u).mp huInt; have hvNB := (mem_interiorSites_iff D v).mp hvInt
    have hdisj : Disjoint arcD chD := by
      rw [Finset.disjoint_left]; intro e hA hC; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
      simp only [chD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hC
      rcases hC with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact huNB (h ▸ D.boundary.owner_boundary _)
      · exact huNB (h ▸ D.boundary.owner_boundary _)
      · exact hvNB (h ▸ D.boundary.owner_boundary _)
    have hinjD : Function.Injective (fun t : Fin m' =>
        (D.boundary.owner (ownerStep D t.val a'), D.boundary.owner (D.boundary.next (ownerStep D t.val a')))) :=
      fun _ _ h => hinj' (D.owner_injective (congrArg Prod.fst h))
    have hc12 : (D.boundary.owner (ownerStep D m' a'), u) ≠ (u, v) := fun h =>
      huNB (by have : u = D.boundary.owner (ownerStep D m' a') := (congrArg Prod.fst h).symm; rw [this]; exact D.boundary.owner_boundary _)
    have hc13 : (D.boundary.owner (ownerStep D m' a'), u) ≠ (v, D.boundary.owner a') := fun h =>
      hvNB (by have : v = D.boundary.owner (ownerStep D m' a') := (congrArg Prod.fst h).symm; rw [this]; exact D.boundary.owner_boundary _)
    have hc23 : (u, v) ≠ (v, D.boundary.owner a') := fun h => huv (congrArg Prod.fst h)
    rw [hS', Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinjD h),
      Finset.sum_insert (by simp [hc12, hc13]), Finset.sum_pair hc23]
    have hpartE : (Finset.univ : Finset (Fin D.B)) = remE' ∪ arcE' := (Finset.sdiff_union_of_subset (Finset.subset_univ arcE')).symm
    conv_lhs => rw [hpartE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_image (fun _ _ _ _ h => hinj' h)]
    have hsec : ∀ t : Fin m', scaledSectorArea D (ownerStep D t.val a') / upperRadius ^ 2 =
        cross (scaledCenter D (D.boundary.owner (ownerStep D t.val a')))
          (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val a')))) / (2 * upperRadius ^ 2) := fun t => by
      rw [scaledSectorArea_eq_half_cross]; ring
    simp only [hsec]; dsimp only [p0, p1, p2, p3, cross]; ring
  have hS_le : (S.card : ℝ) ≤ ((51 - D.B - m' : ℕ) : ℝ) := by
    have hm_le : D.m ≤ 30 := by rcases hT.2.2.1 with h | h <;> omega
    have he := face_count_euler D
    have hsd : S'.card + S.card = D.faces.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S); rwa [Finset.card_univ, Fintype.card_coe] at h
    have hS'7 : m' + 7 ≤ S'.card := by dsimp only [S'] at *; omega
    exact_mod_cast (show S.card ≤ 51 - D.B - m' by omega)
  have hrem_in_S : ∀ j ∈ remE', boundaryEdgeFace D j ∈ S := fun j hj => by
    have hnot : j ∉ arcE' := (Finset.mem_sdiff.mp hj).2
    let r := (j.val + D.B - a.val) % D.B
    have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
    have hst : ownerStep D r a = j := by
      apply Fin.ext; rw [ownerStep_val]; dsimp [r]; have := a.isLt; have := j.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + (j.val + D.B - a.val) = j.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hrm : r < m := by
      by_contra hge; apply hnot
      refine Finset.mem_image.mpr ⟨⟨r - m, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [a']; rw [ownerStep_add, show m + (r - m) = r by omega, hst]
    have hdir_j : (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) ∈ directedBoundaryOf D S := by
      rw [hDir]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r, hrm⟩, Finset.mem_univ _, by rw [hst]⟩)
    obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hdir_j).1
    obtain ⟨_, _, hfj1, hfj2, _⟩ := directed_edge_owners D.normalizedCover f hfdir
    exact (boundaryEdgeFace_unique D j hfj1 hfj2) ▸ hfS
  have htax_disj : Disjoint taxFaces (remE'.image (boundaryEdgeFace D)) := by
    rw [Finset.disjoint_left]; intro f hfT hfR
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfR
    simp only [taxFaces, Finset.mem_insert, Finset.mem_singleton] at hfT
    rcases hfT with h | h | h
    · exact hNoBdry_S _ (h ▸ hg1S) j h.symm (Or.inr (h ▸ hg1v))
    · exact hNoBdry_S _ (h ▸ hg2S) j h.symm (Or.inl (h ▸ hg2u))
    · exact hNoBdry_S _ (h ▸ hg3S) j h.symm (Or.inl (h ▸ hg3u))
  have hdom6 : chainPolarSpan D m' a' ≤ min (2 * ((min m' 6 : Nat) : ℝ) * Real.arcsin upperRadius) 2 ∧
      threeEdgeZ (min m' 6) (chainPolarSpan D m' a') ≤ 9 := ⟨hdom'.2.1, hdom'.2.2.1⟩
  rcases (show D.B = 16 ∨ D.B = 17 ∨ D.B = 18 ∨ D.B = 19 by omega) with h16 | h17 | h18 | h19
  · have hlk : ∃ tgtM, ocLookupTgt 5 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run D hT (by decide) hm'1 (ftcShortSideG5_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inl ⟨rfl, h16, hm'1, by omega, rfl, rfl⟩) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_nn htax_ub htax_disj
  · have hlk : ∃ tgtM, ocLookupTgt 6 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run D hT (by decide) hm'1 (ftcShortSideG6_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inr (Or.inl ⟨rfl, h17, hm'1, by omega, rfl, rfl⟩)) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_nn htax_ub htax_disj
  · have hlk : ∃ tgtM, ocLookupTgt 7 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run D hT (by decide) hm'1 (ftcShortSideG7_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inr (Or.inr (Or.inl ⟨rfl, h18, hm'1, by omega, rfl, rfl⟩))) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_nn htax_ub htax_disj
  · have hlk : ∃ tgtM, ocLookupTgt 7 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run D hT (by decide) hm'1 (ftcShortSideG7_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inr (Or.inr (Or.inr ⟨rfl, h19, hm'1, by omega, rfl, rfl⟩))) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_nn htax_ub htax_disj

/-! #### Section 3C: Free Short-Side Bound, `3`-Edge Cap Structure & Double-Pocket Extraction -/

private lemma ftc_tau_faces_le_half_shared (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (Fout : Finset D.Face) (remE : Finset (Fin D.B))
    (hrem_sub : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Fout)
    (taxFaces : Finset D.Face) (taxOf : D.Face → ℝ)
    (htax_sub : taxFaces ⊆ Fout)
    (htax_ub : ∀ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2 + taxOf f ≤ A0)
    (hshared_deg1 : ∀ f ∈ taxFaces, ∀ j₁ ∈ remE, ∀ j₂ ∈ remE,
      boundaryEdgeFace D j₁ = f → boundaryEdgeFace D j₂ = f → j₁ = j₂)
    (hshared_tax : ∀ f ∈ taxFaces, (∃ j ∈ remE, boundaryEdgeFace D j = f) →
      taxOf f ≤ (1 / 2) * (A0 - scaledFaceArea D f / upperRadius ^ 2)) :
    (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (1 / 2) * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      (∑ f ∈ taxFaces, taxOf f) ≤ (Fout.card : ℝ) * A0 := by
  let Brem : Finset D.Face := remE.image (boundaryEdgeFace D)
  have hBrem_sub : Brem ⊆ Fout := fun f hf => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf; exact hrem_sub j hj
  have hA0_nn : ∀ f : D.Face, 0 ≤ A0 - scaledFaceArea D f / upperRadius ^ 2 :=
    fun f => sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
  have hfib : (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) =
      ∑ f ∈ Brem, ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) *
        (A0 - scaledFaceArea D f / upperRadius ^ 2) := by
    have hmap : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Brem := fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := remE) (t := Brem) (g := boundaryEdgeFace D) hmap]
    refine Finset.sum_congr rfl fun f _ => ?_
    calc ∑ j ∈ remE.filter (fun j => boundaryEdgeFace D j = f),
            (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)
        = ∑ _j ∈ remE.filter (fun j => boundaryEdgeFace D j = f),
            (A0 - scaledFaceArea D f / upperRadius ^ 2) :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  let remFee : D.Face → ℝ := fun f =>
    if f ∈ Brem then (1 / 2) * ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) *
      (A0 - scaledFaceArea D f / upperRadius ^ 2) else 0
  let txFee : D.Face → ℝ := fun f => if f ∈ taxFaces then taxOf f else 0
  have hrem_sum : (1 / 2) * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) =
      ∑ f ∈ Fout, remFee f := by
    rw [hfib, Finset.mul_sum, ← Finset.sum_subset hBrem_sub (fun f _ hf => by simp [remFee, hf])]
    refine Finset.sum_congr rfl fun f hf => by simp [remFee, hf, mul_assoc]
  have htx_sum : ∑ f ∈ taxFaces, taxOf f = ∑ f ∈ Fout, txFee f := by
    rw [← Finset.sum_subset htax_sub (fun f _ hf => by simp [txFee, hf])]
    refine Finset.sum_congr rfl fun f hf => by simp [txFee, hf]
  rw [hrem_sum, htx_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ f ∈ Fout, (scaledFaceArea D f / upperRadius ^ 2 + remFee f + txFee f)
      ≤ ∑ _f ∈ Fout, A0 := Finset.sum_le_sum fun f _ => by
        by_cases hB : f ∈ Brem <;> by_cases hT' : f ∈ taxFaces
        · simp only [remFee, txFee, hB, hT', ↓reduceIte]
          obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hB
          have hc1 : (remE.filter (fun j => boundaryEdgeFace D j = boundaryEdgeFace D j0)).card ≤ 1 :=
            Finset.card_le_one.mpr fun j1 hj1 j2 hj2 =>
              hshared_deg1 _ hT' j1 (Finset.mem_filter.mp hj1).1 j2 (Finset.mem_filter.mp hj2).1
                (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
          have hc1R : ((remE.filter (fun j => boundaryEdgeFace D j = boundaryEdgeFace D j0)).card : ℝ) ≤ 1 := by
            exact_mod_cast hc1
          have hst := hshared_tax _ hT' ⟨j0, hj0, rfl⟩
          nlinarith only [hc1R, hst, hA0_nn (boundaryEdgeFace D j0)]
        · simp only [remFee, txFee, hB, hT', ↓reduceIte, add_zero]
          have hc2 : ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) ≤ 2 := by
            exact_mod_cast ftc_two_boundary_edge_card_le D remE f
          nlinarith only [hc2, hA0_nn f]
        · simp only [remFee, txFee, hB, hT', ↓reduceIte, add_zero]
          exact htax_ub f hT'
        · simp only [remFee, txFee, hB, hT', ↓reduceIte, add_zero]
          exact (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
    _ = (Fout.card : ℝ) * A0 := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma ftc_threeEdge_short_side_run_free (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {gid m' : Nat} (hgid : gid < 8)
    (hm'1 : 1 ≤ m') {L_lo c_lo : ℝ} {tgtM : Int}
    (hline : ∃ L cOrd : ℝ, L_lo ≤ L ∧ L ≤ (ocGroupLHiK gid : ℝ) / ocK ∧ c_lo ≤ cOrd ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
          (1 / 2) * A0)
    (hlk : ocLookupTgt gid 3 (min m' 6) = some tgtM)
    (hstrict0 : ((51 - D.B - m' : ℕ) : ℝ) * A0 - ((D.B - m' : ℕ) : ℝ) * c_lo - 2 * Real.pi * L_lo <
      (tgtM : ℝ) / 1000 + 7 / 20)
    (S : Finset D.Face) (remE' : Finset (Fin D.B)) (taxFaces : Finset D.Face) (taxOf : D.Face → ℝ)
    {dCap crSum : ℝ} (hd0 : 0 ≤ dCap)
    (hdom6 : dCap ≤ min (2 * ((min m' 6 : Nat) : ℝ) * Real.arcsin upperRadius) 2 ∧
      threeEdgeZ (min m' 6) dCap ≤ 9)
    (hrem_card' : remE'.card = D.B - m')
    (hgap' : (∑ j ∈ remE', scaledPolarGap D j) + dCap = 2 * Real.pi)
    (hFout_eq : (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ j ∈ remE', scaledSectorArea D j / upperRadius ^ 2) + crSum)
    (hpsi : threeEdgePsi (min m' 6) dCap + 7 / 20 ≤ crSum + ∑ g ∈ taxFaces, taxOf g)
    (hS_le : (S.card : ℝ) ≤ ((51 - D.B - m' : ℕ) : ℝ))
    (hrem_in_S : ∀ j ∈ remE', boundaryEdgeFace D j ∈ S)
    (htax_sub : taxFaces ⊆ S)
    (htax_ub : ∀ g ∈ taxFaces, scaledFaceArea D g / upperRadius ^ 2 + taxOf g ≤ A0)
    (hshared_deg1 : ∀ f ∈ taxFaces, ∀ j₁ ∈ remE', ∀ j₂ ∈ remE',
      boundaryEdgeFace D j₁ = f → boundaryEdgeFace D j₂ = f → j₁ = j₂)
    (hshared_tax : ∀ f ∈ taxFaces, (∃ j ∈ remE', boundaryEdgeFace D j = f) →
      taxOf f ≤ (1 / 2) * (A0 - scaledFaceArea D f / upperRadius ^ 2)) : False := by
  obtain ⟨L, cOrd, hLLo, hL_le, hcLo, hOrd⟩ := hline
  have hstrict : ((51 - D.B - m' : ℕ) : ℝ) * A0 - ((D.B - m' : ℕ) : ℝ) * cOrd - 2 * Real.pi * L <
      (tgtM : ℝ) / 1000 + 7 / 20 := by
    have h1 : 0 ≤ ((D.B - m' : ℕ) : ℝ) * (cOrd - c_lo) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hcLo)
    have h2 : 0 ≤ 2 * Real.pi * (L - L_lo) := mul_nonneg (by positivity) (sub_nonneg.mpr hLLo)
    linarith only [hstrict0, h1, h2]
  have hcap := ftc_ocCapLower_of_group hgid (Or.inr (Or.inr (Or.inr rfl)))
    (fun _ => by omega) hlk hd0
    ⟨fun h => by simp at h, fun h => by simp at h, fun _ => hdom6⟩
  change (tgtM : ℝ) / 1000 < threeEdgePsi (min m' 6) dCap - ((ocGroupLHiK gid : ℝ) / ocK) * dCap at hcap
  have hLmul := mul_le_mul_of_nonneg_right hL_le hd0
  have hord_sum : L * (∑ j ∈ remE', scaledPolarGap D j) + (remE'.card : ℝ) * cOrd ≤
      ∑ j ∈ remE', ((scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) /
        upperRadius ^ 2 + (1 / 2) * A0) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ remE') => hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hremC : (remE'.card : ℝ) * cOrd = ((D.B - m' : ℕ) : ℝ) * cOrd :=
    congrArg (· * cOrd) (by exact_mod_cast hrem_card')
  have hS_split : (∑ j ∈ remE', ((scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) /
        upperRadius ^ 2 + (1 / 2) * A0)) + crSum + ∑ g ∈ taxFaces, taxOf g =
      (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) +
      (1 / 2) * (∑ j ∈ remE', (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      ∑ g ∈ taxFaces, taxOf g := by
    have h1 : ∀ j ∈ remE', (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) /
        upperRadius ^ 2 + (1 / 2) * A0 =
        scaledSectorArea D j / upperRadius ^ 2 + (1 / 2) * (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2) :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, hFout_eq]; ring
  have htau_le := ftc_tau_faces_le_half_shared D hT S remE' hrem_in_S taxFaces taxOf
    htax_sub htax_ub hshared_deg1 hshared_tax
  have hS_bound := htau_le.trans (mul_le_mul_of_nonneg_right hS_le A0_pos.le)
  have h2pi_mul : L * (2 * Real.pi) =
      L * (∑ j ∈ remE', scaledPolarGap D j) + L * dCap := by rw [← mul_add, hgap']
  linarith only [hstrict, h2pi_mul, hord_sum, hremC, hcap, hLmul, hpsi, hS_split, hS_bound]

private lemma ftc_boundary_next_ne_self (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    D.boundary.next k ≠ k := fun h => by
  have hB7 := seven_le_boundary D
  have h1 : boundaryShift D k 1 = boundaryShift D k 0 := by
    rw [boundaryShift_one, boundaryShift_zero, h]
  have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp h1
  omega

private lemma ftc_boundary_next2_ne_self (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    D.boundary.next (D.boundary.next k) ≠ k := fun h => by
  have hB7 := seven_le_boundary D
  have h2 : boundaryShift D k 2 = boundaryShift D k 0 := by
    have hstep : boundaryShift D k 2 = D.boundary.next (boundaryShift D k 1) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← boundaryShift_add, boundaryShift_one]
    rw [hstep, boundaryShift_one, boundaryShift_zero, h]
  have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp h2
  omega

private lemma ftc_ownerStep_eq_iff (D : RadialStrictVoronoiCover 30 radius) (a : Fin D.B)
    {i j : ℕ} (hi : i < D.B) (hj : j < D.B) (h : ownerStep D i a = ownerStep D j a) :
    i = j := by
  rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
  exact (boundaryShift_eq_iff D a hi hj).mp h

private lemma finRotate_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n :=
  DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i

private lemma ftc_edgeCoeff_univ_zero_of_not_outer (D : RadialStrictVoronoiCover 30 radius)
    (e : Edge D.center)
    (hno : ¬ ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k)) :
    edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Finset.univ) e = 0 := by
  have h1' := (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
  change _ ↔ (e.src, e.dst) ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) ∨
    (e.dst, e.src) ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) at h1'
  rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at h1'
  apply ftc_zmod2_zero_of_ne_one; intro hc
  rcases h1'.mp hc with hm' | hm' <;> obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm'
  · have ⟨hfs, hsn⟩ := Prod.mk.inj hk
    exact hno ⟨k, Subtype.ext (by rw [e.val_eq]; change ({e.src, e.dst} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)}; rw [← hfs, ← hsn])⟩
  · have ⟨hfs, hsn⟩ := Prod.mk.inj hk
    exact hno ⟨k, Subtype.ext (by rw [e.val_eq]; change ({e.src, e.dst} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)}; rw [← hfs, ← hsn, Finset.pair_comm])⟩

private lemma ftc_threeEdge_short_side_le_nine_free (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)})
    (hIC : 3 ≤ (enclosedInterior D u v (Finset.univ \ S)).card)
    (hCardC : (D.B - m) + 1 + 2 * (enclosedInterior D u v (Finset.univ \ S)).card ≤ (Finset.univ \ S).card)
    (hB16 : 16 ≤ D.B) :
    m ≤ 9 := by
  by_contra hgt; push Not at hgt
  have hB_le19 : D.B ≤ 19 := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hBmem := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
      rcases hBmem with h | h | h <;> omega
    · have hBmem := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
      rcases hBmem with h | h | h | h | h <;> omega
  let a' := ownerStep D m a; let m' := D.B - m
  have hm'1 : 1 ≤ m' := by omega
  have hm'9 : m' ≤ 9 := by omega
  have hm'B : m' < D.B := by omega
  have hstep_back : ownerStep D m' a' = a := by
    dsimp only [a', m']; rw [ownerStep_add, show m + (D.B - m) = D.B by omega]
    apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  let S' := Finset.univ \ S
  have hadj1' : VoronoiAdjacent D.center (D.boundary.owner a') v := hadj3.symm
  have hadj2' : VoronoiAdjacent D.center v u := hadj2.symm
  have hadj3' : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a')) := by
    rw [hstep_back]; exact hadj1.symm
  have hB7 := seven_le_boundary D
  have hDir' := ftc_dir_compl_three_edge D a hm1 hmB huInt hvInt S hDir
  change directedBoundaryOf D S' =
    ((Finset.univ : Finset (Fin m')).image (fun t =>
      (D.boundary.owner (ownerStep D t.val a'),
       D.boundary.owner (D.boundary.next (ownerStep D t.val a'))))) ∪
    {(D.boundary.owner (ownerStep D m' a'), u), (u, v), (v, D.boundary.owner a')} at hDir'
  set p0 := scaledCenter D (D.boundary.owner a')
  set p1 := scaledCenter D v
  set p2 := scaledCenter D u
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m' a'))
  obtain ⟨g1, g2, g3, hg1S', hg2S', hg3S', hg1a, hg1v, hg2v, hg2u, hg3u, hg3b, _, htax_g⟩ :=
    ftc_edge_half_tax_three_faces D hT hm'1 hm'B hvInt huInt huv.symm hadj1' hadj2' hadj3' S'
      (by rw [hDir']; exact Finset.mem_union_right _ (by simp))
      (by rw [hDir']; exact Finset.mem_union_right _ (by simp))
      (by rw [hDir']; exact Finset.mem_union_right _ (by simp))
  have hg1S : g1 ∈ S := by simpa [S'] using hg1S'
  have hg2S : g2 ∈ S := by simpa [S'] using hg2S'
  have hg3S : g3 ∈ S := by simpa [S'] using hg3S'
  let taxFaces : Finset D.Face := {g1, g2, g3}
  let q1 := edgeFaceTax (length (vsub p1 p0) / upperRadius)
  let q2 := edgeFaceTax (length (vsub p2 p1) / upperRadius)
  let q3 := edgeFaceTax (length (vsub p3 p2) / upperRadius)
  let taxOf : D.Face → ℝ := fun g =>
    (1 / 2) * ((if g = g1 then q1 else 0) + (if g = g2 then q2 else 0) + (if g = g3 then q3 else 0))
  have hsum_tax : ∑ g ∈ taxFaces, taxOf g = (1 / 2) * (q1 + q2 + q3) := by
    dsimp only [taxOf, taxFaces]; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hq1_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj1').le)
  have hq2_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj2').le)
  have hq3_nn := ftc_edgeFaceTax_nonneg (div_nonneg (length_nonneg _) upperRadius_pos.le)
    ((div_le_iff₀ upperRadius_pos).mpr (scaled_voronoiAdjacent_length_lt D hT.1 hadj3').le)
  have htax_nn : ∀ g ∈ taxFaces, 0 ≤ taxOf g := fun g _ => by
    dsimp only [taxOf]; split_ifs <;> linarith only [hq1_nn, hq2_nn, hq3_nn]
  have htax_ub : ∀ g ∈ taxFaces, scaledFaceArea D g / upperRadius ^ 2 + taxOf g ≤ A0 := fun g hg => by
    have h := htax_g taxFaces taxOf htax_nn ⟨by simp [taxFaces], by simp [taxFaces], by simp [taxFaces]⟩ g hg
    dsimp only [taxOf, q1, q2, q3]; linarith only [h]
  have htax_sub : taxFaces ⊆ S := fun g hg => by
    simp only [taxFaces, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have hpsi_7_20 : threeEdgePsi (min m' 6) (chainPolarSpan D m' a') + 7 / 20 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) + ∑ g ∈ taxFaces, taxOf g := by
    rw [hsum_tax]; exact ftc_threeEdge_psi_7_20 D hT a' hm'1 hm'9 hm'B hadj1' hadj2' hadj3'
  have hdom' := ftc_threeEdge_chain_psi_bounds D hT a' hm'1 hm'9 hm'B hadj1' hadj2' hadj3'
  have hdom6 : chainPolarSpan D m' a' ≤ min (2 * ((min m' 6 : Nat) : ℝ) * Real.arcsin upperRadius) 2 ∧
      threeEdgeZ (min m' 6) (chainPolarSpan D m' a') ≤ 9 := ⟨hdom'.2.1, hdom'.2.2.1⟩
  let arcE' : Finset (Fin D.B) := (Finset.univ : Finset (Fin m')).image (fun t => ownerStep D t.val a')
  let remE' : Finset (Fin D.B) := Finset.univ \ arcE'
  have hinj' : Function.Injective (fun t : Fin m' => ownerStep D t.val a') := fun x y h => by
    dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D a' (by omega) (by omega)).mp h)
  have hrem_card' : remE'.card = D.B - m' := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arcE')
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at h
    dsimp only [remE']; omega
  have hgap' : (∑ j ∈ remE', scaledPolarGap D j) + chainPolarSpan D m' a' = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpart : (Finset.univ : Finset (Fin D.B)) = remE' ∪ arcE' := (Finset.sdiff_union_of_subset (Finset.subset_univ arcE')).symm
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_image (fun _ _ _ _ h => hinj' h)] at h2pi
    exact h2pi
  have hFout_eq : (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ j ∈ remE', scaledSectorArea D j / upperRadius ^ 2) +
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
    have hS' := outsideFaces_scaled_area_eq D S'
    rw [show Finset.univ \ S' = S by ext f; simp [S'], hDir'] at hS'
    let arcD := (Finset.univ : Finset (Fin m')).image (fun t =>
      (D.boundary.owner (ownerStep D t.val a'), D.boundary.owner (D.boundary.next (ownerStep D t.val a'))))
    let chD : Finset (Fin D.m × Fin D.m) := {(D.boundary.owner (ownerStep D m' a'), u), (u, v), (v, D.boundary.owner a')}
    have huNB := (mem_interiorSites_iff D u).mp huInt; have hvNB := (mem_interiorSites_iff D v).mp hvInt
    have hdisj : Disjoint arcD chD := by
      rw [Finset.disjoint_left]; intro e hA hC; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
      simp only [chD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hC
      rcases hC with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact huNB (h ▸ D.boundary.owner_boundary _)
      · exact huNB (h ▸ D.boundary.owner_boundary _)
      · exact hvNB (h ▸ D.boundary.owner_boundary _)
    have hinjD : Function.Injective (fun t : Fin m' =>
        (D.boundary.owner (ownerStep D t.val a'), D.boundary.owner (D.boundary.next (ownerStep D t.val a')))) :=
      fun _ _ h => hinj' (D.owner_injective (congrArg Prod.fst h))
    have hc12 : (D.boundary.owner (ownerStep D m' a'), u) ≠ (u, v) := fun h =>
      huNB (by have : u = D.boundary.owner (ownerStep D m' a') := (congrArg Prod.fst h).symm; rw [this]; exact D.boundary.owner_boundary _)
    have hc13 : (D.boundary.owner (ownerStep D m' a'), u) ≠ (v, D.boundary.owner a') := fun h =>
      hvNB (by have : v = D.boundary.owner (ownerStep D m' a') := (congrArg Prod.fst h).symm; rw [this]; exact D.boundary.owner_boundary _)
    have hc23 : (u, v) ≠ (v, D.boundary.owner a') := fun h => huv (congrArg Prod.fst h)
    rw [hS', Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinjD h),
      Finset.sum_insert (by simp [hc12, hc13]), Finset.sum_pair hc23]
    have hpartE : (Finset.univ : Finset (Fin D.B)) = remE' ∪ arcE' := (Finset.sdiff_union_of_subset (Finset.subset_univ arcE')).symm
    conv_lhs => rw [hpartE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_image (fun _ _ _ _ h => hinj' h)]
    have hsec : ∀ t : Fin m', scaledSectorArea D (ownerStep D t.val a') / upperRadius ^ 2 =
        cross (scaledCenter D (D.boundary.owner (ownerStep D t.val a')))
          (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val a')))) / (2 * upperRadius ^ 2) := fun t => by
      rw [scaledSectorArea_eq_half_cross]; ring
    simp only [hsec]; dsimp only [p0, p1, p2, p3, cross]; ring
  have hS_le : (S.card : ℝ) ≤ ((51 - D.B - m' : ℕ) : ℝ) := by
    have hm_le : D.m ≤ 30 := by rcases hT.2.2.1 with h | h <;> omega
    have he := face_count_euler D
    have hsd : S'.card + S.card = D.faces.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S); rwa [Finset.card_univ, Fintype.card_coe] at h
    have hS'7 : m' + 7 ≤ S'.card := by dsimp only [S'] at *; omega
    exact_mod_cast (show S.card ≤ 51 - D.B - m' by omega)
  have hrem_in_S : ∀ j ∈ remE', boundaryEdgeFace D j ∈ S := fun j hj => by
    have hnot : j ∉ arcE' := (Finset.mem_sdiff.mp hj).2
    let r := (j.val + D.B - a.val) % D.B
    have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
    have hst : ownerStep D r a = j := by
      apply Fin.ext; rw [ownerStep_val]; dsimp [r]; have := a.isLt; have := j.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + (j.val + D.B - a.val) = j.val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hrm : r < m := by
      by_contra hge; apply hnot
      refine Finset.mem_image.mpr ⟨⟨r - m, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [a']; rw [ownerStep_add, show m + (r - m) = r by omega, hst]
    have hdir_j : (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) ∈ directedBoundaryOf D S := by
      rw [hDir]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r, hrm⟩, Finset.mem_univ _, by rw [hst]⟩)
    obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hdir_j).1
    obtain ⟨_, _, hfj1, hfj2, _⟩ := directed_edge_owners D.normalizedCover f hfdir
    exact (boundaryEdgeFace_unique D j hfj1 hfj2) ▸ hfS
  have htax_has_int : ∀ f ∈ taxFaces, ∃ z ∈ D.interiorSites, z ∈ f.val := fun f hf => by
    simp only [taxFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨v, hvInt, hg1v⟩
    · exact ⟨v, hvInt, hg2v⟩
    · exact ⟨u, huInt, hg3u⟩
  have hshared_deg1 : ∀ f ∈ taxFaces, ∀ j₁ ∈ remE', ∀ j₂ ∈ remE',
      boundaryEdgeFace D j₁ = f → boundaryEdgeFace D j₂ = f → j₁ = j₂ := fun f hf j₁ _ j₂ _ h1 h2 => by
    by_contra hne
    obtain ⟨z, hzI, hzf⟩ := htax_has_int f hf
    have hnb := (mem_interiorSites_iff D z).mp hzI
    have hb1 : D.boundary.owner j₁ ∈ f.val := h1 ▸ boundaryEdgeFace_mem_left D j₁
    have hb2 : D.boundary.owner (D.boundary.next j₁) ∈ f.val := h1 ▸ boundaryEdgeFace_mem_right D j₁
    have hfv : f.val = {D.boundary.owner j₁, D.boundary.owner (D.boundary.next j₁), z} :=
      (Finset.eq_of_subset_of_card_le (by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hb1
        · exact hb2
        · exact hzf)
        (by
          have h12 : D.boundary.owner j₁ ≠ D.boundary.owner (D.boundary.next j₁) :=
            D.owner_injective.ne (ftc_boundary_next_ne_self D j₁).symm
          have h1z : D.boundary.owner j₁ ≠ z := fun h => hnb (h ▸ D.boundary.owner_boundary j₁)
          have h2z : D.boundary.owner (D.boundary.next j₁) ≠ z := fun h => hnb (h ▸ D.boundary.owner_boundary _)
          rw [f.card, Finset.card_insert_of_notMem (by simp [h12, h1z]), Finset.card_pair h2z])).symm
    have hmem_j2 : D.boundary.owner j₂ ∈ ({D.boundary.owner j₁, D.boundary.owner (D.boundary.next j₁), z} : Finset _) :=
      hfv ▸ (h2 ▸ boundaryEdgeFace_mem_left D j₂)
    have hmem_j2n : D.boundary.owner (D.boundary.next j₂) ∈ ({D.boundary.owner j₁, D.boundary.owner (D.boundary.next j₁), z} : Finset _) :=
      hfv ▸ (h2 ▸ boundaryEdgeFace_mem_right D j₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_j2 hmem_j2n
    have hjb : j₂ = D.boundary.next j₁ := by
      rcases hmem_j2 with h | h | h
      · exact (hne (D.owner_injective h).symm).elim
      · exact D.owner_injective h
      · exact (hnb (h ▸ D.boundary.owner_boundary j₂)).elim
    rcases hmem_j2n with h | h | h
    · exact ftc_boundary_next2_ne_self D j₁ (by rw [← hjb]; exact D.owner_injective h)
    · exact ftc_boundary_next_ne_self D j₁ (hjb.symm.trans (D.boundary.next_injective (D.owner_injective h)))
    · exact hnb (h ▸ D.boundary.owner_boundary _)
  have hshared_tax : ∀ f ∈ taxFaces, (∃ j ∈ remE', boundaryEdgeFace D j = f) →
      taxOf f ≤ (1 / 2) * (A0 - scaledFaceArea D f / upperRadius ^ 2) := fun f _ ⟨j, _, hj⟩ => by
    have hnot_both : ∀ {x y : Fin D.m}, x ∈ D.interiorSites → y ∈ D.interiorSites → x ≠ y →
        x ∈ f.val → y ∈ f.val → False := fun {x y} hxI hyI hxy hxf hyf => by
      have h1 : D.boundary.owner j ∈ f.val := hj ▸ boundaryEdgeFace_mem_left D j
      have h2 : D.boundary.owner (D.boundary.next j) ∈ f.val := hj ▸ boundaryEdgeFace_mem_right D j
      have h12 : D.boundary.owner j ≠ D.boundary.owner (D.boundary.next j) :=
        D.owner_injective.ne (ftc_boundary_next_ne_self D j).symm
      have hx1 : x ≠ D.boundary.owner j := fun h => (mem_interiorSites_iff D x).mp hxI (h ▸ D.boundary.owner_boundary _)
      have hx2 : x ≠ D.boundary.owner (D.boundary.next j) := fun h => (mem_interiorSites_iff D x).mp hxI (h ▸ D.boundary.owner_boundary _)
      have hy1 : y ≠ D.boundary.owner j := fun h => (mem_interiorSites_iff D y).mp hyI (h ▸ D.boundary.owner_boundary _)
      have hy2 : y ≠ D.boundary.owner (D.boundary.next j) := fun h => (mem_interiorSites_iff D y).mp hyI (h ▸ D.boundary.owner_boundary _)
      have hsub : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j), x, y} : Finset _) ⊆ f.val := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact hxf
        · exact hyf
      have hc := Finset.card_le_card hsub
      have hnot1 : D.boundary.owner j ∉ ({D.boundary.owner (D.boundary.next j), x, y} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, hx1.symm, hy1.symm⟩
      have hnot2 : D.boundary.owner (D.boundary.next j) ∉ ({x, y} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx2.symm, hy2.symm⟩
      rw [f.card, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2, Finset.card_pair hxy] at hc
      omega
    have hnot_g2 : f ≠ g2 := fun h => hnot_both hvInt huInt huv.symm (h ▸ hg2v) (h ▸ hg2u)
    have hnot_13 : ¬ (f = g1 ∧ f = g3) := fun ⟨h1, h3⟩ => hnot_both hvInt huInt huv.symm (h1 ▸ hg1v) (h3 ▸ hg3u)
    have hcap_le : ∀ {x y : Fin D.m}, x ≠ y → x ∈ f.val → y ∈ f.val →
        edgeFaceTax (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ≤
        A0 - scaledFaceArea D f / upperRadius ^ 2 := fun {x y} hxy hx hy => by
      have hu := upperRadius_pos
      have hsq : (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ^ 2 =
          sqDist (scaledCenter D x) (scaledCenter D y) / upperRadius ^ 2 := by
        rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
      have hc := scaledFaceArea_div_U_sq_le_capFn D hT.1 f hxy hx hy
      unfold edgeFaceTax; rw [hsq]; linarith only [hc]
    dsimp only [taxOf]; rw [ite_eq_right hnot_g2, add_zero]
    by_cases h1 : f = g1
    · rw [ite_eq_left h1, ite_eq_right (fun h3 => hnot_13 ⟨h1, h3⟩), add_zero]
      have hle := hcap_le hadj1'.1 (h1 ▸ hg1a) (h1 ▸ hg1v)
      dsimp only [q1, p0, p1]; linarith only [hle]
    · by_cases h3 : f = g3
      · rw [ite_eq_right h1, ite_eq_left h3, zero_add]
        have hle := hcap_le hadj3'.1 (h3 ▸ hg3u) (h3 ▸ hg3b)
        dsimp only [q3, p2, p3]; linarith only [hle]
      · rw [ite_eq_right h1, ite_eq_right h3, add_zero, mul_zero]
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le)
  rcases (show D.B = 16 ∨ D.B = 17 ∨ D.B = 18 ∨ D.B = 19 by omega) with h16 | h17 | h18 | h19
  · have hlk : ∃ tgtM, ocLookupTgt 5 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run_free D hT (by decide) hm'1 (ftcShortSideG5_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inl ⟨rfl, h16, hm'1, by omega, rfl, rfl⟩) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_ub hshared_deg1 hshared_tax
  · have hlk : ∃ tgtM, ocLookupTgt 6 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run_free D hT (by decide) hm'1 (ftcShortSideG6_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inr (Or.inl ⟨rfl, h17, hm'1, by omega, rfl, rfl⟩)) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_ub hshared_deg1 hshared_tax
  · have hlk : ∃ tgtM, ocLookupTgt 7 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run_free D hT (by decide) hm'1 (ftcShortSideG7_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inr (Or.inr (Or.inl ⟨rfl, h18, hm'1, by omega, rfl, rfl⟩))) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_ub hshared_deg1 hshared_tax
  · have hlk : ∃ tgtM, ocLookupTgt 7 3 (min m' 6) = some tgtM := by interval_cases m' <;> exact ⟨_, rfl⟩
    obtain ⟨tgtM, hlk⟩ := hlk
    exact ftc_threeEdge_short_side_run_free D hT (by decide) hm'1 (ftcShortSideG7_line D hT) hlk
      (ftc_shortSide_budget_check (Or.inr (Or.inr (Or.inr ⟨rfl, h19, hm'1, by omega, rfl, rfl⟩))) hlk)
      S remE' taxFaces taxOf hdom'.1 hdom6 hrem_card' hgap' hFout_eq
      hpsi_7_20 hS_le hrem_in_S htax_sub htax_ub hshared_deg1 hshared_tax

private lemma ftc_threeEdge_psi_ss_tax (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D u
    let p2 := scaledCenter D v
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    threeEdgePsi (min m 6) (chainPolarSpan D m a) + 9 / 50 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
      edgeFaceTax (length (vsub p2 p1) / upperRadius) := by
  intro p0 p1 p2 p3
  have hu := upperRadius_pos
  have hd_pos : 0 < chainPolarSpan D m a := Finset.sum_pos
    (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_lt2 := ftc_threeEdge_chain_dCap_lt_two D hT hm1 hm9 hmB hadj1 hadj2 hadj3
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  let q3 : Point := (p3.1 / upperRadius, p3.2 / upperRadius)
  have hlen_div : ∀ x y : Point,
      length (vsub (y.1 / upperRadius, y.2 / upperRadius) (x.1 / upperRadius, x.2 / upperRadius)) =
      length (vsub y x) / upperRadius := fun x y => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; exact add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ x y : Point,
      cross (x.1 / upperRadius, x.2 / upperRadius) (y.1 / upperRadius, y.2 / upperRadius) =
      cross x y / upperRadius ^ 2 := fun x y => by dsimp [cross]; field_simp [hu.ne']
  obtain ⟨hx6, hss⟩ := ftc_three_edge_chain_ss_tax_bound q0 q1 q2 q3
    (by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le)
    (by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le)
    (by rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj3).le)
  rw [hcr_div, hcr_div, hcr_div, hcr_div, hlen_div] at hss
  set xv := length (vsub q3 q0)
  have hx_sq : xv ^ 2 = sqDist p0 p3 / upperRadius ^ 2 := by
    dsimp [xv]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hcr03 : cross p0 p3 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin (chainPolarSpan D m a) := by
    dsimp only [p0, p3]; rw [hid.2.2.2.1]; dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']
  have hchord : sqDist p0 p3 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos (chainPolarSpan D m a)) := by
    have hsq : sqDist p0 p3 = length p0 ^ 2 + length p3 ^ 2 - 2 * dot p0 p3 := by rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p3 = length p0 * length p3 * Real.cos (chainPolarSpan D m a) from hid.2.2.1]
    dsimp [s1, s2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hP_le := ftc_threeEdgeP_le_prod D hT a hm1
  have h4z : 4 * threeEdgeZ m (chainPolarSpan D m a) ≤ xv ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    nlinarith only [mul_le_mul_of_nonneg_right hP_le (sub_nonneg.mpr (Real.cos_le_one (chainPolarSpan D m a))), sq_nonneg (s1 - s2)]
  have hz_nn : 0 ≤ threeEdgeZ m (chainPolarSpan D m a) := by
    unfold threeEdgeZ
    have hPnn : 0 ≤ threeEdgeP m (chainPolarSpan D m a) := by unfold threeEdgeP; split_ifs <;> positivity
    exact div_nonneg (mul_nonneg hPnn (sub_nonneg.mpr (Real.cos_le_one _))) (by norm_num)
  have h2sz : 2 * Real.sqrt (threeEdgeZ m (chainPolarSpan D m a)) ≤ xv := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m (chainPolarSpan D m a))) ^ 2 ≤ xv ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m (chainPolarSpan D m a)), length_nonneg (vsub q3 q0)]
  have hf3 := ftc_threeEdgeFbar3_anti ⟨by positivity, h2sz.trans hx6⟩ ⟨length_nonneg _, hx6⟩ h2sz
  have hsec : threeEdgeP m (chainPolarSpan D m a) * Real.sin (chainPolarSpan D m a) / 2 ≤ cross p0 p3 / (2 * upperRadius ^ 2) := by
    rw [hcr03]; linarith only [mul_le_mul_of_nonneg_right hP_le (Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith only [hd_lt2, Real.pi_gt_three]))]
  have hpm : threeEdgePsi m (chainPolarSpan D m a) + 9 / 50 ≤
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
      edgeFaceTax (length (vsub p2 p1) / upperRadius) := by
    have hcr_eq : (cross p0 p3 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 -
        cross p1 p2 / upperRadius ^ 2 - cross p2 p3 / upperRadius ^ 2) / 2 =
        cross p0 p3 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by ring
    have hiff : threeEdgeZ m (chainPolarSpan D m a) ≤ 4 ↔
        2 * Real.sqrt (threeEdgeZ m (chainPolarSpan D m a)) ≤ 4 := by
      constructor
      · intro h
        have hsr : Real.sqrt (threeEdgeZ m (chainPolarSpan D m a)) ≤ 2 :=
          (Real.sqrt_le_sqrt h).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        linarith only [hsr]
      · intro h
        have hsr : Real.sqrt (threeEdgeZ m (chainPolarSpan D m a)) ≤ 2 := by linarith only [h]
        have hsq := sq_le_sq' (by linarith only [Real.sqrt_nonneg (threeEdgeZ m (chainPolarSpan D m a))]) hsr
        rw [Real.sq_sqrt hz_nn] at hsq; linarith only [hsq]
    have hpsi_eq : threeEdgePsi m (chainPolarSpan D m a) =
        threeEdgeP m (chainPolarSpan D m a) * Real.sin (chainPolarSpan D m a) / 2 -
        threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m (chainPolarSpan D m a))) := by
      unfold threeEdgePsi threeEdgeFbar3; dsimp only
      by_cases hz4 : threeEdgeZ m (chainPolarSpan D m a) ≤ 4
      · rw [ite_eq_left hz4, ite_eq_left (hiff.mp hz4)]
      · rw [ite_eq_right hz4, ite_eq_right (mt hiff.mpr hz4)]
    rw [hcr_eq] at hss; rw [hpsi_eq]; linarith only [hss, hf3, hsec]
  by_cases hm6 : m ≤ 6
  · simpa [min_eq_left hm6] using hpm
  · obtain ⟨_, hPe⟩ := ftc_threeEdgePsi_eq_six_of_ge_six (by omega : 6 ≤ m) hd_lt2.le
    rw [min_eq_right (by omega), ← hPe]; exact hpm

private lemma ftc_deep_site_forces_three_inside (D : RadialStrictVoronoiCover 30 radius)
    {u v : Fin D.m} {S : Finset D.Face} {z : Fin D.m} {f : D.Face}
    (hzD : z ∈ DeepSites D) (hzf : z ∈ f.val) (hfS : f ∈ S)
    (huNotD : u ∉ DeepSites D) (hvNotD : v ∉ DeepSites D)
    (hIcl : ∀ w ∈ enclosedInterior D u v S, ∀ g : D.Face, w ∈ g.val → g ∈ S) :
    3 ≤ (enclosedInterior D u v S).card := by
  have hzInt := DeepSites_subset_interior D hzD
  have hzNeU : z ≠ u := fun h => huNotD (h ▸ hzD)
  have hzNeV : z ≠ v := fun h => hvNotD (h ▸ hzD)
  have hzI : z ∈ enclosedInterior D u v S := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hzInt, by simp [hzNeU, hzNeV]⟩, f, hfS, hzf⟩
  have hdeg4 : 4 ≤ (neighbors D.center z).card := interior_degree_ge_four D hzInt
  have hsub : (neighbors D.center z) \ {u, v} ⊆ enclosedInterior D u v S := fun w hw => by
    obtain ⟨hwn, hnotUV⟩ := Finset.mem_sdiff.mp hw
    have hadj := mem_neighbors.mp hwn
    have hwInt : w ∈ D.interiorSites := deep_neighbor_mem_interior D hzD hadj
    obtain ⟨g, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
    have hzg : z ∈ g.val := by
      rcases ((edgeOfAdjacent hadj).mem_iff z).mp (by simp [edgeOfAdjacent]) with h | h
      · exact h ▸ h1
      · exact h ▸ h2
    have hwg : w ∈ g.val := by
      rcases ((edgeOfAdjacent hadj).mem_iff w).mp (by simp [edgeOfAdjacent]) with h | h
      · exact h ▸ h1
      · exact h ▸ h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwInt, hnotUV⟩, g, hIcl z hzI g hzg, hwg⟩
  have h2 : 2 ≤ ((neighbors D.center z) \ {u, v}).card := by
    have := Finset.card_sdiff_add_card_inter (neighbors D.center z) {u, v}
    have hle2 : (neighbors D.center z ∩ {u, v}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  have hzNotS : z ∉ (neighbors D.center z) \ {u, v} := fun h =>
    (mem_neighbors.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have h3 := Finset.card_le_card (Finset.insert_subset hzI hsub)
  rw [Finset.card_insert_of_notMem hzNotS] at h3; omega

private lemma ftc_threeEdge_cap_dir_and_card (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (hCoeff : ∀ e : Edge D.center,
      edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S) e =
        if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        then 1 else 0) :
    let V_rim : Finset (Fin D.m) :=
      ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u}
    (∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
    (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S) ∧
    (∀ f ∈ S, f.val ⊆ V_rim ∪ enclosedInterior D u v S) ∧
    directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
    m + 1 + 2 * (enclosedInterior D u v S).card ≤ S.card := by
  intro V_rim
  have hB7 := seven_le_boundary D
  have huNB := (mem_interiorSites_iff D u).mp huInt; have hvNB := (mem_interiorSites_iff D v).mp hvInt
  have hBnd_unique : ∀ k : Fin D.B,
      edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S)
        (edgeOfAdjacent (boundary_next_adjacent D k)) =
      DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S (boundaryEdgeFace D k) := fun k => by
    unfold edgeCoefficient
    rw [Finset.sum_eq_single (boundaryEdgeFace D k)]
    · have ht : touch (boundaryEdgeFace D k) (edgeOfAdjacent (boundary_next_adjacent D k)) := by
        intro z hz; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact boundaryEdgeFace_mem_left D k
        · exact boundaryEdgeFace_mem_right D k
      unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary
      rw [ite_eq_left ht, mul_one]
    · intro f _ hne
      have hnt : ¬ touch f (edgeOfAdjacent (boundary_next_adjacent D k)) := fun ht =>
        hne (boundaryEdgeFace_unique D k (ht (by simp [edgeOfAdjacent])) (ht (by simp [edgeOfAdjacent])))
      unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary
      rw [ite_eq_right hnt, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hArcIn : ∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S := fun t => by
    have h1 := hBnd_unique (ownerStep D t.val a)
    rw [hCoeff, ite_eq_left (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))] at h1
    by_contra hn; simp [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, hn] at h1
  have hOutNot : ∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S := fun t => by
    let k := ownerStep D (m + t.val) a
    have h1 := hBnd_unique k; rw [hCoeff] at h1
    have hnot : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1 ∨
        edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2 ∨
        edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3 ∨
        ∃ s : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
          edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a))) := by
      have hno : ∀ {x : Fin D.m}, x ∉ BoundarySites D →
          x ∉ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := fun hx hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> exact hx (h ▸ D.boundary.owner_boundary _)
      rintro (h | h | h | ⟨s, hs⟩)
      · exact hno huNB (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = {D.boundary.owner a, u} from congrArg Subtype.val h]; simp)
      · exact hno huNB (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = {u, v} from congrArg Subtype.val h]; simp)
      · exact hno hvNB (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = {v, D.boundary.owner (ownerStep D m a)} from congrArg Subtype.val h]; simp)
      · have hval : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
            {D.boundary.owner (ownerStep D s.val a), D.boundary.owner (D.boundary.next (ownerStep D s.val a))} := congrArg Subtype.val hs
        have hm1' : D.boundary.owner k ∈ ({D.boundary.owner (ownerStep D s.val a), D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset _) := by rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
        rcases hm1' with h' | h'
        · have := ftc_ownerStep_eq_iff D a (by omega) (by omega) (D.owner_injective h'); omega
        · have hk1 : k = D.boundary.next (ownerStep D s.val a) := D.owner_injective h'
          have hm2' : D.boundary.owner (D.boundary.next k) ∈ ({D.boundary.owner (ownerStep D s.val a), D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset _) := by rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
          rcases hm2' with h2 | h2
          · exact ftc_boundary_next2_ne_self D (ownerStep D s.val a) (by rw [← hk1]; exact D.owner_injective h2)
          · exact ftc_boundary_next_ne_self D (ownerStep D s.val a) (hk1.symm.trans (D.boundary.next_injective (D.owner_injective h2)))
    rw [ite_eq_right hnot] at h1
    intro hmem; unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator at h1
    rw [ite_eq_left hmem] at h1; exact zero_ne_one h1
  have hSub : ∀ f ∈ S, f.val ⊆ V_rim ∪ enclosedInterior D u v S := fun f hf w hwf => by
    by_cases hwB : w ∈ BoundarySites D
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      obtain ⟨j, rfl⟩ := (mem_BoundarySites_iff D w).mp hwB
      let r := (j.val + D.B - a.val) % D.B
      have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
      have hst : ownerStep D r a = j := by
        apply Fin.ext; rw [ownerStep_val]; dsimp [r]; have := a.isLt; have := j.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + (j.val + D.B - a.val) = j.val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      by_cases hle : r ≤ m
      · exact Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, by rw [hst]⟩
      · exfalso
        have hzero : ∀ e : Edge D.center, D.boundary.owner j ∈ e.val →
            edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S) e = 0 := fun e hje => by
          rw [hCoeff]; refine ite_eq_right ?_
          rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hje
            rcases hje with h' | h'
            · have hstep0 : ownerStep D r a = ownerStep D 0 a := hst.trans (D.owner_injective h')
              have := ftc_ownerStep_eq_iff D a (by omega) (by omega) hstep0; omega
            · exact huNB (h' ▸ D.boundary.owner_boundary j)
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hje
            rcases hje with h' | h'
            · exact huNB (h' ▸ D.boundary.owner_boundary j)
            · exact hvNB (h' ▸ D.boundary.owner_boundary j)
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hje
            rcases hje with h' | h'
            · exact hvNB (h' ▸ D.boundary.owner_boundary j)
            · have := ftc_ownerStep_eq_iff D a (by omega) (by omega) (hst.trans (D.owner_injective h')); omega
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hje
            rcases hje with h' | h'
            · have := ftc_ownerStep_eq_iff D a (by omega) (by omega) (hst.trans (D.owner_injective h')); omega
            · have hstep : D.boundary.next (ownerStep D t.val a) = ownerStep D (t.val + 1) a :=
                (Function.iterate_succ_apply' D.boundary.next t.val a).symm
              have := ftc_ownerStep_eq_iff D a (by omega) (by omega) (hst.trans ((D.owner_injective h').trans hstep)); omega
        have hf0_not : boundaryEdgeFace D j ∉ S := by
          have := hOutNot ⟨r - m, by omega⟩
          rwa [show m + (r - m) = r by omega, hst] at this
        have h0 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.incident_faces_zero_of_one_zero
          D.normalizedCover (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S)
          (D.boundary.owner j) hzero (boundaryEdgeFace D j) (boundaryEdgeFace_mem_left D j)
          (by simp [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, hf0_not]) f hwf
        simp [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, hf] at h0
    · by_cases hwu : w = u
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hwu]))
      · by_cases hwv : w = v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hwv]))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(mem_interiorSites_iff D w).mpr hwB, by simp [hwu, hwv]⟩, f, hf, hwf⟩)
  let arcD : Finset (Fin D.m × Fin D.m) := (Finset.univ : Finset (Fin m)).image (fun t =>
    (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))))
  have hDir : directedBoundaryOf D S = arcD ∪ {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} := by
    have hiff_undir : ∀ x y : Fin D.m, (x, y) ∈ directedBoundaryOf D S ∨ (y, x) ∈ directedBoundaryOf D S ↔
        ({x, y} : Finset _) = {D.boundary.owner a, u} ∨ ({x, y} : Finset _) = {u, v} ∨
        ({x, y} : Finset _) = {v, D.boundary.owner (ownerStep D m a)} ∨
        ∃ t : Fin m, ({x, y} : Finset _) = {D.boundary.owner (ownerStep D t.val a),
          D.boundary.owner (D.boundary.next (ownerStep D t.val a))} := fun x y => by
      constructor
      · intro hor
        have hadj : VoronoiAdjacent D.center x y := by
          rcases hor with h | h
          · exact directedBoundaryOf_adjacent D h
          · exact (directedBoundaryOf_adjacent D h).symm
        have h1 := (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff
          D S (edgeOfAdjacent hadj) hadj.1 rfl).1.mpr hor
        rw [hCoeff] at h1
        by_cases hc : edgeOfAdjacent hadj = edgeOfAdjacent hadj1 ∨ edgeOfAdjacent hadj = edgeOfAdjacent hadj2 ∨
            edgeOfAdjacent hadj = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, edgeOfAdjacent hadj = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        · rcases hc with h | h | h | ⟨t, h⟩
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (Or.inl (congrArg Subtype.val h))
          · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
          · exact Or.inr (Or.inr (Or.inr ⟨t, congrArg Subtype.val h⟩))
        · rw [ite_eq_right hc] at h1; exact absurd h1 (by decide)
      · intro hc
        have hne_pair : ∀ {p q : Fin D.m}, p ≠ q → ({x, y} : Finset _) = {p, q} → x ≠ y := fun hpq heq hxy => by
          subst hxy; have := congrArg Finset.card heq; rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hpq] at this; omega
        rcases hc with h | h | h | ⟨t, h⟩
        · exact (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff
            D S (edgeOfAdjacent hadj1) (hne_pair hadj1.1 h) h.symm).1.mp (by rw [hCoeff, ite_eq_left (Or.inl rfl)])
        · exact (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff
            D S (edgeOfAdjacent hadj2) (hne_pair hadj2.1 h) h.symm).1.mp (by rw [hCoeff, ite_eq_left (Or.inr (Or.inl rfl))])
        · exact (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff
            D S (edgeOfAdjacent hadj3) (hne_pair hadj3.1 h) h.symm).1.mp (by rw [hCoeff, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))])
        · exact (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff
            D S (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)))
            (hne_pair (boundary_next_adjacent D (ownerStep D t.val a)).1 h) h.symm).1.mp
            (by rw [hCoeff, ite_eq_left (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))])
    have hno_both : ∀ e : Fin D.m × Fin D.m, e ∈ directedBoundaryOf D S → e.swap ∉ directedBoundaryOf D S := fun e h1 h2 => by
      obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h2).1
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_biUnion.mpr ⟨f, hfS, hfdir⟩)
    have hfwd_out : ∀ t : Fin m, (D.boundary.owner (ownerStep D t.val a),
        D.boundary.owner (D.boundary.next (ownerStep D t.val a))) ∈ directedBoundaryOf D S := fun t => by
      rcases (hiff_undir _ _).mpr (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))) with h | h
      · exact h
      · exact (ftc_outer_edge_not_swap_in_dir D S h
          (Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩)).elim
    have hu_in_or_out : (u, D.boundary.owner a) ∈ directedBoundaryOf D S := by
      rcases (hiff_undir u (D.boundary.owner a)).mpr (Or.inl (Finset.pair_comm _ _)) with h | h
      · exact h
      · exfalso
        have h0 := hfwd_out ⟨0, by omega⟩
        have hfilt_sub : ({(D.boundary.owner a, u), (D.boundary.owner a, D.boundary.owner (D.boundary.next a))} : Finset _) ⊆
            (directedBoundaryOf D S).filter (fun e => e.1 = D.boundary.owner a) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h, rfl⟩
          · exact Finset.mem_filter.mpr ⟨h0, rfl⟩
        have hne_e : (D.boundary.owner a, u) ≠ (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) := fun heq =>
          huNB (by have h' : u = D.boundary.owner (D.boundary.next a) := congrArg Prod.snd heq; exact h' ▸ D.boundary.owner_boundary _)
        have h2 : 2 ≤ ((directedBoundaryOf D S).filter (fun e => e.1 = D.boundary.owner a)).card := by
          have := Finset.card_le_card hfilt_sub; rwa [Finset.card_pair hne_e] at this
        have hbal := directedBoundaryOf_out_eq_in D S (D.boundary.owner a)
        rw [hbal] at h2
        have hle1 : ((directedBoundaryOf D S).filter (fun e => e.2 = D.boundary.owner a)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun e1 h1 e2 h2' => ?_
          have hp : ∀ e ∈ (directedBoundaryOf D S).filter (fun e => e.2 = D.boundary.owner a),
              e = (u, D.boundary.owner a) := fun e he => by
            obtain ⟨heD, he2⟩ := Finset.mem_filter.mp he
            rcases (hiff_undir e.1 e.2).mp (Or.inl heD) with hp' | hp' | hp' | ⟨t, hp'⟩
            · have hm' : e.1 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with h1' | h1'
              · exact ((directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)).elim
              · exact Prod.ext h1' he2
            · have hm' : D.boundary.owner a ∈ ({u, v} : Finset _) := by rw [← hp', ← he2]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with h1' | h1'
              · exact (huNB (h1'.symm ▸ D.boundary.owner_boundary a)).elim
              · exact (hvNB (h1'.symm ▸ D.boundary.owner_boundary a)).elim
            · have hm' : D.boundary.owner a ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp', ← he2]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with h1' | h1'
              · exact (hvNB (h1'.symm ▸ D.boundary.owner_boundary a)).elim
              · have := ftc_ownerStep_eq_iff D a (by omega) (by omega) (show ownerStep D 0 a = ownerStep D m a from D.owner_injective h1'); omega
            · have hout : e = (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))) := by
                have hne1 : e.1 ≠ e.2 := (directedBoundaryOf_adjacent D heD).1
                have hm1 : e.1 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
                have hm2 : e.2 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
                rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
                · exact (hne1 (h1'.trans h2'.symm)).elim
                · exact Prod.ext h1' h2'
                · exact (ftc_outer_edge_not_swap_in_dir D S heD (by rw [show e.swap = (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))) from Prod.ext h2' h1']; exact Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩)).elim
                · exact (hne1 (h1'.trans h2'.symm)).elim
              have he2' : D.boundary.owner (D.boundary.next (ownerStep D t.val a)) = D.boundary.owner a := by
                rw [← he2]; exact (congrArg Prod.snd hout).symm
              have hstep : D.boundary.next (ownerStep D t.val a) = ownerStep D (t.val + 1) a :=
                (Function.iterate_succ_apply' D.boundary.next t.val a).symm
              have := ftc_ownerStep_eq_iff D a (by omega) (by omega) (show ownerStep D (t.val + 1) a = ownerStep D 0 a from by rw [← hstep]; exact D.owner_injective he2'); omega
          rw [hp e1 h1, hp e2 h2']
        omega
    have hvu : (v, u) ∈ directedBoundaryOf D S := by
      rcases (hiff_undir v u).mpr (Or.inr (Or.inl (Finset.pair_comm _ _))) with h | h
      · exact h
      · exfalso
        have hbal := directedBoundaryOf_out_eq_in D S u
        have h2 : 2 ≤ ((directedBoundaryOf D S).filter (fun e => e.1 = u)).card := by
          have hsub : ({(u, D.boundary.owner a), (u, v)} : Finset _) ⊆ (directedBoundaryOf D S).filter (fun e => e.1 = u) := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hu_in_or_out, rfl⟩
            · exact Finset.mem_filter.mpr ⟨h, rfl⟩
          have := Finset.card_le_card hsub; rwa [Finset.card_pair (fun h' => hvNB (by have h'' : D.boundary.owner a = v := congrArg Prod.snd h'; exact h'' ▸ D.boundary.owner_boundary a))] at this
        rw [hbal] at h2
        have hle1 : ((directedBoundaryOf D S).filter (fun e => e.2 = u)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun e1 h1 e2 h2' => ?_
          have hp : ∀ e ∈ (directedBoundaryOf D S).filter (fun e => e.2 = u), e = (D.boundary.owner a, u) ∨ e = (v, u) := fun e he => by
            obtain ⟨heD, he2⟩ := Finset.mem_filter.mp he
            rcases (hiff_undir e.1 e.2).mp (Or.inl heD) with hp' | hp' | hp' | ⟨t, hp'⟩
            · have hm' : e.1 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with h1' | h1'
              · exact Or.inl (Prod.ext h1' he2)
              · exact ((directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)).elim
            · have hm' : e.1 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with h1' | h1'
              · exact ((directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)).elim
              · exact Or.inr (Prod.ext h1' he2)
            · have hm' : u ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp', ← he2]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with h1' | h1'
              · exact (huv h1').elim
              · exact (huNB (h1' ▸ D.boundary.owner_boundary _)).elim
            · have hm' : u ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp', ← he2]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with h1' | h1' <;> exact (huNB (h1' ▸ D.boundary.owner_boundary _)).elim
          rcases hp e1 h1 with rfl | rfl <;> rcases hp e2 h2' with rfl | rfl
          · rfl
          · exact (hno_both (u, D.boundary.owner a) hu_in_or_out (Finset.mem_filter.mp h1).1).elim
          · exact (hno_both (u, D.boundary.owner a) hu_in_or_out (Finset.mem_filter.mp h2').1).elim
          · rfl
        have hnot_in : ((directedBoundaryOf D S).filter (fun e => e.2 = u)) = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]
          intro he; obtain ⟨heD, he2⟩ := Finset.mem_filter.mp he
          rcases (hiff_undir e.1 e.2).mp (Or.inl heD) with hp' | hp' | hp' | ⟨t, hp'⟩
          · have hm' : e.1 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact hno_both (u, D.boundary.owner a) hu_in_or_out (by rwa [show (u, D.boundary.owner a).swap = e from (Prod.ext h1' he2).symm])
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
          · have hm' : e.1 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
            · exact hno_both (u, v) h (by rwa [show (u, v).swap = e from (Prod.ext h1' he2).symm])
          · have hm' : u ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact huv h1'
            · exact huNB (h1' ▸ D.boundary.owner_boundary _)
          · have hm' : u ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1' <;> exact huNB (h1' ▸ D.boundary.owner_boundary _)
        rw [hnot_in, Finset.card_empty] at h2; omega
    have homv : (D.boundary.owner (ownerStep D m a), v) ∈ directedBoundaryOf D S := by
      rcases (hiff_undir (D.boundary.owner (ownerStep D m a)) v).mpr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))) with h | h
      · exact h
      · exfalso
        have hbal := directedBoundaryOf_out_eq_in D S v
        have h2 : 2 ≤ ((directedBoundaryOf D S).filter (fun e => e.1 = v)).card := by
          have hsub : ({(v, u), (v, D.boundary.owner (ownerStep D m a))} : Finset _) ⊆ (directedBoundaryOf D S).filter (fun e => e.1 = v) := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hvu, rfl⟩
            · exact Finset.mem_filter.mpr ⟨h, rfl⟩
          have := Finset.card_le_card hsub; rwa [Finset.card_pair (fun h' => huNB (by have h'' : u = D.boundary.owner (ownerStep D m a) := congrArg Prod.snd h'; exact h'' ▸ D.boundary.owner_boundary _))] at this
        rw [hbal] at h2
        have hemp : ((directedBoundaryOf D S).filter (fun e => e.2 = v)) = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]
          intro he; obtain ⟨heD, he2⟩ := Finset.mem_filter.mp he
          rcases (hiff_undir e.1 e.2).mp (Or.inl heD) with hp' | hp' | hp' | ⟨t, hp'⟩
          · have hm' : v ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact hvNB (h1' ▸ D.boundary.owner_boundary _)
            · exact huv h1'.symm
          · have hm' : e.1 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact hno_both (v, u) hvu (by rwa [show (v, u).swap = e from (Prod.ext h1' he2).symm])
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
          · have hm' : e.1 ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp']; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1'
            · exact (directedBoundaryOf_adjacent D heD).1 (h1'.trans he2.symm)
            · exact hno_both (v, D.boundary.owner (ownerStep D m a)) h (by rwa [show (v, D.boundary.owner (ownerStep D m a)).swap = e from (Prod.ext h1' he2).symm])
          · have hm' : v ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp', ← he2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with h1' | h1' <;> exact hvNB (h1' ▸ D.boundary.owner_boundary _)
        rw [hemp, Finset.card_empty] at h2; omega
    ext e; simp only [arcD, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      have hne := (directedBoundaryOf_adjacent D he).1
      rcases (hiff_undir e.1 e.2).mp (Or.inl he) with hp' | hp' | hp' | ⟨t, hp'⟩
      · have h1 : e.1 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({D.boundary.owner a, u} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · exact (hno_both (u, D.boundary.owner a) hu_in_or_out (by rwa [show (u, D.boundary.owner a).swap = e from (Prod.ext ha1 hb1).symm])).elim
        · right; exact Or.inr (Or.inr (Prod.ext ha1 hb1))
        · exact (hne (ha1.trans hb1.symm)).elim
      · have h1 : e.1 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({u, v} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · exact (hno_both (v, u) hvu (by rwa [show (v, u).swap = e from (Prod.ext ha1 hb1).symm])).elim
        · right; exact Or.inr (Or.inl (Prod.ext ha1 hb1))
        · exact (hne (ha1.trans hb1.symm)).elim
      · have h1 : e.1 ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({v, D.boundary.owner (ownerStep D m a)} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · exact (hno_both (D.boundary.owner (ownerStep D m a), v) homv (by rwa [show (D.boundary.owner (ownerStep D m a), v).swap = e from (Prod.ext ha1 hb1).symm])).elim
        · right; exact Or.inl (Prod.ext ha1 hb1)
        · exact (hne (ha1.trans hb1.symm)).elim
      · have h1 : e.1 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
        have h2 : e.2 ∈ ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) := by rw [← hp']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · left; exact ⟨t, (Prod.ext ha1 hb1).symm⟩
        · exact (ftc_outer_edge_not_swap_in_dir D S he (by rw [show e.swap = (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))) from Prod.ext hb1 ha1]; exact Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩)).elim
        · exact (hne (ha1.trans hb1.symm)).elim
    · rintro (⟨t, rfl⟩ | rfl | rfl | rfl)
      · exact hfwd_out t
      · exact homv
      · exact hvu
      · exact hu_in_or_out
  let L := m + 3
  let w : Fin L → Fin D.m := fun t =>
    if t.val ≤ m then D.boundary.owner (ownerStep D t.val a)
    else if t.val = m + 1 then v else u
  have hwInj : Function.Injective w := fun x y h => by
    dsimp only [w] at h
    split_ifs at h with hx hy hy hx1 hy1 hy1 hx1 hy1
    · exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp (by rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact D.owner_injective h))
    · exact (hvNB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (huNB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (hvNB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact Fin.ext (by omega)
    · exact (huv h.symm).elim
    · exact (huNB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact (huv h).elim
    · exact Fin.ext (by dsimp [L] at *; omega)
  have hVrim_eq : Finset.univ.image w = V_rim := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, V_rim, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩; dsimp only [w]; split_ifs with h1 h2
      · left; exact ⟨⟨t.val, by omega⟩, rfl⟩
      · right; exact Or.inl rfl
      · right; exact Or.inr rfl
    · rintro (⟨t, rfl⟩ | rfl | rfl)
      · exact ⟨⟨t.val, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_left (by omega)]⟩
      · exact ⟨⟨m + 1, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_right (by omega), ite_eq_left rfl]⟩
      · exact ⟨⟨m + 2, by dsimp [L]; omega⟩, by dsimp [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  let E_rim : Finset (Edge D.center) :=
    insert (edgeOfAdjacent hadj1) (insert (edgeOfAdjacent hadj2) (insert (edgeOfAdjacent hadj3)
      ((Finset.univ : Finset (Fin m)).image (fun t => edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))))))
  have hhadjW : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (finRotate L t)) := fun t => by
    have hrv : (finRotate L t).val = (t.val + 1) % L := finRotate_val t
    by_cases hlt : t.val < m
    · have hr : (finRotate L t).val = t.val + 1 := by rw [hrv, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
      dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega),
        show ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) from Function.iterate_succ_apply' D.boundary.next t.val a]
      exact boundary_next_adjacent D _
    · by_cases hm_eq : t.val = m
      · have hr : (finRotate L t).val = m + 1 := by rw [hrv, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
        dsimp only [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl]; exact hadj3.symm
      · by_cases hm1_eq : t.val = m + 1
        · have hr : (finRotate L t).val = m + 2 := by rw [hrv, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          dsimp only [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hadj2.symm
        · have hm2 : t.val = m + 2 := by dsimp [L] at t; omega
          have hr : (finRotate L t).val = 0 := by rw [hrv, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
          dsimp only [w]; rw [hm2, ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (Nat.zero_le m)]; exact hadj1.symm
  have hErim_eq : E_rim = Finset.univ.image (fun t : Fin L => edgeOfAdjacent (hhadjW t)) := by
    ext e; simp only [E_rim, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · exact ⟨⟨m + 2, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (finRotate L ⟨m + 2, by dsimp [L]; omega⟩).val = 0 := by
            rw [finRotate_val]; change (m + 2 + 1) % (m + 3) = 0; rw [show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
          change ({w ⟨m + 2, _⟩, w _} : Finset _) = {D.boundary.owner a, u}; dsimp [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (Nat.zero_le m), Finset.pair_comm]; rfl)⟩
      · exact ⟨⟨m + 1, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (finRotate L ⟨m + 1, by dsimp [L]; omega⟩).val = m + 2 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
          change ({w ⟨m + 1, _⟩, w _} : Finset _) = {u, v}; dsimp [w]; rw [ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega), ite_eq_right (by omega), Finset.pair_comm])⟩
      · exact ⟨⟨m, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (finRotate L ⟨m, by dsimp [L]; omega⟩).val = m + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
          change ({w ⟨m, _⟩, w _} : Finset _) = {v, D.boundary.owner (ownerStep D m a)}; dsimp [w]; rw [ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm])⟩
      · exact ⟨⟨t.val, by dsimp [L]; omega⟩, Subtype.ext (by
          have hr : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
          change ({w ⟨t.val, _⟩, w _} : Finset _) = {D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))}
          dsimp [w]; rw [ite_eq_left (Nat.le_of_lt t.isLt), hr, ite_eq_left (Nat.succ_le_of_lt t.isLt),
            show ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) from Function.iterate_succ_apply' D.boundary.next t.val a])⟩
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < m
      · right; right; right; refine ⟨⟨t.val, hlt⟩, Subtype.ext ?_⟩
        have hr : (finRotate L t).val = t.val + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        change ({D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset _) = {w t, w _}
        dsimp [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega),
          show ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) from Function.iterate_succ_apply' D.boundary.next t.val a]
      · by_cases hm_eq : t.val = m
        · right; right; left; apply Subtype.ext
          have hr : (finRotate L t).val = m + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          change ({w t, w _} : Finset _) = {v, D.boundary.owner (ownerStep D m a)}; dsimp [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm]
        · by_cases hm1_eq : t.val = m + 1
          · right; left; apply Subtype.ext
            have hr : (finRotate L t).val = m + 2 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
            change ({w t, w _} : Finset _) = {u, v}; dsimp [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega), ite_eq_right (by omega), Finset.pair_comm]
          · left; apply Subtype.ext
            have hm2 : t.val = m + 2 := by dsimp [L] at t; omega
            have hr : (finRotate L t).val = 0 := by rw [finRotate_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
            change ({w t, w _} : Finset _) = {D.boundary.owner a, u}; dsimp [w]; rw [hm2, ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (Nat.zero_le m), Finset.pair_comm]; rfl
  have hEinj : Function.Injective (fun t : Fin L => edgeOfAdjacent (hhadjW t)) := fun x y h => by
    have hv := congrArg Subtype.val h; change ({w x, w (finRotate L x)} : Finset _) = {w y, w (finRotate L y)} at hv
    have hm1 : w x ∈ ({w y, w (finRotate L y)} : Finset _) := by rw [← hv]; simp
    have hm2 : w (finRotate L x) ∈ ({w y, w (finRotate L y)} : Finset _) := by rw [← hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1
    · exact hwInj h1
    · rcases hm2 with h2 | h2
      · exfalso
        have hrot : finRotate L (finRotate L y) = y := by rw [← hwInj h1, hwInj h2]
        have hf := congrArg Fin.val hrot; rw [finRotate_val, finRotate_val, Nat.mod_add_mod] at hf
        have hyLt := y.isLt
        by_cases hlt : y.val + 2 < L
        · rw [Nat.mod_eq_of_lt hlt] at hf; omega
        · have hmod : (y.val + 1 + 1) % L = y.val + 2 - L := by
            have h1 : y.val + 1 + 1 = (y.val + 2 - L) + L := by dsimp [L] at hyLt hlt ⊢; omega
            have h2 : y.val + 2 - L < L := by dsimp [L] at hyLt hlt ⊢; omega
            calc (y.val + 1 + 1) % L = ((y.val + 2 - L) + L) % L := by congr 1
              _ = (y.val + 2 - L) % L := Nat.add_mod_right _ _
              _ = y.val + 2 - L := Nat.mod_eq_of_lt h2
          rw [hmod] at hf; dsimp [L] at *; omega
      · exact (finRotate L).injective (hwInj h2)
  have hDisjVI : Disjoint V_rim (enclosedInterior D u v S) := by
    rw [Finset.disjoint_left]; intro z hzV hzI
    obtain ⟨hzSdiff, _⟩ := Finset.mem_filter.mp hzI
    obtain ⟨hzInt, hzNotUV⟩ := Finset.mem_sdiff.mp hzSdiff
    simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hzV
    rcases hzV with ⟨t, rfl⟩ | rfl | rfl
    · exact (mem_interiorSites_iff D _).mp hzInt (D.boundary.owner_boundary _)
    · exact hzNotUV (by simp)
    · exact hzNotUV (by simp)
  have hIcl : ∀ z ∈ enclosedInterior D u v S, ∀ f : D.Face, z ∈ f.val → f ∈ S := fun z hz f hzf => by
    obtain ⟨hzSdiff, f0, hf0S, hzf0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzInt, hzNotUV⟩ := Finset.mem_sdiff.mp hzSdiff
    have hzNB := (mem_interiorSites_iff D z).mp hzInt
    have hzero : ∀ e : Edge D.center, z ∈ e.val →
        edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S) e = 0 := fun e hze => by
      rw [hCoeff]; refine ite_eq_right ?_
      rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h' | h'
        · exact hzNB (h' ▸ D.boundary.owner_boundary _)
        · exact hzNotUV (by simp [h'])
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h' | h' <;> exact hzNotUV (by simp [h'])
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h' | h'
        · exact hzNotUV (by simp [h'])
        · exact hzNB (h' ▸ D.boundary.owner_boundary _)
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with h' | h' <;> exact hzNB (h' ▸ D.boundary.owner_boundary _)
    have h1 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.incident_faces_zero_of_one_zero
      D.normalizedCover (fun g => 1 + DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S g) z
      (fun e hze => by
        have hadd : edgeCoefficient (fun g => 1 + DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S g) e =
            edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Finset.univ) e +
            edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S) e := by
          simp only [edgeCoefficient, DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator,
            Finset.mem_univ, ↓reduceIte, add_mul, Finset.sum_add_distrib]
        have hu0 : edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Finset.univ) e = 0 :=
          ftc_edgeCoeff_univ_zero_of_not_outer D e fun ⟨k, hk⟩ => by
            have hz' : z ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
              rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) = e.val from (congrArg Subtype.val hk).symm]; exact hze
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with h | h <;> exact hzNB (h ▸ D.boundary.owner_boundary _)
        rw [hadd, hu0, hzero e hze, add_zero])
      f0 hzf0 (by simp [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, hf0S]) f hzf
    by_contra hn; simp [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, hn] at h1
  have hRank := cap_face_count_ge D S V_rim (enclosedInterior D u v S) E_rim hDisjVI
    ⟨u, Finset.mem_union_right _ (by simp)⟩
    (by rw [hErim_eq, ← hVrim_eq, Finset.card_image_of_injective _ hEinj, Finset.card_image_of_injective _ hwInj])
    hSub hIcl
    (fun e => by
      have h1 := (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff D S e e.src_ne_dst e.val_eq).2.1
      rw [← h1, hCoeff]; simp only [E_rim, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      have heq_iff : (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) ↔
          (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) = e) := by
        simp only [eq_comm]
      constructor
      · intro h; rw [ite_eq_left (heq_iff.mpr h)]
      · intro h; by_contra hn; rw [ite_eq_right (fun hx => hn (heq_iff.mp hx))] at h; exact zero_ne_one h)
    (fun x hx u1 hu1 u2 hu2 => by
      rw [← hVrim_eq] at hu1 hu2
      obtain ⟨tu, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨tv, _, rfl⟩ := Finset.mem_image.mp hu2
      have hstep : ∀ t : Fin L, x (w t) = x (w (finRotate L t)) := fun t => by
        have hmem : edgeOfAdjacent (hhadjW t) ∈ E_rim := by rw [hErim_eq]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
        have hx' := hx _ hmem
        have hsrc : (edgeOfAdjacent (hhadjW t)).src ∈ ({w t, w (finRotate L t)} : Finset _) :=
          by simpa [edgeOfAdjacent] using ((edgeOfAdjacent (hhadjW t)).mem_iff (edgeOfAdjacent (hhadjW t)).src).mpr (Or.inl rfl)
        have hdst : (edgeOfAdjacent (hhadjW t)).dst ∈ ({w t, w (finRotate L t)} : Finset _) :=
          by simpa [edgeOfAdjacent] using ((edgeOfAdjacent (hhadjW t)).mem_iff (edgeOfAdjacent (hhadjW t)).dst).mpr (Or.inr rfl)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc hdst
        rcases hsrc with hs | hs <;> rcases hdst with hd | hd
        · exact ((edgeOfAdjacent (hhadjW t)).src_ne_dst (hs.trans hd.symm)).elim
        · rw [hs, hd] at hx'; exact hx'
        · rw [hs, hd] at hx'; exact hx'.symm
        · exact ((edgeOfAdjacent (hhadjW t)).src_ne_dst (hs.trans hd.symm)).elim
      have hiter : ∀ k : ℕ, x (w ⟨0, by dsimp [L]; omega⟩) = x (w ⟨k % L, Nat.mod_lt _ (by dsimp [L]; omega)⟩) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have hfin : finRotate L ⟨k % L, Nat.mod_lt _ (by dsimp [L]; omega)⟩ = ⟨(k + 1) % L, Nat.mod_lt _ (by dsimp [L]; omega)⟩ := by
            apply Fin.ext; rw [finRotate_val]; dsimp only; rw [Nat.mod_add_mod]
          rw [ih, hstep ⟨k % L, Nat.mod_lt _ (by dsimp [L]; omega)⟩, hfin]
      have hmod : ∀ u : Fin L, (⟨u.val % L, Nat.mod_lt _ (by dsimp [L]; omega)⟩ : Fin L) = u :=
        fun u => Fin.ext (Nat.mod_eq_of_lt u.isLt)
      have h1 := hiter tu.val; rw [hmod tu] at h1
      have h2 := hiter tv.val; rw [hmod tv] at h2
      exact h1.symm.trans h2)
  have hVcard : V_rim.card = m + 3 := by
    rw [← hVrim_eq, Finset.card_image_of_injective _ hwInj, Finset.card_univ, Fintype.card_fin]
  rw [hVcard] at hRank
  exact ⟨hArcIn, hOutNot, hSub, hDir, by omega⟩

private structure FtcDpCap (D : RadialStrictVoronoiCover 30 radius) where
  dpEdge : Finset (Fin D.m)
  s₁ : Fin D.m
  s₂ : Fin D.m
  a : Fin D.B
  m : ℕ
  u : Fin D.m
  v : Fin D.m
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  g2 : D.Face
  d : ℝ
  vCap : ℝ
  hEdge_eq : dpEdge = {s₁, s₂}
  hs1_pure : s₁ ∈ pureShellSites D
  hs2_pure : s₂ ∈ pureShellSites D
  hs_ne : s₁ ≠ s₂
  hm1 : 1 ≤ m
  hm9 : m ≤ 9
  hmB : m < D.B
  hu_ds : u ∈ deepShellSites D
  hv_ds : v ∈ deepShellSites D
  huv : u ≠ v
  hArc_eq : arc = (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
  hArc_card : arc.card = m
  hArc_in : ∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ faces
  hOut_not : ∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ faces
  hFaces_card : m + 5 ≤ faces.card
  hFaces_noDeep : ∀ f ∈ faces, ∀ z ∈ DeepSites D, z ∉ f.val
  hFaces_sub : ∀ f ∈ faces, f.val ⊆
    ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u, s₁, s₂}
  hDir_eq : directedBoundaryOf D faces =
    ((Finset.univ : Finset (Fin m)).image (fun t =>
      (D.boundary.owner (ownerStep D t.val a),
       D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
    {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)}
  hEnc_eq : enclosedInterior D u v faces = {s₁, s₂}
  hg2_not_in : g2 ∉ faces
  hg2_deep : ∃ z ∈ DeepSites D, z ∈ g2.val
  hg2_u : u ∈ g2.val
  hg2_v : v ∈ g2.val
  hd0 : 0 ≤ d
  hSumA : ∑ j ∈ arc, scaledPolarGap D j = d
  hAreaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 = vCap
  hDom : d ≤ min (2 * ((min m 6 : Nat) : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ (min m 6) d ≤ 9
  hSS_tax : threeEdgePsi (min m 6) d + 9 / 50 ≤
    vCap + edgeFaceTax (length (vsub (scaledCenter D v) (scaledCenter D u)) / upperRadius)
  hg2_ub : scaledFaceArea D g2 / upperRadius ^ 2 +
    edgeFaceTax (length (vsub (scaledCenter D v) (scaledCenter D u)) / upperRadius) ≤ A0

private lemma ftc_star_disjoint_of_shared_edge (D : RadialStrictVoronoiCover 30 radius)
    (Q S1 S2 : Finset D.Face) {x a b1 b2 : Fin D.m}
    (hxInt : x ∈ D.interiorSites)
    (hS1_noQ : ∀ f ∈ S1, f ∉ Q) (hS2_noQ : ∀ f ∈ S2, f ∉ Q)
    (hS1_bdry : ∀ e ∈ directedBoundaryOf D S1, e.1 = x ∨ e.2 = x → e = (x, a) ∨ e = (b1, x))
    (hS2_bdry : ∀ e ∈ directedBoundaryOf D S2, e.1 = x ∨ e.2 = x → e = (x, a) ∨ e = (b2, x))
    (hQ1 : ∀ g : D.Face, (x, b1) ∈ directedEdges (positiveTriangle g) → g ∉ S1 → g ∈ Q)
    (hQ2 : ∀ g : D.Face, (x, b2) ∈ directedEdges (positiveTriangle g) → g ∉ S2 → g ∈ Q)
    (hbx1 : (b1, x) ∈ directedBoundaryOf D S1)
    (hbx2 : (b2, x) ∈ directedBoundaryOf D S2)
    (hxa1 : (x, a) ∈ directedBoundaryOf D S1)
    (hxa2 : (x, a) ∈ directedBoundaryOf D S2) :
    b1 = b2 := by
  by_contra hne
  have hxNB := (mem_interiorSites_iff D x).mp hxInt
  let k := (neighbors D.center x).card
  obtain ⟨nbr, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle
    D.normalizedCover hxNB (k := k) rfl
  have hk_pos : 0 < k := lt_of_lt_of_le (by decide) (interior_degree_ge_four D hxInt)
  have hF_dir : ∀ i : Fin k, (x, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) ∧
      ((nbr (finRotate k i)).val, x) ∈ directedEdges (positiveTriangle (F i).val) := fun i => by
    let hst := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
      D.normalizedCover hxNB (nbr i)
    have hfi : (F i).val = hst.face.val := congrArg (fun q : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center x => q.val) (hcyc i).2
    have hrad : (x, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) := by
      rw [hfi]; exact hst.radial_edge
    have hfv : (F i).val.val = {x, (nbr i).val, (nbr (finRotate k i)).val} := by
      rw [hfi, hst.complete_faces]; exact congrArg (fun q => ({x, (nbr i).val, q.val} : Finset _)) (hcyc i).1
    have htri := ftc_pos_tri_dir D (F i).val x (nbr i).val (nbr (finRotate k i)).val hfv hrad
    exact ⟨hrad, by rw [htri]; simp⟩
  have hnbr_inj : Function.Injective nbr := fun i j h => by
    apply F.injective; rw [(hcyc i).2, (hcyc j).2, h]
  have hnbr_surj : Function.Surjective nbr := by
    have hcard : Fintype.card (Fin k) = Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center x) := by
      rw [Fintype.card_fin]
      exact (Fintype.card_of_subtype (neighbors D.center x) (fun _ => mem_neighbors)).symm
    exact (Fintype.bijective_iff_injective_and_card nbr |>.mpr ⟨hnbr_inj, hcard⟩).2
  have hex_i : ∀ y : Fin D.m, (x, y) ∈ directedBoundaryOf D S1 ∨ (y, x) ∈ directedBoundaryOf D S1 →
      ∃ i : Fin k, (nbr i).val = y := fun y hy => by
    have hadj : VoronoiAdjacent D.center x y := by
      rcases hy with h | h
      · exact directedBoundaryOf_adjacent D h
      · exact (directedBoundaryOf_adjacent D h).symm
    obtain ⟨i, hi⟩ := hnbr_surj ⟨y, hadj⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨i0, hi0⟩ := hex_i a (Or.inl hxa1)
  obtain ⟨i1, hi1⟩ := hex_i b1 (Or.inr hbx1)
  have ⟨i2, hi2⟩ : ∃ i : Fin k, (nbr i).val = b2 := by
    have hadj := (directedBoundaryOf_adjacent D hbx2).symm
    obtain ⟨i, hi⟩ := hnbr_surj ⟨b2, hadj⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hF0_in : ∀ (S : Finset D.Face), (x, a) ∈ directedBoundaryOf D S → (F i0).val ∈ S := fun S hxa => by
    obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hxa).1
    exact (directed_edge_unique D.normalizedCover g (F i0).val (x, a) hgd (hi0 ▸ (hF_dir i0).1)) ▸ hgS
  have hFn_out : ∀ (S : Finset D.Face) (b : Fin D.m) (ib : Fin k), (nbr ib).val = b →
      (b, x) ∈ directedBoundaryOf D S → (F ib).val ∉ S := fun S b ib hib hbx hFin => by
    have h1 : (x, b) ∈ directedEdges (positiveTriangle (F ib).val) := hib ▸ (hF_dir ib).1
    exact (Finset.mem_filter.mp hbx).2 (Finset.mem_biUnion.mpr ⟨(F ib).val, hFin, h1⟩)
  have hwalk : ∀ (S : Finset D.Face) (b : Fin D.m) (ib : Fin k), (nbr ib).val = b →
      (∀ e ∈ directedBoundaryOf D S, e.1 = x ∨ e.2 = x → e = (x, a) ∨ e = (b, x)) →
      (x, a) ∈ directedBoundaryOf D S → (b, x) ∈ directedBoundaryOf D S →
      ∀ r : ℕ, r < (ib.val + k - i0.val) % k →
        (F ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩).val ∈ S := fun S b ib hib hbd hxa hbx r => by
    induction r with
    | zero => intro _; simpa [Nat.mod_eq_of_lt i0.isLt] using hF0_in S hxa
    | succ r ih =>
      intro hr
      let idx : Fin k := ⟨(i0.val + r + 1) % k, Nat.mod_lt _ hk_pos⟩
      have hne_a : (nbr idx).val ≠ a := fun h => by
        have hv : (i0.val + r + 1) % k = i0.val := congrArg Fin.val (hnbr_inj (Subtype.ext (h.trans hi0.symm)))
        have hlt_k : r + 1 < k := lt_trans hr (Nat.mod_lt _ hk_pos)
        have hi0l := i0.isLt
        by_cases h2 : i0.val + r + 1 < k
        · rw [Nat.mod_eq_of_lt h2] at hv; omega
        · rw [show i0.val + r + 1 = (i0.val + r + 1 - k) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_b : (nbr idx).val ≠ b := fun h => by
        have hv : (i0.val + r + 1) % k = ib.val := congrArg Fin.val (hnbr_inj (Subtype.ext (h.trans hib.symm)))
        have hi0l := i0.isLt; have hibl := ib.isLt
        by_cases hle : i0.val ≤ ib.val
        · rw [show ib.val + k - i0.val = (ib.val - i0.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr
          rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hr
          by_cases h2 : i0.val + r + 1 < k
          · rw [Nat.mod_eq_of_lt h2] at hv; omega
          · rw [show i0.val + r + 1 = (i0.val + r + 1 - k) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hprev_in : (F ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩).val ∈ S := ih (by omega)
      have hrot_p : finRotate k ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩ = idx := by
        apply Fin.ext; rw [finRotate_val]; dsimp [idx]; rw [Nat.mod_add_mod]
      have h2' : ((nbr idx).val, x) ∈ directedEdges (positiveTriangle (F ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩).val) := by
        have := (hF_dir ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩).2; rwa [hrot_p] at this
      by_contra hnot
      have hed : ((nbr idx).val, x) ∈ directedBoundaryOf D S := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(F ⟨(i0.val + r) % k, Nat.mod_lt _ hk_pos⟩).val, hprev_in, h2'⟩, fun h => by
          obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp h
          exact hnot ((directed_edge_unique D.normalizedCover (F idx).val g (x, (nbr idx).val) (hF_dir idx).1 hgd) ▸ hgS)⟩
      rcases hbd _ hed (Or.inr rfl) with heq | heq
      · exact (directedBoundaryOf_adjacent D hxa1).1 (by simpa using congrArg Prod.snd heq)
      · exact hne_b (by simpa using congrArg Prod.fst heq)
  let d1 := (i1.val + k - i0.val) % k
  let d2 := (i2.val + k - i0.val) % k
  have hidx_eq : ∀ d : ℕ, d = d1 → (⟨(i0.val + d) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i1 := fun d hd => by
    apply Fin.ext; dsimp; rw [hd]; dsimp [d1]; have := i0.isLt; have := i1.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i0.val + (i1.val + k - i0.val) = i1.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i1.isLt]
  have hidx_eq2 : ∀ d : ℕ, d = d2 → (⟨(i0.val + d) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i2 := fun d hd => by
    apply Fin.ext; dsimp; rw [hd]; dsimp [d2]; have := i0.isLt; have := i2.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i0.val + (i2.val + k - i0.val) = i2.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  have hF1_Q : (F i1).val ∈ Q := hQ1 (F i1).val (hi1 ▸ (hF_dir i1).1) (hFn_out S1 b1 i1 hi1 hbx1)
  rcases lt_trichotomy d1 d2 with hlt | heq | hgt
  · have hIn := hwalk S2 b2 i2 hi2 hS2_bdry hxa2 hbx2 d1 hlt
    rw [hidx_eq d1 rfl] at hIn; exact hS2_noQ _ hIn hF1_Q
  · have hi : i1 = i2 := (hidx_eq d1 rfl).symm.trans ((by rw [heq] : (⟨(i0.val + d1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨(i0.val + d2) % k, Nat.mod_lt _ hk_pos⟩).trans (hidx_eq2 d2 rfl))
    exact hne (hi1.symm.trans ((congrArg (fun i => (nbr i).val) hi).trans hi2))
  · have hF2_Q : (F i2).val ∈ Q := hQ2 (F i2).val (hi2 ▸ (hF_dir i2).1) (hFn_out S2 b2 i2 hi2 hbx2)
    have hIn := hwalk S1 b1 i1 hi1 hS1_bdry hxa1 hbx1 d2 hgt
    rw [hidx_eq2 d2 rfl] at hIn; exact hS1_noQ _ hIn hF2_Q

private lemma ftc_finRotate_prev (k : ℕ) (hk : 0 < k) (i : Fin k) :
    finRotate k ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩ = i := by
  apply Fin.ext
  have hiLt : i.val < k := i.isLt
  rw [finRotate_val]
  change ((i.val + k - 1) % k + 1) % k = i.val
  by_cases h0 : i.val = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
      show k - 1 + 1 = k by omega, Nat.mod_self]
  · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < k),
      show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hiLt]

private lemma ftc_star_disjoint_of_shared_in_edge (D : RadialStrictVoronoiCover 30 radius)
    (Q S1 S2 : Finset D.Face) {x a b1 b2 : Fin D.m}
    (hxInt : x ∈ D.interiorSites)
    (hS1_noQ : ∀ f ∈ S1, f ∉ Q) (hS2_noQ : ∀ f ∈ S2, f ∉ Q)
    (hS1_bdry : ∀ e ∈ directedBoundaryOf D S1, e.1 = x ∨ e.2 = x → e = (x, b1) ∨ e = (a, x))
    (hS2_bdry : ∀ e ∈ directedBoundaryOf D S2, e.1 = x ∨ e.2 = x → e = (x, b2) ∨ e = (a, x))
    (hQ1 : ∀ g : D.Face, (b1, x) ∈ directedEdges (positiveTriangle g) → g ∉ S1 → g ∈ Q)
    (hQ2 : ∀ g : D.Face, (b2, x) ∈ directedEdges (positiveTriangle g) → g ∉ S2 → g ∈ Q)
    (hxb1 : (x, b1) ∈ directedBoundaryOf D S1)
    (hxb2 : (x, b2) ∈ directedBoundaryOf D S2)
    (hax1 : (a, x) ∈ directedBoundaryOf D S1)
    (hax2 : (a, x) ∈ directedBoundaryOf D S2) :
    b1 = b2 := by
  by_contra hne
  have hxNB := (mem_interiorSites_iff D x).mp hxInt
  let k := (neighbors D.center x).card
  obtain ⟨nbr, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle
    D.normalizedCover hxNB (k := k) rfl
  have hk_pos : 0 < k := lt_of_lt_of_le (by decide) (interior_degree_ge_four D hxInt)
  have hF_dir : ∀ i : Fin k, (x, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) ∧
      ((nbr (finRotate k i)).val, x) ∈ directedEdges (positiveTriangle (F i).val) := fun i => by
    let hst := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
      D.normalizedCover hxNB (nbr i)
    have hfi : (F i).val = hst.face.val := congrArg (fun q : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center x => q.val) (hcyc i).2
    have hrad : (x, (nbr i).val) ∈ directedEdges (positiveTriangle (F i).val) := by
      rw [hfi]; exact hst.radial_edge
    have hfv : (F i).val.val = {x, (nbr i).val, (nbr (finRotate k i)).val} := by
      rw [hfi, hst.complete_faces]; exact congrArg (fun q => ({x, (nbr i).val, q.val} : Finset _)) (hcyc i).1
    have htri := ftc_pos_tri_dir D (F i).val x (nbr i).val (nbr (finRotate k i)).val hfv hrad
    exact ⟨hrad, by rw [htri]; simp⟩
  have hnbr_inj : Function.Injective nbr := fun i j h => by
    apply F.injective; rw [(hcyc i).2, (hcyc j).2, h]
  have hnbr_surj : Function.Surjective nbr := by
    have hcard : Fintype.card (Fin k) = Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center x) := by
      rw [Fintype.card_fin]
      exact (Fintype.card_of_subtype (neighbors D.center x) (fun _ => mem_neighbors)).symm
    exact (Fintype.bijective_iff_injective_and_card nbr |>.mpr ⟨hnbr_inj, hcard⟩).2
  have hex_i : ∀ y : Fin D.m, (x, y) ∈ directedBoundaryOf D S1 ∨ (y, x) ∈ directedBoundaryOf D S1 →
      ∃ i : Fin k, (nbr i).val = y := fun y hy => by
    have hadj : VoronoiAdjacent D.center x y := by
      rcases hy with h | h
      · exact directedBoundaryOf_adjacent D h
      · exact (directedBoundaryOf_adjacent D h).symm
    obtain ⟨i, hi⟩ := hnbr_surj ⟨y, hadj⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let prevK : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
  have hrot_prevK : ∀ i : Fin k, finRotate k (prevK i) = i :=
    fun i => ftc_finRotate_prev k hk_pos i
  obtain ⟨i0, hi0⟩ := hex_i a (Or.inr hax1)
  obtain ⟨i1, hi1⟩ := hex_i b1 (Or.inl hxb1)
  have ⟨i2, hi2⟩ : ∃ i : Fin k, (nbr i).val = b2 := by
    obtain ⟨i, hi⟩ := hnbr_surj ⟨b2, directedBoundaryOf_adjacent D hxb2⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hF0_in : ∀ (S : Finset D.Face), (a, x) ∈ directedBoundaryOf D S → (F (prevK i0)).val ∈ S := fun S hax => by
    obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hax).1
    have h2 : (a, x) ∈ directedEdges (positiveTriangle (F (prevK i0)).val) := by
      have := (hF_dir (prevK i0)).2; rwa [hrot_prevK i0, hi0] at this
    exact (directed_edge_unique D.normalizedCover g (F (prevK i0)).val (a, x) hgd h2) ▸ hgS
  have hFn_out : ∀ (S : Finset D.Face) (b : Fin D.m) (ib : Fin k), (nbr ib).val = b →
      (x, b) ∈ directedBoundaryOf D S → (F (prevK ib)).val ∉ S := fun S b ib hib hxb hFin => by
    have h2 : (b, x) ∈ directedEdges (positiveTriangle (F (prevK ib)).val) := by
      have := (hF_dir (prevK ib)).2; rwa [hrot_prevK ib, hib] at this
    exact (Finset.mem_filter.mp hxb).2 (Finset.mem_biUnion.mpr ⟨(F (prevK ib)).val, hFin, h2⟩)
  have hk4 : 4 ≤ k := interior_degree_ge_four D hxInt
  let stepBack : ℕ → Fin k := fun r => ⟨(i0.val + k - (r % k)) % k, Nat.mod_lt _ hk_pos⟩
  have hstepBack_prev : ∀ r : ℕ, prevK (stepBack r) = stepBack (r + 1) := fun r => by
    apply Fin.ext; dsimp [prevK, stepBack]; have hi0l := i0.isLt
    have hrk := Nat.mod_lt r hk_pos
    by_cases hmod : r % k + 1 < k
    · have hr1 : (r + 1) % k = r % k + 1 := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hmod]
      rw [hr1]
      have hlhs : ((i0.val + k - r % k) % k + k - 1) % k = (i0.val + 2 * k - r % k - 1) % k := by
        rw [show (i0.val + k - r % k) % k + k - 1 = (i0.val + k - r % k) % k + (k - 1) by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hlhs, show i0.val + 2 * k - r % k - 1 = (i0.val + k - (r % k + 1)) + k by omega, Nat.add_mod_right]
    · have heq_k : r % k = k - 1 := by omega
      have hr1 : (r + 1) % k = 0 := by
        rw [Nat.add_mod, heq_k, show k - 1 + 1 % k = k by
          rw [Nat.mod_eq_of_lt (show 1 < k by omega)]; omega, Nat.mod_self]
      rw [hr1, heq_k]
      have : ((i0.val + k - (k - 1)) % k + k - 1) % k = (i0.val + 1 + (k - 1)) % k := by
        rw [show i0.val + k - (k - 1) = i0.val + 1 by omega,
          show (i0.val + 1) % k + k - 1 = (i0.val + 1) % k + (k - 1) by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this, show i0.val + 1 + (k - 1) = i0.val + k by omega, show i0.val + k - 0 = i0.val + k by omega]
  have hwalk : ∀ (S : Finset D.Face) (b : Fin D.m) (ib : Fin k), (nbr ib).val = b →
      (∀ e ∈ directedBoundaryOf D S, e.1 = x ∨ e.2 = x → e = (x, b) ∨ e = (a, x)) →
      (a, x) ∈ directedBoundaryOf D S → (x, b) ∈ directedBoundaryOf D S →
      ∀ r : ℕ, r < (i0.val + k - ib.val) % k →
        (F (stepBack (r + 1))).val ∈ S := fun S b ib hib hbd hax hxb r => by
    have hd_pos : 0 < (i0.val + k - ib.val) % k := by
      by_contra h0; have heq : (i0.val + k - ib.val) % k = 0 := by omega
      have : ib = i0 := Fin.ext (by
        have hi0l := i0.isLt; have hibl := ib.isLt
        by_cases hle : ib.val ≤ i0.val
        · rw [show i0.val + k - ib.val = (i0.val - ib.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega)
      subst this; exact hFn_out S b ib hib hxb (hF0_in S hax)
    induction r with
    | zero =>
      intro _; have h0 : stepBack 0 = i0 := by apply Fin.ext; dsimp [stepBack]; simp [Nat.mod_eq_of_lt i0.isLt]
      rw [← hstepBack_prev 0, h0]; exact hF0_in S hax
    | succ r ih =>
      intro hr
      have hprev_in : (F (stepBack (r + 1))).val ∈ S := ih (by omega)
      have hlt_d : r + 1 < k := lt_trans hr (Nat.mod_lt _ hk_pos)
      have hsb_eq : ∀ q : ℕ, q < k → (stepBack q).val = (i0.val + k - q) % k := fun q hq => by
        dsimp [stepBack]; rw [Nat.mod_eq_of_lt hq]
      have hne_a : (nbr (stepBack (r + 1))).val ≠ a := fun h => by
        have hv : (i0.val + k - (r + 1)) % k = i0.val := by
          have := congrArg Fin.val (hnbr_inj (Subtype.ext (h.trans hi0.symm))); rwa [hsb_eq (r + 1) hlt_d] at this
        have := i0.isLt; have := Nat.mod_lt (i0.val + k - ib.val) hk_pos
        by_cases h2 : r + 1 ≤ i0.val
        · rw [show i0.val + k - (r + 1) = (i0.val - (r + 1)) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_b : (nbr (stepBack (r + 1))).val ≠ b := fun h => by
        have hv : (i0.val + k - (r + 1)) % k = ib.val := by
          have := congrArg Fin.val (hnbr_inj (Subtype.ext (h.trans hib.symm))); rwa [hsb_eq (r + 1) hlt_d] at this
        have := i0.isLt; have := ib.isLt
        by_cases hle : ib.val ≤ i0.val
        · rw [show i0.val + k - ib.val = (i0.val - ib.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr
          rw [show i0.val + k - (r + 1) = (i0.val - (r + 1)) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hr
          by_cases h2 : r + 1 ≤ i0.val
          · rw [show i0.val + k - (r + 1) = (i0.val - (r + 1)) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      rw [← hstepBack_prev (r + 1)]
      have h2' : ((nbr (stepBack (r + 1))).val, x) ∈ directedEdges (positiveTriangle (F (prevK (stepBack (r + 1)))).val) := by
        have := (hF_dir (prevK (stepBack (r + 1)))).2; rwa [hrot_prevK (stepBack (r + 1))] at this
      by_contra hnot
      have hed : (x, (nbr (stepBack (r + 1))).val) ∈ directedBoundaryOf D S := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(F (stepBack (r + 1))).val, hprev_in, (hF_dir (stepBack (r + 1))).1⟩, fun h => by
          obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp h
          exact hnot ((directed_edge_unique D.normalizedCover (F (prevK (stepBack (r + 1)))).val g ((nbr (stepBack (r + 1))).val, x) h2' hgd) ▸ hgS)⟩
      rcases hbd _ hed (Or.inl rfl) with heq | heq
      · exact hne_b (by simpa using congrArg Prod.snd heq)
      · exact (directedBoundaryOf_adjacent D hax1).1 (by simpa using (congrArg Prod.fst heq).symm)
  let d1 := (i0.val + k - i1.val) % k
  let d2 := (i0.val + k - i2.val) % k
  have hsb_id : ∀ (ib : Fin k), stepBack ((i0.val + k - ib.val) % k) = ib := fun ib => by
    apply Fin.ext; dsimp [stepBack]; have hi0l := i0.isLt; have hibl := ib.isLt
    rw [Nat.mod_mod]
    by_cases hle : ib.val ≤ i0.val
    · have hd : (i0.val + k - ib.val) % k = i0.val - ib.val := by
        rw [show i0.val + k - ib.val = (i0.val - ib.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd, show i0.val + k - (i0.val - ib.val) = ib.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
    · have hd : (i0.val + k - ib.val) % k = i0.val + k - ib.val := Nat.mod_eq_of_lt (by omega)
      rw [hd, show i0.val + k - (i0.val + k - ib.val) = ib.val by omega, Nat.mod_eq_of_lt ib.isLt]
  have hF1_Q : (F (prevK i1)).val ∈ Q := by
    have h2 : (b1, x) ∈ directedEdges (positiveTriangle (F (prevK i1)).val) := by
      have := (hF_dir (prevK i1)).2; rwa [hrot_prevK i1, hi1] at this
    exact hQ1 (F (prevK i1)).val h2 (hFn_out S1 b1 i1 hi1 hxb1)
  rcases lt_trichotomy d1 d2 with hlt | heq | hgt
  · have hIn := hwalk S2 b2 i2 hi2 hS2_bdry hax2 hxb2 d1 hlt
    rw [← hstepBack_prev d1, hsb_id i1] at hIn; exact hS2_noQ _ hIn hF1_Q
  · have hi : i1 = i2 := (hsb_id i1).symm.trans ((by rw [heq] : stepBack d1 = stepBack d2).trans (hsb_id i2))
    exact hne (hi1.symm.trans ((congrArg (fun i => (nbr i).val) hi).trans hi2))
  · have hF2_Q : (F (prevK i2)).val ∈ Q := by
      have h2 : (b2, x) ∈ directedEdges (positiveTriangle (F (prevK i2)).val) := by
        have := (hF_dir (prevK i2)).2; rwa [hrot_prevK i2, hi2] at this
      exact hQ2 (F (prevK i2)).val h2 (hFn_out S2 b2 i2 hi2 hxb2)
    have hIn := hwalk S1 b1 i1 hi1 hS1_bdry hax1 hxb1 d2 hgt
    rw [← hstepBack_prev d2, hsb_id i2] at hIn; exact hS1_noQ _ hIn hF2_Q

private lemma ftc_exists_face_of_interior (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) : ∃ f : D.Face, z ∈ f.val := by
  have hpos : 0 < (neighbors D.center z).card := lt_of_lt_of_le (by decide) (interior_degree_ge_four D hz)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hadj := mem_neighbors.mp hw
  obtain ⟨f, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
  refine ⟨f, ?_⟩
  have hmem : z ∈ (edgeOfAdjacent hadj).val := by simp [edgeOfAdjacent]
  rcases ((edgeOfAdjacent hadj).mem_iff z).mp hmem with h | h
  · exact h ▸ h1
  · exact h ▸ h2

private lemma ftc_faceInd_singleton (D : RadialStrictVoronoiCover 30 radius)
    (fe : D.Face) (E : Edge D.center) :
    edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D {fe}) E =
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary fe E := by
  unfold edgeCoefficient
  rw [Finset.sum_eq_single fe]
  · simp [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, Finset.mem_singleton]
  · intro g _ hne
    simp [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma ftc_faceInd_compl (D : RadialStrictVoronoiCover 30 radius)
    (S : Finset D.Face) (E : Edge D.center) :
    edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (Finset.univ \ S)) E =
      edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Finset.univ) E +
      edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S) E := by
  unfold edgeCoefficient
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← add_mul]
  congr 1
  unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator
  by_cases hf : f ∈ S
  · rw [ite_eq_right (fun hm => (Finset.mem_sdiff.mp hm).2 hf), ite_eq_left (Finset.mem_univ f), ite_eq_left hf]
    exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
  · rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩), ite_eq_left (Finset.mem_univ f), ite_eq_right hf, add_zero]

private lemma ftc_dp_Q_cap_exists (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (Q : Finset D.Face) {z0 : Fin D.m} {f0 : D.Face} (hz0D : z0 ∈ DeepSites D) (hz0f0 : z0 ∈ f0.val)
    (hQ_ds : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ deepShellSites D ∧ e.2 ∈ deepShellSites D)
    (bIdx : Fin D.m → Fin D.B)
    (hbAdj : ∀ s ∈ ShellSites D, VoronoiAdjacent D.center s (D.boundary.owner (bIdx s)))
    (e : Fin D.m × Fin D.m) (he : e ∈ directedBoundaryOf D Q) :
      ∃ C : Finset D.Face, f0 ∉ C ∧
        (∀ E : Edge D.center, (¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)) →
          edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D C) E =
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom (edgeOfAdjacent (directedBoundaryOf_adjacent D he)) E +
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom (edgeOfAdjacent (hbAdj e.1 (Finset.mem_filter.mp (hQ_ds e he).1).1)) E +
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom (edgeOfAdjacent (hbAdj e.2 (Finset.mem_filter.mp (hQ_ds e he).2).1)) E) ∧
        ((bIdx e.1 = bIdx e.2 ∧ ∀ g ∈ C, g.val = {D.boundary.owner (bIdx e.1), e.1, e.2}) ∨
         (bIdx e.1 ≠ bIdx e.2 ∧ ∃ (a : Fin D.B) (m : ℕ) (u v : Fin D.m) (_hm1 : 1 ≤ m) (_hmB : m < D.B),
            (u = e.1 ∧ v = e.2 ∧ a = bIdx e.1 ∧ ownerStep D m a = bIdx e.2 ∨
             u = e.2 ∧ v = e.1 ∧ a = bIdx e.2 ∧ ownerStep D m a = bIdx e.1) ∧
            ∀ (S0 : Finset D.Face), S0 = C →
              (∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S0) ∧
              (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S0) ∧
              (∀ f ∈ S0, f.val ⊆ ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u} ∪ enclosedInterior D u v S0) ∧
              directedBoundaryOf D S0 =
                ((Finset.univ : Finset (Fin m)).image (fun t =>
                  (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
                {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
              m + 1 + 2 * (enclosedInterior D u v S0).card ≤ S0.card ∧
              (∀ z ∈ enclosedInterior D u v S0, ∀ f : D.Face, z ∈ f.val → f ∈ S0) ∧
              (∀ z ∈ enclosedInterior D u v (Finset.univ \ S0), ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S0) ∧
              (enclosedInterior D u v S0).card ≤ 2 ∧
              3 ≤ (enclosedInterior D u v (Finset.univ \ S0)).card)) := by
  have hsh1 := (Finset.mem_filter.mp (hQ_ds e he).1).1
  have hsh2 := (Finset.mem_filter.mp (hQ_ds e he).2).1
  have hadjE := directedBoundaryOf_adjacent D he
  have hb1 := hbAdj e.1 hsh1; have hb2 := hbAdj e.2 hsh2
  by_cases hbk : bIdx e.1 = bIdx e.2
  · have hb2' : VoronoiAdjacent D.center e.2 (D.boundary.owner (bIdx e.1)) := hbk ▸ hb2
    obtain ⟨fe, hfeVal⟩ := three_cycle_is_face D hb1.symm hadjE hb2'
    have hf0_ne : f0 ≠ fe := fun hEq => by
      rw [hEq, hfeVal] at hz0f0; simp only [Finset.mem_insert, Finset.mem_singleton] at hz0f0
      rcases hz0f0 with h | h | h
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hz0D
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hsh1) hz0D
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hsh2) hz0D
    refine ⟨{fe}, by simp [hf0_ne], fun E _ => ?_, Or.inl ⟨hbk, fun g hg => (Finset.mem_singleton.mp hg) ▸ hfeVal⟩⟩
    rw [ftc_faceInd_singleton D fe E]
    have hne1 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := fun h => by
      have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.1, D.boundary.owner (bIdx e.1)} from congrArg Subtype.val h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact hb1.1.symm h'
      · exact hb2'.1.symm h'
    have hne2 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := fun h => by
      have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact hb1.1.symm (hbk ▸ h')
      · exact hb2.1.symm h'
    have hne3 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := fun h => by
      have hm : e.1 ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset _) := by rw [← show ({e.1, D.boundary.owner (bIdx e.1)} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact hadjE.1 h'
      · exact hb1.1 (hbk ▸ h')
    have hti : touch fe E ↔ E = edgeOfAdjacent hadjE ∨ E = edgeOfAdjacent hb1 ∨ E = edgeOfAdjacent hb2 := by
      constructor
      · intro ht; have hsub : E.val ⊆ {D.boundary.owner (bIdx e.1), e.1, e.2} := hfeVal ▸ ht
        have hs := hsub ((E.mem_iff E.src).mpr (Or.inl rfl))
        have hd := hsub ((E.mem_iff E.dst).mpr (Or.inr rfl))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs hd
        rcases hs with h1 | h1 | h1 <;> rcases hd with h2 | h2 | h2
        · exact (E.src_ne_dst (h1.trans h2.symm)).elim
        · right; left; exact Subtype.ext (by rw [E.val_eq, h1, h2, Finset.pair_comm]; rfl)
        · right; right; exact Subtype.ext (by rw [E.val_eq, h1, h2, hbk, Finset.pair_comm]; rfl)
        · right; left; exact Subtype.ext (by rw [E.val_eq, h1, h2]; rfl)
        · exact (E.src_ne_dst (h1.trans h2.symm)).elim
        · left; exact Subtype.ext (by rw [E.val_eq, h1, h2]; rfl)
        · right; right; exact Subtype.ext (by rw [E.val_eq, h1, h2, hbk]; rfl)
        · left; exact Subtype.ext (by rw [E.val_eq, h1, h2, Finset.pair_comm]; rfl)
        · exact (E.src_ne_dst (h1.trans h2.symm)).elim
      · rintro (rfl | rfl | rfl) <;> (intro z hz; rw [hfeVal]; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton, hbk] at hz ⊢; tauto)
    unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom
    simp only [hti]
    by_cases h1 : E = edgeOfAdjacent hadjE
    · rw [h1]; simp [hne1, hne2]
    · by_cases h2 : E = edgeOfAdjacent hb1
      · rw [h2]; simp [hne1.symm, hne3]
      · by_cases h3 : E = edgeOfAdjacent hb2
        · rw [h3]; simp [hne2.symm, hne3.symm]
        · simp [h1, h2, h3]
  · let m := ((bIdx e.2).val + D.B - (bIdx e.1).val) % D.B
    have hmB : m < D.B := Nat.mod_lt _ D.boundary.count_pos
    have hstep : ownerStep D m (bIdx e.1) = bIdx e.2 := by
      apply Fin.ext; rw [ownerStep_val]; dsimp [m]; have := (bIdx e.1).isLt; have := (bIdx e.2).isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show (bIdx e.1).val + ((bIdx e.2).val + D.B - (bIdx e.1).val) = (bIdx e.2).val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (bIdx e.2).isLt]
    have hm1 : 1 ≤ m := by by_contra h0; rw [show m = 0 by omega] at hstep; exact hbk hstep
    have hadj3 : VoronoiAdjacent D.center e.2 (D.boundary.owner (ownerStep D m (bIdx e.1))) := hstep.symm ▸ hb2
    obtain ⟨S, hI1, hI2, _, hle2, hCoeff⟩ := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.three_edge_cap_excluded_of_residual D hT (bIdx e.1)
      hm1 hmB (ShellSites_subset_interior D hsh1) (ShellSites_subset_interior D hsh2) hadjE.1 hb1.symm hadjE hadj3
    have h1ND : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh1
    have h2ND : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh2
    let C : Finset D.Face := if f0 ∈ S then Finset.univ \ S else S
    refine ⟨C, by dsimp [C]; split_ifs with h; exact fun hm => (Finset.mem_sdiff.mp hm).2 h; exact h, fun E hEnB => ?_, Or.inr ⟨hbk, ?_⟩⟩
    · have hCeq : edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D C) E =
          edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D S) E := by
        dsimp only [C]; split_ifs with hf0S
        · have hfull0 : edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Finset.univ) E = 0 :=
            ftc_edgeCoeff_univ_zero_of_not_outer D E hEnB
          rw [ftc_faceInd_compl D S E, hfull0, zero_add]
        · rfl
      rw [hCeq, hCoeff E]
      have hnotB : ¬ ∃ t : Fin m, E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.1))) :=
        fun ⟨t, ht⟩ => hEnB ⟨ownerStep D t.val (bIdx e.1), ht⟩
      have hb1_eq : edgeOfAdjacent hb1.symm = edgeOfAdjacent hb1 := Subtype.ext (Finset.pair_comm _ _)
      have hb2_eq : edgeOfAdjacent hadj3 = edgeOfAdjacent hb2 := Subtype.ext (by
        change ({e.2, D.boundary.owner (ownerStep D m (bIdx e.1))} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)}; rw [hstep])
      have hp12 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := fun h => by
        have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.1, D.boundary.owner (bIdx e.1)} from congrArg Subtype.val h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
        · exact hb1.1.symm h'
        · exact (mem_interiorSites_iff D e.2).mp (ShellSites_subset_interior D hsh2) (h' ▸ D.boundary.owner_boundary _)
      have hp13 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := fun h => by
        have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset _) := by rw [show ({e.1, e.2} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
        · exact (mem_interiorSites_iff D e.1).mp (ShellSites_subset_interior D hsh1) (h' ▸ D.boundary.owner_boundary _)
        · exact hb2.1.symm h'
      have hp23 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := fun h => by
        have hm : D.boundary.owner (bIdx e.1) ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset _) := by
          rw [← show ({e.1, D.boundary.owner (bIdx e.1)} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)} from congrArg Subtype.val h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
        · exact (mem_interiorSites_iff D e.2).mp (ShellSites_subset_interior D hsh2) (h' ▸ D.boundary.owner_boundary _)
        · exact hbk (D.owner_injective h')
      rw [hb1_eq, hb2_eq]
      unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom
      by_cases h1 : E = edgeOfAdjacent hadjE
      · rw [h1] at hnotB ⊢; simp only [ite_true, ite_false, hp12, hp13, hnotB, add_zero, true_or, or_true]
      · by_cases h2 : E = edgeOfAdjacent hb1
        · rw [h2] at hnotB ⊢; simp only [ite_true, ite_false, hp12.symm, hp23, hnotB, zero_add, add_zero, true_or]
        · by_cases h3 : E = edgeOfAdjacent hb2
          · rw [h3] at hnotB ⊢; simp only [ite_true, ite_false, hp13.symm, hp23.symm, hnotB, zero_add, true_or, or_true]
          · simp only [h1, h2, h3, hnotB, ite_false, add_zero, or_false]
    · by_cases hf0S : f0 ∈ S
      · have hC : C = Finset.univ \ S := by simp [C, hf0S]
        have h3_S := ftc_deep_site_forces_three_inside D hz0D hz0f0 hf0S h1ND h2ND hI1
        have h2_C := hle2.resolve_left (fun h => absurd (Nat.le_trans h3_S h) (by decide))
        let m' := D.B - m; have hm'1 : 1 ≤ m' := by omega
        have hm'B : m' < D.B := by omega
        have hstep' : ownerStep D m' (bIdx e.2) = bIdx e.1 := by
          rw [← hstep, ownerStep_add, show m + m' = D.B by omega]
          apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt (bIdx e.1).isLt]
        have hadj1' := hb2.symm; have hadj2' := hadjE.symm
        have hadj3' : VoronoiAdjacent D.center e.1 (D.boundary.owner (ownerStep D m' (bIdx e.2))) := hstep'.symm ▸ hb1
        have hCoeffC : ∀ E : Edge D.center,
            edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (Finset.univ \ S)) E =
            if E = edgeOfAdjacent hadj1' ∨ E = edgeOfAdjacent hadj2' ∨ E = edgeOfAdjacent hadj3' ∨
              ∃ t : Fin m', E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.2)))
            then 1 else 0 := fun E => by
          rw [ftc_faceInd_compl D S E]
          have hfu : edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Finset.univ) E =
              if ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k) then 1 else 0 := by
            have h1' := (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff D Finset.univ E E.src_ne_dst E.val_eq).1
            change _ ↔ (E.src, E.dst) ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) ∨
              (E.dst, E.src) ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) at h1'
            rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at h1'
            by_cases hx : ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)
            · rw [ite_eq_left hx]; obtain ⟨k, rfl⟩ := hx
              exact h1'.mpr (by
                have hs := ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inl rfl)
                have hd := ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inr rfl)
                simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hs hd
                rcases hs with hs | hs <;> rcases hd with hd | hd
                · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim
                · exact Or.inl (by
                    rw [show (edgeOfAdjacent (boundary_next_adjacent D k)).src = D.boundary.owner k from hs,
                      show (edgeOfAdjacent (boundary_next_adjacent D k)).dst = D.boundary.owner (D.boundary.next k) from hd]
                    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
                · exact Or.inr (by
                    rw [show (edgeOfAdjacent (boundary_next_adjacent D k)).src = D.boundary.owner (D.boundary.next k) from hs,
                      show (edgeOfAdjacent (boundary_next_adjacent D k)).dst = D.boundary.owner k from hd]
                    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
                · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim)
            · rw [ite_eq_right hx]; apply ftc_zmod2_zero_of_ne_one; intro hc
              rcases h1'.mp hc with hm' | hm' <;> obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm'
              · have ⟨hfs, hsn⟩ := Prod.mk.inj hk
                exact hx ⟨k, Subtype.ext (by rw [E.val_eq]; change ({E.src, E.dst} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)}; rw [← hfs, ← hsn])⟩
              · have ⟨hfs, hsn⟩ := Prod.mk.inj hk
                exact hx ⟨k, Subtype.ext (by rw [E.val_eq]; change ({E.src, E.dst} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)}; rw [← hfs, ← hsn, Finset.pair_comm])⟩
          rw [hfu, hCoeff E]
          have he1 : edgeOfAdjacent hb1.symm = edgeOfAdjacent hadj3' := Subtype.ext (by change ({D.boundary.owner (bIdx e.1), e.1} : Finset _) = {e.1, D.boundary.owner (ownerStep D m' (bIdx e.2))}; rw [hstep', Finset.pair_comm])
          have he2 : edgeOfAdjacent hadjE = edgeOfAdjacent hadj2' := Subtype.ext (Finset.pair_comm _ _)
          have he3 : edgeOfAdjacent hadj3 = edgeOfAdjacent hadj1' := Subtype.ext (by change ({e.2, D.boundary.owner (ownerStep D m (bIdx e.1))} : Finset _) = {D.boundary.owner (bIdx e.2), e.2}; rw [hstep, Finset.pair_comm])
          rw [he1, he2, he3]
          have hnb : ∀ (a' b' : Fin D.m) (h : VoronoiAdjacent D.center a' b'), a' ∈ D.interiorSites ∨ b' ∈ D.interiorSites →
              ¬ ∃ k : Fin D.B, edgeOfAdjacent h = edgeOfAdjacent (boundary_next_adjacent D k) := fun a' b' h hi ⟨k, hk⟩ => by
            have hval : ({a', b'} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := congrArg Subtype.val hk
            rcases hi with ha' | hb'
            · have hm : a' ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h' <;> exact (mem_interiorSites_iff D a').mp ha' (h' ▸ D.boundary.owner_boundary _)
            · have hm : b' ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h' <;> exact (mem_interiorSites_iff D b').mp hb' (h' ▸ D.boundary.owner_boundary _)
          by_cases hE1 : E = edgeOfAdjacent hadj1'
          · rw [hE1]; simp [hnb _ _ hadj1' (Or.inr (ShellSites_subset_interior D hsh2))]
          · by_cases hE2 : E = edgeOfAdjacent hadj2'
            · rw [hE2]; simp [hnb _ _ hadj2' (Or.inl (ShellSites_subset_interior D hsh2))]
            · by_cases hE3 : E = edgeOfAdjacent hadj3'
              · rw [hE3]; simp [hnb _ _ hadj3' (Or.inl (ShellSites_subset_interior D hsh1))]
              · simp only [hE1, hE2, hE3, false_or]
                by_cases hEall : ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)
                · obtain ⟨k, rfl⟩ := hEall
                  let r := (k.val + D.B - (bIdx e.1).val) % D.B
                  have hrB : r < D.B := Nat.mod_lt _ D.boundary.count_pos
                  have hkr : ownerStep D r (bIdx e.1) = k := by
                    apply Fin.ext; rw [ownerStep_val]; dsimp [r]; have := (bIdx e.1).isLt; have := k.isLt
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show (bIdx e.1).val + (k.val + D.B - (bIdx e.1).val) = k.val + D.B by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
                  have hbij : ∀ (s1 s2 : Fin D.B), edgeOfAdjacent (boundary_next_adjacent D s1) = edgeOfAdjacent (boundary_next_adjacent D s2) → s1 = s2 := fun s1 s2 hs => by
                    have hval : ({D.boundary.owner s1, D.boundary.owner (D.boundary.next s1)} : Finset _) = {D.boundary.owner s2, D.boundary.owner (D.boundary.next s2)} := congrArg Subtype.val hs
                    have hm : D.boundary.owner s1 ∈ ({D.boundary.owner s2, D.boundary.owner (D.boundary.next s2)} : Finset _) := by rw [← hval]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h' | h'
                    · exact D.owner_injective h'
                    · have hm2 : D.boundary.owner (D.boundary.next s1) ∈ ({D.boundary.owner s2, D.boundary.owner (D.boundary.next s2)} : Finset _) := by rw [← hval]; simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2; rcases hm2 with h2' | h2'
                      · exact (ftc_boundary_next2_ne_self D s2 (by rw [← D.owner_injective h']; exact D.owner_injective h2')).elim
                      · exact (ftc_boundary_next_ne_self D s2 ((D.owner_injective h').symm.trans (D.boundary.next_injective (D.owner_injective h2')))).elim
                  by_cases hrm : r < m
                  · have hA : ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.1))) := ⟨⟨r, hrm⟩, by rw [hkr]⟩
                    have hB : ¬ ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.2))) := fun ⟨t, ht⟩ => by
                      have hke : ownerStep D r (bIdx e.1) = ownerStep D (m + t.val) (bIdx e.1) := by
                        rw [hkr, ← ownerStep_add, hstep]; exact hbij _ _ ht
                      have := ftc_ownerStep_eq_iff D (bIdx e.1) (by omega) (by omega) hke; omega
                    rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left hA, ite_eq_right hB]; decide
                  · have hA : ¬ ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.1))) := fun ⟨t, ht⟩ => by
                      have hke : ownerStep D r (bIdx e.1) = ownerStep D t.val (bIdx e.1) := by rw [hkr]; exact hbij _ _ ht
                      have := ftc_ownerStep_eq_iff D (bIdx e.1) (by omega) (by omega) hke; omega
                    have hB : ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.2))) := ⟨⟨r - m, by omega⟩, by rw [← hstep, ownerStep_add, show m + (r - m) = r by omega, hkr]⟩
                    rw [ite_eq_left ⟨k, rfl⟩, ite_eq_right hA, ite_eq_left hB]; decide
                · have hA : ¬ ∃ t : Fin m, E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.1))) := fun ⟨t, ht⟩ => hEall ⟨_, ht⟩
                  have hB : ¬ ∃ t : Fin m', E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.2))) := fun ⟨t, ht⟩ => hEall ⟨_, ht⟩
                  rw [ite_eq_right hEall, ite_eq_right hA, ite_eq_right hB]; decide
        obtain ⟨hAI, hON, hSb, hDr, hCd⟩ := ftc_threeEdge_cap_dir_and_card D (bIdx e.2) hm'1 hm'B
          (ShellSites_subset_interior D hsh2) (ShellSites_subset_interior D hsh1) hadjE.1.symm hadj1' hadj2' hadj3' (Finset.univ \ S) hCoeffC
        refine ⟨bIdx e.2, m', e.2, e.1, hm'1, hm'B, Or.inr ⟨rfl, rfl, rfl, hstep'⟩, fun S0 hS0 => ?_⟩
        rw [hS0, hC]
        have hswap : enclosedInterior D e.2 e.1 S = enclosedInterior D e.1 e.2 S := by ext z; simp [enclosedInterior, Finset.pair_comm]
        have hswapC : enclosedInterior D e.2 e.1 (Finset.univ \ S) = enclosedInterior D e.1 e.2 (Finset.univ \ S) := by ext z; simp [enclosedInterior, Finset.pair_comm]
        refine ⟨hAI, hON, hSb, hDr, hCd, by rw [hswapC]; exact hI2, ?_, by rw [hswapC]; exact h2_C, by rw [show Finset.univ \ (Finset.univ \ S) = S by ext f; simp, hswap]; exact h3_S⟩
        intro z hz f hzf; rw [show Finset.univ \ (Finset.univ \ S) = S by ext g; simp] at hz ⊢; rw [hswap] at hz; exact hI1 z hz f hzf
      · have hC : C = S := by simp [C, hf0S]
        have hf0C : f0 ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0S⟩
        have h3_C := ftc_deep_site_forces_three_inside D hz0D hz0f0 hf0C h1ND h2ND hI2
        have h2_S := hle2.resolve_right (fun h => absurd (Nat.le_trans h3_C h) (by decide))
        obtain ⟨hAI, hON, hSb, hDr, hCd⟩ := ftc_threeEdge_cap_dir_and_card D (bIdx e.1) hm1 hmB
          (ShellSites_subset_interior D hsh1) (ShellSites_subset_interior D hsh2) hadjE.1 hb1.symm hadjE hadj3 S hCoeff
        refine ⟨bIdx e.1, m, e.1, e.2, hm1, hmB, Or.inl ⟨rfl, rfl, rfl, hstep⟩, fun S0 hS0 => ?_⟩
        rw [hS0, hC]; exact ⟨hAI, hON, hSb, hDr, hCd, hI1, hI2, h2_S, h3_C⟩

private lemma ftc_dp_build_one_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (Q : Finset D.Face) (hQ_deep : ∀ f ∈ Q, ∃ z ∈ DeepSites D, z ∈ f.val)
    (hQ_ds : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ deepShellSites D ∧ e.2 ∈ deepShellSites D)
    (hB16_of_dp : ∀ e ∈ doublePocketEdges D, 16 ≤ D.B)
    (bIdx : Fin D.m → Fin D.B)
    (capSet : Fin D.m × Fin D.m → Finset D.Face)
    (hcap_spec : ∀ (e : Fin D.m × Fin D.m) (_he : e ∈ directedBoundaryOf D Q),
      (bIdx e.1 = bIdx e.2 ∧ ∀ g ∈ capSet e, g.val = {D.boundary.owner (bIdx e.1), e.1, e.2}) ∨
      (bIdx e.1 ≠ bIdx e.2 ∧ ∃ (a : Fin D.B) (m : ℕ) (u v : Fin D.m) (_hm1 : 1 ≤ m) (_hmB : m < D.B),
        (u = e.1 ∧ v = e.2 ∧ a = bIdx e.1 ∧ ownerStep D m a = bIdx e.2 ∨
         u = e.2 ∧ v = e.1 ∧ a = bIdx e.2 ∧ ownerStep D m a = bIdx e.1) ∧
        (∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ capSet e) ∧
        (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ capSet e) ∧
        (∀ f ∈ capSet e, f.val ⊆ ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u} ∪ enclosedInterior D u v (capSet e)) ∧
        directedBoundaryOf D (capSet e) =
          ((Finset.univ : Finset (Fin m)).image (fun t =>
            (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
          {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
        m + 1 + 2 * (enclosedInterior D u v (capSet e)).card ≤ (capSet e).card ∧
        (∀ z ∈ enclosedInterior D u v (capSet e), ∀ f : D.Face, z ∈ f.val → f ∈ capSet e) ∧
        (∀ z ∈ enclosedInterior D u v (Finset.univ \ capSet e), ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ capSet e) ∧
        (enclosedInterior D u v (capSet e)).card ≤ 2 ∧
        3 ≤ (enclosedInterior D u v (Finset.univ \ capSet e)).card))
    (hcov : ∀ gs : D.Face, gs ∉ Q → ∃ e ∈ directedBoundaryOf D Q, gs ∈ capSet e)
    (dpE : Finset (Fin D.m)) (hdp : dpE ∈ doublePocketEdges D) :
    ∃ (e : Fin D.m × Fin D.m) (_he : e ∈ directedBoundaryOf D Q) (C : FtcDpCap D),
      C.dpEdge = dpE ∧ C.faces = capSet e ∧
      (C.u = e.1 ∧ C.v = e.2 ∨ C.u = e.2 ∧ C.v = e.1) ∧
      C.a = bIdx C.u ∧ ownerStep D C.m C.a = bIdx C.v := by
  obtain ⟨hve, s₁, s₂, hs₁, hs₂, hsne, rfl, _, _⟩ := Finset.mem_filter.mp hdp
  have hs1Sh := (Finset.mem_filter.mp hs₁).1; have hs2Sh := (Finset.mem_filter.mp hs₂).1
  obtain ⟨gs, hs1gs⟩ := ftc_exists_face_of_interior D (ShellSites_subset_interior D hs1Sh)
  have hgsNotQ : gs ∉ Q := fun hQ => by
    obtain ⟨z, hzD, hzg⟩ := hQ_deep gs hQ
    exact (Finset.mem_filter.mp hs₁).2 z hzD
      (adjacent_of_face D gs (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hs1Sh (by subst h; exact hzD)) hzg hs1gs).symm
  obtain ⟨e, he, hgsC⟩ := hcov gs hgsNotQ
  have hds1 := (hQ_ds e he).1; have hds2 := (hQ_ds e he).2
  have hpure_not : ∀ w ∈ pureShellSites D, w ≠ e.1 ∧ w ≠ e.2 := fun w hw =>
    ⟨fun h => by obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds1; exact (Finset.mem_filter.mp hw).2 z hzD (by subst h; exact hadj),
     fun h => by obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds2; exact (Finset.mem_filter.mp hw).2 z hzD (by subst h; exact hadj)⟩
  rcases hcap_spec e he with ⟨hbk, htri⟩ | ⟨_, a, m, u, v, hm1, hmB, huv_or, hAI, hON, hSb, hDr, hCd, hIcl, _, hI2, hI'3⟩
  · exfalso; have hv := htri gs hgsC; rw [hv] at hs1gs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs1gs
    rcases hs1gs with h | h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary _) hs1Sh
    · exact (hpure_not s₁ hs₁).1 h
    · exact (hpure_not s₁ hs₁).2 h
  · have hpair_uv : (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) := by
      rcases huv_or with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    have hu_ds : u ∈ deepShellSites D := by rcases hpair_uv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hv_ds : v ∈ deepShellSites D := by rcases hpair_uv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have huv : u ≠ v := by rcases hpair_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (directedBoundaryOf_adjacent D he).1; exact (directedBoundaryOf_adjacent D he).1.symm
    have huI := ShellSites_subset_interior D (Finset.mem_filter.mp hu_ds).1
    have hvI := ShellSites_subset_interior D (Finset.mem_filter.mp hv_ds).1
    have hs1_not : s₁ ∉ ({u, v} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases hpair_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpure_not s₁ hs₁
      · exact (hpure_not s₁ hs₁).symm
    have hs2_not : s₂ ∉ ({u, v} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases hpair_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpure_not s₂ hs₂
      · exact (hpure_not s₂ hs₂).symm
    have hs1I : s₁ ∈ enclosedInterior D u v (capSet e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ShellSites_subset_interior D hs1Sh, hs1_not⟩, gs, hgsC, hs1gs⟩
    have hadj_s := (pair_mem_voronoiEdges_iff D.center s₁ s₂).mp hve
    obtain ⟨g12, h12a, h12b⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj_s)
    have hs1g : s₁ ∈ g12.val := by
      have hm : s₁ ∈ (edgeOfAdjacent hadj_s).val := by simp [edgeOfAdjacent]
      rcases ((edgeOfAdjacent hadj_s).mem_iff s₁).mp hm with h | h
      · rw [h]; exact h12a
      · rw [h]; exact h12b
    have hs2g : s₂ ∈ g12.val := by
      have hm : s₂ ∈ (edgeOfAdjacent hadj_s).val := by simp [edgeOfAdjacent]
      rcases ((edgeOfAdjacent hadj_s).mem_iff s₂).mp hm with h | h
      · rw [h]; exact h12a
      · rw [h]; exact h12b
    have hs2I : s₂ ∈ enclosedInterior D u v (capSet e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ShellSites_subset_interior D hs2Sh, hs2_not⟩, g12, hIcl s₁ hs1I g12 hs1g, hs2g⟩
    have hEnc_eq : enclosedInterior D u v (capSet e) = {s₁, s₂} :=
      (Finset.eq_of_subset_of_card_le (fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hs1I
        · exact hs2I)
        (by rw [Finset.card_pair hsne]; exact hI2)).symm
    have h13 : (D.boundary.owner a, u).swap ∈ directedBoundaryOf D (capSet e) := by
      rw [hDr]; exact Finset.mem_union_right _ (by simp)
    have h23 : (u, v).swap ∈ directedBoundaryOf D (capSet e) := by
      rw [hDr]; exact Finset.mem_union_right _ (by simp)
    have h33 : (v, D.boundary.owner (ownerStep D m a)).swap ∈ directedBoundaryOf D (capSet e) := by
      rw [hDr]; exact Finset.mem_union_right _ (by simp)
    have hadj1 := (directedBoundaryOf_adjacent D h13).symm
    have hadj2 := (directedBoundaryOf_adjacent D h23).symm
    have hadj3 := (directedBoundaryOf_adjacent D h33).symm
    have hCardC : (D.B - m) + 1 + 2 * (enclosedInterior D u v (Finset.univ \ capSet e)).card ≤ (Finset.univ \ capSet e).card := by
      let a' := ownerStep D m a; let m' := D.B - m
      have hm'1 : 1 ≤ m' := by omega
      have hm'B : m' < D.B := by omega
      have hstep_b : ownerStep D m' a' = a := by
        dsimp [a', m']; rw [ownerStep_add, show m + (D.B - m) = D.B by omega]
        apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hDir' := ftc_dir_compl_three_edge D a hm1 hmB huI hvI (capSet e) hDr
      have hCoeff' : ∀ E : Edge D.center,
          edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (Finset.univ \ capSet e)) E =
          if E = edgeOfAdjacent hadj3.symm ∨ E = edgeOfAdjacent hadj2.symm ∨
            E = edgeOfAdjacent (hstep_b.symm ▸ hadj1.symm : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a'))) ∨
            ∃ t : Fin m', E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a'))
          then 1 else 0 := fun E => by
        have h1' := (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff D (Finset.univ \ capSet e) E E.src_ne_dst E.val_eq).1
        by_cases hc : E = edgeOfAdjacent hadj3.symm ∨ E = edgeOfAdjacent hadj2.symm ∨
            E = edgeOfAdjacent (hstep_b.symm ▸ hadj1.symm) ∨
            ∃ t : Fin m', E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a'))
        · rw [ite_eq_left hc]; apply h1'.mpr
          have hm_or : (E.src, E.dst) ∈ directedBoundaryOf D (Finset.univ \ capSet e) ∨ (E.dst, E.src) ∈ directedBoundaryOf D (Finset.univ \ capSet e) := by
            rw [hDir']; rcases hc with h | h | h | ⟨t, h⟩
            · have hv : ({E.src, E.dst} : Finset _) = {D.boundary.owner a', v} := by rw [← E.val_eq, h]; rfl
              have hA : E.src ∈ ({D.boundary.owner a', v} : Finset _) := by rw [← hv]; simp
              have hB : E.dst ∈ ({D.boundary.owner a', v} : Finset _) := by rw [← hv]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
              rcases hA with ha | ha <;> rcases hB with hb | hb
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
              · exact Or.inr (Finset.mem_union_right _ (by rw [ha, hb]; dsimp only [a', m']; simp))
              · exact Or.inl (Finset.mem_union_right _ (by rw [ha, hb]; dsimp only [a', m']; simp))
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
            · have hv : ({E.src, E.dst} : Finset _) = {v, u} := by rw [← E.val_eq, h]; rfl
              have hA : E.src ∈ ({v, u} : Finset _) := by rw [← hv]; simp
              have hB : E.dst ∈ ({v, u} : Finset _) := by rw [← hv]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
              rcases hA with ha | ha <;> rcases hB with hb | hb
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
              · exact Or.inr (Finset.mem_union_right _ (by rw [ha, hb]; simp [Finset.mem_insert, Finset.mem_singleton]))
              · exact Or.inl (Finset.mem_union_right _ (by rw [ha, hb]; simp [Finset.mem_insert, Finset.mem_singleton]))
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
            · have hv : ({E.src, E.dst} : Finset _) = {u, D.boundary.owner (ownerStep D m' a')} := by rw [← E.val_eq, h]; rfl
              have hA : E.src ∈ ({u, D.boundary.owner (ownerStep D m' a')} : Finset _) := by rw [← hv]; simp
              have hB : E.dst ∈ ({u, D.boundary.owner (ownerStep D m' a')} : Finset _) := by rw [← hv]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
              rcases hA with ha | ha <;> rcases hB with hb | hb
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
              · exact Or.inr (Finset.mem_union_right _ (by rw [ha, hb]; dsimp only [a', m']; simp))
              · exact Or.inl (Finset.mem_union_right _ (by rw [ha, hb]; dsimp only [a', m']; simp))
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
            · have hv : ({E.src, E.dst} : Finset _) = {D.boundary.owner (ownerStep D t.val a'), D.boundary.owner (D.boundary.next (ownerStep D t.val a'))} := by rw [← E.val_eq, h]; rfl
              have hA : E.src ∈ ({D.boundary.owner (ownerStep D t.val a'), D.boundary.owner (D.boundary.next (ownerStep D t.val a'))} : Finset _) := by rw [← hv]; simp
              have hB : E.dst ∈ ({D.boundary.owner (ownerStep D t.val a'), D.boundary.owner (D.boundary.next (ownerStep D t.val a'))} : Finset _) := by rw [← hv]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
              rcases hA with ha | ha <;> rcases hB with hb | hb
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩))
              · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext hb.symm ha.symm⟩))
              · exact (E.src_ne_dst (ha.trans hb.symm)).elim
          exact hm_or
        · rw [ite_eq_right hc]; apply ftc_zmod2_zero_of_ne_one; intro ho
          rcases h1'.mp ho with hm' | hm'
          · rw [hDir'] at hm'; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with ⟨t, ht⟩ | ht | ht | ht
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inr (Or.inr (Or.inr ⟨t, Subtype.ext (by rw [E.val_eq, ← h1t, ← h2t]; rfl)⟩)))
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inr (Or.inr (Or.inl (Subtype.ext (by rw [E.val_eq, h1t, h2t, Finset.pair_comm]; rfl)))))
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inr (Or.inl (Subtype.ext (by rw [E.val_eq, h1t, h2t, Finset.pair_comm]; rfl))))
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inl (Subtype.ext (by rw [E.val_eq, h1t, h2t, Finset.pair_comm]; rfl)))
          · rw [hDir'] at hm'; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with ⟨t, ht⟩ | ht | ht | ht
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inr (Or.inr (Or.inr ⟨t, Subtype.ext (by rw [E.val_eq, Finset.pair_comm, ← h1t, ← h2t]; rfl)⟩)))
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inr (Or.inr (Or.inl (Subtype.ext (by rw [E.val_eq, h2t, h1t]; rfl)))))
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inr (Or.inl (Subtype.ext (by rw [E.val_eq, h2t, h1t]; rfl))))
            · obtain ⟨h1t, h2t⟩ := Prod.ext_iff.mp ht; dsimp only at h1t h2t
              exact hc (Or.inl (Subtype.ext (by rw [E.val_eq, h2t, h1t]; rfl)))
      have hcd' := (ftc_threeEdge_cap_dir_and_card D a' hm'1 hm'B hvI huI huv.symm hadj3.symm hadj2.symm (hstep_b.symm ▸ hadj1.symm) (Finset.univ \ capSet e) hCoeff').2.2.2.2
      have hsw : enclosedInterior D v u (Finset.univ \ capSet e) = enclosedInterior D u v (Finset.univ \ capSet e) := by ext z; simp [enclosedInterior, Finset.pair_comm]
      rw [hsw] at hcd'; exact hcd'
    have hm9 : m ≤ 9 := ftc_threeEdge_short_side_le_nine_free D hT a hm1 hmB huI hvI huv hadj1 hadj2 hadj3 (capSet e) hDr hI'3 hCardC (hB16_of_dp {s₁, s₂} hdp)
    have hNoDeep : ∀ f ∈ capSet e, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hzD hzf => by
      have hsub := hSb f hf hzf
      rw [hEnc_eq] at hsub
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with (⟨t, h⟩ | rfl | rfl) | (rfl | rfl)
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hv_ds).1 hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hu_ds).1 hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs1Sh hzD
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs2Sh hzD
    obtain ⟨g2, hg2Q, hg2d⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hg2_1, hg2_2, _⟩ := directed_edge_owners D.normalizedCover g2 hg2d
    have hg2_u : u ∈ g2.val := by rcases hpair_uv with ⟨h1, _⟩ | ⟨h1, _⟩; exact h1.symm ▸ hg2_1; exact h1.symm ▸ hg2_2
    have hg2_v : v ∈ g2.val := by rcases hpair_uv with ⟨_, h2⟩ | ⟨_, h2⟩; exact h2.symm ▸ hg2_2; exact h2.symm ▸ hg2_1
    have hg2_not : g2 ∉ capSet e := fun hm => by
      obtain ⟨z, hzD, hzg⟩ := hQ_deep g2 hg2Q; exact hNoDeep g2 hm z hzD hzg
    have hdom := ftc_threeEdge_chain_psi_bounds D hT a hm1 hm9 hmB hadj1 hadj2 hadj3
    have hss := ftc_threeEdge_psi_ss_tax D hT a hm1 hm9 hmB hadj1 hadj2 hadj3
    have hcr := ftc_cross_sum_of_dir D (capSet e); rw [hDr] at hcr
    let arc : Finset (Fin D.B) := (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
    have hinj : Function.Injective (fun t : Fin m => ownerStep D t.val a) := fun x y h => by
      dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
      exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
    have hdisj_ac : Disjoint ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a)))))
        ({(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} : Finset _) := by
      rw [Finset.disjoint_left]; intro z hA hC; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hC
      rcases hC with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact (mem_interiorSites_iff D v).mp hvI (h ▸ D.boundary.owner_boundary _)
      · exact (mem_interiorSites_iff D v).mp hvI (h ▸ D.boundary.owner_boundary _)
      · exact (mem_interiorSites_iff D u).mp huI (h ▸ D.boundary.owner_boundary _)
    have harea : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ capSet e, scaledFaceArea D f) / upperRadius ^ 2 =
        (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D u) +
         cross (scaledCenter D u) (scaledCenter D v) +
         cross (scaledCenter D v) (scaledCenter D (D.boundary.owner (ownerStep D m a)))) / (2 * upperRadius ^ 2) := by
      have hinjD : Function.Injective (fun t : Fin m =>
          (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) :=
        fun _ _ h => hinj (D.owner_injective (congrArg Prod.fst h))
      have h12 : (D.boundary.owner (ownerStep D m a), v) ≠ (v, u) := fun h =>
        (mem_interiorSites_iff D v).mp hvI (by have h' : D.boundary.owner (ownerStep D m a) = v := congrArg Prod.fst h; exact h' ▸ D.boundary.owner_boundary _)
      have h13 : (D.boundary.owner (ownerStep D m a), v) ≠ (u, D.boundary.owner a) := fun h =>
        (mem_interiorSites_iff D u).mp huI (by have h' : D.boundary.owner (ownerStep D m a) = u := congrArg Prod.fst h; exact h' ▸ D.boundary.owner_boundary _)
      have h23 : (v, u) ≠ (u, D.boundary.owner a) := fun h => huv (congrArg Prod.fst h).symm
      rw [Finset.sum_union hdisj_ac, Finset.sum_image (fun _ _ _ _ h => hinjD h),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hcr
      have hsum_sec : (∑ j ∈ arc, scaledSectorArea D j) / upperRadius ^ 2 =
          ∑ t : Fin m, cross (scaledCenter D (D.boundary.owner (ownerStep D t.val a)))
            (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) / (2 * upperRadius ^ 2) := by
        dsimp [arc]; rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => by rw [scaledSectorArea_eq_half_cross]; ring
      rw [sub_div, hsum_sec, hcr, div_div, add_div, Finset.sum_div, add_div, add_div]
      generalize (∑ t : Fin m, cross (scaledCenter D (D.boundary.owner (ownerStep D t.val a)))
          (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) / (2 * upperRadius ^ 2)) = Ssum
      dsimp only [cross]; ring
    have hg2_ub : scaledFaceArea D g2 / upperRadius ^ 2 +
        edgeFaceTax (length (vsub (scaledCenter D v) (scaledCenter D u)) / upperRadius) ≤ A0 := by
      have hsq : (length (vsub (scaledCenter D v) (scaledCenter D u)) / upperRadius) ^ 2 =
          sqDist (scaledCenter D u) (scaledCenter D v) / upperRadius ^ 2 := by
        rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
      have hc := scaledFaceArea_div_U_sq_le_capFn D hT.1 g2 huv hg2_u hg2_v
      unfold edgeFaceTax; rw [hsq]; linarith only [hc]
    refine ⟨e, he, {
      dpEdge := {s₁, s₂}, s₁ := s₁, s₂ := s₂, a := a, m := m, u := u, v := v,
      arc := arc, faces := capSet e, g2 := g2, d := chainPolarSpan D m a,
      vCap := ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ capSet e, scaledFaceArea D f) / upperRadius ^ 2,
      hEdge_eq := rfl, hs1_pure := hs₁, hs2_pure := hs₂, hs_ne := hsne,
      hm1 := hm1, hm9 := hm9, hmB := hmB, hu_ds := hu_ds, hv_ds := hv_ds, huv := huv,
      hArc_eq := rfl, hArc_card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
      hArc_in := hAI, hOut_not := hON,
      hFaces_card := by rw [hEnc_eq, Finset.card_pair hsne] at hCd; omega,
      hFaces_noDeep := hNoDeep,
      hFaces_sub := fun f hf w hwf => by
        have hsub := hSb f hf hwf; rw [hEnc_eq] at hsub
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
        rcases hsub with (h1 | h2 | h3) | (h4 | h5)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h5))),
      hDir_eq := hDr, hEnc_eq := hEnc_eq,
      hg2_not_in := hg2_not, hg2_deep := hQ_deep g2 hg2Q, hg2_u := hg2_u, hg2_v := hg2_v,
      hd0 := hdom.1, hSumA := by dsimp [arc]; rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]; rfl,
      hAreaEq := rfl, hDom := ⟨hdom.2.1, hdom.2.2.1⟩,
      hSS_tax := by rw [harea]; exact hss, hg2_ub := hg2_ub }, rfl, rfl, hpair_uv,
      by rcases huv_or with ⟨rfl, _, h1, _⟩ | ⟨rfl, _, h1, _⟩ <;> exact h1,
      by rcases huv_or with ⟨_, rfl, _, h2⟩ | ⟨_, rfl, _, h2⟩ <;> exact h2⟩

private lemma ftc_enclosedInterior_comm (D : RadialStrictVoronoiCover 30 radius)
    (u v : Fin D.m) (S : Finset D.Face) :
    enclosedInterior D u v S = enclosedInterior D v u S := by
  ext z; unfold enclosedInterior
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.pair_comm]

private lemma ftc_all_dp_caps_extract_res (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hB16_of_dp : ∀ e ∈ doublePocketEdges D, 16 ≤ D.B) :
    ∃ (capOf : ∀ e ∈ doublePocketEdges D, FtcDpCap D),
      (∀ e he, (capOf e he).dpEdge = e) ∧
      (∀ e₁ he₁ e₂ he₂, e₁ ≠ e₂ →
        Disjoint (capOf e₁ he₁).arc (capOf e₂ he₂).arc ∧
        Disjoint (capOf e₁ he₁).faces (capOf e₂ he₂).faces ∧
        (capOf e₁ he₁).g2 ≠ (capOf e₂ he₂).g2) := by
  let Q : Finset D.Face := Finset.univ.filter (fun f => ∃ z ∈ DeepSites D, z ∈ f.val)
  have hdeep_pos : 0 < (DeepSites D).card := by
    rw [DeepSites_card]; exact lt_of_lt_of_le Nat.zero_lt_one (deep_nonempty D (hT.1.trans upperRadius_lt_quarter))
  obtain ⟨z0, hz0D⟩ := Finset.card_pos.mp hdeep_pos
  obtain ⟨f0, hz0f0⟩ := ftc_exists_face_of_interior D (DeepSites_subset_interior D hz0D)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z0, hz0D, hz0f0⟩
  have hQ_ds : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ deepShellSites D ∧ e.2 ∈ deepShellSites D := fun e he => by
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _⟩ := directed_edge_owners D.normalizedCover f hfd
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hfQ).2
    have hnotD : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∉ DeepSites D := fun w hw hwD => by
      obtain ⟨f', hf'ne, hx', hy'⟩ : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ DeepSites_subset_interior D hwD) f hx hy hxy
        · obtain ⟨f', hn', h2', h1'⟩ := interior_edge_second_face_of_mem D (h2 ▸ DeepSites_subset_interior D hwD) f hy hx hxy.symm
          exact ⟨f', hn', h1', h2'⟩
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f', w, hwD, by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩ with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hds : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ deepShellSites D := fun w hw hwf => by
      have hwn := hnotD w hw
      have hadj := adjacent_of_face D f (fun h => hwn (by subst h; exact hzD)) hzf hwf
      have hwI := deep_neighbor_mem_interior D hzD hadj
      exact Finset.mem_filter.mpr ⟨by rcases site_trichotomy D w with hb | hsh | hd
                                      · exact ((mem_interiorSites_iff D w).mp hwI hb).elim
                                      · exact hsh
                                      · exact (hwn hd).elim, z, hzD, hadj.symm⟩
    exact ⟨hds e.1 (Or.inl rfl) hx, hds e.2 (Or.inr rfl) hy⟩
  have hB7 := seven_le_boundary D
  have hexB : ∀ s : Fin D.m, s ∈ ShellSites D → ∃ k : Fin D.B, VoronoiAdjacent D.center s (D.boundary.owner k) := fun s hs => by
    obtain ⟨_, o, hoB, hadj⟩ := (mem_ShellSites_iff D s).mp hs
    obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D o).mp hoB; exact ⟨k, hadj⟩
  let bIdx (s : Fin D.m) : Fin D.B := if hs : s ∈ ShellSites D then (hexB s hs).choose else ⟨0, D.boundary.count_pos⟩
  have hbAdj : ∀ s ∈ ShellSites D, VoronoiAdjacent D.center s (D.boundary.owner (bIdx s)) := fun s hs => by
    dsimp only [bIdx]; rw [dite_eq_left hs]; exact (hexB s hs).choose_spec
  let dQ := directedBoundaryOf D Q
  have hCap_ex : ∀ (e : Fin D.m × Fin D.m) (he : e ∈ dQ),
      ∃ C : Finset D.Face, f0 ∉ C ∧
        (∀ E : Edge D.center, (¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)) →
          edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D C) E =
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom (edgeOfAdjacent (directedBoundaryOf_adjacent D he)) E +
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom (edgeOfAdjacent (hbAdj e.1 (Finset.mem_filter.mp (hQ_ds e he).1).1)) E +
            DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom (edgeOfAdjacent (hbAdj e.2 (Finset.mem_filter.mp (hQ_ds e he).2).1)) E) ∧
        ((bIdx e.1 = bIdx e.2 ∧ ∀ g ∈ C, g.val = {D.boundary.owner (bIdx e.1), e.1, e.2}) ∨
         (bIdx e.1 ≠ bIdx e.2 ∧ ∃ (a : Fin D.B) (m : ℕ) (u v : Fin D.m) (_hm1 : 1 ≤ m) (_hmB : m < D.B),
            (u = e.1 ∧ v = e.2 ∧ a = bIdx e.1 ∧ ownerStep D m a = bIdx e.2 ∨
             u = e.2 ∧ v = e.1 ∧ a = bIdx e.2 ∧ ownerStep D m a = bIdx e.1) ∧
            ∀ (S0 : Finset D.Face), S0 = C →
              (∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S0) ∧
              (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S0) ∧
              (∀ f ∈ S0, f.val ⊆ ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u} ∪ enclosedInterior D u v S0) ∧
              directedBoundaryOf D S0 =
                ((Finset.univ : Finset (Fin m)).image (fun t =>
                  (D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
                {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
              m + 1 + 2 * (enclosedInterior D u v S0).card ≤ S0.card ∧
              (∀ z ∈ enclosedInterior D u v S0, ∀ f : D.Face, z ∈ f.val → f ∈ S0) ∧
              (∀ z ∈ enclosedInterior D u v (Finset.univ \ S0), ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S0) ∧
              (enclosedInterior D u v S0).card ≤ 2 ∧
              3 ≤ (enclosedInterior D u v (Finset.univ \ S0)).card)) :=
    fun e he => ftc_dp_Q_cap_exists D hT Q hz0D hz0f0 hQ_ds bIdx hbAdj e he
  -- Telescoping sum `F = 1_Q + ∑_{e ∈ dQ} 1_{capSet e} = 1` across ALL faces.
  let capSet (e : Fin D.m × Fin D.m) : Finset D.Face := if he : e ∈ dQ then (hCap_ex e he).choose else ∅
  let F : D.Face → ZMod 2 := fun f =>
    DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Q f +
    ∑ e ∈ dQ, DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (capSet e) f
  let T : Finset D.Face := Finset.univ.filter (fun f => F f ≠ 0)
  have hF_eq_ind : F = DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D T := by
    funext f; simp only [DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator, T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : F f = 0
    · simp [h0]
    · simp [ftc_zmod2_one_of_ne_zero h0]
  have hf0T : f0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc0 : ∑ e ∈ dQ, DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (capSet e) f0 = 0 :=
      Finset.sum_eq_zero fun e he => by
        have hnot : f0 ∉ capSet e := by dsimp [capSet]; rw [dite_eq_left he]; exact (hCap_ex e he).choose_spec.1
        unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator; rw [ite_eq_right hnot]
    dsimp only [F]; rw [hc0, add_zero]
    unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator
    rw [ite_eq_left hf0Q]; exact one_ne_zero
  have hT_sub_outer : directedBoundaryOf D T ⊆ outerEdges D.boundary := by
    intro uv huv; by_contra hnotOut
    have hadjUV := directedBoundaryOf_adjacent D huv
    let E := edgeOfAdjacent hadjUV
    have hEnotBnd : ¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k) := fun ⟨k, hk⟩ => by
      have hval : ({uv.1, uv.2} : Finset _) = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := congrArg Subtype.val hk
      have h1 : uv.1 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      have h2 : uv.2 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hadjUV.1 (h1.trans h2.symm)
      · exact hnotOut (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩)
      · exact ftc_outer_edge_not_swap_in_dir D T huv (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Prod.ext h2.symm h1.symm⟩)
      · exact hadjUV.1 (h1.trans h2.symm)
    have hcoeff1 : edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D T) E = 1 :=
      (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff D T E hadjUV.1 rfl).1.mpr (Or.inl huv)
    rw [← hF_eq_ind] at hcoeff1
    have hcoeff_exp : edgeCoefficient F E =
        edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Q) E +
        ∑ e ∈ dQ, edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (capSet e)) E := by
      unfold edgeCoefficient; simp only [F, add_mul, Finset.sum_add_distrib, Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
    rw [hcoeff_exp] at hcoeff1
    have hsum_cap : (∑ e ∈ dQ, edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (capSet e)) E) =
        edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Q) E := by
      have hterm : ∀ e ∈ dQ, edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (capSet e)) E =
          (if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) +
          ((if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
           (if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0)) := fun e he => by
        have hsp := (hCap_ex e he).choose_spec.2.1 E hEnotBnd
        have heq : capSet e = (hCap_ex e he).choose := by dsimp [capSet]; rw [dite_eq_left he]
        rw [heq, hsp]; unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeAtom
        simp only [Subtype.ext_iff, edgeOfAdjacent, add_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hpartA : (∑ e ∈ dQ, if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) =
          edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Q) E := by
        have hno_rev : ∀ x y : Fin D.m, (x, y) ∈ dQ → (y, x) ∉ dQ := fun x y h hr =>
          (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hr).1
        have hiff := (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.edgeCoefficient_faceIndicator_iff D Q E E.src_ne_dst E.val_eq).1
        by_cases h1 : (E.src, E.dst) ∈ dQ
        · rw [hiff.mpr (Or.inl h1), Finset.sum_eq_single (E.src, E.dst)]
          · rw [ite_eq_left E.val_eq]
          · intro e he hne; rw [ite_eq_right]; intro hEq
            have ha : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            have hb : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · exact hne (Prod.ext ha hb)
            · exact hno_rev E.src E.dst h1 (by have hsw : e = (E.dst, E.src) := Prod.ext ha hb; rw [hsw] at he; exact he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
          · intro h; exact (h h1).elim
        · by_cases h2 : (E.dst, E.src) ∈ dQ
          · rw [hiff.mpr (Or.inr h2), Finset.sum_eq_single (E.dst, E.src)]
            · rw [ite_eq_left (E.val_eq.trans (Finset.pair_comm _ _))]
            · intro e he hne; rw [ite_eq_right]; intro hEq
              have ha : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
              have hb : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
              · exact h1 (by have hsw : e = (E.src, E.dst) := Prod.ext ha hb; rw [hsw] at he; exact he)
              · exact hne (Prod.ext ha hb)
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · intro h; exact (h h2).elim
          · have hzQ : edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Q) E = 0 :=
              ftc_zmod2_zero_of_ne_one fun hc => by rcases hiff.mp hc with h | h; exact h1 h; exact h2 h
            rw [hzQ]
            refine Finset.sum_eq_zero fun e he => ite_eq_right fun hEq => ?_
            have ha : e.1 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            have hb : e.2 ∈ ({E.src, E.dst} : Finset _) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · exact h1 (by have hsw : e = (E.src, E.dst) := Prod.ext ha hb; rw [hsw] at he; exact he)
            · exact h2 (by have hsw : e = (E.dst, E.src) := Prod.ext ha hb; rw [hsw] at he; exact he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
      have hpartB : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
          (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) = 0 := by
        by_cases hexS : ∃ s ∈ ShellSites D, E.val = {s, D.boundary.owner (bIdx s)}
        · obtain ⟨s, hsSh, hEs⟩ := hexS
          have hu : ∀ x ∈ ShellSites D, E.val = {x, D.boundary.owner (bIdx x)} ↔ x = s := fun x hxSh =>
            ⟨fun hEx => by
              have hm : x ∈ ({s, D.boundary.owner (bIdx s)} : Finset _) := by rw [← hEs, hEx]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | hB
              · rfl
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (hB ▸ hxSh)).elim,
             fun h => h ▸ hEs⟩
          have hS1 : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.1 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e he => by simp [hu e.1 (Finset.mem_filter.mp (hQ_ds e he).1).1]
          have hS2 : (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.2 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e he => by simp [hu e.2 (Finset.mem_filter.mp (hQ_ds e he).2).1]
          rw [hS1, hS2, directedBoundaryOf_out_eq_in D Q s]; exact CharTwo.add_self_eq_zero _
        · rw [Finset.sum_eq_zero fun e he => ite_eq_right fun h => hexS ⟨e.1, (Finset.mem_filter.mp (hQ_ds e he).1).1, h⟩,
              Finset.sum_eq_zero fun e he => ite_eq_right fun h => hexS ⟨e.2, (Finset.mem_filter.mp (hQ_ds e he).2).1, h⟩, add_zero]
      rw [hpartA, hpartB, add_zero]
    rw [hsum_cap, CharTwo.add_self_eq_zero] at hcoeff1
    exact zero_ne_one hcoeff1
  have hT_univ : T = Finset.univ := by
    by_contra hne; exact directedBoundaryOf_not_subset_outer_of_proper D ⟨f0, hf0T⟩ hne hT_sub_outer
  have hdp_raw : ∀ dpE ∈ doublePocketEdges D,
      ∃ (e : Fin D.m × Fin D.m) (_he : e ∈ dQ) (C : FtcDpCap D), C.dpEdge = dpE ∧ C.faces = capSet e ∧
        (C.u = e.1 ∧ C.v = e.2 ∨ C.u = e.2 ∧ C.v = e.1) ∧
        C.a = bIdx C.u ∧ ownerStep D C.m C.a = bIdx C.v := fun dpE hdp =>
    ftc_dp_build_one_cap D hT Q (fun _ hf => (Finset.mem_filter.mp hf).2) hQ_ds hB16_of_dp bIdx capSet
      (fun e he => by
        have heqC : capSet e = (hCap_ex e he).choose := by dsimp [capSet]; rw [dite_eq_left he]
        rcases (hCap_ex e he).choose_spec.2.2 with ⟨hbk, htri⟩ | ⟨hnb, a, m, u, v, hm1, hmB, huv_or, hprop⟩
        · exact Or.inl ⟨hbk, fun g hg => htri g (heqC ▸ hg)⟩
        · exact Or.inr ⟨hnb, a, m, u, v, hm1, hmB, huv_or, hprop (capSet e) heqC⟩)
      (fun gs hgsNotQ => by
        have hgsT : gs ∈ T := by rw [hT_univ]; exact Finset.mem_univ _
        have hsum_ne : (∑ e ∈ dQ, DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D (capSet e) gs) ≠ 0 := by
          have hne0 : F gs ≠ 0 := (Finset.mem_filter.mp hgsT).2
          dsimp only [F] at hne0
          have hq0 : DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Q gs = 0 := by
            unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator; exact ite_eq_right hgsNotQ
          rwa [hq0, zero_add] at hne0
        by_contra hn; push Not at hn
        exact hsum_ne (Finset.sum_eq_zero fun e he => by
          unfold DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator; exact ite_eq_right (hn e he)))
      dpE hdp
  let capOf : ∀ e ∈ doublePocketEdges D, FtcDpCap D := fun dpE hdp => (hdp_raw dpE hdp).choose_spec.2.choose
  refine ⟨capOf, fun dpE hdp => (hdp_raw dpE hdp).choose_spec.2.choose_spec.1, fun dp1 hdp1 dp2 hdp2 hne => ?_⟩
  set C1 := capOf dp1 hdp1; set C2 := capOf dp2 hdp2
  set e1 := (hdp_raw dp1 hdp1).choose; have he1 : e1 ∈ dQ := (hdp_raw dp1 hdp1).choose_spec.1
  set e2 := (hdp_raw dp2 hdp2).choose; have he2 : e2 ∈ dQ := (hdp_raw dp2 hdp2).choose_spec.1
  have hF1 : C1.faces = capSet e1 := (hdp_raw dp1 hdp1).choose_spec.2.choose_spec.2.1
  have hF2 : C2.faces = capSet e2 := (hdp_raw dp2 hdp2).choose_spec.2.choose_spec.2.1
  have hP1 := (hdp_raw dp1 hdp1).choose_spec.2.choose_spec.2.2.1
  have hP2 := (hdp_raw dp2 hdp2).choose_spec.2.choose_spec.2.2.1
  have hA1 : C1.a = bIdx C1.u ∧ ownerStep D C1.m C1.a = bIdx C1.v := (hdp_raw dp1 hdp1).choose_spec.2.choose_spec.2.2.2
  have hA2 : C2.a = bIdx C2.u ∧ ownerStep D C2.m C2.a = bIdx C2.v := (hdp_raw dp2 hdp2).choose_spec.2.choose_spec.2.2.2
  have hdp1_eq : C1.dpEdge = dp1 := (hdp_raw dp1 hdp1).choose_spec.2.choose_spec.1
  have hdp2_eq : C2.dpEdge = dp2 := (hdp_raw dp2 hdp2).choose_spec.2.choose_spec.1
  have he_ne : e1 ≠ e2 := fun hEq => by
    have hEq1 : e1.1 = e2.1 := congrArg Prod.fst hEq
    have hEq2 : e1.2 = e2.2 := congrArg Prod.snd hEq
    apply hne; rw [← hdp1_eq, ← hdp2_eq, C1.hEdge_eq, C2.hEdge_eq, ← C1.hEnc_eq, ← C2.hEnc_eq, hF1, hF2, hEq]
    rcases hP1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hP2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · rw [hu1, hv1, hu2, hv2, hEq1, hEq2]
    · rw [hu1, hv1, hu2, hv2, hEq1, hEq2]; exact ftc_enclosedInterior_comm D _ _ _
    · rw [hu1, hv1, hu2, hv2, hEq1, hEq2]; exact ftc_enclosedInterior_comm D _ _ _
    · rw [hu1, hv1, hu2, hv2, hEq1, hEq2]
  have hg2_ne : C1.g2 ≠ C2.g2 := fun hEq => by
    obtain ⟨z, hzD, hzg⟩ := C1.hg2_deep
    have h1 : e1.1 ∈ C1.g2.val := by rcases hP1 with ⟨h, _⟩ | ⟨_, h⟩; exact h ▸ C1.hg2_u; exact h ▸ C1.hg2_v
    have h2 : e1.2 ∈ C1.g2.val := by rcases hP1 with ⟨_, h⟩ | ⟨h, _⟩; exact h ▸ C1.hg2_v; exact h ▸ C1.hg2_u
    have h3 : e2.1 ∈ C1.g2.val := hEq ▸ (by rcases hP2 with ⟨h, _⟩ | ⟨_, h⟩; exact h ▸ C2.hg2_u; exact h ▸ C2.hg2_v)
    have h4 : e2.2 ∈ C1.g2.val := hEq ▸ (by rcases hP2 with ⟨_, h⟩ | ⟨h, _⟩; exact h ▸ C2.hg2_v; exact h ▸ C2.hg2_u)
    have h1ne : e1.1 ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp (hQ_ds e1 he1).1).1 (h ▸ hzD)
    have h2ne : e1.2 ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp (hQ_ds e1 he1).2).1 (h ▸ hzD)
    have hfv : C1.g2.val = {e1.1, e1.2, z} :=
      (Finset.eq_of_subset_of_card_le (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption)
        (by
          have h12 : e1.1 ≠ e1.2 := (directedBoundaryOf_adjacent D he1).1
          have hn1 : e1.1 ∉ ({e1.2, z} : Finset _) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h1ne⟩
          rw [C1.g2.card, Finset.card_insert_of_notMem hn1, Finset.card_pair h2ne])).symm
    rw [hfv] at h3 h4; simp only [Finset.mem_insert, Finset.mem_singleton] at h3 h4
    have h3ne : e2.1 ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp (hQ_ds e2 he2).1).1 (h ▸ hzD)
    have h4ne : e2.2 ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp (hQ_ds e2 he2).2).1 (h ▸ hzD)
    rcases h3 with ha | ha | ha <;> rcases h4 with hb | hb | hb
    · exact ((directedBoundaryOf_adjacent D he2).1 (ha.trans hb.symm)).elim
    · exact he_ne (Prod.ext ha hb).symm
    · exact (h4ne hb).elim
    · have hsw : e2 = e1.swap := Prod.ext ha hb
      exact (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp (hsw ▸ he2)).1
    · exact ((directedBoundaryOf_adjacent D he2).1 (ha.trans hb.symm)).elim
    · exact (h4ne hb).elim
    · exact (h3ne ha).elim
    · exact (h3ne ha).elim
    · exact (h3ne ha).elim
  have hcap_noQ : ∀ (X : FtcDpCap D), ∀ g ∈ X.faces, g ∉ Q := fun X g hg hQ => by
    obtain ⟨z, hzD, hzg⟩ := (Finset.mem_filter.mp hQ).2; exact X.hFaces_noDeep g hg z hzD hzg
  have hcap_Q_of_uv : ∀ (X : FtcDpCap D) (e : Fin D.m × Fin D.m), e ∈ dQ →
      ((X.u = e.1 ∧ X.v = e.2) ∨ (X.u = e.2 ∧ X.v = e.1)) →
      ∀ g : D.Face, (X.u, X.v) ∈ directedEdges (positiveTriangle g) → g ∉ X.faces → g ∈ Q := fun X e he hP g hgd _ => by
    obtain ⟨fQ, hfQQ, hfQd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    have hvuX : (X.v, X.u) ∈ directedBoundaryOf D X.faces := by rw [X.hDir_eq]; exact Finset.mem_union_right _ (by simp)
    obtain ⟨fS, hfSX, hfSd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hvuX).1
    rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfd' : (X.u, X.v) ∈ directedEdges (positiveTriangle fQ) := by rwa [h1, h2]
      exact (directed_edge_unique D.normalizedCover fQ g _ hfd' hgd) ▸ hfQQ
    · have hfd' : (X.v, X.u) ∈ directedEdges (positiveTriangle fQ) := by rwa [h2, h1]
      exact (hcap_noQ X fS hfSX ((directed_edge_unique D.normalizedCover fQ fS _ hfd' hfSd) ▸ hfQQ)).elim
  have hcap_bdry_u : ∀ (X : FtcDpCap D), ∀ ed ∈ directedBoundaryOf D X.faces,
      ed.1 = X.u ∨ ed.2 = X.u → ed = (X.u, D.boundary.owner X.a) ∨ ed = (X.v, X.u) := fun X ed hed hinc => by
    rw [X.hDir_eq] at hed
    have huNB := (mem_interiorSites_iff D X.u).mp (ShellSites_subset_interior D (Finset.mem_filter.mp X.hu_ds).1)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hed
    rcases hed with ⟨t, rfl⟩ | rfl | rfl | rfl
    · rcases hinc with h | h <;> exact (huNB (h ▸ D.boundary.owner_boundary _)).elim
    · rcases hinc with h | h
      · exact (huNB (h ▸ D.boundary.owner_boundary _)).elim
      · exact (X.huv h.symm).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcap_bdry_v : ∀ (X : FtcDpCap D), ∀ ed ∈ directedBoundaryOf D X.faces,
      ed.1 = X.v ∨ ed.2 = X.v → ed = (X.v, X.u) ∨ ed = (D.boundary.owner (ownerStep D X.m X.a), X.v) := fun X ed hed hinc => by
    rw [X.hDir_eq] at hed
    have hvNB := (mem_interiorSites_iff D X.v).mp (ShellSites_subset_interior D (Finset.mem_filter.mp X.hv_ds).1)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hed
    rcases hed with ⟨t, rfl⟩ | rfl | rfl | rfl
    · rcases hinc with h | h <;> exact (hvNB (h ▸ D.boundary.owner_boundary _)).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
    · rcases hinc with h | h
      · exact (X.huv h).elim
      · exact (hvNB (h ▸ D.boundary.owner_boundary _)).elim
  have hfaces_disj : Disjoint C1.faces C2.faces := by
    have hside_contra : ∀ (X Y : FtcDpCap D) (eX eY : Fin D.m × Fin D.m),
        eX ∈ dQ → eY ∈ dQ → eX ≠ eY →
        ((X.u = eX.1 ∧ X.v = eX.2) ∨ (X.u = eX.2 ∧ X.v = eX.1)) →
        ((Y.u = eY.1 ∧ Y.v = eY.2) ∨ (Y.u = eY.2 ∧ Y.v = eY.1)) →
        (X.a = bIdx X.u ∧ ownerStep D X.m X.a = bIdx X.v) →
        (Y.a = bIdx Y.u ∧ ownerStep D Y.m Y.a = bIdx Y.v) →
        ∀ (ed : Fin D.m × Fin D.m) (f : D.Face),
          ed ∈ directedBoundaryOf D X.faces → ed ∉ outerEdges D.boundary →
          f ∈ X.faces → f ∈ Y.faces → ed ∈ directedEdges (positiveTriangle f) → False := by
      intro X Y eX eY heX heY heNe hPX hPY hAX hAY ed f hedX hedNO hfX hfY hfdir
      have hX_mem_Y : ∀ w : Fin D.m, w ∈ ({X.u, X.v} : Finset _) → w ∈ f.val → w = Y.u ∨ w = Y.v := fun w hw hwf => by
        have hw_ds : w ∈ deepShellSites D := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact X.hu_ds; exact X.hv_ds
        have hwNB := (mem_interiorSites_iff D w).mp (ShellSites_subset_interior D (Finset.mem_filter.mp hw_ds).1)
        have hsub := Y.hFaces_sub f hfY hwf
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with (⟨t, h⟩ | h | h | h | h)
        · exact (hwNB (h ▸ D.boundary.owner_boundary _)).elim
        · exact Or.inr h
        · exact Or.inl h
        · exfalso; obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hw_ds; exact (Finset.mem_filter.mp (h ▸ Y.hs1_pure : w ∈ pureShellSites D)).2 z hzD hadj
        · exfalso; obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hw_ds; exact (Finset.mem_filter.mp (h ▸ Y.hs2_pure : w ∈ pureShellSites D)).2 z hzD hadj
      have hno_eq_pair : ∀ (heq : ({X.u, X.v} : Finset _) = {Y.u, Y.v}), False := fun heq => by
        have hpX : ({eX.1, eX.2} : Finset _) = {X.u, X.v} := by rcases hPX with ⟨h1, h2⟩ | ⟨h1, h2⟩; rw [h1, h2]; rw [h1, h2, Finset.pair_comm]
        have hpY : ({eY.1, eY.2} : Finset _) = {Y.u, Y.v} := by rcases hPY with ⟨h1, h2⟩ | ⟨h1, h2⟩; rw [h1, h2]; rw [h1, h2, Finset.pair_comm]
        have hp : ({eX.1, eX.2} : Finset _) = {eY.1, eY.2} := hpX.trans (heq.trans hpY.symm)
        have h1 : eX.1 ∈ ({eY.1, eY.2} : Finset _) := by rw [← hp]; simp
        have h2 : eX.2 ∈ ({eY.1, eY.2} : Finset _) := by rw [← hp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ha | ha <;> rcases h2 with hb | hb
        · exact (directedBoundaryOf_adjacent D heX).1 (ha.trans hb.symm)
        · exact heNe (Prod.ext ha hb)
        · exact (Finset.mem_filter.mp heX).2 (Finset.mem_filter.mp (show eX.swap ∈ dQ from (show eX.swap = eY from Prod.ext hb ha).symm ▸ heY)).1
        · exact (directedBoundaryOf_adjacent D heX).1 (ha.trans hb.symm)
      obtain ⟨_, _, hf1, hf2, _⟩ := directed_edge_owners D.normalizedCover f hfdir
      rw [X.hDir_eq] at hedX
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hedX
      rcases hedX with ⟨t, rfl⟩ | rfl | rfl | rfl
      · exact hedNO (Finset.mem_image.mpr ⟨ownerStep D t.val X.a, Finset.mem_univ _, rfl⟩)
      · rcases hX_mem_Y X.v (by simp) hf2 with hvU | hvV
        · have hb_eq : D.boundary.owner (ownerStep D X.m X.a) = D.boundary.owner Y.a := by rw [hAX.2, hvU, ← hAY.1]
          have hYout : (Y.u, D.boundary.owner Y.a) ∈ directedBoundaryOf D Y.faces := by rw [Y.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          exact (Finset.mem_filter.mp hYout).2 (Finset.mem_biUnion.mpr ⟨f, hfY, by rwa [← hb_eq, ← hvU]⟩)
        · have hXout : (D.boundary.owner (ownerStep D X.m X.a), X.v) ∈ directedBoundaryOf D X.faces := by rw [X.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hYout : (D.boundary.owner (ownerStep D Y.m Y.a), X.v) ∈ directedBoundaryOf D Y.faces := by rw [hvV, Y.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hb_eq : D.boundary.owner (ownerStep D X.m X.a) = D.boundary.owner (ownerStep D Y.m Y.a) := by rw [hAX.2, hvV, ← hAY.2]
          have hXvu : (X.v, X.u) ∈ directedBoundaryOf D X.faces := by rw [X.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hYvu : (X.v, Y.u) ∈ directedBoundaryOf D Y.faces := by rw [hvV, Y.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hu_eq : X.u = Y.u := ftc_star_disjoint_of_shared_in_edge D Q X.faces Y.faces
            (ShellSites_subset_interior D (Finset.mem_filter.mp X.hv_ds).1)
            (hcap_noQ X) (hcap_noQ Y)
            (hcap_bdry_v X) (fun e he h => by
              rcases hcap_bdry_v Y e he (hvV ▸ h) with h1 | h2
              · exact Or.inl (hvV ▸ h1)
              · exact Or.inr (by rw [hvV, hb_eq]; exact h2))
            (hcap_Q_of_uv X eX heX hPX)
            (fun g hgd hgn => hcap_Q_of_uv Y eY heY hPY g (by rwa [← hvV]) hgn)
            hXvu hYvu hXout (hb_eq ▸ hYout)
          exact hno_eq_pair (by rw [hu_eq, hvV])
      · have h1 := hX_mem_Y X.v (by simp) hf1; have h2 := hX_mem_Y X.u (by simp) hf2
        rcases h1 with hv | hv <;> rcases h2 with hu | hu
        · exact X.huv (hu.trans hv.symm)
        · exact hno_eq_pair (by rw [hu, hv, Finset.pair_comm])
        · exact hno_eq_pair (by rw [hu, hv])
        · exact X.huv (hu.trans hv.symm)
      · rcases hX_mem_Y X.u (by simp) hf1 with huU | huV
        · have hXout : (X.u, D.boundary.owner X.a) ∈ directedBoundaryOf D X.faces := by rw [X.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hYout : (X.u, D.boundary.owner Y.a) ∈ directedBoundaryOf D Y.faces := by rw [huU, Y.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hb_eq : D.boundary.owner X.a = D.boundary.owner Y.a := by rw [hAX.1, huU, ← hAY.1]
          have hXvu : (X.v, X.u) ∈ directedBoundaryOf D X.faces := by rw [X.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hYvu : (Y.v, X.u) ∈ directedBoundaryOf D Y.faces := by rw [huU, Y.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          have hv_eq : X.v = Y.v := ftc_star_disjoint_of_shared_edge D Q X.faces Y.faces
            (ShellSites_subset_interior D (Finset.mem_filter.mp X.hu_ds).1)
            (hcap_noQ X) (hcap_noQ Y)
            (hcap_bdry_u X) (fun e he h => by
              rcases hcap_bdry_u Y e he (huU ▸ h) with h1 | h2
              · exact Or.inl (by rw [huU, hb_eq]; exact h1)
              · exact Or.inr (huU ▸ h2))
            (hcap_Q_of_uv X eX heX hPX)
            (fun g hgd hgn => hcap_Q_of_uv Y eY heY hPY g (huU ▸ hgd) hgn)
            hXvu hYvu hXout (hb_eq ▸ hYout)
          exact hno_eq_pair (by rw [huU, hv_eq])
        · have hb_eq : D.boundary.owner X.a = D.boundary.owner (ownerStep D Y.m Y.a) := by rw [hAX.1, huV, ← hAY.2]
          have hYout : (D.boundary.owner (ownerStep D Y.m Y.a), Y.v) ∈ directedBoundaryOf D Y.faces := by rw [Y.hDir_eq]; exact Finset.mem_union_right _ (by simp)
          exact (Finset.mem_filter.mp hYout).2 (Finset.mem_biUnion.mpr ⟨f, hfY, by rwa [← hb_eq, ← huV]⟩)
    rw [Finset.disjoint_left]; intro f0' hf1 hf2
    let T12 := C1.faces ∩ C2.faces
    have hTne : T12.Nonempty := ⟨f0', Finset.mem_inter.mpr ⟨hf1, hf2⟩⟩
    have hTprop : T12 ≠ Finset.univ := fun hU =>
      ftc_cap_faces_ne_univ D hT C1.faces C1.hFaces_noDeep
        (Finset.eq_univ_of_forall fun f => (Finset.mem_inter.mp (hU.symm ▸ Finset.mem_univ f)).1)
    have hnotO := directedBoundaryOf_not_subset_outer_of_proper D hTne hTprop
    have hex_edge : ∃ ed ∈ directedBoundaryOf D T12, ed ∉ outerEdges D.boundary := by
      by_contra h; push Not at h; exact hnotO h
    obtain ⟨ed, hedT, hedNO⟩ := hex_edge
    obtain ⟨f, hfT, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hedT).1
    obtain ⟨hfC1, hfC2⟩ := Finset.mem_inter.mp hfT
    by_cases hr1 : ∃ g ∈ C1.faces, ed.swap ∈ directedEdges (positiveTriangle g)
    · obtain ⟨g, hg1, hgd⟩ := hr1
      have hgn2 : g ∉ C2.faces := fun hg2 => (Finset.mem_filter.mp hedT).2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_inter.mpr ⟨hg1, hg2⟩, hgd⟩)
      have hed2 : ed ∈ directedBoundaryOf D C2.faces := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hfC2, hfdir⟩, fun h => by
        obtain ⟨g', hg'2, hg'd⟩ := Finset.mem_biUnion.mp h; exact hgn2 ((directed_edge_unique D.normalizedCover g g' ed.swap hgd hg'd) ▸ hg'2)⟩
      exact hside_contra C2 C1 e2 e1 he2 he1 he_ne.symm hP2 hP1 hA2 hA1 ed f hed2 hedNO hfC2 hfC1 hfdir
    · have hed1 : ed ∈ directedBoundaryOf D C1.faces := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hfC1, hfdir⟩, fun h => by
        obtain ⟨g', hg'1, hg'd⟩ := Finset.mem_biUnion.mp h; exact hr1 ⟨g', hg'1, hg'd⟩⟩
      exact hside_contra C1 C2 e1 e2 he1 he2 he_ne hP1 hP2 hA1 hA2 ed f hed1 hedNO hfC1 hfC2 hfdir
  have harc_disj : Disjoint C1.arc C2.arc := Finset.disjoint_left.mpr fun j hj1 hj2 => by
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp (C1.hArc_eq ▸ hj1)
    obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp (C2.hArc_eq ▸ hj2)
    exact Finset.disjoint_left.mp hfaces_disj (C1.hArc_in t1) (heq ▸ C2.hArc_in t2)
  exact ⟨harc_disj, hfaces_disj, hg2_ne⟩

private lemma ftc_all_dp_caps_extract (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    ∃ (capOf : ∀ e ∈ doublePocketEdges D, FtcDpCap D),
      (∀ e he, (capOf e he).dpEdge = e) ∧
      (∀ e₁ he₁ e₂ he₂, e₁ ≠ e₂ →
        Disjoint (capOf e₁ he₁).arc (capOf e₂ he₂).arc ∧
        Disjoint (capOf e₁ he₁).faces (capOf e₂ he₂).faces ∧
        (capOf e₁ he₁).g2 ≠ (capOf e₂ he₂).g2) :=
  ftc_all_dp_caps_extract_res D hT fun _ he => by
    have hBmem := hT.2.2.2.2 hm30
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with h15 | h16 | h17 | h18 | h19
    · have h0 := b15_doublePocketCount_eq_zero_of_cover D hT hm30 h15
      unfold doublePocketCount at h0; rw [Finset.card_eq_zero.mp h0] at he; exact (Finset.notMem_empty _ he).elim
    · omega
    · omega
    · omega
    · omega

/-! ## Section 4: Unconditional Caps, Disjointness, Nonclean Tip Fan & Euler Bounds -/

section FinalClosures

/-! ### Section 4A: Generic Disjointness, Quad Extraction, Ear Filtering & Budget Runner -/

private lemma ftc_next_ne_self_gen {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (j : Fin D.B) : D.boundary.next j ≠ j := by
  have hB7 := seven_le_boundary D
  intro h
  have h1 : ownerStep D 1 j = j := h
  rw [ownerStep_eq_boundaryShift] at h1
  have := (boundaryShift_eq_iff D j (by omega) (by omega)).mp
    ((boundaryShift_zero D j).trans h1.symm)
  omega

private lemma ftc_B_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) : 15 ≤ D.B ∧ D.B ≤ 19 := by
  rcases hT.2.2.1 with hm29 | hm30
  · have hB := hT.2.2.2.1 hm29
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h <;> omega
  · have hB := hT.2.2.2.2 hm30
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h | h | h <;> omega

private lemma ftc_face_dir_or_swap (D : RadialStrictVoronoiCover 30 radius)
    (f : D.Face) {a b : Fin D.m} (hne : a ≠ b) (ha : a ∈ f.val) (hb : b ∈ f.val) :
    (a, b) ∈ directedEdges (positiveTriangle f) ∨ (b, a) ∈ directedEdges (positiveTriangle f) := by
  refine (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
    (positiveTriangle_valid D.normalizedCover f) a b).mpr ⟨hne, ?_, ?_⟩
  · change a ∈ (positiveTriangle f).vertices; rw [positiveTriangle_vertices]; exact ha
  · change b ∈ (positiveTriangle f).vertices; rw [positiveTriangle_vertices]; exact hb

private lemma ftc_outer_edge_no_rev (D : RadialStrictVoronoiCover 30 radius)
    (k : Fin D.B) (g : D.Face) :
    (D.boundary.owner (D.boundary.next k), D.boundary.owner k) ∉ directedEdges (positiveTriangle g) := by
  intro hgd
  have hmem : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈
      DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
        (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) := by
    rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hno := (Finset.mem_filter.mp hmem).2
  exact hno (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hgd⟩)

private lemma ftc_ownerStep_diff_eq (D : RadialStrictVoronoiCover 30 radius)
    (a b : Fin D.B) :
    ownerStep D ((b.val + D.B - a.val) % D.B) a = b := by
  rw [ownerStep_eq_boundaryShift]; apply Fin.ext
  change (a.val + (b.val + D.B - a.val) % D.B) % D.B = b.val
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show a.val + (b.val + D.B - a.val) = b.val + D.B by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma ftc_next_ne_prev_gen {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (j : Fin D.B) : D.boundary.next j ≠ boundaryPrev D j := by
  have hB7 := seven_le_boundary D
  intro h
  have h2 : ownerStep D 2 (boundaryPrev D j) = boundaryPrev D j := by
    change D.boundary.next (D.boundary.next (boundaryPrev D j)) = boundaryPrev D j
    rw [boundaryNext_prev]; exact h
  rw [ownerStep_eq_boundaryShift] at h2
  have := (boundaryShift_eq_iff D (boundaryPrev D j) (by omega) (by omega)).mp
    ((boundaryShift_zero D _).trans h2.symm)
  omega

private lemma ftc_ear_bEF_eq_imp (D : RadialStrictVoronoiCover 30 radius)
    {k j : Fin D.B} (hk : isSingleEar D k)
    (hj : boundaryEdgeFace D j = boundaryEdgeFace D k) :
    j = boundaryPrev D k ∨ j = k := by
  have hB7 := seven_le_boundary D
  have hval : (boundaryEdgeFace D k).val =
      {D.boundary.owner (boundaryPrev D k), D.boundary.owner k, D.boundary.owner (D.boundary.next k)} :=
    rawOOOEars_face_val D hk.1
  have h1 : D.boundary.owner j ∈ (boundaryEdgeFace D k).val := hj ▸ boundaryEdgeFace_mem_left D j
  have h2 : D.boundary.owner (D.boundary.next j) ∈ (boundaryEdgeFace D k).val := hj ▸ boundaryEdgeFace_mem_right D j
  rw [hval] at h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hno3 : D.boundary.next (D.boundary.next k) ≠ boundaryPrev D k := fun h => by
    have hst : ownerStep D 3 (boundaryPrev D k) = boundaryPrev D k := by
      change D.boundary.next (D.boundary.next (D.boundary.next (boundaryPrev D k))) = boundaryPrev D k
      rw [boundaryNext_prev, h]
    rw [ownerStep_eq_boundaryShift] at hst
    have := (boundaryShift_eq_iff D (boundaryPrev D k) (by omega) (by omega)).mp
      ((boundaryShift_zero D _).trans hst.symm)
    omega
  have hj1 : j = boundaryPrev D k ∨ j = k ∨ j = D.boundary.next k := by
    rcases h1 with h | h | h
    · exact Or.inl (D.owner_injective h)
    · exact Or.inr (Or.inl (D.owner_injective h))
    · exact Or.inr (Or.inr (D.owner_injective h))
  have hj2 : D.boundary.next j = boundaryPrev D k ∨ D.boundary.next j = k ∨
      D.boundary.next j = D.boundary.next k := by
    rcases h2 with h | h | h
    · exact Or.inl (D.owner_injective h)
    · exact Or.inr (Or.inl (D.owner_injective h))
    · exact Or.inr (Or.inr (D.owner_injective h))
  rcases hj1 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases hj2 with h | h | h
    · exact (hno3 h).elim
    · exact (ftc_next_ne_prev_gen D k (by
        apply D.boundary.next_injective; rw [boundaryNext_prev]
        simpa [boundaryPrev_next] using h)).elim
    · exact (ftc_next_ne_self_gen D _ h).elim

private lemma ftc_ear_distinct_faces (D : RadialStrictVoronoiCover 30 radius)
    {k₁ k₂ : Fin D.B} (hk₁ : isSingleEar D k₁) (hk₂ : isSingleEar D k₂) (hne : k₁ ≠ k₂) :
    boundaryEdgeFace D k₁ ≠ boundaryEdgeFace D k₂ ∧
    Disjoint ({boundaryPrev D k₁, k₁} : Finset (Fin D.B)) {boundaryPrev D k₂, k₂} := by
  have hface_ne : boundaryEdgeFace D k₁ ≠ boundaryEdgeFace D k₂ := fun hEq => by
    have hprev := ftc_ear_bEF_eq_imp D hk₁ (hk₂.1.trans hEq.symm)
    have hk := ftc_ear_bEF_eq_imp D hk₁ hEq.symm
    rcases hk with h | h
    · rcases hprev with hp | hp
      · exact ftc_next_ne_self_gen D k₁ (by
          have h1 : D.boundary.next k₂ = k₁ := by rw [h, boundaryNext_prev]
          have h2 : k₂ = k₁ := by rw [← boundaryNext_prev D k₂, hp, boundaryNext_prev]
          exact (h1.symm.trans (by rw [h2])).symm)
      · exact ftc_next_ne_prev_gen D k₁ (by
          have := congrArg D.boundary.next hp
          simp only [boundaryNext_prev] at this
          rw [← this, h])
    · exact hne h.symm
  have hdisj : Disjoint ({boundaryPrev D k₁, k₁} : Finset (Fin D.B)) {boundaryPrev D k₂, k₂} :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
      have h1 : boundaryEdgeFace D j = boundaryEdgeFace D k₁ := by
        rcases hj1 with rfl | rfl; exact hk₁.1; rfl
      have h2 : boundaryEdgeFace D j = boundaryEdgeFace D k₂ := by
        rcases hj2 with rfl | rfl; exact hk₂.1; rfl
      exact hface_ne (h1.symm.trans h2)
  exact ⟨hface_ne, hdisj⟩

private lemma ftc_two_bEF_eq_rawEar (D : RadialStrictVoronoiCover 30 radius)
    {j₁ j₂ : Fin D.B} (hne : j₁ ≠ j₂) (heq : boundaryEdgeFace D j₁ = boundaryEdgeFace D j₂) :
    ∃ k ∈ rawOOOEars D, (j₁ = boundaryPrev D k ∨ j₁ = k) ∧ (j₂ = boundaryPrev D k ∨ j₂ = k) := by
  have hB7 := seven_le_boundary D
  set f := boundaryEdgeFace D j₁
  have hf3 : f.val.card = 3 := f.card
  have hm1L : D.boundary.owner j₁ ∈ f.val := boundaryEdgeFace_mem_left D j₁
  have hm1R : D.boundary.owner (D.boundary.next j₁) ∈ f.val := boundaryEdgeFace_mem_right D j₁
  have hm2L : D.boundary.owner j₂ ∈ f.val := heq ▸ boundaryEdgeFace_mem_left D j₂
  have hm2R : D.boundary.owner (D.boundary.next j₂) ∈ f.val := heq ▸ boundaryEdgeFace_mem_right D j₂
  have hno2 : ∀ x y : Fin D.B, D.boundary.next x = y → D.boundary.next y = x → False := fun x y h1 h2 => by
    have hst : ownerStep D 2 x = x := by change D.boundary.next (D.boundary.next x) = x; rw [h1, h2]
    rw [ownerStep_eq_boundaryShift] at hst
    have := (boundaryShift_eq_iff D x (by omega) (by omega)).mp ((boundaryShift_zero D x).trans hst.symm)
    omega
  by_cases h1 : D.boundary.next j₁ = j₂
  · have hraw : isRawOOOEars D j₂ := by
      change boundaryEdgeFace D (boundaryPrev D j₂) = boundaryEdgeFace D j₂
      rw [show boundaryPrev D j₂ = j₁ by rw [← h1, boundaryPrev_next]]; exact heq
    exact ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hraw⟩,
      Or.inl (by rw [← h1, boundaryPrev_next]), Or.inr rfl⟩
  · by_cases h2 : D.boundary.next j₂ = j₁
    · have hraw : isRawOOOEars D j₁ := by
        change boundaryEdgeFace D (boundaryPrev D j₁) = boundaryEdgeFace D j₁
        rw [show boundaryPrev D j₁ = j₂ by rw [← h2, boundaryPrev_next]]; exact heq.symm
      exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hraw⟩,
        Or.inr rfl, Or.inl (by rw [← h2, boundaryPrev_next])⟩
    · exfalso
      have hn1 : D.boundary.next j₁ ≠ j₁ := ftc_next_ne_self_gen D j₁
      have hn2 : D.boundary.next j₂ ≠ j₂ := ftc_next_ne_self_gen D j₂
      have hne_pair : D.boundary.next j₁ ≠ D.boundary.next j₂ := fun h => hne (D.boundary.next_injective h)
      have hsub : ({D.boundary.owner j₁, D.boundary.owner (D.boundary.next j₁),
          D.boundary.owner j₂, D.boundary.owner (D.boundary.next j₂)} : Finset (Fin D.m)) ⊆ f.val := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({D.boundary.owner j₁, D.boundary.owner (D.boundary.next j₁),
          D.boundary.owner j₂, D.boundary.owner (D.boundary.next j₂)} : Finset (Fin D.m)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hn1.symm, D.owner_injective.ne hne, D.owner_injective.ne (Ne.symm h2)]),
            Finset.card_insert_of_notMem (by simp [D.owner_injective.ne h1, D.owner_injective.ne hne_pair]),
            Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hn2.symm]),
            Finset.card_singleton]
      have hle := Finset.card_le_card hsub; omega

private lemma ftc_no_isolated_pair_of_no_deep (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {x₁ x₂ : Fin D.m}
    (hx₁ : x₁ ∈ ShellSites D) (hx₂ : x₂ ∈ ShellSites D)
    (hnb₁ : ∀ w ∈ D.interiorSites, VoronoiAdjacent D.center x₁ w → w = x₂)
    (hnb₂ : ∀ w ∈ D.interiorSites, VoronoiAdjacent D.center x₂ w → w = x₁) :
    False := by
  have hB7 := seven_le_boundary D
  let Sfull : Finset D.Face := Finset.univ.filter (fun f => x₁ ∈ f.val ∨ x₂ ∈ f.val)
  have hSfull_ne : Sfull.Nonempty := by
    obtain ⟨f, hf⟩ := ftc_exists_face_of_interior D (ShellSites_subset_interior D hx₁)
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hf⟩⟩
  have hSfull_noD : ∀ f ∈ Sfull, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hz hzf => by
    rcases (Finset.mem_filter.mp hf).2 with hx | hx
    · have hne : x₁ ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hx₁ (h ▸ hz)
      have hzS : z = x₂ := hnb₁ z (DeepSites_subset_interior D hz) (adjacent_of_face D f hne.symm hzf hx).symm
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) hx₂ (hzS ▸ hz)
    · have hne : x₂ ≠ z := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hx₂ (h ▸ hz)
      have hzS : z = x₁ := hnb₂ z (DeepSites_subset_interior D hz) (adjacent_of_face D f hne.symm hzf hx).symm
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) hx₁ (hzS ▸ hz)
  have hbdry_oo : ∀ e ∈ directedBoundaryOf D Sfull,
      e.1 ∈ BoundarySites D ∧ e.2 ∈ BoundarySites D := fun e he => by
    obtain ⟨f, hfS, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, h1, h2, h12, _⟩ := directed_edge_owners D.normalizedCover f hfd
    have hnotX : ∀ w : Fin D.m, w ∈ f.val → w ≠ x₁ → w ≠ x₂ → w ∈ BoundarySites D :=
      fun w hwf hne1 hne2 => by
        by_contra hnb
        have hwInt : w ∈ D.interiorSites := (mem_interiorSites_iff D w).mpr hnb
        rcases (Finset.mem_filter.mp hfS).2 with hx | hx
        · exact hne2 (hnb₁ w hwInt (adjacent_of_face D f hne1.symm hx hwf))
        · exact hne1 (hnb₂ w hwInt (adjacent_of_face D f hne2.symm hx hwf))
    have hno_x : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ≠ x₁ ∧ w ≠ x₂ := fun w hw =>
      ⟨fun h1' => by
        subst h1'
        have hI := ShellSites_subset_interior D hx₁
        obtain ⟨f', hf'ne, hA, hB⟩ : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
          rcases hw with ha | hb
          · exact interior_edge_second_face_of_mem D (ha ▸ hI) f h1 h2 h12
          · obtain ⟨f', hn, hB, hA⟩ := interior_edge_second_face_of_mem D (hb ▸ hI) f h2 h1 h12.symm
            exact ⟨f', hn, hA, hB⟩
        have hf'S : f' ∈ Sfull := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rcases hw with ha | hb; exact ha ▸ hA; exact hb ▸ hB)⟩
        rcases ftc_face_dir_or_swap D f' h12 hA hB with hd | hsw
        · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hd hfd)
        · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'S, hsw⟩),
       fun h2' => by
        subst h2'
        have hI := ShellSites_subset_interior D hx₂
        obtain ⟨f', hf'ne, hA, hB⟩ : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
          rcases hw with ha | hb
          · exact interior_edge_second_face_of_mem D (ha ▸ hI) f h1 h2 h12
          · obtain ⟨f', hn, hB, hA⟩ := interior_edge_second_face_of_mem D (hb ▸ hI) f h2 h1 h12.symm
            exact ⟨f', hn, hA, hB⟩
        have hf'S : f' ∈ Sfull := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by rcases hw with ha | hb; exact ha ▸ hA; exact hb ▸ hB)⟩
        rcases ftc_face_dir_or_swap D f' h12 hA hB with hd | hsw
        · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hd hfd)
        · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'S, hsw⟩)⟩
    have hn1 := hno_x e.1 (Or.inl rfl)
    have hn2 := hno_x e.2 (Or.inr rfl)
    exact ⟨hnotX e.1 h1 hn1.1 hn1.2, hnotX e.2 h2 hn2.1 hn2.2⟩
  let nonOut : Finset (Fin D.m × Fin D.m) := (directedBoundaryOf D Sfull).filter (fun e => e ∉ outerEdges D.boundary)
  have hcap_ex : ∀ e ∈ nonOut, ∃ S : Finset D.Face,
      (∀ f ∈ S, f.val ⊆ BoundarySites D) ∧
      e.swap ∈ directedBoundaryOf D S ∧
      (∀ ed ∈ directedBoundaryOf D S, ed ≠ e.swap → ed ∈ outerEdges D.boundary) := fun e he => by
    have heB := (Finset.mem_filter.mp he).1
    have hno := (Finset.mem_filter.mp he).2
    have ⟨hB1, hB2⟩ := hbdry_oo e heB
    obtain ⟨a, ha⟩ := (mem_BoundarySites_iff D e.1).mp hB1
    obtain ⟨b, hb⟩ := (mem_BoundarySites_iff D e.2).mp hB2
    obtain ⟨fS, hfSB, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp heB).1
    obtain ⟨_, _, hfS1, hfS2, hfS12, _⟩ := directed_edge_owners D.normalizedCover fS hfd
    have hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b) := by
      rw [ha, hb]; exact adjacent_of_face D fS hfS12 hfS1 hfS2
    have hab : a ≠ b := fun h => hfS12 (by rw [← ha, ← hb, h])
    let r1 : ℕ := (b.val + D.B - a.val) % D.B
    have hr1_lt : r1 < D.B := Nat.mod_lt _ (by omega)
    have hr1_eq : ownerStep D r1 a = b := ftc_ownerStep_diff_eq D a b
    have hr1_pos : 1 ≤ r1 := by
      by_contra h0; push Not at h0
      have hrm : r1 = 0 := by omega
      rw [hrm, ownerStep_eq_boundaryShift, boundaryShift_zero] at hr1_eq; exact hab hr1_eq
    have hsp := oo_chord_short_span_le D hT a hr1_pos hr1_lt (hr1_eq.symm ▸ hadj)
    have hB_le19 : D.B ≤ 19 := (ftc_B_bounds D hT).2
    have hr_ne1 : r1 ≠ 1 := fun h1 => by
      have hbn : D.boundary.next a = b := by rw [← hr1_eq, h1]; rfl
      exact hno (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by apply Prod.ext; exact ha; rw [hbn, hb]⟩)
    have hfS_notB : ¬ fS.val ⊆ BoundarySites D := fun hsub => by
      rcases (Finset.mem_filter.mp hfSB).2 with hx | hx
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hsub hx) hx₁
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hsub hx) hx₂
    by_cases hle : r1 ≤ D.B - r1
    · have hr14 : r1 + 14 ≤ D.B := by rw [min_eq_left hle] at hsp; omega
      obtain ⟨S, hSB, _, _, _, hDir, _⟩ :=
        DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.oo_chord_insideSites_empty D hT a (by omega) hr14 (hr1_eq.symm ▸ hadj)
      refine ⟨S, hSB, ?_, ?_⟩
      · rw [hDir]; apply Finset.mem_union_right
        simp only [Finset.mem_singleton, Prod.swap, hr1_eq, ha, hb]
      · intro ed hed hne_sw
        rw [hDir] at hed
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hed
        rcases hed with ⟨t, rfl⟩ | rfl
        · exact Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩
        · exact (hne_sw (by simp [Prod.swap, hr1_eq, ha, hb])).elim
    · have hr2_2 : 2 ≤ D.B - r1 := by
        rw [min_eq_right (le_of_not_ge hle)] at hsp
        have hsum : r1 + (D.B - r1) = D.B := by omega
        by_contra hlt; push Not at hlt
        have hc : D.B - r1 = 0 ∨ D.B - r1 = 1 := by omega
        rcases hc with h0 | h1
        · omega
        · have hb1 : D.boundary.next b = a := by
            change ownerStep D 1 b = a
            rw [← hr1_eq, ownerStep_add, show r1 + 1 = D.B by omega, ownerStep_eq_boundaryShift]
            apply Fin.ext; change (a.val + D.B) % D.B = a.val; simp [Nat.mod_eq_of_lt a.isLt]
          exact (ftc_outer_edge_no_rev D b fS (by rwa [hb1, ha, hb])).elim
      have hr2_14 : (D.B - r1) + 14 ≤ D.B := by rw [min_eq_right (le_of_not_ge hle)] at hsp; omega
      have hback : ownerStep D (D.B - r1) b = a := by
        rw [← hr1_eq, ownerStep_add, show r1 + (D.B - r1) = D.B by omega]
        rw [ownerStep_eq_boundaryShift]; apply Fin.ext
        change (a.val + D.B) % D.B = a.val; simp [Nat.mod_eq_of_lt a.isLt]
      obtain ⟨S, hSB, _, _, _, hDir, _⟩ :=
        DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.oo_chord_insideSites_empty D hT b hr2_2 hr2_14 (hback.symm ▸ hadj.symm)
      exfalso
      have he_in_S : e ∈ directedBoundaryOf D S := by
        rw [hDir]; apply Finset.mem_union_right; simp [hback, ha, hb]
      obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he_in_S).1
      have hg_eq : g = fS := directed_edge_unique D.normalizedCover g fS e hgd hfd
      exact hfS_notB (hg_eq ▸ hSB g hgS)
  let capOf : (Fin D.m × Fin D.m) → Finset D.Face := fun e =>
    if he : e ∈ nonOut then (hcap_ex e he).choose else ∅
  let Sfin : Finset D.Face := Sfull ∪ nonOut.biUnion capOf
  have hSfin_ne : Sfin.Nonempty := hSfull_ne.mono Finset.subset_union_left
  have hSfin_neU : Sfin ≠ Finset.univ := by
    refine ftc_cap_faces_ne_univ D hT Sfin fun f hf z hz hzf => ?_
    simp only [Sfin, Finset.mem_union, Finset.mem_biUnion] at hf
    rcases hf with hfS | ⟨e, he, hfc⟩
    · exact hSfull_noD f hfS z hz hzf
    · have hcEq : capOf e = (hcap_ex e he).choose := by dsimp [capOf]; rw [dite_eq_left he]
      have hB := (hcap_ex e he).choose_spec.1 f (hcEq ▸ hfc) hzf
      exact Finset.disjoint_left.mp (disjoint_boundary_deep D) hB hz
  have hsub_outer : directedBoundaryOf D Sfin ⊆ outerEdges D.boundary := by
    intro ed hed
    obtain ⟨hmem, hnoRev⟩ := Finset.mem_filter.mp hed
    obtain ⟨f, hfU, hfd⟩ := Finset.mem_biUnion.mp hmem
    simp only [Sfin, Finset.mem_union, Finset.mem_biUnion] at hfU
    rcases hfU with hfS | ⟨e, he, hfc⟩
    · by_cases hrv : ∃ g ∈ Sfull, ed.swap ∈ directedEdges (positiveTriangle g)
      · obtain ⟨g, hgS, hgd⟩ := hrv
        exact (hnoRev (Finset.mem_biUnion.mpr ⟨g, Finset.mem_union_left _ hgS, hgd⟩)).elim
      · have hedS : ed ∈ directedBoundaryOf D Sfull := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨f, hfS, hfd⟩, fun h => by
            obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp h; exact hrv ⟨g, hgS, hgd⟩⟩
        by_cases hO : ed ∈ outerEdges D.boundary
        · exact hO
        · exfalso
          have hne : ed ∈ nonOut := Finset.mem_filter.mpr ⟨hedS, hO⟩
          have hcEq : capOf ed = (hcap_ex ed hne).choose := by dsimp [capOf]; rw [dite_eq_left hne]
          have hsw : ed.swap ∈ directedBoundaryOf D (capOf ed) := hcEq ▸ (hcap_ex ed hne).choose_spec.2.1
          obtain ⟨g, hgC, hgd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hsw).1
          exact hnoRev (Finset.mem_biUnion.mpr ⟨g, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ed, hne, hgC⟩), hgd⟩)
    · have hcEq : capOf e = (hcap_ex e he).choose := by dsimp [capOf]; rw [dite_eq_left he]
      by_cases hrv : ∃ g ∈ capOf e, ed.swap ∈ directedEdges (positiveTriangle g)
      · obtain ⟨g, hgC, hgd⟩ := hrv
        exact (hnoRev (Finset.mem_biUnion.mpr ⟨g, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hgC⟩), hgd⟩)).elim
      · have hedC : ed ∈ directedBoundaryOf D (capOf e) := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨f, hfc, hfd⟩, fun h => by
            obtain ⟨g, hgC, hgd⟩ := Finset.mem_biUnion.mp h; exact hrv ⟨g, hgC, hgd⟩⟩
        by_cases heq : ed = e.swap
        · exfalso
          have heS : e ∈ directedBoundaryOf D Sfull := (Finset.mem_filter.mp he).1
          obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp heS).1
          have hsw : ed.swap = e := by rw [heq, Prod.swap_swap]
          exact hnoRev (Finset.mem_biUnion.mpr ⟨g, Finset.mem_union_left _ hgS, hsw ▸ hgd⟩)
        · exact (hcap_ex e he).choose_spec.2.2 ed (hcEq ▸ hedC) heq
  exact directedBoundaryOf_not_subset_outer_of_proper D hSfin_ne hSfin_neU hsub_outer

private lemma ftc_leaf_has_parent (D : RadialStrictVoronoiCover 30 radius)
    (lf : FtcLeafCap D) :
    lf.p ∈ D.interiorSites ∧ VoronoiAdjacent D.center lf.x lf.p ∧
    (∀ w ∈ D.interiorSites, VoronoiAdjacent D.center lf.x w → w = lf.p) := by
  have he : (lf.p, D.boundary.owner lf.k0) ∈ directedBoundaryOf D lf.faces := by
    rw [lf.hDir_eq]; exact Finset.mem_union_right _ (by simp)
  obtain ⟨heMem, _⟩ := Finset.mem_filter.mp he
  obtain ⟨f, hfL, hfd⟩ := Finset.mem_biUnion.mp heMem
  obtain ⟨_, _, hp_mem, _⟩ := directed_edge_owners D.normalizedCover f hfd
  have hx_mem : lf.x ∈ f.val := lf.hBdry_has_x _ (by simp) f hfL hfd
  have hadj : VoronoiAdjacent D.center lf.x lf.p := adjacent_of_face D f lf.hp_ne_x.symm hx_mem hp_mem
  refine ⟨lf.hpInt, hadj, fun w hwInt hwA => ?_⟩
  obtain ⟨_, hle1, _⟩ := Finset.mem_filter.mp lf.hx
  have hp_in : lf.p ∈ neighbors D.center lf.x ∩ D.interiorSites :=
    Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, lf.hpInt⟩
  have hw_in : w ∈ neighbors D.center lf.x ∩ D.interiorSites :=
    Finset.mem_inter.mpr ⟨mem_neighbors.mpr hwA, hwInt⟩
  exact Finset.card_le_one.mp hle1 w hw_in lf.p hp_in

private lemma ftc_leaf_arc_in (D : RadialStrictVoronoiCover 30 radius) (lf : FtcLeafCap D)
    {j : Fin D.B} (hj : j ∈ lf.arc) : boundaryEdgeFace D j ∈ lf.faces := by
  rw [lf.hArc_eq] at hj
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
  have hed : (D.boundary.owner (ownerStep D t.val lf.k0),
      D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0))) ∈ directedBoundaryOf D lf.faces := by
    rw [lf.hDir_eq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  obtain ⟨f, hfL, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hed).1
  obtain ⟨_, _, h1, h2, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
  exact (boundaryEdgeFace_unique D _ h1 h2) ▸ hfL

private lemma ftc_leaf_out_not (D : RadialStrictVoronoiCover 30 radius) (lf : FtcLeafCap D)
    {j : Fin D.B} (hj : j ∉ lf.arc) : boundaryEdgeFace D j ∉ lf.faces := by
  have hB7 := seven_le_boundary D
  intro hfL
  have h1 := lf.hFaces_sub _ hfL (boundaryEdgeFace_mem_left D j)
  have h2 := lf.hFaces_sub _ hfL (boundaryEdgeFace_mem_right D j)
  have hnoB : ∀ w : Fin D.m, w ∈ ({lf.x, lf.p} : Finset _) → w ∈ BoundarySites D → False := fun w hw hB => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (Finset.mem_filter.mp lf.hx).1
    · exact ((mem_interiorSites_iff D lf.p).mp lf.hpInt) hB
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with h1' | ⟨t1, ht1⟩
  · exact hnoB _ h1' (D.boundary.owner_boundary j)
  · rcases h2 with h2' | ⟨t2, ht2⟩
    · exact hnoB _ h2' (D.boundary.owner_boundary (D.boundary.next j))
    · have hj1 : ownerStep D t1.val lf.k0 = j := D.owner_injective ht1
      have hj2 : ownerStep D t2.val lf.k0 = D.boundary.next j := D.owner_injective ht2
      have hlen3 : lf.hLen ≤ 3 := by rcases lf.hLen_range with h | h <;> omega
      have hstep : ownerStep D (t1.val + 1) lf.k0 = ownerStep D t2.val lf.k0 := by
        rw [hj2, ← hj1]; exact Function.iterate_succ_apply' D.boundary.next t1.val lf.k0
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hstep
      have hEq := (boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp hstep
      exact hj (by rw [lf.hArc_eq]; exact Finset.mem_image.mpr ⟨⟨t1.val, by omega⟩, Finset.mem_univ _, hj1⟩)

private lemma ftc_dp_g2_not_bEF (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) (dp : FtcDpCap D) (j : Fin D.B) :
    boundaryEdgeFace D j ≠ dp.g2 := by
  intro hEq
  obtain ⟨z, hzD, hzg⟩ := dp.hg2_deep
  have h1 : D.boundary.owner j ∈ dp.g2.val := hEq ▸ boundaryEdgeFace_mem_left D j
  have hne : z ≠ D.boundary.owner j := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary j) (h ▸ hzD)
  have hadj : VoronoiAdjacent D.center z (D.boundary.owner j) := adjacent_of_face D dp.g2 hne hzg h1
  have hnb := deep_neighbor_mem_interior D hzD hadj
  exact ((mem_interiorSites_iff D _).mp hnb) (D.boundary.owner_boundary j)

private lemma ftc_oo_chord_not_in_dp_dir (D : RadialStrictVoronoiCover 30 radius) (dp : FtcDpCap D)
    {i j : Fin D.B} (hi : D.boundary.next i ≠ j) :
    (D.boundary.owner i, D.boundary.owner j) ∉ directedBoundaryOf D dp.faces := by
  intro hmem
  rw [dp.hDir_eq] at hmem
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨t, h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have hti := D.owner_injective h1; exact hi (by rw [← hti]; exact D.owner_injective h2)
  · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h2 ▸ D.boundary.owner_boundary j) (Finset.mem_filter.mp dp.hv_ds).1
  · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h1 ▸ D.boundary.owner_boundary i) (Finset.mem_filter.mp dp.hv_ds).1
  · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h1 ▸ D.boundary.owner_boundary i) (Finset.mem_filter.mp dp.hu_ds).1

private lemma ftc_oo_chord_not_in_leaf_dir (D : RadialStrictVoronoiCover 30 radius) (lf : FtcLeafCap D)
    {i j : Fin D.B} (hi : D.boundary.next i ≠ j) :
    (D.boundary.owner i, D.boundary.owner j) ∉ directedBoundaryOf D lf.faces := by
  intro hmem
  rw [lf.hDir_eq] at hmem
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨t, h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · have hti := D.owner_injective h1; exact hi (by rw [← hti]; exact D.owner_injective h2)
  · exact ((mem_interiorSites_iff D lf.p).mp lf.hpInt) (h2 ▸ D.boundary.owner_boundary j)
  · exact ((mem_interiorSites_iff D lf.p).mp lf.hpInt) (h1 ▸ D.boundary.owner_boundary i)

private lemma ftc_face_across_oo_chord (D : RadialStrictVoronoiCover 30 radius)
    (S : Finset D.Face) {f₁ f₂ : D.Face} {i j : Fin D.B}
    (hf₁ : f₁ ∈ S) (hne : f₁ ≠ f₂) (hi_ne_j : i ≠ j)
    (h1i : D.boundary.owner i ∈ f₁.val) (h1j : D.boundary.owner j ∈ f₁.val)
    (h2i : D.boundary.owner i ∈ f₂.val) (h2j : D.boundary.owner j ∈ f₂.val)
    (hno1 : (D.boundary.owner i, D.boundary.owner j) ∉ directedBoundaryOf D S)
    (hno2 : (D.boundary.owner j, D.boundary.owner i) ∉ directedBoundaryOf D S) :
    f₂ ∈ S := by
  by_contra hnot
  have hij_ne : D.boundary.owner i ≠ D.boundary.owner j := D.owner_injective.ne hi_ne_j
  have h1 := ftc_face_dir_or_swap D f₁ hij_ne h1i h1j
  have h2 := ftc_face_dir_or_swap D f₂ hij_ne h2i h2j
  rcases h1 with hd | hsw
  · apply hno1; refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f₁, hf₁, hd⟩, fun hr => ?_⟩
    obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp hr
    rcases h2 with hd2 | hsw2
    · exact hne (directed_edge_unique D.normalizedCover f₁ f₂ _ hd hd2)
    · exact hnot ((directed_edge_unique D.normalizedCover g f₂ _ hgd hsw2) ▸ hgS)
  · apply hno2; refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f₁, hf₁, hsw⟩, fun hr => ?_⟩
    obtain ⟨g, hgS, hgd⟩ := Finset.mem_biUnion.mp hr
    rcases h2 with hd2 | hsw2
    · exact hnot ((directed_edge_unique D.normalizedCover g f₂ _ hgd hd2) ▸ hgS)
    · exact hne (directed_edge_unique D.normalizedCover f₁ f₂ _ hsw hsw2)

private lemma ftc_ear_backFace_other (D : RadialStrictVoronoiCover 30 radius)
    {k : Fin D.B} (hk : isSingleEar D k) (fB : D.Face)
    (hfB_ne : fB ≠ boundaryEdgeFace D k)
    (ha : D.boundary.owner (boundaryPrev D k) ∈ fB.val)
    (hn : D.boundary.owner (D.boundary.next k) ∈ fB.val)
    (S : Finset D.Face)
    (hno1 : (D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)) ∉ directedBoundaryOf D S)
    (hno2 : (D.boundary.owner (D.boundary.next k), D.boundary.owner (boundaryPrev D k)) ∉ directedBoundaryOf D S) :
    boundaryEdgeFace D k ∈ S ↔ fB ∈ S := by
  have hval := rawOOOEars_face_val D hk.1
  have h1a : D.boundary.owner (boundaryPrev D k) ∈ (boundaryEdgeFace D k).val := by rw [hval]; simp
  have h1n : D.boundary.owner (D.boundary.next k) ∈ (boundaryEdgeFace D k).val := by rw [hval]; simp
  have hne_pn : boundaryPrev D k ≠ D.boundary.next k := (ftc_next_ne_prev_gen D k).symm
  exact ⟨fun h => ftc_face_across_oo_chord D S h hfB_ne.symm hne_pn h1a h1n ha hn hno1 hno2,
         fun h => ftc_face_across_oo_chord D S h hfB_ne hne_pn ha hn h1a h1n hno1 hno2⟩

private lemma ftc_ear_no_consec (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    D.boundary.next (boundaryPrev D k) ≠ D.boundary.next k ∧
    D.boundary.next (D.boundary.next k) ≠ boundaryPrev D k := by
  have hB7 := seven_le_boundary D
  refine ⟨by rw [boundaryNext_prev]; exact (ftc_next_ne_self_gen D k).symm, fun h => ?_⟩
  have hst : ownerStep D 3 (boundaryPrev D k) = boundaryPrev D k := by
    change D.boundary.next (D.boundary.next (D.boundary.next (boundaryPrev D k))) = boundaryPrev D k
    rw [boundaryNext_prev, h]
  rw [ownerStep_eq_boundaryShift] at hst
  have := (boundaryShift_eq_iff D (boundaryPrev D k) (by omega) (by omega)).mp
    ((boundaryShift_zero D _).trans hst.symm)
  omega

private lemma ftc_ear_disjoint_dp (D : RadialStrictVoronoiCover 30 radius)
    (ear : FtcEarCap D) (dp : FtcDpCap D)
    (hnot : boundaryEdgeFace D ear.kEar ∉ dp.faces) :
    Disjoint ear.arc dp.arc ∧ Disjoint ear.faces dp.faces := by
  have hfd : Disjoint ear.faces dp.faces := by
    rw [ear.hFaces_eq]; exact Finset.disjoint_singleton_left.mpr hnot
  have had : Disjoint ear.arc dp.arc := Finset.disjoint_left.mpr fun j hjE hjD => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (dp.hArc_eq ▸ hjD)
    exact hnot (ear.hFaces_bEF _ hjE ▸ dp.hArc_in t)
  exact ⟨had, hfd⟩

private lemma ftc_ear_disjoint_leaf (D : RadialStrictVoronoiCover 30 radius)
    (ear : FtcEarCap D) (lf : FtcLeafCap D)
    (hnot : lf.fused = false ∨ lf.kEarOpt ≠ some ear.kEar) :
    Disjoint ear.arc lf.arc ∧ Disjoint ear.faces lf.faces := by
  have hfn : boundaryEdgeFace D ear.kEar ∉ lf.faces := fun hmem => by
    rcases lf.hFace_has_x_or_ear _ hmem with hxIn | ⟨hf, kE, hkE, hopt, heq⟩
    · have hval := rawOOOEars_face_val D ear.hEar.1
      rw [hval] at hxIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hxIn
      rcases hxIn with h | h | h <;>
        exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (h ▸ D.boundary.owner_boundary _) (Finset.mem_filter.mp lf.hx).1
    · rcases hnot with hnf | hoptNe
      · rw [hnf] at hf; cases hf
      · have hkeq : kE = ear.kEar := by
          by_contra hne
          exact (ftc_ear_distinct_faces D (Finset.mem_filter.mp hkE).2 ear.hEar hne).1 heq.symm
        exact hoptNe (hkeq ▸ hopt)
  have hfd : Disjoint ear.faces lf.faces := by
    rw [ear.hFaces_eq]; exact Finset.disjoint_singleton_left.mpr hfn
  have had : Disjoint ear.arc lf.arc := Finset.disjoint_left.mpr fun j hjE hjL =>
    hfn (ear.hFaces_bEF _ hjE ▸ ftc_leaf_arc_in D lf hjL)
  exact ⟨had, hfd⟩

private lemma ftc_ear_backFace_not_in_leaf (D : RadialStrictVoronoiCover 30 radius)
    (ear : FtcEarCap D) (lf : FtcLeafCap D) (hnf : lf.fused = false)
    {fB : D.Face} (hfB_ne : fB ≠ boundaryEdgeFace D ear.kEar)
    (ha : D.boundary.owner (boundaryPrev D ear.kEar) ∈ fB.val)
    (hn : D.boundary.owner (D.boundary.next ear.kEar) ∈ fB.val) :
    fB ∉ lf.faces := by
  have hnc := ftc_ear_no_consec D ear.kEar
  have hiff := ftc_ear_backFace_other D ear.hEar fB hfB_ne ha hn lf.faces
    (ftc_oo_chord_not_in_leaf_dir D lf hnc.1) (ftc_oo_chord_not_in_leaf_dir D lf hnc.2)
  intro hfBL
  have hfEL := hiff.mpr hfBL
  have hdisj := (ftc_ear_disjoint_leaf D ear lf (Or.inl hnf)).2
  exact Finset.disjoint_left.mp hdisj (by rw [ear.hFaces_eq]; simp) hfEL

private lemma ftc_leaf_x_not_dp_verts (D : RadialStrictVoronoiCover 30 radius)
    (lf : FtcLeafCap D) (dp : FtcDpCap D) (hnotE : lf.x ∉ dp.dpEdge) :
    lf.x ∉ ({dp.u, dp.v, dp.s₁, dp.s₂} : Finset (Fin D.m)) := by
  have ⟨_, _, huniq⟩ := ftc_leaf_has_parent D lf
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hdu : VoronoiAdjacent D.center dp.u dp.v := by
    have he : (dp.v, dp.u) ∈ directedBoundaryOf D dp.faces := by
      rw [dp.hDir_eq]; exact Finset.mem_union_right _ (by simp)
    exact (directedBoundaryOf_adjacent D he).symm
  rcases hmem with h | h | h | h
  · obtain ⟨_, z, hzD, hzA⟩ := Finset.mem_filter.mp dp.hu_ds
    have hv_eq := huniq dp.v (ShellSites_subset_interior D (Finset.mem_filter.mp dp.hv_ds).1) (h ▸ hdu)
    have hz_eq := huniq z (DeepSites_subset_interior D hzD) (h ▸ hzA)
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp dp.hv_ds).1 ((hv_eq.trans hz_eq.symm) ▸ hzD)
  · obtain ⟨_, z, hzD, hzA⟩ := Finset.mem_filter.mp dp.hv_ds
    have hu_eq := huniq dp.u (ShellSites_subset_interior D (Finset.mem_filter.mp dp.hu_ds).1) (h ▸ hdu.symm)
    have hz_eq := huniq z (DeepSites_subset_interior D hzD) (h ▸ hzA)
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp dp.hu_ds).1 ((hu_eq.trans hz_eq.symm) ▸ hzD)
  · exact hnotE (by rw [dp.hEdge_eq, h]; simp)
  · exact hnotE (by rw [dp.hEdge_eq, h]; simp)

private lemma ftc_leaf_disjoint_dp (D : RadialStrictVoronoiCover 30 radius)
    (lf : FtcLeafCap D) (dp : FtcDpCap D) (hnotE : lf.x ∉ dp.dpEdge) :
    Disjoint lf.arc dp.arc ∧ Disjoint lf.faces dp.faces := by
  have hx_not_dp : ∀ f ∈ dp.faces, lf.x ∉ f.val := fun f hf hx => by
    have hsub := dp.hFaces_sub f hf hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hsub
    rcases hsub with ⟨t, ht⟩ | hmem
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
        (ht ▸ D.boundary.owner_boundary _) (Finset.mem_filter.mp lf.hx).1
    · exact ftc_leaf_x_not_dp_verts D lf dp hnotE (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto)
  have hfd : Disjoint lf.faces dp.faces := Finset.disjoint_left.mpr fun f hfL hfD => by
    rcases lf.hFace_has_x_or_ear f hfL with hx | ⟨_, kE, hkE, _, rfl⟩
    · exact hx_not_dp f hfD hx
    · have hkEs := (Finset.mem_filter.mp hkE).2
      obtain ⟨g, hgne, hga, hgn⟩ := exists_raw_ear_backFace D hkEs.1
      have hnc := ftc_ear_no_consec D kE
      have hgD : g ∈ dp.faces :=
        (ftc_ear_backFace_other D hkEs g hgne hga hgn dp.faces
          (ftc_oo_chord_not_in_dp_dir D dp hnc.1) (ftc_oo_chord_not_in_dp_dir D dp hnc.2)).mp hfD
      have hgL : g ∈ lf.faces :=
        (ftc_ear_backFace_other D hkEs g hgne hga hgn lf.faces
          (ftc_oo_chord_not_in_leaf_dir D lf hnc.1) (ftc_oo_chord_not_in_leaf_dir D lf hnc.2)).mp hfL
      rcases lf.hFace_has_x_or_ear g hgL with hxg | ⟨_, kE', hkE', _, hgEq⟩
      · exact hx_not_dp g hgD hxg
      · have hkeq : kE' = kE := by
          by_contra hne
          -- `g` shares `O_{kE-1}, O_{kE+1}` with `bEF kE` and equals `bEF kE'`, impossible for distinct single ears
          have h1 : D.boundary.owner (boundaryPrev D kE) ∈ (boundaryEdgeFace D kE').val := hgEq ▸ hga
          have h2 : D.boundary.owner (D.boundary.next kE) ∈ (boundaryEdgeFace D kE').val := hgEq ▸ hgn
          rw [rawOOOEars_face_val D (Finset.mem_filter.mp hkE').2.1] at h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have hB7 := seven_le_boundary D
          have hno2 := ftc_next_ne_prev_gen D
          have hno3 := (ftc_ear_no_consec D kE').2
          have hno3' := (ftc_ear_no_consec D kE).2
          have hp1 : boundaryPrev D kE = boundaryPrev D kE' ∨ boundaryPrev D kE = kE' ∨
              boundaryPrev D kE = D.boundary.next kE' := by
            rcases h1 with h | h | h
            · exact Or.inl (D.owner_injective h)
            · exact Or.inr (Or.inl (D.owner_injective h))
            · exact Or.inr (Or.inr (D.owner_injective h))
          have hn1 : D.boundary.next kE = boundaryPrev D kE' ∨ D.boundary.next kE = kE' ∨
              D.boundary.next kE = D.boundary.next kE' := by
            rcases h2 with h | h | h
            · exact Or.inl (D.owner_injective h)
            · exact Or.inr (Or.inl (D.owner_injective h))
            · exact Or.inr (Or.inr (D.owner_injective h))
          rcases hp1 with hp | hp | hp
          · have : kE = kE' := by
              have := congrArg D.boundary.next hp; simpa [boundaryNext_prev] using this
            exact hne this.symm
          · rcases hn1 with hn | hn | hn
            · exact hno3 (by
                have hk_eq : kE = D.boundary.next kE' := by
                  have := congrArg D.boundary.next hp; simpa [boundaryNext_prev] using this
                exact (hk_eq ▸ hn))
            · exact ftc_next_ne_prev_gen D kE (by rw [hn, ← hp])
            · exact ftc_next_ne_self_gen D kE (by
                have h2s : D.boundary.next (boundaryPrev D kE) = kE := boundaryNext_prev D kE
                have hst : ownerStep D 1 kE = kE := by
                  have h1' : kE = D.boundary.next kE' := by rw [← h2s, hp]
                  have h2' : D.boundary.next kE = D.boundary.next kE' := hn
                  exact (h2'.trans h1'.symm)
                rw [ownerStep_eq_boundaryShift] at hst
                have := (boundaryShift_eq_iff D kE (by omega) (by omega)).mp ((boundaryShift_zero D kE).trans hst.symm); omega)
          · rcases hn1 with hn | hn | hn
            · have h2s : kE = D.boundary.next (D.boundary.next kE') := by
                rw [← boundaryNext_prev D kE, hp]
              have hst : ownerStep D 4 (boundaryPrev D kE') = boundaryPrev D kE' := by
                change D.boundary.next (D.boundary.next (D.boundary.next (D.boundary.next (boundaryPrev D kE')))) = boundaryPrev D kE'
                rw [boundaryNext_prev, ← h2s, hn]
              rw [ownerStep_eq_boundaryShift] at hst
              have := (boundaryShift_eq_iff D (boundaryPrev D kE') (by omega) (by omega)).mp ((boundaryShift_zero D _).trans hst.symm); omega
            · have h2s : kE = D.boundary.next (D.boundary.next kE') := by
                rw [← boundaryNext_prev D kE, hp]
              have hst : ownerStep D 3 kE' = kE' := by
                change D.boundary.next (D.boundary.next (D.boundary.next kE')) = kE'
                rw [← h2s, hn]
              rw [ownerStep_eq_boundaryShift] at hst
              have := (boundaryShift_eq_iff D kE' (by omega) (by omega)).mp ((boundaryShift_zero D kE').trans hst.symm); omega
            · exact ftc_next_ne_prev_gen D kE (by rw [hn, ← hp])
        exact hgne (hkeq ▸ hgEq)
  have had : Disjoint lf.arc dp.arc := Finset.disjoint_left.mpr fun j hjL hjD => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (dp.hArc_eq ▸ hjD)
    exact Finset.disjoint_left.mp hfd (ftc_leaf_arc_in D lf hjL) (dp.hArc_in t)
  exact ⟨had, hfd⟩

private lemma ftc_leaf_disjoint_leaf (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (lf1 lf2 : FtcLeafCap D) (hne : lf1.x ≠ lf2.x) :
    Disjoint lf1.arc lf2.arc ∧ Disjoint lf1.faces lf2.faces := by
  have ⟨hp1I, h1p, hu1⟩ := ftc_leaf_has_parent D lf1
  have ⟨hp2I, h2p, hu2⟩ := ftc_leaf_has_parent D lf2
  have hp1_ne : lf1.p ≠ lf2.x := fun hEq => by
    have h21 : lf1.x = lf2.p := hu2 lf1.x (ShellSites_subset_interior D (Finset.mem_filter.mp lf1.hx).1) (hEq ▸ h1p.symm)
    exact ftc_no_isolated_pair_of_no_deep D hT (Finset.mem_filter.mp lf1.hx).1 (Finset.mem_filter.mp lf2.hx).1
      (fun w hwI hwA => by rw [hu1 w hwI hwA, hEq])
      (fun w hwI hwA => by rw [hu2 w hwI hwA, ← h21])
  have hp2_ne : lf2.p ≠ lf1.x := fun hEq => by
    have h12 : lf2.x = lf1.p := hu1 lf2.x (ShellSites_subset_interior D (Finset.mem_filter.mp lf2.hx).1) (hEq ▸ h2p.symm)
    exact hp1_ne h12.symm
  have hno_both : ∀ f : D.Face, lf1.x ∈ f.val → lf2.x ∈ f.val → False := fun f h1 h2 =>
    hp1_ne (hu1 lf2.x (ShellSites_subset_interior D (Finset.mem_filter.mp lf2.hx).1) (adjacent_of_face D f hne h1 h2)).symm
  have hfd : Disjoint lf1.faces lf2.faces := Finset.disjoint_left.mpr fun f hf1 hf2 => by
    rcases lf1.hFace_has_x_or_ear f hf1 with hx1 | ⟨_, kE1, hkE1, _, rfl⟩
    · rcases lf2.hFace_has_x_or_ear f hf2 with hx2 | ⟨_, kE2, hkE2, _, hEq⟩
      · exact hno_both f hx1 hx2
      · rw [hEq, rawOOOEars_face_val D (Finset.mem_filter.mp hkE2).2.1] at hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with h | h | h <;>
          exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (h ▸ D.boundary.owner_boundary _) (Finset.mem_filter.mp lf1.hx).1
    · rcases lf2.hFace_has_x_or_ear _ hf2 with hx2 | ⟨_, kE2, hkE2, _, hEq⟩
      · rw [rawOOOEars_face_val D (Finset.mem_filter.mp hkE1).2.1] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with h | h | h <;>
          exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (h ▸ D.boundary.owner_boundary _) (Finset.mem_filter.mp lf2.hx).1
      · have hk1 := (Finset.mem_filter.mp hkE1).2
        have hk2 := (Finset.mem_filter.mp hkE2).2
        have hkeq : kE1 = kE2 := by
          by_contra hneK
          exact (ftc_ear_distinct_faces D hk1 hk2 hneK).1 hEq
        obtain ⟨g, hgne, hga, hgn⟩ := exists_raw_ear_backFace D hk1.1
        have hnc := ftc_ear_no_consec D kE1
        have hg1 : g ∈ lf1.faces :=
          (ftc_ear_backFace_other D hk1 g hgne hga hgn lf1.faces
            (ftc_oo_chord_not_in_leaf_dir D lf1 hnc.1) (ftc_oo_chord_not_in_leaf_dir D lf1 hnc.2)).mp hf1
        have hg2 : g ∈ lf2.faces :=
          (ftc_ear_backFace_other D hk1 g hgne hga hgn lf2.faces
            (ftc_oo_chord_not_in_leaf_dir D lf2 hnc.1) (ftc_oo_chord_not_in_leaf_dir D lf2 hnc.2)).mp hf2
        have hg_x : ∀ (lf : FtcLeafCap D) (kE : Fin D.B), g ∈ lf.faces →
            (∀ f ∈ lf.faces, lf.x ∈ f.val ∨ (lf.fused = true ∧ ∃ k' ∈ singleEarIndices D, lf.kEarOpt = some k' ∧ f = boundaryEdgeFace D k')) →
            (lf.kEarOpt = some kE1 → lf.x ∈ g.val) := fun lf _ hgL hcase hopt => by
          rcases hcase g hgL with hxg | ⟨_, k', hk', hopt', hgEq⟩
          · exact hxg
          · have : k' = kE1 := Option.some.inj (hopt'.symm.trans hopt)
            exact (hgne (this ▸ hgEq)).elim
        have h1x := hg_x lf1 kE1 hg1 lf1.hFace_has_x_or_ear ‹_›
        have h2x := hg_x lf2 kE2 hg2 lf2.hFace_has_x_or_ear (by rwa [← hkeq] at ‹lf2.kEarOpt = some kE2›)
        exact hno_both g h1x h2x
  have had : Disjoint lf1.arc lf2.arc := Finset.disjoint_left.mpr fun j hj1 hj2 =>
    Finset.disjoint_left.mp hfd (ftc_leaf_arc_in D lf1 hj1) (ftc_leaf_arc_in D lf2 hj2)
  exact ⟨had, hfd⟩

private lemma ftc_ear_out_not (D : RadialStrictVoronoiCover 30 radius) (ear : FtcEarCap D)
    {j : Fin D.B} (hj : j ∉ ear.arc) : boundaryEdgeFace D j ∉ ear.faces := by
  intro hf
  rw [ear.hFaces_eq, Finset.mem_singleton] at hf
  rcases ftc_ear_bEF_eq_imp D ear.hEar hf with rfl | rfl <;>
    exact hj (by rw [ear.hArc_eq]; simp)

private lemma ftc_ear_disjoint_ear (D : RadialStrictVoronoiCover 30 radius)
    (e1 e2 : FtcEarCap D) (hne : e1.kEar ≠ e2.kEar) :
    Disjoint e1.arc e2.arc ∧ Disjoint e1.faces e2.faces := by
  obtain ⟨hfne, hdisj⟩ := ftc_ear_distinct_faces D e1.hEar e2.hEar hne
  exact ⟨by rw [e1.hArc_eq, e2.hArc_eq]; exact hdisj,
         by rw [e1.hFaces_eq, e2.hFaces_eq]; exact Finset.disjoint_singleton.mpr hfne⟩

private structure FtcQuadCapEx (D : RadialStrictVoronoiCover 30 radius) where
  base : FtcQuadCap D
  qF1 : D.Face
  qF2 : D.Face
  hFaces_eq : base.faces = {qF1, qF2}
  hArc_in : ∀ j ∈ base.arc, boundaryEdgeFace D j ∈ base.faces
  hOut_not : ∀ j : Fin D.B, j ∉ base.arc → boundaryEdgeFace D j ∉ base.faces
  hChord : ∃ i j : Fin D.B, i ≠ j ∧ D.boundary.next i ≠ j ∧ D.boundary.next j ≠ i ∧
    D.boundary.owner i ∈ qF1.val ∧ D.boundary.owner j ∈ qF1.val ∧
    D.boundary.owner i ∈ qF2.val ∧ D.boundary.owner j ∈ qF2.val
  hOoo_eq : oooBoundaryEdges D = base.arc

private lemma ftc_dir_two_tri (D : RadialStrictVoronoiCover 30 radius)
    (g1 g2 : D.Face) (a b c d : Fin D.m)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : directedEdges (positiveTriangle g1) = {(a, b), (b, c), (c, a)})
    (h2 : directedEdges (positiveTriangle g2) = {(c, d), (d, a), (a, c)}) :
    directedBoundaryOf D {g1, g2} = {(a, b), (b, c), (c, d), (d, a)} := by
  ext ⟨x, y⟩
  simp only [directedBoundaryOf, DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges,
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges,
    Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.swap_prod_mk]
  have hno_all : ∀ (u v : Fin D.m),
      (u, v) = (a, b) ∨ (u, v) = (b, c) ∨ (u, v) = (c, d) ∨ (u, v) = (d, a) →
      ¬ ∃ f, (f = g1 ∨ f = g2) ∧ (v, u) ∈ directedEdges (positiveTriangle f) := by
    intro u v huv ⟨f, hf, hrev⟩
    rcases hf with rfl | rfl <;> [rw [h1] at hrev; rw [h2] at hrev] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrev huv <;>
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hrev with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      first | exact hab e1 | exact hab e1.symm | exact hab e2.symm |
        exact hac e1 | exact hac e1.symm | exact hac e2 | exact hac e2.symm |
        exact had e1 | exact had e1.symm | exact had e2 |
        exact hbc e1 | exact hbc e1.symm |
        exact hbd e1 | exact hbd e1.symm | exact hbd e2 | exact hbd e2.symm |
        exact hcd e1.symm | exact hcd e2.symm
  constructor
  · rintro ⟨⟨f, rfl | rfl, hfxy⟩, hno⟩
    · rw [h1] at hfxy; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hfxy
      rcases hfxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · exact (hno ⟨g2, Or.inr rfl, by rw [h2]; simp⟩).elim
    · rw [h2] at hfxy; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hfxy
      rcases hfxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · exact (hno ⟨g1, Or.inl rfl, by rw [h1]; simp⟩).elim
  · rintro (hxy | hxy | hxy | hxy) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    · exact ⟨⟨g1, Or.inl rfl, by rw [h1]; simp⟩, hno_all _ _ (Or.inl rfl)⟩
    · exact ⟨⟨g1, Or.inl rfl, by rw [h1]; simp⟩, hno_all _ _ (Or.inr (Or.inl rfl))⟩
    · exact ⟨⟨g2, Or.inr rfl, by rw [h2]; simp⟩, hno_all _ _ (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨⟨g2, Or.inr rfl, by rw [h2]; simp⟩, hno_all _ _ (Or.inr (Or.inr (Or.inr rfl)))⟩

private lemma ftc_b18_quad_ooo_eq (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (hq : 1 ≤ quadCapCount D) :
    ∃ (qStart : Fin D.B) (qF1 qF2 : D.Face),
      qF1 ≠ qF2 ∧
      oooBoundaryEdges D = (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qStart) ∧
      (∀ t : Fin 3, boundaryEdgeFace D (ownerStep D t.val qStart) ∈ ({qF1, qF2} : Finset D.Face)) ∧
      qF1.val ⊆ BoundarySites D ∧ qF2.val ⊆ BoundarySites D ∧
      directedBoundaryOf D {qF1, qF2} =
        ((Finset.univ : Finset (Fin 3)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val qStart),
           D.boundary.owner (D.boundary.next (ownerStep D t.val qStart))))) ∪
        {(D.boundary.owner (ownerStep D 3 qStart), D.boundary.owner qStart)} ∧
      (∀ j : Fin D.B, j ∉ (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qStart) →
        boundaryEdgeFace D j ∉ ({qF1, qF2} : Finset D.Face)) ∧
      (∃ i j : Fin D.B, i ≠ j ∧ D.boundary.next i ≠ j ∧ D.boundary.next j ≠ i ∧
        D.boundary.owner i ∈ qF1.val ∧ D.boundary.owner j ∈ qF1.val ∧
        D.boundary.owner i ∈ qF2.val ∧ D.boundary.owner j ∈ qF2.val) ∧
      ((qF1.val = {D.boundary.owner qStart, D.boundary.owner (ownerStep D 1 qStart), D.boundary.owner (ownerStep D 2 qStart)} ∧
        qF2.val = {D.boundary.owner qStart, D.boundary.owner (ownerStep D 2 qStart), D.boundary.owner (ownerStep D 3 qStart)}) ∨
       (qF1.val = {D.boundary.owner qStart, D.boundary.owner (ownerStep D 1 qStart), D.boundary.owner (ownerStep D 3 qStart)} ∧
        qF2.val = {D.boundary.owner (ownerStep D 1 qStart), D.boundary.owner (ownerStep D 2 qStart), D.boundary.owner (ownerStep D 3 qStart)})) ∧
      VoronoiAdjacent D.center (D.boundary.owner qStart) (D.boundary.owner (ownerStep D 3 qStart)) := by
  have hB7 := seven_le_boundary D
  obtain ⟨kQ, hkQ⟩ := Finset.card_pos.mp (show 0 < (quadCapIndices D).card from hq)
  have hqK : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isQuadCap D kQ := (Finset.mem_filter.mp hkQ).2
  obtain ⟨nCut, kSum, dec, hAllOOO, hExcArc, _, hBackCard, _⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.canonical_ooo_cap_decomposition D hT
  have hnc1 : 1 ≤ nCut := by
    by_contra h0; push Not at h0
    have hn0 : nCut = 0 := by omega
    subst hn0
    have hemp : oooBoundaryEdges D = ∅ := by rw [← hAllOOO]; simp
    have hle := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ear_cap_edges_le_ooo D
    rw [hemp, Finset.card_empty] at hle; omega
  have hnot_eq : ∀ (hEq : nCut = kSum), False := fun hEq => by
    subst hEq
    have hcap1 : ∀ i : Fin nCut, dec.capFaces i = 1 := fun i => by
      by_contra hne
      have hge2 : 2 ≤ dec.capFaces i := by have := dec.capFaces_pos i; omega
      have hsum : nCut + 1 ≤ ∑ j : Fin nCut, dec.capFaces j := by
        have h1 : ∑ j ∈ Finset.univ.erase i, (1 : ℕ) ≤ ∑ j ∈ Finset.univ.erase i, dec.capFaces j :=
          Finset.sum_le_sum fun j _ => dec.capFaces_pos j
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one] at h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have := i.isLt; omega
      rw [dec.capFaces_sum] at hsum; omega
    have hst0 : ∀ x : Fin D.B, ownerStep D 0 x = x := fun _ => rfl
    have hst1 : ∀ x : Fin D.B, ownerStep D 1 x = D.boundary.next x := fun _ => rfl
    have hst_succ : ∀ (r : ℕ) (x : Fin D.B), ownerStep D (r + 1) x = D.boundary.next (ownerStep D r x) :=
      fun r x => Function.iterate_succ_apply' D.boundary.next r x
    have hb_eq_of_idx : ∀ i : Fin nCut,
        boundaryEdgeFace D (dec.startIdx i) = boundaryEdgeFace D (D.boundary.next (dec.startIdx i)) := fun i => by
      have h0 : boundaryEdgeFace D (dec.startIdx i) ∈ dec.excisedFaces i := by
        simpa [hst0] using hExcArc i ⟨0, by rw [hcap1 i]; decide⟩
      have h1 : boundaryEdgeFace D (D.boundary.next (dec.startIdx i)) ∈ dec.excisedFaces i := by
        simpa [hst1] using hExcArc i ⟨1, by rw [hcap1 i]; decide⟩
      exact Finset.card_le_one.mp (by rw [dec.excisedFaces_card i, hcap1 i]) _ h0 _ h1
    have harc2 : ∀ i : Fin nCut, dec.arcEdges i = {dec.startIdx i, D.boundary.next (dec.startIdx i)} := fun i => by
      rw [dec.arcEdges_eq i, hcap1 i]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨t, ht⟩ => by
          rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
          · left; rw [← ht, h, hst0]
          · right; rw [← ht, h, hst1],
        fun h => by
          rcases h with rfl | rfl
          · exact ⟨⟨0, by decide⟩, hst0 _⟩
          · exact ⟨⟨1, by decide⟩, hst1 _⟩⟩
    have hfval : ∀ i : Fin nCut, (boundaryEdgeFace D (dec.startIdx i)).val =
        {D.boundary.owner (dec.startIdx i), D.boundary.owner (ownerStep D 1 (dec.startIdx i)),
         D.boundary.owner (ownerStep D 2 (dec.startIdx i))} := fun i => by
      have hEqF := hb_eq_of_idx i
      have hraw : isRawOOOEars D (D.boundary.next (dec.startIdx i)) := by
        change boundaryEdgeFace D (boundaryPrev D (D.boundary.next (dec.startIdx i))) = _
        rw [boundaryPrev_next]; exact hEqF
      have hv := rawOOOEars_face_val D hraw
      rw [boundaryPrev_next] at hv; rw [hEqF, hv]; rfl
    have howner_ne : ∀ (a : Fin D.B) (p q : ℕ), p < 6 → q < 6 → p ≠ q →
        D.boundary.owner (ownerStep D p a) ≠ D.boundary.owner (ownerStep D q a) := fun a p q hp hq hne h => by
      have := D.owner_injective h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at this
      exact hne ((boundaryShift_eq_iff D a (by omega) (by omega)).mp this)
    have hmem_ooo : ∀ j : Fin D.B, j ∈ oooBoundaryEdges D →
        ∃ i : Fin nCut, j ∈ dec.arcEdges i := fun j hj => by
      rw [← hAllOOO] at hj; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj; exact ⟨i, hi⟩
    have hno_in_bEF : ∀ j : Fin D.B,
        (boundaryEdgeFace D j).val ⊆ BoundarySites D → j ∈ oooBoundaryEdges D := fun j hsub =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (boundaryEdgeApex_spec D j).1⟩
    have hstep_ne : ∀ (a : Fin D.B) (p q : ℕ), p < 6 → q < 6 → p ≠ q →
        ownerStep D p a ≠ ownerStep D q a := fun a p q hp hq hne h =>
      howner_ne a p q hp hq hne (congrArg D.boundary.owner h)
    rcases hqK with hFwd | hBwd
    · set p := boundaryPrev D kQ
      have hp1 : ownerStep D 1 p = kQ := boundaryNext_prev D kQ
      have hp2 : ownerStep D 2 p = D.boundary.next kQ := by rw [hst_succ 1 p, hp1]
      have hkQ_val : (boundaryEdgeFace D kQ).val =
          {D.boundary.owner p, D.boundary.owner (ownerStep D 1 p), D.boundary.owner (ownerStep D 2 p)} := by
        rw [hp1, hp2]; exact rawOOOEars_face_val D hFwd.1
      have hkQ_sub : (boundaryEdgeFace D kQ).val ⊆ BoundarySites D := by
        rw [hkQ_val]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      have hnk_sub : (boundaryEdgeFace D (ownerStep D 2 p)).val ⊆ BoundarySites D := by
        have hv : (boundaryEdgeFace D (ownerStep D 2 p)).val =
            {D.boundary.owner p, D.boundary.owner (ownerStep D 2 p), D.boundary.owner (ownerStep D 3 p)} := by
          apply (Finset.eq_of_subset_of_card_le _ (by
            rw [(boundaryEdgeFace D (ownerStep D 2 p)).card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · exact fun h => howner_ne p 2 3 (by decide) (by decide) (by decide) (Finset.mem_singleton.mp h)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨howner_ne p 0 2 (by decide) (by decide) (by decide),
                     howner_ne p 0 3 (by decide) (by decide) (by decide)⟩)).symm
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · rw [hp2]; exact hFwd.2
          · exact boundaryEdgeFace_mem_left D _
          · rw [hst_succ 2 p]; exact boundaryEdgeFace_mem_right D _
        rw [hv]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      obtain ⟨i, hi⟩ := hmem_ooo kQ (hno_in_bEF kQ hkQ_sub)
      rw [harc2 i, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hs | hs
      · have h2in : D.boundary.owner (ownerStep D 3 p) ∈ (boundaryEdgeFace D kQ).val := by
          rw [show boundaryEdgeFace D kQ = boundaryEdgeFace D (dec.startIdx i) by rw [hs], hfval i, ← hs]
          have : ownerStep D 3 p = ownerStep D 2 kQ := by
            rw [← hp1]; exact (ownerStep_add D 1 2 p).symm
          rw [this]; simp
        rw [hkQ_val] at h2in; simp only [Finset.mem_insert, Finset.mem_singleton] at h2in
        rcases h2in with h | h | h
        · exact howner_ne p 3 0 (by decide) (by decide) (by decide) h
        · exact howner_ne p 3 1 (by decide) (by decide) (by decide) h
        · exact howner_ne p 3 2 (by decide) (by decide) (by decide) h
      · have hsq : dec.startIdx i = p := by
          have := congrArg (boundaryPrev D) hs; simpa [boundaryPrev_next] using this.symm
        obtain ⟨j, hj⟩ := hmem_ooo (ownerStep D 2 p) (hno_in_bEF _ hnk_sub)
        have hji : j ≠ i := fun hEq => by
          rw [hEq, harc2 i, hsq, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h
          · exact hstep_ne p 2 0 (by decide) (by decide) (by decide) h
          · exact hstep_ne p 2 1 (by decide) (by decide) (by decide) h
        rw [harc2 j, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hjs | hjs
        · have hprev_in : D.boundary.owner p ∈ (boundaryEdgeFace D (dec.startIdx j)).val := by
            rw [← hjs, hp2]; exact hFwd.2
          rw [hfval j, ← hjs] at hprev_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hprev_in
          have hadd : ∀ r, ownerStep D r (ownerStep D 2 p) = ownerStep D (2 + r) p := fun r => ownerStep_add D 2 r p
          rcases hprev_in with h | h | h
          · exact howner_ne p 0 2 (by decide) (by decide) (by decide) h
          · exact howner_ne p 0 3 (by decide) (by decide) (by decide) (by rwa [hadd 1] at h)
          · exact howner_ne p 0 4 (by decide) (by decide) (by decide) (by rwa [hadd 2] at h)
        · have hdisj := Finset.disjoint_left.mp (dec.arcEdges_disj hji)
          have hkq_j : kQ ∈ dec.arcEdges j := by
            rw [harc2 j, Finset.mem_insert, Finset.mem_singleton]; left
            have : D.boundary.next (dec.startIdx j) = D.boundary.next kQ := hjs.symm.trans hp2
            exact D.boundary.next_injective this |>.symm
          exact hdisj hkq_j (by rw [harc2 i, hsq, Finset.mem_insert, Finset.mem_singleton]; right; exact hp1.symm)
    · set qS0 := boundaryPrev D (boundaryPrev D kQ)
      have hq1 : ownerStep D 1 qS0 = boundaryPrev D kQ := boundaryNext_prev D (boundaryPrev D kQ)
      have hq2 : ownerStep D 2 qS0 = kQ := by rw [hst_succ 1 qS0, hq1, boundaryNext_prev]
      have hq3 : ownerStep D 3 qS0 = D.boundary.next kQ := by rw [hst_succ 2 qS0, hq2]
      have hkQ_val : (boundaryEdgeFace D kQ).val =
          {D.boundary.owner (ownerStep D 1 qS0), D.boundary.owner (ownerStep D 2 qS0), D.boundary.owner (ownerStep D 3 qS0)} := by
        rw [hq1, hq2, hq3]; exact rawOOOEars_face_val D hBwd.1
      have hqS_sub : (boundaryEdgeFace D qS0).val ⊆ BoundarySites D := by
        have hv : (boundaryEdgeFace D qS0).val =
            {D.boundary.owner qS0, D.boundary.owner (ownerStep D 1 qS0), D.boundary.owner (ownerStep D 3 qS0)} := by
          apply (Finset.eq_of_subset_of_card_le _ (by
            rw [(boundaryEdgeFace D qS0).card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · exact fun h => howner_ne qS0 1 3 (by decide) (by decide) (by decide) (Finset.mem_singleton.mp h)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨howner_ne qS0 0 1 (by decide) (by decide) (by decide),
                     howner_ne qS0 0 3 (by decide) (by decide) (by decide)⟩)).symm
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact boundaryEdgeFace_mem_left D qS0
          · rw [hq1, ← boundaryNext_prev D (boundaryPrev D kQ)]; exact boundaryEdgeFace_mem_right D qS0
          · rw [hq3]; exact hBwd.2
        rw [hv]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      have hp_sub : (boundaryEdgeFace D (ownerStep D 1 qS0)).val ⊆ BoundarySites D := by
        rw [hq1, hBwd.1, hkQ_val]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      obtain ⟨i, hi⟩ := hmem_ooo (ownerStep D 1 qS0) (hno_in_bEF _ hp_sub)
      rw [harc2 i, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hs | hs
      · obtain ⟨j, hj⟩ := hmem_ooo qS0 (hno_in_bEF qS0 hqS_sub)
        have hji : j ≠ i := fun hEq => by
          rw [hEq, harc2 i, ← hs, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h
          · exact hstep_ne qS0 0 1 (by decide) (by decide) (by decide) h
          · exact hstep_ne qS0 0 2 (by decide) (by decide) (by decide) (by change qS0 = _; rw [hst_succ 1 qS0]; exact h)
        rw [harc2 j, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hjs | hjs
        · have hdisj := Finset.disjoint_left.mp (dec.arcEdges_disj hji)
          have hp_j : ownerStep D 1 qS0 ∈ dec.arcEdges j := by
            rw [harc2 j, ← hjs, Finset.mem_insert, Finset.mem_singleton]; right; rfl
          exact hdisj hp_j (by rw [harc2 i, hs, Finset.mem_insert, Finset.mem_singleton]; left; rfl)
        · have hmem3 : D.boundary.owner (ownerStep D 3 qS0) ∈ (boundaryEdgeFace D (dec.startIdx j)).val := by
            rw [hb_eq_of_idx j, ← hjs, hq3]; exact hBwd.2
          rw [hfval j] at hmem3; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
          have h4 : ownerStep D 3 qS0 = ownerStep D 4 (dec.startIdx j) := by
            calc ownerStep D 3 qS0 = ownerStep D 3 (D.boundary.next (dec.startIdx j)) := by rw [hjs]
              _ = ownerStep D 3 (ownerStep D 1 (dec.startIdx j)) := rfl
              _ = ownerStep D 4 (dec.startIdx j) := ownerStep_add D 1 3 _
          rcases hmem3 with h | h | h
          · exact howner_ne (dec.startIdx j) 4 0 (by decide) (by decide) (by decide) (h4 ▸ h)
          · exact howner_ne (dec.startIdx j) 4 1 (by decide) (by decide) (by decide) (h4 ▸ h)
          · exact howner_ne (dec.startIdx j) 4 2 (by decide) (by decide) (by decide) (h4 ▸ h)
      · have hsq : dec.startIdx i = qS0 := D.boundary.next_injective hs.symm
        have h0_in : D.boundary.owner qS0 ∈ (boundaryEdgeFace D kQ).val := by
          rw [show boundaryEdgeFace D kQ = boundaryEdgeFace D (D.boundary.next (dec.startIdx i)) by
                rw [hsq, show D.boundary.next qS0 = boundaryPrev D kQ from hq1, hBwd.1],
              ← hb_eq_of_idx i, hsq]
          exact boundaryEdgeFace_mem_left D qS0
        rw [hkQ_val] at h0_in; simp only [Finset.mem_insert, Finset.mem_singleton] at h0_in
        rcases h0_in with h | h | h
        · exact howner_ne qS0 0 1 (by decide) (by decide) (by decide) h
        · exact howner_ne qS0 0 2 (by decide) (by decide) (by decide) h
        · exact howner_ne qS0 0 3 (by decide) (by decide) (by decide) h
  have hwl := DiskCovering.N30.Lower.Residual.Frontend.Realization.ooo_whitelist_on_cover D hT hm30 (by omega) hnc1 dec
  have ⟨hncEq, hksEq⟩ : nCut = 1 ∧ kSum = 2 := by
    simp only [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooWhitelist, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hwl
    rcases hwl with ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, h2⟩
    · omega
    · omega
    · omega
    · exact (hnot_eq rfl).elim
    · exact (hnot_eq rfl).elim
    · exact (hnot_eq rfl).elim
    · exact ⟨h1, h2⟩
  subst hncEq; subst hksEq
  have hcf0 : dec.capFaces ⟨0, by omega⟩ = 2 := by
    have := dec.capFaces_sum; simpa using this
  let qStart := dec.startIdx ⟨0, by omega⟩
  have hooo_eq : oooBoundaryEdges D =
      (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qStart) := by
    rw [← hAllOOO]
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi0
      rw [dec.arcEdges_eq] at hi
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨⟨t.val, by omega⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [dec.arcEdges_eq]
      exact Finset.mem_image.mpr ⟨⟨t.val, by omega⟩, Finset.mem_univ _, rfl⟩
  have hcard_ooo : (oooBoundaryEdges D).card = 3 := by
    rw [hooo_eq, Finset.card_image_of_injective _ (fun a b h => by
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
      exact Fin.ext ((boundaryShift_eq_iff D qStart (by omega) (by omega)).mp h))]
    simp
  have hstep_ne : ∀ i j : Fin D.B, (ownerStep D 1 i = j ∨ ownerStep D 2 i = j) →
      i ≠ j := fun i j h hEq => by
    subst hEq
    rcases h with h1 | h2
    · rw [ownerStep_eq_boundaryShift] at h1
      have := (boundaryShift_eq_iff D i (by omega) (by omega)).mp ((boundaryShift_zero D i).trans h1.symm); omega
    · rw [ownerStep_eq_boundaryShift] at h2
      have := (boundaryShift_eq_iff D i (by omega) (by omega)).mp ((boundaryShift_zero D i).trans h2.symm); omega
  have hpair_build : ∀ (qS : Fin D.B) (f1 f2 : D.Face),
      f1 ≠ f2 →
      f1.val = {D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 2 qS)} →
      f2.val = {D.boundary.owner qS, D.boundary.owner (ownerStep D 2 qS), D.boundary.owner (ownerStep D 3 qS)} →
      boundaryEdgeFace D qS = f1 → boundaryEdgeFace D (ownerStep D 1 qS) = f1 →
      boundaryEdgeFace D (ownerStep D 2 qS) = f2 →
      f1.val ⊆ BoundarySites D ∧ f2.val ⊆ BoundarySites D ∧
      (∀ t : Fin 3, boundaryEdgeFace D (ownerStep D t.val qS) ∈ ({f1, f2} : Finset D.Face)) ∧
      (∀ j : Fin D.B, j ∉ (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qS) →
        boundaryEdgeFace D j ∉ ({f1, f2} : Finset D.Face)) ∧
      directedBoundaryOf D {f1, f2} =
        ((Finset.univ : Finset (Fin 3)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val qS),
           D.boundary.owner (D.boundary.next (ownerStep D t.val qS))))) ∪
        {(D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS)} ∧
      VoronoiAdjacent D.center (D.boundary.owner qS) (D.boundary.owner (ownerStep D 3 qS)) := by
    intro qS f1 f2 hfne hf1v hf2v hb0 hb1 hb2
    have hB1 : f1.val ⊆ BoundarySites D := by
      rw [hf1v]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have hB2 : f2.val ⊆ BoundarySites D := by
      rw [hf2v]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have harc_in : ∀ t : Fin 3, boundaryEdgeFace D (ownerStep D t.val qS) ∈ ({f1, f2} : Finset D.Face) := fun t => by
      fin_cases t
      · simp [show ownerStep D 0 qS = qS from rfl, hb0]
      · simp [hb1]
      · simp [hb2]
    have hooo_qS : ∀ t : Fin 3, ownerStep D t.val qS ∈ oooBoundaryEdges D := fun t => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmem : boundaryEdgeFace D (ownerStep D t.val qS) ∈ ({f1, f2} : Finset D.Face) := harc_in t
      have hap := (boundaryEdgeApex_spec D (ownerStep D t.val qS)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h <;> rw [h] at hap
      · exact hB1 hap
      · exact hB2 hap
    have hinj3 : Function.Injective (fun t : Fin 3 => ownerStep D t.val qS) := fun a b h => by
      dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
      exact Fin.ext ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp h)
    have hooo_eq' : oooBoundaryEdges D = (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qS) := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro j hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj; exact hooo_qS t
      · rw [hcard_ooo, Finset.card_image_of_injective _ hinj3]; simp
    have hne_03 : D.boundary.owner qS ≠ D.boundary.owner (ownerStep D 3 qS) :=
      D.owner_injective.ne fun h => by
        rw [ownerStep_eq_boundaryShift] at h
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega
    have hadj03 : VoronoiAdjacent D.center (D.boundary.owner qS) (D.boundary.owner (ownerStep D 3 qS)) :=
      adjacent_of_face D f2 hne_03 (by rw [hf2v]; simp) (by rw [hf2v]; simp)
    have hout_not : ∀ j : Fin D.B, j ∉ (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qS) →
        boundaryEdgeFace D j ∉ ({f1, f2} : Finset D.Face) := fun j hj hmem => by
      have hsubO : (boundaryEdgeFace D j).val ⊆ BoundarySites D := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rw [h]
        · exact hB1
        · exact hB2
      exact hj (hooo_eq' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubO (boundaryEdgeApex_spec D j).1⟩)
    -- `directedBoundaryOf D {f1, f2}` equals the 3 outer edges + `(O_{qS+3}, O_{qS})`
    have hdir_eq : directedBoundaryOf D {f1, f2} =
        ((Finset.univ : Finset (Fin 3)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val qS),
           D.boundary.owner (D.boundary.next (ownerStep D t.val qS))))) ∪
        {(D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS)} := by
      have hsh : ∀ k : Fin 4, ∀ l : Fin 4, k ≠ l →
          ownerStep D k.val qS ≠ ownerStep D l.val qS := fun k l hkl h => by
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
        exact hkl (Fin.ext ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp h))
      have h01 := D.owner_injective.ne (hsh 0 1 (by decide))
      have h02 := D.owner_injective.ne (hsh 0 2 (by decide))
      have h03 := D.owner_injective.ne (hsh 0 3 (by decide))
      have h12 := D.owner_injective.ne (hsh 1 2 (by decide))
      have h23 := D.owner_injective.ne (hsh 2 3 (by decide))
      have ho01 : (D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS)) ∈ directedEdges (positiveTriangle f1) :=
        DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
          D.boundary D.normalizedCover D.rho_half qS f1 (by rw [hf1v]; simp)
          (by rw [hf1v]; change D.boundary.owner (ownerStep D 1 qS) ∈ _; simp)
      have ho23 : (D.boundary.owner (ownerStep D 2 qS), D.boundary.owner (ownerStep D 3 qS)) ∈ directedEdges (positiveTriangle f2) :=
        DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
          D.boundary D.normalizedCover D.rho_half (ownerStep D 2 qS) f2 (by rw [hf2v]; simp)
          (by rw [hf2v]; change D.boundary.owner (ownerStep D 3 qS) ∈ _; simp)
      have hd_f1 : directedEdges (positiveTriangle f1) =
          {(D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS)),
           (D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 2 qS)),
           (D.boundary.owner (ownerStep D 2 qS), D.boundary.owner qS)} :=
        ftc_pos_tri_dir D f1 _ _ _ hf1v ho01
      have hd_f2 : directedEdges (positiveTriangle f2) =
          {(D.boundary.owner (ownerStep D 2 qS), D.boundary.owner (ownerStep D 3 qS)),
           (D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS),
           (D.boundary.owner qS, D.boundary.owner (ownerStep D 2 qS))} :=
        ftc_pos_tri_dir D f2 _ _ _ (by rw [hf2v]; ext w; simp; tauto) ho23
      have h13 : D.boundary.owner (ownerStep D 1 qS) ≠ D.boundary.owner (ownerStep D 3 qS) := fun h => by
        have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp h'; omega
      have hdt := ftc_dir_two_tri D f1 f2 _ _ _ _ h01 h02 h03 h12 h13 h23 hd_f1 hd_f2
      rw [hdt]; ext ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; exact ⟨0, rfl, rfl⟩
        · left; exact ⟨1, rfl, rfl⟩
        · left; exact ⟨2, rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
      · rintro (⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · fin_cases t
          · left; exact ⟨rfl, rfl⟩
          · right; left; exact ⟨rfl, congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 qS).symm⟩
          · right; right; left; exact ⟨rfl, congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 qS).symm⟩
        · right; right; right; exact ⟨rfl, rfl⟩
    exact ⟨hB1, hB2, harc_in, hout_not, hdir_eq, hadj03⟩
  rcases hqK with hFwd | hBwd
  · set qS := boundaryPrev D kQ
    set f1 := boundaryEdgeFace D kQ
    set f2 := boundaryEdgeFace D (D.boundary.next kQ)
    have hf1v : f1.val = {D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 2 qS)} := by
      have := rawOOOEars_face_val D hFwd.1
      have h1 : ownerStep D 1 qS = kQ := boundaryNext_prev D kQ
      have h2 : ownerStep D 2 qS = D.boundary.next kQ := by
        change D.boundary.next (ownerStep D 1 qS) = _; rw [h1]
      rw [h1, h2]; exact this
    have hf2v : f2.val = {D.boundary.owner qS, D.boundary.owner (ownerStep D 2 qS), D.boundary.owner (ownerStep D 3 qS)} := by
      have h1 : ownerStep D 1 qS = kQ := boundaryNext_prev D kQ
      have h2 : ownerStep D 2 qS = D.boundary.next kQ := by
        change D.boundary.next (ownerStep D 1 qS) = _; rw [h1]
      have h3 : ownerStep D 3 qS = D.boundary.next (D.boundary.next kQ) := by
        change D.boundary.next (ownerStep D 2 qS) = _; rw [h2]
      apply (Finset.eq_of_subset_of_card_le _ (by
        rw [f2.card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact fun h => by
            have := D.owner_injective (Finset.mem_singleton.mp h)
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at this
            have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp this; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨D.owner_injective.ne (fun h => by
              rw [ownerStep_eq_boundaryShift] at h
              have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega),
            D.owner_injective.ne (fun h => by
              rw [ownerStep_eq_boundaryShift] at h
              have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega)⟩)).symm
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hFwd.2
      · rw [h2]; exact boundaryEdgeFace_mem_left D (D.boundary.next kQ)
      · rw [h3]; exact boundaryEdgeFace_mem_right D (D.boundary.next kQ)
    have hfne : f1 ≠ f2 := fun hEq => by
      have h3in : D.boundary.owner (ownerStep D 3 qS) ∈ f1.val := by rw [hEq, hf2v]; simp
      rw [hf1v] at h3in; simp only [Finset.mem_insert, Finset.mem_singleton] at h3in
      rcases h3in with h | h | h
      · have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp (h'.trans (boundaryShift_zero D qS).symm); omega
      · have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp h'; omega
      · have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp h'; omega
    have hb0 : boundaryEdgeFace D qS = f1 := hFwd.1
    have hb1 : boundaryEdgeFace D (ownerStep D 1 qS) = f1 := by
      rw [show ownerStep D 1 qS = kQ from boundaryNext_prev D kQ]
    have hb2 : boundaryEdgeFace D (ownerStep D 2 qS) = f2 := by
      rw [show ownerStep D 2 qS = D.boundary.next kQ by change D.boundary.next (D.boundary.next (boundaryPrev D kQ)) = _; rw [boundaryNext_prev]]
    obtain ⟨hB1, hB2, harc_in, hout_not, hdir, hadj03⟩ := hpair_build qS f1 f2 hfne hf1v hf2v hb0 hb1 hb2
    have hooo_qS : oooBoundaryEdges D = (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qS) := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro j hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hm := harc_in t; have hap := (boundaryEdgeApex_spec D (ownerStep D t.val qS)).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> rw [h] at hap
        · exact hB1 hap
        · exact hB2 hap
      · rw [hcard_ooo, Finset.card_image_of_injective _ (fun a b h => by
          rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
          exact Fin.ext ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp h))]; simp
    refine ⟨qS, f1, f2, hfne, hooo_qS, harc_in, hB1, hB2, hdir, hout_not,
      ⟨qS, ownerStep D 2 qS, hstep_ne _ _ (Or.inr rfl), fun h => by
          have : ownerStep D 1 qS = ownerStep D 2 qS := h
          rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at this
          have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp this; omega,
        fun h => by
          have : ownerStep D 3 qS = ownerStep D 0 qS := h
          rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at this
          have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp this; omega,
        by rw [hf1v]; simp, by rw [hf1v]; simp, by rw [hf2v]; simp, by rw [hf2v]; simp⟩,
      Or.inl ⟨hf1v, hf2v⟩, hadj03⟩
  · -- Backward quad cap: `qS = prev (prev kQ)`, `f1 = bEF qS`, `f2 = bEF kQ`
    set qS := boundaryPrev D (boundaryPrev D kQ)
    set f1 := boundaryEdgeFace D qS
    set f2 := boundaryEdgeFace D kQ
    have h1 : ownerStep D 1 qS = boundaryPrev D kQ := boundaryNext_prev D (boundaryPrev D kQ)
    have h2 : ownerStep D 2 qS = kQ := by
      change D.boundary.next (ownerStep D 1 qS) = _; rw [h1, boundaryNext_prev]
    have h3 : ownerStep D 3 qS = D.boundary.next kQ := by
      change D.boundary.next (ownerStep D 2 qS) = _; rw [h2]
    have hf2v : f2.val = {D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 2 qS), D.boundary.owner (ownerStep D 3 qS)} := by
      rw [h1, h2, h3]; exact rawOOOEars_face_val D hBwd.1
    have hf1v : f1.val = {D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 3 qS)} := by
      apply (Finset.eq_of_subset_of_card_le _ (by
        rw [f1.card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact fun h => by
            have := D.owner_injective (Finset.mem_singleton.mp h)
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at this
            have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp this; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨D.owner_injective.ne (fun h => by
              rw [ownerStep_eq_boundaryShift] at h
              have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega),
            D.owner_injective.ne (fun h => by
              rw [ownerStep_eq_boundaryShift] at h
              have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega)⟩)).symm
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact boundaryEdgeFace_mem_left D qS
      · exact boundaryEdgeFace_mem_right D qS
      · rw [h3]; exact hBwd.2
    have hfne : f1 ≠ f2 := fun hEq => by
      have h0in : D.boundary.owner qS ∈ f2.val := by rw [← hEq, hf1v]; simp
      rw [hf2v] at h0in; simp only [Finset.mem_insert, Finset.mem_singleton] at h0in
      rcases h0in with h | h | h
      · have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h'); omega
      · have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h'); omega
      · have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h'); omega
    have hB1 : f1.val ⊆ BoundarySites D := by
      rw [hf1v]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have hB2 : f2.val ⊆ BoundarySites D := by
      rw [hf2v]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have harc_in : ∀ t : Fin 3, boundaryEdgeFace D (ownerStep D t.val qS) ∈ ({f1, f2} : Finset D.Face) := fun t => by
      fin_cases t
      · simp [show ownerStep D 0 qS = qS from rfl, f1]
      · simp [h1, show boundaryEdgeFace D (boundaryPrev D kQ) = f2 from hBwd.1]
      · simp [h2, f2]
    have hinj3 : Function.Injective (fun t : Fin 3 => ownerStep D t.val qS) := fun a b h => by
      dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
      exact Fin.ext ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp h)
    have hooo_qS : oooBoundaryEdges D = (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qS) := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro j hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hm := harc_in t; have hap := (boundaryEdgeApex_spec D (ownerStep D t.val qS)).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> rw [h] at hap
        · exact hB1 hap
        · exact hB2 hap
      · rw [hcard_ooo, Finset.card_image_of_injective _ hinj3]; simp
    have hout_not : ∀ j : Fin D.B, j ∉ (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qS) →
        boundaryEdgeFace D j ∉ ({f1, f2} : Finset D.Face) := fun j hj hmem => by
      have hsubO : (boundaryEdgeFace D j).val ⊆ BoundarySites D := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rw [h]
        · exact hB1
        · exact hB2
      exact hj (hooo_qS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubO (boundaryEdgeApex_spec D j).1⟩)
    have hadj03 : VoronoiAdjacent D.center (D.boundary.owner qS) (D.boundary.owner (ownerStep D 3 qS)) :=
      adjacent_of_face D f1 (D.owner_injective.ne fun h => by
        rw [ownerStep_eq_boundaryShift] at h
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega)
        (by rw [hf1v]; simp) (by rw [hf1v]; simp)
    have hdir_bwd : directedBoundaryOf D {f1, f2} =
        ((Finset.univ : Finset (Fin 3)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val qS),
           D.boundary.owner (D.boundary.next (ownerStep D t.val qS))))) ∪
        {(D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS)} := by
      have hsh : ∀ k : Fin 4, ∀ l : Fin 4, k ≠ l →
          ownerStep D k.val qS ≠ ownerStep D l.val qS := fun k l hkl h => by
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
        exact hkl (Fin.ext ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp h))
      have h01 := D.owner_injective.ne (hsh 0 1 (by decide))
      have h03 := D.owner_injective.ne (hsh 0 3 (by decide))
      have h12 := D.owner_injective.ne (hsh 1 2 (by decide))
      have h13 := D.owner_injective.ne (hsh 1 3 (by decide))
      have h23 := D.owner_injective.ne (hsh 2 3 (by decide))
      have ho01 : (D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS)) ∈ directedEdges (positiveTriangle f1) :=
        DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
          D.boundary D.normalizedCover D.rho_half qS f1 (by rw [hf1v]; simp)
          (by rw [hf1v]; change D.boundary.owner (ownerStep D 1 qS) ∈ _; simp)
      have ho12 : (D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 2 qS)) ∈ directedEdges (positiveTriangle f2) :=
        DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
          D.boundary D.normalizedCover D.rho_half (ownerStep D 1 qS) f2 (by rw [hf2v]; simp)
          (by rw [hf2v]; change D.boundary.owner (ownerStep D 2 qS) ∈ _; simp)
      have hd_f1 : directedEdges (positiveTriangle f1) =
          {(D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS)),
           (D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 3 qS)),
           (D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS)} :=
        ftc_pos_tri_dir D f1 _ _ _ hf1v ho01
      have hd_f2 : directedEdges (positiveTriangle f2) =
          {(D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 2 qS)),
           (D.boundary.owner (ownerStep D 2 qS), D.boundary.owner (ownerStep D 3 qS)),
           (D.boundary.owner (ownerStep D 3 qS), D.boundary.owner (ownerStep D 1 qS))} :=
        ftc_pos_tri_dir D f2 _ _ _ hf2v ho12
      have hd_f1' : directedEdges (positiveTriangle f1) =
          {(D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS),
           (D.boundary.owner qS, D.boundary.owner (ownerStep D 1 qS)),
           (D.boundary.owner (ownerStep D 1 qS), D.boundary.owner (ownerStep D 3 qS))} := by
        rw [hd_f1]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have h02 : D.boundary.owner qS ≠ D.boundary.owner (ownerStep D 2 qS) := fun h => by
        have h' := D.owner_injective h; rw [ownerStep_eq_boundaryShift] at h'
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h'); omega
      have hdt := ftc_dir_two_tri D f2 f1 _ _ _ _ h12 h13 h01.symm h23 h02.symm h03.symm hd_f2 hd_f1'
      rw [Finset.pair_comm, hdt]; ext ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; exact ⟨1, rfl, rfl⟩
        · left; exact ⟨2, rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · left; exact ⟨0, rfl, rfl⟩
      · rintro (⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · fin_cases t
          · right; right; right; exact ⟨rfl, rfl⟩
          · left; exact ⟨rfl, congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 1 qS).symm⟩
          · right; left; exact ⟨rfl, congrArg D.boundary.owner (Function.iterate_succ_apply' D.boundary.next 2 qS).symm⟩
        · right; right; left; exact ⟨rfl, rfl⟩
    refine ⟨qS, f1, f2, hfne, hooo_qS, harc_in, hB1, hB2, hdir_bwd, hout_not,
      ⟨ownerStep D 1 qS, ownerStep D 3 qS, fun h => by
          rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
          have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp h; omega,
        fun h => by
          have : ownerStep D 2 qS = ownerStep D 3 qS := h
          rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at this
          have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp this; omega,
        fun h => by
          have : ownerStep D 4 qS = ownerStep D 1 qS := h
          rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at this
          have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp this; omega,
        by rw [hf1v]; simp, by rw [hf1v]; simp, by rw [hf2v]; simp, by rw [hf2v]; simp⟩,
      Or.inr ⟨hf1v, hf2v⟩, hadj03⟩

/-! ### Section 4B: Disjoint-Leaf / Disjoint-DP Core & `FtcCapItem` Runner -/

private structure FtcCapItem (D : RadialStrictVoronoiCover 30 radius) where
  ck : Nat
  m : Nat
  delta : Nat
  arc : Finset (Fin D.B)
  faces : Finset D.Face
  d : ℝ
  v : ℝ
  bonus : ℝ
  taxFaces : Finset D.Face
  taxOf : D.Face → ℝ
  hck : ck = 0 ∨ ck = 1 ∨ ck = 2 ∨ ck = 3 ∨ ck = 4
  hm1 : ck = 2 ∨ ck = 3 → 1 ≤ m
  harc_in : ∀ j ∈ arc, boundaryEdgeFace D j ∈ faces
  hOut_not : ∀ j : Fin D.B, j ∉ arc → boundaryEdgeFace D j ∉ faces
  htax_not_in : ∀ f ∈ taxFaces, f ∉ faces
  htax_ub : ∀ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2 + taxOf f ≤ A0
  htax_disj_bEF : ck ≠ 2 → ∀ f ∈ taxFaces, ∀ j : Fin D.B, boundaryEdgeFace D j ≠ f
  hd0 : 0 ≤ d
  hdom :
    (ck = 0 ∨ ck = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
    (ck = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4) ∧
    (ck = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9) ∧
    (ck = 4 → d ≤ (fusedMaxK : ℝ) / ocK)
  hsumA : ∑ j ∈ arc, scaledPolarGap D j = d
  hareaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 = v
  hpsi : ftcCapFn ck m d + bonus ≤ v + ∑ f ∈ taxFaces, taxOf f

private lemma ftc_cap_sum_v {D : RadialStrictVoronoiCover 30 radius} (xs : List (FtcCapItem D)) :
    (xs.map fun c => c.v).sum =
      (xs.map fun c => ∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2).sum -
      (xs.map fun c => ∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2).sum := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hv : c.v = (∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2) -
        (∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2) := by
      rw [← c.hareaEq, ← Finset.sum_div, ← Finset.sum_div, sub_div]
    linarith only [hv, ih]

private def ftcAllArc (D : RadialStrictVoronoiCover 30 radius) : List (FtcCapItem D) → Finset (Fin D.B)
  | [] => ∅
  | c :: cs => c.arc ∪ ftcAllArc D cs

private def ftcAllFaces (D : RadialStrictVoronoiCover 30 radius) : List (FtcCapItem D) → Finset D.Face
  | [] => ∅
  | c :: cs => c.faces ∪ ftcAllFaces D cs

private def ftcAllTax (D : RadialStrictVoronoiCover 30 radius) : List (FtcCapItem D) → Finset D.Face
  | [] => ∅
  | c :: cs => c.taxFaces ∪ ftcAllTax D cs

private lemma ftc_mem_allArc {D : RadialStrictVoronoiCover 30 radius} {xs : List (FtcCapItem D)} {j : Fin D.B} :
    j ∈ ftcAllArc D xs ↔ ∃ c ∈ xs, j ∈ c.arc := by
  induction xs with
  | nil => simp [ftcAllArc]
  | cons c cs ih => simp [ftcAllArc, ih]

private lemma ftc_mem_allFaces {D : RadialStrictVoronoiCover 30 radius} {xs : List (FtcCapItem D)} {f : D.Face} :
    f ∈ ftcAllFaces D xs ↔ ∃ c ∈ xs, f ∈ c.faces := by
  induction xs with
  | nil => simp [ftcAllFaces]
  | cons c cs ih => simp [ftcAllFaces, ih]

private lemma ftc_mem_allTax {D : RadialStrictVoronoiCover 30 radius} {xs : List (FtcCapItem D)} {f : D.Face} :
    f ∈ ftcAllTax D xs ↔ ∃ c ∈ xs, f ∈ c.taxFaces := by
  induction xs with
  | nil => simp [ftcAllTax]
  | cons c cs ih => simp [ftcAllTax, ih]

private lemma ftc_allArc_card_sum {D : RadialStrictVoronoiCover 30 radius}
    (xs : List (FtcCapItem D)) (hdisj : xs.Pairwise fun a b => Disjoint a.arc b.arc) :
    (ftcAllArc D xs).card = (xs.map fun c => c.arc.card).sum := by
  induction xs with
  | nil => simp [ftcAllArc]
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hdisj
    have hd : Disjoint c.arc (ftcAllArc D cs) := Finset.disjoint_left.mpr fun j hj1 hj2 => by
      obtain ⟨c', hc', hj'⟩ := ftc_mem_allArc.mp hj2
      exact Finset.disjoint_left.mp (hc c' hc') hj1 hj'
    simp [ftcAllArc, Finset.card_union_of_disjoint hd, ih hcs]

private lemma ftc_allFaces_card_sum {D : RadialStrictVoronoiCover 30 radius}
    (xs : List (FtcCapItem D)) (hdisj : xs.Pairwise fun a b => Disjoint a.faces b.faces) :
    (ftcAllFaces D xs).card = (xs.map fun c => c.faces.card).sum := by
  induction xs with
  | nil => simp [ftcAllFaces]
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hdisj
    have hd : Disjoint c.faces (ftcAllFaces D cs) := Finset.disjoint_left.mpr fun f hf1 hf2 => by
      obtain ⟨c', hc', hf'⟩ := ftc_mem_allFaces.mp hf2
      exact Finset.disjoint_left.mp (hc c' hc') hf1 hf'
    simp [ftcAllFaces, Finset.card_union_of_disjoint hd, ih hcs]

private lemma ftc_allArc_sum {D : RadialStrictVoronoiCover 30 radius}
    (xs : List (FtcCapItem D)) (hdisj : xs.Pairwise fun a b => Disjoint a.arc b.arc)
    (g : Fin D.B → ℝ) :
    ∑ j ∈ ftcAllArc D xs, g j = (xs.map fun c => ∑ j ∈ c.arc, g j).sum := by
  induction xs with
  | nil => simp [ftcAllArc]
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hdisj
    have hd : Disjoint c.arc (ftcAllArc D cs) := Finset.disjoint_left.mpr fun j hj1 hj2 => by
      obtain ⟨c', hc', hj'⟩ := ftc_mem_allArc.mp hj2
      exact Finset.disjoint_left.mp (hc c' hc') hj1 hj'
    simp [ftcAllArc, Finset.sum_union hd, ih hcs]

private lemma ftc_allFaces_sum {D : RadialStrictVoronoiCover 30 radius}
    (xs : List (FtcCapItem D)) (hdisj : xs.Pairwise fun a b => Disjoint a.faces b.faces)
    (g : D.Face → ℝ) :
    ∑ f ∈ ftcAllFaces D xs, g f = (xs.map fun c => ∑ f ∈ c.faces, g f).sum := by
  induction xs with
  | nil => simp [ftcAllFaces]
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hdisj
    have hd : Disjoint c.faces (ftcAllFaces D cs) := Finset.disjoint_left.mpr fun f hf1 hf2 => by
      obtain ⟨c', hc', hf'⟩ := ftc_mem_allFaces.mp hf2
      exact Finset.disjoint_left.mp (hc c' hc') hf1 hf'
    simp [ftcAllFaces, Finset.sum_union hd, ih hcs]

private noncomputable def ftcTaxSumOf {D : RadialStrictVoronoiCover 30 radius} :
    List (FtcCapItem D) → D.Face → ℝ
  | [], _ => 0
  | c :: cs, f => (if f ∈ c.taxFaces then c.taxOf f else 0) + ftcTaxSumOf cs f

private lemma ftc_taxSumOf_zero_of_notMem {D : RadialStrictVoronoiCover 30 radius}
    (xs : List (FtcCapItem D)) {f : D.Face} (hf : f ∉ ftcAllTax D xs) :
    ftcTaxSumOf xs f = 0 := by
  induction xs with
  | nil => simp [ftcTaxSumOf]
  | cons c cs ih =>
    simp only [ftcAllTax, Finset.mem_union, not_or] at hf
    simp [ftcTaxSumOf, hf.1, ih hf.2]

private lemma ftc_allTax_sum_eq {D : RadialStrictVoronoiCover 30 radius}
    (xs : List (FtcCapItem D)) :
    ∑ f ∈ ftcAllTax D xs, ftcTaxSumOf xs f =
      (xs.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum := by
  induction xs with
  | nil => simp [ftcAllTax]
  | cons c cs ih =>
    have hsplit : ∑ f ∈ c.taxFaces ∪ ftcAllTax D cs, ftcTaxSumOf (c :: cs) f =
        (∑ f ∈ c.taxFaces ∪ ftcAllTax D cs, if f ∈ c.taxFaces then c.taxOf f else 0) +
        (∑ f ∈ c.taxFaces ∪ ftcAllTax D cs, ftcTaxSumOf cs f) := by
      simp only [ftcTaxSumOf, Finset.sum_add_distrib]
    have h1 : (∑ f ∈ c.taxFaces ∪ ftcAllTax D cs, if f ∈ c.taxFaces then c.taxOf f else 0) =
        ∑ f ∈ c.taxFaces, c.taxOf f := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.subset_union_left]
    have h2 : (∑ f ∈ c.taxFaces ∪ ftcAllTax D cs, ftcTaxSumOf cs f) =
        ∑ f ∈ ftcAllTax D cs, ftcTaxSumOf cs f := by
      symm
      exact Finset.sum_subset Finset.subset_union_right fun f _ hfn => ftc_taxSumOf_zero_of_notMem cs hfn
    simp only [ftcAllTax, List.map_cons, List.sum_cons, hsplit, h1, h2, ih]

private lemma ftc_fin_sum_getElem {α : Type*} (xs : List α) (f : α → ℝ) :
    (∑ i : Fin xs.length, f xs[i.val]) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    congr 1

private lemma ftc_list_sum_add {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map fun c => f c + g c).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]

private lemma ftc_list_sum_le {α : Type*} (xs : List α) (f g : α → ℝ)
    (h : ∀ c ∈ xs, f c ≤ g c) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith only [h y List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

private lemma ftc_tau_faces_le_no_nn (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (Fout : Finset D.Face) (remE : Finset (Fin D.B)) (tauMode : Nat)
    (hrem_sub : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Fout)
    (hrem_inj : 2 ≤ tauMode → Set.InjOn (boundaryEdgeFace D) (remE : Set (Fin D.B)))
    (taxFaces : Finset D.Face) (taxOf : D.Face → ℝ)
    (htax_sub : taxFaces ⊆ Fout)
    (htax_ub : ∀ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2 + taxOf f ≤ A0)
    (htax_disj : tauMode ≠ 0 → Disjoint taxFaces (remE.image (boundaryEdgeFace D))) :
    let tau : ℝ := if tauMode = 0 then 0 else if tauMode = 1 then 1 / 2 else 1
    (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      tau * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      (∑ f ∈ taxFaces, taxOf f) ≤ (Fout.card : ℝ) * A0 := by
  intro tau
  let Brem : Finset D.Face := remE.image (boundaryEdgeFace D)
  have hBrem_sub : Brem ⊆ Fout := fun f hf => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf; exact hrem_sub j hj
  have hA0_sub_nn : ∀ f : D.Face, 0 ≤ A0 - scaledFaceArea D f / upperRadius ^ 2 :=
    fun f => sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
  by_cases hm0 : tauMode = 0
  · subst hm0; simp only [tau, ↓reduceIte, zero_mul, add_zero]
    have hsplit : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) =
        (∑ f ∈ Fout \ taxFaces, scaledFaceArea D f / upperRadius ^ 2) +
        (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset htax_sub]
    rw [hsplit]
    have h1 : ∑ f ∈ Fout \ taxFaces, scaledFaceArea D f / upperRadius ^ 2 ≤ ((Fout \ taxFaces).card : ℝ) * A0 := by
      calc _ ≤ ∑ _f ∈ Fout \ taxFaces, A0 := Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) + (∑ f ∈ taxFaces, taxOf f) ≤
        (taxFaces.card : ℝ) * A0 := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _f ∈ taxFaces, A0 := Finset.sum_le_sum htax_ub
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Fout \ taxFaces).card : ℝ) + (taxFaces.card : ℝ) = (Fout.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card htax_sub
    have hcA : ((Fout \ taxFaces).card : ℝ) * A0 + (taxFaces.card : ℝ) * A0 = (Fout.card : ℝ) * A0 := by
      rw [← add_mul, hc]
    linarith only [h1, h2, hcA]
  · have hdisjTB := htax_disj hm0
    have hrest_sub : Brem ∪ taxFaces ⊆ Fout := Finset.union_subset hBrem_sub htax_sub
    have hsplit : (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) =
        (∑ f ∈ Fout \ (Brem ∪ taxFaces), scaledFaceArea D f / upperRadius ^ 2) +
        (∑ f ∈ Brem, scaledFaceArea D f / upperRadius ^ 2) +
        (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) := by
      rw [add_assoc, ← Finset.sum_union hdisjTB.symm, ← Finset.sum_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset hrest_sub]
    have h1 : ∑ f ∈ Fout \ (Brem ∪ taxFaces), scaledFaceArea D f / upperRadius ^ 2 ≤
        ((Fout \ (Brem ∪ taxFaces)).card : ℝ) * A0 := by
      calc _ ≤ ∑ _f ∈ Fout \ (Brem ∪ taxFaces), A0 :=
              Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ f ∈ taxFaces, scaledFaceArea D f / upperRadius ^ 2) + (∑ f ∈ taxFaces, taxOf f) ≤
        (taxFaces.card : ℝ) * A0 := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _f ∈ taxFaces, A0 := Finset.sum_le_sum htax_ub
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ f ∈ Brem, scaledFaceArea D f / upperRadius ^ 2) +
        tau * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) ≤
        (Brem.card : ℝ) * A0 := by
      have hfib : (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) =
          ∑ f ∈ Brem, ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) *
            (A0 - scaledFaceArea D f / upperRadius ^ 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := remE) (t := Brem) (g := boundaryEdgeFace D)
          (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩)]
        refine Finset.sum_congr rfl fun f _ => ?_
        calc ∑ j ∈ remE.filter (fun j => boundaryEdgeFace D j = f),
                (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)
            = ∑ _j ∈ remE.filter (fun j => boundaryEdgeFace D j = f),
                (A0 - scaledFaceArea D f / upperRadius ^ 2) :=
                Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hfib, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ _f ∈ Brem, A0 := by
              refine Finset.sum_le_sum fun f _ => ?_
              have hle1 : tau * ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) ≤ 1 := by
                by_cases hm1 : tauMode = 1
                · have ht : tau = 1 / 2 := by simp [tau, hm1]
                  have hc2 : ((remE.filter (fun j => boundaryEdgeFace D j = f)).card : ℝ) ≤ 2 := by
                    exact_mod_cast ftc_two_boundary_edge_card_le D remE f
                  rw [ht]; linarith only [hc2]
                · have ht : tau = 1 := by simp [tau, hm0, hm1]
                  rw [ht, one_mul]
                  have hcard1 : (remE.filter (fun j => boundaryEdgeFace D j = f)).card ≤ 1 :=
                    Finset.card_le_one.mpr fun j1 hj1 j2 hj2 =>
                      hrem_inj (by omega) (Finset.mem_filter.mp hj1).1 (Finset.mem_filter.mp hj2).1
                        ((Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp hj2).2.symm)
                  exact_mod_cast hcard1
              have hmul := mul_le_mul_of_nonneg_right hle1 (hA0_sub_nn f)
              linarith only [hmul]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Fout \ (Brem ∪ taxFaces)).card : ℝ) + (Brem.card : ℝ) + (taxFaces.card : ℝ) =
        (Fout.card : ℝ) := by
      have h := Finset.card_sdiff_add_card_eq_card hrest_sub
      rw [Finset.card_union_of_disjoint hdisjTB.symm] at h
      have hR : ((Fout \ (Brem ∪ taxFaces)).card : ℝ) + ((Brem.card : ℝ) + (taxFaces.card : ℝ)) =
          (Fout.card : ℝ) := by exact_mod_cast h
      linarith only [hR]
    have hcA : ((Fout \ (Brem ∪ taxFaces)).card : ℝ) * A0 + (Brem.card : ℝ) * A0 + (taxFaces.card : ℝ) * A0 =
        (Fout.card : ℝ) * A0 := by rw [← add_mul, ← add_mul, hc]
    rw [hsplit]; linarith only [h1, h2, h3, hcA]

private lemma ftc_run_cap_list (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {gid nOrd fRem : Nat} {bonusMilli : Int} (hgid : gid < 8)
    (items : List (FtcCapItem D))
    (hMem : (nOrd, fRem, bonusMilli, items.map (fun c => (c.ck, c.m))) ∈ ocGroupBudgetList gid ∨
            (nOrd, fRem, bonusMilli, items.map (fun c => (c.ck, c.m))) ∈ ocTailBudgetList gid)
    (hArcDisj : items.Pairwise fun a b => Disjoint a.arc b.arc)
    (hFaceDisj : items.Pairwise fun a b => Disjoint a.faces b.faces)
    (hTaxDisjItems : ∀ c ∈ items, ∀ f ∈ c.taxFaces, ∀ c' ∈ items, f ∉ c'.faces)
    (_hTaxDisjPair : (ocGroupParams gid).1 ≠ 0 → items.Pairwise fun a b => Disjoint a.taxFaces b.taxFaces)
    (hTaxSingleUb : ∀ f ∈ ftcAllTax D items, scaledFaceArea D f / upperRadius ^ 2 + ftcTaxSumOf items f ≤ A0)
    (hTaxDisjBEF : (ocGroupParams gid).1 ≠ 0 → ∀ c ∈ items, ∀ f ∈ c.taxFaces, ∀ j : Fin D.B, boundaryEdgeFace D j ≠ f)
    (hCardArc : (items.map fun c => c.arc.card).sum + nOrd = D.B + (items.map fun c => c.delta).sum)
    (hCardFace : D.faces.card + (items.map fun c => c.delta).sum ≤ (items.map fun c => c.faces.card).sum + fRem)
    (hBonus : (bonusMilli : ℝ) / 1000 ≤ (items.map fun c => c.bonus).sum)
    (hrem_inj : 2 ≤ (ocGroupParams gid).1 →
      Set.InjOn (boundaryEdgeFace D) ((Finset.univ \ ftcAllArc D items : Finset (Fin D.B)) : Set (Fin D.B))) :
    False := by
  let remE : Finset (Fin D.B) := Finset.univ \ ftcAllArc D items
  let Fout : Finset D.Face := Finset.univ \ ftcAllFaces D items
  let Δ : Nat := (items.map fun c => c.delta).sum
  let caps : List (Nat × Nat) := items.map fun c => (c.ck, c.m)
  have hlen : caps.length = items.length := List.length_map _
  have hi : ∀ i : Fin caps.length, i.val < items.length := fun i => hlen ▸ i.isLt
  have hrem_card : remE.card + Δ = nOrd := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ftcAllArc D items))
    rw [Finset.card_univ, Fintype.card_fin, ftc_allArc_card_sum items hArcDisj] at hs
    change remE.card + (items.map fun c => c.arc.card).sum = D.B at hs
    omega
  have hFout_card : Fout.card + Δ ≤ fRem := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ftcAllFaces D items))
    rw [Finset.card_univ, Fintype.card_coe, ftc_allFaces_card_sum items hFaceDisj] at hs
    change Fout.card + (items.map fun c => c.faces.card).sum = D.faces.card at hs
    omega
  have hrem_sub : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Fout := fun j hj => by
    have hnotA := (Finset.mem_sdiff.mp hj).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => ?_⟩
    obtain ⟨c, hc, hfc⟩ := ftc_mem_allFaces.mp hF
    exact c.hOut_not j (fun hjc => hnotA (ftc_mem_allArc.mpr ⟨c, hc, hjc⟩)) hfc
  have htax_sub : ftcAllTax D items ⊆ Fout := fun f hf => by
    obtain ⟨c, hc, hfc⟩ := ftc_mem_allTax.mp hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => ?_⟩
    obtain ⟨c', hc', hfc'⟩ := ftc_mem_allFaces.mp hF
    exact hTaxDisjItems c hc f hfc c' hc' hfc'
  have htax_disj : (ocGroupParams gid).1 ≠ 0 →
      Disjoint (ftcAllTax D items) (remE.image (boundaryEdgeFace D)) := fun htm =>
    Finset.disjoint_left.mpr fun f hfT hfR => by
      obtain ⟨c, hc, hfc⟩ := ftc_mem_allTax.mp hfT
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfR
      exact hTaxDisjBEF htm c hc _ hfc j rfl
  let tauMode := (ocGroupParams gid).1
  let tau : ℝ := if tauMode = 0 then 0 else if tauMode = 1 then 1 / 2 else 1
  have htau_le := ftc_tau_faces_le_no_nn D hT Fout remE tauMode hrem_sub hrem_inj
    (ftcAllTax D items) (ftcTaxSumOf items) htax_sub hTaxSingleUb htax_disj
  have htau_le' :
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      tau * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum ≤ (Fout.card : ℝ) * A0 := by
    rw [← ftc_allTax_sum_eq items]; exact htau_le
  have htel :
      (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
      (items.map fun c => ∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2).sum =
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (items.map fun c => ∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2).sum := by
    rw [← ftc_allArc_sum items hArcDisj, ← ftc_allFaces_sum items hFaceDisj]
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D]
  have hcap_sum : (items.map fun c => c.v).sum =
      (items.map fun c => ∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2).sum -
      (items.map fun c => ∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2).sum :=
    ftc_cap_sum_v items
  have hsum_ang : (∑ j ∈ remE, scaledPolarGap D j) +
      ∑ i : Fin caps.length, (items[i.val]'(hi i)).d = 2 * Real.pi := by
    have h1 : (∑ i : Fin caps.length, (items[i.val]'(hi i)).d) =
        (items.map fun c => ∑ j ∈ c.arc, scaledPolarGap D j).sum := by
      have hfn : (∑ i : Fin caps.length, (items[i.val]'(hi i)).d) =
          (∑ i : Fin items.length, items[i.val].d) :=
        Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ => rfl
      rw [hfn, ftc_fin_sum_getElem]
      congr 1; apply List.map_congr_left; intro c _; exact c.hsumA.symm
    rw [h1, ← ftc_allArc_sum items hArcDisj,
      ← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    exact (lemma_B4_ccw_order D hT.1).2.2.2
  have hcap_lo : (∑ i : Fin caps.length, ftcCapFn (caps[i]).1 (caps[i]).2 (items[i.val]'(hi i)).d) +
      (bonusMilli : ℝ) / 1000 ≤
      ∑ i : Fin caps.length, ((items[i.val]'(hi i)).v +
        ∑ f ∈ (items[i.val]'(hi i)).taxFaces, (items[i.val]'(hi i)).taxOf f) := by
    have hL : (∑ i : Fin caps.length, ftcCapFn (caps[i]).1 (caps[i]).2 (items[i.val]'(hi i)).d) =
        (items.map fun c => ftcCapFn c.ck c.m c.d).sum := by
      have hfn : (∑ i : Fin caps.length, ftcCapFn (caps[i]).1 (caps[i]).2 (items[i.val]'(hi i)).d) =
          (∑ i : Fin items.length, ftcCapFn items[i.val].ck items[i.val].m items[i.val].d) :=
        Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => by
          dsimp only [caps]; simp only [Fin.getElem_fin, List.getElem_map]; rfl
      rw [hfn, ftc_fin_sum_getElem items (fun c => ftcCapFn c.ck c.m c.d)]
    have hR : (∑ i : Fin caps.length, ((items[i.val]'(hi i)).v +
        ∑ f ∈ (items[i.val]'(hi i)).taxFaces, (items[i.val]'(hi i)).taxOf f)) =
        (items.map fun c => c.v + ∑ f ∈ c.taxFaces, c.taxOf f).sum := by
      have hfn : (∑ i : Fin caps.length, ((items[i.val]'(hi i)).v +
          ∑ f ∈ (items[i.val]'(hi i)).taxFaces, (items[i.val]'(hi i)).taxOf f)) =
          (∑ i : Fin items.length, (items[i.val].v + ∑ f ∈ items[i.val].taxFaces, items[i.val].taxOf f)) :=
        Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ => rfl
      rw [hfn, ftc_fin_sum_getElem items (fun c => c.v + ∑ f ∈ c.taxFaces, c.taxOf f)]
    rw [hL, hR]
    have hsum_psi := ftc_list_sum_le items
      (fun c => ftcCapFn c.ck c.m c.d + c.bonus)
      (fun c => c.v + ∑ f ∈ c.taxFaces, c.taxOf f)
      (fun c _ => c.hpsi)
    have hsplit := ftc_list_sum_add items (fun c => ftcCapFn c.ck c.m c.d) (fun c => c.bonus)
    linarith only [hsum_psi, hsplit, hBonus]
  have htot_area :
      (∑ j ∈ remE, ((scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
        tau * A0)) +
      (∑ i : Fin caps.length, ((items[i.val]'(hi i)).v +
        ∑ f ∈ (items[i.val]'(hi i)).taxFaces, (items[i.val]'(hi i)).taxOf f)) +
      (Δ : ℝ) * A0 ≤ (fRem : ℝ) * A0 := by
    have hR : (∑ i : Fin caps.length, ((items[i.val]'(hi i)).v +
        ∑ f ∈ (items[i.val]'(hi i)).taxFaces, (items[i.val]'(hi i)).taxOf f)) =
        (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum := by
      have hfn : (∑ i : Fin caps.length, ((items[i.val]'(hi i)).v +
          ∑ f ∈ (items[i.val]'(hi i)).taxFaces, (items[i.val]'(hi i)).taxOf f)) =
          (∑ i : Fin items.length, (items[i.val].v + ∑ f ∈ items[i.val].taxFaces, items[i.val].taxOf f)) :=
        Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun _ => rfl
      rw [hfn, ftc_fin_sum_getElem items (fun c => c.v + ∑ f ∈ c.taxFaces, c.taxOf f), ftc_list_sum_add]
    have hrem_rew : (∑ j ∈ remE, ((scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + tau * A0)) =
        (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
        tau * (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcardR : (Fout.card : ℝ) * A0 + (Δ : ℝ) * A0 ≤ (fRem : ℝ) * A0 := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFout_card) A0_pos.le
    rw [hrem_rew, hR, hcap_sum]
    linarith only [htel, htau_le', hcardR]
  exact ftc_budget_contradiction D hT hgid hMem
    (fun p hp => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨c.hck, c.hm1⟩)
    remE hrem_card
    (fun i => (items[i.val]'(hi i)).d)
    (fun i => (items[i.val]'(hi i)).v + ∑ f ∈ (items[i.val]'(hi i)).taxFaces, (items[i.val]'(hi i)).taxOf f)
    (fun i => (items[i.val]'(hi i)).hd0)
    (fun i => by dsimp only [caps]; simp only [Fin.getElem_fin, List.getElem_map]; exact (items[i.val]'(hi i)).hdom)
    hsum_ang hcap_lo htot_area

private lemma ftc_quad_cap_extract_ex (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (hq : 1 ≤ quadCapCount D) :
    Nonempty (FtcQuadCapEx D) := by
  have hB7 := seven_le_boundary D
  obtain ⟨qS, f1, f2, hfne, hooo, harc_in, hB1, hB2, hdir, hout_not, hchord, _, hadj03⟩ :=
    ftc_b18_quad_ooo_eq D hT hm30 hB18 hq
  let arc : Finset (Fin D.B) := (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val qS)
  have hinj3 : Function.Injective (fun t : Fin 3 => ownerStep D t.val qS) := fun a b h => by
    dsimp only at h; rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp h)
  let faces : Finset D.Face := {f1, f2}
  set d := chainPolarSpan D 3 qS
  set v := ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
  have hd_lt_pi : d < Real.pi := by
    have hub : d ≤ 3 * (2 * Real.arcsin upperRadius) := by
      have hterm : ∀ t : Fin 3, scaledPolarGap D (ownerStep D t.val qS) ≤ 2 * Real.arcsin upperRadius := fun t => by
        have hb1 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D t.val qS)).2
        have hb2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next (ownerStep D t.val qS))).2
        have hb3 := (lemma_B3_scaled D hT.1 (ownerStep D t.val qS)).2
        rw [alphaMax_Q0_eq] at hb1 hb2; linarith only [hb1, hb2, hb3]
      calc d = ∑ t : Fin 3, scaledPolarGap D (ownerStep D t.val qS) := rfl
        _ ≤ ∑ _t : Fin 3, 2 * Real.arcsin upperRadius := Finset.sum_le_sum fun t _ => hterm t
        _ = 3 * (2 * Real.arcsin upperRadius) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have h2 : Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK := ftc_ocKConsts_sound.2.2.2.2.1
    have hnum : (ocAlphaHiK : ℝ) / ocK = 219806 / 1000000 := by norm_num [ocAlphaHiK, ocK]
    linarith only [hub, h2, hnum, Real.pi_gt_three]
  have hd_hi : d ≤ 2 * Real.arcsin (1 / M0) := by
    have hmin := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.angle_eq_min_chainPolarSpan D hT.1 qS (by omega : 3 ≤ D.B)
    have hsum := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.chain_polar_sum_compl D hT.1 qS (by omega : 3 ≤ D.B)
    have hoo := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.oo_chord_angle_le D hT.1 hadj03
    rw [hmin, min_eq_left (by linarith only [hsum, hd_lt_pi])] at hoo
    exact hoo
  have hv_eq : v = cross (scaledCenter D (D.boundary.owner qS))
      (scaledCenter D (D.boundary.owner (ownerStep D 3 qS))) / (2 * upperRadius ^ 2) := by
    have hcross := ftc_cross_sum_of_dir D faces
    rw [hdir] at hcross
    let arcD := (Finset.univ : Finset (Fin 3)).image (fun t =>
      (D.boundary.owner (ownerStep D t.val qS), D.boundary.owner (D.boundary.next (ownerStep D t.val qS))))
    have hnotM : (D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS) ∉ arcD := by
      intro hm; obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hm
      have h1 := D.owner_injective (congrArg Prod.fst heq)
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
      have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp h1; omega
    have hinjD : Function.Injective (fun t : Fin 3 =>
        (D.boundary.owner (ownerStep D t.val qS), D.boundary.owner (D.boundary.next (ownerStep D t.val qS)))) :=
      fun a b h => hinj3 (D.owner_injective (congrArg Prod.fst h))
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hnotM),
      Finset.sum_image (fun _ _ _ _ h => hinjD h), Finset.sum_singleton] at hcross
    have hsec : ∑ j ∈ arc, scaledSectorArea D j =
        (∑ t : Fin 3, cross (scaledCenter D (D.boundary.owner (ownerStep D t.val qS)))
          (scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D t.val qS))))) / 2 := by
      dsimp only [arc]; rw [Finset.sum_image (fun _ _ _ _ h => hinj3 h), Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => scaledSectorArea_eq_half_cross D _
    have hskew : cross (scaledCenter D (D.boundary.owner (ownerStep D 3 qS)))
        (scaledCenter D (D.boundary.owner qS)) =
        -cross (scaledCenter D (D.boundary.owner qS)) (scaledCenter D (D.boundary.owner (ownerStep D 3 qS))) := by
      dsimp [cross]; ring
    dsimp only [v]; rw [hsec, hcross, hskew]; ring
  have hpsi0 : earCapFn 0 d ≤ v := by
    unfold earCapFn; simp only [zero_ne_one, false_and, ↓reduceIte, add_zero]
    rw [hv_eq]
    have hcr := (chainPolarSpan_angle_identity D hT.1 qS (r := 3) (by omega)).2.2.2.1.symm
    have hM1 := lemma_B1_radial_band D hT.1 qS
    have hM2 := lemma_B1_radial_band D hT.1 (ownerStep D 3 qS)
    have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd_lt_pi.le
    have hP : M0 ^ 2 ≤ scaledNormRadius D (D.boundary.owner qS) *
        scaledNormRadius D (D.boundary.owner (ownerStep D 3 qS)) := by nlinarith only [hM1.1, hM2.1, ftc_M0_nonneg]
    have hdiv : cross (scaledCenter D (D.boundary.owner qS)) (scaledCenter D (D.boundary.owner (ownerStep D 3 qS))) /
        (2 * upperRadius ^ 2) =
        (scaledNormRadius D (D.boundary.owner qS) * scaledNormRadius D (D.boundary.owner (ownerStep D 3 qS))) *
        Real.sin d / 2 := by
      rw [← hcr]; dsimp [scaledNormRadius, d]; field_simp [upperRadius_pos.ne']
    rw [hdiv]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP hsin_nn) (by norm_num)
  refine ⟨⟨⟨qS, arc, faces, d, v, rfl,
    by rw [Finset.card_image_of_injective _ hinj3, Finset.card_univ, Fintype.card_fin],
    Finset.card_pair hfne,
    fun f hf => by simp only [faces, Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl; exact hB1; exact hB2,
    fun f hf z hz hzf => by
      simp only [faces, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (hB1 hzf) hz
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (hB2 hzf) hz,
    fun j hj => by rw [hooo]; exact hj,
    hd0, hd_hi,
    by dsimp only [arc, d]; rw [Finset.sum_image (fun _ _ _ _ h => hinj3 h)]; rfl,
    rfl, hpsi0⟩, f1, f2, rfl,
    fun j hj => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj; exact harc_in t,
    hout_not, hchord, hooo⟩⟩

private lemma ftc_quad_subset_or_disjoint_dp (D : RadialStrictVoronoiCover 30 radius)
    (q : FtcQuadCapEx D) (dp : FtcDpCap D) :
    (q.base.faces ⊆ dp.faces ∧ q.base.arc ⊆ dp.arc) ∨
    (Disjoint q.base.faces dp.faces ∧ Disjoint q.base.arc dp.arc) := by
  obtain ⟨i, j, hij, hni, hnj, h1i, h1j, h2i, h2j⟩ := q.hChord
  have hno1 := ftc_oo_chord_not_in_dp_dir D dp hni
  have hno2 := ftc_oo_chord_not_in_dp_dir D dp hnj
  have hfne : q.qF1 ≠ q.qF2 := by
    have := q.base.hFaces_card; rw [q.hFaces_eq] at this
    exact fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
  by_cases h1 : q.qF1 ∈ dp.faces
  · have h2 : q.qF2 ∈ dp.faces := ftc_face_across_oo_chord D dp.faces h1 hfne hij h1i h1j h2i h2j hno1 hno2
    have hsubF : q.base.faces ⊆ dp.faces := by
      rw [q.hFaces_eq]; intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> assumption
    have hsubA : q.base.arc ⊆ dp.arc := fun t ht => by
      by_contra hnot
      rw [dp.hArc_eq] at hnot
      have hm : ∃ s : Fin (D.B - dp.m), ownerStep D (dp.m + s.val) dp.a = t := by
        have hB := dp.hmB
        let k := (t.val + D.B - dp.a.val) % D.B
        have hklt : k < D.B := Nat.mod_lt _ (by omega)
        have hkeq : ownerStep D k dp.a = t := by
          rw [ownerStep_eq_boundaryShift]; apply Fin.ext
          change (dp.a.val + k) % D.B = t.val
          dsimp only [k]; have h1a := dp.a.isLt; have h2t := t.isLt
          have hmod : (dp.a.val + (t.val + D.B - dp.a.val) % D.B) % D.B =
              (dp.a.val + (t.val + D.B - dp.a.val)) % D.B := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod, show dp.a.val + (t.val + D.B - dp.a.val) = t.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h2t]
        have hkge : dp.m ≤ k := by
          by_contra hlt; exact hnot (Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, hkeq⟩)
        exact ⟨⟨k - dp.m, by omega⟩, by rwa [show dp.m + (k - dp.m) = k by omega]⟩
      obtain ⟨s, rfl⟩ := hm
      exact dp.hOut_not s (hsubF (q.hArc_in _ ht))
    exact Or.inl ⟨hsubF, hsubA⟩
  · have h2 : q.qF2 ∉ dp.faces := fun h2 =>
      h1 (ftc_face_across_oo_chord D dp.faces h2 hfne.symm hij h2i h2j h1i h1j hno1 hno2)
    have hdisjF : Disjoint q.base.faces dp.faces := by
      rw [q.hFaces_eq]; exact Finset.disjoint_left.mpr fun f hf hD => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> contradiction
    have hdisjA : Disjoint q.base.arc dp.arc := Finset.disjoint_left.mpr fun t htQ htD => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (dp.hArc_eq ▸ htD)
      exact Finset.disjoint_left.mp hdisjF (q.hArc_in _ htQ) (dp.hArc_in s)
    exact Or.inr ⟨hdisjF, hdisjA⟩

private noncomputable def FtcEarCap.toItem0 {D : RadialStrictVoronoiCover 30 radius}
    (e : FtcEarCap D) : FtcCapItem D :=
  { ck := 0, m := 2, delta := 0, arc := e.arc, faces := e.faces, d := e.d, v := e.v,
    bonus := 0, taxFaces := ∅, taxOf := fun _ => 0,
    hck := Or.inl rfl, hm1 := (fun h => by omega),
    harc_in := fun j hj => by rw [e.hFaces_eq, e.hFaces_bEF j hj]; simp,
    hOut_not := fun j hj => ftc_ear_out_not D e hj,
    htax_not_in := by simp, htax_ub := by simp, htax_disj_bEF := by simp,
    hd0 := e.hd0,
    hdom := ⟨fun _ => e.hdHi, (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩,
    hsumA := e.hSumA, hareaEq := e.hAreaEq,
    hpsi := by simpa [ftcCapFn, ocCapFn] using e.hPsi0 }

private noncomputable def FtcEarCap.toItem1 {D : RadialStrictVoronoiCover 30 radius}
    (e : FtcEarCap D) : { c : FtcCapItem D // c.ck = 1 ∧ c.m = 2 ∧ c.arc = e.arc ∧ c.faces = e.faces ∧
      ∃ fB : D.Face, c.taxFaces = {fB} ∧
        D.boundary.owner (boundaryPrev D e.kEar) ∈ fB.val ∧
        D.boundary.owner (D.boundary.next e.kEar) ∈ fB.val ∧ fB ≠ boundaryEdgeFace D e.kEar } :=
  let fB := e.hBack.choose
  have hB := e.hBack.choose_spec
  ⟨{ ck := 1, m := 2, delta := 0, arc := e.arc, faces := e.faces, d := e.d, v := e.v,
     bonus := 0, taxFaces := {fB}, taxOf := fun _ => earCapFn 1 e.d - earCapFn 0 e.d,
     hck := Or.inr (Or.inl rfl), hm1 := (fun h => by omega),
     harc_in := fun j hj => by rw [e.hFaces_eq, e.hFaces_bEF j hj]; simp,
     hOut_not := fun j hj => ftc_ear_out_not D e hj,
     htax_not_in := fun f hf => by rw [Finset.mem_singleton.mp hf]; exact hB.1,
     htax_ub := fun f hf => by rw [Finset.mem_singleton.mp hf]; exact hB.2.2.2.2,
     htax_disj_bEF := fun _ f hf j => by rw [Finset.mem_singleton.mp hf]; exact hB.2.1 j,
     hd0 := e.hd0,
     hdom := ⟨fun _ => e.hdHi, (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩,
     hsumA := e.hSumA, hareaEq := e.hAreaEq,
     hpsi := by
       simp only [ftcCapFn, show (1 : Nat) ≠ 4 by decide, ↓reduceIte, ocCapFn,
         show (1 : Nat) ≠ 0 by decide, Finset.sum_singleton, add_zero]
       linarith only [e.hPsi0] },
   rfl, rfl, rfl, rfl, fB, rfl, hB.2.2.1, hB.2.2.2.1,
   fun h => hB.2.1 e.kEar h.symm⟩

private noncomputable def FtcQuadCapEx.toItem {D : RadialStrictVoronoiCover 30 radius}
    (q : FtcQuadCapEx D) : FtcCapItem D :=
  { ck := 0, m := 3, delta := 0, arc := q.base.arc, faces := q.base.faces, d := q.base.d, v := q.base.v,
    bonus := 0, taxFaces := ∅, taxOf := fun _ => 0,
    hck := Or.inl rfl, hm1 := (fun h => by omega),
    harc_in := q.hArc_in, hOut_not := q.hOut_not,
    htax_not_in := by simp, htax_ub := by simp, htax_disj_bEF := by simp,
    hd0 := q.base.hd0,
    hdom := ⟨fun _ => q.base.hdHi, (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩,
    hsumA := q.base.hSumA, hareaEq := q.base.hAreaEq,
    hpsi := by simpa [ftcCapFn, ocCapFn] using q.base.hPsi0 }

private noncomputable def FtcLeafCap.toItemNonfused {D : RadialStrictVoronoiCover 30 radius}
    (lf : FtcLeafCap D) (hnf : lf.fused = false) : FtcCapItem D :=
  { ck := 2, m := lf.hLen, delta := 0, arc := lf.arc, faces := lf.faces, d := lf.d, v := lf.v,
    bonus := 0, taxFaces := ∅, taxOf := fun _ => 0,
    hck := Or.inr (Or.inr (Or.inl rfl)),
    hm1 := (fun _ => by rcases lf.hLen_range with h | h <;> omega),
    harc_in := fun _ hj => ftc_leaf_arc_in D lf hj,
    hOut_not := fun _ hj => ftc_leaf_out_not D lf hj,
    htax_not_in := by simp, htax_ub := by simp, htax_disj_bEF := by simp,
    hd0 := lf.hd0,
    hdom := ⟨fun h => by rcases h with h | h <;> omega, fun _ => lf.hDom.1 hnf, fun h => by omega, fun h => by omega⟩,
    hsumA := lf.hSumA, hareaEq := lf.hAreaEq,
    hpsi := by simpa [ftcCapFn, ocCapFn] using lf.hPsi.1 hnf }

private noncomputable def FtcLeafCap.toItemNonfusedTax {D : RadialStrictVoronoiCover 30 radius}
    (lf : FtcLeafCap D) (hnf : lf.fused = false) : FtcCapItem D :=
  let hEx := lf.hExtTax hnf
  let g1 := hEx.choose
  let g4 := hEx.choose_spec.choose
  let hspec := hEx.choose_spec.choose_spec
  let t1 := (1 / 2 : ℝ) * edgeFaceTax (length (vsub (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))) / upperRadius)
  let t4 := (1 / 2 : ℝ) * edgeFaceTax (length (vsub (scaledCenter D (D.boundary.owner (ownerStep D lf.hLen lf.k0))) (scaledCenter D lf.p)) / upperRadius)
  { ck := 2, m := lf.hLen, delta := 0, arc := lf.arc, faces := lf.faces, d := lf.d, v := lf.v,
    bonus := 199 / 1000, taxFaces := {g1, g4},
    taxOf := fun f => if g1 = g4 then t1 + t4 else if f = g1 then t1 else t4,
    hck := Or.inr (Or.inr (Or.inl rfl)),
    hm1 := (fun _ => by rcases lf.hLen_range with h | h <;> omega),
    harc_in := fun _ hj => ftc_leaf_arc_in D lf hj,
    hOut_not := fun _ hj => ftc_leaf_out_not D lf hj,
    htax_not_in := fun f hf => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl; exact hspec.1; exact hspec.2.1,
    htax_ub := fun f hf => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hspec.2.2.2 with ⟨heq, hub⟩ | ⟨hne, hu1, hu4⟩
      · rcases hf with h1 | h2
        · rw [h1]; dsimp only [t1, t4]; rw [ite_eq_left heq]; linarith only [hub]
        · rw [h2]; dsimp only [g4, t1, t4]; rw [ite_eq_left heq, ← heq]; linarith only [hub]
      · rcases hf with h1 | h2
        · rw [h1]; dsimp only [t1]; rw [ite_eq_right hne, ite_eq_left rfl]; exact hu1
        · rw [h2]; dsimp only [t4]; rw [ite_eq_right hne, ite_eq_right hne.symm]; exact hu4,
    htax_disj_bEF := fun h => (h rfl).elim,
    hd0 := lf.hd0,
    hdom := ⟨fun h => by rcases h with h | h <;> omega, fun _ => lf.hDom.1 hnf, fun h => by omega, fun h => by omega⟩,
    hsumA := lf.hSumA, hareaEq := lf.hAreaEq,
    hpsi := by
      simp only [ftcCapFn, show (2 : Nat) ≠ 4 by decide, ↓reduceIte, ocCapFn,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
      by_cases heq : g1 = g4
      · simp only [heq, Finset.pair_eq_singleton, Finset.sum_singleton, ↓reduceIte]
        have := hspec.2.2.1; dsimp only [t1, t4]; linarith
      · rw [Finset.sum_pair heq]; simp only [heq, ↓reduceIte, Ne.symm heq]
        have := hspec.2.2.1; dsimp only [t1, t4]; linarith }

private noncomputable def FtcLeafCap.toItemFused {D : RadialStrictVoronoiCover 30 radius}
    (lf : FtcLeafCap D) (hf : lf.fused = true) : FtcCapItem D :=
  { ck := 4, m := 0, delta := 0, arc := lf.arc, faces := lf.faces, d := lf.d, v := lf.v,
    bonus := 0, taxFaces := ∅, taxOf := fun _ => 0,
    hck := Or.inr (Or.inr (Or.inr (Or.inr rfl))), hm1 := (fun h => by omega),
    harc_in := fun _ hj => ftc_leaf_arc_in D lf hj,
    hOut_not := fun _ hj => ftc_leaf_out_not D lf hj,
    htax_not_in := by simp, htax_ub := by simp, htax_disj_bEF := by simp,
    hd0 := lf.hd0,
    hdom := ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => lf.hDom.2 hf⟩,
    hsumA := lf.hSumA, hareaEq := lf.hAreaEq,
    hpsi := by simpa [ftcCapFn] using lf.hPsi.2 hf }

private noncomputable def FtcDpCap.toItem {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (dp : FtcDpCap D) : FtcCapItem D :=
  { ck := 3, m := min dp.m 6, delta := dp.m - min dp.m 6, arc := dp.arc, faces := dp.faces,
    d := dp.d, v := dp.vCap, bonus := 180 / 1000, taxFaces := {dp.g2},
    taxOf := fun _ => edgeFaceTax (length (vsub (scaledCenter D dp.v) (scaledCenter D dp.u)) / upperRadius),
    hck := Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    hm1 := (fun _ => by have := dp.hm1; omega),
    harc_in := fun j hj => by
      rw [dp.hArc_eq] at hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj; exact dp.hArc_in t,
    hOut_not := fun j hj => by
      have hB := dp.hmB
      let k := (j.val + D.B - dp.a.val) % D.B
      have hklt : k < D.B := Nat.mod_lt _ (by omega)
      have hkeq : ownerStep D k dp.a = j := by
        rw [ownerStep_eq_boundaryShift]; apply Fin.ext
        change (dp.a.val + k) % D.B = j.val
        dsimp only [k]; have h1a := dp.a.isLt; have h2j := j.isLt
        have hmod : (dp.a.val + (j.val + D.B - dp.a.val) % D.B) % D.B =
            (dp.a.val + (j.val + D.B - dp.a.val)) % D.B := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod, show dp.a.val + (j.val + D.B - dp.a.val) = j.val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2j]
      have hkge : dp.m ≤ k := by
        by_contra hlt; exact hj (by rw [dp.hArc_eq]; exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, hkeq⟩)
      have hsub := dp.hOut_not ⟨k - dp.m, by omega⟩
      rwa [show dp.m + (k - dp.m) = k by omega, hkeq] at hsub,
    htax_not_in := fun f hf => by rw [Finset.mem_singleton.mp hf]; exact dp.hg2_not_in,
    htax_ub := fun f hf => by rw [Finset.mem_singleton.mp hf]; exact dp.hg2_ub,
    htax_disj_bEF := fun _ f hf j => by rw [Finset.mem_singleton.mp hf]; exact ftc_dp_g2_not_bEF D hT dp j,
    hd0 := dp.hd0,
    hdom := ⟨fun h => by omega, fun h => by omega, fun _ => dp.hDom, fun h => by omega⟩,
    hsumA := dp.hSumA, hareaEq := dp.hAreaEq,
    hpsi := by
      simp only [ftcCapFn, show (3 : Nat) ≠ 4 by decide, ↓reduceIte, ocCapFn,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
        Finset.sum_singleton]
      have h180 : (180 : ℝ) / 1000 = 9 / 50 := by norm_num
      rw [h180]; exact dp.hSS_tax }

/-! ### Section 4C: Unconditional Public Leaf & Double-Pocket Caps (`B ∈ {15..19}`) -/

private lemma ftc_rem_inj_of_ears_covered (D : RadialStrictVoronoiCover 30 radius)
    (items : List (FtcCapItem D))
    (hcov : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
      j ∈ ftcAllArc D items) :
    Set.InjOn (boundaryEdgeFace D) ((Finset.univ \ ftcAllArc D items : Finset (Fin D.B)) : Set (Fin D.B)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  by_contra hne
  obtain ⟨k, hk, h1, _⟩ := ftc_two_bEF_eq_rawEar D hne heq
  exact (Finset.mem_sdiff.mp hj₁).2 (hcov k hk j₁ h1)

private lemma ftc_raw_eq_single_of_q0 (D : RadialStrictVoronoiCover 30 radius)
    (hq0 : quadCapCount D = 0) : rawOOOEars D = singleEarIndices D := by
  ext k; simp only [rawOOOEars, singleEarIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨h, fun hq => ?_⟩, fun h => h.1⟩
  have : 0 < quadCapCount D := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  omega

private lemma ftc_m30_face_card (D : RadialStrictVoronoiCover 30 radius) (hm30 : D.m = 30) :
    D.faces.card + D.B = 58 := by
  have he := face_count_euler D; omega

private lemma ftc_leaf_no_deep (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) (lf : FtcLeafCap D) :
    ∀ f ∈ lf.faces, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hzD hzf => by
  rcases lf.hFace_has_x_or_ear f hf with hx | ⟨_, kE, hkE, _, rfl⟩
  · have hne : z ≠ lf.x := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp lf.hx).1 (h ▸ hzD)
    have hparent := (ftc_leaf_has_parent D lf).2.2 z (DeepSites_subset_interior D hzD) (adjacent_of_face D f hne.symm hx hzf)
    have he : (lf.p, D.boundary.owner lf.k0) ∈ directedBoundaryOf D lf.faces := by
      rw [lf.hDir_eq]; exact Finset.mem_union_right _ (by simp)
    obtain ⟨fP, _, hfPd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hP1, hP2, hP12, _⟩ := directed_edge_owners D.normalizedCover fP hfPd
    have hnb := deep_neighbor_mem_interior D (hparent ▸ hzD) (adjacent_of_face D fP hP12 hP1 hP2)
    exact ((mem_interiorSites_iff D _).mp hnb) (D.boundary.owner_boundary _)
  · rw [rawOOOEars_face_val D (Finset.mem_filter.mp hkE).2.1] at hzf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
    rcases hzf with h | h | h <;>
      exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary _) hzD

private lemma ftc_dp_g2_not_in_nondeep (D : RadialStrictVoronoiCover 30 radius)
    (dp : FtcDpCap D) {S : Finset D.Face} (hno : ∀ f ∈ S, ∀ z ∈ DeepSites D, z ∉ f.val) :
    dp.g2 ∉ S := fun h => by
  obtain ⟨z, hzD, hzg⟩ := dp.hg2_deep; exact hno dp.g2 h z hzD hzg

private lemma ftc_pick_ears_list (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (S : Finset (Fin D.B)) (hSub : S ⊆ singleEarIndices D) :
    ∃ es : List (FtcEarCap D),
      es.length = S.card ∧
      (∀ e ∈ es, e.kEar ∈ S) ∧
      (es.Pairwise fun a b => a.kEar ≠ b.kEar) ∧
      (∀ k ∈ S, ∃ e ∈ es, e.kEar = k) := by
  induction S using Finset.induction with
  | empty => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | @insert k s hkn ih =>
    have hk : isSingleEar D k := (Finset.mem_filter.mp (hSub (Finset.mem_insert_self k s))).2
    obtain ⟨e, hek⟩ := ftc_ear_cap_extract D hT hk
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ih (fun x hx => hSub (Finset.mem_insert_of_mem hx))
    refine ⟨e :: es, by simp [Finset.card_insert_of_notMem hkn, hlen],
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hek]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hmem x hx'),
      List.pairwise_cons.mpr ⟨fun x hx hEq => hkn (hek ▸ hEq ▸ hmem x hx), hpw⟩,
      fun k' hk' => by
        rcases Finset.mem_insert.mp hk' with rfl | hk''
        · exact ⟨e, List.mem_cons_self, hek⟩
        · obtain ⟨x, hx, hxk⟩ := hcov k' hk''; exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩⟩

private lemma ftc_ear_list_pw_disj (D : RadialStrictVoronoiCover 30 radius)
    (es : List (FtcEarCap D)) (hpw : es.Pairwise fun a b => a.kEar ≠ b.kEar) :
    (es.map FtcEarCap.toItem0).Pairwise (fun a b => Disjoint a.arc b.arc) ∧
    (es.map FtcEarCap.toItem0).Pairwise (fun a b => Disjoint a.faces b.faces) := by
  refine ⟨List.pairwise_map.mpr (hpw.imp fun h => (ftc_ear_disjoint_ear D _ _ h).1),
          List.pairwise_map.mpr (hpw.imp fun h => (ftc_ear_disjoint_ear D _ _ h).2)⟩

private lemma ftc_ear_list_sums (D : RadialStrictVoronoiCover 30 radius) (es : List (FtcEarCap D)) :
    ((es.map FtcEarCap.toItem0).map fun c => c.arc.card).sum = 2 * es.length ∧
    ((es.map FtcEarCap.toItem0).map fun c => c.faces.card).sum = es.length ∧
    ((es.map FtcEarCap.toItem0).map fun c => c.delta).sum = 0 ∧
    ((es.map FtcEarCap.toItem0).map fun c => c.bonus).sum = 0 ∧
    ((es.map FtcEarCap.toItem0).map fun c => (c.ck, c.m)) = List.replicate es.length (0, 2) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases ih with ⟨i1, i2, i3, i4, i5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons, FtcEarCap.toItem0, e.hArc_card]
      rw [i1]; omega
    · simp only [List.map_cons, List.sum_cons, List.length_cons, FtcEarCap.toItem0, e.hFaces_card]
      rw [i2]; omega
    · simp only [List.map_cons, List.sum_cons, FtcEarCap.toItem0, i3]
    · simp only [List.map_cons, List.sum_cons, FtcEarCap.toItem0, i4]; norm_num
    · simp only [List.map_cons, List.length_cons, List.replicate_succ, FtcEarCap.toItem0, i5]

private lemma ftc_g0_mem_2 : (13, 39, (199 : Int), [(2, 2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 0 := by
  unfold DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList; simp only [List.mem_cons, true_or]
private lemma ftc_g0_mem_3 : (12, 38, (199 : Int), [(2, 3)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 0 := by
  unfold DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList; simp only [List.mem_cons, true_or, or_true]
private lemma ftc_g2_tail_mem : (13, 37, (0 : Int), [(4, 0)]) ∈ ocTailBudgetList 2 := by
  unfold ocTailBudgetList; simp only [List.mem_singleton]
private lemma ftc_g2_mem : ∀ h ∈ ([2, 3] : List Nat),
    (14 - h, 39 - h, (0 : Int), [(1, 2), (2, h)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 2 := fun h hh => by
  change _ ∈ ([2, 3].map fun m => (14 - m, 39 - m, (0 : Int), [(1, 2), (2, m)]))
  exact List.mem_map.mpr ⟨h, hh, rfl⟩
private lemma ftc_g3_tail_mem : ∀ k ∈ ([0, 1, 2] : List Nat),
    (15 - 2 * k, 35 - k, (0 : Int), (4, 0) :: List.replicate k (0, 2)) ∈ ocTailBudgetList 3 := fun k hk => by
  unfold ocTailBudgetList; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl | rfl <;> simp
private lemma ftc_g3_mem : ∀ h ∈ ([2, 3] : List Nat), ∀ k ∈ ([0, 1, 2] : List Nat),
    (16 - h - 2 * k, 37 - h - k, (0 : Int), (1, 2) :: (List.replicate k (0, 2) ++ [(2, h)])) ∈
      DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 3 := fun h hh k hk => by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, ?_⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl | rfl
  · left; simp only [List.replicate_zero, List.nil_append, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; left; simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; right; simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
private lemma ftc_g4_tail_mem : ∀ k ∈ ([0, 1] : List Nat),
    (16 - 2 * k, 34 - k, (0 : Int), (4, 0) :: List.replicate k (0, 2)) ∈ ocTailBudgetList 4 := fun k hk => by
  unfold ocTailBudgetList; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl <;> simp
private lemma ftc_g4_mem : ∀ h ∈ ([2, 3] : List Nat), ∀ k ∈ ([0, 1, 2] : List Nat),
    (19 - h - 2 * k, 37 - h - k, (0 : Int), (2, h) :: List.replicate k (0, 2)) ∈
      DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 4 := fun h hh k hk => by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, ?_⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl | rfl
  · left; simp only [List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; left; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; right; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
private lemma ftc_g6_tail_44 : (11, 31, (0 : Int), [(4, 0), (4, 0)]) ∈ ocTailBudgetList 6 := by
  unfold ocTailBudgetList; simp only [List.mem_append, List.mem_singleton, or_true]

/-- **Unconditional `B = 15 → attachedLeafCount D = 0`** on `m = 30`. -/
theorem b15_attachedLeafCount_eq_zero_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB15 : D.B = 15) :
    attachedLeafCount D = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨lf, _⟩ := ftc_leaf_cap_extract D hT hx
  have he0 : singleEarCount D = 0 :=
    (DiskCovering.N30.Lower.Residual.Frontend.Realization.cleanSingleEarLayout_of_ooo_empty D (unconditional_b15_ooo_empty D hT hB15).1).2
  have hnf : lf.fused = false := by
    by_contra ht; obtain ⟨kE, hkE, _⟩ := lf.hFused_ear (Bool.eq_true_of_not_eq_false ht)
    have : 0 < singleEarCount D := Finset.card_pos.mpr ⟨kE, hkE⟩; omega
  let c := lf.toItemNonfusedTax hnf
  have hF := ftc_m30_face_card D hm30
  rcases lf.hLen_range with h2 | h3
  · exact ftc_run_cap_list D hT (gid := 0) (nOrd := 13) (fRem := 39) (bonusMilli := 199) (by omega) [c]
      (Or.inl (by show (13, 39, (199 : Int), [(2, lf.hLen)]) ∈ _; rw [h2]; exact ftc_g0_mem_2))
      (by simp) (by simp)
      (fun a ha f hf b hb => by simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact c.htax_not_in f hf)
      (fun h => (h (by simp [ocGroupParams])).elim)
      (fun f hf => by
        have h' : f ∈ c.taxFaces := by simpa [ftcAllTax] using hf
        simpa [ftcTaxSumOf, h'] using c.htax_ub f h')
      (fun h => (h (by simp [ocGroupParams])).elim)
      (by simp [c, FtcLeafCap.toItemNonfusedTax, lf.hArc_card, h2, hB15])
      (by simp [c, FtcLeafCap.toItemNonfusedTax, lf.hFaces_card, h2]; omega)
      (by simp [c, FtcLeafCap.toItemNonfusedTax])
      (fun h => by simp [ocGroupParams] at h)
  · exact ftc_run_cap_list D hT (gid := 0) (nOrd := 12) (fRem := 38) (bonusMilli := 199) (by omega) [c]
      (Or.inl (by show (12, 38, (199 : Int), [(2, lf.hLen)]) ∈ _; rw [h3]; exact ftc_g0_mem_3))
      (by simp) (by simp)
      (fun a ha f hf b hb => by simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact c.htax_not_in f hf)
      (fun h => (h (by simp [ocGroupParams])).elim)
      (fun f hf => by
        have h' : f ∈ c.taxFaces := by simpa [ftcAllTax] using hf
        simpa [ftcTaxSumOf, h'] using c.htax_ub f h')
      (fun h => (h (by simp [ocGroupParams])).elim)
      (by simp [c, FtcLeafCap.toItemNonfusedTax, lf.hArc_card, h3, hB15])
      (by simp [c, FtcLeafCap.toItemNonfusedTax, lf.hFaces_card, h3]; omega)
      (by simp [c, FtcLeafCap.toItemNonfusedTax])
      (fun h => by simp [ocGroupParams] at h)

/-- **Unconditional `B = 16, e₁ ≥ 1 → attachedLeafCount D = 0`** on `m = 30`. -/
theorem b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16) (he1 : 1 ≤ singleEarCount D) :
    attachedLeafCount D = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨lf, _⟩ := ftc_leaf_cap_extract D hT hx
  have ⟨hq0, he1_eq⟩ : quadCapCount D = 0 ∧ singleEarCount D = 1 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨h18, _⟩
    · rcases hB with ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · omega
  have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
  have hF := ftc_m30_face_card D hm30
  cases hfus : lf.fused with
  | true =>
    obtain ⟨kE, hkE, _, hkIn, hpkIn, _⟩ := lf.hFused_ear hfus
    have hse_eq : singleEarIndices D = {kE} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hkE, fun k' hk' =>
        Finset.card_le_one.mp (show (singleEarIndices D).card ≤ 1 by unfold singleEarCount at he1_eq; omega) k' hk' kE hkE⟩
    let c := lf.toItemFused hfus
    exact ftc_run_cap_list D hT (gid := 2) (nOrd := 13) (fRem := 37) (bonusMilli := 0) (by omega) [c]
      (Or.inr ftc_g2_tail_mem)
      (by simp) (by simp) (by simp [c, FtcLeafCap.toItemFused]) (fun _ => by simp [c, FtcLeafCap.toItemFused])
      (by simp [c, ftcAllTax, FtcLeafCap.toItemFused]) (fun _ => by simp [c, FtcLeafCap.toItemFused])
      (by simp [c, FtcLeafCap.toItemFused, lf.hArc_card, lf.hLen_fused hfus, hB16])
      (by simp [c, FtcLeafCap.toItemFused, lf.hFaces_card, lf.hLen_fused hfus]; omega)
      (by simp [c, FtcLeafCap.toItemFused])
      (fun _ => ftc_rem_inj_of_ears_covered D [c] fun k hk j hj => by
        rw [hraw_eq, hse_eq, Finset.mem_singleton] at hk; subst hk
        refine ftc_mem_allArc.mpr ⟨c, List.mem_cons_self, ?_⟩
        rcases hj with rfl | rfl <;> assumption)
  | false =>
    obtain ⟨kE, hkE⟩ := Finset.card_pos.mp (show 0 < (singleEarIndices D).card from he1)
    have hse_eq : singleEarIndices D = {kE} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hkE, fun k' hk' =>
        Finset.card_le_one.mp (show (singleEarIndices D).card ≤ 1 by unfold singleEarCount at he1_eq; omega) k' hk' kE hkE⟩
    obtain ⟨ear, hek⟩ := ftc_ear_cap_extract D hT (Finset.mem_filter.mp hkE).2
    let eI := ear.toItem1; let cE := eI.1; let cL := lf.toItemNonfused hfus
    have hdisjEL := ftc_ear_disjoint_leaf D ear lf (Or.inl hfus)
    obtain ⟨fB, hfB_eq, hfa, hfn, hfB_ne⟩ := eI.2.2.2.2.2
    have hfB_not_L : fB ∉ lf.faces := ftc_ear_backFace_not_in_leaf D ear lf hfus hfB_ne hfa hfn
    exact ftc_run_cap_list D hT (gid := 2) (nOrd := 14 - lf.hLen) (fRem := 39 - lf.hLen) (bonusMilli := 0) (by omega) [cE, cL]
      (Or.inl (by
        have hh : lf.hLen ∈ ([2, 3] : List Nat) := by rcases lf.hLen_range with h | h <;> simp [h]
        simpa only [List.map_cons, List.map_nil, cE, cL, eI.2.1, eI.2.2.1, FtcLeafCap.toItemNonfused] using ftc_g2_mem lf.hLen hh))
      (by simp [cE, cL, eI.2.2.2.1, FtcLeafCap.toItemNonfused, hdisjEL.1])
      (by simp [cE, cL, eI.2.2.2.2.1, FtcLeafCap.toItemNonfused, hdisjEL.2])
      (fun a ha f hf b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl
        · rw [hfB_eq, Finset.mem_singleton] at hf; rw [hf]
          rcases hb with rfl | rfl
          · exact cE.htax_not_in fB (by rw [hfB_eq]; simp)
          · exact hfB_not_L
        · simp [cL, FtcLeafCap.toItemNonfused] at hf)
      (fun _ => by simp [cL, FtcLeafCap.toItemNonfused])
      (fun f hf => by
        have h' : f ∈ cE.taxFaces := by simpa [ftcAllTax, cL, FtcLeafCap.toItemNonfused] using hf
        simpa [ftcTaxSumOf, h', cL, FtcLeafCap.toItemNonfused] using cE.htax_ub f h')
      (fun _ c hc f hf j => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact cE.htax_disj_bEF (by rw [eI.2.1]; decide) f hf j
        · simp [cL, FtcLeafCap.toItemNonfused] at hf)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cE, cL, eI,
            FtcEarCap.toItem1, FtcLeafCap.toItemNonfused, ear.hArc_card, lf.hArc_card, hB16]
          rcases lf.hLen_range with h2 | h3 <;> omega)
      (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cE, cL, eI,
          FtcEarCap.toItem1, FtcLeafCap.toItemNonfused, ear.hFaces_card, lf.hFaces_card]
        rcases lf.hLen_range with h2 | h3 <;> omega)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cE, cL, eI,
            FtcEarCap.toItem1, FtcLeafCap.toItemNonfused]; norm_num)
      (fun _ => ftc_rem_inj_of_ears_covered D [cE, cL] fun k hk j hj => by
        rw [hraw_eq, hse_eq, Finset.mem_singleton] at hk; subst hk
        refine ftc_mem_allArc.mpr ⟨cE, List.mem_cons_self, ?_⟩
        rw [eI.2.2.2.1, ear.hArc_eq, hek]; rcases hj with rfl | rfl <;> simp)

private lemma ftc_dp_two_extract (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hc2 : 2 ≤ doublePocketCount D) :
    ∃ (dp1 dp2 : FtcDpCap D),
      Disjoint dp1.arc dp2.arc ∧ Disjoint dp1.faces dp2.faces ∧ dp1.g2 ≠ dp2.g2 := by
  obtain ⟨capOf, _, hdisj⟩ := ftc_all_dp_caps_extract D hT hm30
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp (show 1 < (doublePocketEdges D).card by unfold doublePocketCount at hc2; omega)
  exact ⟨capOf e1 he1, capOf e2 he2, hdisj e1 he1 e2 he2 hne⟩

private lemma ftc_dp_two_m_mem {D : RadialStrictVoronoiCover 30 radius} (dp : FtcDpCap D) :
    min dp.m 6 = 1 ∨ min dp.m 6 = 2 ∨ min dp.m 6 = 3 ∨ min dp.m 6 = 4 ∨ min dp.m 6 = 5 ∨ min dp.m 6 = 6 := by
  have := dp.hm1; omega

private lemma ftc_mem_one_to_six (m : ℕ) (hm : 1 ≤ m) :
    min m 6 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by
  have : min m 6 = 1 ∨ min m 6 = 2 ∨ min m 6 = 3 ∨ min m 6 = 4 ∨ min m 6 = 5 ∨ min m 6 = 6 := by omega
  rcases this with h | h | h | h | h | h <;> simp [h]

private lemma ftc_mem_two_to_three {h : ℕ} (hr : h = 2 ∨ h = 3) : h ∈ ([2, 3] : List ℕ) := by
  rcases hr with rfl | rfl <;> simp

private lemma ftc_ear_disj_dp_of_bEF_not (D : RadialStrictVoronoiCover 30 radius)
    (e : FtcEarCap D) (dp : FtcDpCap D) (hn : boundaryEdgeFace D e.kEar ∉ dp.faces) :
    Disjoint e.toItem0.arc dp.arc ∧ Disjoint e.toItem0.faces dp.faces :=
  ftc_ear_disjoint_dp D e dp hn

private lemma ftc_ear_list_disj_dp (D : RadialStrictVoronoiCover 30 radius)
    (es : List (FtcEarCap D)) (dp : FtcDpCap D)
    (hn : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp.faces) :
    (∀ c ∈ es.map FtcEarCap.toItem0, Disjoint dp.arc c.arc) ∧
    (∀ c ∈ es.map FtcEarCap.toItem0, Disjoint dp.faces c.faces) :=
  ⟨fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact (ftc_ear_disjoint_dp D e dp (hn e he)).1.symm,
   fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact (ftc_ear_disjoint_dp D e dp (hn e he)).2.symm⟩

private lemma ftc_ear_list_disj_leaf (D : RadialStrictVoronoiCover 30 radius)
    (es : List (FtcEarCap D)) (lf : FtcLeafCap D)
    (hn : ∀ e ∈ es, lf.fused = false ∨ lf.kEarOpt ≠ some e.kEar) :
    (∀ c ∈ es.map FtcEarCap.toItem0, Disjoint lf.arc c.arc) ∧
    (∀ c ∈ es.map FtcEarCap.toItem0, Disjoint lf.faces c.faces) :=
  ⟨fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact (ftc_ear_disjoint_leaf D e lf (hn e he)).1.symm,
   fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact (ftc_ear_disjoint_leaf D e lf (hn e he)).2.symm⟩

private lemma ftc_ear_bEF_in_dp_imp_arc (D : RadialStrictVoronoiCover 30 radius)
    (dp : FtcDpCap D) {k : Fin D.B} (hk : isSingleEar D k)
    (hmem : boundaryEdgeFace D k ∈ dp.faces) {j : Fin D.B} (hj : j = boundaryPrev D k ∨ j = k) :
    j ∈ dp.arc := by
  by_contra hnot
  have heq : boundaryEdgeFace D j = boundaryEdgeFace D k := by rcases hj with rfl | rfl; exact hk.1; rfl
  have hB := dp.hmB
  let t := (j.val + D.B - dp.a.val) % D.B
  have htlt : t < D.B := Nat.mod_lt _ (by have := seven_le_boundary D; omega)
  have hteq : ownerStep D t dp.a = j := by
    rw [ownerStep_eq_boundaryShift]; apply Fin.ext
    change (dp.a.val + t) % D.B = j.val
    dsimp only [t]; have h1a := dp.a.isLt; have h2j := j.isLt
    have hmod : (dp.a.val + (j.val + D.B - dp.a.val) % D.B) % D.B =
        (dp.a.val + (j.val + D.B - dp.a.val)) % D.B := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod, show dp.a.val + (j.val + D.B - dp.a.val) = j.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h2j]
  have htge : dp.m ≤ t := by
    by_contra hlt; exact hnot (by rw [dp.hArc_eq]; exact Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, hteq⟩)
  have hsub := dp.hOut_not ⟨t - dp.m, by omega⟩
  rw [show dp.m + (t - dp.m) = t by omega, hteq] at hsub
  exact hsub (heq.symm ▸ hmem)

/-- **Unconditional `B = 18, e₁ ≥ 1 → attachedLeafCount D = 0`** on `m = 30`. -/
theorem b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (he1 : 1 ≤ singleEarCount D) :
    attachedLeafCount D = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨lf, _⟩ := ftc_leaf_cap_extract D hT hx
  have ⟨hq0, he1_le3⟩ : quadCapCount D = 0 ∧ singleEarCount D ≤ 3 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨_, he0, _⟩
    · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ <;> omega
    · omega
  have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
  have hF := ftc_m30_face_card D hm30
  cases hfus : lf.fused with
  | true =>
    obtain ⟨kE0, hkE0, hopt0, hkIn, hpkIn, _⟩ := lf.hFused_ear hfus
    let remEars := (singleEarIndices D).erase kE0
    have hrem_le2 : remEars.card ≤ 2 := by
      have hc := Finset.card_erase_of_mem hkE0; dsimp only [remEars]; unfold singleEarCount at he1_le3; omega
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT remEars (Finset.erase_subset _ _)
    let cL := lf.toItemFused hfus
    let cs := es.map FtcEarCap.toItem0
    have hne_opt : ∀ e ∈ es, lf.fused = false ∨ lf.kEarOpt ≠ some e.kEar := fun e he =>
      Or.inr (by rw [hopt0]; intro h; exact (Finset.mem_erase.mp (hmem e he)).1 (Option.some.inj h).symm)
    have hdisjE := ftc_ear_list_disj_leaf D es lf hne_opt
    have hpwE := ftc_ear_list_pw_disj D es hpw
    have hsumE := ftc_ear_list_sums D es
    have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 := by omega
    exact ftc_run_cap_list D hT (gid := 3) (nOrd := 15 - 2 * es.length) (fRem := 35 - es.length)
      (bonusMilli := 0) (by omega) (cL :: cs)
      (Or.inr (by
        have hk : es.length ∈ ([0, 1, 2] : List Nat) := by rcases hlen_c with h | h | h <;> simp [h]
        simpa only [List.map_cons, cL, cs, FtcLeafCap.toItemFused, hsumE.2.2.2.2] using ftc_g3_tail_mem es.length hk))
      (List.pairwise_cons.mpr ⟨hdisjE.1, hpwE.1⟩)
      (List.pairwise_cons.mpr ⟨hdisjE.2, hpwE.2⟩)
      (fun a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemFused] at hf
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
      (fun _ => List.pairwise_cons.mpr ⟨by simp [cL, FtcLeafCap.toItemFused],
        List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩)
      (fun f hf => by
        exfalso; obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hf
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemFused] at hfa
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hfa)
      (fun _ a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemFused] at hf
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemFused, lf.hArc_card, lf.hLen_fused hfus, hB18]
          rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemFused, lf.hFaces_card, lf.hLen_fused hfus]
          rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemFused]
          rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
      (fun _ => ftc_rem_inj_of_ears_covered D (cL :: cs) fun k hk j hj => by
        rw [hraw_eq] at hk
        by_cases hk0 : k = kE0
        · subst hk0; exact ftc_mem_allArc.mpr ⟨cL, List.mem_cons_self, by rcases hj with rfl | rfl <;> assumption⟩
        · obtain ⟨e, he, rfl⟩ := hcov k (Finset.mem_erase.mpr ⟨hk0, hk⟩)
          exact ftc_mem_allArc.mpr ⟨e.toItem0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩),
            by simp only [FtcEarCap.toItem0, e.hArc_eq]; rcases hj with rfl | rfl <;> simp⟩)
  | false =>
    obtain ⟨kE0, hkE0⟩ := Finset.card_pos.mp (show 0 < (singleEarIndices D).card from he1)
    let remEars := (singleEarIndices D).erase kE0
    have hrem_le2 : remEars.card ≤ 2 := by
      have hc := Finset.card_erase_of_mem hkE0; dsimp only [remEars]; unfold singleEarCount at he1_le3; omega
    obtain ⟨ear0, hek0⟩ := ftc_ear_cap_extract D hT (Finset.mem_filter.mp hkE0).2
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT remEars (Finset.erase_subset _ _)
    let eI := ear0.toItem1; let c0 := eI.1; let cs := es.map FtcEarCap.toItem0; let cL := lf.toItemNonfused hfus
    obtain ⟨fB, hfB_eq, hfa, hfn, hfB_ne⟩ := eI.2.2.2.2.2
    have hdisj0L := ftc_ear_disjoint_leaf D ear0 lf (Or.inl hfus)
    have hdisj0E : ∀ c ∈ cs, Disjoint c0.arc c.arc ∧ Disjoint c0.faces c.faces := fun c hc => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      have hneK : ear0.kEar ≠ e.kEar := by rw [hek0]; exact (Finset.mem_erase.mp (hmem e he)).1.symm
      rw [eI.2.2.2.1, eI.2.2.2.2.1]; exact ftc_ear_disjoint_ear D ear0 e hneK
    have hdisjEL := ftc_ear_list_disj_leaf D es lf (fun _ _ => Or.inl hfus)
    have hpwE := ftc_ear_list_pw_disj D es hpw
    have hsumE := ftc_ear_list_sums D es
    have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 := by omega
    exact ftc_run_cap_list D hT (gid := 3)
      (nOrd := 16 - lf.hLen - 2 * es.length) (fRem := 37 - lf.hLen - es.length) (bonusMilli := 0) (by omega)
      (c0 :: (cs ++ [cL]))
      (Or.inl (by
        have hmap : (c0 :: (cs ++ [cL])).map (fun c => (c.ck, c.m)) =
            (1, 2) :: (List.replicate es.length (0, 2) ++ [(2, lf.hLen)]) := by
          simp [c0, cs, cL, eI.2.1, eI.2.2.1, hsumE.2.2.2.2, FtcLeafCap.toItemNonfused]
        rw [hmap]
        have hh : lf.hLen ∈ ([2, 3] : List Nat) := by rcases lf.hLen_range with h | h <;> simp [h]
        have hk : es.length ∈ ([0, 1, 2] : List Nat) := by rcases hlen_c with h | h | h <;> simp [h]
        exact ftc_g3_mem lf.hLen hh es.length hk))
      (List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_append.mp hc with hcs | hcl
          · exact (hdisj0E c hcs).1
          · rw [List.mem_singleton.mp hcl]; exact eI.2.2.2.1 ▸ hdisj0L.1,
        List.pairwise_append.mpr ⟨hpwE.1, by simp, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact (hdisjEL.1 a ha).symm⟩⟩)
      (List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_append.mp hc with hcs | hcl
          · exact (hdisj0E c hcs).2
          · rw [List.mem_singleton.mp hcl]; exact eI.2.2.2.2.1 ▸ hdisj0L.2,
        List.pairwise_append.mpr ⟨hpwE.2, by simp, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact (hdisjEL.2 a ha).symm⟩⟩)
      (fun a ha f hf b hb => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · rw [hfB_eq, Finset.mem_singleton] at hf; rw [hf]
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact c0.htax_not_in fB (by rw [hfB_eq]; simp)
          · rcases List.mem_append.mp hb' with hcs | hcl
            · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hcs
              simp only [FtcEarCap.toItem0, e.hFaces_eq, Finset.mem_singleton]
              exact (c0.htax_disj_bEF (by rw [eI.2.1]; decide) fB (by rw [hfB_eq]; simp) e.kEar).symm
            · rw [List.mem_singleton.mp hcl]
              exact ftc_ear_backFace_not_in_leaf D ear0 lf hfus hfB_ne hfa hfn
        · rcases List.mem_append.mp ha' with hcs | hcl
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hcs; simp [FtcEarCap.toItem0] at hf
          · rw [List.mem_singleton.mp hcl] at hf; simp [cL, FtcLeafCap.toItemNonfused] at hf)
      (fun _ => List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_append.mp hc with hcs | hcl
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hcs; simp [FtcEarCap.toItem0]
          · rw [List.mem_singleton.mp hcl]; simp [cL, FtcLeafCap.toItemNonfused],
        List.pairwise_append.mpr ⟨List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0]),
          by simp, fun a ha b hb => by
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha; simp [FtcEarCap.toItem0]⟩⟩)
      (fun f hf => by
        have hnot_tail : ∀ a ∈ cs ++ [cL], f ∉ a.taxFaces := fun a ha => by
          rcases List.mem_append.mp ha with hcs | hcl
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hcs; simp [FtcEarCap.toItem0]
          · rw [List.mem_singleton.mp hcl]; simp [cL, FtcLeafCap.toItemNonfused]
        have hf0 : f ∈ c0.taxFaces := by
          rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hfa
          · exact (hnot_tail a ha' hfa).elim
        have hsum_zero : ftcTaxSumOf (cs ++ [cL]) f = 0 :=
          ftc_taxSumOf_zero_of_notMem _ fun hm => by
            obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hm; exact hnot_tail a ha hfa
        simpa [ftcTaxSumOf, hf0, hsum_zero] using c0.htax_ub f hf0)
      (fun _ a ha f hf j => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact c0.htax_disj_bEF (by rw [eI.2.1]; decide) f hf j
        · rcases List.mem_append.mp ha' with hcs | hcl
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hcs; simp [FtcEarCap.toItem0] at hf
          · rw [List.mem_singleton.mp hcl] at hf; simp [cL, FtcLeafCap.toItemNonfused] at hf)
      (by
        simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil,
          c0, cL, eI, FtcEarCap.toItem1, FtcLeafCap.toItemNonfused, ear0.hArc_card, lf.hArc_card, hB18]
        rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
            show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
        rcases lf.hLen_range with h2 | h3 <;> omega)
      (by
        simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil,
          c0, cL, eI, FtcEarCap.toItem1, FtcLeafCap.toItemNonfused, ear0.hFaces_card, lf.hFaces_card]
        rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
            show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
        rcases lf.hLen_range with h2 | h3 <;> omega)
      (by
        simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil,
          c0, cL, eI, FtcEarCap.toItem1, FtcLeafCap.toItemNonfused]
        rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
      (fun _ => ftc_rem_inj_of_ears_covered D (c0 :: (cs ++ [cL])) fun k hk j hj => by
        rw [hraw_eq] at hk
        by_cases hk0 : k = kE0
        · subst hk0; exact ftc_mem_allArc.mpr ⟨c0, List.mem_cons_self, by
            rw [eI.2.2.2.1, ear0.hArc_eq, hek0]; rcases hj with rfl | rfl <;> simp⟩
        · obtain ⟨e, he, rfl⟩ := hcov k (Finset.mem_erase.mpr ⟨hk0, hk⟩)
          exact ftc_mem_allArc.mpr ⟨e.toItem0, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)),
            by simp only [FtcEarCap.toItem0, e.hArc_eq]; rcases hj with rfl | rfl <;> simp⟩)

/-- **Unconditional `B = 19 → attachedLeafCount D = 0`** on `m = 30`. -/
theorem b19_attachedLeafCount_eq_zero_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB19 : D.B = 19) :
    attachedLeafCount D = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨lf, _⟩ := ftc_leaf_cap_extract D hT hx
  have ⟨hq0, he1_le2⟩ : quadCapCount D = 0 ∧ singleEarCount D ≤ 2 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨h18, _⟩
    · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ <;> omega
    · omega
  have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
  have hF := ftc_m30_face_card D hm30
  cases hfus : lf.fused with
  | true =>
    obtain ⟨kE0, hkE0, hopt0, hkIn, hpkIn, _⟩ := lf.hFused_ear hfus
    let remEars := (singleEarIndices D).erase kE0
    have hrem_le1 : remEars.card ≤ 1 := by
      have hc := Finset.card_erase_of_mem hkE0; dsimp only [remEars]; unfold singleEarCount at he1_le2; omega
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT remEars (Finset.erase_subset _ _)
    let cL := lf.toItemFused hfus; let cs := es.map FtcEarCap.toItem0
    have hdisjE := ftc_ear_list_disj_leaf D es lf (fun e he =>
      Or.inr (by rw [hopt0]; intro h; exact (Finset.mem_erase.mp (hmem e he)).1 (Option.some.inj h).symm))
    have hpwE := ftc_ear_list_pw_disj D es hpw
    have hsumE := ftc_ear_list_sums D es
    have hlen_c : es.length = 0 ∨ es.length = 1 := by omega
    exact ftc_run_cap_list D hT (gid := 4) (nOrd := 16 - 2 * es.length) (fRem := 34 - es.length)
      (bonusMilli := 0) (by omega) (cL :: cs)
      (Or.inr (by
        have hk : es.length ∈ ([0, 1] : List Nat) := by rcases hlen_c with h | h <;> simp [h]
        simpa only [List.map_cons, cL, cs, FtcLeafCap.toItemFused, hsumE.2.2.2.2] using ftc_g4_tail_mem es.length hk))
      (List.pairwise_cons.mpr ⟨hdisjE.1, hpwE.1⟩)
      (List.pairwise_cons.mpr ⟨hdisjE.2, hpwE.2⟩)
      (fun a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemFused] at hf
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
      (fun _ => List.pairwise_cons.mpr ⟨by simp [cL, FtcLeafCap.toItemFused],
        List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩)
      (fun f hf => by
        exfalso; obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hf
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemFused] at hfa
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hfa)
      (fun _ a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemFused] at hf
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemFused, lf.hArc_card, lf.hLen_fused hfus, hB19]
          rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemFused, lf.hFaces_card, lf.hLen_fused hfus]
          rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemFused]
          rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
      (fun _ => ftc_rem_inj_of_ears_covered D (cL :: cs) fun k hk j hj => by
        rw [hraw_eq] at hk
        by_cases hk0 : k = kE0
        · subst hk0; exact ftc_mem_allArc.mpr ⟨cL, List.mem_cons_self, by rcases hj with rfl | rfl <;> assumption⟩
        · obtain ⟨e, he, rfl⟩ := hcov k (Finset.mem_erase.mpr ⟨hk0, hk⟩)
          exact ftc_mem_allArc.mpr ⟨e.toItem0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩),
            by simp only [FtcEarCap.toItem0, e.hArc_eq]; rcases hj with rfl | rfl <;> simp⟩)
  | false =>
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT (singleEarIndices D) (Finset.Subset.refl _)
    let cL := lf.toItemNonfused hfus; let cs := es.map FtcEarCap.toItem0
    have hdisjE := ftc_ear_list_disj_leaf D es lf (fun _ _ => Or.inl hfus)
    have hpwE := ftc_ear_list_pw_disj D es hpw
    have hsumE := ftc_ear_list_sums D es
    have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 := by unfold singleEarCount at he1_le2; omega
    exact ftc_run_cap_list D hT (gid := 4)
      (nOrd := 19 - lf.hLen - 2 * es.length) (fRem := 37 - lf.hLen - es.length) (bonusMilli := 0) (by omega)
      (cL :: cs)
      (Or.inl (by
        have hmap : (cL :: cs).map (fun c => (c.ck, c.m)) = (2, lf.hLen) :: List.replicate es.length (0, 2) := by
          simp [cL, cs, hsumE.2.2.2.2, FtcLeafCap.toItemNonfused]
        rw [hmap]
        have hh : lf.hLen ∈ ([2, 3] : List Nat) := by rcases lf.hLen_range with h | h <;> simp [h]
        have hk : es.length ∈ ([0, 1, 2] : List Nat) := by rcases hlen_c with h | h | h <;> simp [h]
        exact ftc_g4_mem lf.hLen hh es.length hk))
      (List.pairwise_cons.mpr ⟨hdisjE.1, hpwE.1⟩)
      (List.pairwise_cons.mpr ⟨hdisjE.2, hpwE.2⟩)
      (fun a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemNonfused] at hf
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
      (fun _ => List.pairwise_cons.mpr ⟨by simp [cL, FtcLeafCap.toItemNonfused],
        List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩)
      (fun f hf => by
        exfalso; obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hf
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemNonfused] at hfa
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hfa)
      (fun _ a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [cL, FtcLeafCap.toItemNonfused] at hf
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemNonfused, lf.hArc_card, hB19]
          rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
          rcases lf.hLen_range with h2 | h3 <;> omega)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemNonfused, lf.hFaces_card]
          rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
          rcases lf.hLen_range with h2 | h3 <;> omega)
      (by simp only [List.map_cons, List.sum_cons, cL, FtcLeafCap.toItemNonfused]
          rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
      (fun _ => ftc_rem_inj_of_ears_covered D (cL :: cs) fun k hk j hj => by
        rw [hraw_eq] at hk
        obtain ⟨e, he, rfl⟩ := hcov k hk
        exact ftc_mem_allArc.mpr ⟨e.toItem0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩),
          by simp only [FtcEarCap.toItem0, e.hArc_eq]; rcases hj with rfl | rfl <;> simp⟩)

private lemma ftc_g1_dp2 : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (16 - m1 - m2, 32 - m1 - m2, (360 : Int), [(3, m1), (3, m2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 1 := fun m1 h1 m2 h2 =>
  List.mem_flatMap.mpr ⟨m1, h1, List.mem_map.mpr ⟨m2, h2, rfl⟩⟩
private lemma ftc_g3_dp2 : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (17 - m1 - m2, 31 - m1 - m2, (360 : Int), [(3, m1), (3, m2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 3 := fun m1 h1 m2 h2 =>
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨m1, h1, List.mem_map.mpr ⟨m2, h2, rfl⟩⟩)
private lemma ftc_g4_dp2 : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (18 - m1 - m2, 30 - m1 - m2, (360 : Int), [(3, m1), (3, m2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 4 := fun m1 h1 m2 h2 =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m1, h1, List.mem_map.mpr ⟨m2, h2, rfl⟩⟩))
private lemma ftc_g4_dp1 : ∀ m ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ k ∈ ([0, 1, 2] : List Nat),
    (19 - m - 2 * k, 34 - m - k, (180 : Int), (3, m) :: List.replicate k (0, 2)) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 4 := fun m hm k hk => by
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hm, ?_⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl | rfl
  · left; simp only [List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; left; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; right; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
private lemma ftc_g5_dp2 : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (14 - m1 - m2, 31 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 5 := fun m1 h1 m2 h2 =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m1, h1, List.mem_map.mpr ⟨m2, h2, rfl⟩⟩))
private lemma ftc_g5_ldp : ∀ h ∈ ([2, 3] : List Nat), ∀ m ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (16 - h - m, 35 - h - m, (180 : Int), [(2, h), (3, m)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 5 := fun h hh m hm =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, List.mem_map.mpr ⟨m, hm, rfl⟩⟩))
private lemma ftc_g6_dp2_1 : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (15 - m1 - m2, 30 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 6 := fun m1 h1 m2 h2 =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m1, h1, List.mem_map.mpr ⟨m2, h2, rfl⟩⟩)))
private lemma ftc_g6_dp2_t : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (13 - m1 - m2, 29 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2), (0, 2)]) ∈ ocTailBudgetList 6 := fun m1 h1 m2 h2 =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m1, h1, List.mem_map.mpr ⟨m2, h2, rfl⟩⟩)))))
private lemma ftc_g6_ldp_0 : ∀ h ∈ ([2, 3] : List Nat), ∀ m ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (17 - h - m, 34 - h - m, (180 : Int), [(2, h), (3, m)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 6 := fun h hh m hm =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, List.mem_map.mpr ⟨m, hm, rfl⟩⟩)))
private lemma ftc_g6_ldp_t : ∀ h ∈ ([2, 3] : List Nat), ∀ m ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ k ∈ ([1, 2] : List Nat),
    (17 - h - m - 2 * k, 34 - h - m - k, (180 : Int), (2, h) :: (3, m) :: List.replicate k (0, 2)) ∈ ocTailBudgetList 6 := fun h hh m hm k hk => by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, List.mem_flatMap.mpr ⟨m, hm, ?_⟩⟩)))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl
  · left; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
private lemma ftc_g6_ll_0 : ∀ h1 ∈ ([2, 3] : List Nat), ∀ h2 ∈ ([2, 3] : List Nat),
    (17 - h1 - h2, 37 - h1 - h2, (0 : Int), [(2, h1), (2, h2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 6 := fun h1 h1m h2 h2m =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h1, h1m, List.mem_map.mpr ⟨h2, h2m, rfl⟩⟩))
private lemma ftc_g6_ll_t : ∀ h1 ∈ ([2, 3] : List Nat), ∀ h2 ∈ ([2, 3] : List Nat), ∀ k ∈ ([1, 2] : List Nat),
    (17 - h1 - h2 - 2 * k, 37 - h1 - h2 - k, (0 : Int), (2, h1) :: (2, h2) :: List.replicate k (0, 2)) ∈ ocTailBudgetList 6 := fun h1 h1m h2 h2m k hk => by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h1, h1m, List.mem_flatMap.mpr ⟨h2, h2m, ?_⟩⟩))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl
  · left; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
private lemma ftc_g6_fl_t : ∀ h ∈ ([2, 3] : List Nat), ∀ k ∈ ([0, 1] : List Nat),
    (14 - h - 2 * k, 34 - h - k, (0 : Int), (4, 0) :: (2, h) :: List.replicate k (0, 2)) ∈ ocTailBudgetList 6 := fun h hh k hk => by
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, ?_⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl
  · left; simp only [List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
private lemma ftc_g7_dp2_1 : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (16 - m1 - m2, 29 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 7 := fun m1 h1 m2 h2 =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m1, h1, List.mem_flatMap.mpr ⟨m2, h2, List.mem_cons_self⟩⟩))
private lemma ftc_g7_dp2_q : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (15 - m1 - m2, 28 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 3)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 7 := fun m1 h1 m2 h2 =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m1, h1, List.mem_flatMap.mpr ⟨m2, h2, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩))
private lemma ftc_g7_dp2_t : ∀ m1 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ m2 ∈ ([1, 2, 3, 4, 5, 6] : List Nat), ∀ k ∈ ([2, 3] : List Nat),
    (18 - m1 - m2 - 2 * k, 30 - m1 - m2 - k, (360 : Int), (3, m1) :: (3, m2) :: List.replicate k (0, 2)) ∈ ocTailBudgetList 7 := fun m1 h1 m2 h2 k hk => by
  refine List.mem_flatMap.mpr ⟨m1, h1, List.mem_flatMap.mpr ⟨m2, h2, ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  rcases hk with rfl | rfl
  · left; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
  · right; simp only [List.replicate_succ, List.replicate_zero, Prod.mk.injEq, and_true]; exact ⟨by omega, by omega⟩
private lemma ftc_g7_ldp : ∀ h ∈ ([2, 3] : List Nat), ∀ m ∈ ([1, 2, 3, 4, 5, 6] : List Nat),
    (18 - h - m, 33 - h - m, (180 : Int), [(2, h), (3, m)]) ∈ DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocGroupBudgetList 7 := fun h hh m hm =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, List.mem_map.mpr ⟨m, hm, rfl⟩⟩))

/-- **Unconditional `B = 19 → doublePocketCount D = 0`** on `m = 30`. -/
theorem b19_doublePocketCount_eq_zero_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB19 : D.B = 19) :
    doublePocketCount D = 0 := by
  by_contra hne
  obtain ⟨capOf, _, _⟩ := ftc_all_dp_caps_extract D hT hm30
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  let dp := capOf e0 he0
  have ⟨hq0, he1_le2⟩ : quadCapCount D = 0 ∧ singleEarCount D ≤ 2 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨h18, _⟩
    · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ <;> omega
    · omega
  have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
  have hF := ftc_m30_face_card D hm30
  let remEars := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∉ dp.faces)
  have hrem_le2 : remEars.card ≤ 2 := (Finset.card_filter_le _ _).trans he1_le2
  obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT remEars (Finset.filter_subset _ _)
  let cD := dp.toItem hT; let cs := es.map FtcEarCap.toItem0
  have hdisjE := ftc_ear_list_disj_dp D es dp fun e he => (Finset.mem_filter.mp (hmem e he)).2
  have hpwE := ftc_ear_list_pw_disj D es hpw
  have hsumE := ftc_ear_list_sums D es
  have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 := by omega
  have hm := dp.hm1; have hm9 := dp.hm9
  exact ftc_run_cap_list D hT (gid := 4)
    (nOrd := 19 - min dp.m 6 - 2 * es.length) (fRem := 34 - min dp.m 6 - es.length) (bonusMilli := 180) (by omega)
    (cD :: cs)
    (Or.inl (by
      have hmap : (cD :: cs).map (fun c => (c.ck, c.m)) = (3, min dp.m 6) :: List.replicate es.length (0, 2) := by
        simp [cD, cs, hsumE.2.2.2.2, FtcDpCap.toItem]
      rw [hmap]
      have hk : es.length ∈ ([0, 1, 2] : List Nat) := by rcases hlen_c with h | h | h <;> simp [h]
      exact ftc_g4_dp1 (min dp.m 6) (ftc_mem_one_to_six dp.m hm) es.length hk))
    (List.pairwise_cons.mpr ⟨hdisjE.1, hpwE.1⟩)
    (List.pairwise_cons.mpr ⟨hdisjE.2, hpwE.2⟩)
    (fun a ha f hf b hb => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp only [cD, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact dp.hg2_not_in
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb'; exact ftc_dp_g2_not_in_nondeep D dp e.hNoDeep
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
    (fun _ => List.pairwise_cons.mpr ⟨fun c hc => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; simp [FtcEarCap.toItem0],
      List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩)
    (fun f hf => by
      have hnot_tail : ∀ a ∈ cs, f ∉ a.taxFaces := fun a ha => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha; simp [FtcEarCap.toItem0]
      have hf0 : f ∈ cD.taxFaces := by
        rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hfa
        · exact (hnot_tail a ha' hfa).elim
      have hsz : ftcTaxSumOf cs f = 0 := ftc_taxSumOf_zero_of_notMem _ fun hm => by
        obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hm; exact hnot_tail a ha hfa
      simpa [ftcTaxSumOf, hf0, hsz] using cD.htax_ub f hf0)
    (fun _ a ha f hf j => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact cD.htax_disj_bEF (by simp [cD, FtcDpCap.toItem]) f hf j
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'; simp [FtcEarCap.toItem0] at hf)
    (by simp only [List.map_cons, List.sum_cons, cD, FtcDpCap.toItem, dp.hArc_card, hB19]
        rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
            show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
    (by have := dp.hFaces_card
        simp only [List.map_cons, List.sum_cons, cD, FtcDpCap.toItem]
        rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
            show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
    (by simp only [List.map_cons, List.sum_cons, cD, FtcDpCap.toItem]
        rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
    (fun _ => ftc_rem_inj_of_ears_covered D (cD :: cs) fun k hk j hj => by
      rw [hraw_eq] at hk
      by_cases hIn : boundaryEdgeFace D k ∈ dp.faces
      · exact ftc_mem_allArc.mpr ⟨cD, List.mem_cons_self, ftc_ear_bEF_in_dp_imp_arc D dp (Finset.mem_filter.mp hk).2 hIn hj⟩
      · obtain ⟨e, he, rfl⟩ := hcov k (Finset.mem_filter.mpr ⟨hk, hIn⟩)
        exact ftc_mem_allArc.mpr ⟨e.toItem0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩),
          by simp only [FtcEarCap.toItem0, e.hArc_eq]; rcases hj with rfl | rfl <;> simp⟩)

/-- **Clean shared runner for `dp1, dp2` + `es` (handles `gid ∈ {1, 3, 4, 5, 6, 7}` in 20 lines!)**. -/
private lemma ftc_dp_two_run (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {gid : ℕ} (hgid : gid < 8)
    (dp1 dp2 : FtcDpCap D) (hArcD : Disjoint dp1.arc dp2.arc)
    (hFaceD : Disjoint dp1.faces dp2.faces) (hg2ne : dp1.g2 ≠ dp2.g2)
    (es : List (FtcEarCap D)) (hpw : es.Pairwise fun a b => a.kEar ≠ b.kEar)
    (hE1 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp1.faces)
    (hE2 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp2.faces)
    (hMem : (D.B - min dp1.m 6 - min dp2.m 6 - 2 * es.length,
      48 - D.B - min dp1.m 6 - min dp2.m 6 - es.length, (360 : Int),
      (3, min dp1.m 6) :: (3, min dp2.m 6) :: List.replicate es.length (0, 2)) ∈ ocGroupBudgetList gid ∨
      (D.B - min dp1.m 6 - min dp2.m 6 - 2 * es.length,
      48 - D.B - min dp1.m 6 - min dp2.m 6 - es.length, (360 : Int),
      (3, min dp1.m 6) :: (3, min dp2.m 6) :: List.replicate es.length (0, 2)) ∈ ocTailBudgetList gid)
    (hInj : 2 ≤ (ocGroupParams gid).1 →
      ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
        j ∈ ftcAllArc D ((dp1.toItem hT) :: (dp2.toItem hT) :: es.map FtcEarCap.toItem0)) :
    False := by
  have hF := ftc_m30_face_card D hm30
  let c1 := dp1.toItem hT; let c2 := dp2.toItem hT; let cs := es.map FtcEarCap.toItem0
  have hD1 := ftc_ear_list_disj_dp D es dp1 hE1
  have hD2 := ftc_ear_list_disj_dp D es dp2 hE2
  have hpwE := ftc_ear_list_pw_disj D es hpw
  have hsumE := ftc_ear_list_sums D es
  have hm1 := dp1.hm1; have hm2 := dp2.hm1; have hm19 := dp1.hm9; have hm29 := dp2.hm9
  have hB15 : 15 ≤ D.B := (ftc_B_bounds D hT).1
  have hB19 : D.B ≤ 19 := (ftc_B_bounds D hT).2
  have hsum_arc_le : dp1.m + dp2.m + 2 * es.length ≤ D.B := by
    have hdisj : (c1 :: c2 :: cs).Pairwise fun a b => Disjoint a.arc b.arc :=
      List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'; exact hArcD; exact hD1.1 c hc',
        List.pairwise_cons.mpr ⟨hD2.1, hpwE.1⟩⟩
    have hle : (ftcAllArc D (c1 :: c2 :: cs)).card ≤ (Finset.univ : Finset (Fin D.B)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [ftc_allArc_card_sum _ hdisj, Finset.card_univ, Fintype.card_fin] at hle
    simp only [List.map_cons, List.sum_cons, c1, c2, cs, FtcDpCap.toItem, dp1.hArc_card, dp2.hArc_card, hsumE.1] at hle
    omega
  have hsum_face_le : (dp1.m + 5) + (dp2.m + 5) + es.length ≤ D.faces.card := by
    have hdisj : (c1 :: c2 :: cs).Pairwise fun a b => Disjoint a.faces b.faces :=
      List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'; exact hFaceD; exact hD1.2 c hc',
        List.pairwise_cons.mpr ⟨hD2.2, hpwE.2⟩⟩
    have hle : (ftcAllFaces D (c1 :: c2 :: cs)).card ≤ (Finset.univ : Finset D.Face).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [ftc_allFaces_card_sum _ hdisj, Finset.card_univ, Fintype.card_coe] at hle
    simp only [List.map_cons, List.sum_cons, c1, c2, cs, FtcDpCap.toItem, hsumE.2.1] at hle
    have := dp1.hFaces_card; have := dp2.hFaces_card; omega
  exact ftc_run_cap_list D hT hgid (c1 :: c2 :: cs)
    (by simpa [c1, c2, cs, FtcDpCap.toItem, hsumE.2.2.2.2] using hMem)
    (List.pairwise_cons.mpr ⟨fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'; exact hArcD; exact hD1.1 c hc',
      List.pairwise_cons.mpr ⟨hD2.1, hpwE.1⟩⟩)
    (List.pairwise_cons.mpr ⟨fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'; exact hFaceD; exact hD1.2 c hc',
      List.pairwise_cons.mpr ⟨hD2.2, hpwE.2⟩⟩)
    (fun a ha f hf b hb => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp only [c1, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact dp1.hg2_not_in
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · exact ftc_dp_g2_not_in_nondeep D dp1 dp2.hFaces_noDeep
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb''; exact ftc_dp_g2_not_in_nondeep D dp1 e.hNoDeep
      · rcases List.mem_cons.mp ha' with rfl | ha''
        · simp only [c2, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ftc_dp_g2_not_in_nondeep D dp2 dp1.hFaces_noDeep
          · rcases List.mem_cons.mp hb' with rfl | hb''
            · exact dp2.hg2_not_in
            · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb''; exact ftc_dp_g2_not_in_nondeep D dp2 e.hNoDeep
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
    (fun _ => List.pairwise_cons.mpr ⟨fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'
        · simpa [c1, c2, FtcDpCap.toItem] using hg2ne
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc'; simp [FtcEarCap.toItem0],
      List.pairwise_cons.mpr ⟨fun c hc => by
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; simp [FtcEarCap.toItem0],
        List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩⟩)
    (fun f hf => by
      have hnt : ∀ a ∈ cs, f ∉ a.taxFaces := fun a ha => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha; simp [FtcEarCap.toItem0]
      have hsz : ftcTaxSumOf cs f = 0 := ftc_taxSumOf_zero_of_notMem _ fun hm => by
        obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hm; exact hnt a ha hfa
      by_cases h1 : f ∈ c1.taxFaces
      · have h1eq : f = dp1.g2 := by simpa [c1, FtcDpCap.toItem] using h1
        have h2n : f ∉ c2.taxFaces := by simp [c2, FtcDpCap.toItem, h1eq, hg2ne]
        simpa [ftcTaxSumOf, h1, h2n, hsz] using c1.htax_ub f h1
      · have h2 : f ∈ c2.taxFaces := by
          rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact (h1 hfa).elim
          · rcases List.mem_cons.mp ha' with rfl | ha''
            · exact hfa
            · exact (hnt a ha'' hfa).elim
        simpa [ftcTaxSumOf, h1, h2, hsz] using c2.htax_ub f h2)
    (fun _ a ha f hf j => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact c1.htax_disj_bEF (by simp [c1, FtcDpCap.toItem]) f hf j
      · rcases List.mem_cons.mp ha' with rfl | ha''
        · exact c2.htax_disj_bEF (by simp [c2, FtcDpCap.toItem]) f hf j
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
    (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcDpCap.toItem, dp1.hArc_card, dp2.hArc_card]
        rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
            show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
    (by have := dp1.hFaces_card; have := dp2.hFaces_card
        simp only [List.map_cons, List.sum_cons, c1, c2, FtcDpCap.toItem]
        rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
            show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
    (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcDpCap.toItem]
        rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
    (fun h2 => ftc_rem_inj_of_ears_covered D (c1 :: c2 :: cs) (hInj h2))

/-- **Unconditional `B = 16 → doublePocketCount D ≤ 1`** on `m = 30`. -/
theorem b16_doublePocketCount_le_one_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16) :
    doublePocketCount D ≤ 1 := by
  by_contra hgt
  obtain ⟨dp1, dp2, hArcD, hFaceD, hg2ne⟩ := ftc_dp_two_extract D hT hm30 (by omega)
  have ⟨hq0, he1_le1⟩ : quadCapCount D = 0 ∧ singleEarCount D ≤ 1 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨h18, _⟩
    · rcases hB with ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · omega
  have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
  let remEars := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∉ dp1.faces ∪ dp2.faces)
  have hrem_le1 : remEars.card ≤ 1 := (Finset.card_filter_le _ _).trans he1_le1
  obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT remEars (Finset.filter_subset _ _)
  have hE1 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp1.faces := fun e he h =>
    (Finset.mem_filter.mp (hmem e he)).2 (Finset.mem_union_left _ h)
  have hE2 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp2.faces := fun e he h =>
    (Finset.mem_filter.mp (hmem e he)).2 (Finset.mem_union_right _ h)
  have h1 := ftc_mem_one_to_six dp1.m dp1.hm1
  have h2 := ftc_mem_one_to_six dp2.m dp2.hm1
  have hlen_c : es.length = 0 ∨ es.length = 1 := by omega
  rcases hlen_c with l0 | l1
  · exact ftc_dp_two_run D hT hm30 (gid := 1) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
      (Or.inl (by rw [hB16, l0]; exact ftc_g1_dp2 _ h1 _ h2))
      (fun _ k hk j hj => by
        rw [hraw_eq] at hk
        by_cases hIn : boundaryEdgeFace D k ∈ dp1.faces ∪ dp2.faces
        · rcases Finset.mem_union.mp hIn with hI1 | hI2
          · exact ftc_mem_allArc.mpr ⟨dp1.toItem hT, List.mem_cons_self,
              ftc_ear_bEF_in_dp_imp_arc D dp1 (Finset.mem_filter.mp hk).2 hI1 hj⟩
          · exact ftc_mem_allArc.mpr ⟨dp2.toItem hT, List.mem_cons_of_mem _ List.mem_cons_self,
              ftc_ear_bEF_in_dp_imp_arc D dp2 (Finset.mem_filter.mp hk).2 hI2 hj⟩
        · obtain ⟨e, he, _⟩ := hcov k (Finset.mem_filter.mpr ⟨hk, hIn⟩)
          have : es.length = 0 := l0; simp [List.eq_nil_of_length_eq_zero this] at he)
  · exact ftc_dp_two_run D hT hm30 (gid := 5) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
      (Or.inl (by
        rw [hB16, l1, List.replicate_succ, List.replicate_zero,
          show 16 - min dp1.m 6 - min dp2.m 6 - 2 * 1 = 14 - min dp1.m 6 - min dp2.m 6 by omega,
          show 48 - 16 - min dp1.m 6 - min dp2.m 6 - 1 = 31 - min dp1.m 6 - min dp2.m 6 by omega]
        exact ftc_g5_dp2 _ h1 _ h2))
      (fun h => by simp [ocGroupParams] at h)

/-- **Unconditional `B = 17 → doublePocketCount D ≤ 1`** on `m = 30`. -/
theorem b17_doublePocketCount_le_one_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) :
    doublePocketCount D ≤ 1 := by
  by_contra hgt
  obtain ⟨dp1, dp2, hArcD, hFaceD, hg2ne⟩ := ftc_dp_two_extract D hT hm30 (by omega)
  have ⟨hq0, he1_le2⟩ : quadCapCount D = 0 ∧ singleEarCount D ≤ 2 := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨h18, _⟩
    · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · omega
  have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
  let remEars := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∉ dp1.faces ∪ dp2.faces)
  have hrem_le2 : remEars.card ≤ 2 := (Finset.card_filter_le _ _).trans he1_le2
  obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT remEars (Finset.filter_subset _ _)
  have hE1 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp1.faces := fun e he h =>
    (Finset.mem_filter.mp (hmem e he)).2 (Finset.mem_union_left _ h)
  have hE2 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp2.faces := fun e he h =>
    (Finset.mem_filter.mp (hmem e he)).2 (Finset.mem_union_right _ h)
  have h1 := ftc_mem_one_to_six dp1.m dp1.hm1
  have h2 := ftc_mem_one_to_six dp2.m dp2.hm1
  have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 := by omega
  rcases hlen_c with l0 | l1 | l2
  · exact ftc_dp_two_run D hT hm30 (gid := 3) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
      (Or.inl (by rw [hB17, l0]; exact ftc_g3_dp2 _ h1 _ h2))
      (fun _ k hk j hj => by
        rw [hraw_eq] at hk
        by_cases hIn : boundaryEdgeFace D k ∈ dp1.faces ∪ dp2.faces
        · rcases Finset.mem_union.mp hIn with hI1 | hI2
          · exact ftc_mem_allArc.mpr ⟨dp1.toItem hT, List.mem_cons_self,
              ftc_ear_bEF_in_dp_imp_arc D dp1 (Finset.mem_filter.mp hk).2 hI1 hj⟩
          · exact ftc_mem_allArc.mpr ⟨dp2.toItem hT, List.mem_cons_of_mem _ List.mem_cons_self,
              ftc_ear_bEF_in_dp_imp_arc D dp2 (Finset.mem_filter.mp hk).2 hI2 hj⟩
        · obtain ⟨e, he, _⟩ := hcov k (Finset.mem_filter.mpr ⟨hk, hIn⟩)
          have : es.length = 0 := l0; simp [List.eq_nil_of_length_eq_zero this] at he)
  · exact ftc_dp_two_run D hT hm30 (gid := 6) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
      (Or.inl (by
        rw [hB17, l1, List.replicate_succ, List.replicate_zero,
          show 17 - min dp1.m 6 - min dp2.m 6 - 2 * 1 = 15 - min dp1.m 6 - min dp2.m 6 by omega,
          show 48 - 17 - min dp1.m 6 - min dp2.m 6 - 1 = 30 - min dp1.m 6 - min dp2.m 6 by omega]
        exact ftc_g6_dp2_1 _ h1 _ h2))
      (fun h => by simp [ocGroupParams] at h)
  · exact ftc_dp_two_run D hT hm30 (gid := 6) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
      (Or.inr (by
        rw [hB17, l2, show List.replicate 2 ((0 : Nat), (2 : Nat)) = [(0, 2), (0, 2)] from rfl,
          show 17 - min dp1.m 6 - min dp2.m 6 - 2 * 2 = 13 - min dp1.m 6 - min dp2.m 6 by omega,
          show 48 - 17 - min dp1.m 6 - min dp2.m 6 - 2 = 29 - min dp1.m 6 - min dp2.m 6 by omega]
        exact ftc_g6_dp2_t _ h1 _ h2))
      (fun h => by simp [ocGroupParams] at h)

/-- **Unconditional `B = 18 → doublePocketCount D ≤ 1`** on `m = 30`. -/
theorem b18_doublePocketCount_le_one_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) :
    doublePocketCount D ≤ 1 := by
  by_contra hgt
  obtain ⟨dp1, dp2, hArcD, hFaceD, hg2ne⟩ := ftc_dp_two_extract D hT hm30 (by omega)
  have h1 := ftc_mem_one_to_six dp1.m dp1.hm1
  have h2 := ftc_mem_one_to_six dp2.m dp2.hm1
  rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq0, hB⟩ | ⟨_, he1_0, hq1⟩
  · have he1_le3 : singleEarCount D ≤ 3 := by
      rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ <;> omega
    have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
    let remEars := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∉ dp1.faces ∪ dp2.faces)
    have hrem_le3 : remEars.card ≤ 3 := (Finset.card_filter_le _ _).trans he1_le3
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT remEars (Finset.filter_subset _ _)
    have hE1 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp1.faces := fun e he h =>
      (Finset.mem_filter.mp (hmem e he)).2 (Finset.mem_union_left _ h)
    have hE2 : ∀ e ∈ es, boundaryEdgeFace D e.kEar ∉ dp2.faces := fun e he h =>
      (Finset.mem_filter.mp (hmem e he)).2 (Finset.mem_union_right _ h)
    have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 ∨ es.length = 3 := by omega
    rcases hlen_c with l0 | l1 | l2 | l3
    · exact ftc_dp_two_run D hT hm30 (gid := 4) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
        (Or.inl (by rw [hB18, l0]; exact ftc_g4_dp2 _ h1 _ h2))
        (fun _ k hk j hj => by
          rw [hraw_eq] at hk
          by_cases hIn : boundaryEdgeFace D k ∈ dp1.faces ∪ dp2.faces
          · rcases Finset.mem_union.mp hIn with hI1 | hI2
            · exact ftc_mem_allArc.mpr ⟨dp1.toItem hT, List.mem_cons_self,
                ftc_ear_bEF_in_dp_imp_arc D dp1 (Finset.mem_filter.mp hk).2 hI1 hj⟩
            · exact ftc_mem_allArc.mpr ⟨dp2.toItem hT, List.mem_cons_of_mem _ List.mem_cons_self,
                ftc_ear_bEF_in_dp_imp_arc D dp2 (Finset.mem_filter.mp hk).2 hI2 hj⟩
          · obtain ⟨e, he, _⟩ := hcov k (Finset.mem_filter.mpr ⟨hk, hIn⟩)
            have : es.length = 0 := l0; simp [List.eq_nil_of_length_eq_zero this] at he)
    · exact ftc_dp_two_run D hT hm30 (gid := 7) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
        (Or.inl (by
          rw [hB18, l1, List.replicate_succ, List.replicate_zero,
            show 18 - min dp1.m 6 - min dp2.m 6 - 2 * 1 = 16 - min dp1.m 6 - min dp2.m 6 by omega,
            show 48 - 18 - min dp1.m 6 - min dp2.m 6 - 1 = 29 - min dp1.m 6 - min dp2.m 6 by omega]
          exact ftc_g7_dp2_1 _ h1 _ h2))
        (fun h => by simp [ocGroupParams] at h)
    · exact ftc_dp_two_run D hT hm30 (gid := 7) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
        (Or.inr (by rw [hB18, l2]; exact ftc_g7_dp2_t _ h1 _ h2 2 (by decide)))
        (fun h => by simp [ocGroupParams] at h)
    · exact ftc_dp_two_run D hT hm30 (gid := 7) (by omega) dp1 dp2 hArcD hFaceD hg2ne es hpw hE1 hE2
        (Or.inr (by rw [hB18, l3]; exact ftc_g7_dp2_t _ h1 _ h2 3 (by decide)))
        (fun h => by simp [ocGroupParams] at h)
  · obtain ⟨q⟩ := ftc_quad_cap_extract_ex D hT hm30 hB18 (by omega)
    rcases ftc_quad_subset_or_disjoint_dp D q dp1 with ⟨_, hQsub1⟩ | ⟨hQdf1, hQda1⟩
    · exact ftc_dp_two_run D hT hm30 (gid := 4) (by omega) dp1 dp2 hArcD hFaceD hg2ne [] (by simp) (by simp) (by simp)
        (Or.inl (by rw [hB18]; exact ftc_g4_dp2 _ h1 _ h2))
        (fun _ k hk j hj => by
          have hj_ooo : j ∈ oooBoundaryEdges D := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval := rawOOOEars_face_val D (Finset.mem_filter.mp hk).2
            have heq : boundaryEdgeFace D j = boundaryEdgeFace D k := by rcases hj with rfl | rfl; exact (Finset.mem_filter.mp hk).2; rfl
            unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
            have hap := (boundaryEdgeApex_spec D j).1; rw [heq, hval] at hap
            simp only [Finset.mem_insert, Finset.mem_singleton] at hap
            rcases hap with h | h | h <;> rw [h] <;> exact D.boundary.owner_boundary _
          exact ftc_mem_allArc.mpr ⟨dp1.toItem hT, List.mem_cons_self, hQsub1 (q.hOoo_eq ▸ hj_ooo)⟩)
    · rcases ftc_quad_subset_or_disjoint_dp D q dp2 with ⟨_, hQsub2⟩ | ⟨hQdf2, hQda2⟩
      · exact ftc_dp_two_run D hT hm30 (gid := 4) (by omega) dp1 dp2 hArcD hFaceD hg2ne [] (by simp) (by simp) (by simp)
          (Or.inl (by rw [hB18]; exact ftc_g4_dp2 _ h1 _ h2))
          (fun _ k hk j hj => by
            have hj_ooo : j ∈ oooBoundaryEdges D := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hval := rawOOOEars_face_val D (Finset.mem_filter.mp hk).2
              have heq : boundaryEdgeFace D j = boundaryEdgeFace D k := by rcases hj with rfl | rfl; exact (Finset.mem_filter.mp hk).2; rfl
              unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
              have hap := (boundaryEdgeApex_spec D j).1; rw [heq, hval] at hap
              simp only [Finset.mem_insert, Finset.mem_singleton] at hap
              rcases hap with h | h | h <;> rw [h] <;> exact D.boundary.owner_boundary _
            exact ftc_mem_allArc.mpr ⟨dp2.toItem hT, List.mem_cons_of_mem _ List.mem_cons_self, hQsub2 (q.hOoo_eq ▸ hj_ooo)⟩)
      · have hF := ftc_m30_face_card D hm30
        let c1 := dp1.toItem hT; let c2 := dp2.toItem hT; let cQ := q.toItem
        have hm1 := dp1.hm1; have hm2 := dp2.hm1; have hm19 := dp1.hm9; have hm29 := dp2.hm9
        exact ftc_run_cap_list D hT (gid := 7)
          (nOrd := 15 - min dp1.m 6 - min dp2.m 6) (fRem := 28 - min dp1.m 6 - min dp2.m 6)
          (bonusMilli := 360) (by omega) [c1, c2, cQ]
          (Or.inl (by
            simpa only [List.map_cons, List.map_nil, c1, c2, cQ, FtcDpCap.toItem, FtcQuadCapEx.toItem]
              using ftc_g7_dp2_q _ h1 _ h2))
          (by simp [c1, c2, cQ, FtcDpCap.toItem, FtcQuadCapEx.toItem, hArcD, hQda1.symm, hQda2.symm])
          (by simp [c1, c2, cQ, FtcDpCap.toItem, FtcQuadCapEx.toItem, hFaceD, hQdf1.symm, hQdf2.symm])
          (fun a ha f hf b hb => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
            rcases ha with rfl | rfl | rfl
            · simp only [c1, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
              rcases hb with rfl | rfl | rfl
              · exact dp1.hg2_not_in
              · exact ftc_dp_g2_not_in_nondeep D dp1 dp2.hFaces_noDeep
              · exact ftc_dp_g2_not_in_nondeep D dp1 q.base.hNoDeep
            · simp only [c2, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
              rcases hb with rfl | rfl | rfl
              · exact ftc_dp_g2_not_in_nondeep D dp2 dp1.hFaces_noDeep
              · exact dp2.hg2_not_in
              · exact ftc_dp_g2_not_in_nondeep D dp2 q.base.hNoDeep
            · simp [cQ, FtcQuadCapEx.toItem] at hf)
          (fun _ => by simp [c1, c2, cQ, FtcDpCap.toItem, FtcQuadCapEx.toItem, hg2ne])
          (fun f hf => by
            by_cases h1f : f ∈ c1.taxFaces
            · have heq : f = dp1.g2 := by simpa [c1, FtcDpCap.toItem] using h1f
              have h2n : f ∉ c2.taxFaces := by simp [c2, FtcDpCap.toItem, heq, hg2ne]
              simpa [ftcTaxSumOf, h1f, h2n, cQ, FtcQuadCapEx.toItem] using c1.htax_ub f h1f
            · have h2f : f ∈ c2.taxFaces := by
                rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl | rfl
                · exact (h1f hfa).elim
                · exact hfa
                · simp [cQ, FtcQuadCapEx.toItem] at hfa
              simpa [ftcTaxSumOf, h1f, h2f, cQ, FtcQuadCapEx.toItem] using c2.htax_ub f h2f)
          (fun _ a ha f hf j => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · exact c1.htax_disj_bEF (by simp [c1, FtcDpCap.toItem]) f hf j
            · exact c2.htax_disj_bEF (by simp [c2, FtcDpCap.toItem]) f hf j
            · simp [cQ, FtcQuadCapEx.toItem] at hf)
          (by simp [c1, c2, cQ, FtcDpCap.toItem, FtcQuadCapEx.toItem, dp1.hArc_card, dp2.hArc_card, q.base.hArc_card, hB18]; omega)
          (by have := dp1.hFaces_card; have := dp2.hFaces_card
              simp [c1, c2, cQ, FtcDpCap.toItem, FtcQuadCapEx.toItem, q.base.hFaces_card]; omega)
          (by simp [c1, c2, cQ, FtcDpCap.toItem, FtcQuadCapEx.toItem]; norm_num)
          (fun h => by simp [ocGroupParams] at h)

/-- **Unconditional `doublePocketCount D ≤ 1` Across ALL `m = 30` Covers**
(discharges `OneDeep.OnlineVerifier.d1_clean_online_k2_closed`'s `hc2` premise across all `B ∈ {15..19}`). -/
theorem doublePocketCount_le_one_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    doublePocketCount D ≤ 1 := by
  have hBset := hT.2.2.2.2 hm30
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBset
  rcases hBset with h | h | h | h | h
  · rw [b15_doublePocketCount_eq_zero_of_cover D hT hm30 h]; omega
  · exact b16_doublePocketCount_le_one_of_cover D hT hm30 h
  · exact b17_doublePocketCount_le_one_of_cover D hT hm30 h
  · exact b18_doublePocketCount_le_one_of_cover D hT hm30 h
  · rw [b19_doublePocketCount_eq_zero_of_cover D hT hm30 h]; omega

/-- **Unconditional Exclusion of a Disjoint Attached Leaf and Double Pocket on `m = 30`**:
for ANY `x ∈ attachedLeafSites D` and ANY `e ∈ doublePocketEdges D` with `x ∉ e`, `False`.
(Note: an attached leaf embedded inside a double pocket edge `x ∈ e` is a distinct configuration
not covered by `FtcDpCap` alone.) -/
theorem disjoint_attachedLeaf_doublePocket_excluded_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    {x : Fin D.m} (hx : x ∈ attachedLeafSites D)
    {e : Finset (Fin D.m)} (he : e ∈ doublePocketEdges D) (hxnot : x ∉ e) :
    False := by
  have ha1 : 1 ≤ attachedLeafCount D := Finset.card_pos.mpr ⟨x, hx⟩
  have hc2 : 1 ≤ doublePocketCount D := Finset.card_pos.mpr ⟨e, he⟩
  have hBset := hT.2.2.2.2 hm30
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBset
  have hF := ftc_m30_face_card D hm30
  rcases hBset with h15 | h16 | h17 | h18 | h19
  · have := b15_attachedLeafCount_eq_zero_of_cover D hT hm30 h15; omega
  · by_cases he1p : 1 ≤ singleEarCount D
    · have := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h16 he1p; omega
    · have he1_0 : singleEarCount D = 0 := by omega
      obtain ⟨lf, hlfX⟩ := ftc_leaf_cap_extract D hT hx
      obtain ⟨capOf, hdpEq, _⟩ := ftc_all_dp_caps_extract D hT hm30
      let dp := capOf e he
      have hnf : lf.fused = false := by
        by_contra ht; obtain ⟨kE, hkE, _⟩ := lf.hFused_ear (Bool.eq_true_of_not_eq_false ht)
        have : 0 < singleEarCount D := Finset.card_pos.mpr ⟨kE, hkE⟩; omega
      have hdisj := ftc_leaf_disjoint_dp D lf dp (by rw [hlfX, hdpEq]; exact hxnot)
      let cL := lf.toItemNonfused hnf; let cD := dp.toItem hT
      have hml := ftc_mem_two_to_three lf.hLen_range
      have hmd := ftc_mem_one_to_six dp.m dp.hm1
      exact ftc_run_cap_list D hT (gid := 5)
        (nOrd := 16 - lf.hLen - min dp.m 6) (fRem := 35 - lf.hLen - min dp.m 6)
        (bonusMilli := 180) (by omega) [cL, cD]
        (Or.inl (by
          simpa only [List.map_cons, List.map_nil, cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem]
            using ftc_g5_ldp _ hml _ hmd))
        (by simp [cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem, hdisj.1])
        (by simp [cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem, hdisj.2])
        (fun a ha f hf b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl
          · simp [cL, FtcLeafCap.toItemNonfused] at hf
          · simp only [cD, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
            rcases hb with rfl | rfl
            · exact ftc_dp_g2_not_in_nondeep D dp (ftc_leaf_no_deep D hT lf)
            · exact dp.hg2_not_in)
        (fun _ => by simp [cL, FtcLeafCap.toItemNonfused])
        (fun f hf => by
          have hfD : f ∈ cD.taxFaces := by simpa [ftcAllTax, cL, FtcLeafCap.toItemNonfused] using hf
          simpa [ftcTaxSumOf, hfD, cL, FtcLeafCap.toItemNonfused] using cD.htax_ub f hfD)
        (fun _ a ha f hf j => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · simp [cL, FtcLeafCap.toItemNonfused] at hf
          · exact cD.htax_disj_bEF (by simp [cD, FtcDpCap.toItem]) f hf j)
        (by have := dp.hm1; have := dp.hm9
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cL, cD,
              FtcLeafCap.toItemNonfused, FtcDpCap.toItem, lf.hArc_card, dp.hArc_card, h16]
            rcases lf.hLen_range with h2 | h3 <;> omega)
        (by have := dp.hFaces_card; have := dp.hm1; have := dp.hm9
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cL, cD,
              FtcLeafCap.toItemNonfused, FtcDpCap.toItem, lf.hFaces_card]
            rcases lf.hLen_range with h2 | h3 <;> omega)
        (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cL, cD,
              FtcLeafCap.toItemNonfused, FtcDpCap.toItem]; norm_num)
        (fun h => by simp [ocGroupParams] at h)
  · have ⟨hq0, he1_le2⟩ : quadCapCount D = 0 ∧ singleEarCount D ≤ 2 := by
      rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨h18', _⟩
      · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · omega
    obtain ⟨lf, hlfX⟩ := ftc_leaf_cap_extract D hT hx
    obtain ⟨capOf, hdpEq, _⟩ := ftc_all_dp_caps_extract D hT hm30
    let dp := capOf e he
    have hdisj := ftc_leaf_disjoint_dp D lf dp (by rw [hlfX, hdpEq]; exact hxnot)
    let remEars := (singleEarIndices D).filter fun k =>
      boundaryEdgeFace D k ∉ dp.faces ∧ (lf.fused = false ∨ lf.kEarOpt ≠ some k)
    obtain ⟨es, hlen, hmem, hpw, _⟩ := ftc_pick_ears_list D hT remEars (Finset.filter_subset _ _)
    have hD_es := ftc_ear_list_disj_dp D es dp fun e' he' => (Finset.mem_filter.mp (hmem e' he')).2.1
    have hL_es := ftc_ear_list_disj_leaf D es lf fun e' he' => (Finset.mem_filter.mp (hmem e' he')).2.2
    have hpwE := ftc_ear_list_pw_disj D es hpw
    have hsumE := ftc_ear_list_sums D es
    have hmd := ftc_mem_one_to_six dp.m dp.hm1
    have hml := ftc_mem_two_to_three lf.hLen_range
    let cD := dp.toItem hT; let cs := es.map FtcEarCap.toItem0
    cases hfus : lf.fused with
    | false =>
      have hrem_le2 : es.length ≤ 2 := by rw [hlen]; exact (Finset.card_filter_le _ _).trans he1_le2
      let cL := lf.toItemNonfused hfus
      have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 := by omega
      exact ftc_run_cap_list D hT (gid := 6)
        (nOrd := 17 - lf.hLen - min dp.m 6 - 2 * es.length)
        (fRem := 34 - lf.hLen - min dp.m 6 - es.length) (bonusMilli := 180) (by omega)
        (cL :: cD :: cs)
        (by
          have hmap : (cL :: cD :: cs).map (fun c => (c.ck, c.m)) =
              (2, lf.hLen) :: (3, min dp.m 6) :: List.replicate es.length (0, 2) := by
            simp [cL, cD, cs, FtcLeafCap.toItemNonfused, FtcDpCap.toItem, hsumE.2.2.2.2]
          rw [hmap]
          rcases hlen_c with l0 | l1 | l2
          · left; rw [l0]; exact ftc_g6_ldp_0 _ hml _ hmd
          · right; rw [l1]; exact ftc_g6_ldp_t _ hml _ hmd 1 (by decide)
          · right; rw [l2]; exact ftc_g6_ldp_t _ hml _ hmd 2 (by decide))
        (List.pairwise_cons.mpr ⟨fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.1; exact hL_es.1 c hc',
          List.pairwise_cons.mpr ⟨hD_es.1, hpwE.1⟩⟩)
        (List.pairwise_cons.mpr ⟨fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.2; exact hL_es.2 c hc',
          List.pairwise_cons.mpr ⟨hD_es.2, hpwE.2⟩⟩)
        (fun a ha f hf b hb => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp [cL, FtcLeafCap.toItemNonfused] at hf
          · rcases List.mem_cons.mp ha' with rfl | ha''
            · simp only [cD, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact ftc_dp_g2_not_in_nondeep D dp (ftc_leaf_no_deep D hT lf)
              · rcases List.mem_cons.mp hb' with rfl | hb''
                · exact dp.hg2_not_in
                · obtain ⟨e', _, rfl⟩ := List.mem_map.mp hb''; exact ftc_dp_g2_not_in_nondeep D dp e'.hNoDeep
            · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
        (fun _ => List.pairwise_cons.mpr ⟨by simp [cL, FtcLeafCap.toItemNonfused],
          List.pairwise_cons.mpr ⟨fun c hc => by
              obtain ⟨e', _, rfl⟩ := List.mem_map.mp hc; simp [FtcEarCap.toItem0],
            List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩⟩)
        (fun f hf => by
          have hnt : ∀ a ∈ cs, f ∉ a.taxFaces := fun a ha => by
            obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha; simp [FtcEarCap.toItem0]
          have hsz : ftcTaxSumOf cs f = 0 := ftc_taxSumOf_zero_of_notMem _ fun hm => by
            obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hm; exact hnt a ha hfa
          have hfD : f ∈ cD.taxFaces := by
            rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp [cL, FtcLeafCap.toItemNonfused] at hfa
            · rcases List.mem_cons.mp ha' with rfl | ha''
              · exact hfa
              · exact (hnt a ha'' hfa).elim
          simpa [ftcTaxSumOf, cL, FtcLeafCap.toItemNonfused, hfD, hsz] using cD.htax_ub f hfD)
        (fun _ a ha f hf j => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp [cL, FtcLeafCap.toItemNonfused] at hf
          · rcases List.mem_cons.mp ha' with rfl | ha''
            · exact cD.htax_disj_bEF (by simp [cD, FtcDpCap.toItem]) f hf j
            · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
        (by have := dp.hm1; have := dp.hm9
            simp only [List.map_cons, List.sum_cons, cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem,
              lf.hArc_card, dp.hArc_card, h17]
            rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
                show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
            rcases lf.hLen_range with h2 | h3 <;> omega)
        (by have := dp.hFaces_card; have := dp.hm1; have := dp.hm9
            simp only [List.map_cons, List.sum_cons, cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem, lf.hFaces_card]
            rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
                show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
            rcases lf.hLen_range with h2 | h3 <;> omega)
        (by simp only [List.map_cons, List.sum_cons, cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem]
            rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
        (fun h => by simp [ocGroupParams] at h)
    | true =>
      obtain ⟨kE0, hkE0, hopt0, _, _, hfE0L⟩ := lf.hFused_ear hfus
      have hkE0_notD : boundaryEdgeFace D kE0 ∉ dp.faces := fun hD =>
        Finset.disjoint_left.mp hdisj.2 hfE0L hD
      have hrem_le1 : es.length ≤ 1 := by
        have hsub : remEars ⊆ (singleEarIndices D).erase kE0 := fun k hk =>
          Finset.mem_erase.mpr ⟨fun heq => by
            subst heq
            rcases (Finset.mem_filter.mp hk).2.2 with hnf' | hne'
            · rw [hfus] at hnf'; cases hnf'
            · exact hne' hopt0, (Finset.mem_filter.mp hk).1⟩
        have := Finset.card_le_card hsub
        have := Finset.card_erase_of_mem hkE0
        unfold singleEarCount at he1_le2; omega
      let cL := lf.toItemFused hfus
      have hlen_c : es.length = 0 ∨ es.length = 1 := by omega
      exact ftc_run_cap_list D hT (gid := 6)
        (nOrd := 14 - min dp.m 6 - 2 * es.length)
        (fRem := 31 - min dp.m 6 - es.length) (bonusMilli := 180) (by omega)
        (cL :: cD :: cs)
        (Or.inr (by
          have hmap : (cL :: cD :: cs).map (fun c => (c.ck, c.m)) =
              (4, 0) :: (3, min dp.m 6) :: List.replicate es.length (0, 2) := by
            simp [cL, cD, cs, FtcLeafCap.toItemFused, FtcDpCap.toItem, hsumE.2.2.2.2]
          rw [hmap]
          rcases hlen_c with l0 | l1
          · rw [l0]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨min dp.m 6, hmd, List.mem_cons_self⟩)))
          · rw [l1, show 14 - min dp.m 6 - 2 * 1 = 12 - min dp.m 6 by omega,
              show 31 - min dp.m 6 - 1 = 30 - min dp.m 6 by omega, List.replicate_succ, List.replicate_zero]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨min dp.m 6, hmd, List.mem_cons_of_mem _ List.mem_cons_self⟩)))))
        (List.pairwise_cons.mpr ⟨fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.1; exact hL_es.1 c hc',
          List.pairwise_cons.mpr ⟨hD_es.1, hpwE.1⟩⟩)
        (List.pairwise_cons.mpr ⟨fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.2; exact hL_es.2 c hc',
          List.pairwise_cons.mpr ⟨hD_es.2, hpwE.2⟩⟩)
        (fun a ha f hf b hb => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp [cL, FtcLeafCap.toItemFused] at hf
          · rcases List.mem_cons.mp ha' with rfl | ha''
            · simp only [cD, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact ftc_dp_g2_not_in_nondeep D dp (ftc_leaf_no_deep D hT lf)
              · rcases List.mem_cons.mp hb' with rfl | hb''
                · exact dp.hg2_not_in
                · obtain ⟨e', _, rfl⟩ := List.mem_map.mp hb''; exact ftc_dp_g2_not_in_nondeep D dp e'.hNoDeep
            · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
        (fun _ => List.pairwise_cons.mpr ⟨by simp [cL, FtcLeafCap.toItemFused],
          List.pairwise_cons.mpr ⟨fun c hc => by
              obtain ⟨e', _, rfl⟩ := List.mem_map.mp hc; simp [FtcEarCap.toItem0],
            List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩⟩)
        (fun f hf => by
          have hnt : ∀ a ∈ cs, f ∉ a.taxFaces := fun a ha => by
            obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha; simp [FtcEarCap.toItem0]
          have hsz : ftcTaxSumOf cs f = 0 := ftc_taxSumOf_zero_of_notMem _ fun hm => by
            obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hm; exact hnt a ha hfa
          have hfD : f ∈ cD.taxFaces := by
            rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp [cL, FtcLeafCap.toItemFused] at hfa
            · rcases List.mem_cons.mp ha' with rfl | ha''
              · exact hfa
              · exact (hnt a ha'' hfa).elim
          simpa [ftcTaxSumOf, cL, FtcLeafCap.toItemFused, hfD, hsz] using cD.htax_ub f hfD)
        (fun _ a ha f hf j => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp [cL, FtcLeafCap.toItemFused] at hf
          · rcases List.mem_cons.mp ha' with rfl | ha''
            · exact cD.htax_disj_bEF (by simp [cD, FtcDpCap.toItem]) f hf j
            · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
        (by have := dp.hm1; have := dp.hm9
            simp only [List.map_cons, List.sum_cons, cL, cD, FtcLeafCap.toItemFused, FtcDpCap.toItem,
              lf.hArc_card, lf.hLen_fused hfus, dp.hArc_card, h17]
            rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
                show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
        (by have := dp.hFaces_card; have := dp.hm1; have := dp.hm9
            simp only [List.map_cons, List.sum_cons, cL, cD, FtcLeafCap.toItemFused, FtcDpCap.toItem,
              lf.hFaces_card, lf.hLen_fused hfus]
            rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
                show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]; omega)
        (by simp only [List.map_cons, List.sum_cons, cL, cD, FtcLeafCap.toItemFused, FtcDpCap.toItem]
            rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
        (fun h => by simp [ocGroupParams] at h)
  · by_cases hq1 : 1 ≤ quadCapCount D
    · exact b18_e2_1_a_1_closed D hT hq1 ha1
    · by_cases he1p : 1 ≤ singleEarCount D
      · have := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 he1p; omega
      · have he1_0 : singleEarCount D = 0 := by omega
        obtain ⟨lf, hlfX⟩ := ftc_leaf_cap_extract D hT hx
        obtain ⟨capOf, hdpEq, _⟩ := ftc_all_dp_caps_extract D hT hm30
        let dp := capOf e he
        have hnf : lf.fused = false := by
          by_contra ht; obtain ⟨kE, hkE, _⟩ := lf.hFused_ear (Bool.eq_true_of_not_eq_false ht)
          have : 0 < singleEarCount D := Finset.card_pos.mpr ⟨kE, hkE⟩; omega
        have hdisj := ftc_leaf_disjoint_dp D lf dp (by rw [hlfX, hdpEq]; exact hxnot)
        let cL := lf.toItemNonfused hnf; let cD := dp.toItem hT
        have hml := ftc_mem_two_to_three lf.hLen_range
        have hmd := ftc_mem_one_to_six dp.m dp.hm1
        exact ftc_run_cap_list D hT (gid := 7)
          (nOrd := 18 - lf.hLen - min dp.m 6) (fRem := 33 - lf.hLen - min dp.m 6)
          (bonusMilli := 180) (by omega) [cL, cD]
          (Or.inl (by
            simpa only [List.map_cons, List.map_nil, cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem]
              using ftc_g7_ldp _ hml _ hmd))
          (by simp [cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem, hdisj.1])
          (by simp [cL, cD, FtcLeafCap.toItemNonfused, FtcDpCap.toItem, hdisj.2])
          (fun a ha f hf b hb => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
            rcases ha with rfl | rfl
            · simp [cL, FtcLeafCap.toItemNonfused] at hf
            · simp only [cD, FtcDpCap.toItem, Finset.mem_singleton] at hf; subst hf
              rcases hb with rfl | rfl
              · exact ftc_dp_g2_not_in_nondeep D dp (ftc_leaf_no_deep D hT lf)
              · exact dp.hg2_not_in)
          (fun _ => by simp [cL, FtcLeafCap.toItemNonfused])
          (fun f hf => by
            have hfD : f ∈ cD.taxFaces := by simpa [ftcAllTax, cL, FtcLeafCap.toItemNonfused] using hf
            simpa [ftcTaxSumOf, hfD, cL, FtcLeafCap.toItemNonfused] using cD.htax_ub f hfD)
          (fun _ a ha f hf j => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · simp [cL, FtcLeafCap.toItemNonfused] at hf
            · exact cD.htax_disj_bEF (by simp [cD, FtcDpCap.toItem]) f hf j)
          (by have := dp.hm1; have := dp.hm9
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cL, cD,
                FtcLeafCap.toItemNonfused, FtcDpCap.toItem, lf.hArc_card, dp.hArc_card, h18]
              rcases lf.hLen_range with h2 | h3 <;> omega)
          (by have := dp.hFaces_card; have := dp.hm1; have := dp.hm9
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cL, cD,
                FtcLeafCap.toItemNonfused, FtcDpCap.toItem, lf.hFaces_card]
              rcases lf.hLen_range with h2 | h3 <;> omega)
          (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cL, cD,
                FtcLeafCap.toItemNonfused, FtcDpCap.toItem]; norm_num)
          (fun h => by simp [ocGroupParams] at h)
  · have := b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19; omega

/-- Helper for `B = 17` two-leaf contradiction (handles `fused` flags cleanly). -/
private lemma ftc_b17_two_leaf_run (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (he1_le2 : singleEarCount D ≤ 2)
    (lf1 lf2 : FtcLeafCap D) (hne : lf1.x ≠ lf2.x)
    (hord : ¬ (lf1.fused = false ∧ lf2.fused = true)) : False := by
  have hF := ftc_m30_face_card D hm30
  have hdisj := ftc_leaf_disjoint_leaf D hT lf1 lf2 hne
  let remEars := (singleEarIndices D).filter fun k =>
    (lf1.fused = false ∨ lf1.kEarOpt ≠ some k) ∧ (lf2.fused = false ∨ lf2.kEarOpt ≠ some k)
  obtain ⟨es, hlen, hmem, hpw, _⟩ := ftc_pick_ears_list D hT remEars (Finset.filter_subset _ _)
  have hL1 := ftc_ear_list_disj_leaf D es lf1 fun e he => (Finset.mem_filter.mp (hmem e he)).2.1
  have hL2 := ftc_ear_list_disj_leaf D es lf2 fun e he => (Finset.mem_filter.mp (hmem e he)).2.2
  have hpwE := ftc_ear_list_pw_disj D es hpw
  have hsumE := ftc_ear_list_sums D es
  let cs := es.map FtcEarCap.toItem0
  have hml1 := ftc_mem_two_to_three lf1.hLen_range
  have hml2 := ftc_mem_two_to_three lf2.hLen_range
  cases hf1 : lf1.fused <;> cases hf2 : lf2.fused
  · let c1 := lf1.toItemNonfused hf1; let c2 := lf2.toItemNonfused hf2
    have hrem_le2 : es.length ≤ 2 := by rw [hlen]; exact (Finset.card_filter_le _ _).trans he1_le2
    have hlen_c : es.length = 0 ∨ es.length = 1 ∨ es.length = 2 := by omega
    exact ftc_run_cap_list D hT (gid := 6)
      (nOrd := 17 - lf1.hLen - lf2.hLen - 2 * es.length)
      (fRem := 37 - lf1.hLen - lf2.hLen - es.length) (bonusMilli := 0) (by omega)
      (c1 :: c2 :: cs)
      (by
        have hmap : (c1 :: c2 :: cs).map (fun c => (c.ck, c.m)) =
            (2, lf1.hLen) :: (2, lf2.hLen) :: List.replicate es.length (0, 2) := by
          simp [c1, c2, cs, FtcLeafCap.toItemNonfused, hsumE.2.2.2.2]
        rw [hmap]
        rcases hlen_c with l0 | l1 | l2
        · left; rw [l0]; exact ftc_g6_ll_0 _ hml1 _ hml2
        · right; rw [l1]; exact ftc_g6_ll_t _ hml1 _ hml2 1 (by decide)
        · right; rw [l2]; exact ftc_g6_ll_t _ hml1 _ hml2 2 (by decide))
      (List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.1; exact hL1.1 c hc',
        List.pairwise_cons.mpr ⟨hL2.1, hpwE.1⟩⟩)
      (List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.2; exact hL1.2 c hc',
        List.pairwise_cons.mpr ⟨hL2.2, hpwE.2⟩⟩)
      (fun a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [c1, FtcLeafCap.toItemNonfused] at hf
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · simp [c2, FtcLeafCap.toItemNonfused] at hf
          · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
      (fun _ => List.pairwise_cons.mpr ⟨by simp [c1, FtcLeafCap.toItemNonfused],
        List.pairwise_cons.mpr ⟨by simp [c2, FtcLeafCap.toItemNonfused],
          List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩⟩)
      (fun f hf => by
        exfalso; obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hf
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [c1, FtcLeafCap.toItemNonfused] at hfa
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · simp [c2, FtcLeafCap.toItemNonfused] at hfa
          · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hfa)
      (fun _ a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [c1, FtcLeafCap.toItemNonfused] at hf
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · simp [c2, FtcLeafCap.toItemNonfused] at hf
          · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
      (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcLeafCap.toItemNonfused,
            lf1.hArc_card, lf2.hArc_card, hB17]
          rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
          rcases lf1.hLen_range with h1 | h1 <;> rcases lf2.hLen_range with h2 | h2 <;> omega)
      (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcLeafCap.toItemNonfused,
            lf1.hFaces_card, lf2.hFaces_card]
          rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
          rcases lf1.hLen_range with h1 | h1 <;> rcases lf2.hLen_range with h2 | h2 <;> omega)
      (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcLeafCap.toItemNonfused]
          rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
      (fun h => by simp [ocGroupParams] at h)
  · exact (hord ⟨hf1, hf2⟩).elim
  · obtain ⟨kE1, hkE1, hopt1, _, _, _⟩ := lf1.hFused_ear hf1
    have hrem_le1 : es.length ≤ 1 := by
      have hsub : remEars ⊆ (singleEarIndices D).erase kE1 := fun k hk =>
        Finset.mem_erase.mpr ⟨fun heq => by
          subst heq
          rcases (Finset.mem_filter.mp hk).2.1 with hnf' | hne'
          · rw [hf1] at hnf'; cases hnf'
          · exact hne' hopt1, (Finset.mem_filter.mp hk).1⟩
      have := Finset.card_le_card hsub; have := Finset.card_erase_of_mem hkE1
      unfold singleEarCount at he1_le2; omega
    let c1 := lf1.toItemFused hf1; let c2 := lf2.toItemNonfused hf2
    have hlen_c : es.length = 0 ∨ es.length = 1 := by omega
    exact ftc_run_cap_list D hT (gid := 6)
      (nOrd := 14 - lf2.hLen - 2 * es.length) (fRem := 34 - lf2.hLen - es.length) (bonusMilli := 0) (by omega)
      (c1 :: c2 :: cs)
      (Or.inr (by
        have hmap : (c1 :: c2 :: cs).map (fun c => (c.ck, c.m)) =
            (4, 0) :: (2, lf2.hLen) :: List.replicate es.length (0, 2) := by
          simp [c1, c2, cs, FtcLeafCap.toItemFused, FtcLeafCap.toItemNonfused, hsumE.2.2.2.2]
        rw [hmap]
        have hk : es.length ∈ ([0, 1] : List Nat) := by rcases hlen_c with h | h <;> simp [h]
        exact ftc_g6_fl_t _ hml2 es.length hk))
      (List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.1; exact hL1.1 c hc',
        List.pairwise_cons.mpr ⟨hL2.1, hpwE.1⟩⟩)
      (List.pairwise_cons.mpr ⟨fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'; exact hdisj.2; exact hL1.2 c hc',
        List.pairwise_cons.mpr ⟨hL2.2, hpwE.2⟩⟩)
      (fun a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [c1, FtcLeafCap.toItemFused] at hf
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · simp [c2, FtcLeafCap.toItemNonfused] at hf
          · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
      (fun _ => List.pairwise_cons.mpr ⟨by simp [c1, FtcLeafCap.toItemFused],
        List.pairwise_cons.mpr ⟨by simp [c2, FtcLeafCap.toItemNonfused],
          List.pairwise_map.mpr (hpw.imp fun _ => by simp [FtcEarCap.toItem0])⟩⟩)
      (fun f hf => by
        exfalso; obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hf
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [c1, FtcLeafCap.toItemFused] at hfa
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · simp [c2, FtcLeafCap.toItemNonfused] at hfa
          · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hfa)
      (fun _ a ha f hf => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [c1, FtcLeafCap.toItemFused] at hf
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · simp [c2, FtcLeafCap.toItemNonfused] at hf
          · obtain ⟨e', _, rfl⟩ := List.mem_map.mp ha''; simp [FtcEarCap.toItem0] at hf)
      (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcLeafCap.toItemFused, FtcLeafCap.toItemNonfused,
            lf1.hArc_card, lf1.hLen_fused hf1, lf2.hArc_card, hB17]
          rw [show (cs.map fun c => c.arc.card).sum = 2 * es.length from hsumE.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
          rcases lf2.hLen_range with h2 | h2 <;> omega)
      (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcLeafCap.toItemFused, FtcLeafCap.toItemNonfused,
            lf1.hFaces_card, lf1.hLen_fused hf1, lf2.hFaces_card]
          rw [show (cs.map fun c => c.faces.card).sum = es.length from hsumE.2.1,
              show (cs.map fun c => c.delta).sum = 0 from hsumE.2.2.1]
          rcases lf2.hLen_range with h2 | h2 <;> omega)
      (by simp only [List.map_cons, List.sum_cons, c1, c2, FtcLeafCap.toItemFused, FtcLeafCap.toItemNonfused]
          rw [show (cs.map fun c => c.bonus).sum = 0 from hsumE.2.2.2.1]; norm_num)
      (fun h => by simp [ocGroupParams] at h)
  · obtain ⟨kE1, hkE1, hopt1, _, _, hfE1L⟩ := lf1.hFused_ear hf1
    obtain ⟨kE2, hkE2, hopt2, _, _, hfE2L⟩ := lf2.hFused_ear hf2
    have hkne : kE1 ≠ kE2 := fun heq => by
      subst heq; exact Finset.disjoint_left.mp hdisj.2 hfE1L hfE2L
    let c1 := lf1.toItemFused hf1; let c2 := lf2.toItemFused hf2
    exact ftc_run_cap_list D hT (gid := 6) (nOrd := 11) (fRem := 31) (bonusMilli := 0) (by omega) [c1, c2]
      (Or.inr ftc_g6_tail_44)
      (by simp [c1, c2, FtcLeafCap.toItemFused, hdisj.1])
      (by simp [c1, c2, FtcLeafCap.toItemFused, hdisj.2])
      (by simp [c1, c2, FtcLeafCap.toItemFused])
      (fun _ => by simp [c1, c2, FtcLeafCap.toItemFused])
      (by simp [c1, c2, ftcAllTax, FtcLeafCap.toItemFused])
      (fun _ => by simp [c1, c2, FtcLeafCap.toItemFused])
      (by simp [c1, c2, FtcLeafCap.toItemFused, lf1.hArc_card, lf1.hLen_fused hf1, lf2.hArc_card, lf2.hLen_fused hf2, hB17])
      (by simp [c1, c2, FtcLeafCap.toItemFused, lf1.hFaces_card, lf1.hLen_fused hf1, lf2.hFaces_card, lf2.hLen_fused hf2]; omega)
      (by simp [c1, c2, FtcLeafCap.toItemFused])
      (fun h => by simp [ocGroupParams] at h)

/-- **Unconditional `attachedLeafCount D ≤ 1` Across ALL `m = 30` Covers**. -/
theorem attachedLeafCount_le_one_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    attachedLeafCount D ≤ 1 := by
  by_contra hgt
  obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (show 1 < (attachedLeafSites D).card by unfold attachedLeafCount at hgt; omega)
  have hBset := hT.2.2.2.2 hm30
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBset
  have hF := ftc_m30_face_card D hm30
  rcases hBset with h15 | h16 | h17 | h18 | h19
  · have := b15_attachedLeafCount_eq_zero_of_cover D hT hm30 h15; omega
  · by_cases he1p : 1 ≤ singleEarCount D
    · have := b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h16 he1p; omega
    · have he1_0 : singleEarCount D = 0 := by omega
      obtain ⟨lf1, h1x⟩ := ftc_leaf_cap_extract D hT hx1
      obtain ⟨lf2, h2x⟩ := ftc_leaf_cap_extract D hT hx2
      have hnf1 : lf1.fused = false := by
        by_contra ht; obtain ⟨kE, hkE, _⟩ := lf1.hFused_ear (Bool.eq_true_of_not_eq_false ht)
        have : 0 < singleEarCount D := Finset.card_pos.mpr ⟨kE, hkE⟩; omega
      have hnf2 : lf2.fused = false := by
        by_contra ht; obtain ⟨kE, hkE, _⟩ := lf2.hFused_ear (Bool.eq_true_of_not_eq_false ht)
        have : 0 < singleEarCount D := Finset.card_pos.mpr ⟨kE, hkE⟩; omega
      have hdisj := ftc_leaf_disjoint_leaf D hT lf1 lf2 (by rw [h1x, h2x]; exact hne)
      let c1 := lf1.toItemNonfused hnf1; let c2 := lf2.toItemNonfused hnf2
      exact ftc_run_cap_list D hT (gid := 5)
        (nOrd := 16 - lf1.hLen - lf2.hLen) (fRem := 38 - lf1.hLen - lf2.hLen)
        (bonusMilli := 0) (by omega) [c1, c2]
        (Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨lf1.hLen, ftc_mem_two_to_three lf1.hLen_range,
          List.mem_map.mpr ⟨lf2.hLen, ftc_mem_two_to_three lf2.hLen_range, rfl⟩⟩)))
        (by simp [c1, c2, FtcLeafCap.toItemNonfused, hdisj.1])
        (by simp [c1, c2, FtcLeafCap.toItemNonfused, hdisj.2])
        (by simp [c1, c2, FtcLeafCap.toItemNonfused])
        (fun _ => by simp [c1, c2, FtcLeafCap.toItemNonfused])
        (by simp [c1, c2, ftcAllTax, FtcLeafCap.toItemNonfused])
        (fun _ => by simp [c1, c2, FtcLeafCap.toItemNonfused])
        (by rcases lf1.hLen_range with h1 | h1 <;> rcases lf2.hLen_range with h2 | h2 <;>
            simp [c1, c2, FtcLeafCap.toItemNonfused, lf1.hArc_card, lf2.hArc_card, h1, h2, h16])
        (by rcases lf1.hLen_range with h1 | h1 <;> rcases lf2.hLen_range with h2 | h2 <;>
            simp [c1, c2, FtcLeafCap.toItemNonfused, lf1.hFaces_card, lf2.hFaces_card, h1, h2] <;> omega)
        (by simp [c1, c2, FtcLeafCap.toItemNonfused])
        (fun h => by simp [ocGroupParams] at h)
  · have he1_le2 : singleEarCount D ≤ 2 := by
      rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, _, hB⟩ | ⟨h18', _⟩
      · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · omega
    obtain ⟨lf1, h1x⟩ := ftc_leaf_cap_extract D hT hx1
    obtain ⟨lf2, h2x⟩ := ftc_leaf_cap_extract D hT hx2
    by_cases hswap : lf1.fused = false ∧ lf2.fused = true
    · exact ftc_b17_two_leaf_run D hT hm30 h17 he1_le2 lf2 lf1 (by rw [h1x, h2x]; exact hne.symm)
        (by rintro ⟨h, _⟩; rw [hswap.2] at h; cases h)
    · exact ftc_b17_two_leaf_run D hT hm30 h17 he1_le2 lf1 lf2 (by rw [h1x, h2x]; exact hne) hswap
  · by_cases hq1 : 1 ≤ quadCapCount D
    · exact b18_e2_1_a_1_closed D hT hq1 (by omega)
    · by_cases he1p : 1 ≤ singleEarCount D
      · have := b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 he1p; omega
      · have he1_0 : singleEarCount D = 0 := by omega
        obtain ⟨lf1, h1x⟩ := ftc_leaf_cap_extract D hT hx1
        obtain ⟨lf2, h2x⟩ := ftc_leaf_cap_extract D hT hx2
        have hnf1 : lf1.fused = false := by
          by_contra ht; obtain ⟨kE, hkE, _⟩ := lf1.hFused_ear (Bool.eq_true_of_not_eq_false ht)
          have : 0 < singleEarCount D := Finset.card_pos.mpr ⟨kE, hkE⟩; omega
        have hnf2 : lf2.fused = false := by
          by_contra ht; obtain ⟨kE, hkE, _⟩ := lf2.hFused_ear (Bool.eq_true_of_not_eq_false ht)
          have : 0 < singleEarCount D := Finset.card_pos.mpr ⟨kE, hkE⟩; omega
        have hdisj := ftc_leaf_disjoint_leaf D hT lf1 lf2 (by rw [h1x, h2x]; exact hne)
        let c1 := lf1.toItemNonfused hnf1; let c2 := lf2.toItemNonfused hnf2
        exact ftc_run_cap_list D hT (gid := 7)
          (nOrd := 18 - lf1.hLen - lf2.hLen) (fRem := 36 - lf1.hLen - lf2.hLen)
          (bonusMilli := 0) (by omega) [c1, c2]
          (Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨lf1.hLen, ftc_mem_two_to_three lf1.hLen_range,
            List.mem_map.mpr ⟨lf2.hLen, ftc_mem_two_to_three lf2.hLen_range, rfl⟩⟩)))
          (by simp [c1, c2, FtcLeafCap.toItemNonfused, hdisj.1])
          (by simp [c1, c2, FtcLeafCap.toItemNonfused, hdisj.2])
          (by simp [c1, c2, FtcLeafCap.toItemNonfused])
          (fun _ => by simp [c1, c2, FtcLeafCap.toItemNonfused])
          (by simp [c1, c2, ftcAllTax, FtcLeafCap.toItemNonfused])
          (fun _ => by simp [c1, c2, FtcLeafCap.toItemNonfused])
          (by rcases lf1.hLen_range with h1 | h1 <;> rcases lf2.hLen_range with h2 | h2 <;>
              simp [c1, c2, FtcLeafCap.toItemNonfused, lf1.hArc_card, lf2.hArc_card, h1, h2, h18])
          (by rcases lf1.hLen_range with h1 | h1 <;> rcases lf2.hLen_range with h2 | h2 <;>
              simp [c1, c2, FtcLeafCap.toItemNonfused, lf1.hFaces_card, lf2.hFaces_card, h1, h2] <;> omega)
          (by simp [c1, c2, FtcLeafCap.toItemNonfused])
          (fun h => by simp [ocGroupParams] at h)
  · have := b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19; omega

/-! ### Section 4D: Nonclean Tip Fan-Degree Analysis (`excisedTipFanDegree`) -/

/-- A pure-shell single pocket `s` is ear-chord-backed if it sits behind a non-consecutive
`OO` Voronoi chord `{O_{k₁}, O_{k₂}}` on a single Voronoi triangle `{s, O_{k₁}, O_{k₂}}`. -/
def isEarChordBacked (D : RadialStrictVoronoiCover 30 radius) (s : Fin D.m) : Prop :=
  ∃ (k₁ k₂ : Fin D.B) (f : D.Face),
    k₁ ≠ k₂ ∧ k₂ ≠ D.boundary.next k₁ ∧ k₁ ≠ D.boundary.next k₂ ∧
    VoronoiAdjacent D.center (D.boundary.owner k₁) (D.boundary.owner k₂) ∧
    f.val = {s, D.boundary.owner k₁, D.boundary.owner k₂}

/-- Tip fan degree after excising `OOO`-ear/quad-cap chords (assigns `1` to ear-chord-backed pockets). -/
noncomputable def excisedTipFanDegree (D : RadialStrictVoronoiCover 30 radius) : ℕ := by
  classical
  exact (singlePocketSites D).sup fun s => if isEarChordBacked D s then 1 else fanDegree D s

/-- **Unconditional `excisedTipFanDegree D ≥ 1` Across ALL `m = 30` Covers**
(both clean and nonclean, both `.bh` and `.z` regimes). -/
theorem excisedTipFanDegree_pos_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hc1 : 0 < singlePocketCount D) :
    1 ≤ excisedTipFanDegree D := by
  classical
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hc1
  by_cases hfan : 1 ≤ fanDegree D s
  · have hle : (if isEarChordBacked D s then 1 else fanDegree D s) ≤ excisedTipFanDegree D := by
      unfold excisedTipFanDegree; exact Finset.le_sup (f := fun t => if isEarChordBacked D t then 1 else fanDegree D t) hs
    split_ifs at hle <;> omega
  · have hfan0 : fanDegree D s = 0 := by omega
    obtain ⟨k₁, k₂, f, hne, h1, h2, hadj, hfv⟩ :=
      DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.zeroFan_singlePocket_forces_ooo_chord_of_cover D hT hm30 hs hfan0
    have hbk : isEarChordBacked D s := ⟨k₁, k₂, f, hne, h1, h2, hadj, hfv⟩
    have hle : (if isEarChordBacked D s then 1 else fanDegree D s) ≤ excisedTipFanDegree D := by
      unfold excisedTipFanDegree; exact Finset.le_sup (f := fun t => if isEarChordBacked D t then 1 else fanDegree D t) hs
    rw [ite_eq_left hbk] at hle; exact hle

/-- **Nonclean Tip Fan-Degree Dichotomy**: either `1 ≤ maxTipFanDegree D`, OR
`1 ≤ singleEarCount D + quadCapCount D` and there exists a zero-fan ear-chord-backed pocket. -/
theorem tipFanDegree_pos_or_ear_chord_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hc1 : 0 < singlePocketCount D) :
    1 ≤ maxTipFanDegree D ∨
    (1 ≤ singleEarCount D + quadCapCount D ∧
     ∃ s ∈ singlePocketSites D, fanDegree D s = 0 ∧ isEarChordBacked D s) := by
  by_cases hpos : 1 ≤ maxTipFanDegree D
  · exact Or.inl hpos
  · right
    have hgt0 : maxTipFanDegree D = 0 := by omega
    refine ⟨DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.zeroFan_singlePocket_forces_ear_or_quad_of_cover D hT hm30 hc1 hgt0, ?_⟩
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hc1
    have hfan0 : fanDegree D s = 0 := by
      have hle : fanDegree D s ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) hs; omega
    obtain ⟨k₁, k₂, f, hne, h1, h2, hadj, hfv⟩ :=
      DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.zeroFan_singlePocket_forces_ooo_chord_of_cover D hT hm30 hs hfan0
    exact ⟨s, hs, hfan0, k₁, k₂, f, hne, h1, h2, hadj, hfv⟩

/-- Helper: every zero-fan single pocket maps to a face `{s, O_a, O_{a+r}}` on the unique
non-outer chord of an empty-interior `OO`-chord cap (`2 ≤ r`, `r + 14 ≤ D.B`). -/
private lemma ftc_zeroFan_chord_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {s : Fin D.m}
    (hs : s ∈ singlePocketSites D) (hfan0 : fanDegree D s = 0) :
    ∃ (a : Fin D.B) (r : ℕ) (S : Finset D.Face) (f : D.Face),
      2 ≤ r ∧ r + 14 ≤ D.B ∧
      (∀ g ∈ S, g.val ⊆ BoundarySites D) ∧
      (∀ t : Fin r, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
      (∀ t : Fin r, ownerStep D t.val a ∈ oooBoundaryEdges D) ∧
      f ∉ S ∧ f.val = {s, D.boundary.owner a, D.boundary.owner (ownerStep D r a)} ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin r)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D r a), D.boundary.owner a)} := by
  have hB7 := seven_le_boundary D
  have hB19 : D.B ≤ 19 := (ftc_B_bounds D hT).2
  obtain ⟨k₁, k₂, f, hne, h1, h2, hadj, hfv⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.zeroFan_singlePocket_forces_ooo_chord_of_cover D hT hm30 hs hfan0
  let r1 : ℕ := (k₂.val + D.B - k₁.val) % D.B
  have hr1_lt : r1 < D.B := Nat.mod_lt _ (by omega)
  have hr1_eq : ownerStep D r1 k₁ = k₂ := by
    rw [ownerStep_eq_boundaryShift]; apply Fin.ext
    change (k₁.val + r1) % D.B = k₂.val
    dsimp only [r1]; have := k₁.isLt; have := k₂.isLt
    have hmod : (k₁.val + (k₂.val + D.B - k₁.val) % D.B) % D.B = (k₁.val + (k₂.val + D.B - k₁.val)) % D.B := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod, show k₁.val + (k₂.val + D.B - k₁.val) = k₂.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k₂.isLt]
  have hr1_ge2 : 2 ≤ r1 := by
    by_contra hlt; push Not at hlt
    have : r1 = 0 ∨ r1 = 1 := by omega
    rcases this with r0 | r1'
    · rw [r0, ownerStep_eq_boundaryShift, boundaryShift_zero] at hr1_eq; exact hne hr1_eq
    · rw [r1'] at hr1_eq; exact h1 hr1_eq.symm
  have hr2_ge2 : 2 ≤ D.B - r1 := by
    by_contra hlt; push Not at hlt
    have : D.B - r1 = 1 := by omega
    have hback : ownerStep D 1 k₂ = k₁ := by
      rw [← hr1_eq, ownerStep_add, show r1 + 1 = D.B by omega, ownerStep_eq_boundaryShift]
      apply Fin.ext; change (k₁.val + D.B) % D.B = k₁.val; simp [Nat.mod_eq_of_lt k₁.isLt]
    exact h2 hback.symm
  have hsp := oo_chord_short_span_le D hT k₁ (by omega) hr1_lt (hr1_eq.symm ▸ hadj)
  have hsNB : s ∉ BoundarySites D := fun hB =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  by_cases hle : r1 ≤ D.B - r1
  · have hr14 : r1 + 14 ≤ D.B := by rw [min_eq_left hle] at hsp; omega
    obtain ⟨S, hSB, hArcIn, _, _, hDir, _⟩ :=
      DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.oo_chord_insideSites_empty D hT k₁ hr1_ge2 hr14 (hr1_eq.symm ▸ hadj)
    refine ⟨k₁, r1, S, f, hr1_ge2, hr14, hSB, hArcIn,
      fun t => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSB _ (hArcIn t) (boundaryEdgeApex_spec D _).1⟩,
      fun hfS => hsNB (hSB f hfS (by rw [hfv]; simp)),
      by rwa [hr1_eq], hDir⟩
  · have hr14 : (D.B - r1) + 14 ≤ D.B := by rw [min_eq_right (le_of_not_ge hle)] at hsp; omega
    have hback : ownerStep D (D.B - r1) k₂ = k₁ := by
      rw [← hr1_eq, ownerStep_add, show r1 + (D.B - r1) = D.B by omega, ownerStep_eq_boundaryShift]
      apply Fin.ext; change (k₁.val + D.B) % D.B = k₁.val; simp [Nat.mod_eq_of_lt k₁.isLt]
    obtain ⟨S, hSB, hArcIn, _, _, hDir, _⟩ :=
      DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.oo_chord_insideSites_empty D hT k₂ hr2_ge2 hr14 (hback.symm ▸ hadj.symm)
    refine ⟨k₂, D.B - r1, S, f, hr2_ge2, hr14, hSB, hArcIn,
      fun t => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSB _ (hArcIn t) (boundaryEdgeApex_spec D _).1⟩,
      fun hfS => hsNB (hSB f hfS (by rw [hfv]; simp)),
      by rw [hback, hfv]; ext w; simp; tauto, hDir⟩

/-- **Unconditional Zero-Fan Tip Positivity When `e₁ + e₂ < c₁`**:
every zero-fan pure-shell single pocket injects into `singleEarIndices D` (under `CleanSingleEarLayout`)
or forces the unique `B = 18` quad-cap outer chord (`≤ 1 = quadCapCount D`). -/
theorem tipFanDegree_pos_of_ears_lt_c1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hlt : singleEarCount D + quadCapCount D < singlePocketCount D) :
    1 ≤ maxTipFanDegree D := by
  by_contra hnp
  have hgt0 : maxTipFanDegree D = 0 := by omega
  have hzf_eq : (singlePocketSites D).filter (fun s => fanDegree D s = 0) = singlePocketSites D := by
    ext s; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hs; have hle : fanDegree D s ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) hs; omega
  have hle_ears : (singlePocketSites D).card ≤ singleEarCount D + quadCapCount D := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, hq0, _⟩ | ⟨hB18, he1_0, hq1⟩
    · rw [hq0, add_zero]
      have hmap : ∀ s ∈ singlePocketSites D, ∃ (kE : Fin D.B) (hkE : kE ∈ singleEarIndices D),
          s ∈ (rawEarBackFace D (Finset.mem_filter.mp hkE).2.1).val := by
        intro s hs
        have hfan0 : fanDegree D s = 0 :=
          (Finset.mem_filter.mp (show s ∈ (singlePocketSites D).filter (fun s => fanDegree D s = 0) by rw [hzf_eq]; exact hs)).2
        obtain ⟨a, r, S, f, hr2, hr14, hSB, hArcIn, hArcOOO, hfnot, hfv, hDir⟩ :=
          ftc_zeroFan_chord_cap D hT hm30 hs hfan0
        have ha_ooo : a ∈ oooBoundaryEdges D := by
          have h0 := hArcOOO ⟨0, by omega⟩
          rwa [show ownerStep D 0 a = a by rw [ownerStep_eq_boundaryShift, boundaryShift_zero]] at h0
        rw [hCl.1] at ha_ooo
        obtain ⟨kE, hkE, ha_own⟩ := Finset.mem_biUnion.mp ha_ooo
        have hqNot : ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isQuadCap D kE := (Finset.mem_filter.mp hkE).2.2
        have hrawE := (Finset.mem_filter.mp hkE).2.1
        have hown_eq : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D kE = {boundaryPrev D kE, kE} := by
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges
          have hnf : ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isForwardQuadCap D kE := fun h => hqNot (Or.inl h)
          have hnb : ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isBackwardQuadCap D kE := fun h => hqNot (Or.inr h)
          simp [hnf, hnb]
        rw [hown_eq] at ha_own
        let g := rawEarBackFace D hrawE
        obtain ⟨hgne, hga, hgn⟩ := (exists_raw_ear_backFace D hrawE).choose_spec
        have hgcard : (g.val ∩ BoundarySites D).card = 2 := hCl.2 kE hkE
        have hg_not_S : g ∉ S := fun hgS => by
          have hsub : g.val ∩ BoundarySites D = g.val := Finset.inter_eq_left.mpr (hSB g hgS)
          rw [hsub, g.card] at hgcard; omega
        have hchord_mem : ∀ (i j : Fin D.B), i = boundaryPrev D kE → j = D.boundary.next kE →
            boundaryEdgeFace D kE ∈ S →
            (D.boundary.owner i, D.boundary.owner j) ∈ directedBoundaryOf D S ∨
            (D.boundary.owner j, D.boundary.owner i) ∈ directedBoundaryOf D S := fun i j hi hj hE_in => by
          subst hi; subst hj
          by_contra hn; push Not at hn
          exact hg_not_S (ftc_face_across_oo_chord D S hE_in hgne.symm (ftc_next_ne_prev_gen D kE).symm
            (by rw [rawOOOEars_face_val D hrawE]; simp) (by rw [rawOOOEars_face_val D hrawE]; simp)
            hga hgn hn.1 hn.2)
        have har_eq : a = boundaryPrev D kE ∧ r = 2 := by
          have hE_in : boundaryEdgeFace D kE ∈ S := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_own
            rcases ha_own with ha' | ha'
            · have h0 := hArcIn ⟨0, by omega⟩; rw [show ownerStep D 0 a = a by rw [ownerStep_eq_boundaryShift, boundaryShift_zero], ha'] at h0
              exact hrawE.symm ▸ h0
            · have h0 := hArcIn ⟨0, by omega⟩; rw [show ownerStep D 0 a = a by rw [ownerStep_eq_boundaryShift, boundaryShift_zero], ha'] at h0
              exact h0
          have hch := hchord_mem _ _ rfl rfl hE_in
          rw [hDir] at hch
          have hB7 := seven_le_boundary D
          have hnc := ftc_ear_no_consec D kE
          have hnot_out : ∀ x y : Fin D.B, D.boundary.next x ≠ y →
              (D.boundary.owner x, D.boundary.owner y) ∉
                (Finset.univ : Finset (Fin r)).image (fun t =>
                  (D.boundary.owner (ownerStep D t.val a),
                   D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) := fun x y hny hm => by
            obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hm
            exact hny (by rw [← D.owner_injective (congrArg Prod.fst heq)]; exact D.owner_injective (congrArg Prod.snd heq))
          simp only [Finset.mem_union, hnot_out _ _ hnc.1, hnot_out _ _ hnc.2, false_or, Finset.mem_singleton, Prod.mk.injEq] at hch
          rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso
            have hpa : boundaryPrev D kE = ownerStep D r a := D.owner_injective h1
            have hna : D.boundary.next kE = a := D.owner_injective h2
            have hst : ownerStep D (r + 2) a = a := by
              rw [← ownerStep_add, ← hpa]
              change D.boundary.next (D.boundary.next (boundaryPrev D kE)) = a
              rw [boundaryNext_prev, hna]
            rw [ownerStep_eq_boundaryShift] at hst
            have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp (hst.trans (boundaryShift_zero D a).symm); omega
          · have hpa : boundaryPrev D kE = a := D.owner_injective h2
            have hna : D.boundary.next kE = ownerStep D r a := D.owner_injective h1
            have hst : ownerStep D 2 a = ownerStep D r a := by
              have h2p : ownerStep D 2 (boundaryPrev D kE) = D.boundary.next kE := by
                change D.boundary.next (D.boundary.next (boundaryPrev D kE)) = D.boundary.next kE
                rw [boundaryNext_prev]
              calc ownerStep D 2 a = ownerStep D 2 (boundaryPrev D kE) := by rw [← hpa]
                _ = D.boundary.next kE := h2p
                _ = ownerStep D r a := hna
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hst
            exact ⟨hpa.symm, ((boundaryShift_eq_iff D a (by omega) (by omega)).mp hst).symm⟩
        have hfg : f = g := by
          have h1 : D.boundary.owner (boundaryPrev D kE) ∈ f.val := by rw [hfv, har_eq.1]; simp
          have h2 : D.boundary.owner (D.boundary.next kE) ∈ f.val := by
            rw [hfv, har_eq.1, har_eq.2]
            have : ownerStep D 2 (boundaryPrev D kE) = D.boundary.next kE := by
              change D.boundary.next (D.boundary.next (boundaryPrev D kE)) = _; rw [boundaryNext_prev]
            rw [this]; simp
          have hne_pn := (ftc_next_ne_prev_gen D kE).symm
          have h1d := ftc_face_dir_or_swap D f (D.owner_injective.ne hne_pn) h1 h2
          have h2d := ftc_face_dir_or_swap D g (D.owner_injective.ne hne_pn) hga hgn
          have h3d := ftc_face_dir_or_swap D (boundaryEdgeFace D kE) (D.owner_injective.ne hne_pn)
            (by rw [rawOOOEars_face_val D hrawE]; simp) (by rw [rawOOOEars_face_val D hrawE]; simp)
          have hf_ne_E : f ≠ boundaryEdgeFace D kE := fun hEq => hfnot (by
            have hE_in : boundaryEdgeFace D kE ∈ S := by
              have h0 := hArcIn ⟨0, by omega⟩; rw [show ownerStep D 0 a = a by rw [ownerStep_eq_boundaryShift, boundaryShift_zero], har_eq.1] at h0
              exact hrawE.symm ▸ h0
            exact hEq ▸ hE_in)
          rcases h3d with hE_d | hE_s
          · rcases h1d with hf_d | hf_s
            · exact (hf_ne_E (directed_edge_unique D.normalizedCover f _ _ hf_d hE_d)).elim
            · rcases h2d with hg_d | hg_s
              · exact (hgne (directed_edge_unique D.normalizedCover g _ _ hg_d hE_d)).elim
              · exact directed_edge_unique D.normalizedCover f g _ hf_s hg_s
          · rcases h1d with hf_d | hf_s
            · rcases h2d with hg_d | hg_s
              · exact directed_edge_unique D.normalizedCover f g _ hf_d hg_d
              · exact (hgne (directed_edge_unique D.normalizedCover g _ _ hg_s hE_s)).elim
            · exact (hf_ne_E (directed_edge_unique D.normalizedCover f _ _ hf_s hE_s)).elim
        exact ⟨kE, hkE, by change s ∈ g.val; rw [← hfg, hfv]; simp⟩
      -- Map `s ↦ kE` is injective because each `rawEarBackFace` has card 3 and 2 boundary vertices
      have hsub : singlePocketSites D ⊆ (singleEarIndices D).biUnion fun kE =>
          if hk : kE ∈ singleEarIndices D then
            (rawEarBackFace D (Finset.mem_filter.mp hk).2.1).val \ BoundarySites D
          else ∅ := fun s hs => by
        obtain ⟨kE, hkE, hsg⟩ := hmap s hs
        refine Finset.mem_biUnion.mpr ⟨kE, hkE, ?_⟩
        rw [dite_eq_left hkE]
        exact Finset.mem_sdiff.mpr ⟨hsg, fun hB =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1⟩
      calc (singlePocketSites D).card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ kE ∈ singleEarIndices D, (if hk : kE ∈ singleEarIndices D then
              (rawEarBackFace D (Finset.mem_filter.mp hk).2.1).val \ BoundarySites D else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _kE ∈ singleEarIndices D, 1 := Finset.sum_le_sum fun kE hkE => by
            rw [dite_eq_left hkE]
            have h3 : (rawEarBackFace D (Finset.mem_filter.mp hkE).2.1).val.card = 3 :=
              (rawEarBackFace D (Finset.mem_filter.mp hkE).2.1).card
            have h2 := hCl.2 kE hkE
            have hs := Finset.card_sdiff_add_card_inter
              (rawEarBackFace D (Finset.mem_filter.mp hkE).2.1).val (BoundarySites D)
            omega
        _ = singleEarCount D := by simp [singleEarCount]
    · rw [he1_0, zero_add, hq1]
      obtain ⟨qS, f1, f2, hfne, hooo, harc_in, hB1, hB2, hdirQ, hout_not, _, hQgeom, hadj03⟩ :=
        ftc_b18_quad_ooo_eq D hT hm30 hB18 (by omega)
      have hB7 := seven_le_boundary D
      have hne03 : qS ≠ ownerStep D 3 qS := fun h => by
        rw [ownerStep_eq_boundaryShift] at h
        have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega
      have hno03_outer : ¬ ∃ k : Fin D.B, edgeOfAdjacent hadj03 = edgeOfAdjacent (boundary_next_adjacent D k) := by
        rintro ⟨k, hk⟩
        have hv : ({D.boundary.owner qS, D.boundary.owner (ownerStep D 3 qS)} : Finset _) =
            {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := congrArg Subtype.val hk
        have h1 : D.boundary.owner qS ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hv]; simp
        have h2 : D.boundary.owner (ownerStep D 3 qS) ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne03 (D.owner_injective (h1.trans h2.symm))
        · have hk1 := D.owner_injective h1; have hk2 := D.owner_injective h2
          rw [← hk1] at hk2; change ownerStep D 3 qS = ownerStep D 1 qS at hk2
          rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hk2
          have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp hk2; omega
        · have hk1 := D.owner_injective h1; have hk2 := D.owner_injective h2
          rw [← hk2] at hk1
          have hst : ownerStep D 4 qS = qS := by
            rw [show 4 = 3 + 1 by decide, ← ownerStep_add]
            exact hk1.symm
          rw [ownerStep_eq_boundaryShift] at hst
          have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp (hst.trans (boundaryShift_zero D qS).symm); omega
        · exact hne03 (D.owner_injective (h1.trans h2.symm))
      have hex_back : ∃ fB : D.Face, fB ∉ ({f1, f2} : Finset D.Face) ∧
          D.boundary.owner qS ∈ fB.val ∧ D.boundary.owner (ownerStep D 3 qS) ∈ fB.val ∧
          ∀ f : D.Face, f ∉ ({f1, f2} : Finset D.Face) →
            D.boundary.owner qS ∈ f.val → D.boundary.owner (ownerStep D 3 qS) ∈ f.val → f = fB := by
        have hch : (D.boundary.owner (ownerStep D 3 qS), D.boundary.owner qS) ∈ directedBoundaryOf D {f1, f2} := by
          rw [hdirQ]; simp
        obtain ⟨fQ, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hch).1
        obtain ⟨_, _, h1Q, h2Q, _, _, _, _⟩ := directed_edge_owners D.normalizedCover fQ hfd
        have h0u := ftc_edgeCoeff_univ_zero_of_not_outer D (edgeOfAdjacent hadj03) hno03_outer
        have hex_fB : ∃ fB : D.Face, fB ≠ fQ ∧ D.boundary.owner qS ∈ fB.val ∧ D.boundary.owner (ownerStep D 3 qS) ∈ fB.val := by
          by_contra hnone; push Not at hnone
          have hsum1 : edgeCoefficient (DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.faceIndicator D Finset.univ) (edgeOfAdjacent hadj03) = 1 := by
            change (∑ f ∈ Finset.univ, (if f ∈ (Finset.univ : Finset D.Face) then (1 : ZMod 2) else 0) *
              DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary f (edgeOfAdjacent hadj03)) = 1
            rw [Finset.sum_eq_single fQ]
            · unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary
              have ht : touch fQ (edgeOfAdjacent hadj03) := by
                intro z hz; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl; exact h2Q; exact h1Q
              simp [ht]
            · intro f _ hneF
              have hnt : ¬ touch f (edgeOfAdjacent hadj03) := fun ht =>
                hnone f hneF (ht (by simp [edgeOfAdjacent])) (ht (by simp [edgeOfAdjacent]))
              unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary; simp [hnt]
            · intro h; exact (h (Finset.mem_univ _)).elim
          exact zero_ne_one (h0u.symm.trans hsum1)
        obtain ⟨fB, hfBne, h1B, h2B⟩ := hex_fB
        have hB_not : fB ∉ ({f1, f2} : Finset D.Face) := fun hmem => by
          rcases ftc_face_dir_or_swap D fB (D.owner_injective.ne hne03.symm) h2B h1B with hd | hsw
          · exact hfBne (directed_edge_unique D.normalizedCover fB fQ _ hd hfd)
          · exact (Finset.mem_filter.mp hch).2 (Finset.mem_biUnion.mpr ⟨fB, hmem, hsw⟩)
        refine ⟨fB, hB_not, h1B, h2B, fun f hfnot h1f h2f => ?_⟩
        have hswB : (D.boundary.owner qS, D.boundary.owner (ownerStep D 3 qS)) ∈ directedEdges (positiveTriangle fB) := by
          rcases ftc_face_dir_or_swap D fB (D.owner_injective.ne hne03.symm) h2B h1B with hd | hsw
          · exact (hfBne (directed_edge_unique D.normalizedCover fB fQ _ hd hfd)).elim
          · exact hsw
        rcases ftc_face_dir_or_swap D f (D.owner_injective.ne hne03.symm) h2f h1f with hd | hsw
        · exact (hfnot ((directed_edge_unique D.normalizedCover f fQ _ hd hfd) ▸ hfQ)).elim
        · exact directed_edge_unique D.normalizedCover f fB _ hsw hswB
      obtain ⟨fB, _, h1B, h2B, huniq⟩ := hex_back
      have hs_in_fB : ∀ s ∈ singlePocketSites D, s ∈ fB.val \ BoundarySites D := fun s hs => by
        have hfan0 : fanDegree D s = 0 :=
          (Finset.mem_filter.mp (show s ∈ (singlePocketSites D).filter (fun s => fanDegree D s = 0) by rw [hzf_eq]; exact hs)).2
        obtain ⟨a, r, S, f, hr2, hr14, hSB, hArcIn, hArcOOO, _, hfv, hDir⟩ :=
          ftc_zeroFan_chord_cap D hT hm30 hs hfan0
        have har_sub : ∀ t : Fin r, ∃ u : Fin 3, ownerStep D t.val a = ownerStep D u.val qS := fun t => by
          have hm := hArcOOO t; rw [hooo] at hm
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; exact ⟨u, hu.symm⟩
        have hsub_le : r ≤ 3 := by
          have hinj : Function.Injective (fun t : Fin r => ownerStep D t.val a) := fun i j h => by
            change ownerStep D i.val a = ownerStep D j.val a at h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
            exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
          have hsub : (Finset.univ : Finset (Fin r)).image (fun t => ownerStep D t.val a) ⊆ oooBoundaryEdges D := by
            intro j hj; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj; exact hArcOOO t
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hooo,
            Finset.card_image_of_injective _ (fun i j h => by
              rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
              exact Fin.ext ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp h))] at hle
          simpa using hle
        have hf_notQ : f ∉ ({f1, f2} : Finset D.Face) := fun hm => by
          have hsubB : f.val ⊆ BoundarySites D := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> rw [h]; exact hB1; exact hB2
          exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (hsubB (by rw [hfv]; simp)) (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
        have hf_eq_B : f = fB := by
          have hr_cases : r = 2 ∨ r = 3 := by omega
          rcases hr_cases with r2 | r3
          · exfalso
            obtain ⟨u0, hu0⟩ := har_sub ⟨0, by omega⟩
            obtain ⟨u1, hu1⟩ := har_sub ⟨1, by omega⟩
            have hstep : ownerStep D (u0.val + 1) qS = ownerStep D u1.val qS := by
              rw [← ownerStep_add, ← hu0, ← hu1]; rfl
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hstep
            have hu1_eq : u1.val = u0.val + 1 := ((boundaryShift_eq_iff D qS (by omega) (by omega)).mp hstep).symm
            have hne_02 : qS ≠ ownerStep D 2 qS := fun h => by
              rw [ownerStep_eq_boundaryShift] at h
              have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp ((boundaryShift_zero D qS).trans h); omega
            have hne_13 : ownerStep D 1 qS ≠ ownerStep D 3 qS := fun h => by
              rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
              have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp h; omega
            have hu0_cases : u0.val = 0 ∨ u0.val = 1 := by omega
            have ha_eq : a = ownerStep D u0.val qS := hu0
            have ha2_eq : ownerStep D 2 a = ownerStep D (u0.val + 2) qS := by
              rw [ha_eq, ownerStep_add]
            have hdir_outer_in : ∀ (k : Fin D.B) (g : D.Face), g ∈ S →
                D.boundary.owner k ∈ g.val → D.boundary.owner (D.boundary.next k) ∈ g.val →
                (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈ directedBoundaryOf D S :=
              fun k g hgS hk1 hk2 => by
                have hd := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
                  D.boundary D.normalizedCover D.rho_half k g hk1 hk2
                refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g, hgS, hd⟩, fun hr => ?_⟩
                obtain ⟨g', _, hgd'⟩ := Finset.mem_biUnion.mp hr
                exact ftc_outer_edge_no_rev D k g' hgd'
            rcases hQgeom with ⟨hf1v, hf2v⟩ | ⟨hf1v, hf2v⟩
            · rcases hu0_cases with h0 | h1
              · have ha0 : a = qS := by rw [ha_eq, h0]; rfl
                have ha2 : ownerStep D 2 a = ownerStep D 2 qS := by rw [ha2_eq, h0]
                have hd1 := ftc_face_dir_or_swap D f1 (D.owner_injective.ne hne_02) (by rw [hf1v]; simp) (by rw [hf1v]; simp)
                have hd2 := ftc_face_dir_or_swap D f2 (D.owner_injective.ne hne_02) (by rw [hf2v]; simp) (by rw [hf2v]; simp)
                have hdf := ftc_face_dir_or_swap D f (D.owner_injective.ne hne_02) (by rw [hfv, r2, ha0]; simp) (by rw [hfv, r2, ha2]; simp)
                rcases hd1 with h1d | h1s <;> rcases hd2 with h2d | h2s
                · exact hfne (directed_edge_unique D.normalizedCover f1 f2 _ h1d h2d)
                · rcases hdf with hfd | hfs
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f1 _ hfd h1d])
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f2 _ hfs h2s])
                · rcases hdf with hfd | hfs
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f2 _ hfd h2d])
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f1 _ hfs h1s])
                · exact hfne (directed_edge_unique D.normalizedCover f1 f2 _ h1s h2s)
              · have ha1 : a = ownerStep D 1 qS := by rw [ha_eq, h1]
                have hb1S : f1 ∈ S := by
                  have hbf : boundaryEdgeFace D (ownerStep D 1 qS) = f1 :=
                    (boundaryEdgeFace_unique D (ownerStep D 1 qS) (by rw [hf1v]; simp) (by rw [hf1v]; change D.boundary.owner (ownerStep D 2 qS) ∈ _; simp)).symm
                  have := hArcIn ⟨0, by omega⟩; rw [show ownerStep D 0 a = a by rw [ownerStep_eq_boundaryShift, boundaryShift_zero], ha1, hbf] at this; exact this
                have hd01 := hdir_outer_in qS f1 hb1S (by rw [hf1v]; simp)
                  (by rw [hf1v]; change D.boundary.owner (ownerStep D 1 qS) ∈ _; simp)
                rw [hDir] at hd01
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq] at hd01
                rcases hd01 with ⟨t, hx, _⟩ | ⟨hx, _⟩
                · have htx := D.owner_injective hx; have htlt : t.val < 2 := r2 ▸ t.isLt
                  rw [ha1, ownerStep_add, ownerStep_eq_boundaryShift] at htx
                  have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp (htx.trans (boundaryShift_zero D qS).symm); omega
                · have htx := D.owner_injective hx; rw [r2, ha2_eq, h1] at htx
                  rw [ownerStep_eq_boundaryShift] at htx
                  have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp (htx.symm.trans (boundaryShift_zero D qS).symm); omega
            · rcases hu0_cases with h0 | h1
              · have ha0 : a = qS := by rw [ha_eq, h0]; rfl
                have hb2S : f2 ∈ S := by
                  have hbf : boundaryEdgeFace D (ownerStep D 1 qS) = f2 :=
                    (boundaryEdgeFace_unique D (ownerStep D 1 qS) (by rw [hf2v]; simp) (by rw [hf2v]; change D.boundary.owner (ownerStep D 2 qS) ∈ _; simp)).symm
                  have := hArcIn ⟨1, by omega⟩; rw [show ownerStep D 1 a = ownerStep D 1 qS by rw [ha0], hbf] at this; exact this
                have hd23 := hdir_outer_in (ownerStep D 2 qS) f2 hb2S (by rw [hf2v]; simp)
                  (by rw [hf2v]; change D.boundary.owner (ownerStep D 3 qS) ∈ _; simp)
                rw [hDir] at hd23
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq] at hd23
                rcases hd23 with ⟨t, hx, _⟩ | ⟨_, hy⟩
                · have htx := D.owner_injective hx
                  rw [ha0, ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at htx
                  have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp htx; omega
                · have hty := D.owner_injective hy; rw [ha0] at hty
                  change ownerStep D 1 (ownerStep D 2 qS) = qS at hty
                  rw [ownerStep_add, ownerStep_eq_boundaryShift] at hty
                  have := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp (hty.trans (boundaryShift_zero D qS).symm); omega
              · have ha1 : a = ownerStep D 1 qS := by rw [ha_eq, h1]
                have ha2 : ownerStep D 2 a = ownerStep D 3 qS := by rw [ha2_eq, h1]
                have hd1 := ftc_face_dir_or_swap D f1 (D.owner_injective.ne hne_13) (by rw [hf1v]; simp) (by rw [hf1v]; simp)
                have hd2 := ftc_face_dir_or_swap D f2 (D.owner_injective.ne hne_13) (by rw [hf2v]; simp) (by rw [hf2v]; simp)
                have hdf := ftc_face_dir_or_swap D f (D.owner_injective.ne hne_13) (by rw [hfv, r2, ha1]; simp) (by rw [hfv, r2, ha2]; simp)
                rcases hd1 with h1d | h1s <;> rcases hd2 with h2d | h2s
                · exact hfne (directed_edge_unique D.normalizedCover f1 f2 _ h1d h2d)
                · rcases hdf with hfd | hfs
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f1 _ hfd h1d])
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f2 _ hfs h2s])
                · rcases hdf with hfd | hfs
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f2 _ hfd h2d])
                  · exact hf_notQ (by simp [directed_edge_unique D.normalizedCover f f1 _ hfs h1s])
                · exact hfne (directed_edge_unique D.normalizedCover f1 f2 _ h1s h2s)
          · obtain ⟨u0, hu0⟩ := har_sub ⟨0, by omega⟩
            obtain ⟨u2, hu2⟩ := har_sub ⟨2, by omega⟩
            have hst : ownerStep D (u0.val + 2) qS = ownerStep D u2.val qS := by
              rw [← ownerStep_add, ← hu0, ← hu2, ownerStep_add]
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hst
            have hcmp := (boundaryShift_eq_iff D qS (by omega) (by omega)).mp hst
            have hu0_eq : u0.val = 0 := by omega
            have ha_eq : a = qS := by
              have h0 : ownerStep D 0 a = a := by rw [ownerStep_eq_boundaryShift, boundaryShift_zero]
              rw [← h0, show (0 : ℕ) = (⟨0, by omega⟩ : Fin r).val from rfl, hu0, hu0_eq]; rfl
            exact huniq f hf_notQ (by rw [hfv, ha_eq]; simp) (by rw [hfv, ha_eq, r3]; simp)
        exact Finset.mem_sdiff.mpr ⟨hf_eq_B ▸ (by rw [hfv]; simp), fun hB =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1⟩
      have hcard_le : (fB.val \ BoundarySites D).card ≤ 1 := by
        have h3 := fB.card
        have hsubO : ({D.boundary.owner qS, D.boundary.owner (ownerStep D 3 qS)} : Finset (Fin D.m)) ⊆ fB.val ∩ BoundarySites D := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h1B, D.boundary.owner_boundary _⟩
          · exact Finset.mem_inter.mpr ⟨h2B, D.boundary.owner_boundary _⟩
        have h2le : 2 ≤ (fB.val ∩ BoundarySites D).card :=
          (Finset.card_pair (D.owner_injective.ne hne03)).symm ▸ Finset.card_le_card hsubO
        have hs := Finset.card_sdiff_add_card_inter fB.val (BoundarySites D)
        omega
      exact (Finset.card_le_card hs_in_fB).trans hcard_le
  exact absurd (hlt.trans_le hle_ears) (by omega)

/-! ### Section 4E: Euler & Deep-Shell Conservation Bounds -/

/-- **Unconditional `m = 30 → deepCount D ≤ 23 - D.B`** (from `shell_ge_seven`). -/
theorem m30_deepCount_le_23_sub_B (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    deepCount D ≤ 23 - D.B := by
  have hs := site_decomposition D
  have hk := shell_ge_seven D hT.1
  have hd : deepCount D = (DeepSites D).card := rfl
  omega

/-- **Unconditional `m = 30, B = 15 → deepCount D ≤ 7`** (from `b15_shellCount_ge_eight_of_cover`). -/
theorem b15_deepCount_le_seven (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB15 : D.B = 15) :
    deepCount D ≤ 7 := by
  have hs := site_decomposition D
  have hk := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.b15_shellCount_ge_eight_of_cover D hT hm30 hB15
  omega

/-- **Exact Pure-Shell + Deep-Shell Conservation on `m = 30`**:
`c₁ + 2 c₂ + |deepShellSites D| = 30 - D.B - deepCount D`. -/
theorem m30_pocket_plus_deepShell_eq (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    singlePocketCount D + 2 * doublePocketCount D + (deepShellSites D).card =
      30 - D.B - deepCount D := by
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hpart : ShellSites D = pureShellSites D ∪ deepShellSites D := by
    ext s; simp only [Finset.mem_union, pureShellSites, deepShellSites, Finset.mem_filter]
    by_cases hs : s ∈ ShellSites D
    · simp only [hs, true_and]; by_cases hd : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center s z
      · exact ⟨fun _ => Or.inr hd, fun _ => trivial⟩
      · push Not at hd; exact ⟨fun _ => Or.inl hd, fun _ => trivial⟩
    · simp [hs]
  have hdisj : Disjoint (pureShellSites D) (deepShellSites D) := Finset.disjoint_left.mpr fun s hP hD => by
    obtain ⟨_, z, hzD, hzA⟩ := Finset.mem_filter.mp hD
    exact (Finset.mem_filter.mp hP).2 z hzD hzA
  have hcard : shellCount D = (pureShellSites D).card + (deepShellSites D).card := by
    rw [← ShellSites_card, hpart, Finset.card_union_of_disjoint hdisj]
  have hsd := site_decomposition D
  omega

/-- **Non-Leaf Single Pocket With Positive Fan Forces `2 ≤ (deepShellSites D).card`** on `m = 30`. -/
theorem m30_nonLeaf_singlePocket_deepShell_ge_two (D : RadialStrictVoronoiCover 30 radius)
    (_hm30 : D.m = 30) {s : Fin D.m} (hs : s ∈ singlePocketSites D)
    (hnLeaf : s ∉ attachedLeafSites D) (hfan : 1 ≤ fanDegree D s) :
    2 ≤ (deepShellSites D).card := by
  have hsP : s ∈ pureShellSites D := (Finset.mem_filter.mp hs).1
  have hsSh : s ∈ ShellSites D := (Finset.mem_filter.mp hsP).1
  have hsub : neighbors D.center s ∩ D.interiorSites ⊆ deepShellSites D := fun w hw => by
    obtain ⟨hwN, hwI⟩ := Finset.mem_inter.mp hw
    have hwA : VoronoiAdjacent D.center s w := (Finset.mem_filter.mp hwN).2
    have hwNotD : w ∉ DeepSites D := fun hD => (Finset.mem_filter.mp hsP).2 w hD hwA
    have hwSh : w ∈ ShellSites D := by
      rcases site_trichotomy D w with hB | hS | hD
      · exact (((mem_interiorSites_iff D w).mp hwI) hB).elim
      · exact hS
      · exact (hwNotD hD).elim
    have hwNotP : w ∉ pureShellSites D := fun hP => (Finset.mem_filter.mp hs).2 w hP hwA
    refine Finset.mem_filter.mpr ⟨hwSh, ?_⟩
    by_contra hnone; push Not at hnone
    exact hwNotP (Finset.mem_filter.mpr ⟨hwSh, hnone⟩)
  have hge2 : 2 ≤ (neighbors D.center s ∩ D.interiorSites).card := by
    by_contra hlt; push Not at hlt
    exact hnLeaf (Finset.mem_filter.mpr ⟨hsSh, by omega, hfan⟩)
  exact hge2.trans (Finset.card_le_card hsub)

/-! ## Section 5: Exact K4 Slice Parameter-Box Routers & Tail Closures -/

/-- Exact K4 slice parameter boxes matching the `42` `summary.topoB151719HConn` slices
(restricted to `m = 30, d ≤ 23 - B`). -/
def TopoB151719K4Slice (B d e1 e2 a c2 c1 : ℕ) : Prop :=
  e2 = 0 ∧
  ((B = 16 ∧
    ((e1 = 0 ∧ a = 1 ∧ c2 = 0 ∧ (d = 6 ∨ d = 7)) ∨
     (e1 = 0 ∧ a = 0 ∧ c2 ≤ 1 ∧ (d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7)) ∨
     (e1 = 1 ∧ a = 0 ∧ c2 ≤ 1 ∧ (d = 5 ∨ d = 6 ∨ d = 7)))) ∨
   (B = 17 ∧
    ((e1 = 0 ∧ a = 1 ∧ c2 = 0 ∧ (d = 5 ∨ d = 6)) ∨
     (e1 = 1 ∧ a = 1 ∧ c2 = 0 ∧ (d = 5 ∨ d = 6)) ∨
     (e1 = 2 ∧ a = 1 ∧ c2 = 0 ∧ (d = 5 ∨ d = 6)) ∨
     (e1 = 0 ∧ a = 0 ∧ c2 ≤ 1 ∧ ((d = 3 ∧ 1 ≤ c1) ∨ d = 4 ∨ d = 5 ∨ d = 6)) ∨
     (e1 = 1 ∧ a = 0 ∧ c2 ≤ 1 ∧ (d = 4 ∨ d = 5 ∨ d = 6)) ∨
     (e1 = 2 ∧ a = 0 ∧ c2 ≤ 1 ∧ (d = 4 ∨ d = 5 ∨ d = 6)))))

/-- Exact remaining `B ∈ {15, 16, 17, 19}` overflow tuples outside both `multiDeepFamilyTable`
and the `42` `summary.topoB151719HConn` K4 slices (including the `4` `NO_FAM_NO_K4` tuples at
`(15, 7)` and `(19, 4)` and non-sliced `c₁ > fam_c1Max` tuples). -/
def TopoB151719K4Residual (B d e1 e2 a c2 c1 : ℕ) : Prop :=
  e2 = 0 ∧
  ((B = 15 ∧ e1 = 0 ∧ a = 0 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 7) ∨
   (B = 16 ∧ e1 ≤ 1 ∧ a = 0 ∧ c2 ≤ 1 ∧ (d = 2 ∨ d = 3)) ∨
   (B = 16 ∧ e1 = 1 ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 4) ∨
   (B = 16 ∧ e1 = 0 ∧ a = 1 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 5) ∨
   (B = 17 ∧ e1 ≤ 2 ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 2) ∨
   (B = 17 ∧ e1 = 0 ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 3 ∧ c1 = 0) ∨
   (B = 17 ∧ (e1 = 1 ∨ e1 = 2) ∧ a = 0 ∧ c2 ≤ 1 ∧ d = 3) ∨
   (B = 17 ∧ e1 ≤ 2 ∧ a = 1 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 4) ∨
   (B = 19 ∧ e1 ≤ 2 ∧ a = 0 ∧ c2 = 0 ∧ 2 ≤ d ∧ d ≤ 4))

/-- Complete parameter-box route for `.summary .topoB151719HConn` (`m = 30, d ≥ 2`). -/
def TopoB151719K4Route (B d e1 e2 a c2 c1 : ℕ) : Prop :=
  TopoB151719K4Slice B d e1 e2 a c2 c1 ∨ TopoB151719K4Residual B d e1 e2 a c2 c1

/-- Exact K4 slice parameter boxes matching the `27` `summary.topoB18M3SGe1HConn` slices
(restricted to `m = 30, d ≤ 5`). -/
def TopoB18K4Slice (d e1 e2 a c2 _c1 : ℕ) : Prop :=
  (e2 = 0 ∧ a = 1 ∧ e1 = 0 ∧ c2 = 0 ∧ (d = 4 ∨ d = 5)) ∨
  (e2 = 0 ∧ a = 0 ∧ e1 = 0 ∧ c2 ≤ 1 ∧ (d = 3 ∨ d = 4 ∨ d = 5)) ∨
  (e2 = 0 ∧ a = 0 ∧ e1 = 1 ∧ c2 ≤ 1 ∧ (d = 3 ∨ d = 4 ∨ d = 5)) ∨
  (e2 = 0 ∧ a = 0 ∧ e1 = 2 ∧ c2 ≤ 1 ∧ (d = 3 ∨ d = 4 ∨ d = 5)) ∨
  (e2 = 0 ∧ a = 0 ∧ e1 = 3 ∧ c2 ≤ 1 ∧ (d = 3 ∨ d = 4)) ∨
  (e2 = 0 ∧ a = 0 ∧ e1 = 3 ∧ c2 = 0 ∧ d = 5) ∨
  (e2 = 1 ∧ a = 0 ∧ e1 = 0 ∧ c2 ≤ 1 ∧ (d = 2 ∨ d = 3 ∨ d = 4)) ∨
  (e2 = 1 ∧ a = 0 ∧ e1 = 0 ∧ c2 = 0 ∧ d = 5)

/-- Exact remaining `B = 18` overflow tuples outside both `multiDeepFamilyTable` and the `27`
`summary.topoB18M3SGe1HConn` K4 slices (the `2` `(d = 5, c₂ = 1)` `NO_FAM_NO_K4` tuples plus
non-sliced `c₁ > fam_c1Max` tuples at `d = 2` and `(d = 3, a = 1)`). -/
def TopoB18K4Residual (d e1 e2 a c2 _c1 : ℕ) : Prop :=
  (d = 5 ∧ e1 = 3 ∧ e2 = 0 ∧ a = 0 ∧ c2 = 1) ∨
  (d = 5 ∧ e1 = 0 ∧ e2 = 1 ∧ a = 0 ∧ c2 = 1) ∨
  (d = 2 ∧ e2 = 0 ∧ a = 0 ∧ e1 ≤ 3 ∧ c2 ≤ 1) ∨
  (d = 2 ∧ e2 = 0 ∧ a = 1 ∧ e1 = 0 ∧ c2 = 0) ∨
  (d = 3 ∧ e2 = 0 ∧ a = 1 ∧ e1 = 0 ∧ c2 = 0)

/-- Complete parameter-box route for `.summary .topoB18M3SGe1HConn` (`m = 30, d ≥ 2`). -/
def TopoB18K4Route (d e1 e2 a c2 c1 : ℕ) : Prop :=
  TopoB18K4Slice d e1 e2 a c2 c1 ∨ TopoB18K4Residual d e1 e2 a c2 c1

/-- Exact completeness of `TopoB151719K4Route` on all frontend-legal `B ∈ {15, 16, 17, 19}` tuples. -/
theorem topoB151719K4Route_complete {B d e1 e2 a c2 c1 : ℕ}
    (hB : B = 15 ∨ B = 16 ∨ B = 17 ∨ B = 19) (hd2 : 2 ≤ d) (hdHi : d ≤ 23 - B)
    (hd15 : B = 15 → d ≤ 7) (he2 : e2 = 0)
    (he1 : (B = 15 → e1 = 0) ∧ (B = 16 → e1 ≤ 1) ∧ (B = 17 → e1 ≤ 2) ∧ (B = 19 → e1 ≤ 2))
    (hc2 : c2 ≤ 1) (hc2B : (B = 15 ∨ B = 19) → c2 = 0)
    (ha : a ≤ 1) (haB : (B = 15 ∨ B = 19) → a = 0)
    (haE1 : B = 16 → 1 ≤ e1 → a = 0)
    (hNoAC2 : 1 ≤ a → 1 ≤ c2 → False) :
    TopoB151719K4Route B d e1 e2 a c2 c1 := by
  subst he2
  rcases hB with rfl | rfl | rfl | rfl
  · right; refine ⟨rfl, Or.inl ⟨rfl, he1.1 rfl, haB (Or.inl rfl), hc2B (Or.inl rfl), hd2, hd15 rfl⟩⟩
  · have hde : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    have he1c : e1 = 0 ∨ e1 = 1 := by have := he1.2.1 rfl; omega
    have hac : a = 0 ∨ a = 1 := by omega
    rcases hac with rfl | rfl
    · rcases he1c with rfl | rfl
      · rcases hde with rfl | rfl | rfl | rfl | rfl | rfl
        · right; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega, rfl, hc2, Or.inl rfl⟩)⟩
        · right; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega, rfl, hc2, Or.inr rfl⟩)⟩
        · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inl rfl⟩)⟩⟩
        · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩)⟩⟩
        · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inr (Or.inl rfl))⟩)⟩⟩
        · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inr (Or.inr rfl))⟩)⟩⟩
      · rcases hde with rfl | rfl | rfl | rfl | rfl | rfl
        · right; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega, rfl, hc2, Or.inl rfl⟩)⟩
        · right; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega, rfl, hc2, Or.inr rfl⟩)⟩
        · right; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, rfl⟩))⟩
        · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, hc2, Or.inl rfl⟩)⟩⟩
        · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩)⟩⟩
        · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, hc2, Or.inr (Or.inr rfl)⟩)⟩⟩
    · have hc20 : c2 = 0 := by by_contra h; exact hNoAC2 (by omega) (by omega)
      have he10 : e1 = 0 := by by_contra h; exact absurd (haE1 rfl (by omega)) (by omega)
      subst hc20; subst he10
      rcases hde with rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩)))⟩
      · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩)))⟩
      · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩)))⟩
      · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩)))⟩
      · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩⟩⟩
      · left; exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩⟩⟩
  · have hde : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    have he1c : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 := by have := he1.2.2.1 rfl; omega
    have hac : a = 0 ∨ a = 1 := by omega
    rcases hac with rfl | rfl
    · rcases he1c with rfl | rfl | rfl
      · rcases hde with rfl | rfl | rfl | rfl | rfl
        · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, hc2, rfl⟩))))⟩
        · by_cases hc10 : c1 = 0
          · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, rfl, hc10⟩)))))⟩
          · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inl ⟨rfl, by omega⟩⟩)))⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩)))⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inr (Or.inl rfl))⟩)))⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inr (Or.inr rfl))⟩)))⟩⟩
      · rcases hde with rfl | rfl | rfl | rfl | rfl
        · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, hc2, rfl⟩))))⟩
        · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl, hc2, rfl⟩))))))⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inl rfl⟩))))⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩))))⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc2, Or.inr (Or.inr rfl)⟩))))⟩⟩
      · rcases hde with rfl | rfl | rfl | rfl | rfl
        · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, hc2, rfl⟩))))⟩
        · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl, rfl, hc2, rfl⟩))))))⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hc2, Or.inl rfl⟩))))⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩))))⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hc2, Or.inr (Or.inr rfl)⟩))))⟩⟩
    · have hc20 : c2 = 0 := by by_contra h; exact hNoAC2 (by omega) (by omega)
      subst hc20
      rcases hde with rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, he1.2.2.1 rfl, rfl, rfl, by omega, by omega⟩)))))))⟩
      · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, he1.2.2.1 rfl, rfl, rfl, by omega, by omega⟩)))))))⟩
      · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, he1.2.2.1 rfl, rfl, rfl, by omega, by omega⟩)))))))⟩
      · rcases he1c with rfl | rfl | rfl
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩)⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩))⟩⟩
      · rcases he1c with rfl | rfl | rfl
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩)⟩⟩
        · left; exact ⟨rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩))⟩⟩
  · right; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, he1.2.2.2 rfl, haB (Or.inr rfl), hc2B (Or.inr rfl), hd2, by omega⟩)))))))⟩

/-- Exact completeness of `TopoB18K4Route` on all frontend-legal `B = 18` tuples. -/
theorem topoB18K4Route_complete {d e1 e2 a c2 c1 : ℕ}
    (hd2 : 2 ≤ d) (hd5 : d ≤ 5)
    (hwl : (e2 = 0 ∧ e1 ≤ 3) ∨ (e1 = 0 ∧ e2 = 1 ∧ a = 0))
    (hc2 : c2 ≤ 1) (ha : a ≤ 1)
    (haE1 : 1 ≤ e1 → a = 0) (hNoAC2 : 1 ≤ a → 1 ≤ c2 → False) :
    TopoB18K4Route d e1 e2 a c2 c1 := by
  have hde : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hwl with ⟨rfl, he1_3⟩ | ⟨rfl, rfl, rfl⟩
  · have hac : a = 0 ∨ a = 1 := by omega
    have he1c : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 ∨ e1 = 3 := by omega
    rcases hac with rfl | rfl
    · rcases he1c with rfl | rfl | rfl | rfl
      · rcases hde with rfl | rfl | rfl | rfl
        · right; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, hc2⟩))
        · left; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inl rfl⟩)
        · left; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩)
        · left; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inr rfl)⟩)
      · rcases hde with rfl | rfl | rfl | rfl
        · right; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, hc2⟩))
        · left; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inl rfl⟩))
        · left; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩))
        · left; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inr rfl)⟩))
      · rcases hde with rfl | rfl | rfl | rfl
        · right; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, hc2⟩))
        · left; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inl rfl⟩)))
        · left; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩)))
        · left; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inr rfl)⟩)))
      · rcases hde with rfl | rfl | rfl | rfl
        · right; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, hc2⟩))
        · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inl rfl⟩))))
        · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr rfl⟩))))
        · have : c2 = 0 ∨ c2 = 1 := by omega
          rcases this with rfl | rfl
          · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
          · right; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hc20 : c2 = 0 := by by_contra h; exact hNoAC2 (by omega) (by omega)
      have he10 : e1 = 0 := by by_contra h; exact absurd (haE1 (by omega)) (by omega)
      subst hc20; subst he10
      rcases hde with rfl | rfl | rfl | rfl
      · right; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
      · right; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))
      · left; exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      · left; exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
  · rcases hde with rfl | rfl | rfl | rfl
    · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inl rfl⟩))))))
    · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inl rfl)⟩))))))
    · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc2, Or.inr (Or.inr rfl)⟩))))))
    · have : c2 = 0 ∨ c2 = 1 := by omega
      rcases this with rfl | rfl
      · left; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))))))
      · right; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- **Consolidated Tail Closure of `OutsideMultiDeepCells D` Directly on `D`**:
pre-supplies ALL unconditional `m = 30` leaf caps, double-pocket caps, disjointness, Euler bounds,
and `tipFanDegree_pos_of_ears_lt_c1`, isolating only the zero-fan ear-chord residual and the
filtered overflow tuple hypothesis. -/
theorem outsideMultiDeepCells_tail_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hOut : OutsideMultiDeepCells D)
    (hZeroFan : 0 < singlePocketCount D → singlePocketCount D ≤ singleEarCount D + quadCapCount D →
      (∃ s ∈ singlePocketSites D, fanDegree D s = 0 ∧ isEarChordBacked D s) → False)
    (hOverflow :
      inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      deepCount D ≤ 23 - D.B → (D.B = 15 → deepCount D ≤ 7) →
      doublePocketCount D ≤ 1 → attachedLeafCount D ≤ 1 →
      ((D.B = 15 ∨ D.B = 19) → attachedLeafCount D = 0 ∧ doublePocketCount D = 0) →
      ((D.B = 16 ∨ D.B = 18) → 1 ≤ singleEarCount D → attachedLeafCount D = 0) →
      (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) →
      ((CleanSingleEarLayout D ∧ quadCapCount D = 0 ∧
          ((D.B = 15 ∧ singleEarCount D = 0 ∧ doublePocketCount D = 0) ∨
           (D.B = 16 ∧ singleEarCount D ≤ 1) ∨
           (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
           (D.B = 18 ∧ singleEarCount D ≤ 3) ∨
           (D.B = 19 ∧ singleEarCount D ≤ 2))) ∨
       (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 0)) →
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card →
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) →
      False) : False := by
  have hTip : 0 < singlePocketCount D → 1 ≤ maxTipFanDegree D := fun hc1 => by
    by_cases hlt : singleEarCount D + quadCapCount D < singlePocketCount D
    · exact tipFanDegree_pos_of_ears_lt_c1 D hT hm30 hlt
    · rcases tipFanDegree_pos_or_ear_chord_of_cover D hT hm30 hc1 with hpos | ⟨_, hex⟩
      · exact hpos
      · exact (hZeroFan hc1 (by omega) hex).elim
  refine outsideMultiDeepCells_closed D hT hm30 hOut hTip fun hfam hwl hcons hadj => ?_
  exact hOverflow hfam (m30_deepCount_le_23_sub_B D hT hm30) (b15_deepCount_le_seven D hT hm30)
    (doublePocketCount_le_one_of_m30 D hT hm30) (attachedLeafCount_le_one_of_m30 D hT hm30)
    (fun hB => by
      rcases hB with h15 | h19
      · exact ⟨b15_attachedLeafCount_eq_zero_of_cover D hT hm30 h15,
               b15_doublePocketCount_eq_zero_of_cover D hT hm30 h15⟩
      · exact ⟨b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19,
               b19_doublePocketCount_eq_zero_of_cover D hT hm30 h19⟩)
    (fun hB he1 => by
      rcases hB with h16 | h18
      · exact b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h16 he1
      · exact b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 he1)
    (fun x hx e he => by
      by_contra hnot; exact disjoint_attachedLeaf_doublePocket_excluded_of_m30 D hT hm30 hx he hnot)
    hwl hcons hadj

/-- **Consolidated Tail Closure of Summary Cell `.topoB151719HConn` Directly on `D`**:
discharges ALL `d = 1` nonclean branches, ALL `B ∈ {15, 16, 17, 19}` leaf/double-pocket/Euler caps,
and `tipFanDegree_pos_of_ears_lt_c1`, routing every remaining legal tuple into the exact
`TopoB151719K4Route` parameter box (split into `TopoB151719K4Slice` and `TopoB151719K4Residual`). -/
theorem topoB151719HConn_tail_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoB151719HConn))
    (hZeroFan : 0 < singlePocketCount D → singlePocketCount D ≤ singleEarCount D + quadCapCount D →
      (∃ s ∈ singlePocketSites D, fanDegree D s = 0 ∧ isEarChordBacked D s) → False)
    (hRoute :
      D.m = 30 → 2 ≤ deepCount D → D.B ≠ 18 →
      inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      CleanSingleEarLayout D →
      (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) →
      (1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False) →
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card →
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) →
      TopoB151719K4Route D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) →
      False)
    (hNoAC2 : D.m = 30 → 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D →
      (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) → False) : False := by
  have hTip : 0 < singlePocketCount D → 1 ≤ maxTipFanDegree D := fun hc1 => by
    have hm30 : D.m = 30 := by
      dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
      rcases hApp with ⟨hNc, _⟩ | ⟨hm, _⟩
      · exact hNc.1
      · exact hm
    by_cases hlt : singleEarCount D + quadCapCount D < singlePocketCount D
    · exact tipFanDegree_pos_of_ears_lt_c1 D hT hm30 hlt
    · rcases tipFanDegree_pos_or_ear_chord_of_cover D hT hm30 hc1 with hpos | ⟨_, hex⟩
      · exact hpos
      · exact (hZeroFan hc1 (by omega) hex).elim
  refine topoB151719HConn_closed D hT hApp hTip fun hm30 hd2 hBne18 hfam hCl hq0 hB hcons hadj => ?_
  have hEmb : ∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e := fun x hx e he => by
    by_contra hnot; exact disjoint_attachedLeaf_doublePocket_excluded_of_m30 D hT hm30 hx he hnot
  have hNo : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False :=
    fun ha hc => hNoAC2 hm30 ha hc hEmb
  have hB' : D.B = 15 ∨ D.B = 16 ∨ D.B = 17 ∨ D.B = 19 := by
    rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hrt := topoB151719K4Route_complete (c1 := singlePocketCount D) hB' hd2
    (m30_deepCount_le_23_sub_B D hT hm30) (b15_deepCount_le_seven D hT hm30) hq0
    ⟨fun h => by rcases hB with ⟨_, he, _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> omega,
     fun h => by rcases hB with ⟨h', _⟩ | ⟨_, he⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> omega,
     fun h => by rcases hB with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, he⟩ | ⟨h', _⟩ <;> omega,
     fun h => by rcases hB with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, he⟩ <;> omega⟩
    (doublePocketCount_le_one_of_m30 D hT hm30)
    (fun h => by
      rcases h with h15 | h19
      · exact b15_doublePocketCount_eq_zero_of_cover D hT hm30 h15
      · exact b19_doublePocketCount_eq_zero_of_cover D hT hm30 h19)
    (attachedLeafCount_le_one_of_m30 D hT hm30)
    (fun h => by
      rcases h with h15 | h19
      · exact b15_attachedLeafCount_eq_zero_of_cover D hT hm30 h15
      · exact b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19)
    (b16_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30) hNo
  exact hRoute hm30 hd2 hBne18 hfam hCl hEmb hNo hcons hadj hrt

/-- **Consolidated Tail Closure of Summary Cell `.topoB18M3SGe1HConn` Directly on `D`**:
discharges ALL `B = 18` leaf/double-pocket/Euler caps and `tipFanDegree_pos_of_ears_lt_c1`,
routing every remaining legal tuple into the exact `TopoB18K4Route` parameter box
(split into `TopoB18K4Slice` and `TopoB18K4Residual`). -/
theorem topoB18M3SGe1HConn_tail_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoB18M3SGe1HConn))
    (hZeroFan : 0 < singlePocketCount D → singlePocketCount D ≤ singleEarCount D + quadCapCount D →
      (∃ s ∈ singlePocketSites D, fanDegree D s = 0 ∧ isEarChordBacked D s) → False)
    (hNoAC2 : D.m = 30 → D.B = 18 → 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D →
      (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) → False)
    (hRoute :
      D.m = 30 → D.B = 18 → 2 ≤ deepCount D →
      inMultiDeepFamilyTable 18 (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      (∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e) →
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card →
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) →
      TopoB18K4Route (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) →
      False) : False := by
  have hTip : 0 < singlePocketCount D → 1 ≤ maxTipFanDegree D := fun hc1 => by
    dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
    have hm30 := hApp.1
    by_cases hlt : singleEarCount D + quadCapCount D < singlePocketCount D
    · exact tipFanDegree_pos_of_ears_lt_c1 D hT hm30 hlt
    · rcases tipFanDegree_pos_or_ear_chord_of_cover D hT hm30 hc1 with hpos | ⟨_, hex⟩
      · exact hpos
      · exact (hZeroFan hc1 (by omega) hex).elim
  refine topoB18M3SGe1HConn_closed D hT hApp hTip fun hm30 hB18 hd2 hfam hwl18 hcons hadj => ?_
  have hEmb : ∀ x ∈ attachedLeafSites D, ∀ e ∈ doublePocketEdges D, x ∈ e := fun x hx e he => by
    by_contra hnot; exact disjoint_attachedLeaf_doublePocket_excluded_of_m30 D hT hm30 hx he hnot
  have hwl' : (quadCapCount D = 0 ∧ singleEarCount D ≤ 3) ∨
      (singleEarCount D = 0 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 0) := by
    rcases hwl18 with ⟨_, hq0, he3⟩ | hq1
    · exact Or.inl ⟨hq0, he3⟩
    · exact Or.inr hq1
  have hrt := topoB18K4Route_complete (c1 := singlePocketCount D) hd2
    (by have := m30_deepCount_le_23_sub_B D hT hm30; omega) hwl'
    (doublePocketCount_le_one_of_m30 D hT hm30) (attachedLeafCount_le_one_of_m30 D hT hm30)
    (b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 hB18)
    (fun ha hc => hNoAC2 hm30 hB18 ha hc hEmb)
  exact hRoute hm30 hB18 hd2 hfam hEmb hcons hadj hrt

/-! ## B18 Double-Pocket Area Exclusion (`B = 18, c₂ = 1, (e₁ = 3, e₂ = 0) ∨ (e₁ = 0, e₂ = 1)`) -/

private def checkB18LineG3Aux (opt : Option (FixedIv × FixedIv)) : Bool :=
  match opt with
  | none => false
  | some (lIv, cOrdIv) =>
    91106 * S ≤ lIv.lo * 10000 &&
    lIv.hi * ocK ≤ ocGroupLHiK 3 * S &&
    (-4523) * S ≤ cOrdIv.lo * 10000 &&
    cOrdIv.hi ≤ a0Iv.lo &&
    a0Iv.hi * 100000 ≤ 129904 * S

private def checkB18LineG3 : Bool := checkB18LineG3Aux (ocGroupLineIv 3)

private lemma checkB18LineG3_ok : checkB18LineG3 = true := by decide +kernel

private lemma checkB18Ear02_ok :
    ocEvalBinK (ocGroupLHiK 3) 0 2 (-1706 * 1000) 0 565166 0 0 0 = true := by decide +kernel

private lemma checkB18M3B_ok :
    ocEvalBinK (ocGroupLHiK 3) 3 3 (-7000 * 1000) 0 565166 0 0 0 = true := by decide +kernel

private lemma checkB18M4_2B_ok :
    ocEvalBinK (ocGroupLHiK 3) 3 4 (-10000 * 1000) 0 1130332 0 0 0 = true := by decide +kernel

private lemma checkB18M5B4a_ok :
    ocEvalBinK (ocGroupLHiK 3) 3 5 (-12000 * 1000) 0 1444390 0 0 0 = true := by decide +kernel

private lemma checkB18M5_2B2A_lo_ok :
    ocEvalBinK (ocGroupLHiK 3) 3 5 (-12800 * 1000) 0 1500000 0 0 0 = true := by decide +kernel

private lemma checkB18M5_2B2A_hi_ok :
    ocEvalBinK (ocGroupLHiK 3) 3 5 (-12800 * 1000) 1500000 1569944 0 4800000 4860000 = true := by
  decide +kernel

private lemma b18_line_g3_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ (L cOrd : ℝ),
      (91106 : ℝ) / 10000 ≤ L ∧ L ≤ (ocGroupLHiK 3 : ℝ) / ocK ∧
      (-4523 : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := by
  have hok := checkB18LineG3_ok
  unfold checkB18LineG3 at hok
  cases hopt : ocGroupLineIv 3 with
  | none => rw [hopt] at hok; cases hok
  | some pL =>
    rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at hok
    unfold checkB18LineG3Aux at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hLlo, hLhi⟩, hclo⟩, hchi⟩, hAhi⟩
    have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
    have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
    obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ :=
      ftc_ordLine_sound D hT (Or.inr (Or.inr rfl))
        (by unfold ocGroupLineIv ocGroupParams at hopt; exact hopt :
          ocOrdLineIv 2 215 36 = some (lIv, cOrdIv))
    refine ⟨L, cOrd, ?_, ?_, ?_, ?_, ?_, fun j => by simpa using hOrd j⟩
    · have h1 : (91106 : ℝ) / 10000 ≤ (lIv.lo : ℝ) / S := by
        rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hLlo
      exact h1.trans hLC.1
    · have h1 : (lIv.hi : ℝ) / S ≤ (ocGroupLHiK 3 : ℝ) / ocK := by
        rw [div_le_div_iff₀ hS hK]; exact_mod_cast hLhi
      exact hLC.2.trans h1
    · have h1 : (-4523 : ℝ) / 10000 ≤ (cOrdIv.lo : ℝ) / S := by
        rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hclo
      exact h1.trans hcC.1
    · exact hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hchi) hS.le).trans a0Iv_contains.1)
    · have h1 : (a0Iv.hi : ℝ) / S ≤ (129904 : ℝ) / 100000 := by
        rw [div_le_div_iff₀ hS (by norm_num)]; exact_mod_cast hAhi
      exact a0Iv_contains.2.trans h1

private lemma b18_ear0_lower {d : ℝ} (hd0 : 0 ≤ d) (hdHi : d ≤ 2 * Real.arcsin (1 / M0)) :
    (-1706 : ℝ) / 1000 < earCapFn 0 d - ((ocGroupLHiK 3 : ℝ) / ocK) * d := by
  have hdK : d ≤ ((565166 : Int) : ℝ) / ocK := by
    simpa [ocBetaHiK] using hdHi.trans ftc_ocKConsts_sound.2.2.2.2.2.1
  have h := ftc_evalBinK_sound (Or.inl rfl) (fun h => by omega) checkB18Ear02_ok
    (by simpa using hd0) hdK ⟨fun h => by omega, fun h => by omega⟩
  have hEq : ((-1706 * 1000 : Int) : ℝ) / (ocK : ℝ) = (-1706 : ℝ) / 1000 := by
    push_cast; unfold ocK; norm_num
  have hCap : ocCapFn 0 2 d = earCapFn 0 d := by unfold ocCapFn; simp
  rwa [hEq, hCap] at h

private lemma b18_psi3_bin_lower {m : Nat} {tgtMilli aK bK wXK wFK : Int}
    (hm1 : 1 ≤ m)
    (hok : ocEvalBinK (ocGroupLHiK 3) 3 m (tgtMilli * 1000) aK bK 0 wXK wFK = true)
    {d : ℝ} (had : (aK : ℝ) / ocK ≤ d) (hdb : d ≤ (bK : ℝ) / ocK)
    (hdM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius) (hz9 : threeEdgeZ m d ≤ 9) :
    (tgtMilli : ℝ) / 1000 < threeEdgePsi m d - ((ocGroupLHiK 3 : ℝ) / ocK) * d := by
  have h := ftc_evalBinK_sound (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hm1) hok had hdb
    ⟨fun h => by omega, fun _ => ⟨hdM, hz9⟩⟩
  have hEq : ((tgtMilli * 1000 : Int) : ℝ) / (ocK : ℝ) = (tgtMilli : ℝ) / 1000 := by
    push_cast; unfold ocK; norm_num; ring
  have hCap : ocCapFn 3 m d = threeEdgePsi m d := by unfold ocCapFn; simp
  rwa [hEq, hCap] at h

private lemma b18_dp_g3_row_lower {m : Nat} {tgtMilli : Int}
    (hm1 : 1 ≤ m) (hLook : ocLookupTgt 3 3 m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d) (hdom : d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9) :
    (tgtMilli : ℝ) / 1000 < threeEdgePsi m d - ((ocGroupLHiK 3 : ℝ) / ocK) * d := by
  have h := ftc_ocCapLower_of_group (gid := 3) (capKind := 3) (m := m) (tgtMilli := tgtMilli)
    (by decide) (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hm1) hLook hd0
    ⟨fun h => by rcases h with h | h <;> omega, fun h => by omega, fun _ => hdom⟩
  have hCap : ocCapFn 3 m d = threeEdgePsi m d := by unfold ocCapFn; simp
  rwa [hCap] at h

private lemma b18_gap_le_two_alpha (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (j : Fin D.B) : scaledPolarGap D j ≤ 2 * ((ocAlphaHiK : ℝ) / ocK) := by
  have hb1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
  have hb2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
  have hb3 := (lemma_B3_scaled D hT.1 j).2
  rw [alphaMax_Q0_eq] at hb1 hb2
  linarith only [hb1, hb2, hb3, ftc_ocKConsts_sound.2.2.2.2.1]

private lemma b18_run_dp_and_extras (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (dp : FtcDpCap D) (extras : List (FtcCapItem D))
    (hExtDisjDP : ∀ c ∈ extras, Disjoint dp.arc c.arc ∧ Disjoint dp.faces c.faces)
    (hExtArcDisj : extras.Pairwise fun a b => Disjoint a.arc b.arc)
    (hExtFaceDisj : extras.Pairwise fun a b => Disjoint a.faces b.faces)
    (hExtNoTax : ∀ c ∈ extras, c.taxFaces = ∅)
    (hExtNotInG2 : ∀ c ∈ extras, dp.g2 ∉ c.faces)
    (hCovRaw : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
      j ∈ ftcAllArc D ((dp.toItem hT) :: extras))
    {kQ : Nat} {dpT : Int}
    (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK 3 : ℝ) / ocK) * dp.d)
    (hExtLo : (kQ : ℝ) * ((-1706 : ℝ) / 1000) ≤
      (extras.map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum)
    (_hExtDelta : (extras.map fun c => c.delta).sum = 0)
    (hMargin : 0 <
      2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) -
      ((4523 : ℝ) / 10000) * ((18 - min dp.m 6 - (extras.map fun c => c.arc.card).sum : Nat) : ℝ) +
      ((dpT + 180 - 1706 * (kQ : Int) : Int) : ℝ) / 1000 -
      ((129904 : ℝ) / 100000) * ((35 - min dp.m 6 - (extras.map fun c => c.faces.card).sum : Nat) : ℝ)) :
    False := by
  let cD := dp.toItem hT
  let items := cD :: extras
  let remE : Finset (Fin D.B) := Finset.univ \ ftcAllArc D items
  let Fout : Finset D.Face := Finset.univ \ ftcAllFaces D items
  let Δ : Nat := dp.m - min dp.m 6
  let nOrd : Nat := 18 - min dp.m 6 - (extras.map fun c => c.arc.card).sum
  let fRem : Nat := 35 - min dp.m 6 - (extras.map fun c => c.faces.card).sum
  have hF : D.faces.card = 40 := by have := ftc_m30_face_card D hm30; omega
  have hArcDisj : items.Pairwise fun a b => Disjoint a.arc b.arc :=
    List.pairwise_cons.mpr ⟨fun c hc => (hExtDisjDP c hc).1, hExtArcDisj⟩
  have hFaceDisj : items.Pairwise fun a b => Disjoint a.faces b.faces :=
    List.pairwise_cons.mpr ⟨fun c hc => (hExtDisjDP c hc).2, hExtFaceDisj⟩
  have hsum_arc_le : dp.m + (extras.map fun c => c.arc.card).sum ≤ 18 := by
    have hle : (ftcAllArc D items).card ≤ (Finset.univ : Finset (Fin D.B)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [ftc_allArc_card_sum items hArcDisj] at hle
    have hsum : (items.map fun c => c.arc.card).sum = dp.m + (extras.map fun c => c.arc.card).sum := by
      change cD.arc.card + (extras.map fun c => c.arc.card).sum = _
      exact congrArg (· + _) dp.hArc_card
    rw [hsum, Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans_eq hB18
  have hsum_face_le : (dp.m + 5) + (extras.map fun c => c.faces.card).sum ≤ 40 := by
    have hle : (ftcAllFaces D items).card ≤ (Finset.univ : Finset D.Face).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [ftc_allFaces_card_sum items hFaceDisj, Finset.card_univ, Fintype.card_coe] at hle
    have hsum : (items.map fun c => c.faces.card).sum = dp.faces.card + (extras.map fun c => c.faces.card).sum := rfl
    change (items.map fun c => c.faces.card).sum ≤ D.faces.card at hle
    rw [hsum, hF] at hle
    exact (Nat.add_le_add_right dp.hFaces_card _).trans hle
  have hrem_card : remE.card + Δ = nOrd := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ftcAllArc D items))
    rw [ftc_allArc_card_sum items hArcDisj] at hs
    have hsum : (items.map fun c => c.arc.card).sum = dp.m + (extras.map fun c => c.arc.card).sum := by
      change cD.arc.card + (extras.map fun c => c.arc.card).sum = _
      exact congrArg (· + _) dp.hArc_card
    rw [hsum, Finset.card_univ, Fintype.card_fin] at hs
    change remE.card + (dp.m + (extras.map fun c => c.arc.card).sum) = D.B at hs
    omega
  have hFout_card : Fout.card + Δ ≤ fRem := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ftcAllFaces D items))
    rw [Finset.card_univ, Fintype.card_coe, ftc_allFaces_card_sum items hFaceDisj] at hs
    have hsum : (items.map fun c => c.faces.card).sum = dp.faces.card + (extras.map fun c => c.faces.card).sum := rfl
    change Fout.card + (items.map fun c => c.faces.card).sum = D.faces.card at hs
    rw [hsum, hF] at hs
    have hdpF : dp.m + 5 ≤ dp.faces.card := dp.hFaces_card
    omega
  have hrem_inj := ftc_rem_inj_of_ears_covered D items hCovRaw
  have hrem_sub : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Fout := fun j hj => by
    have hnotA := (Finset.mem_sdiff.mp hj).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF' => ?_⟩
    obtain ⟨c, hc, hfc⟩ := ftc_mem_allFaces.mp hF'
    exact c.hOut_not j (fun hjc => hnotA (ftc_mem_allArc.mpr ⟨c, hc, hjc⟩)) hfc
  have htax_sub : ftcAllTax D items ⊆ Fout := fun f hf => by
    obtain ⟨c, hc, hfc⟩ := ftc_mem_allTax.mp hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF' => ?_⟩
    obtain ⟨c', hc', hfc'⟩ := ftc_mem_allFaces.mp hF'
    rcases List.mem_cons.mp hc with rfl | hce
    · simp only [cD, FtcDpCap.toItem, Finset.mem_singleton] at hfc; subst hfc
      rcases List.mem_cons.mp hc' with rfl | hce'
      · exact dp.hg2_not_in hfc'
      · exact hExtNotInG2 c' hce' hfc'
    · rw [hExtNoTax c hce] at hfc; exact (Finset.notMem_empty _ hfc).elim
  have htax_ub : ∀ f ∈ ftcAllTax D items, scaledFaceArea D f / upperRadius ^ 2 + ftcTaxSumOf items f ≤ A0 := fun f hf => by
    have hnt : ∀ a ∈ extras, f ∉ a.taxFaces := fun a ha => by rw [hExtNoTax a ha]; simp
    have hf0 : f ∈ cD.taxFaces := by
      rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hfa
      · exact (hnt a ha' hfa).elim
    have hsz : ftcTaxSumOf extras f = 0 := ftc_taxSumOf_zero_of_notMem _ fun hm => by
      obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hm; exact hnt a ha hfa
    simpa [items, ftcTaxSumOf, hf0, hsz] using cD.htax_ub f hf0
  have htax_disj : 2 ≠ 0 → Disjoint (ftcAllTax D items) (remE.image (boundaryEdgeFace D)) := fun _ =>
    Finset.disjoint_left.mpr fun f hfT hfR => by
      obtain ⟨c, hc, hfc⟩ := ftc_mem_allTax.mp hfT
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfR
      rcases List.mem_cons.mp hc with rfl | hce
      · exact cD.htax_disj_bEF (by simp [cD, FtcDpCap.toItem]) _ hfc j rfl
      · rw [hExtNoTax c hce] at hfc; exact (Finset.notMem_empty _ hfc).elim
  have htau_le := ftc_tau_faces_le_no_nn D hT Fout remE 2 hrem_sub (fun _ => hrem_inj)
    (ftcAllTax D items) (ftcTaxSumOf items) htax_sub htax_ub htax_disj
  have htau_le' :
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum ≤ (Fout.card : ℝ) * A0 := by
    rw [← ftc_allTax_sum_eq items]; simpa using htau_le
  have htel :
      (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
      (items.map fun c => ∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2).sum =
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (items.map fun c => ∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2).sum := by
    rw [← ftc_allArc_sum items hArcDisj, ← ftc_allFaces_sum items hFaceDisj]
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D]
  have hcap_sum := ftc_cap_sum_v items
  have hsum_ang : (∑ j ∈ remE, scaledPolarGap D j) + (items.map fun c => c.d).sum = 2 * Real.pi := by
    have hd_eq : (items.map fun c => c.d).sum = (items.map fun c => ∑ j ∈ c.arc, scaledPolarGap D j).sum := by
      congr 1; apply List.map_congr_left; intro c _; exact c.hsumA.symm
    rw [hd_eq, ← ftc_allArc_sum items hArcDisj,
      ← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    exact (lemma_B4_ccw_order D hT.1).2.2.2
  have htax_ext_zero : (extras.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum = 0 := by
    have haux : ∀ xs : List (FtcCapItem D), (∀ c ∈ xs, c.taxFaces = ∅) →
        (xs.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum = 0 := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons c cs ih =>
        intro ha; simp only [List.map_cons, List.sum_cons, ha c List.mem_cons_self, Finset.sum_empty, zero_add]
        exact ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
    exact haux extras hExtNoTax
  have hdp_val : (dpT : ℝ) / 1000 + (180 : ℝ) / 1000 ≤
      cD.v + (∑ f ∈ cD.taxFaces, cD.taxOf f) - ((ocGroupLHiK 3 : ℝ) / ocK) * cD.d := by
    have hpsi : ftcCapFn 3 (min dp.m 6) dp.d + (180 : ℝ) / 1000 ≤
        cD.v + ∑ f ∈ cD.taxFaces, cD.taxOf f := cD.hpsi
    have hf3 : ftcCapFn 3 (min dp.m 6) dp.d = threeEdgePsi (min dp.m 6) dp.d := by
      unfold ftcCapFn ocCapFn; simp
    rw [hf3] at hpsi
    have hcDd : cD.d = dp.d := rfl
    rw [hcDd]
    linarith only [hDpLo, hpsi]
  have hExt_split : (extras.map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum =
      (extras.map fun c => c.v).sum - ((ocGroupLHiK 3 : ℝ) / ocK) * (extras.map fun c => c.d).sum := by
    have haux : ∀ xs : List (FtcCapItem D),
        (xs.map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum =
        (xs.map fun c => c.v).sum - ((ocGroupLHiK 3 : ℝ) / ocK) * (xs.map fun c => c.d).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact haux extras
  have hd_ext_nn : 0 ≤ (extras.map fun c => c.d).sum := by
    have haux : ∀ xs : List (FtcCapItem D), 0 ≤ (xs.map fun c => c.d).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons c cs ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg c.hd0 ih
    exact haux extras
  have hd_tot_nn : 0 ≤ (items.map fun c => c.d).sum := by
    simp only [items, List.map_cons, List.sum_cons]; exact add_nonneg cD.hd0 hd_ext_nn
  obtain ⟨L, cOrd, hLlo, hLhi, hclo, hchi, hAhi, hOrd⟩ := b18_line_g3_sound D hT
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd ≤
      ∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2 +
      ∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ remE) => hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    have hrew : (∑ j ∈ remE, ((scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0)) =
        (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
        (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hrew] at h
  have hL_pi : 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) ≤ L * (2 * Real.pi) := by
    have hpi : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
      simpa [ocK] using ftc_ocKConsts_sound.2.2.2.2.2.2.2.2
    calc 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000)
        = ((91106 : ℝ) / 10000) * (2 * ((3141592 : ℝ) / 1000000)) := by ring
      _ ≤ L * (2 * Real.pi) :=
        mul_le_mul hLlo (by linarith only [hpi]) (by norm_num) (by linarith only [hLlo])
  have hL_mul : L * (items.map fun c => c.d).sum ≤ ((ocGroupLHiK 3 : ℝ) / ocK) * (items.map fun c => c.d).sum :=
    mul_le_mul_of_nonneg_right hLhi hd_tot_nn
  have h2pi_split : L * (2 * Real.pi) = L * (∑ j ∈ remE, scaledPolarGap D j) + L * (items.map fun c => c.d).sum := by
    rw [← mul_add, hsum_ang]
  have hrc : (remE.card : ℝ) + (Δ : ℝ) = (nOrd : ℝ) := by exact_mod_cast hrem_card
  have hnc : (nOrd : ℝ) * cOrd = (remE.card : ℝ) * cOrd + (Δ : ℝ) * cOrd := by rw [← hrc, add_mul]
  have hc_lo : ((nOrd : ℝ)) * ((-4523 : ℝ) / 10000) ≤ (nOrd : ℝ) * cOrd :=
    mul_le_mul_of_nonneg_left hclo (Nat.cast_nonneg nOrd)
  have hdc : (Δ : ℝ) * cOrd ≤ (Δ : ℝ) * A0 := mul_le_mul_of_nonneg_left hchi (Nat.cast_nonneg Δ)
  have hf_le : (Fout.card : ℝ) * A0 + (Δ : ℝ) * A0 ≤ (fRem : ℝ) * A0 := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFout_card) A0_pos.le
  have hf_hi : (fRem : ℝ) * A0 ≤ (fRem : ℝ) * ((129904 : ℝ) / 100000) :=
    mul_le_mul_of_nonneg_left hAhi (Nat.cast_nonneg fRem)
  have hT_rew : ((dpT + 180 - 1706 * (kQ : Int) : Int) : ℝ) / 1000 =
      (dpT : ℝ) / 1000 + (180 : ℝ) / 1000 + (kQ : ℝ) * ((-1706 : ℝ) / 1000) := by push_cast; ring
  have hitems_d : (items.map fun c => c.d).sum = cD.d + (extras.map fun c => c.d).sum := rfl
  have hitems_v : (items.map fun c => c.v).sum = cD.v + (extras.map fun c => c.v).sum := rfl
  have hitems_tax : (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum = ∑ f ∈ cD.taxFaces, cD.taxOf f :=
    (congrArg ((∑ f ∈ cD.taxFaces, cD.taxOf f) + ·) htax_ext_zero).trans (add_zero _)
  have hExtLo' : (kQ : ℝ) * ((-1706 : ℝ) / 1000) ≤
      (extras.map fun c => c.v).sum - ((ocGroupLHiK 3 : ℝ) / ocK) * (extras.map fun c => c.d).sum :=
    hExtLo.trans_eq hExt_split
  have h_rem_v : (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) + (items.map fun c => c.v).sum =
      ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 := by
    rw [hcap_sum]
    set sR := ∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2
    set sA := (items.map fun c => ∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2).sum
    set sF := ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2
    set sI := (items.map fun c => ∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2).sum
    have ht : sR + sA = sF + sI := htel
    linarith only [ht]
  have h_step1 : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd +
      (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum ≤
      (Fout.card : ℝ) * A0 := by
    set gR := ∑ j ∈ remE, scaledPolarGap D j
    set sR := ∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2
    set sRf := ∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)
    set sF := ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2
    set vI := (items.map fun c => c.v).sum
    set tI := (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum
    have h1 : L * gR + (remE.card : ℝ) * cOrd ≤ sR + sRf := hord_sum
    have h2 : sR + vI = sF := h_rem_v
    have h3 : sF + sRf + tI ≤ (Fout.card : ℝ) * A0 := htau_le'
    linarith only [h1, h2, h3]
  have h_cap_lo : ((dpT + 180 - 1706 * (kQ : Int) : Int) : ℝ) / 1000 ≤
      (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum -
        L * (items.map fun c => c.d).sum := by
    have h_hiK_lo : ((dpT + 180 - 1706 * (kQ : Int) : Int) : ℝ) / 1000 ≤
        (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum -
          ((ocGroupLHiK 3 : ℝ) / ocK) * (items.map fun c => c.d).sum := by
      have h_add := add_le_add hdp_val hExtLo'
      rw [hT_rew, hitems_v, hitems_tax, hitems_d]
      set cv := cD.v; set ev := (extras.map fun c => c.v).sum
      set ct := ∑ f ∈ cD.taxFaces, cD.taxOf f
      set cd := cD.d; set ed := (extras.map fun c => c.d).sum
      set lk := (ocGroupLHiK 3 : ℝ) / ocK
      have ha : (dpT : ℝ) / 1000 + (180 : ℝ) / 1000 + (kQ : ℝ) * ((-1706 : ℝ) / 1000) ≤
          (cv + ct - lk * cd) + (ev - lk * ed) := h_add
      linarith only [ha]
    exact h_hiK_lo.trans (sub_le_sub_left hL_mul _)
  have h_main : 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) +
      (nOrd : ℝ) * ((-4523 : ℝ) / 10000) + ((dpT + 180 - 1706 * (kQ : Int) : Int) : ℝ) / 1000 ≤
      (fRem : ℝ) * ((129904 : ℝ) / 100000) := by
    set gR := ∑ j ∈ remE, scaledPolarGap D j
    set vI := (items.map fun c => c.v).sum
    set tI := (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum
    set dI := (items.map fun c => c.d).sum
    have hp1 : L * (2 * Real.pi) = L * gR + L * dI := h2pi_split
    have hp2 : (nOrd : ℝ) * cOrd = (remE.card : ℝ) * cOrd + (Δ : ℝ) * cOrd := hnc
    have hs1 : L * gR + (remE.card : ℝ) * cOrd + vI + tI ≤ (Fout.card : ℝ) * A0 := h_step1
    have hEq : L * (2 * Real.pi) + (nOrd : ℝ) * cOrd + (vI + tI - L * dI) =
        (L * gR + (remE.card : ℝ) * cOrd + vI + tI) + (Δ : ℝ) * cOrd := by
      linarith only [hp1, hp2]
    exact (add_le_add (add_le_add hL_pi hc_lo) h_cap_lo).trans <|
      (le_of_eq hEq).trans <| (add_le_add hs1 hdc).trans <| hf_le.trans hf_hi
  have hM' : 0 < (2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) +
      (nOrd : ℝ) * ((-4523 : ℝ) / 10000) + ((dpT + 180 - 1706 * (kQ : Int) : Int) : ℝ) / 1000) -
      (fRem : ℝ) * ((129904 : ℝ) / 100000) := by
    convert hMargin using 1; ring
  exact not_lt_of_ge (sub_nonpos.mpr h_main) hM'

private lemma b18_lk_g3_1 : ocLookupTgt 3 3 1 = some (-6177) := by decide +kernel
private lemma b18_lk_g3_2 : ocLookupTgt 3 3 2 = some (-7629) := by decide +kernel
private lemma b18_lk_g3_3 : ocLookupTgt 3 3 3 = some (-9639) := by decide +kernel
private lemma b18_lk_g3_4 : ocLookupTgt 3 3 4 = some (-11808) := by decide +kernel
private lemma b18_lk_g3_5 : ocLookupTgt 3 3 5 = some (-13533) := by decide +kernel
private lemma b18_lk_g3_6 : ocLookupTgt 3 3 6 = some (-13732) := by decide +kernel

/-- **Unconditional Exclusion of `B = 18, c₂ = 1, (e₁ = 3, e₂ = 0) ∨ (e₁ = 0, e₂ = 1)`**
on `m = 30` (matches `Frontend.ExcisedRouting.B18D5C2OneCase`). -/
theorem b18_d5_c2_one_false_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (hd5 : deepCount D = 5) (hc2 : doublePocketCount D = 1) (ha0 : attachedLeafCount D = 0)
    (heq : (singleEarCount D = 3 ∧ quadCapCount D = 0) ∨ (singleEarCount D = 0 ∧ quadCapCount D = 1)) :
    False := by
  let _ := hd5; let _ := ha0
  obtain ⟨capOf, _, _⟩ := ftc_all_dp_caps_extract D hT hm30
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp (show 0 < (doublePocketEdges D).card by unfold doublePocketCount at hc2; omega)
  let dp := capOf e0 he0
  have hm1 := dp.hm1; have hm9 := dp.hm9
  have hdp_d_ub_min : dp.d ≤ min (2 * ((min dp.m 6 : Nat) : ℝ) * Real.arcsin upperRadius) 2 := dp.hDom.1
  have hdp_z9 : threeEdgeZ (min dp.m 6) dp.d ≤ 9 := dp.hDom.2
  rcases heq with ⟨he3, hq0⟩ | ⟨he0', hq1⟩
  · -- Branch A: `(e₁ = 3, e₂ = 0)`
    have hraw_eq := ftc_raw_eq_single_of_q0 D hq0
    let S_in := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∈ dp.faces)
    let S_out := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∉ dp.faces)
    have hpart : S_in.card + S_out.card = 3 := by
      have h := Finset.card_filter_add_card_filter_not (s := singleEarIndices D) (fun k => boundaryEdgeFace D k ∈ dp.faces)
      unfold singleEarCount at he3
      rw [he3] at h
      convert h using 2
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT S_out (Finset.filter_subset _ _)
    have hdisjE := ftc_ear_list_disj_dp D es dp fun e he => (Finset.mem_filter.mp (hmem e he)).2
    have hpwE := ftc_ear_list_pw_disj D es hpw
    have hsumE := ftc_ear_list_sums D es
    have hExtLo : (es.length : ℝ) * ((-1706 : ℝ) / 1000) ≤
        ((es.map FtcEarCap.toItem0).map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum := by
      have haux : ∀ xs : List (FtcEarCap D), (xs.length : ℝ) * ((-1706 : ℝ) / 1000) ≤
          ((xs.map FtcEarCap.toItem0).map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons e rest ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons, FtcEarCap.toItem0]
          have he := b18_ear0_lower e.hd0 e.hdHi
          linarith only [he, e.hPsi0, ih]
      exact haux es
    have hCovRaw : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
        j ∈ ftcAllArc D ((dp.toItem hT) :: es.map FtcEarCap.toItem0) := fun k hk j hj => by
      rw [hraw_eq] at hk
      by_cases hIn : boundaryEdgeFace D k ∈ dp.faces
      · exact ftc_mem_allArc.mpr ⟨dp.toItem hT, List.mem_cons_self,
          ftc_ear_bEF_in_dp_imp_arc D dp (Finset.mem_filter.mp hk).2 hIn hj⟩
      · obtain ⟨e, he, rfl⟩ := hcov k (Finset.mem_filter.mpr ⟨hk, hIn⟩)
        exact ftc_mem_allArc.mpr ⟨e.toItem0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩),
          by simp only [FtcEarCap.toItem0, e.hArc_eq]; rcases hj with rfl | rfl <;> simp⟩
    have hrun := fun (dpT : Int)
        (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK 3 : ℝ) / ocK) * dp.d)
        (hMargin : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) -
          ((4523 : ℝ) / 10000) * ((18 - min dp.m 6 - 2 * es.length : Nat) : ℝ) +
          ((dpT + 180 - 1706 * (es.length : Int) : Int) : ℝ) / 1000 -
          ((129904 : ℝ) / 100000) * ((35 - min dp.m 6 - es.length : Nat) : ℝ)) =>
      b18_run_dp_and_extras D hT hm30 hB18 dp (es.map FtcEarCap.toItem0)
        (fun c hc => ⟨hdisjE.1 c hc, hdisjE.2 c hc⟩)
        hpwE.1 hpwE.2
        (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; rfl)
        (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; exact ftc_dp_g2_not_in_nondeep D dp e.hNoDeep)
        hCovRaw hDpLo hExtLo hsumE.2.2.1 (by rwa [hsumE.1, hsumE.2.1])
    -- Tightened `dp.d` upper bound from `r` disjoint single ears inside `dp.faces`
    have hin_bound : ∀ (esIn : List (FtcEarCap D)),
        (∀ e ∈ esIn, boundaryEdgeFace D e.kEar ∈ dp.faces) →
        (esIn.Pairwise fun a b => a.kEar ≠ b.kEar) →
        2 * esIn.length ≤ dp.m ∧
        dp.d ≤ (esIn.length : ℝ) * ((ocBetaHiK : ℝ) / ocK) +
          ((dp.m - 2 * esIn.length : Nat) : ℝ) * (2 * ((ocAlphaHiK : ℝ) / ocK)) := fun esIn hIn hpwIn => by
      let U := ftcAllArc D (esIn.map FtcEarCap.toItem0)
      have hpwA := (ftc_ear_list_pw_disj D esIn hpwIn).1
      have hsums := ftc_ear_list_sums D esIn
      have hU_sub : U ⊆ dp.arc := fun j hj => by
        obtain ⟨c, hc, hjc⟩ := ftc_mem_allArc.mp hj
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        simp only [FtcEarCap.toItem0, e.hArc_eq, Finset.mem_insert, Finset.mem_singleton] at hjc
        exact ftc_ear_bEF_in_dp_imp_arc D dp e.hEar (hIn e he) hjc
      have hU_card : U.card = 2 * esIn.length := by
        rw [ftc_allArc_card_sum _ hpwA, hsums.1]
      have h2le : 2 * esIn.length ≤ dp.m := by
        rw [← hU_card, ← dp.hArc_card]; exact Finset.card_le_card hU_sub
      have hU_sum : ∑ j ∈ U, scaledPolarGap D j ≤ (esIn.length : ℝ) * ((ocBetaHiK : ℝ) / ocK) := by
        rw [ftc_allArc_sum _ hpwA]
        have haux : ∀ xs : List (FtcEarCap D),
            ((xs.map FtcEarCap.toItem0).map fun c => ∑ j ∈ c.arc, scaledPolarGap D j).sum ≤
            (xs.length : ℝ) * ((ocBetaHiK : ℝ) / ocK) := by
          intro xs; induction xs with
          | nil => simp
          | cons e rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, FtcEarCap.toItem0]
            have he := e.hdHi.trans ftc_ocKConsts_sound.2.2.2.2.2.1
            linarith only [e.hSumA, he, ih]
        exact haux esIn
      have hR_sum : ∑ j ∈ dp.arc \ U, scaledPolarGap D j ≤
          ((dp.m - 2 * esIn.length : Nat) : ℝ) * (2 * ((ocAlphaHiK : ℝ) / ocK)) := by
        calc _ ≤ ∑ _j ∈ dp.arc \ U, 2 * ((ocAlphaHiK : ℝ) / ocK) :=
              Finset.sum_le_sum fun j _ => b18_gap_le_two_alpha D hT j
          _ = ((dp.arc \ U).card : ℝ) * (2 * ((ocAlphaHiK : ℝ) / ocK)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by rw [Finset.card_sdiff_of_subset hU_sub, dp.hArc_card, hU_card]
      have hsplit : ∑ j ∈ dp.arc, scaledPolarGap D j =
          (∑ j ∈ U, scaledPolarGap D j) + ∑ j ∈ dp.arc \ U, scaledPolarGap D j := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU_sub]
      have hdp_eq : dp.d = ∑ j ∈ dp.arc, scaledPolarGap D j := dp.hSumA.symm
      exact ⟨h2le, by rw [hdp_eq, hsplit]; linarith only [hU_sum, hR_sum]⟩
    by_cases hm6 : 6 ≤ dp.m
    · have hm_eq : min dp.m 6 = 6 := min_eq_right hm6
      have hdp_lo := b18_dp_g3_row_lower (by omega) (by rw [hm_eq]; exact b18_lk_g3_6)
        dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩
      exact hrun (-13732) hdp_lo (by
        rw [hm_eq]
        rcases (show es.length = 0 ∨ es.length = 1 ∨ es.length = 2 ∨ es.length = 3 by omega) with hk | hk | hk | hk <;> (rw [hk]; norm_num))
    · have hSin_pos : S_in.card ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨esIn, hlIn, hmIn, hpwIn, _⟩ := ftc_pick_ears_list D hT S_in (Finset.filter_subset _ _)
        obtain ⟨h2le, _⟩ := hin_bound esIn (fun e he => (Finset.mem_filter.mp (hmIn e he)).2) hpwIn
        omega
      have hk_ge1 : 1 ≤ es.length := by omega
      by_cases hk2 : 2 ≤ es.length
      · have hmin_eq : min dp.m 6 = dp.m := min_eq_left (by omega)
        have hlk_c : es.length = 2 ∨ es.length = 3 := by omega
        rcases (show dp.m = 1 ∨ dp.m = 2 ∨ dp.m = 3 ∨ dp.m = 4 ∨ dp.m = 5 by omega) with hm | hm | hm | hm | hm
        · have hS0 : S_in.card = 0 := by
            by_contra hne
            obtain ⟨esIn, hlIn, hmIn, hpwIn, _⟩ := ftc_pick_ears_list D hT S_in (Finset.filter_subset _ _)
            obtain ⟨h2le, _⟩ := hin_bound esIn (fun e he => (Finset.mem_filter.mp (hmIn e he)).2) hpwIn
            omega
          have hk3 : es.length = 3 := by omega
          exact hrun (-6177) (b18_dp_g3_row_lower (by omega) (by rw [hmin_eq, hm]; exact b18_lk_g3_1) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
            (by rw [hmin_eq, hm, hk3]; norm_num)
        · exact hrun (-7629) (b18_dp_g3_row_lower (by omega) (by rw [hmin_eq, hm]; exact b18_lk_g3_2) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
            (by rw [hmin_eq, hm]; rcases hlk_c with hk | hk <;> (rw [hk]; norm_num))
        · exact hrun (-9639) (b18_dp_g3_row_lower (by omega) (by rw [hmin_eq, hm]; exact b18_lk_g3_3) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
            (by rw [hmin_eq, hm]; rcases hlk_c with hk | hk <;> (rw [hk]; norm_num))
        · exact hrun (-11808) (b18_dp_g3_row_lower (by omega) (by rw [hmin_eq, hm]; exact b18_lk_g3_4) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
            (by rw [hmin_eq, hm]; rcases hlk_c with hk | hk <;> (rw [hk]; norm_num))
        · exact hrun (-13533) (b18_dp_g3_row_lower (by omega) (by rw [hmin_eq, hm]; exact b18_lk_g3_5) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
            (by rw [hmin_eq, hm]; rcases hlk_c with hk | hk <;> (rw [hk]; norm_num))
      · have hk1 : es.length = 1 := by omega
        have hr2 : S_in.card = 2 := by omega
        obtain ⟨esIn, hlIn, hmIn, hpwIn, _⟩ := ftc_pick_ears_list D hT S_in (Finset.filter_subset _ _)
        obtain ⟨h2le, hd_ub⟩ := hin_bound esIn (fun e he => (Finset.mem_filter.mp (hmIn e he)).2) hpwIn
        have hmin_eq : min dp.m 6 = dp.m := min_eq_left (by omega)
        rcases (show dp.m = 4 ∨ dp.m = 5 by omega) with hm | hm
        · have hd_hi : dp.d ≤ ((1130332 : Int) : ℝ) / ocK := by
            rw [hlIn, hr2, hm] at hd_ub
            norm_num [ocBetaHiK, ocAlphaHiK, ocK] at hd_ub ⊢; exact hd_ub
          exact hrun (-10000)
            (by
              rw [hmin_eq, hm]
              exact b18_psi3_bin_lower (by decide) checkB18M4_2B_ok
                (by simpa using dp.hd0) hd_hi (by simpa [hmin_eq, hm] using hdp_d_ub_min.trans (min_le_left _ _))
                (by simpa [hmin_eq, hm] using hdp_z9))
            (by rw [hmin_eq, hm, hk1]; norm_num)
        · have hd_hi : dp.d ≤ ((1569944 : Int) : ℝ) / ocK := by
            rw [hlIn, hr2, hm] at hd_ub
            norm_num [ocBetaHiK, ocAlphaHiK, ocK] at hd_ub ⊢; exact hd_ub
          have hlo5 : ((-12800 : Int) : ℝ) / 1000 < threeEdgePsi 5 dp.d - ((ocGroupLHiK 3 : ℝ) / ocK) * dp.d := by
            rcases le_total dp.d (((1500000 : Int) : ℝ) / ocK) with hle | hge
            · exact b18_psi3_bin_lower (by decide) checkB18M5_2B2A_lo_ok
                (by simpa using dp.hd0) hle (by simpa [hmin_eq, hm] using hdp_d_ub_min.trans (min_le_left _ _))
                (by simpa [hmin_eq, hm] using hdp_z9)
            · exact b18_psi3_bin_lower (by decide) checkB18M5_2B2A_hi_ok
                hge hd_hi (by simpa [hmin_eq, hm] using hdp_d_ub_min.trans (min_le_left _ _))
                (by simpa [hmin_eq, hm] using hdp_z9)
          exact hrun (-12800) (by rw [hmin_eq, hm]; exact hlo5) (by rw [hmin_eq, hm, hk1]; norm_num)
  · -- Branch B: `(e₁ = 0, e₂ = 1)`
    obtain ⟨q⟩ := ftc_quad_cap_extract_ex D hT hm30 hB18 (by omega)
    rcases ftc_quad_subset_or_disjoint_dp D q dp with ⟨_, hQsub⟩ | ⟨hQdf, hQda⟩
    · -- `q` inside `dp`
      have hCovRaw : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
          j ∈ ftcAllArc D [dp.toItem hT] := fun k hk j hj => by
        have hj_ooo : j ∈ oooBoundaryEdges D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hval := rawOOOEars_face_val D (Finset.mem_filter.mp hk).2
          have heq : boundaryEdgeFace D j = boundaryEdgeFace D k := by
            rcases hj with rfl | rfl; exact (Finset.mem_filter.mp hk).2; rfl
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
          have hap := (boundaryEdgeApex_spec D j).1; rw [heq, hval] at hap
          simp only [Finset.mem_insert, Finset.mem_singleton] at hap
          rcases hap with h | h | h <;> rw [h] <;> exact D.boundary.owner_boundary _
        exact ftc_mem_allArc.mpr ⟨dp.toItem hT, List.mem_cons_self, hQsub (q.hOoo_eq ▸ hj_ooo)⟩
      have hm3 : 3 ≤ dp.m := by
        rw [← dp.hArc_card, ← q.base.hArc_card]; exact Finset.card_le_card hQsub
      have hd_ub_q : dp.d ≤ (ocBetaHiK : ℝ) / ocK + ((dp.m - 3 : Nat) : ℝ) * (2 * ((ocAlphaHiK : ℝ) / ocK)) := by
        have hq_le : ∑ j ∈ q.base.arc, scaledPolarGap D j ≤ (ocBetaHiK : ℝ) / ocK := by
          rw [q.base.hSumA]; exact q.base.hdHi.trans ftc_ocKConsts_sound.2.2.2.2.2.1
        have hR_le : ∑ j ∈ dp.arc \ q.base.arc, scaledPolarGap D j ≤
            ((dp.m - 3 : Nat) : ℝ) * (2 * ((ocAlphaHiK : ℝ) / ocK)) := by
          calc _ ≤ ∑ _j ∈ dp.arc \ q.base.arc, 2 * ((ocAlphaHiK : ℝ) / ocK) :=
                Finset.sum_le_sum fun j _ => b18_gap_le_two_alpha D hT j
            _ = ((dp.arc \ q.base.arc).card : ℝ) * (2 * ((ocAlphaHiK : ℝ) / ocK)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = _ := by rw [Finset.card_sdiff_of_subset hQsub, dp.hArc_card, q.base.hArc_card]
        have hsplit : ∑ j ∈ dp.arc, scaledPolarGap D j =
            (∑ j ∈ q.base.arc, scaledPolarGap D j) + ∑ j ∈ dp.arc \ q.base.arc, scaledPolarGap D j := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQsub]
        have hdp_eq : dp.d = ∑ j ∈ dp.arc, scaledPolarGap D j := dp.hSumA.symm
        rw [hdp_eq, hsplit]; linarith only [hq_le, hR_le]
      have hrun_in := fun (dpT : Int)
          (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK 3 : ℝ) / ocK) * dp.d)
          (hMargin : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) -
            ((4523 : ℝ) / 10000) * ((18 - min dp.m 6 : Nat) : ℝ) +
            ((dpT + 180 : Int) : ℝ) / 1000 -
            ((129904 : ℝ) / 100000) * ((35 - min dp.m 6 : Nat) : ℝ)) =>
        b18_run_dp_and_extras D hT hm30 hB18 dp [] (by simp) (by simp) (by simp) (by simp) (by simp)
          hCovRaw (kQ := 0) hDpLo (by simp) (by simp) (by simpa using hMargin)
      by_cases hm6 : 6 ≤ dp.m
      · have hm_eq : min dp.m 6 = 6 := min_eq_right hm6
        exact hrun_in (-13732)
          (b18_dp_g3_row_lower (by omega) (by rw [hm_eq]; exact b18_lk_g3_6) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
          (by rw [hm_eq]; norm_num)
      · have hmin_eq : min dp.m 6 = dp.m := min_eq_left (by omega)
        rcases (show dp.m = 3 ∨ dp.m = 4 ∨ dp.m = 5 by omega) with hm | hm | hm
        · have hd_hi : dp.d ≤ ((565166 : Int) : ℝ) / ocK := by
            rw [hm] at hd_ub_q; norm_num [ocBetaHiK, ocAlphaHiK, ocK] at hd_ub_q ⊢; exact hd_ub_q
          exact hrun_in (-7000)
            (by
              rw [hmin_eq, hm]
              exact b18_psi3_bin_lower (by decide) checkB18M3B_ok
                (by simpa using dp.hd0) hd_hi (by simpa [hmin_eq, hm] using hdp_d_ub_min.trans (min_le_left _ _))
                (by simpa [hmin_eq, hm] using hdp_z9))
            (by rw [hmin_eq, hm]; norm_num)
        · have hd_hi : dp.d ≤ ((1130332 : Int) : ℝ) / ocK := by
            rw [hm] at hd_ub_q; norm_num [ocBetaHiK, ocAlphaHiK, ocK] at hd_ub_q ⊢; linarith only [hd_ub_q]
          exact hrun_in (-10000)
            (by
              rw [hmin_eq, hm]
              exact b18_psi3_bin_lower (by decide) checkB18M4_2B_ok
                (by simpa using dp.hd0) hd_hi (by simpa [hmin_eq, hm] using hdp_d_ub_min.trans (min_le_left _ _))
                (by simpa [hmin_eq, hm] using hdp_z9))
            (by rw [hmin_eq, hm]; norm_num)
        · have hd_hi : dp.d ≤ ((1444390 : Int) : ℝ) / ocK := by
            rw [hm] at hd_ub_q; norm_num [ocBetaHiK, ocAlphaHiK, ocK] at hd_ub_q ⊢; exact hd_ub_q
          exact hrun_in (-12000)
            (by
              rw [hmin_eq, hm]
              exact b18_psi3_bin_lower (by decide) checkB18M5B4a_ok
                (by simpa using dp.hd0) hd_hi (by simpa [hmin_eq, hm] using hdp_d_ub_min.trans (min_le_left _ _))
                (by simpa [hmin_eq, hm] using hdp_z9))
            (by rw [hmin_eq, hm]; norm_num)
    · -- `q` outside `dp` (`q_out`)
      have hCovRaw : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
          j ∈ ftcAllArc D [dp.toItem hT, q.toItem] := fun k hk j hj => by
        have hj_ooo : j ∈ oooBoundaryEdges D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hval := rawOOOEars_face_val D (Finset.mem_filter.mp hk).2
          have heq : boundaryEdgeFace D j = boundaryEdgeFace D k := by
            rcases hj with rfl | rfl; exact (Finset.mem_filter.mp hk).2; rfl
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
          have hap := (boundaryEdgeApex_spec D j).1; rw [heq, hval] at hap
          simp only [Finset.mem_insert, Finset.mem_singleton] at hap
          rcases hap with h | h | h <;> rw [h] <;> exact D.boundary.owner_boundary _
        exact ftc_mem_allArc.mpr ⟨q.toItem, List.mem_cons_of_mem _ List.mem_cons_self,
          by change j ∈ q.base.arc; exact q.hOoo_eq ▸ hj_ooo⟩
      have hqLo : ((1 : Nat) : ℝ) * ((-1706 : ℝ) / 1000) ≤
          ([q.toItem].map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, one_mul, FtcQuadCapEx.toItem]
        have he := b18_ear0_lower q.base.hd0 q.base.hdHi
        linarith only [he, q.base.hPsi0]
      have hrun_out := fun (dpT : Int)
          (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK 3 : ℝ) / ocK) * dp.d)
          (hMargin : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) -
            ((4523 : ℝ) / 10000) * ((18 - min dp.m 6 - 3 : Nat) : ℝ) +
            ((dpT + 180 - 1706 : Int) : ℝ) / 1000 -
            ((129904 : ℝ) / 100000) * ((35 - min dp.m 6 - 2 : Nat) : ℝ)) =>
        b18_run_dp_and_extras D hT hm30 hB18 dp [q.toItem]
          (by simp [FtcQuadCapEx.toItem, hQda.symm, hQdf.symm])
          (by simp) (by simp)
          (by simp [FtcQuadCapEx.toItem])
          (by simp [FtcQuadCapEx.toItem, ftc_dp_g2_not_in_nondeep D dp q.base.hNoDeep])
          hCovRaw (kQ := 1) hDpLo hqLo (by simp [FtcQuadCapEx.toItem])
          (by simpa [FtcQuadCapEx.toItem, q.base.hArc_card, q.base.hFaces_card] using hMargin)
      rcases (show min dp.m 6 = 1 ∨ min dp.m 6 = 2 ∨ min dp.m 6 = 3 ∨
          min dp.m 6 = 4 ∨ min dp.m 6 = 5 ∨ min dp.m 6 = 6 by omega) with hm | hm | hm | hm | hm | hm
      · exact hrun_out (-6177) (b18_dp_g3_row_lower (by omega) (by rw [hm]; exact b18_lk_g3_1) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
          (by rw [hm]; norm_num)
      · exact hrun_out (-7629) (b18_dp_g3_row_lower (by omega) (by rw [hm]; exact b18_lk_g3_2) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
          (by rw [hm]; norm_num)
      · exact hrun_out (-9639) (b18_dp_g3_row_lower (by omega) (by rw [hm]; exact b18_lk_g3_3) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
          (by rw [hm]; norm_num)
      · exact hrun_out (-11808) (b18_dp_g3_row_lower (by omega) (by rw [hm]; exact b18_lk_g3_4) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
          (by rw [hm]; norm_num)
      · exact hrun_out (-13533) (b18_dp_g3_row_lower (by omega) (by rw [hm]; exact b18_lk_g3_5) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
          (by rw [hm]; norm_num)
      · exact hrun_out (-13732) (b18_dp_g3_row_lower (by omega) (by rw [hm]; exact b18_lk_g3_6) dp.hd0 ⟨hdp_d_ub_min, hdp_z9⟩)
          (by rw [hm]; norm_num)

/-! ## `d = 1, maxMp = 5` `dp.m ≤ 5` Reduction & `m = 29` Double-Pocket Exclusion -/

private def checkG1LineAux (opt : Option (FixedIv × FixedIv)) : Bool :=
  match opt with
  | none => false
  | some (lIv, cOrdIv) =>
    132551 * S ≤ lIv.lo * 10000 &&
    lIv.hi * ocK ≤ ocGroupLHiK 1 * S &&
    (-20435) * S ≤ cOrdIv.lo * 10000 &&
    cOrdIv.hi ≤ a0Iv.lo &&
    a0Iv.hi * 100000 ≤ 129904 * S

private def checkG1Line : Bool := checkG1LineAux (ocGroupLineIv 1)

private lemma checkG1Line_ok : checkG1Line = true := by decide +kernel

private lemma ftc_line_g1_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ (L cOrd : ℝ),
      (132551 : ℝ) / 10000 ≤ L ∧ L ≤ (ocGroupLHiK 1 : ℝ) / ocK ∧
      (-20435 : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := by
  have hok := checkG1Line_ok
  unfold checkG1Line at hok
  cases hopt : ocGroupLineIv 1 with
  | none => rw [hopt] at hok; cases hok
  | some pL =>
    rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at hok
    unfold checkG1LineAux at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hLlo, hLhi⟩, hclo⟩, hchi⟩, hAhi⟩
    have hK : (0 : ℝ) < (ocK : ℝ) := ftc_ocK_pos
    have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
    obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ :=
      ftc_ordLine_sound D hT (Or.inr (Or.inr rfl))
        (by unfold ocGroupLineIv ocGroupParams at hopt; exact hopt :
          ocOrdLineIv 2 255 40 = some (lIv, cOrdIv))
    refine ⟨L, cOrd, ?_, ?_, ?_, ?_, ?_, fun j => by simpa using hOrd j⟩
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hLlo :
        (132551 : ℝ) / 10000 ≤ (lIv.lo : ℝ) / S).trans hLC.1
    · exact hLC.2.trans (by rw [div_le_div_iff₀ hS hK]; exact_mod_cast hLhi)
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hclo :
        (-20435 : ℝ) / 10000 ≤ (cOrdIv.lo : ℝ) / S).trans hcC.1
    · exact hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hchi) hS.le).trans a0Iv_contains.1)
    · exact a0Iv_contains.2.trans (by rw [div_le_div_iff₀ hS (by norm_num)]; exact_mod_cast hAhi)

private lemma ftc_dp_g1_row_lower {m : Nat} {tgtMilli : Int}
    (hm1 : 1 ≤ m) (hLook : ocLookupTgt 1 3 m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d) (hdom : d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9) :
    (tgtMilli : ℝ) / 1000 < threeEdgePsi m d - ((ocGroupLHiK 1 : ℝ) / ocK) * d := by
  have h := ftc_ocCapLower_of_group (gid := 1) (capKind := 3) (m := m) (tgtMilli := tgtMilli)
    (by decide) (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hm1) hLook hd0
    ⟨fun h => by rcases h with h | h <;> omega, fun h => by omega, fun _ => hdom⟩
  have hCap : ocCapFn 3 m d = threeEdgePsi m d := by unfold ocCapFn; simp
  rwa [hCap] at h

private lemma ftc_lk_g1_1 : ocLookupTgt 1 3 1 = some (-7592) := by decide +kernel
private lemma ftc_lk_g1_2 : ocLookupTgt 1 3 2 = some (-10697) := by decide +kernel
private lemma ftc_lk_g1_3 : ocLookupTgt 1 3 3 = some (-14397) := by decide +kernel
private lemma ftc_lk_g1_4 : ocLookupTgt 1 3 4 = some (-18059) := by decide +kernel
private lemma ftc_lk_g1_5 : ocLookupTgt 1 3 5 = some (-21195) := by decide +kernel
private lemma ftc_lk_g1_6 : ocLookupTgt 1 3 6 = some (-21587) := by decide +kernel

private def ftcCheckMarginPos (lLo10k cLo10k dpT earM : Int) (nOrd fRem kQ : Nat) : Bool :=
  let lhs := 2 * 3141592 * lLo10k + 1000000 * cLo10k * (nOrd : Int) +
    10000000 * (dpT + 180 + earM * (kQ : Int))
  let rhs := 129904 * 100000 * (fRem : Int)
  rhs < lhs

private lemma ftc_margin_pos_real_of_check {lLo10k cLo10k dpT earM : Int} {nOrd fRem kQ : Nat}
    (hok : ftcCheckMarginPos lLo10k cLo10k dpT earM nOrd fRem kQ = true) :
    0 < 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000) +
      ((cLo10k : ℝ) / 10000) * (nOrd : ℝ) +
      ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 -
      ((129904 : ℝ) / 100000) * (fRem : ℝ) := by
  unfold ftcCheckMarginPos at hok
  have hlt : (129904 * 100000 * (fRem : Int) : ℝ) <
      (2 * 3141592 * lLo10k + 1000000 * cLo10k * (nOrd : Int) +
       10000000 * (dpT + 180 + earM * (kQ : Int)) : ℝ) := by
    exact_mod_cast (decide_eq_true_eq.mp hok)
  push_cast at hlt ⊢
  linarith only [hlt]

private lemma ftc_run_dp_and_extras_gen (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {B mFaces gid kQ : Nat} {lLo10k cLo10k dpT earM : Int}
    (hB : D.B = B) (hF : D.faces.card = mFaces)
    (dp : FtcDpCap D) (extras : List (FtcCapItem D))
    (hExtDisjDP : ∀ c ∈ extras, Disjoint dp.arc c.arc ∧ Disjoint dp.faces c.faces)
    (hExtArcDisj : extras.Pairwise fun a b => Disjoint a.arc b.arc)
    (hExtFaceDisj : extras.Pairwise fun a b => Disjoint a.faces b.faces)
    (hExtNoTax : ∀ c ∈ extras, c.taxFaces = ∅)
    (hExtNotInG2 : ∀ c ∈ extras, dp.g2 ∉ c.faces)
    (hCovRaw : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
      j ∈ ftcAllArc D ((dp.toItem hT) :: extras))
    (hL0 : 0 ≤ (lLo10k : ℝ) / 10000)
    (hLine : ∃ (L cOrd : ℝ),
      (lLo10k : ℝ) / 10000 ≤ L ∧ L ≤ (ocGroupLHiK gid : ℝ) / ocK ∧
      (cLo10k : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0)
    (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK gid : ℝ) / ocK) * dp.d)
    (hExtLo : (kQ : ℝ) * ((earM : ℝ) / 1000) ≤
      (extras.map fun c => c.v - ((ocGroupLHiK gid : ℝ) / ocK) * c.d).sum)
    (hMargin : ftcCheckMarginPos lLo10k cLo10k dpT earM
      (B - min dp.m 6 - (extras.map fun c => c.arc.card).sum)
      (mFaces - 5 - min dp.m 6 - (extras.map fun c => c.faces.card).sum) kQ = true) :
    False := by
  let cD := dp.toItem hT
  let items := cD :: extras
  let remE : Finset (Fin D.B) := Finset.univ \ ftcAllArc D items
  let Fout : Finset D.Face := Finset.univ \ ftcAllFaces D items
  let Δ : Nat := dp.m - min dp.m 6
  let nOrd : Nat := B - min dp.m 6 - (extras.map fun c => c.arc.card).sum
  let fRem : Nat := mFaces - 5 - min dp.m 6 - (extras.map fun c => c.faces.card).sum
  have hArcDisj : items.Pairwise fun a b => Disjoint a.arc b.arc :=
    List.pairwise_cons.mpr ⟨fun c hc => (hExtDisjDP c hc).1, hExtArcDisj⟩
  have hFaceDisj : items.Pairwise fun a b => Disjoint a.faces b.faces :=
    List.pairwise_cons.mpr ⟨fun c hc => (hExtDisjDP c hc).2, hExtFaceDisj⟩
  have hsum_arc_le : dp.m + (extras.map fun c => c.arc.card).sum ≤ B := by
    have hle : (ftcAllArc D items).card ≤ (Finset.univ : Finset (Fin D.B)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [ftc_allArc_card_sum items hArcDisj] at hle
    have hsum : (items.map fun c => c.arc.card).sum = dp.m + (extras.map fun c => c.arc.card).sum := by
      change cD.arc.card + (extras.map fun c => c.arc.card).sum = _
      exact congrArg (· + _) dp.hArc_card
    rw [hsum, Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans_eq hB
  have hsum_face_le : (dp.m + 5) + (extras.map fun c => c.faces.card).sum ≤ mFaces := by
    have hle : (ftcAllFaces D items).card ≤ (Finset.univ : Finset D.Face).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [ftc_allFaces_card_sum items hFaceDisj, Finset.card_univ, Fintype.card_coe] at hle
    have hsum : (items.map fun c => c.faces.card).sum = dp.faces.card + (extras.map fun c => c.faces.card).sum := rfl
    change (items.map fun c => c.faces.card).sum ≤ D.faces.card at hle
    rw [hsum, hF] at hle
    exact (Nat.add_le_add_right dp.hFaces_card _).trans hle
  have hrem_card : remE.card + Δ = nOrd := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ftcAllArc D items))
    rw [ftc_allArc_card_sum items hArcDisj] at hs
    have hsum : (items.map fun c => c.arc.card).sum = dp.m + (extras.map fun c => c.arc.card).sum := by
      change cD.arc.card + (extras.map fun c => c.arc.card).sum = _
      exact congrArg (· + _) dp.hArc_card
    rw [hsum, Finset.card_univ, Fintype.card_fin] at hs
    change remE.card + (dp.m + (extras.map fun c => c.arc.card).sum) = D.B at hs
    omega
  have hFout_card : Fout.card + Δ ≤ fRem := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ftcAllFaces D items))
    rw [Finset.card_univ, Fintype.card_coe, ftc_allFaces_card_sum items hFaceDisj] at hs
    have hsum : (items.map fun c => c.faces.card).sum = dp.faces.card + (extras.map fun c => c.faces.card).sum := rfl
    change Fout.card + (items.map fun c => c.faces.card).sum = D.faces.card at hs
    rw [hsum, hF] at hs
    have hdpF : dp.m + 5 ≤ dp.faces.card := dp.hFaces_card
    omega
  have hrem_inj := ftc_rem_inj_of_ears_covered D items hCovRaw
  have hrem_sub : ∀ j ∈ remE, boundaryEdgeFace D j ∈ Fout := fun j hj => by
    have hnotA := (Finset.mem_sdiff.mp hj).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF' => ?_⟩
    obtain ⟨c, hc, hfc⟩ := ftc_mem_allFaces.mp hF'
    exact c.hOut_not j (fun hjc => hnotA (ftc_mem_allArc.mpr ⟨c, hc, hjc⟩)) hfc
  have htax_sub : ftcAllTax D items ⊆ Fout := fun f hf => by
    obtain ⟨c, hc, hfc⟩ := ftc_mem_allTax.mp hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF' => ?_⟩
    obtain ⟨c', hc', hfc'⟩ := ftc_mem_allFaces.mp hF'
    rcases List.mem_cons.mp hc with rfl | hce
    · simp only [cD, FtcDpCap.toItem, Finset.mem_singleton] at hfc; subst hfc
      rcases List.mem_cons.mp hc' with rfl | hce'
      · exact dp.hg2_not_in hfc'
      · exact hExtNotInG2 c' hce' hfc'
    · rw [hExtNoTax c hce] at hfc; exact (Finset.notMem_empty _ hfc).elim
  have htax_ub : ∀ f ∈ ftcAllTax D items, scaledFaceArea D f / upperRadius ^ 2 + ftcTaxSumOf items f ≤ A0 := fun f hf => by
    have hnt : ∀ a ∈ extras, f ∉ a.taxFaces := fun a ha => by rw [hExtNoTax a ha]; simp
    have hf0 : f ∈ cD.taxFaces := by
      rcases ftc_mem_allTax.mp hf with ⟨a, ha, hfa⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hfa
      · exact (hnt a ha' hfa).elim
    have hsz : ftcTaxSumOf extras f = 0 := ftc_taxSumOf_zero_of_notMem _ fun hm => by
      obtain ⟨a, ha, hfa⟩ := ftc_mem_allTax.mp hm; exact hnt a ha hfa
    simpa [items, ftcTaxSumOf, hf0, hsz] using cD.htax_ub f hf0
  have htax_disj : 2 ≠ 0 → Disjoint (ftcAllTax D items) (remE.image (boundaryEdgeFace D)) := fun _ =>
    Finset.disjoint_left.mpr fun f hfT hfR => by
      obtain ⟨c, hc, hfc⟩ := ftc_mem_allTax.mp hfT
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfR
      rcases List.mem_cons.mp hc with rfl | hce
      · exact cD.htax_disj_bEF (by simp [cD, FtcDpCap.toItem]) _ hfc j rfl
      · rw [hExtNoTax c hce] at hfc; exact (Finset.notMem_empty _ hfc).elim
  have htau_le := ftc_tau_faces_le_no_nn D hT Fout remE 2 hrem_sub (fun _ => hrem_inj)
    (ftcAllTax D items) (ftcTaxSumOf items) htax_sub htax_ub htax_disj
  have htau_le' :
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) +
      (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum ≤ (Fout.card : ℝ) * A0 := by
    rw [← ftc_allTax_sum_eq items]; simpa using htau_le
  have htel :
      (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
      (items.map fun c => ∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2).sum =
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (items.map fun c => ∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2).sum := by
    rw [← ftc_allArc_sum items hArcDisj, ← ftc_allFaces_sum items hFaceDisj]
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D]
  have hcap_sum := ftc_cap_sum_v items
  have hsum_ang : (∑ j ∈ remE, scaledPolarGap D j) + (items.map fun c => c.d).sum = 2 * Real.pi := by
    have hd_eq : (items.map fun c => c.d).sum = (items.map fun c => ∑ j ∈ c.arc, scaledPolarGap D j).sum := by
      congr 1; apply List.map_congr_left; intro c _; exact c.hsumA.symm
    rw [hd_eq, ← ftc_allArc_sum items hArcDisj,
      ← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    exact (lemma_B4_ccw_order D hT.1).2.2.2
  have htax_ext_zero : (extras.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum = 0 := by
    have haux : ∀ xs : List (FtcCapItem D), (∀ c ∈ xs, c.taxFaces = ∅) →
        (xs.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum = 0 := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons c cs ih =>
        intro ha; simp only [List.map_cons, List.sum_cons, ha c List.mem_cons_self, Finset.sum_empty, zero_add]
        exact ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
    exact haux extras hExtNoTax
  have hdp_val : (dpT : ℝ) / 1000 + (180 : ℝ) / 1000 ≤
      cD.v + (∑ f ∈ cD.taxFaces, cD.taxOf f) - ((ocGroupLHiK gid : ℝ) / ocK) * cD.d := by
    have hpsi : ftcCapFn 3 (min dp.m 6) dp.d + (180 : ℝ) / 1000 ≤
        cD.v + ∑ f ∈ cD.taxFaces, cD.taxOf f := cD.hpsi
    have hf3 : ftcCapFn 3 (min dp.m 6) dp.d = threeEdgePsi (min dp.m 6) dp.d := by
      unfold ftcCapFn ocCapFn; simp
    rw [hf3] at hpsi
    have hcDd : cD.d = dp.d := rfl
    rw [hcDd]
    linarith only [hDpLo, hpsi]
  have hExt_split : (extras.map fun c => c.v - ((ocGroupLHiK gid : ℝ) / ocK) * c.d).sum =
      (extras.map fun c => c.v).sum - ((ocGroupLHiK gid : ℝ) / ocK) * (extras.map fun c => c.d).sum := by
    have haux : ∀ xs : List (FtcCapItem D),
        (xs.map fun c => c.v - ((ocGroupLHiK gid : ℝ) / ocK) * c.d).sum =
        (xs.map fun c => c.v).sum - ((ocGroupLHiK gid : ℝ) / ocK) * (xs.map fun c => c.d).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact haux extras
  have hd_ext_nn : 0 ≤ (extras.map fun c => c.d).sum := by
    have haux : ∀ xs : List (FtcCapItem D), 0 ≤ (xs.map fun c => c.d).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons c cs ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg c.hd0 ih
    exact haux extras
  have hd_tot_nn : 0 ≤ (items.map fun c => c.d).sum := by
    simp only [items, List.map_cons, List.sum_cons]; exact add_nonneg cD.hd0 hd_ext_nn
  obtain ⟨L, cOrd, hLlo, hLhi, hclo, hchi, hAhi, hOrd⟩ := hLine
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd ≤
      ∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2 +
      ∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ remE) => hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    have hrew : (∑ j ∈ remE, ((scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0)) =
        (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
        (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hrew] at h
  have hL_pi : 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000) ≤ L * (2 * Real.pi) := by
    have hpi : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
      simpa [ocK] using ftc_ocKConsts_sound.2.2.2.2.2.2.2.2
    calc 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000)
        = ((lLo10k : ℝ) / 10000) * (2 * ((3141592 : ℝ) / 1000000)) := by ring
      _ ≤ L * (2 * Real.pi) :=
        mul_le_mul hLlo (by linarith only [hpi]) (by norm_num) (hL0.trans hLlo)
  have hL_mul : L * (items.map fun c => c.d).sum ≤ ((ocGroupLHiK gid : ℝ) / ocK) * (items.map fun c => c.d).sum :=
    mul_le_mul_of_nonneg_right hLhi hd_tot_nn
  have h2pi_split : L * (2 * Real.pi) = L * (∑ j ∈ remE, scaledPolarGap D j) + L * (items.map fun c => c.d).sum := by
    rw [← mul_add, hsum_ang]
  have hrc : (remE.card : ℝ) + (Δ : ℝ) = (nOrd : ℝ) := by exact_mod_cast hrem_card
  have hnc : (nOrd : ℝ) * cOrd = (remE.card : ℝ) * cOrd + (Δ : ℝ) * cOrd := by rw [← hrc, add_mul]
  have hc_lo : ((cLo10k : ℝ) / 10000) * (nOrd : ℝ) ≤ (nOrd : ℝ) * cOrd := by
    rw [mul_comm ((cLo10k : ℝ) / 10000)]; exact mul_le_mul_of_nonneg_left hclo (Nat.cast_nonneg nOrd)
  have hdc : (Δ : ℝ) * cOrd ≤ (Δ : ℝ) * A0 := mul_le_mul_of_nonneg_left hchi (Nat.cast_nonneg Δ)
  have hf_le : (Fout.card : ℝ) * A0 + (Δ : ℝ) * A0 ≤ (fRem : ℝ) * A0 := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFout_card) A0_pos.le
  have hf_hi : (fRem : ℝ) * A0 ≤ ((129904 : ℝ) / 100000) * (fRem : ℝ) := by
    rw [mul_comm ((129904 : ℝ) / 100000)]; exact mul_le_mul_of_nonneg_left hAhi (Nat.cast_nonneg fRem)
  have hT_rew : ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 =
      (dpT : ℝ) / 1000 + (180 : ℝ) / 1000 + (kQ : ℝ) * ((earM : ℝ) / 1000) := by push_cast; ring
  have hitems_d : (items.map fun c => c.d).sum = cD.d + (extras.map fun c => c.d).sum := rfl
  have hitems_v : (items.map fun c => c.v).sum = cD.v + (extras.map fun c => c.v).sum := rfl
  have hitems_tax : (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum = ∑ f ∈ cD.taxFaces, cD.taxOf f :=
    (congrArg ((∑ f ∈ cD.taxFaces, cD.taxOf f) + ·) htax_ext_zero).trans (add_zero _)
  have hExtLo' : (kQ : ℝ) * ((earM : ℝ) / 1000) ≤
      (extras.map fun c => c.v).sum - ((ocGroupLHiK gid : ℝ) / ocK) * (extras.map fun c => c.d).sum :=
    hExtLo.trans_eq hExt_split
  have h_rem_v : (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) + (items.map fun c => c.v).sum =
      ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 := by
    rw [hcap_sum]
    set sR := ∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2
    set sA := (items.map fun c => ∑ j ∈ c.arc, scaledSectorArea D j / upperRadius ^ 2).sum
    set sF := ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2
    set sI := (items.map fun c => ∑ f ∈ c.faces, scaledFaceArea D f / upperRadius ^ 2).sum
    have ht : sR + sA = sF + sI := htel
    linarith only [ht]
  have h_step1 : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd +
      (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum ≤
      (Fout.card : ℝ) * A0 := by
    linarith only [hord_sum, h_rem_v, htau_le']
  have h_cap_lo : ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 ≤
      (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum -
        L * (items.map fun c => c.d).sum := by
    have h_hiK_lo : ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 ≤
        (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum -
          ((ocGroupLHiK gid : ℝ) / ocK) * (items.map fun c => c.d).sum := by
      have h_add := add_le_add hdp_val hExtLo'
      rw [hT_rew, hitems_v, hitems_tax, hitems_d]
      linarith only [h_add]
    exact h_hiK_lo.trans (sub_le_sub_left hL_mul _)
  have h_main : 2 * ((3141592 : ℝ) / 1000000) * ((lLo10k : ℝ) / 10000) +
      ((cLo10k : ℝ) / 10000) * (nOrd : ℝ) + ((dpT + 180 + earM * (kQ : Int) : Int) : ℝ) / 1000 ≤
      ((129904 : ℝ) / 100000) * (fRem : ℝ) := by
    have hEq : L * (2 * Real.pi) + (nOrd : ℝ) * cOrd +
        ((items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum -
          L * (items.map fun c => c.d).sum) =
        (L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd +
          (items.map fun c => c.v).sum + (items.map fun c => ∑ f ∈ c.taxFaces, c.taxOf f).sum) +
        (Δ : ℝ) * cOrd := by linarith only [h2pi_split, hnc]
    exact (add_le_add (add_le_add hL_pi hc_lo) h_cap_lo).trans <|
      (le_of_eq hEq).trans <| (add_le_add h_step1 hdc).trans <| hf_le.trans hf_hi
  exact not_lt_of_ge (sub_nonpos.mpr h_main) (ftc_margin_pos_real_of_check hMargin)

/-- For any `m = 30, B ∈ {17, 18}, d = 1, a = 0, e₂ = 0, e₁ ≤ 2, c₂ = 1` strict competitor
containing a double-pocket edge `{s₁, s₂}`, the extracted 3-edge double-pocket cap has
short boundary arc length `m ≤ 5`. -/
theorem d1_maxMp5_dpCap_m_le_five
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB : D.B = 17 ∨ D.B = 18)
    (hd1 : deepCount D = 1) (ha0 : attachedLeafCount D = 0)
    (he2 : quadCapCount D = 0) (he1 : singleEarCount D ≤ 2)
    (hc2 : doublePocketCount D = 1)
    {s₁ s₂ : Fin D.m} (hs1 : s₁ ∈ pureShellSites D) (hs2 : s₂ ∈ pureShellSites D)
    (hne : s₁ ≠ s₂) (hadj : VoronoiAdjacent D.center s₁ s₂) :
    ∃ (u v : Fin D.m) (a : Fin D.B) (m : ℕ)
      (arc : Finset (Fin D.B)) (faces : Finset D.Face),
      u ∈ deepShellSites D ∧ v ∈ deepShellSites D ∧
      m < D.B ∧ m ≤ 5 ∧
      arc = (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a) ∧
      arc.card = m ∧
      (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ faces) ∧
      DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.enclosedInterior D u v faces = {s₁, s₂} ∧
      directedBoundaryOf D faces =
        ((Finset.univ : Finset (Fin m)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} := by
  let _ := hd1; let _ := ha0; let _ := hc2
  have hnoP3 := noP3_pureShell_of_cover D hT hm30
  have hs2_in : s₂ ∈ neighbors D.center s₁ ∩ pureShellSites D :=
    Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hs2⟩
  have hs1_in : s₁ ∈ neighbors D.center s₂ ∩ pureShellSites D :=
    Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj.symm, hs1⟩
  have hdp : ({s₁, s₂} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
    Finset.mem_filter.mpr
      ⟨(pair_mem_voronoiEdges_iff D.center s₁ s₂).mpr hadj,
       s₁, s₂, hs1, hs2, hne, rfl,
       (hnoP3 s₂ hs2).2 s₁ hs1_in,
       (hnoP3 s₁ hs1).2 s₂ hs2_in⟩
  obtain ⟨capOf, hdpEq, _⟩ := ftc_all_dp_caps_extract D hT hm30
  let dp := capOf {s₁, s₂} hdp
  have hPairEq : ({dp.s₁, dp.s₂} : Finset (Fin D.m)) = {s₁, s₂} :=
    dp.hEdge_eq.symm.trans (hdpEq {s₁, s₂} hdp)
  have h_le5 : dp.m ≤ 5 := by
    by_contra hgt; push Not at hgt
    have hm_eq : min dp.m 6 = 6 := min_eq_right hgt
    have hraw_eq := ftc_raw_eq_single_of_q0 D he2
    let S_out := (singleEarIndices D).filter (fun k => boundaryEdgeFace D k ∉ dp.faces)
    obtain ⟨es, hlen, hmem, hpw, hcov⟩ := ftc_pick_ears_list D hT S_out (Finset.filter_subset _ _)
    have hdisjE := ftc_ear_list_disj_dp D es dp fun e he => (Finset.mem_filter.mp (hmem e he)).2
    have hpwE := ftc_ear_list_pw_disj D es hpw
    have hsumE := ftc_ear_list_sums D es
    have hlen_le : es.length ≤ 2 := by rw [hlen]; exact (Finset.card_filter_le _ _).trans he1
    have hCovRaw : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
        j ∈ ftcAllArc D ((dp.toItem hT) :: es.map FtcEarCap.toItem0) := fun k hk j hj => by
      rw [hraw_eq] at hk
      by_cases hIn : boundaryEdgeFace D k ∈ dp.faces
      · exact ftc_mem_allArc.mpr ⟨dp.toItem hT, List.mem_cons_self,
          ftc_ear_bEF_in_dp_imp_arc D dp (Finset.mem_filter.mp hk).2 hIn hj⟩
      · obtain ⟨e, he, rfl⟩ := hcov k (Finset.mem_filter.mpr ⟨hk, hIn⟩)
        exact ftc_mem_allArc.mpr ⟨e.toItem0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩),
          by simp only [FtcEarCap.toItem0, e.hArc_eq]; rcases hj with rfl | rfl <;> simp⟩
    have hExtLoG3 : (es.length : ℝ) * (((-1706 : Int) : ℝ) / 1000) ≤
        ((es.map FtcEarCap.toItem0).map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum := by
      have haux : ∀ xs : List (FtcEarCap D), (xs.length : ℝ) * ((-1706 : ℝ) / 1000) ≤
          ((xs.map FtcEarCap.toItem0).map fun c => c.v - ((ocGroupLHiK 3 : ℝ) / ocK) * c.d).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons e rest ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons, FtcEarCap.toItem0]
          have he := b18_ear0_lower e.hd0 e.hdHi
          linarith only [he, e.hPsi0, ih]
      simpa only [Int.cast_neg, Int.cast_ofNat] using haux es
    have hdpLoG3 := b18_dp_g3_row_lower (by omega) (by rw [hm_eq]; exact b18_lk_g3_6) dp.hd0 dp.hDom
    have hF := ftc_m30_face_card D hm30
    rcases hB with hB17 | hB18
    · have hF41 : D.faces.card = 41 := by omega
      rcases (show es.length = 0 ∨ es.length = 1 ∨ es.length = 2 by omega) with hk | hk | hk
      · have hes_nil : es = [] := List.eq_nil_of_length_eq_zero hk
        subst hes_nil
        have hdpLoG1 := ftc_dp_g1_row_lower (by omega) (by rw [hm_eq]; exact ftc_lk_g1_6) dp.hd0 dp.hDom
        exact ftc_run_dp_and_extras_gen D hT (gid := 1) (kQ := 0) (lLo10k := 132551) (cLo10k := -20435)
          (dpT := -21587) (earM := 0) hB17 hF41 dp [] (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simpa using hCovRaw) (by norm_num)
          (by simpa only [Int.cast_neg, Int.cast_ofNat] using ftc_line_g1_sound D hT) hdpLoG1 (by simp)
          (by simp only [hm_eq, List.map_nil, List.sum_nil]; decide +kernel)
      · exact ftc_run_dp_and_extras_gen D hT (gid := 3) (kQ := es.length) (lLo10k := 91106) (cLo10k := -4523)
          (dpT := -13732) (earM := -1706) hB17 hF41 dp (es.map FtcEarCap.toItem0)
          (fun c hc => ⟨hdisjE.1 c hc, hdisjE.2 c hc⟩) hpwE.1 hpwE.2
          (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; rfl)
          (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; exact ftc_dp_g2_not_in_nondeep D dp e.hNoDeep)
          hCovRaw (by norm_num)
          (by simpa only [Int.cast_neg, Int.cast_ofNat] using b18_line_g3_sound D hT) hdpLoG3 hExtLoG3
          (by rw [hsumE.1, hsumE.2.1, hm_eq, hk]; decide +kernel)
      · exact ftc_run_dp_and_extras_gen D hT (gid := 3) (kQ := es.length) (lLo10k := 91106) (cLo10k := -4523)
          (dpT := -13732) (earM := -1706) hB17 hF41 dp (es.map FtcEarCap.toItem0)
          (fun c hc => ⟨hdisjE.1 c hc, hdisjE.2 c hc⟩) hpwE.1 hpwE.2
          (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; rfl)
          (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; exact ftc_dp_g2_not_in_nondeep D dp e.hNoDeep)
          hCovRaw (by norm_num)
          (by simpa only [Int.cast_neg, Int.cast_ofNat] using b18_line_g3_sound D hT) hdpLoG3 hExtLoG3
          (by rw [hsumE.1, hsumE.2.1, hm_eq, hk]; decide +kernel)
    · have hF40 : D.faces.card = 40 := by omega
      exact ftc_run_dp_and_extras_gen D hT (gid := 3) (kQ := es.length) (lLo10k := 91106) (cLo10k := -4523)
        (dpT := -13732) (earM := -1706) hB18 hF40 dp (es.map FtcEarCap.toItem0)
        (fun c hc => ⟨hdisjE.1 c hc, hdisjE.2 c hc⟩) hpwE.1 hpwE.2
        (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; rfl)
        (fun c hc => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; exact ftc_dp_g2_not_in_nondeep D dp e.hNoDeep)
        hCovRaw (by norm_num)
        (by simpa only [Int.cast_neg, Int.cast_ofNat] using b18_line_g3_sound D hT) hdpLoG3 hExtLoG3
        (by
          rw [hsumE.1, hsumE.2.1, hm_eq]
          rcases (show es.length = 0 ∨ es.length = 1 ∨ es.length = 2 by omega) with hk | hk | hk <;>
            (rw [hk]; decide +kernel))
  exact ⟨dp.u, dp.v, dp.a, dp.m, dp.arc, dp.faces,
    dp.hu_ds, dp.hv_ds, dp.hmB, h_le5, dp.hArc_eq, dp.hArc_card, dp.hOut_not,
    dp.hEnc_eq.trans hPairEq, dp.hDir_eq⟩

/-- Unconditional exclusion of double pockets on every `m = 29, B ∈ {16, 17, 18}`
strict competitor with `e₁ = 0` and `e₂ = 0`. -/
theorem m29_doublePocketCount_eq_zero_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm29 : D.m = 29) (hB : D.B = 16 ∨ D.B = 17 ∨ D.B = 18)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0) :
    doublePocketCount D = 0 := by
  let _ := he1; let _ := he2
  by_contra hne
  have hpos : 0 < (doublePocketEdges D).card := Nat.pos_of_ne_zero hne
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos
  have hB16_of_dp : ∀ e ∈ doublePocketEdges D, 16 ≤ D.B := fun _ _ => by
    rcases hB with h | h | h <;> omega
  obtain ⟨capOf, _, _⟩ := ftc_all_dp_caps_extract_res D hT hB16_of_dp
  let dp := capOf e0 he0
  have hemp : oooBoundaryEdges D = ∅ :=
    (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.m29_polish_unconditional_of_cover D hT hm29).1
  have hCovRaw : ∀ k ∈ rawOOOEars D, ∀ j : Fin D.B, (j = boundaryPrev D k ∨ j = k) →
      j ∈ ftcAllArc D ((dp.toItem hT) :: []) := fun k hk _ _ => by
    have hval := rawOOOEars_face_val D (Finset.mem_filter.mp hk).2
    have hmemO : k ∈ oooBoundaryEdges D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hap := (boundaryEdgeApex_spec D k).1; rw [hval] at hap
      simp only [Finset.mem_insert, Finset.mem_singleton] at hap
      rcases hap with h | h | h <;> rw [h] <;> exact D.boundary.owner_boundary _
    rw [hemp] at hmemO
    exact (Finset.notMem_empty _ hmemO).elim
  have hF : D.faces.card + D.B = 56 := by have := face_count_euler D; omega
  have hm1 : 1 ≤ min dp.m 6 := by have := dp.hm1; omega
  have hm_cases : min dp.m 6 = 1 ∨ min dp.m 6 = 2 ∨ min dp.m 6 = 3 ∨
      min dp.m 6 = 4 ∨ min dp.m 6 = 5 ∨ min dp.m 6 = 6 := by omega
  rcases hB with hB16 | hB17 | hB18
  · have hF40 : D.faces.card = 40 := by omega
    have hrun := fun (dpT : Int)
        (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK 1 : ℝ) / ocK) * dp.d)
        (hM : ftcCheckMarginPos 132551 (-20435) dpT 0 (16 - min dp.m 6) (35 - min dp.m 6) 0 = true) =>
      ftc_run_dp_and_extras_gen D hT (gid := 1) (kQ := 0) (lLo10k := 132551) (cLo10k := -20435)
        (dpT := dpT) (earM := 0) hB16 hF40 dp [] (by simp) (by simp) (by simp) (by simp) (by simp)
        hCovRaw (by norm_num)
        (by simpa only [Int.cast_neg, Int.cast_ofNat] using ftc_line_g1_sound D hT) hDpLo (by simp)
        (by simpa [show 40 - 5 = 35 by decide] using hM)
    rcases hm_cases with hm | hm | hm | hm | hm | hm
    · exact hrun (-7592) (ftc_dp_g1_row_lower hm1 (by rw [hm]; exact ftc_lk_g1_1) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-10697) (ftc_dp_g1_row_lower hm1 (by rw [hm]; exact ftc_lk_g1_2) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-14397) (ftc_dp_g1_row_lower hm1 (by rw [hm]; exact ftc_lk_g1_3) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-18059) (ftc_dp_g1_row_lower hm1 (by rw [hm]; exact ftc_lk_g1_4) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-21195) (ftc_dp_g1_row_lower hm1 (by rw [hm]; exact ftc_lk_g1_5) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-21587) (ftc_dp_g1_row_lower hm1 (by rw [hm]; exact ftc_lk_g1_6) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
  · have hF39 : D.faces.card = 39 := by omega
    have hrun := fun (dpT : Int)
        (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK 3 : ℝ) / ocK) * dp.d)
        (hM : ftcCheckMarginPos 91106 (-4523) dpT 0 (17 - min dp.m 6) (34 - min dp.m 6) 0 = true) =>
      ftc_run_dp_and_extras_gen D hT (gid := 3) (kQ := 0) (lLo10k := 91106) (cLo10k := -4523)
        (dpT := dpT) (earM := 0) hB17 hF39 dp [] (by simp) (by simp) (by simp) (by simp) (by simp)
        hCovRaw (by norm_num)
        (by simpa only [Int.cast_neg, Int.cast_ofNat] using b18_line_g3_sound D hT) hDpLo (by simp)
        (by simpa [show 39 - 5 = 34 by decide] using hM)
    rcases hm_cases with hm | hm | hm | hm | hm | hm
    · exact hrun (-6177) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_1) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-7629) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_2) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-9639) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_3) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-11808) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_4) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-13533) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_5) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-13732) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_6) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
  · have hF38 : D.faces.card = 38 := by omega
    have hrun := fun (dpT : Int)
        (hDpLo : (dpT : ℝ) / 1000 < threeEdgePsi (min dp.m 6) dp.d - ((ocGroupLHiK 3 : ℝ) / ocK) * dp.d)
        (hM : ftcCheckMarginPos 91106 (-4523) dpT 0 (18 - min dp.m 6) (33 - min dp.m 6) 0 = true) =>
      ftc_run_dp_and_extras_gen D hT (gid := 3) (kQ := 0) (lLo10k := 91106) (cLo10k := -4523)
        (dpT := dpT) (earM := 0) hB18 hF38 dp [] (by simp) (by simp) (by simp) (by simp) (by simp)
        hCovRaw (by norm_num)
        (by simpa only [Int.cast_neg, Int.cast_ofNat] using b18_line_g3_sound D hT) hDpLo (by simp)
        (by simpa [show 38 - 5 = 33 by decide] using hM)
    rcases hm_cases with hm | hm | hm | hm | hm | hm
    · exact hrun (-6177) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_1) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-7629) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_2) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-9639) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_3) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-11808) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_4) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-13533) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_5) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)
    · exact hrun (-13732) (b18_dp_g3_row_lower hm1 (by rw [hm]; exact b18_lk_g3_6) dp.hd0 dp.hDom) (by rw [hm]; decide +kernel)

end FinalClosures

end
end DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
