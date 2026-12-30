module

public import DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
import Mathlib.Tactic

@[expose] public section

/-!
Deterministic schema-`302` (`k302`) two-deep sector DP transition-generator
completeness specification, K2 oracle matching bridge, and end-to-end
adjacent two-deep exclusion for `N = 30`:

1. **Pure Deterministic `k302` Automaton & Dual-Table Compilation (`D`-Independent)**:
   - Encodes the exact schema-`302` (`z_mode = 1`, `flags ⊆ {1, 2, 4, 32}`)
     site, outer-owner, edge, and internal-edge label algebra (`D2VertLabel`,
     `D2OuterLabel`, `D2EdgeLabel`, `D2IeLabel`), symbolic corner/face/boundary
     generators (`buildD2BaseSddFaces`, `buildD2StepSpec`, `buildD2PortFanSpec`),
     exact `Eq. (7)-(8)` `gam` shift accumulators, and `C2`/`C4`/`C6` step
     admissibility (`d2StepAdmissible`).
   - Defines `D2BucketGeneratorComplete` and `D2BundleGeneratorComplete cert`
     purely on `cert: D2BundleCert` (zero dependence on `D`, `bridge`, `S`,
     or `trace`), plus `D2OracleMatchesGenerator cert hGen O` linking the
     generated symbolic specs to any `O: Oracles.OracleAdapter.D2CertifiedK2Oracle cert`
     (including `CertifiedK2Oracle.ofFastEvaluators`).

2. **Unconditional Raw-`D` Rim Ordering, `SSO` Partition & `e1 ∈ {0, 1}` Fan Contiguity**:
   - Extends `Frontend.SkeletonForward.clean_outer_fan_structure` uniformly to
     `e1 = 1` (`SingleEarCutData`), proving contiguous boundary-owner fan order,
     exact `siteDegree = interiorNeighborCount + effFan + 1`, and unconditional
     `1 ≤ effFan w` on every `C4` single-pocket tip `w ∈ singlePocketSites D`.
   - Extracts every step's exact `SSO` rim faces (`1` for `C2`, `2` for `C4`,
     `3` for `C6`), proves their pairwise-disjoint bijection onto `ssoFaces P`,
     and establishes exact cyclic rim-order alignment with `P: CentralPatchBoundary.Data`.

3. **Automaton Completeness Hook (`d2GeneratedTransitionsContain_of_complete`)**:
   - Executes the deterministic `k302` sector state machine along raw `D`'s
     extracted `D2PhysicalSectorTrace`, proving admissibility at every step,
     exact `IsSubseq` containment inside `bktDP.sec0Trans` and `bktDP.sec1Trans`,
     port fan and join membership, `hasH3` activation, and exact `e1 = 1` cut
     placement matching `trace.cutData`.

4. **K2 Oracle Matching Hook (`d2OracleMatchesPhysical_of_certifiedK2`)**:
   - Constructs a conflict-free balanced `GlobalDualWeights D` (`W.wL = W.wR = 0`),
     proves exact linearity of shifted `FaceSpec` / `BoundarySpec` evaluations
     under all 6 corner permutations, discharges nonnegative Delaunay
     opposite-angle slacks (`delaunay_cut_nonneg`) and nonnegative `Eq. (7)-(8)`
     bridge-midpoint cuts (`d2_physical_eq78_cut_nonneg` / `d2_gamEntry_midpoint_cut_nonneg`),
     and proves `D2OracleMatchesPhysical` directly from `D2CertifiedK2Oracle cert`.

5. **End-to-End Exclusion (`d2_adjacent_excluded_of_complete_k2_bundles`)**:
   - Eliminates ALL `D2GeneratedTransitionsContain` and `D2OracleMatchesPhysical`
     hypotheses in favor of `D2BundleGeneratorComplete` + `D2CertifiedK2Oracle`
     + `D2OracleMatchesGenerator`.
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 ResidualTarget upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount mem_interiorSites_iff three_cycle_is_face interior_degree_ge_four adjacent_of_face interior_edge_second_face_of_mem deep_neighbor_mem_interior)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledCenter scaledNormRadius scaledPolarGap scaledFaceArea scaledSectorArea lemma_B1_radial_band lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec alphaMax)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces siteDegree mem_BoundarySites_iff mem_ShellSites_iff ShellSites_subset_interior DeepSites_subset_interior disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep site_trichotomy seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   oooBoundaryEdges shellBoundaryEdges fanDegree
   singleEarCount quadCapCount pureShellSites deepShellSites
   singlePocketSites doublePocketEdges singlePocketCount doublePocketCount
   nonDeepFaces RegimeD2)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (AtScaleU30 Q0_eq_u30_frac ownerStep ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext IsSymmetricFaceSpec boundaryEdgeWeight physicalTriangleWeight physicalFaceWeight GlobalDualWeights dualFaceWeight dualBoundaryWeight faceVertexAngle dualFaceWeight_eq_physicalFaceWeight dualBoundaryWeight_eq_boundaryEdgeWeight global_telescoping_conservation)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier (validD2Flags hasSecTag hasXySplit hasTieC6Ie hasKeepO3Gb D2Bucket D2Eq8Row D2GamEntry D2BlockKind D2NodeFlux D2CutOption D2SectorTrans D2EndpointFan D2JoinSpec D2BucketDP D2BundleCert blockEarDelta checkD2Eq8Row checkD2GamEntry checkD2Bundle checkD2BundlePartition D2OracleValid IsSubseq)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (D2PhysicalOracleCert TwoDeepBridge checkD2FamilyComplement)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (TwoDeepSectorData enumerateD2Buckets enumerateD2Buckets_sound D2CutRegion PhysicalD2SectorLayout delaunay_opposite_angle_sum_le_pi delaunay_cut_nonneg boundary_arc_span_bounds d2_bridge_midpoint_eq78_nonneg evalD2StepReal evalD2EndpointFanReal D2CutPlacement attachCutAt)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount boundaryPrev_eq_ownerPrev ownerStep_two_ownerPrev dualCutBoundaryWeight dualCutBoundaryWeight_eq_boundaryEdgeWeight excisedPsiCoeff excised_ear_telescoping_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (CoreBlockCover extractCentralPatchData centralPatch_size_eq_shellCount centralFaces ssoFaces outsideFace_injective ssoFaces_card_eq sooFacesClean clean_face_partition supIdx owner_supIdx outsideFace_directedEdges boundaryEdgeFace_directedEdges clean_outer_fan_structure ownerStep_add ownerStep_eq_boundaryShift)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction (face_val_card_three sector0OppFace sector0OppApex sector0OppFace_spec sector1OppFace sector1OppApex sector1OppFace_spec singlePocket_attaches_to_unique_step doublePocket_attaches_to_unique_step D2StepGeometry extractStepGeo0 extractStepGeo1 extractStepGeo0_oppApex stepGeo_partition_and_centralFaces D2OuterBoundaryRegime
   SingleEarCutData extractSingleEarCutData classifyCutRegion
   physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data
   extractD2PhysicalSectorTrace shellBoundaryEdges_partition sum_sooFaces_by_shell
   d2_physical_eq78_cut_nonneg D2PhysicalSectorTrace
   D2GeneratedTransitionsContain D2OracleMatchesPhysical
   d2_adjacent_excluded_of_generated_bundles
   d2_adjacent_excluded_of_generated_complement_bundles)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2FaceCert K2BoundaryCert CutChordSpec D2CertifiedK2Oracle checkD2Bundle_eq8_gam_valid)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross sqNorm length length_nonneg length_sq length_vsub_swap vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_symm)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent pair_mem_voronoiEdges_iff unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation (positiveTriangle positiveTriangle_vertices positiveTriangle_valid positiveTriangle_positive directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open scoped BigOperators Classical

/-! ## Section 1: Pure Deterministic `k302` Automaton Labels, Symbolic Specs & Completeness -/

/-- Outer-neighbor descriptor `(min g 2, isTip_if_pos)` carried at sector endpoints
to connect sector transitions cleanly with port `X`/`Y` outer fans. -/
structure D2OutOpt where
  gCap : Nat
  isTip : Bool
  deriving DecidableEq, Repr

/-- Canonical constructor of `D2OutOpt` matching schema-`302` `z_mode = 1`:
zero-fan sites always carry `isTip = false`. -/
def mkOutOpt (g : Nat) (isTip : Bool) : D2OutOpt := ⟨min g 2, if g == 0 then false else isTip⟩

/-- Sector-automaton site signature `(xb, g, isTip, sjt, pt)`:
- `xb = 0` for internal core sites and pocket tips,
- `xb = 1` for ports when `xyOn = false`,
- `xb = 11` / `12` for port `X` / `Y` when `xyOn = true`. -/
structure D2SiteSig where
  xb : Nat
  g : Nat
  isTip : Bool
  sjt : Nat
  pt : Nat
  deriving DecidableEq, Repr

/-- Exact symbolic boundary-owner label space of schema `302` (`z_mode = 1`). -/
inductive D2OuterLabel where
  | ox
  | oxL
  | oxR
  | oy
  | oyL
  | oyR
  | o5 (sjt : Nat)
  | o4 (secTagged : Bool) (sjt g1 g2 : Nat) (tp1 tp2 : Bool)
  | o3 (secTagged : Bool) (sjt pt : Nat) (tp : Bool) (g pos gb0 gb1 : Nat)
  deriving DecidableEq, Repr

/-- Exact symbolic vertex label space of schema `302`. -/
inductive D2VertLabel where
  | deep (deg : Nat)
  | sx (g : Nat)
  | sy (g : Nat)
  | sPort (g : Nat)
  | sCore (secTagged : Bool) (sjt g : Nat)
  | sTip (secTagged : Bool) (sjt pt g : Nat)
  | outer (o : D2OuterLabel)
  deriving DecidableEq, Repr

/-- Deep-to-shell edge role tag (`SD_0`, `SD_L`, `SD_R`). -/
inductive D2SdTag where
  | sd0
  | sdL
  | sdR
  deriving DecidableEq, Repr

/-- Shell-to-outer edge role tag (`SO_L`, `SO_R`, `SO_in`). -/
inductive D2SoTag where
  | soL
  | soR
  | soIn
  deriving DecidableEq, Repr

/-- Exact symbolic non-IE edge label space of schema `302`. -/
inductive D2EdgeLabel where
  | sd (tag : D2SdTag) (deg : Nat)
  | so (tag : D2SoTag) (sv : D2VertLabel) (o : D2OuterLabel)
  | soZ (sv : D2VertLabel) (o : D2OuterLabel)
  | oo (oa ob : D2OuterLabel)
  | ooCut (oa ob : D2OuterLabel)
  deriving DecidableEq, Repr

/-- Exact symbolic internal shell-shell (`IE`) edge label space of schema `302`,
supporting both untied and `FLAG_TIE_C6_IE`-tied `C6` internal edges. -/
inductive D2IeLabel where
  | c2 (tagged : Bool) (sjt : Nat) (sv1 sv2 : D2VertLabel)
  | c4 (role : Nat) (tagged : Bool) (sjt : Nat) (sv1 sv2 svT : D2VertLabel)
  | c6Untied (role : Nat) (tagged : Bool) (sjt : Nat)
      (sv1 sv2 svA svB : D2VertLabel) (diag : Bool)
  | c6Tied (role : Nat) (tagged : Bool) (sjt : Nat) (u v : D2VertLabel) (diag : Bool)
  deriving DecidableEq, Repr

/-- Whether port `X`/`Y` splitting (`FLAG_XY_SPLIT`) is active on bucket `b`. -/
def d2XyOn (flags : Nat) (b : D2Bucket) : Bool := hasXySplit flags && decide (1 ≤ b.L0 ∧ 1 ≤ b.L1)

/-- Canonical vertex label `sv_of` for a shell site signature `s`. -/
def svOf (secTag xyOn : Bool) (s : D2SiteSig) : D2VertLabel :=
  if xyOn && s.xb == 11 then .sx s.g
  else if xyOn && s.xb == 12 then .sy s.g
  else if s.isTip then
    if secTag then .sTip true s.sjt s.pt s.g else .sTip false 0 0 s.g
  else if s.xb == 1 || s.xb == 11 || s.xb == 12 then .sPort s.g
  else if secTag then .sCore true s.sjt s.g else .sCore false 0 s.g

/-- Canonical outer-owner label `o_between` at cumulative sector offset `lOff`
(`0 ≤ lOff ≤ Lj`) between consecutive rim sites `s1` and `s2` in sector `sj`. -/
def oBetween (secTag xyOn : Bool) (b : D2Bucket) (sj : Bool)
    (s1 s2 : D2SiteSig) (lOff : Nat) : D2OuterLabel :=
  let Lj := if sj then b.L1 else b.L0
  if xyOn && !sj && lOff == 0 then if b.gX == 0 then .ox else .oxR
  else if xyOn && sj && lOff == Lj then if b.gX == 0 then .ox else .oxL
  else if xyOn && !sj && lOff == Lj then if b.gY == 0 then .oy else .oyL
  else if xyOn && sj && lOff == 0 then if b.gY == 0 then .oy else .oyR
  else
    let sjt := if secTag then (if sj then 1 else 0) else 0
    if s1.g == 0 || s2.g == 0 then
      if !xyOn && (lOff == 0 || lOff == Lj) then .o5 0 else .o5 sjt
    else if secTag then
      if !xyOn && ((lOff == 0 && ((!sj && 0 < b.gX) || (sj && 0 < b.gY))) ||
           (lOff == Lj && ((!sj && 0 < b.gY) || (sj && 0 < b.gX)))) then
        .o4 false 0 (min s1.g 2) (min s2.g 2) s1.isTip s2.isTip
      else .o4 true sjt (min s1.g 2) (min s2.g 2) s1.isTip s2.isTip
    else .o4 false 0 (min s1.g 2) (min s2.g 2) s1.isTip s2.isTip

/-- Canonical interior boundary-owner label `o3_label` at fan index `pos ∈ [0, g-2]`. -/
def o3Label (secTag keepO3Gb : Bool) (g pos : Nat) (tp : Bool)
    (gbp gbn sjt pt : Nat) : D2OuterLabel :=
  let gb0 := if keepO3Gb then gbp else 0; let gb1 := if keepO3Gb then gbn else 0
  if secTag then .o3 true sjt pt tp g pos gb0 gb1
  else .o3 false 0 0 tp g pos gb0 gb1

/-- Canonical shell-to-outer edge key (`SO_Z` when `gVal = 0`, `SO` otherwise). -/
def soKey (sv : D2VertLabel) (o : D2OuterLabel) (tag : D2SoTag) (gVal : Nat) : D2EdgeLabel :=
  if gVal == 0 then .soZ sv o else .so tag sv o

/-- Left outer boundary-owner label of port `X` (`isY = false`) or `Y` (`isY = true`). -/
def portFanOL (xyOn isY : Bool) (gPort : Nat) (op : D2OutOpt) : D2OuterLabel :=
  if xyOn && 1 ≤ gPort then (if isY then .oyL else .oxL)
  else if op.gCap == 0 || gPort == 0 then .o5 0
  else .o4 false 0 op.gCap (min gPort 2) op.isTip false

/-- Right outer boundary-owner label of port `X` (`isY = false`) or `Y` (`isY = true`). -/
def portFanOR (xyOn isY : Bool) (gPort : Nat) (on : D2OutOpt) : D2OuterLabel :=
  if xyOn && 1 ≤ gPort then (if isY then .oyR else .oxR)
  else if on.gCap == 0 || gPort == 0 then .o5 0
  else .o4 false 0 (min gPort 2) on.gCap false on.isTip

/-- Canonical `C2` internal-edge key. -/
def c2IeKey (secTag xyOn : Bool) (sjt : Nat) (sv1 sv2 : D2VertLabel) : D2IeLabel :=
  let tagged := secTag || xyOn
  .c2 tagged (if secTag then sjt else 0) sv1 sv2

/-- Canonical `C4` internal-edge key (`role`: `0 = R`, `1 = L`, `2 = 2`). -/
def c4IeKey (secTag xyOn : Bool) (role sjt : Nat) (sv1 sv2 svT : D2VertLabel) : D2IeLabel :=
  let tagged := secTag || xyOn
  .c4 role tagged (if secTag then sjt else 0) sv1 sv2 svT

/-- Canonical `C6` internal-edge key (`role`: `0 = 12, 1 = 1A, 2 = AB, 3 = B2, 4 = dg`). -/
def c6IeKey (secTag xyOn tieC6Ie : Bool) (role sjt : Nat)
    (sv1 sv2 svA svB : D2VertLabel) (diag : Bool) : D2IeLabel :=
  let tagged := secTag || xyOn
  let st := if secTag then sjt else 0
  if tieC6Ie then
    match role with
    | 0 => .c6Tied 0 tagged st sv1 sv2 false
    | 1 => .c6Tied 1 tagged st sv1 svA false
    | 2 => .c6Tied 2 tagged st svA svB false
    | 3 => .c6Tied 3 tagged st svB sv2 false
    | _ => if diag then .c6Tied 4 tagged st svA sv2 true
           else .c6Tied 4 tagged st sv1 svB false
  else .c6Untied role tagged st sv1 sv2 svA svB diag

/-- Exact boundary-label agreement at port `X` entering from sector `1` (`lOff = L1`, `1 ≤ b.gX`). -/
theorem oBetween_portX_left_eq_portFanOL (secTag xyOn : Bool) (b : D2Bucket) (sPrev sX : D2SiteSig) (hgX : sX.g = b.gX) (htpX : sX.isTip = false) (hgPos : 1 ≤ b.gX) : oBetween secTag xyOn b true sPrev sX b.L1 =
      portFanOL xyOn false b.gX (mkOutOpt sPrev.g sPrev.isTip) := by
  unfold oBetween portFanOL mkOutOpt
  have hgx0 : b.gX ≠ 0 := by omega
  have hgxB : (b.gX == 0) = false := beq_false_of_ne hgx0
  by_cases hxy : xyOn = true
  · subst hxy; simp [hgPos, hgxB]
  · have hxyF : xyOn = false := Bool.eq_false_iff.mpr hxy; subst hxyF; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.or_true, hgX, htpX, hgxB, Bool.or_false]
    by_cases hsp : sPrev.g = 0
    · simp [hsp]
    · have hgxPos : 0 < b.gX := by omega
      have hmin0 : (min sPrev.g 2 == 0) = false := beq_false_of_ne (by omega); have hspB : (sPrev.g == 0) = false := beq_false_of_ne hsp
      cases secTag <;> simp [hspB, hmin0, hgxPos]

/-- Exact boundary-label agreement at port `X` leaving into sector `0` (`lOff = 0`, `1 ≤ b.gX`). -/
theorem oBetween_portX_right_eq_portFanOR (secTag xyOn : Bool) (b : D2Bucket) (sX sNext : D2SiteSig) (hgX : sX.g = b.gX) (htpX : sX.isTip = false) (hgPos : 1 ≤ b.gX) : oBetween secTag xyOn b false sX sNext 0 =
      portFanOR xyOn false b.gX (mkOutOpt sNext.g sNext.isTip) := by
  unfold oBetween portFanOR mkOutOpt
  have hgx0 : b.gX ≠ 0 := by omega
  have hgxB : (b.gX == 0) = false := beq_false_of_ne hgx0
  by_cases hxy : xyOn = true
  · subst hxy; simp [hgPos, hgxB]
  · have hxyF : xyOn = false := Bool.eq_false_iff.mpr hxy; subst hxyF; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.true_or, hgX, htpX, hgxB, Bool.false_or]
    by_cases hsn : sNext.g = 0
    · simp [hsn]
    · have hgxPos : 0 < b.gX := by omega
      have hmin0 : (min sNext.g 2 == 0) = false := beq_false_of_ne (by omega); have hsnB : (sNext.g == 0) = false := beq_false_of_ne hsn
      cases secTag <;> simp [hsnB, hmin0, hgxPos]

/-- Exact boundary-label agreement at port `Y` entering from sector `0` (`lOff = L0`, `1 ≤ b.gY`). -/
theorem oBetween_portY_left_eq_portFanOL (secTag xyOn : Bool) (b : D2Bucket) (sPrev sY : D2SiteSig) (hgY : sY.g = b.gY) (htpY : sY.isTip = false) (hgPos : 1 ≤ b.gY) (hxyL : xyOn = true → 1 ≤ b.L0) : oBetween secTag xyOn b false sPrev sY b.L0 =
      portFanOL xyOn true b.gY (mkOutOpt sPrev.g sPrev.isTip) := by
  unfold oBetween portFanOL mkOutOpt
  have hgy0 : b.gY ≠ 0 := by omega
  have hgyB : (b.gY == 0) = false := beq_false_of_ne hgy0
  by_cases hxy : xyOn = true
  · subst hxy
    have hL0 : b.L0 ≠ 0 := by have := hxyL rfl; omega
    have hL0B : (b.L0 == 0) = false := beq_false_of_ne hL0; simp [hL0B, hgPos, hgyB]
  · have hxyF : xyOn = false := Bool.eq_false_iff.mpr hxy; subst hxyF; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.or_true, hgY, htpY, hgyB, Bool.or_false]
    by_cases hsp : sPrev.g = 0
    · simp [hsp]
    · have hgyPos : 0 < b.gY := by omega
      have hmin0 : (min sPrev.g 2 == 0) = false := beq_false_of_ne (by omega); have hspB : (sPrev.g == 0) = false := beq_false_of_ne hsp
      cases secTag <;> simp [hspB, hmin0, hgyPos]

/-- Exact boundary-label agreement at port `Y` leaving into sector `1` (`lOff = 0`, `1 ≤ b.gY`). -/
theorem oBetween_portY_right_eq_portFanOR (secTag xyOn : Bool) (b : D2Bucket) (sY sNext : D2SiteSig) (hgY : sY.g = b.gY) (htpY : sY.isTip = false) (hgPos : 1 ≤ b.gY) (hxyL : xyOn = true → 1 ≤ b.L1) : oBetween secTag xyOn b true sY sNext 0 =
      portFanOR xyOn true b.gY (mkOutOpt sNext.g sNext.isTip) := by
  unfold oBetween portFanOR mkOutOpt
  have hgy0 : b.gY ≠ 0 := by omega
  have hgyB : (b.gY == 0) = false := beq_false_of_ne hgy0
  by_cases hxy : xyOn = true
  · subst hxy
    have hL1 : 0 ≠ b.L1 := by have := hxyL rfl; omega
    have hL1B : (0 == b.L1) = false := beq_false_of_ne hL1; simp [hL1B, hgPos, hgyB]
  · have hxyF : xyOn = false := Bool.eq_false_iff.mpr hxy; subst hxyF; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.true_or, hgY, htpY, hgyB, Bool.false_or]
    by_cases hsn : sNext.g = 0
    · simp [hsn]
    · have hgyPos : 0 < b.gY := by omega
      have hmin0 : (min sNext.g 2 == 0) = false := beq_false_of_ne (by omega); have hsnB : (sNext.g == 0) = false := beq_false_of_ne hsn
      cases secTag <;> simp [hsnB, hmin0, hgyPos]

/-- Exact zero-fan continuity of `oBetween`: whenever an intermediate rim site `z`
has `z.g = 0`, the boundary owner shared by `(s1, z)` and `(z, s2)` at the same
sector offset `lOff` receives the Exact same `D2OuterLabel` from both sides. -/
theorem oBetween_zero_fan_eq (secTag xyOn : Bool) (b : D2Bucket) (sj : Bool) (s1 z s2 : D2SiteSig) (lOff : Nat) (hz : z.g = 0) :
    oBetween secTag xyOn b sj s1 z lOff = oBetween secTag xyOn b sj z s2 lOff := by
  unfold oBetween; simp [hz]

/-- Exact zero-fan continuity across port `X` (`b.gX = 0`) between end of sector `1`
(`lOff = L1`) and start of sector `0` (`lOff = 0`). -/
theorem oBetween_zero_portX_eq (secTag xyOn : Bool) (b : D2Bucket) (sPrev sX sNext : D2SiteSig) (hgX : b.gX = 0) (hsX : sX.g = 0) :
    oBetween secTag xyOn b true sPrev sX b.L1 = oBetween secTag xyOn b false sX sNext 0 := by
  unfold oBetween
  cases xyOn
  · simp [hsX]
  · simp [hgX]

/-- Exact zero-fan continuity across port `Y` (`b.gY = 0`) between end of sector `0`
(`lOff = L0`) and start of sector `1` (`lOff = 0`). -/
theorem oBetween_zero_portY_eq (secTag xyOn : Bool) (b : D2Bucket) (sPrev sY sNext : D2SiteSig) (hgY : b.gY = 0) (hsY : sY.g = 0) (hxyL : xyOn = true → 1 ≤ b.L0 ∧ 1 ≤ b.L1) :
    oBetween secTag xyOn b false sPrev sY b.L0 = oBetween secTag xyOn b true sY sNext 0 := by
  unfold oBetween
  cases hxy : xyOn
  · simp [hsY]
  · have hL := hxyL hxy; have h0 : (b.L0 == 0) = false := beq_false_of_ne (by omega); have h1 : (0 == b.L1) = false := beq_false_of_ne (by omega); simp [hgY, h0, h1]

/-! ### Dual Weight Table, Rational `Eq. (7)-(8)` Shifts & Symbolic Face/Boundary Compilation -/

/-- Pure integer dual-weight table for one bucket of a schema-`302` bundle
(scaled by `cert.den > 0`), with nonnegative Delaunay multipliers `ilamInt ≥ 0`. -/
structure D2DualTable where
  LInt : Int
  pInt : D2VertLabel → Int
  lxInt : D2EdgeLabel → Int
  leInt : D2EdgeLabel → Int
  f1Int : D2OuterLabel → Int
  f2Int : D2OuterLabel → Int
  ilxInt : D2IeLabel → Int
  ileInt : D2IeLabel → Int
  ilamInt : D2IeLabel → Int
  ilam_nonneg : ∀ e, 0 ≤ ilamInt e

/-- Exact rational radial lower-band constant `M_0 = Q_0 - 1` at `N = 30`. -/
def M0Q : ℚ := (1000000000 - 218039432 : ℚ) / 218039432

theorem M0Q_cast : ((M0Q : ℚ) : ℝ) = M0 := by
  unfold M0Q M0; rw [Q0_eq_u30_frac]; norm_num

/-- Active `gam` midpoint-cut entries belonging to bucket index `bi`. -/
def activeGamEntries (cert : D2BundleCert) (bi : Nat) : List D2GamEntry := cert.gamEntries.toList.filter fun g => g.bktIdx == bi

/-- First `D2Eq8Row` in `cert.eq8Rows` matching arc step count `k`. -/
def lookupEq8Row (cert : D2BundleCert) (k : Nat) : Option D2Eq8Row := cert.eq8Rows.toList.find? fun r => r.k == k

/-- Rational `gam` multiplier `g.gInt / cert.den`. -/
def gamFracQ (cert : D2BundleCert) (g : D2GamEntry) : ℚ := (g.gInt : ℚ) / (cert.den : ℚ)

/-- Rational `Eq. (8)` coefficients `(A_k, B0_k, c_k)` for a `D2GamEntry` (default `0` if absent). -/
def gamEq8CoeffsQ (cert : D2BundleCert) (g : D2GamEntry) : ℚ × ℚ × ℚ :=
  match lookupEq8Row cert g.k with
  | none => (0, 0, 0)
  | some row =>
      ((row.aNum : ℚ) / (cert.eqDen : ℚ), (row.b0Num : ℚ) / (cert.eqDen : ℚ), (row.cNum : ℚ) / (cert.eqDen : ℚ))

/-- Sum of `gam` `lx`-shifts on `SDD_X` (`isY = false`) or `SDD_Y` (`isY = true`):
returns `(shift_opp_port, shift_opp_d0_or_d1, shift_opp_d1_or_d0)`. -/
def gamSddShiftsQ (cert : D2BundleCert) (bi : Nat) (isY : Bool) : ℚ × ℚ × ℚ := (activeGamEntries cert bi).foldl (fun (acc : ℚ × ℚ × ℚ) g =>
      let gam := gamFracQ cert g; let w : ℚ := if isY then (g.wc100 : ℚ) / 100 else (g.wb100 : ℚ) / 100
      (acc.1 + (-1 / w) * gam, acc.2.1 + (2 / w) * gam, acc.2.2 + (2 / w) * gam))
    (0, 0, 0)

/-- Sum of `gam` `lx`-shifts `(gl_c1, gl_c2)` on the `a_i`-th `SOO` face of port `X` / `Y`
(`gPort > 0`). -/
def gamSoPortShiftsQ (cert : D2BundleCert) (bi : Nat) (isY : Bool) (gPort a_i : Nat) : ℚ × ℚ := (activeGamEntries cert bi).foldl (fun (acc : ℚ × ℚ) g =>
      let gam := gamFracQ cert g; let uHere := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100; let cw := (4 / w) * gam
      if uHere < gPort && a_i == uHere then (acc.1, acc.2 + cw)
      else if uHere == gPort && a_i + 1 == gPort then (acc.1 + cw, acc.2)
      else acc)
    (0, 0)

/-- Sum of `gam` `lx`-shifts on the first (`isY = false`, `gX = 0`) or last (`isY = true`, `gY = 0`)
`SSO` face of sector `0`. -/
def gamSoZeroPortShiftQ (cert : D2BundleCert) (bi : Nat) (isY : Bool) : ℚ := (activeGamEntries cert bi).foldl (fun (acc : ℚ) g =>
      let gam := gamFracQ cert g; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
      acc + (4 / w) * gam)
    0

/-- Sector-wide `L`-shift `-4 M_0^2 A_k gam` applied to every boundary edge of sector `sj`. -/
def gamSectorLShiftQ (cert : D2BundleCert) (bi : Nat) (sj : Bool) : ℚ := (activeGamEntries cert bi).foldl (fun (acc : ℚ) g =>
      let sideMatch := if sj then g.side == 1 else g.side == 0
      if sideMatch then
        let ak := (gamEq8CoeffsQ cert g).1
        acc + (-4 * M0Q ^ 2 * ak) * gamFracQ cert g
      else acc)
    0

/-- Port `a_i`-th boundary edge `L`-shift `-4 M_0^2 A_k gam`. -/
def gamPortArcLShiftQ (cert : D2BundleCert) (bi : Nat) (isY : Bool) (a_i : Nat) : ℚ := (activeGamEntries cert bi).foldl (fun (acc : ℚ) g =>
      let inArc : Bool :=
        if !isY then
          if g.side == 0 then decide (g.uX ≤ a_i) else decide (a_i < g.uX)
        else
          if g.side == 0 then decide (a_i < g.uY) else decide (g.uY ≤ a_i)
      if inArc then
        let ak := (gamEq8CoeffsQ cert g).1
        acc + (-4 * M0Q ^ 2 * ak) * gamFracQ cert g
      else acc)
    0

/-- Radial shift `-4 M_0 c_k gam` attached to the first boundary edge of sector `0` (when
`gX = 0, L0 ≥ 1`) or sector `1` (when `gY = 0, L1 ≥ 1`). -/
def gamFirstSectorRadShiftQ (cert : D2BundleCert) (bi : Nat) : ℚ := (activeGamEntries cert bi).foldl (fun (acc : ℚ) g =>
      let ck := (gamEq8CoeffsQ cert g).2.2
      acc + (-4 * M0Q * ck) * gamFracQ cert g)
    0

/-- Radial shifts `(gf1i, gf1j)` on the `a_i`-th boundary edge of port `X` (`isY = false`)
or `Y` (`isY = true`). -/
def gamPortRadShiftsQ (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (isY : Bool) (gPort a_i : Nat) : ℚ × ℚ :=
  (activeGamEntries cert bi).foldl (fun (acc : ℚ × ℚ) g =>
      let gam := gamFracQ cert g; let ck := (gamEq8CoeffsQ cert g).2.2; let uHere := if isY then g.uY else g.uX; let term := 4 * M0Q * ck * gam
      let acc1 :=
        if uHere < gPort && a_i == uHere then (acc.1 - term, acc.2)
        else if uHere == gPort && a_i + 1 == gPort then (acc.1, acc.2 + term)
        else acc
      let acc2 :=
        if b.gX == 0 && b.L0 == 0 && isY && a_i == 0 then (acc1.1 - term, acc1.2)
        else acc1
      if b.gY == 0 && b.L1 == 0 && !isY && a_i == 0 then (acc2.1 - term, acc2.2)
      else acc2)
    (0, 0)

/-- Bucket-level constant `Eq. (7)-(8)` shift `∑ gam * (8 M_0^2 c_k - 4 M_0^2 B0_k)`
absorbed into `bktDP.baseB0Raw / S`. -/
def gamBaseConstQ (cert : D2BundleCert) (bi : Nat) : ℚ := (activeGamEntries cert bi).foldl (fun (acc : ℚ) g =>
      let (_, b0k, ck) := gamEq8CoeffsQ cert g
      acc + (8 * M0Q ^ 2 * ck - 4 * M0Q ^ 2 * b0k) * gamFracQ cert g)
    0

/-- One symbolic corner `(vert, ek, ekSgn, ie, ieSgn, gamLx)` of a schema-`302` face. -/
structure D2SymCorner where
  vert : D2VertLabel
  ek : Option D2EdgeLabel
  ekSgn : Int
  ie : Option D2IeLabel
  ieSgn : Int
  gamLx : ℚ
  deriving DecidableEq, Repr

/-- Symbolic 3-corner face in positive CCW order `(c0, c1, c2)`. -/
structure D2SymFace where
  c0 : D2SymCorner
  c1 : D2SymCorner
  c2 : D2SymCorner
  deriving DecidableEq, Repr

/-- Symbolic outer boundary arc (`isCut = false` for ordinary `C_ij`, `true` for `D_cut`). -/
structure D2SymBnd where
  ou : D2OuterLabel
  ov : D2OuterLabel
  ek : D2EdgeLabel
  lShift : ℚ
  f1iShift : ℚ
  f1jShift : ℚ
  isCut : Bool
  deriving DecidableEq, Repr

/-- Compile one symbolic corner into `(p, lx, le)` over rational denominator `den`. -/
def D2SymCorner.evalCoeffs (den : Int) (T : D2DualTable) (c : D2SymCorner) : ℚ × ℚ × ℚ :=
  let pBase : ℚ := (T.pInt c.vert : ℚ) / (den : ℚ)
  let pVal : ℚ := match c.ie with
    | none => pBase
    | some e => pBase - (T.ilamInt e : ℚ) / (den : ℚ)
  let lxE : ℚ := match c.ek with
    | none => 0
    | some k => (c.ekSgn * T.lxInt k : ℚ) / (den : ℚ)
  let leE : ℚ := match c.ek with
    | none => 0
    | some k => (c.ekSgn * T.leInt k : ℚ) / (den : ℚ)
  let lxI : ℚ := match c.ie with
    | none => 0
    | some e => (c.ieSgn * T.ilxInt e : ℚ) / (den : ℚ)
  let leI : ℚ := match c.ie with
    | none => 0
    | some e => (c.ieSgn * T.ileInt e : ℚ) / (den : ℚ)
  (pVal, lxE + lxI + c.gamLx, leE + leI)

/-- Compile a symbolic 3-corner face `sf` into its exact rational `FaceSpec`. -/
def D2SymFace.toFaceSpec (den : Int) (T : D2DualTable) (sf : D2SymFace) : FaceSpec :=
  let (p0, l0, m0) := sf.c0.evalCoeffs den T; let (p1, l1, m1) := sf.c1.evalCoeffs den T; let (p2, l2, m2) := sf.c2.evalCoeffs den T
  ⟨p0, p1, p2, l0, l1, l2, m0, m1, m2, false⟩

/-- Compile a symbolic boundary arc `sb` into its exact rational `BoundarySpec`
at scale `U_30 = 218039432 / 10^9` (`W.wL = W.wR = 0`). -/
def D2SymBnd.toBndSpec (den : Int) (T : D2DualTable) (sb : D2SymBnd) : BoundarySpec where
  qNum := 1000000000
  qDen := 218039432
  L := (T.LInt : ℚ) / (den : ℚ) + sb.lShift
  pi := (T.pInt (.outer sb.ou) : ℚ) / (den : ℚ)
  pj := (T.pInt (.outer sb.ov) : ℚ) / (den : ℚ)
  lx := (T.lxInt sb.ek : ℚ) / (den : ℚ)
  le := (T.leInt sb.ek : ℚ) / (den : ℚ)
  p1i := (T.f1Int sb.ou : ℚ) / (den : ℚ) + sb.f1iShift
  p1j := (T.f1Int sb.ov : ℚ) / (den : ℚ) + sb.f1jShift
  p2i := (T.f2Int sb.ou : ℚ) / (den : ℚ)
  p2j := (T.f2Int sb.ov : ℚ) / (den : ℚ)
  wi := 0
  wj := 0
  enforceLo := !sb.isCut
  cutMult := if sb.isCut then 2 else 0
  lMaxSq := 4

/-- Two `FaceSpec`s agree up to one of the 6 vertex-corner permutations (allowing
canonical gauge sorting of `(p_k, l_k, m_k)` in certificate tables). -/
def FaceSpecPermEquiv (sp1 sp2 : FaceSpec) : Prop :=
  let a0 := (sp1.p0, sp1.l0, sp1.m0); let a1 := (sp1.p1, sp1.l1, sp1.m1); let a2 := (sp1.p2, sp1.l2, sp1.m2); let b0 := (sp2.p0, sp2.l0, sp2.m0); let b1 := (sp2.p1, sp2.l1, sp2.m1); let b2 := (sp2.p2, sp2.l2, sp2.m2)
  (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) ∨
  (a0 = b0 ∧ a1 = b2 ∧ a2 = b1) ∨
  (a0 = b1 ∧ a1 = b0 ∧ a2 = b2) ∨
  (a0 = b1 ∧ a1 = b2 ∧ a2 = b0) ∨
  (a0 = b2 ∧ a1 = b0 ∧ a2 = b1) ∨
  (a0 = b2 ∧ a1 = b1 ∧ a2 = b0)

/-- Exact agreement of all rational dual-weight fields of two `BoundarySpec`s. -/
def BndSpecWeightsEq (sp1 sp2 : BoundarySpec) : Prop := sp1.L = sp2.L ∧ sp1.pi = sp2.pi ∧ sp1.pj = sp2.pj ∧ sp1.lx = sp2.lx ∧ sp1.le = sp2.le ∧ sp1.p1i = sp2.p1i ∧ sp1.p1j = sp2.p1j ∧ sp1.p2i = sp2.p2i ∧ sp1.p2j = sp2.p2j ∧ sp1.wi = sp2.wi ∧ sp1.wj = sp2.wj

/-- **All-6-Permutations `K2FaceCert` Transfer**:
if `sp1` is certified by `K2FaceCert sp1 boundRaw` and `FaceSpecPermEquiv sp1 sp2`,
then `physicalTriangleWeight sp2` at `(v0, v1, v2)` is bounded by `boundRaw / S`. -/
theorem K2FaceCert.physicalTriangleWeight_le_of_permEquiv {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) {sp1 sp2 : FaceSpec} {boundRaw : Int} (c : K2FaceCert sp1 boundRaw) (hperm : FaceSpecPermEquiv sp1 sp2) (f : D.Face) {v0 v1 v2 : Fin D.m} (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2) (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val) :
    physicalTriangleWeight sp2 (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  let p0 := scaledCenter D v0; let p1 := scaledCenter D v1; let p2 := scaledCenter D v2
  have hor_rot1 : orient p1 p2 p0 = orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  have hor_rot2 : orient p2 p0 p1 = orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  have hor_sw12 : orient p0 p2 p1 = -orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  have hor_sw01 : orient p1 p0 p2 = -orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  have hor_sw02 : orient p2 p1 p0 = -orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  rcases hperm with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rcases Prod.mk.inj h0 with ⟨hp0, hlm0⟩; rcases Prod.mk.inj hlm0 with ⟨hl0, hm0⟩
    rcases Prod.mk.inj h1 with ⟨hp1, hlm1⟩; rcases Prod.mk.inj hlm1 with ⟨hl1, hm1⟩
    rcases Prod.mk.inj h2 with ⟨hp2, hlm2⟩; rcases Prod.mk.inj hlm2 with ⟨hl2, hm2⟩
    have heq : physicalTriangleWeight sp2 p0 p1 p2 = physicalTriangleWeight sp1 p0 p1 p2 := by unfold physicalTriangleWeight; rw [hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2]
    rw [heq]; exact c.physicalTriangleWeight_le D hU f h01 h12 h02 hv0 hv1 hv2
  · rcases Prod.mk.inj h0 with ⟨hp0, hlm0⟩; rcases Prod.mk.inj hlm0 with ⟨hl0, hm0⟩
    rcases Prod.mk.inj h1 with ⟨hp1, hlm1⟩; rcases Prod.mk.inj hlm1 with ⟨hl1, hm1⟩
    rcases Prod.mk.inj h2 with ⟨hp2, hlm2⟩; rcases Prod.mk.inj hlm2 with ⟨hl2, hm2⟩
    have heq : physicalTriangleWeight sp2 p0 p1 p2 = physicalTriangleWeight sp1 p0 p2 p1 := by
      unfold physicalTriangleWeight; rw [hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2, hor_sw12, abs_neg, angle_symm (vsub p2 p0) (vsub p1 p0), angle_symm (vsub p1 p2) (vsub p0 p2), angle_symm (vsub p0 p1) (vsub p2 p1), sqDist_swap p2 p1, sqDist_swap p1 p0, sqDist_swap p0 p2, length_vsub_swap p1 p2, length_vsub_swap p0 p1, length_vsub_swap p2 p0]; ring
    rw [heq]; exact c.physicalTriangleWeight_le D hU f h02 h12.symm h01 hv0 hv2 hv1
  · rcases Prod.mk.inj h0 with ⟨hp0, hlm0⟩; rcases Prod.mk.inj hlm0 with ⟨hl0, hm0⟩
    rcases Prod.mk.inj h1 with ⟨hp1, hlm1⟩; rcases Prod.mk.inj hlm1 with ⟨hl1, hm1⟩
    rcases Prod.mk.inj h2 with ⟨hp2, hlm2⟩; rcases Prod.mk.inj hlm2 with ⟨hl2, hm2⟩
    have heq : physicalTriangleWeight sp2 p0 p1 p2 = physicalTriangleWeight sp1 p1 p0 p2 := by
      unfold physicalTriangleWeight; rw [hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2, hor_sw01, abs_neg, angle_symm (vsub p0 p1) (vsub p2 p1), angle_symm (vsub p2 p0) (vsub p1 p0), angle_symm (vsub p1 p2) (vsub p0 p2), sqDist_swap p0 p2, sqDist_swap p2 p1, sqDist_swap p1 p0, length_vsub_swap p2 p0, length_vsub_swap p1 p2, length_vsub_swap p0 p1]; ring
    rw [heq]; exact c.physicalTriangleWeight_le D hU f h01.symm h02 h12 hv1 hv0 hv2
  · rcases Prod.mk.inj h0 with ⟨hp0, hlm0⟩; rcases Prod.mk.inj hlm0 with ⟨hl0, hm0⟩
    rcases Prod.mk.inj h1 with ⟨hp1, hlm1⟩; rcases Prod.mk.inj hlm1 with ⟨hl1, hm1⟩
    rcases Prod.mk.inj h2 with ⟨hp2, hlm2⟩; rcases Prod.mk.inj hlm2 with ⟨hl2, hm2⟩
    have heq : physicalTriangleWeight sp2 p0 p1 p2 = physicalTriangleWeight sp1 p1 p2 p0 := by
      unfold physicalTriangleWeight; rw [hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2, hor_rot1]; ring
    rw [heq]; exact c.physicalTriangleWeight_le D hU f h12 h02.symm h01.symm hv1 hv2 hv0
  · rcases Prod.mk.inj h0 with ⟨hp0, hlm0⟩; rcases Prod.mk.inj hlm0 with ⟨hl0, hm0⟩
    rcases Prod.mk.inj h1 with ⟨hp1, hlm1⟩; rcases Prod.mk.inj hlm1 with ⟨hl1, hm1⟩
    rcases Prod.mk.inj h2 with ⟨hp2, hlm2⟩; rcases Prod.mk.inj hlm2 with ⟨hl2, hm2⟩
    have heq : physicalTriangleWeight sp2 p0 p1 p2 = physicalTriangleWeight sp1 p2 p0 p1 := by
      unfold physicalTriangleWeight; rw [hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2, hor_rot2]; ring
    rw [heq]; exact c.physicalTriangleWeight_le D hU f h02.symm h01 h12.symm hv2 hv0 hv1
  · rcases Prod.mk.inj h0 with ⟨hp0, hlm0⟩; rcases Prod.mk.inj hlm0 with ⟨hl0, hm0⟩
    rcases Prod.mk.inj h1 with ⟨hp1, hlm1⟩; rcases Prod.mk.inj hlm1 with ⟨hl1, hm1⟩
    rcases Prod.mk.inj h2 with ⟨hp2, hlm2⟩; rcases Prod.mk.inj hlm2 with ⟨hl2, hm2⟩
    have heq : physicalTriangleWeight sp2 p0 p1 p2 = physicalTriangleWeight sp1 p2 p1 p0 := by
      unfold physicalTriangleWeight; rw [hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2, hor_sw02, abs_neg, angle_symm (vsub p1 p2) (vsub p0 p2), angle_symm (vsub p0 p1) (vsub p2 p1), angle_symm (vsub p2 p0) (vsub p1 p0), sqDist_swap p1 p0, sqDist_swap p0 p2, sqDist_swap p2 p1, length_vsub_swap p0 p1, length_vsub_swap p2 p0, length_vsub_swap p1 p2]; ring
    rw [heq]; exact c.physicalTriangleWeight_le D hU f h12.symm h01.symm h02.symm hv2 hv1 hv0

theorem boundaryEdgeWeight_eq_of_weightsEq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {sp1 sp2 : BoundarySpec} (hw : BndSpecWeightsEq sp1 sp2) (k1 k2 : Fin D.B) :
    boundaryEdgeWeight sp2 D k1 k2 = boundaryEdgeWeight sp1 D k1 k2 := by
  obtain ⟨hL, hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, hwi, hwj⟩ := hw; unfold boundaryEdgeWeight DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.physicalBoundaryWeight; rw [hL, hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, hwi, hwj]

/-! ### Canonical `k302` Sector DAG States, Step Generator & Port-Fan Generator -/

/-- Intermediate sector DAG state at step `t` (`1 ≤ t < aj`). -/
structure D2StepState where
  t : Nat
  lCur : Nat
  eCur : Nat
  gCur : Nat
  prevO : D2OuterLabel
  prevG : Nat
  firstOut : D2OutOpt
  h3Cur : Bool
  deriving DecidableEq, Repr

/-- Terminal sector DAG state after step `aj - 1`. -/
structure D2EndState where
  lastOut : D2OutOpt
  firstOut : D2OutOpt
  eCur : Nat
  h3Cur : Bool
  deriving DecidableEq, Repr

/-- Symbolic node inside one sector DAG (`root`, intermediate layer `t`, or `endNode`). -/
inductive D2DagNode where
  | root
  | mid (st : D2StepState)
  | endNode (st : D2EndState)
  deriving DecidableEq, Repr

/-- Layer index of a `D2DagNode` inside a sector of length `aj`. -/
def D2DagNode.layer (aj : Nat) : D2DagNode → Nat
  | .root => 0
  | .mid st => st.t
  | .endNode _ => aj

/-- Pure combinatorial choice for one sector step (`C2`, `C4(gT)`, or `C6(diag, gA, gB)`). -/
inductive D2StepChoice where
  | c2
  | c4 (gT : Nat)
  | c6 (diag : Bool) (gA gB : Nat)
  deriving DecidableEq, Repr

def D2StepChoice.toBlockKind : D2StepChoice → D2BlockKind
  | .c2 => .c2
  | .c4 _ => .c4
  | .c6 diag _ _ => .c6 diag

def D2StepChoice.earDelta : D2StepChoice → Nat
  | .c2 => 0
  | .c4 _ => 1
  | .c6 _ _ _ => 2

def D2StepChoice.tipFanSum : D2StepChoice → Nat
  | .c2 => 0
  | .c4 gT => gT
  | .c6 _ gA gB => gA + gB

/-- Symbolic outer-fan specification `(symFaces, symBnds, symCutOpts)` for one shell
vertex `sig` between left owner `oL` and right owner `oR`. -/
structure D2SymFanSpec where
  faces : List D2SymFace
  bnds : List D2SymBnd
  cutOpts : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)
  deriving DecidableEq, Repr

/-- Deterministic schema-`302` `SOO` outer-fan builder (`build_soo_cost`). -/
def buildD2SooFan (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat)
    (gLConst : ℚ) (endRole : Option Bool) (firstRad : Bool) : D2SymFanSpec :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let keepO3Gb := hasKeepO3Gb cert.flags; let sv := svOf secTag xyOn sig; let g := sig.g
  if g == 0 then ⟨[], [], []⟩
  else
    let mkItem (a_i : Nat) :
        D2SymFace × D2SymBnd × Option (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd) :=
      let oa := if a_i == 0 then oL
                else o3Label secTag keepO3Gb g (a_i - 1) sig.isTip gbp gbn sig.sjt sig.pt
      let ob := if a_i + 1 == g then oR
                else o3Label secTag keepO3Gb g a_i sig.isTip gbp gbn sig.sjt sig.pt
      let eka := soKey sv oa (if a_i == 0 then .soL else .soIn) g; let ekb := soKey sv ob (if a_i + 1 == g then .soR else .soIn) g
      let (gl1, gl2) := match endRole with
        | none => (0, 0)
        | some isY => gamSoPortShiftsQ cert bi isY g a_i
      let ordF : D2SymFace := ⟨⟨sv, some (.oo oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩
      let (gLb, gf1i, gf1j) := match endRole with
        | none =>
            (gLConst, if a_i == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
        | some isY =>
            let (ri, rj) := gamPortRadShiftsQ cert bi b isY g a_i
            (gamPortArcLShiftQ cert bi isY a_i, ri, rj)
      let ordB : D2SymBnd := ⟨oa, ob, .oo oa ob, gLb, gf1i, gf1j, false⟩
      let optCut :=
        if cert.e1Flag then
          let cutF : D2SymFace := ⟨⟨sv, some (.ooCut oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩; let cutB : D2SymBnd := ⟨oa, ob, .ooCut oa ob, gLb, gf1i, gf1j, true⟩
          some (ordF, ordB, cutF, cutB)
        else none
      (ordF, ordB, optCut)
    let items := (List.range g).map mkItem
    ⟨items.map (fun x => x.1), items.map (fun x => x.2.1), items.filterMap (fun x => x.2.2)⟩

/-- Deterministic port `X` (`isY = false`) or port `Y` (`isY = true`) outer-fan builder. -/
def buildD2PortFanSpec (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (isY : Bool) (op on : D2OutOpt) : D2SymFanSpec :=
  let xyOn := d2XyOn cert.flags b; let gPort := if isY then b.gY else b.gX; let sPort : D2SiteSig := ⟨if xyOn then (if isY then 12 else 11) else 1, gPort, false, 0, 0⟩; let oL := portFanOL xyOn isY gPort op; let oR := portFanOR xyOn isY gPort on
  buildD2SooFan cert bi b sPort oL oR (max 1 op.gCap) (max 1 on.gCap) 0 (some isY) false

/-- Deterministic base `SDD_X` and `SDD_Y` symbolic faces for bucket `b`. -/
def buildD2BaseSddFaces (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) : List D2SymFace :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sX : D2SiteSig := ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩; let sY : D2SiteSig := ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩; let svX := svOf secTag xyOn sX; let svY := svOf secTag xyOn sY; let d0 : D2VertLabel := .deep (b.a0 + 2); let d1 : D2VertLabel := .deep (b.a1 + 2); let (gx0, gx1, gx2) := gamSddShiftsQ cert bi false
  let (gy0, gy1, gy2) := gamSddShiftsQ cert bi true; let fSddX : D2SymFace := ⟨⟨svX, none, 0, none, 0, gx0⟩, ⟨d0, some (.sd .sdL (b.a1 + 2)), -1, none, 0, gx1⟩, ⟨d1, some (.sd .sdR (b.a0 + 2)), 1, none, 0, gx2⟩⟩; let fSddY : D2SymFace := ⟨⟨svY, none, 0, none, 0, gy0⟩, ⟨d1, some (.sd .sdL (b.a0 + 2)), -1, none, 0, gy1⟩, ⟨d0, some (.sd .sdR (b.a1 + 2)), 1, none, 0, gy2⟩⟩
  [fSddX, fSddY]

/-- Deterministic base `π`-angle numerator `-2 * (p(svX) + p(svY) + p(d0) + p(d1) + L)`. -/
def buildD2BasePiAngleNum (cert : D2BundleCert) (b : D2Bucket) (T : D2DualTable) : Int :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let svX := svOf secTag xyOn ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩; let svY := svOf secTag xyOn ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩; let d0 : D2VertLabel := .deep (b.a0 + 2); let d1 : D2VertLabel := .deep (b.a1 + 2)
  (-2 : Int) * (T.pInt svX + T.pInt svY + T.pInt d0 + T.pInt d1 + T.LInt)

/-- Complete symbolic output of one schema-`302` sector transition. -/
structure D2SymStepSpec where
  dst : D2DagNode
  blockKind : D2BlockKind
  faces : List D2SymFace
  bnds : List D2SymBnd
  cutOpts : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)
  ieKeys : List D2IeLabel
  paidVerts : List D2VertLabel
  deriving DecidableEq, Repr

/-- Exact integer `π`-angle numerator `∑ ilam(ie) - 2 ∑ p(sv)` of one transition. -/
def D2SymStepSpec.piAngleNum (T : D2DualTable) (st : D2SymStepSpec) : Int := (st.ieKeys.map T.ilamInt).sum - 2 * (st.paidVerts.map T.pInt).sum

/-- Exact deterministic schema-`302` sector transition builder (matching `get_c2`,
`get_c4`, `get_c6`, and `t > 0` `s_cur` `SOO` attachment). -/
def buildD2StepSpec (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool)
    (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice) : D2SymStepSpec :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let tieC6Ie := hasTieC6Ie cert.flags; let hasH3 := decide (3 ≤ cert.gMinMax); let aj := if sj then b.a1 else b.a0; let Lj := if sj then b.L1 else b.L0; let degD := aj + 2; let tau : D2VertLabel := .deep degD; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
  let sStart : D2SiteSig :=
    if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
  let sEnd : D2SiteSig :=
    if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  let (t, lCur, eCur, sCur, prevO, prevG, firstOut, h3Cur) :
      Nat × Nat × Nat × D2SiteSig × D2OuterLabel × Nat × D2OutOpt × Bool :=
    match src with
    | .root => (0, 0, 0, sStart, D2OuterLabel.o5 0, 0, ⟨0, false⟩, false)
    | .mid st =>
        (st.t, st.lCur, st.eCur, ⟨0, st.gCur, false, sjt, 0⟩, st.prevO, st.prevG, st.firstOut, st.h3Cur)
    | .endNode st =>
        (aj, Lj, st.eCur, sEnd, D2OuterLabel.o5 0, 0, st.firstOut, st.h3Cur)
  let isLast := decide (t + 1 == aj); let sNxt : D2SiteSig := if isLast then sEnd else ⟨0, gNxt, false, sjt, 0⟩; let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt; let ekSd1 : D2EdgeLabel := .sd (if sCur.xb == 0 then .sd0 else .sdR) degD; let ekSd2 : D2EdgeLabel := .sd (if sNxt.xb == 0 then .sd0 else .sdL) degD; let gAddV : Nat := if isLast then 0 else gNxt
  let h3V : Bool := hasH3 && !isLast && decide (cert.gMinMax ≤ gNxt); let lBefore : Nat := lCur - (if 0 < t then sCur.g else 0)
  let needRad : Bool := (!sj && lBefore == 0 && b.gX == 0 && decide (1 ≤ b.L0)) ||
    (sj && lBefore == 0 && b.gY == 0 && decide (1 ≤ b.L1))
  let radSCur : Bool := needRad && decide (0 < t ∧ 0 < sCur.g); let radBlk : Bool := needRad && !decide (0 < t ∧ 0 < sCur.g); let gLc : ℚ := gamSectorLShiftQ cert bi sj; let glSo1 : ℚ := if !sj && t == 0 && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0; let glSo2 : ℚ := if !sj && isLast && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0
  let (de, dl, oBlkL, oBlkR, oRight, oLeft, fb, bb, cb, ieb, svb, h3b) :=
    match ch with
    | .c2 =>
        let oR := oBetween secTag xyOn b sj sCur sNxt lCur; let eid := c2IeKey secTag xyOn sjt sv1 sv2; let fDss : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eid, 1, 0⟩⟩; let fSso : D2SymFace := ⟨⟨sv1, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eid, -1, 0⟩, ⟨sv2, some (soKey sv1 oR .soR sCur.g), 1, none, 0, glSo1⟩⟩
        (0, 0, oR, oR, mkOutOpt sNxt.g sNxt.isTip, mkOutOpt sCur.g sCur.isTip, [fDss, fSso], [], [], [eid], [], false)
    | .c4 gT =>
        let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩; let svT := svOf secTag xyOn sT; let oL := oBetween secTag xyOn b sj sCur sT lCur; let oR := oBetween secTag xyOn b sj sT sNxt (lCur + gT); let eR := c4IeKey secTag xyOn 0 sjt sv1 sv2 svT; let eL := c4IeKey secTag xyOn 1 sjt sv1 sv2 svT; let e2 := c4IeKey secTag xyOn 2 sjt sv1 sv2 svT
        let fDss : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eR, 1, 0⟩⟩; let fSss : D2SymFace := ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩
        let fOL : D2SymFace := ⟨⟨sv1, some (soKey svT oL .soL gT), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some eL, -1, 0⟩, ⟨svT, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩; let fOR : D2SymFace := ⟨⟨svT, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some e2, -1, 0⟩, ⟨sv2, some (soKey svT oR .soR gT), 1, none, 0, 0⟩⟩
        let fanT := buildD2SooFan cert bi b sT oL oR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) gLc none radBlk
        (1, gT, oL, oR, ⟨min gT 2, true⟩, ⟨min gT 2, true⟩, [fDss, fSss, fOL, fOR] ++ fanT.faces, fanT.bnds, fanT.cutOpts, [eR, eL, e2], [svT], hasH3 && decide (cert.gMinMax ≤ gT))
    | .c6 diag gA gB =>
        let ptA : Nat := if secTag then 1 else 0; let ptB : Nat := if secTag then 2 else 0; let sA : D2SiteSig := ⟨0, gA, true, sjt, ptA⟩; let sB : D2SiteSig := ⟨0, gB, true, sjt, ptB⟩; let svA := svOf secTag xyOn sA; let svB := svOf secTag xyOn sB; let oL := oBetween secTag xyOn b sj sCur sA lCur; let oM := oBetween secTag xyOn b sj sA sB (lCur + gA); let oR := oBetween secTag xyOn b sj sB sNxt (lCur + gA + gB)
        let e12 := c6IeKey secTag xyOn tieC6Ie 0 sjt sv1 sv2 svA svB diag; let e1A := c6IeKey secTag xyOn tieC6Ie 1 sjt sv1 sv2 svA svB diag; let eAB := c6IeKey secTag xyOn tieC6Ie 2 sjt sv1 sv2 svA svB diag; let eB2 := c6IeKey secTag xyOn tieC6Ie 3 sjt sv1 sv2 svA svB diag; let eDg := c6IeKey secTag xyOn tieC6Ie 4 sjt sv1 sv2 svA svB diag
        let fDss : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some e12, 1, 0⟩⟩
        let (fS1, fS2) : D2SymFace × D2SymFace :=
          if !diag then (⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩, ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩)
          else (⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩, ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩)
        let fOL : D2SymFace := ⟨⟨sv1, some (soKey svA oL .soL gA), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some e1A, -1, 0⟩, ⟨svA, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩; let fOM : D2SymFace := ⟨⟨svA, some (soKey svB oM .soL gB), -1, none, 0, 0⟩, ⟨.outer oM, none, 0, some eAB, -1, 0⟩, ⟨svB, some (soKey svA oM .soR gA), 1, none, 0, 0⟩⟩
        let fOR : D2SymFace := ⟨⟨svB, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eB2, -1, 0⟩, ⟨sv2, some (soKey svB oR .soR gB), 1, none, 0, 0⟩⟩; let radA := radBlk && decide (1 ≤ gA); let radB := radBlk && gA == 0 && decide (1 ≤ gB); let fanA := buildD2SooFan cert bi b sA oL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) gLc none radA
        let fanB := buildD2SooFan cert bi b sB oM oR (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) gLc none radB
        (2, gA + gB, oL, oR, mkOutOpt gA true, mkOutOpt gB true, [fDss, fS1, fS2, fOL, fOM, fOR] ++ fanA.faces ++ fanB.faces, fanA.bnds ++ fanB.bnds, fanA.cutOpts ++ fanB.cutOpts, [e12, e1A, eAB, eB2, eDg], [svA, svB], hasH3 && decide (cert.gMinMax ≤ gA ∨ cert.gMinMax ≤ gB))
  let lN := lCur + gAddV + dl; let eN := eCur + de
  let h3N := h3Cur || h3V || h3b
  let (facesAll, bndsAll, cutsAll, svsPaid) :=
    if 0 < t then
      let fanC := buildD2SooFan cert bi b sCur prevO oBlkL (max 1 prevG) (max 1 oRight.gCap) gLc none radSCur
      (fb ++ fanC.faces, bb ++ fanC.bnds, cb ++ fanC.cutOpts, svb ++ [sv1])
    else (fb, bb, cb, svb)
  let fo := if t == 0 then oRight else firstOut
  let dst : D2DagNode :=
    if isLast then .endNode ⟨oLeft, fo, eN, h3N⟩
    else .mid ⟨t + 1, lN, eN, gNxt, oBlkR, oLeft.gCap, fo, h3N⟩
  ⟨dst, ch.toBlockKind, facesAll, bndsAll, cutsAll, ieb, svsPaid⟩

/-- Exact schema-`302` (`z_mode = 1`) admissibility predicate for one sector transition. -/
def d2StepAdmissible (cert : D2BundleCert) (b : D2Bucket) (sj : Bool)
    (src : D2DagNode) (gNxt : Nat) (ch : D2StepChoice) : Prop :=
  let aj := if sj then b.a1 else b.a0; let Lj := if sj then b.L1 else b.L0; let eTot := cert.K - b.a0 - b.a1; let sMaxEff : Nat := if cert.allowC6 then 2 else if cert.allowC4 then 1 else 0; let gEnd := if sj then b.gX else b.gY
  match src with
  | .endNode _ => False
  | .root =>
      0 < aj ∧
      (if 1 == aj then gNxt = gEnd else gNxt ≤ cert.gMaxCore) ∧
      (match ch with
       | .c2 => True
       | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip ∧ 1 ≤ eTot
       | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip ∧ 2 ≤ eTot) ∧
      (let lN := (if 1 == aj then 0 else gNxt) + ch.tipFanSum
       let eN := ch.earDelta
       if 1 == aj then lN = Lj
       else lN ≤ Lj ∧ Lj - lN ≤ (aj - 2) * cert.gMaxCore + min (eTot - eN) ((aj - 1) * sMaxEff) * cert.gMaxTip)
  | .mid st =>
      0 < st.t ∧ st.t < aj ∧
      st.gCur ≤ cert.gMaxCore ∧
      (if st.t + 1 == aj then gNxt = gEnd else gNxt ≤ cert.gMaxCore) ∧
      (match ch with
       | .c2 => True
       | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip ∧ st.eCur + 1 ≤ eTot
       | .c6 _ gA gB =>
           cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip ∧ st.eCur + 2 ≤ eTot) ∧
      (let lN := st.lCur + (if st.t + 1 == aj then 0 else gNxt) + ch.tipFanSum
       let eN := st.eCur + ch.earDelta
       if st.t + 1 == aj then lN = Lj
       else lN ≤ Lj ∧ Lj - lN ≤ (aj - 2 - st.t) * cert.gMaxCore + min (eTot - eN) ((aj - 1 - st.t) * sMaxEff) * cert.gMaxTip)

/-- Symbolic faces generated inside bucket `bi` of `cert`. -/
def D2BucketGenFaceMem (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (sf : D2SymFace) : Prop :=
  sf ∈ buildD2BaseSddFaces cert bi b ∨
  (∃ sj src gNxt ch, d2StepAdmissible cert b sj src gNxt ch ∧
    let sp := buildD2StepSpec cert bi b sj src gNxt ch
    sf ∈ sp.faces ∨ ∃ c ∈ sp.cutOpts, sf = c.2.2.1) ∨
  (∃ isY op on, op.gCap ≤ 2 ∧ on.gCap ≤ 2 ∧
    let fan := buildD2PortFanSpec cert bi b isY op on
    sf ∈ fan.faces ∨ ∃ c ∈ fan.cutOpts, sf = c.2.2.1)

/-- Symbolic ordinary boundaries generated inside bucket `bi` of `cert`. -/
def D2BucketGenOrdBndMem (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (sb : D2SymBnd) : Prop :=
  (∃ sj src gNxt ch, d2StepAdmissible cert b sj src gNxt ch ∧ sb ∈ (buildD2StepSpec cert bi b sj src gNxt ch).bnds) ∨
  (∃ isY op on, op.gCap ≤ 2 ∧ on.gCap ≤ 2 ∧ sb ∈ (buildD2PortFanSpec cert bi b isY op on).bnds)

/-- Symbolic cut-chord boundaries generated inside bucket `bi` of `cert`. -/
def D2BucketGenCutBndMem (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (sb : D2SymBnd) : Prop :=
  (∃ sj src gNxt ch, d2StepAdmissible cert b sj src gNxt ch ∧ ∃ c ∈ (buildD2StepSpec cert bi b sj src gNxt ch).cutOpts, sb = c.2.2.2) ∨
  (∃ isY op on, op.gCap ≤ 2 ∧ on.gCap ≤ 2 ∧ ∃ c ∈ (buildD2PortFanSpec cert bi b isY op on).cutOpts, sb = c.2.2.2)

/-- Pure deterministic `k302` transition-generator completeness specification for ONE
bucket DP record `bktDP` inside `cert: D2BundleCert` (zero dependence on `D` or `O`). -/
structure D2BucketGeneratorComplete (cert : D2BundleCert) (bi : Nat) (bktDP : D2BucketDP) where
  T : D2DualTable
  nodeId0 : D2DagNode → Nat
  nodeId1 : D2DagNode → Nat
  fanXId : D2OutOpt → D2OutOpt → Nat
  fanYId : D2OutOpt → D2OutOpt → Nat
  faceSlot : D2SymFace → Nat
  bndOrdSlot : D2SymBnd → Nat
  bndCutSlot : D2SymBnd → Nat
  sec0Idx : D2DagNode → Nat → D2StepChoice → Nat
  sec1Idx : D2DagNode → Nat → D2StepChoice → Nat
  eTot_eq : bktDP.eTot = cert.K - bktDP.bucket.a0 - bktDP.bucket.a1
  portGe3_eq : bktDP.portGe3 =
    decide (cert.gMinMax ≤ bktDP.bucket.gX ∨ cert.gMinMax ≤ bktDP.bucket.gY)
  root0_zero : nodeId0 .root = 0
  root1_zero : nodeId1 .root = 0
  end0_node : ∀ st : D2EndState, st.eCur ≤ bktDP.eTot →
    (bktDP.sec0Nodes.getD (nodeId0 (.endNode st)) ⟨0, false, #[]⟩).eCur = st.eCur ∧
    (bktDP.sec0Nodes.getD (nodeId0 (.endNode st)) ⟨0, false, #[]⟩).hasH3 = st.h3Cur
  end1_node : ∀ st : D2EndState, st.eCur ≤ bktDP.eTot →
    (bktDP.sec1Nodes.getD (nodeId1 (.endNode st)) ⟨0, false, #[]⟩).eCur = st.eCur ∧
    (bktDP.sec1Nodes.getD (nodeId1 (.endNode st)) ⟨0, false, #[]⟩).hasH3 = st.h3Cur
  base_faces : bktDP.baseFaceIdxs.toList =
    (buildD2BaseSddFaces cert bi bktDP.bucket).map faceSlot
  base_pi : bktDP.basePiAngleNum = buildD2BasePiAngleNum cert bktDP.bucket T
  base_b0 : ((gamBaseConstQ cert bi : ℚ) : ℝ) ≤ (bktDP.baseB0Raw : ℝ) / (S : ℝ)
  sec0_trans_complete : ∀ src gNxt ch,
    d2StepAdmissible cert bktDP.bucket false src gNxt ch →
    let idx := sec0Idx src gNxt ch; let sp := buildD2StepSpec cert bi bktDP.bucket false src gNxt ch
    ∃ hlt : idx < bktDP.sec0Trans.size,
      let tr := bktDP.sec0Trans[idx]'hlt
      tr.src = nodeId0 src ∧
      tr.dst = nodeId0 sp.dst ∧
      tr.blockKind = sp.blockKind ∧
      tr.faceIdxs.toList = sp.faces.map faceSlot ∧
      tr.bndIdxs.toList = sp.bnds.map bndOrdSlot ∧
      tr.cutOpts.toList = sp.cutOpts.map
        (fun c => ⟨faceSlot c.1, bndOrdSlot c.2.1, faceSlot c.2.2.1, bndCutSlot c.2.2.2⟩) ∧
      tr.piAngleNum = sp.piAngleNum T
  sec0_idx_layer_mono : ∀ src1 g1 ch1 src2 g2 ch2,
    d2StepAdmissible cert bktDP.bucket false src1 g1 ch1 →
    d2StepAdmissible cert bktDP.bucket false src2 g2 ch2 →
    src1.layer bktDP.bucket.a0 < src2.layer bktDP.bucket.a0 →
    sec0Idx src1 g1 ch1 < sec0Idx src2 g2 ch2
  sec1_trans_complete : ∀ src gNxt ch,
    d2StepAdmissible cert bktDP.bucket true src gNxt ch →
    let idx := sec1Idx src gNxt ch; let sp := buildD2StepSpec cert bi bktDP.bucket true src gNxt ch
    ∃ hlt : idx < bktDP.sec1Trans.size,
      let tr := bktDP.sec1Trans[idx]'hlt
      tr.src = nodeId1 src ∧
      tr.dst = nodeId1 sp.dst ∧
      tr.blockKind = sp.blockKind ∧
      tr.faceIdxs.toList = sp.faces.map faceSlot ∧
      tr.bndIdxs.toList = sp.bnds.map bndOrdSlot ∧
      tr.cutOpts.toList = sp.cutOpts.map
        (fun c => ⟨faceSlot c.1, bndOrdSlot c.2.1, faceSlot c.2.2.1, bndCutSlot c.2.2.2⟩) ∧
      tr.piAngleNum = sp.piAngleNum T
  sec1_idx_layer_mono : ∀ src1 g1 ch1 src2 g2 ch2,
    d2StepAdmissible cert bktDP.bucket true src1 g1 ch1 →
    d2StepAdmissible cert bktDP.bucket true src2 g2 ch2 →
    src1.layer bktDP.bucket.a1 < src2.layer bktDP.bucket.a1 →
    sec1Idx src1 g1 ch1 < sec1Idx src2 g2 ch2
  fanX_complete : ∀ op on : D2OutOpt, op.gCap ≤ 2 → on.gCap ≤ 2 →
    let idx := fanXId op on; let sp := buildD2PortFanSpec cert bi bktDP.bucket false op on
    idx < bktDP.fansX.size ∧
    let fan := bktDP.fansX.getD idx ⟨#[], #[], #[], #[]⟩
    fan.faceIdxs.toList = sp.faces.map faceSlot ∧
    fan.bndIdxs.toList = sp.bnds.map bndOrdSlot ∧
    fan.cutOpts.toList = sp.cutOpts.map
      (fun c => ⟨faceSlot c.1, bndOrdSlot c.2.1, faceSlot c.2.2.1, bndCutSlot c.2.2.2⟩)
  fanY_complete : ∀ op on : D2OutOpt, op.gCap ≤ 2 → on.gCap ≤ 2 →
    let idx := fanYId op on; let sp := buildD2PortFanSpec cert bi bktDP.bucket true op on
    idx < bktDP.fansY.size ∧
    let fan := bktDP.fansY.getD idx ⟨#[], #[], #[], #[]⟩
    fan.faceIdxs.toList = sp.faces.map faceSlot ∧
    fan.bndIdxs.toList = sp.bnds.map bndOrdSlot ∧
    fan.cutOpts.toList = sp.cutOpts.map
      (fun c => ⟨faceSlot c.1, bndOrdSlot c.2.1, faceSlot c.2.2.1, bndCutSlot c.2.2.2⟩)
  joins_complete : ∀ e0 e1 : D2EndState,
    e0.firstOut.gCap ≤ 2 → e0.lastOut.gCap ≤ 2 →
    e1.firstOut.gCap ≤ 2 → e1.lastOut.gCap ≤ 2 →
    e0.eCur + e1.eCur = bktDP.eTot →
    (3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨ e0.h3Cur = true ∨ e1.h3Cur = true) →
    ⟨nodeId0 (.endNode e0), nodeId1 (.endNode e1),
     fanXId e1.lastOut e0.firstOut, fanYId e0.lastOut e1.firstOut⟩ ∈ bktDP.joins.toList

/-- **Pure Deterministic `k302` Bundle Generator Completeness Specification
(`D2BundleGeneratorComplete cert`)**:
depends ONLY on `cert: D2BundleCert` (zero dependence on `D`, `bridge`, `S`,
`trace`, or `O`), stating that every `bktDP ∈ cert.bucketDPs` is generated by
the deterministic schema-`302` (`z_mode = 1`) two-sector automaton. -/
structure D2BundleGeneratorComplete (cert : D2BundleCert) where
  nTarget_eq : cert.nTarget = 30
  B_add_K : cert.B + cert.K + 2 = cert.nTarget
  den_pos : 0 < cert.den
  eqDen_pos : 0 < cert.eqDen
  flags_valid : validD2Flags cert.flags = true
  gMax_lt_B0 :
    cert.gMaxCore < cert.B - (if cert.e1Flag then 1 else 0) ∧
    cert.gMaxTip < cert.B - (if cert.e1Flag then 1 else 0)
  gam_empty_of_e1 : cert.e1Flag = true → cert.gamEntries.isEmpty = true
  bktGen : ∀ (bi : Nat) (hbi : bi < cert.bucketDPs.size),
    D2BucketGeneratorComplete cert bi (cert.bucketDPs[bi]'hbi)

/-- Pure `cert`-level oracle-to-generator specification agreement (zero dependence on `D`):
states that `O: D2CertifiedK2Oracle cert` backs every generated face, ordinary-boundary,
and cut-chord slot with its exact compiled `FaceSpec`/`BoundarySpec` (up to any of the 6
corner permutations for faces), and that every `Eq. (8)` row encloses the `k`-step arc band. -/
structure D2OracleMatchesGenerator (cert : D2BundleCert)
    (hGen : D2BundleGeneratorComplete cert) (O : D2CertifiedK2Oracle cert) : Prop where
  face_match : ∀ (bi : Nat) (hbi : bi < cert.bucketDPs.size) (sf : D2SymFace),
    let bktDP := cert.bucketDPs[bi]'hbi; let bg := hGen.bktGen bi hbi
    D2BucketGenFaceMem cert bi bktDP.bucket sf →
    bg.faceSlot sf < cert.faceBounds.size ∧
    FaceSpecPermEquiv (O.faceSpec (bg.faceSlot sf)) (sf.toFaceSpec cert.den bg.T)
  bndOrd_match : ∀ (bi : Nat) (hbi : bi < cert.bucketDPs.size) (sb : D2SymBnd),
    let bktDP := cert.bucketDPs[bi]'hbi; let bg := hGen.bktGen bi hbi
    D2BucketGenOrdBndMem cert bi bktDP.bucket sb →
    bg.bndOrdSlot sb < cert.bndOrdBounds.size ∧
    BndSpecWeightsEq (O.bndOrdSpec (bg.bndOrdSlot sb)) (sb.toBndSpec cert.den bg.T)
  bndCut_match : ∀ (bi : Nat) (hbi : bi < cert.bucketDPs.size) (sb : D2SymBnd),
    let bktDP := cert.bucketDPs[bi]'hbi; let bg := hGen.bktGen bi hbi
    D2BucketGenCutBndMem cert bi bktDP.bucket sb →
    bg.bndCutSlot sb < cert.bndCutBounds.size ∧
    BndSpecWeightsEq (O.bndCutSpec (bg.bndCutSlot sb)) (sb.toBndSpec cert.den bg.T)
  eq8_bounds : ∀ row ∈ cert.eq8Rows.toList,
    (row.dLoRaw : ℝ) / (S : ℝ) ≤
      2 * Real.pi - ((cert.B - (if cert.e1Flag then 1 else 0) - row.k : ℕ) : ℝ) * (2 * alphaMax Q0) ∧
    (row.k : ℝ) * (2 * alphaMax Q0) ≤ (row.dHiRaw : ℝ) / (S : ℝ)

/-! ## Section 2: Unconditional Raw-`D` Outer-Fan Contiguity, Rim Ordering & `SSO` Partition -/

noncomputable section

/-- Pure-`D` effective outer fan degree of a shell site `s`: equals `fanDegree D s`
when `e1Flag = false`, and `fanDegree D s + (if s = cutD.sCut then 1 else 0)`
when `e1Flag = true`. -/
def physicalEffFan (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (s : Fin D.m) : Nat :=
  match he1 : e1Flag with
  | false => fanDegree D s
  | true =>
      let P := extractCentralPatchData D hT hCore; let cd := extractSingleEarCutData D hT hCore P (he1 ▸ hBnd)
      fanDegree D s + if s = cd.sCut then 1 else 0

theorem trace_effFan_eq_physicalEffFan (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (s : Fin D.m) :
    (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).effFan s =
      physicalEffFan D hT hCore hBnd s := by
  cases e1Flag <;> rfl

/-- Helper: `P.vertex i ∈ ShellSites D` for every rim index `i: Fin P.size`. -/
theorem centralPatch_vertex_mem_shell {D : RadialStrictVoronoiCover 30 radius} (P : Data D.center D.interiorSites) (i : Fin P.size) :
    P.vertex i ∈ ShellSites D := by
  have hmem := P.vertex_mem i; rw [Finset.mem_inter] at hmem
  refine (mem_ShellSites_iff D (P.vertex i)).mpr ⟨hmem.1, P.support i, P.support_outer i, ?_⟩
  have hed := outsideFace_directedEdges P i
  have h1 : P.vertex i ∈ (P.outsideFace i).val := by rw [P.outside_vertices i]; simp
  have h2 : P.support i ∈ (P.outsideFace i).val := by rw [P.outside_vertices i]; simp
  have hne : P.vertex i ≠ P.support i := fun h =>
    (mem_interiorSites_iff D _).mp hmem.1 (h ▸ P.support_outer i)
  exact adjacent_of_face D (P.outsideFace i) hne h1 h2

/-- Unique rim index `rimIdxOf P s: Fin P.size` of any shell site `s ∈ ShellSites D`. -/
theorem exists_unique_rimIdx {D : RadialStrictVoronoiCover 30 radius} (P : Data D.center D.interiorSites) {s : Fin D.m} (hs : s ∈ ShellSites D) :
    ∃! i : Fin P.size, P.vertex i = s := by
  have himg : Finset.univ.image P.vertex = ShellSites D := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact centralPatch_vertex_mem_shell P i
    · rw [Finset.card_image_of_injective _ P.vertex.injective, Finset.card_univ, Fintype.card_fin, centralPatch_size_eq_shellCount P, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card]
  have hm : s ∈ Finset.univ.image P.vertex := himg.symm ▸ hs; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact ⟨i, hi, fun j hj => P.vertex.injective (hj.trans hi.symm)⟩

private theorem finRotate_iter_val {k : ℕ} (t : ℕ) (x : Fin k) :
    (((finRotate k)^[t] x).val) = (x.val + t) % k := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Helper: `directedEdges (positiveTriangle f)` of a face `f` with `f.val = {a, b, c}`
and `(a, b) ∈ directedEdges (positiveTriangle f)`. -/
theorem directedEdges_of_pair {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {f : D.Face} {a b c : Fin D.m} (hval : f.val = {a, b, c}) (hab : (a, b) ∈ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} := by
  let t := positiveTriangle f; have hcard : f.val.card = 3 := face_val_card_three D f
  have hne_ab : a ≠ b := by
    intro h; rw [h, Finset.pair_comm, Finset.insert_eq_of_mem (by simp)] at hval; have := Finset.card_le_two (a := c) (b := b); rw [← hval] at this; omega
  have hne_ca : c ≠ a := by
    intro h; rw [h, show ({a, b, a} : Finset (Fin D.m)) = {a, b} by ext x; simp; tauto] at hval
    have := Finset.card_le_two (a := a) (b := b); rw [← hval] at this; omega
  have hne_cb : c ≠ b := by
    intro h; rw [h, show ({a, b, b} : Finset (Fin D.m)) = {a, b} by ext x; simp] at hval
    have := Finset.card_le_two (a := a) (b := b); rw [← hval] at this; omega
  have hverts : ({t.a, t.b, t.c} : Finset (Fin D.m)) = {a, b, c} := by
    have hv := positiveTriangle_vertices f; rw [hval] at hv; simpa [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
  have hmemC : c ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [hverts]; simp
  change (a, b) ∈ ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset (Fin D.m × Fin D.m)) at hab; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hmemC; change ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset (Fin D.m × Fin D.m)) = {(a, b), (b, c), (c, a)}
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : t.c = c := by
      rcases hmemC with h | h | h
      · exact (hne_ca (h.trans h1.symm)).elim
      · exact (hne_cb (h.trans h2.symm)).elim
      · exact h.symm
    rw [← h1, ← h2, h3]
  · have h3 : t.a = c := by
      rcases hmemC with h | h | h
      · exact h.symm
      · exact (hne_ca (h.trans h1.symm)).elim
      · exact (hne_cb (h.trans h2.symm)).elim
    rw [← h1, ← h2, h3]; ext x; simp; tauto
  · have h3 : t.b = c := by
      rcases hmemC with h | h | h
      · exact (hne_cb (h.trans h2.symm)).elim
      · exact h.symm
      · exact (hne_ca (h.trans h1.symm)).elim
    rw [← h1, ← h2, h3]; ext x; simp; tauto

/-- **Universal Single-Boundary-Owner `SSO` Face Identification** (works for BOTH
`e1Flag = false` and `e1Flag = true`): any Delaunay face `f = {x, y, o}` with
`x, y ∈ D.interiorSites`, `o ∈ BoundarySites D`, and `(y, x) ∈ directedEdges (positiveTriangle f)`
is `P.outsideFace i` with `P.vertex i = x`, `P.vertex (finRotate i) = y`, and `P.support i = o`. -/
theorem mem_ssoFaces_of_directed_edge_boundary (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {f : D.Face} {x y o : Fin D.m} (hx : x ∈ D.interiorSites) (hy : y ∈ D.interiorSites) (ho : o ∈ BoundarySites D) (hval : f.val = {x, y, o}) (hdir : (y, x) ∈ directedEdges (positiveTriangle f)) :
    let P := extractCentralPatchData D hT hCore
    ∃ i : Fin P.size, f = P.outsideFace i ∧ P.vertex i = x ∧ P.vertex (finRotate P.size i) = y ∧
      P.support i = o := by
  intro P; have hxNotB : x ∉ BoundarySites D := (mem_interiorSites_iff D x).mp hx; have hyNotB : y ∉ BoundarySites D := (mem_interiorSites_iff D y).mp hy
  have hfBndCard : (f.val ∩ BoundarySites D).card = 1 := by
    have heq : f.val ∩ BoundarySites D = {o} := by
      rw [hval]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzB⟩
        · exact (hxNotB hzB).elim
        · exact (hyNotB hzB).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), ho⟩
    rw [heq, Finset.card_singleton]
  have hfNotCentral : f ∉ centralFaces D := fun hc => by
    have hoI := (Finset.mem_filter.mp hc).2 (show o ∈ f.val by rw [hval]; simp)
    exact (mem_interiorSites_iff D o).mp hoI ho
  have hfSSO : f ∈ ssoFaces P := by
    cases e1Flag with
    | false =>
      have hClean : oooBoundaryEdges D = ∅ := hBnd; have hpart := clean_face_partition D hT hCore P hClean
      have hm : f ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by rw [hpart.2.2.2]; exact Finset.mem_univ _
      simp only [Finset.mem_union] at hm
      rcases hm with (hc | hsso) | hsoo
      · exact (hfNotCentral hc).elim
      · exact hsso
      · exfalso
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsoo; have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) := D.boundary.neighbor_labels_ne (by omega) k
        have hsub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) ⊆
            (boundaryEdgeFace D k).val ∩ BoundarySites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_left D k, D.boundary.owner_boundary _⟩
          · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; omega
    | true =>
      let cd := extractSingleEarCutData D hT hCore P hBnd
      have hm : f ∈ centralFaces D ∪ ssoFaces P ∪ cd.ordSOO ∪ {cd.fEar} ∪ {cd.fBack} := by rw [cd.face_partition_univ]; exact Finset.mem_univ _
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with (((hc | hsso) | hord) | rfl) | rfl
      · exact (hfNotCentral hc).elim
      · exact hsso
      · exfalso
        rw [cd.ordSOO_eq] at hord; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hord; have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) := D.boundary.neighbor_labels_ne (by omega) k
        have hsub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) ⊆
            (boundaryEdgeFace D k).val ∩ BoundarySites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_left D k, D.boundary.owner_boundary _⟩
          · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; omega
      · exfalso
        have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; have hne : D.boundary.owner cd.kEar ≠ D.boundary.owner (D.boundary.next cd.kEar) := D.boundary.neighbor_labels_ne (by omega) cd.kEar
        have hsub : ({D.boundary.owner cd.kEar, D.boundary.owner (D.boundary.next cd.kEar)} :
            Finset (Fin D.m)) ⊆ cd.fEar.val ∩ BoundarySites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨cd.fEar_eq ▸ boundaryEdgeFace_mem_left D cd.kEar, D.boundary.owner_boundary _⟩
          · exact Finset.mem_inter.mpr ⟨cd.fEar_eq ▸ boundaryEdgeFace_mem_right D cd.kEar, D.boundary.owner_boundary _⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; omega
      · exfalso
        have hne : D.boundary.owner cd.kPrev ≠ D.boundary.owner cd.kNext := by
          have h7 := seven_le_boundary D
          have h2 : ownerStep D 2 cd.kPrev = cd.kNext := by rw [cd.kPrev_eq, cd.kNext_eq]; exact ownerStep_two_ownerPrev D cd.kEar
          intro hEq; have hkEq := D.owner_injective hEq
          have hsh : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D cd.kPrev 2 =
              DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D cd.kPrev 0 := by
            rw [← ownerStep_eq_boundaryShift, h2, ← hkEq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero]
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D cd.kPrev (by omega) (by omega)).mp hsh; omega
        have hsub : ({D.boundary.owner cd.kPrev, D.boundary.owner cd.kNext} : Finset (Fin D.m)) ⊆
            cd.fBack.val ∩ BoundarySites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨by rw [cd.fBack_val]; simp, D.boundary.owner_boundary _⟩
          · exact Finset.mem_inter.mpr ⟨by rw [cd.fBack_val]; simp, D.boundary.owner_boundary _⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; omega
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfSSO; rw [outsideFace_directedEdges P i] at hdir; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir
  rcases hdir with ⟨hyEq, hxEq⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · have hoEq : P.support i = o := by
      have hm : P.support i ∈ ({x, y, o} : Finset (Fin D.m)) := by rw [← hval, P.outside_vertices i]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact (hm.resolve_left fun h => hxNotB (h ▸ P.support_outer i)).resolve_left fun h => hyNotB (h ▸ P.support_outer i)
    exact ⟨i, rfl, hxEq.symm, hyEq.symm, hoEq⟩
  · exact (hxNotB (h2 ▸ P.support_outer i)).elim
  · exact (hyNotB (h1 ▸ P.support_outer i)).elim

/-- **Single-Ear (`e1 = 1`) Outer-Fan Contiguity Theorem on Raw `D`**:
uniform counterpart to `clean_outer_fan_structure` when `cutD: SingleEarCutData D P`.
Around EVERY shell vertex `s = P.vertex i`, its outer fan between `a = supIdx P (i - 1)`
and `b = supIdx P i` has length `g = fanDegree D s + (if s = cutD.sCut then 1 else 0)`,
satisfies `siteDegree D s = interiorNeighborCount D s + g + 1`, and consists either of
`g` contiguous ordinary boundary arcs (`s ≠ cutD.sCut`) or `g - 1` ordinary arcs plus
the unique cut-chord backing face `cutD.fBack` at slot `aCut: Fin g` (`s = cutD.sCut`). -/
theorem singleEar_outer_fan_structure (D : RadialStrictVoronoiCover 30 radius) (P : Data D.center D.interiorSites) (cutD : SingleEarCutData D P) (i : Fin P.size) :
    let s := P.vertex i; let a := supIdx P ((finRotate P.size).symm i); let b := supIdx P i; let g := fanDegree D s + if s = cutD.sCut then 1 else 0
    siteDegree D s = interiorNeighborCount D s + g + 1 ∧
    (s ≠ cutD.sCut → ownerStep D g a = b ∧ (∀ t < g, ownerStep D t a ∈ cutD.ordBnd ∧ boundaryEdgeApex D (ownerStep D t a) = s) ∧ shellBoundaryEdges D s = Finset.univ.image (fun t : Fin g => ownerStep D t.val a)) ∧
    (s = cutD.sCut → ∃ aCut : Fin g, ownerStep D aCut.val a = cutD.kPrev ∧ ownerStep D (g + 1) a = b ∧ (∀ t : Fin g, t ≠ aCut →
          let k := ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a
          k ∈ cutD.ordBnd ∧ boundaryEdgeApex D k = s) ∧
        shellBoundaryEdges D s = (Finset.univ.erase aCut).image
            (fun t : Fin g => ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a)) := by
  intro s a b g; have hsI : s ∈ D.interiorSites := (Finset.mem_inter.mp (P.vertex_mem i)).1; have hsSh : s ∈ ShellSites D := centralPatch_vertex_mem_shell P i; have hsNb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsI; let deg := siteDegree D s; obtain ⟨v, F, hcyc⟩ := exists_cycle D.normalizedCover hsNb (k := deg) rfl; have hdeg4 : 4 ≤ deg := interior_degree_ge_four D hsI
  have hdegPos : 0 < deg := by omega
  have hv_inj : Function.Injective v := fun x y hxy =>
    F.injective (by rw [(hcyc x).2, (hcyc y).2, hxy])
  have hstep_dir (j : Fin deg) : directedEdges (positiveTriangle (F j).val) =
        {(s, (v j).val), ((v j).val, (v (finRotate deg j)).val), ((v (finRotate deg j)).val, s)} := by
    rw [(hcyc j).2, step_edges D.normalizedCover hsNb (v j), (hcyc j).1]
  let iPrev := (finRotate P.size).symm i; have hiPrev_rot : finRotate P.size iPrev = i := (finRotate P.size).apply_symm_apply i
  have hs_in_prev : s ∈ (P.outsideFace iPrev).val := by rw [P.outside_vertices iPrev, hiPrev_rot]; simp [s]
  let j0 : Fin deg := F.symm ⟨P.outsideFace iPrev, hs_in_prev⟩
  have hFj0 : (F j0).val = P.outsideFace iPrev :=
    congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace iPrev, hs_in_prev⟩)
  have hv_j0_next : (v j0).val = P.vertex iPrev ∧ (v (finRotate deg j0)).val = D.boundary.owner a := by
    have hdir := hstep_dir j0; rw [hFj0, outsideFace_directedEdges P iPrev, hiPrev_rot] at hdir
    have hm1 : (s, P.vertex iPrev) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val), ((v (finRotate deg j0)).val, s)} :
        Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    have hm2 : (P.support iPrev, s) ∈ ({(s, (v j0).val), ((v j0).val, (v (finRotate deg j0)).val), ((v (finRotate deg j0)).val, s)} :
        Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
    have h1 : (v j0).val = P.vertex iPrev := by
      rcases hm1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact ((v j0).property.1 h1).elim
      · exact ((v (finRotate deg j0)).property.1 h1).elim
    have h2 : (v (finRotate deg j0)).val = P.support iPrev := by
      rcases hm2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ((mem_interiorSites_iff D s).mp hsI (h1.symm ▸ P.support_outer iPrev)).elim
      · exact ((v (finRotate deg j0)).property.1 h2).elim
      · exact h1.symm
    exact ⟨h1, h2.trans (owner_supIdx P iPrev).symm⟩
  have hs_in_cur : s ∈ (P.outsideFace i).val := by rw [P.outside_vertices i]; simp [s]
  let j1 : Fin deg := F.symm ⟨P.outsideFace i, hs_in_cur⟩
  have hFj1 : (F j1).val = P.outsideFace i :=
    congrArg Subtype.val (F.apply_symm_apply ⟨P.outsideFace i, hs_in_cur⟩)
  have hv_j1_next : (v j1).val = D.boundary.owner b ∧
      (v (finRotate deg j1)).val = P.vertex (finRotate P.size i) := by
    have hdir := hstep_dir j1; rw [hFj1, outsideFace_directedEdges P i] at hdir
    have hm1 : (s, P.support i) ∈ ({(s, (v j1).val), ((v j1).val, (v (finRotate deg j1)).val), ((v (finRotate deg j1)).val, s)} :
        Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    have hm2 : (P.vertex (finRotate P.size i), s) ∈ ({(s, (v j1).val), ((v j1).val, (v (finRotate deg j1)).val), ((v (finRotate deg j1)).val, s)} :
        Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp [s]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
    have h1 : (v j1).val = P.support i := by
      rcases hm1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h.symm
      · exact ((v j1).property.1 h1).elim
      · exact ((v (finRotate deg j1)).property.1 h1).elim
    have h2 : (v (finRotate deg j1)).val = P.vertex (finRotate P.size i) := by
      rcases hm2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (P.consecutive_ne D.normalizedCover i h1.symm).elim
      · exact ((v (finRotate deg j1)).property.1 h2).elim
      · exact h1.symm
    exact ⟨h1.trans (owner_supIdx P i).symm, h2⟩
  let rot (t : ℕ) (x : Fin deg) : Fin deg := (finRotate deg)^[t] x; have hrot_val (t : ℕ) (x : Fin deg) : (rot t x).val = (x.val + t) % deg := finRotate_iter_val t x; have hrot_succ (t : ℕ) (x : Fin deg) : rot (t + 1) x = finRotate deg (rot t x) := Function.iterate_succ_apply' (finRotate deg) t x
  have hj01 : j0 ≠ j1 := by
    intro heq; have hF := congrArg (fun x => (F x).val) heq; rw [hFj0, hFj1] at hF; have hiEq := outsideFace_injective P hF
    have hrot_eq : finRotate P.size i = i := by conv_lhs => rw [← hiEq]; exact hiPrev_rot
    exact P.consecutive_ne D.normalizedCover i (congrArg P.vertex hrot_eq.symm)
  let d01 := (j1.val + deg - j0.val) % deg; have hd01_lt : d01 < deg := Nat.mod_lt _ hdegPos
  have hrot_j0_j1 : rot d01 j0 = j1 := by
    apply Fin.ext; rw [hrot_val]
    have h0 := j0.isLt; have h1 := j1.isLt
    dsimp [d01]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j0.val + (j1.val + deg - j0.val) = j1.val + deg by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  have hd01_pos : 1 ≤ d01 := by
    by_contra h0; have hz : d01 = 0 := by omega
    rw [hz] at hrot_j0_j1; exact hj01 hrot_j0_j1
  let m := d01 - 1
  have hs_not_fEar : s ∉ cutD.fEar.val := by
    have h7 := seven_le_boundary D
    have hval : cutD.fEar.val =
        {D.boundary.owner cutD.kPrev, D.boundary.owner cutD.kEar, D.boundary.owner cutD.kNext} := by
      rw [cutD.fEar_eq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D cutD.isSingle.1, boundaryPrev_eq_ownerPrev, ← cutD.kPrev_eq, ← cutD.kNext_eq]
    rw [hval]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => (mem_interiorSites_iff D s).mp hsI (h ▸ D.boundary.owner_boundary _), fun h => (mem_interiorSites_iff D s).mp hsI (h ▸ D.boundary.owner_boundary _), fun h => (mem_interiorSites_iff D s).mp hsI (h ▸ D.boundary.owner_boundary _)⟩
  have hrot_ne {x y : ℕ} (hx : x < deg) (hy : y < deg) (hxy : x ≠ y) :
      rot x j0 ≠ rot y j0 := by
    intro h; have hv := congrArg Fin.val h; rw [hrot_val, hrot_val] at hv; have h0 := j0.isLt
    have hsub (z : ℕ) (hz : z < deg) : (j0.val + z) % deg =
        if j0.val + z < deg then j0.val + z else j0.val + z - deg := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [← Nat.mod_eq_of_lt (show j0.val + z - deg < deg by omega), ← Nat.add_mod_right (j0.val + z - deg) deg, show j0.val + z - deg + deg = j0.val + z by omega]
    rw [hsub x hx, hsub y hy] at hv; split_ifs at hv <;> omega
  have hOuterStep (j : Fin deg) (hjNe : j ≠ j1) (k : Fin D.B) (hvk : (v j).val = D.boundary.owner k) : ((F j).val = boundaryEdgeFace D k ∧ k ∈ cutD.ordBnd ∧ boundaryEdgeApex D k = s ∧ (v (finRotate deg j)).val = D.boundary.owner (D.boundary.next k)) ∨ ((F j).val = cutD.fBack ∧ s = cutD.sCut ∧ k = cutD.kPrev ∧
        (v (finRotate deg j)).val = D.boundary.owner cutD.kNext) := by
    have hdir := hstep_dir j
    have hedIn : (s, D.boundary.owner k) ∈ directedEdges (positiveTriangle (F j).val) := by rw [hdir, hvk]; simp
    have hm : (F j).val ∈ centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO ∪ {cutD.fEar} ∪ {cutD.fBack} := by rw [cutD.face_partition_univ]; exact Finset.mem_univ _
    simp only [Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with (((hc | hsso) | hord) | hfE) | hfB
    · exfalso
      obtain ⟨_, _, _, hoF, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ hedIn; exact (mem_interiorSites_iff D _).mp ((Finset.mem_filter.mp hc).2 hoF) (D.boundary.owner_boundary k)
    · exfalso
      obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso; rw [← huEq, outsideFace_directedEdges P u] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
      rcases hedIn with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem u)).1 (h2 ▸ D.boundary.owner_boundary k)
      · have hui : u = i := P.vertex.injective h1.symm; rw [hui] at huEq; exact hjNe (F.injective (Subtype.ext (huEq.symm.trans hFj1.symm)))
      · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ P.support_outer u)
    · left
      rw [cutD.ordSOO_eq] at hord; obtain ⟨k', hk'Ord, hk'Eq⟩ := Finset.mem_image.mp hord; rw [← hk'Eq, boundaryEdgeFace_directedEdges D k'] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
      rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)).elim
      · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)).elim
      · have hkk : k' = k := D.owner_injective h2.symm; subst hkk
        have hvN : (v (finRotate deg j)).val = D.boundary.owner (D.boundary.next k') := by
          rw [← hk'Eq, boundaryEdgeFace_directedEdges D k', ← h1] at hdir
          have hmemN : (D.boundary.owner (D.boundary.next k'), s) ∈ ({(s, (v j).val), ((v j).val, (v (finRotate deg j)).val), ((v (finRotate deg j)).val, s)} : Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemN
          rcases hmemN with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
          · exact ((mem_interiorSites_iff D s).mp hsI (hA.symm ▸ D.boundary.owner_boundary _)).elim
          · exact ((v (finRotate deg j)).property.1 hB).elim
          · exact hA.symm
        exact ⟨hk'Eq.symm, hk'Ord, h1.symm, hvN⟩
    · exact (hs_not_fEar (hfE ▸ (F j).property)).elim
    · right
      rw [hfB, cutD.fBack_dir] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
      rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)).elim
      · exact ((mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)).elim
      · have hkp : k = cutD.kPrev := D.owner_injective h2
        have hvN : (v (finRotate deg j)).val = D.boundary.owner cutD.kNext := by
          rw [hfB, cutD.fBack_dir, ← h1] at hdir
          have hmemN : (D.boundary.owner cutD.kNext, s) ∈ ({(s, (v j).val), ((v j).val, (v (finRotate deg j)).val), ((v (finRotate deg j)).val, s)} : Finset (Fin D.m × Fin D.m)) := by rw [← hdir]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmemN
          rcases hmemN with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
          · exact ((mem_interiorSites_iff D s).mp hsI (hA.symm ▸ D.boundary.owner_boundary _)).elim
          · exact ((v (finRotate deg j)).property.1 hB).elim
          · exact hA.symm
        exact ⟨hfB, h1, hkp, hvN⟩
  have hOuterWalk : ∀ t ≤ m, ∃ usedCut : Bool, (usedCut = true → s = cutD.sCut ∧ ∃ c < t, (F (rot (1 + c) j0)).val = cutD.fBack ∧ ownerStep D c a = cutD.kPrev ∧ ∀ u < t, u ≠ c →
            let k := ownerStep D (if u < c then u else u + 1) a
            (F (rot (1 + u) j0)).val = boundaryEdgeFace D k ∧ k ∈ cutD.ordBnd ∧
            boundaryEdgeApex D k = s) ∧
        (usedCut = false → ∀ u < t, (F (rot (1 + u) j0)).val = boundaryEdgeFace D (ownerStep D u a) ∧ ownerStep D u a ∈ cutD.ordBnd ∧ boundaryEdgeApex D (ownerStep D u a) = s) ∧
        (v (rot (1 + t) j0)).val = D.boundary.owner (ownerStep D (t + if usedCut then 1 else 0) a) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨false, (fun h => by cases h), (fun _ _ hu => by omega), ?_⟩
      exact hv_j0_next.2
    | succ t' ih =>
      intro htm; obtain ⟨uc, hT', hF', hv'⟩ := ih (by omega)
      have hne1 : rot (1 + t') j0 ≠ j1 := by rw [← hrot_j0_j1]; exact hrot_ne (by omega) hd01_lt (by omega)
      have hst := hOuterStep (rot (1 + t') j0) hne1 (ownerStep D (t' + if uc then 1 else 0) a) hv'; have hrotNext : finRotate deg (rot (1 + t') j0) = rot (1 + (t' + 1)) j0 := (hrot_succ (1 + t') j0).symm; rw [hrotNext] at hst
      rcases hst with ⟨hFace, hOrd, hAp, hvNext⟩ | ⟨hBack, hsEq, hkPrev, hvNext⟩
      · refine ⟨uc, ?_, ?_, ?_⟩
        · intro hucT; obtain ⟨hsE, c, hcLt, hFc, hkPc, hAll⟩ := hT' hucT
          refine ⟨hsE, c, by omega, hFc, hkPc, fun u hu huc => ?_⟩
          by_cases huLt : u < t'
          · exact hAll u huLt huc
          · have huEq : u = t' := by omega
            subst huEq
            have hnotLt : ¬ (u < c) := by omega
            simp only [hnotLt, ↓reduceIte]; simp only [hucT, ↓reduceIte] at hFace hOrd hAp; exact ⟨hFace, hOrd, hAp⟩
        · intro hucF u hu
          by_cases huLt : u < t'
          · exact hF' hucF u huLt
          · have huEq : u = t' := by omega
            subst huEq; simp only [hucF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hFace hOrd hAp; exact ⟨hFace, hOrd, hAp⟩
        · rw [hvNext]; congr 1; exact (Function.iterate_succ_apply' D.boundary.next _ a).symm.trans (by congr 1; cases uc <;> simp)
      · cases huc : uc with
        | true =>
          exfalso
          obtain ⟨_, c, hcLt, hFc, _, _⟩ := hT' huc; have hEqR : rot (1 + c) j0 = rot (1 + t') j0 := F.injective (Subtype.ext (hFc.trans hBack.symm)); exact hrot_ne (by omega) (by omega) (by omega) hEqR
        | false =>
          subst huc
          refine ⟨true, (fun _ => ?_), (fun h => by cases h), ?_⟩
          · refine ⟨hsEq, t', by omega, hBack, by simpa using hkPrev, fun u hu hne => ?_⟩
            have huLt : u < t' := by omega
            simp only [huLt, ↓reduceIte]; exact hF' rfl u huLt
          · rw [hvNext]
            have hkNextEq : cutD.kNext = ownerStep D (t' + 1 + 1) a := by
              rw [cutD.kNext_eq, ← ownerStep_two_ownerPrev D cutD.kEar, ← cutD.kPrev_eq, ← hkPrev]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [← ownerStep_add D t' 2 a]
            rw [hkNextEq]; simp
  let rem := deg - 1 - d01
  have hInnerArc : ∀ r ≤ rem, (v (rot (d01 + 1 + r) j0)).val ∈ D.interiorSites ∧
      (∀ hr : r < rem, (F (rot (d01 + 1 + r) j0)).val ∈ centralFaces D) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hv0 : (v (rot (d01 + 1) j0)).val ∈ D.interiorSites := by
        rw [hrot_succ d01 j0, hrot_j0_j1, hv_j1_next.2]; exact (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).1
      refine ⟨hv0, fun hrem0 => ?_⟩
      have hne0 : rot (d01 + 1) j0 ≠ j0 := by simpa [rot] using hrot_ne (x := d01 + 1) (y := 0) (by omega) hdegPos (by omega)
      have hdir := hstep_dir (rot (d01 + 1) j0)
      have hedIn : (s, (v (rot (d01 + 1) j0)).val) ∈
          directedEdges (positiveTriangle (F (rot (d01 + 1) j0)).val) := by rw [hdir]; simp
      have hm : (F (rot (d01 + 1) j0)).val ∈
          centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO ∪ {cutD.fEar} ∪ {cutD.fBack} := by
        rw [cutD.face_partition_univ]; exact Finset.mem_univ _
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with (((hc | hsso) | hord) | hfE) | hfB
      · exact hc
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso; rw [← huEq, outsideFace_directedEdges P u] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have huEqI : u = iPrev := by
            apply (finRotate P.size).injective; rw [hiPrev_rot]; exact P.vertex.injective h1.symm
          rw [huEqI] at huEq; exact hne0 (F.injective (Subtype.ext (huEq.symm.trans hFj0.symm)))
        · exact (mem_interiorSites_iff D _).mp hv0 (h2 ▸ P.support_outer u)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ P.support_outer u)
      · exfalso
        rw [cutD.ordSOO_eq] at hord; obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hord; rw [← hkEq, boundaryEdgeFace_directedEdges D k] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp hv0 (h2 ▸ D.boundary.owner_boundary _)
      · exact (hs_not_fEar (hfE ▸ (F _).property)).elim
      · exfalso
        rw [hfB, cutD.fBack_dir] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp hv0 (h2 ▸ D.boundary.owner_boundary _)
    | succ r' ih =>
      intro hrm; obtain ⟨_, hFcPrev⟩ := ih (by omega); have hFc := hFcPrev (by omega)
      have hvNext : (v (rot (d01 + 1 + (r' + 1)) j0)).val ∈ D.interiorSites := by
        have hdir := hstep_dir (rot (d01 + 1 + r') j0)
        have hed : ((v (rot (d01 + 1 + r') j0)).val, (v (rot (d01 + 1 + (r' + 1)) j0)).val) ∈
            directedEdges (positiveTriangle (F (rot (d01 + 1 + r') j0)).val) := by
          rw [hdir, ← hrot_succ (d01 + 1 + r') j0, show d01 + 1 + (r' + 1) = d01 + 1 + r' + 1 by omega]
          simp
        obtain ⟨_, _, _, hvIn, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ hed; exact (Finset.mem_filter.mp hFc).2 hvIn
      refine ⟨hvNext, fun hlt => ?_⟩
      have hne0 : rot (d01 + 1 + (r' + 1)) j0 ≠ j0 := by simpa [rot] using hrot_ne (x := d01 + 1 + (r' + 1)) (y := 0) (by omega) hdegPos (by omega)
      have hdir := hstep_dir (rot (d01 + 1 + (r' + 1)) j0)
      have hedIn : (s, (v (rot (d01 + 1 + (r' + 1)) j0)).val) ∈
          directedEdges (positiveTriangle (F (rot (d01 + 1 + (r' + 1)) j0)).val) := by
        rw [hdir]; simp
      have hm : (F (rot (d01 + 1 + (r' + 1)) j0)).val ∈
          centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO ∪ {cutD.fEar} ∪ {cutD.fBack} := by
        rw [cutD.face_partition_univ]; exact Finset.mem_univ _
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with (((hc | hsso) | hord) | hfE) | hfB
      · exact hc
      · exfalso
        obtain ⟨u, _, huEq⟩ := Finset.mem_image.mp hsso; rw [← huEq, outsideFace_directedEdges P u] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · have huEqI : u = iPrev := by
            apply (finRotate P.size).injective; rw [hiPrev_rot]; exact P.vertex.injective h1.symm
          rw [huEqI] at huEq; exact hne0 (F.injective (Subtype.ext (huEq.symm.trans hFj0.symm)))
        · exact (mem_interiorSites_iff D _).mp hvNext (h2 ▸ P.support_outer u)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ P.support_outer u)
      · exfalso
        rw [cutD.ordSOO_eq] at hord; obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hord; rw [← hkEq, boundaryEdgeFace_directedEdges D k] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp hvNext (h2 ▸ D.boundary.owner_boundary _)
      · exact (hs_not_fEar (hfE ▸ (F _).property)).elim
      · exfalso
        rw [hfB, cutD.fBack_dir] at hedIn; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedIn
        rcases hedIn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D s).mp hsI (h1 ▸ D.boundary.owner_boundary _)
        · exact (mem_interiorSites_iff D _).mp hvNext (h2 ▸ D.boundary.owner_boundary _)
  have hint_card : interiorNeighborCount D s = deg - m - 1 := by
    have hv_img : Finset.univ.image (fun j : Fin deg => (v j).val) = neighbors D.center s := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact mem_neighbors.mpr (v j).property
      · rw [Finset.card_image_of_injective _ (fun x y h => hv_inj (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]; exact le_rfl
    have hrot_img : Finset.univ.image (fun r : Fin (rem + 1) => (v (rot (d01 + 1 + r.val) j0)).val) =
        neighbors D.center s ∩ D.interiorSites := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_inter, ← hv_img]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨⟨rot (d01 + 1 + r.val) j0, rfl⟩, (hInnerArc r.val (by omega)).1⟩
      · rintro ⟨⟨j, rfl⟩, hjI⟩
        let d := (j.val + deg - j0.val) % deg; have hdLt : d < deg := Nat.mod_lt _ hdegPos
        have hrotD : rot d j0 = j := by
          apply Fin.ext; rw [hrot_val]
          have h0 := j0.isLt; have h1 := j.isLt
          dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j0.val + (j.val + deg - j0.val) = j.val + deg by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        by_cases hd0 : d = 0
        · refine ⟨⟨rem, by omega⟩, ?_⟩
          have hwrap : rot (d01 + 1 + rem) j0 = rot 0 j0 := by
            apply Fin.ext; rw [hrot_val, hrot_val]
            rw [show d01 + 1 + rem = deg by omega, Nat.add_mod_right, Nat.add_zero]
          rw [hwrap, ← hd0, hrotD]
        · by_cases hdLe : d ≤ d01
          · exfalso
            obtain ⟨_, _, _, hvB⟩ := hOuterWalk (d - 1) (by omega); rw [show 1 + (d - 1) = d by omega, hrotD] at hvB
            exact (mem_interiorSites_iff D _).mp hjI (hvB ▸ D.boundary.owner_boundary _)
          · refine ⟨⟨d - (d01 + 1), by omega⟩, ?_⟩
            rw [show d01 + 1 + (d - (d01 + 1)) = d by omega, hrotD]
    have hinjR : Function.Injective (fun r : Fin (rem + 1) => (v (rot (d01 + 1 + r.val) j0)).val) := by
      intro r1 r2 h; have hr := hv_inj (Subtype.ext h)
      have hmod (r : Fin (rem + 1)) : rot (d01 + 1 + r.val) j0 = rot ((d01 + 1 + r.val) % deg) j0 := by apply Fin.ext; rw [hrot_val, hrot_val, Nat.add_mod_mod]
      have hr' : rot ((d01 + 1 + r1.val) % deg) j0 = rot ((d01 + 1 + r2.val) % deg) j0 := by rw [← hmod r1, ← hmod r2]; exact hr
      have hEqMod : (d01 + 1 + r1.val) % deg = (d01 + 1 + r2.val) % deg := by
        by_contra hne
        exact hrot_ne (Nat.mod_lt _ hdegPos) (Nat.mod_lt _ hdegPos) hne hr'
      have h1 := r1.isLt; have h2 := r2.isLt
      have hEval (r : Fin (rem + 1)) : (d01 + 1 + r.val) % deg =
          if r.val = rem then 0 else d01 + 1 + r.val := by
        split_ifs with heq
        · rw [heq, show d01 + 1 + rem = deg by omega, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hEval r1, hEval r2] at hEqMod
      apply Fin.ext
      split_ifs at hEqMod <;> omega
    unfold interiorNeighborCount; rw [← hrot_img, Finset.card_image_of_injective _ hinjR, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨uc, hT, hF, hvEnd⟩ := hOuterWalk m le_rfl
  have hrotM : rot (1 + m) j0 = j1 := by rw [show 1 + m = d01 by omega]; exact hrot_j0_j1
  rw [hrotM, hv_j1_next.1] at hvEnd; have hEndStep : ownerStep D (m + if uc then 1 else 0) a = b := D.owner_injective hvEnd.symm
  have hucIff : uc = true ↔ s = cutD.sCut := by
    constructor
    · intro h; exact (hT h).1
    · intro hsCut
      cases huc : uc with
      | true => rfl
      | false =>
        exfalso
        have hsInBack : s ∈ cutD.fBack.val := by rw [cutD.fBack_val, hsCut]; simp
        let jb : Fin deg := F.symm ⟨cutD.fBack, hsInBack⟩
        have hFjb : (F jb).val = cutD.fBack :=
          congrArg Subtype.val (F.apply_symm_apply ⟨cutD.fBack, hsInBack⟩)
        let d := (jb.val + deg - j0.val) % deg; have hdLt : d < deg := Nat.mod_lt _ hdegPos
        have hrotD : rot d j0 = jb := by
          apply Fin.ext; rw [hrot_val]
          have h0 := j0.isLt; have h1 := jb.isLt
          dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j0.val + (jb.val + deg - j0.val) = jb.val + deg by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        by_cases hd0 : d = 0
        · rw [hd0] at hrotD
          have : cutD.fBack = P.outsideFace iPrev := by rw [← hFjb, ← hrotD]; exact hFj0
          exact cutD.fBack_not_in_four (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (this ▸ Finset.mem_image.mpr ⟨iPrev, Finset.mem_univ _, rfl⟩))))
        · by_cases hd1 : d = d01
          · rw [hd1, hrot_j0_j1] at hrotD
            have : cutD.fBack = P.outsideFace i := by rw [← hFjb, ← hrotD]; exact hFj1
            exact cutD.fBack_not_in_four (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (this ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
          · by_cases hdLt1 : d < d01
            · obtain ⟨hFaceOrd, hkOrd, _⟩ := hF huc (d - 1) (by omega); rw [show 1 + (d - 1) = d by omega, hrotD, hFjb] at hFaceOrd
              exact cutD.fBack_not_in_four (Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [cutD.ordSOO_eq]; exact Finset.mem_image.mpr ⟨_, hkOrd, hFaceOrd.symm⟩)))
            · have hcent := (hInnerArc (d - (d01 + 1)) (by omega)).2 (by omega); rw [show d01 + 1 + (d - (d01 + 1)) = d by omega, hrotD, hFjb] at hcent
              exact cutD.fBack_not_in_four (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hcent)))
  have hShellBndMem : ∀ k ∈ shellBoundaryEdges D s, ∃ u < m, (F (rot (1 + u) j0)).val = boundaryEdgeFace D k := by
    intro k hk; have hap : boundaryEdgeApex D k = s := (Finset.mem_filter.mp hk).2
    have hsInF : s ∈ (boundaryEdgeFace D k).val := by rw [boundaryEdgeFace_val D k, hap]; simp
    let jk : Fin deg := F.symm ⟨boundaryEdgeFace D k, hsInF⟩
    have hFjk : (F jk).val = boundaryEdgeFace D k :=
      congrArg Subtype.val (F.apply_symm_apply ⟨boundaryEdgeFace D k, hsInF⟩)
    let d := (jk.val + deg - j0.val) % deg; have hdLt : d < deg := Nat.mod_lt _ hdegPos
    have hrotD : rot d j0 = jk := by
      apply Fin.ext; rw [hrot_val]
      have h0 := j0.isLt; have h1 := jk.isLt
      dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j0.val + (jk.val + deg - j0.val) = jk.val + deg by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    have hkOrd : k ∈ cutD.ordBnd := by
      have hpart := (shellBoundaryEdges_partition (D := D) (P := P)).2.2 cutD; rw [← hpart]; exact Finset.mem_biUnion.mpr ⟨s, hsSh, hk⟩
    have hfOrd : boundaryEdgeFace D k ∈ cutD.ordSOO := by rw [cutD.ordSOO_eq]; exact Finset.mem_image.mpr ⟨k, hkOrd, rfl⟩
    by_cases hd0 : d = 0
    · exfalso; rw [hd0] at hrotD
      have hEq : boundaryEdgeFace D k = P.outsideFace iPrev := by rw [← hFjk, ← hrotD]; exact hFj0
      exact Finset.disjoint_left.mp cutD.disj_sso_ord (Finset.mem_image.mpr ⟨iPrev, Finset.mem_univ _, rfl⟩) (hEq ▸ hfOrd)
    · by_cases hd1 : d = d01
      · exfalso; rw [hd1, hrot_j0_j1] at hrotD
        have hEq : boundaryEdgeFace D k = P.outsideFace i := by rw [← hFjk, ← hrotD]; exact hFj1
        exact Finset.disjoint_left.mp cutD.disj_sso_ord (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (hEq ▸ hfOrd)
      · by_cases hdLt1 : d < d01
        · exact ⟨d - 1, by omega, by rw [show 1 + (d - 1) = d by omega, hrotD, hFjk]⟩
        · exfalso
          have hcent := (hInnerArc (d - (d01 + 1)) (by omega)).2 (by omega); rw [show d01 + 1 + (d - (d01 + 1)) = d by omega, hrotD, hFjk] at hcent
          exact Finset.disjoint_left.mp cutD.disj_central_ord hcent hfOrd
  cases huc : uc with
  | false =>
    have hsNe : s ≠ cutD.sCut := fun h => by have := hucIff.mpr h; rw [huc] at this; cases this
    have hSetEq : shellBoundaryEdges D s =
        Finset.univ.image (fun t : Fin m => ownerStep D t.val a) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hk; obtain ⟨u, huLt, hFu⟩ := hShellBndMem k hk; obtain ⟨hFOrd, hOrdU, _⟩ := hF huc u huLt
        have hkOrd : k ∈ cutD.ordBnd := by
          have hpart := (shellBoundaryEdges_partition (D := D) (P := P)).2.2 cutD; rw [← hpart]; exact Finset.mem_biUnion.mpr ⟨s, hsSh, hk⟩
        have hkEq : ownerStep D u a = k := cutD.ordSOO_inj hOrdU hkOrd (hFOrd.symm.trans hFu); exact ⟨⟨u, huLt⟩, hkEq⟩
      · rintro ⟨t, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF huc t.val t.isLt).2.2⟩
    have hinjM : Function.Injective (fun t : Fin m => ownerStep D t.val a) := by
      intro t1 t2 h; have h1 := (hF huc t1.val t1.isLt).1; have h2 := (hF huc t2.val t2.isLt).1; have hEqK : ownerStep D t1.val a = ownerStep D t2.val a := h
      have hEqF : (F (rot (1 + t1.val) j0)).val = (F (rot (1 + t2.val) j0)).val := by rw [h1, h2, hEqK]
      have hEqR := F.injective (Subtype.ext hEqF)
      by_contra hne
      exact hrot_ne (x := 1 + t1.val) (y := 1 + t2.val) (by omega) (by omega) (by intro hEq; exact hne (Fin.ext (by omega))) hEqR
    have hmEqG : m = g := by
      have hcard : fanDegree D s = m := by unfold fanDegree; rw [hSetEq, Finset.card_image_of_injective _ hinjM, Finset.card_univ, Fintype.card_fin]
      simp [g, hsNe, hcard]
    refine ⟨by omega, fun _ => ?_, fun h => (hsNe h).elim⟩
    have hEndM : ownerStep D m a = b := by simpa [huc] using hEndStep
    refine ⟨hmEqG ▸ hEndM, fun t ht => ⟨(hF huc t (hmEqG.symm ▸ ht)).2.1, (hF huc t (hmEqG.symm ▸ ht)).2.2⟩, ?_⟩
    rw [hSetEq]
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ => ⟨⟨t.val, hmEqG ▸ t.isLt⟩, ht⟩, fun ⟨t, ht⟩ => ⟨⟨t.val, hmEqG.symm ▸ t.isLt⟩, ht⟩⟩
  | true =>
    obtain ⟨hsEq, c, hcLt, hFc, hkPc, hAll⟩ := hT huc; let aCut : Fin m := ⟨c, hcLt⟩
    have hSetEq : shellBoundaryEdges D s = (Finset.univ.erase aCut).image
          (fun t : Fin m => ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hk; obtain ⟨u, huLt, hFu⟩ := hShellBndMem k hk
        have hucNe : u ≠ c := by
          intro hEq; subst hEq
          have hkOrd : k ∈ cutD.ordBnd := by
            have hpart := (shellBoundaryEdges_partition (D := D) (P := P)).2.2 cutD; rw [← hpart]; exact Finset.mem_biUnion.mpr ⟨s, hsSh, hk⟩
          exact cutD.fBack_not_in_four (Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [cutD.ordSOO_eq]; exact Finset.mem_image.mpr ⟨k, hkOrd, (hFc.symm.trans hFu).symm⟩)))
        obtain ⟨hFOrd, hOrdU, _⟩ := hAll u huLt hucNe
        have hkOrd : k ∈ cutD.ordBnd := by
          have hpart := (shellBoundaryEdges_partition (D := D) (P := P)).2.2 cutD; rw [← hpart]; exact Finset.mem_biUnion.mpr ⟨s, hsSh, hk⟩
        have hkEq := cutD.ordSOO_inj hOrdU hkOrd (hFOrd.symm.trans hFu); exact ⟨⟨u, huLt⟩, fun h => hucNe (congrArg Fin.val h), hkEq⟩
      · rintro ⟨t, htNe, rfl⟩
        have hne : t.val ≠ c := fun h => htNe (Fin.ext h); exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hAll t.val t.isLt hne).2.2⟩
    have hinjE : Set.InjOn (fun t : Fin m => ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a)
        (Finset.univ.erase aCut) := by
      intro t1 ht1 t2 ht2 h; have hne1 : t1.val ≠ c := fun h0 => (Finset.mem_erase.mp ht1).1 (Fin.ext h0); have hne2 : t2.val ≠ c := fun h0 => (Finset.mem_erase.mp ht2).1 (Fin.ext h0); have h1 := (hAll t1.val t1.isLt hne1).1; have h2 := (hAll t2.val t2.isLt hne2).1
      have hEqK : ownerStep D (if t1.val < c then t1.val else t1.val + 1) a =
          ownerStep D (if t2.val < c then t2.val else t2.val + 1) a := h
      have hEqF : (F (rot (1 + t1.val) j0)).val = (F (rot (1 + t2.val) j0)).val := by rw [h1, h2, hEqK]
      have hEqR := F.injective (Subtype.ext hEqF)
      by_contra hne
      exact hrot_ne (x := 1 + t1.val) (y := 1 + t2.val) (by omega) (by omega) (by intro hEq; exact hne (Fin.ext (by omega))) hEqR
    have hmEqG : m = g := by
      have hcard : fanDegree D s = m - 1 := by
        unfold fanDegree; rw [hSetEq, Finset.card_image_of_injOn hinjE, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hgEq : g = fanDegree D s + 1 := by simp [g, hsEq]
      omega
    refine ⟨by omega, fun h => (h hsEq).elim, fun _ => ?_⟩
    let aCutG : Fin g := ⟨c, hmEqG ▸ hcLt⟩
    have hEndM : ownerStep D (m + 1) a = b := by simpa [huc] using hEndStep
    refine ⟨aCutG, hkPc, hmEqG ▸ hEndM, fun t htNe => ⟨(hAll t.val (hmEqG.symm ▸ t.isLt) (fun h => htNe (Fin.ext h))).2.1, (hAll t.val (hmEqG.symm ▸ t.isLt) (fun h => htNe (Fin.ext h))).2.2⟩, ?_⟩
    rw [hSetEq]
    ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨t, htNe, hk⟩ => ⟨⟨t.val, hmEqG ▸ t.isLt⟩, fun h => htNe (Fin.ext (show t.val = c from congrArg Fin.val h)), hk⟩, fun ⟨t, htNe, hk⟩ => ⟨⟨t.val, hmEqG.symm ▸ t.isLt⟩, fun h => htNe (Fin.ext (show t.val = c from congrArg Fin.val h)), hk⟩⟩

/-- **Unconditional Single-Pocket Tip Fan Lower Bound (`1 ≤ effFan w`)**:
for EVERY `C4` single-pocket site `w ∈ singlePocketSites D`, its effective outer
fan degree satisfies `1 ≤ physicalEffFan D hT hCore hBnd w` (matching `k302`'s
`1 ≤ gT` domain for `C4` transitions). -/
theorem singlePocket_effFan_ge_one (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {w : Fin D.m} (hw : w ∈ singlePocketSites D) :
    1 ≤ physicalEffFan D hT hCore hBnd w := by
  have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hw).1; have hwSh : w ∈ ShellSites D := (Finset.mem_filter.mp hwP).1; have hwI : w ∈ D.interiorSites := ShellSites_subset_interior D hwSh; have hdeg4 : 4 ≤ siteDegree D w := interior_degree_ge_four D hwI
  have hIntEqDS : neighbors D.center w ∩ D.interiorSites =
      neighbors D.center w ∩ deepShellSites D := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxn, hxI⟩
      have hxNotDeep : x ∉ DeepSites D := fun hxd =>
        (Finset.mem_filter.mp hwP).2 x hxd (mem_neighbors.mp hxn)
      have hxSh : x ∈ ShellSites D := by
        rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shell_union_deep_eq_interior D] at hxI; exact (Finset.mem_union.mp hxI).resolve_right hxNotDeep
      have hxNotPure : x ∉ pureShellSites D := fun hxp =>
        (Finset.mem_filter.mp hw).2 x hxp (mem_neighbors.mp hxn)
      rw [S.shellSites_eq_union.1] at hxSh
      have hxDS : x ∈ deepShellSites D := by
        rw [S.deepShellSites_eq_union]; exact (Finset.mem_union.mp hxSh).resolve_right hxNotPure
      exact ⟨hxn, hxDS⟩
    · rintro ⟨hxn, hxDS⟩
      exact ⟨hxn, ShellSites_subset_interior D (Finset.mem_filter.mp hxDS).1⟩
  have hIntCard : interiorNeighborCount D w = 2 := by
    unfold interiorNeighborCount; rw [hIntEqDS]
    rcases singlePocket_attaches_to_unique_step S hCore hw with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
    · rw [hr, Finset.card_pair (S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))]
    · rw [hr, Finset.card_pair (S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))]
  let P := extractCentralPatchData D hT hCore; obtain ⟨i, hiEq, _⟩ := exists_unique_rimIdx P hwSh
  cases e1Flag with
  | false =>
    have hClean : oooBoundaryEdges D = ∅ := hBnd; have hfan := clean_outer_fan_structure D hT hCore P hClean i; rw [hiEq] at hfan; change 1 ≤ fanDegree D w; omega
  | true =>
    let cd := extractSingleEarCutData D hT hCore P hBnd; have hfan := singleEar_outer_fan_structure D P cd i; rw [hiEq] at hfan
    have hdegEq : siteDegree D w =
        interiorNeighborCount D w + (fanDegree D w + if w = cd.sCut then 1 else 0) + 1 := hfan.1
    change 1 ≤ fanDegree D w + if w = cd.sCut then 1 else 0
    omega

/-- **Generalized Global Telescoping Partition Theorem** for ANY `S: TwoDeepSectorData D bridge`
(including `(TwoDeepSectorData.ofBridge D bridge).swapBoth`). -/
theorem d2_physical_telescoping_partition_of_data (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (W : GlobalDualWeights D) :
    let P := extractCentralPatchData D hT hCore; let geo0 := extractStepGeo0 S hCore hPockets; let geo1 := extractStepGeo1 S hCore hPockets
    let coreAndShellSum : ℝ := (dualFaceWeight W bridge.fX + dualFaceWeight W bridge.fY) + (∑ r : Fin S.a0, (dualFaceWeight W (S.dss0 r) + ∑ f ∈ (geo0 r).sssFaces, dualFaceWeight W f)) + (∑ r : Fin S.a1, (dualFaceWeight W (S.dss1 r) + ∑ f ∈ (geo1 r).sssFaces, dualFaceWeight W f)) + (∑ f ∈ ssoFaces P, dualFaceWeight W f) + (∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s,
        (dualFaceWeight W (boundaryEdgeFace D k) + dualBoundaryWeight W k))
    (oooBoundaryEdges D = ∅ → (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) = coreAndShellSum) ∧
    (∀ cutD : SingleEarCutData D P, (∀ k : Fin D.B, W.wL k = 0) → (∀ k : Fin D.B, W.wR k = 0) → (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) = coreAndShellSum +
          (dualFaceWeight W cutD.fBack + dualCutBoundaryWeight W cutD.kPrev 0 0)) := by
  intro P geo0 geo1 coreAndShellSum; have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have hCentralSum : (∑ f ∈ centralFaces D, dualFaceWeight W f) = (dualFaceWeight W bridge.fX + dualFaceWeight W bridge.fY) + (∑ r : Fin S.a0, (dualFaceWeight W (S.dss0 r) + ∑ f ∈ (geo0 r).sssFaces, dualFaceWeight W f)) + (∑ r : Fin S.a1, (dualFaceWeight W (S.dss1 r) +
        ∑ f ∈ (geo1 r).sssFaces, dualFaceWeight W f)) := by
    let sss0 : Finset D.Face := Finset.univ.biUnion (fun r => (geo0 r).sssFaces); let sss1 : Finset D.Face := Finset.univ.biUnion (fun r => (geo1 r).sssFaces); have hdisj_ports_s0 : Disjoint ({bridge.fX, bridge.fY} : Finset D.Face) bridge.sector0Faces := Finset.disjoint_left.mpr fun f hf h0 => (Finset.mem_sdiff.mp h0).2 hf
    have hdisj_ports_s1 : Disjoint ({bridge.fX, bridge.fY} : Finset D.Face) bridge.sector1Faces := Finset.disjoint_left.mpr fun f hf h1 => (Finset.mem_sdiff.mp h1).2 hf
    have hdisj_s0_s1 : Disjoint bridge.sector0Faces bridge.sector1Faces := by
      rw [Finset.disjoint_left]; intro f h0 h1; rw [← S.dss0_image] at h0; rw [← S.dss1_image] at h1; obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp h0; obtain ⟨r1, _, hEq⟩ := Finset.mem_image.mp h1
      have hd1 : bridge.d1 ∈ (S.dss0 r0).val := by rw [← hEq, S.dss1_val r1]; simp
      rw [S.dss0_val r0, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd1
      rcases hd1 with h | h | h
      · exact bridge.d0_ne_d1 h.symm
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) (h ▸ bridge.d1_mem_deep)
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell _) (h ▸ bridge.d1_mem_deep)
    have hdeep_disj_sss (Ssss : Finset D.Face) (hnd : ∀ f ∈ Ssss, f ∈ nonDeepFaces D) :
        Disjoint (({bridge.fX, bridge.fY} : Finset D.Face) ∪ bridge.sector0Faces ∪ bridge.sector1Faces) Ssss := by
      rw [Finset.disjoint_left]; intro f hfD hfS; have hdis := (Finset.mem_filter.mp (hnd f hfS)).2; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hfD
      rcases hfD with ((rfl | rfl) | h0) | h1
      · exact Finset.disjoint_left.mp hdis (by rw [bridge.fX_val]; simp) bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (by rw [bridge.fY_val]; simp) bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp (Finset.mem_sdiff.mp h0).1).2 bridge.d0_mem_deep
      · exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 bridge.d1_mem_deep
    have hnd0 : ∀ f ∈ sss0, f ∈ nonDeepFaces D := fun f hf => by
      obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hf; exact (geo0 r).sssFaces_nonDeep f hfr
    have hnd1 : ∀ f ∈ sss1, f ∈ nonDeepFaces D := fun f hf => by
      obtain ⟨r, _, hfr⟩ := Finset.mem_biUnion.mp hf; exact (geo1 r).sssFaces_nonDeep f hfr
    rw [hpart.2.2.2.2.2.2.2.2.2, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdeep_disj_sss sss1 hnd1, hpart.2.2.2.2.2.2.2.2.1⟩), Finset.sum_union (hdeep_disj_sss sss0 hnd0), Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ports_s1, hdisj_s0_s1⟩), Finset.sum_union hdisj_ports_s0, Finset.sum_pair bridge.fX_ne_fY, ← S.dss0_image, Finset.sum_image (fun a _ b _ h => S.dss0_inj h),
      ← S.dss1_image, Finset.sum_image (fun a _ b _ h => S.dss1_inj h),
      Finset.sum_biUnion hpart.2.2.2.2.2.2.1,
      Finset.sum_biUnion hpart.2.2.2.2.2.2.2.1,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hsoo := sum_sooFaces_by_shell D W (P := P)
  constructor
  · intro hClean; have hfp := clean_face_partition D hT hCore P hClean
    have hFaceAll : (∑ f : D.Face, dualFaceWeight W f) = (∑ f ∈ centralFaces D, dualFaceWeight W f) + (∑ f ∈ ssoFaces P, dualFaceWeight W f) +
        (∑ f ∈ sooFacesClean D, dualFaceWeight W f) := by
      rw [← hfp.2.2.2, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hfp.2.1, hfp.2.2.1⟩), Finset.sum_union hfp.1]
    have hso := hsoo.1 hClean; dsimp only [coreAndShellSum]; linarith [hFaceAll, hCentralSum, hso]
  · intro cutD hwL0 hwR0
    have hFullEq : (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) =
        2 * Real.pi * W.L + 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
      have h := global_telescoping_conservation D hT.1 W
      have hpsi0 : (∑ k : Fin D.B, (W.wL k + W.wR (ownerPrev D k)) *
          (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hwL0 k, hwR0 (ownerPrev D k)]; ring
      linarith
    have hExcEq : (∑ f ∈ (Finset.univ : Finset D.Face).erase cutD.fEar, dualFaceWeight W f) + (∑ k ∈ cutD.ordBnd, dualBoundaryWeight W k) + dualCutBoundaryWeight W cutD.kPrev 0 0 =
        2 * Real.pi * W.L + 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) := by
      have h := excised_ear_telescoping_conservation D hT.1 cutD.isSingle.1 W 0 0
      dsimp only at h
      rw [← cutD.kPrev_eq, ← cutD.fEar_eq, ← cutD.ordBnd_eq] at h
      have hpsi0 : (∑ k ∈ (Finset.univ : Finset (Fin D.B)).erase cutD.kEar, excisedPsiCoeff W cutD.kEar 0 0 k *
            (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by unfold excisedPsiCoeff; split_ifs <;> simp [hwL0, hwR0]
      linarith
    have hEraseEq : (Finset.univ : Finset D.Face).erase cutD.fEar =
        centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO ∪ {cutD.fBack} := by
      ext f
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro hne
        have hm : f ∈ centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO ∪ {cutD.fEar} ∪ {cutD.fBack} := by rw [cutD.face_partition_univ]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_singleton] at hm
        rcases hm with ((((h1 | h2) | h3) | h4) | h5)
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inr h3)
        · exact (hne h4).elim
        · exact Or.inr h5
      · rintro (((h1 | h2) | h3) | rfl)
        · exact fun h => cutD.fEar_not_in_three (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact fun h => cutD.fEar_not_in_three (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h2))
        · exact fun h => cutD.fEar_not_in_three (h ▸ Finset.mem_union_right _ h3)
        · exact cutD.fBack_ne_fEar
    have hfBackNot3 : cutD.fBack ∉ centralFaces D ∪ ssoFaces P ∪ cutD.ordSOO := fun hm =>
      cutD.fBack_not_in_four (Finset.mem_union_left _ hm)
    have hFaceExc : (∑ f ∈ (Finset.univ : Finset D.Face).erase cutD.fEar, dualFaceWeight W f) = (∑ f ∈ centralFaces D, dualFaceWeight W f) + (∑ f ∈ ssoFaces P, dualFaceWeight W f) + (∑ f ∈ cutD.ordSOO, dualFaceWeight W f) +
        dualFaceWeight W cutD.fBack := by
      rw [hEraseEq, Finset.sum_union (Finset.disjoint_singleton_right.mpr hfBackNot3), Finset.sum_union (Finset.disjoint_union_left.mpr ⟨cutD.disj_central_ord, cutD.disj_sso_ord⟩), Finset.sum_union cutD.disj_central_sso, Finset.sum_singleton]
    have hso := hsoo.2 cutD; dsimp only [coreAndShellSum]; linarith [hFullEq, hExcEq, hFaceExc, hCentralSum, hso]

/-! ### Per-Step Rim Vertices, `SSO` Face Extraction & Cyclic Rim Bijection -/

private theorem pureShell_oppApex_deepShell_neighbors {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) {u v w : Fin D.m} (hu : u ∈ deepShellSites D) (hv : v ∈ deepShellSites D) (hw : w ∈ pureShellSites D) (huv : u ≠ v) (huw : VoronoiAdjacent D.center u w) (hvw : VoronoiAdjacent D.center v w) :
    neighbors D.center w ∩ deepShellSites D = {u, v} := by
  let E := neighbors D.center w ∩ deepShellSites D
  have hsub : ({u, v} : Finset (Fin D.m)) ⊆ E := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr huw.symm, hu⟩
    · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hvw.symm, hv⟩
  have hClique : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.CoreConsecutive S x y := by
    intro x hx y hy hxy; have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm; have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hy).1
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
    exact DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.no_pureShell_path_between_nonconsecutive_core S [x, w, y] (by simp) hnd (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1
        exact hw)
      (fun i hi => by
        simp at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hxw
        · exact hwy)
  have hle2 : E.card ≤ 2 := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.coreConsecutive_clique_card_le_two S Finset.inter_subset_right hClique; exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; exact hle2)).symm

/-- Structured per-step rim & `SSO`/`SSS` data for one sector step `(u, v)` with
deep face `fDss` (`(u, v) ∈ directedEdges fDss`). Packages exact ordered pocket
vertices `(sA, sB)` (in CCW rim order from `u` to `v`), exact `SSS` faces with
orientations, and exact consecutive rim indices on `P: Data D.center D.interiorSites`. -/
structure D2StepRimData (D : RadialStrictVoronoiCover 30 radius)
    (P : Data D.center D.interiorSites) (u v : Fin D.m) (fDss : D.Face)
    (geo : D2StepGeometry D u v fDss) where
  iStart : Fin P.size
  vStart_eq : P.vertex iStart = u
  vEnd_eq : P.vertex ((finRotate P.size)^[1 + blockEarDelta geo.kind] iStart) = v
  tipA : Fin D.m
  tipB : Fin D.m
  fSss1 : D.Face
  fSss2 : D.Face
  c2_rim : geo.kind = .c2 →
    P.outsideFace iStart = geo.oppFace
  c4_rim : geo.kind = .c4 →
    tipA = geo.oppApex ∧
    P.vertex (finRotate P.size iStart) = tipA ∧
    fSss1 = geo.oppFace ∧
    directedEdges (positiveTriangle fSss1) = {(v, u), (u, tipA), (tipA, v)}
  c6_rim : ∀ diag : Bool, geo.kind = .c6 diag →
    tipA ∈ pureShellSites D ∧ tipB ∈ pureShellSites D ∧ tipA ≠ tipB ∧
    geo.pocketSites = {tipA, tipB} ∧
    P.vertex (finRotate P.size iStart) = tipA ∧
    P.vertex ((finRotate P.size)^[2] iStart) = tipB ∧
    fSss1 ≠ fSss2 ∧ geo.sssFaces = {fSss1, fSss2} ∧
    (diag = false →
      fSss1.val = {u, v, tipB} ∧ fSss2.val = {u, tipA, tipB} ∧
      directedEdges (positiveTriangle fSss1) = {(v, u), (u, tipB), (tipB, v)} ∧
      directedEdges (positiveTriangle fSss2) = {(tipB, u), (u, tipA), (tipA, tipB)}) ∧
    (diag = true →
      fSss1.val = {u, v, tipA} ∧ fSss2.val = {v, tipA, tipB} ∧
      directedEdges (positiveTriangle fSss1) = {(v, u), (u, tipA), (tipA, v)} ∧
      directedEdges (positiveTriangle fSss2) = {(v, tipA), (tipA, tipB), (tipB, v)})

private theorem twin_face_of_interior_directed_edge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {f : D.Face} {a b : Fin D.m} (haI : a ∈ D.interiorSites) (hab : (a, b) ∈ directedEdges (positiveTriangle f)) : ∃ (f' : D.Face) (c : Fin D.m), f' ≠ f ∧ f'.val = {a, b, c} ∧ (b, a) ∈ directedEdges (positiveTriangle f') ∧
      c ≠ a ∧ c ≠ b ∧ VoronoiAdjacent D.center a c ∧ VoronoiAdjacent D.center b c := by
  have hown := directed_edge_owners D.normalizedCover f hab; have hne : a ≠ b := hown.choose_spec.2.2.2.1; obtain ⟨f', hf'ne, hf'a, hf'b⟩ := interior_edge_second_face_of_mem D haI f hown.choose_spec.2.1 hown.choose_spec.2.2.1 hne
  have hor := (directed_or_swap_iff _ (positiveTriangle f') (positiveTriangle_valid D.normalizedCover f') a b).mpr ⟨hne, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
  have hrev : (b, a) ∈ directedEdges (positiveTriangle f') := hor.resolve_left fun hfor => hf'ne (directed_edge_unique D.normalizedCover f' f (a, b) hfor hab); have hown' := directed_edge_owners D.normalizedCover f' hrev; let c := hown'.choose; have hcs := hown'.choose_spec; have hac : a ≠ c := hcs.2.2.2.2.1; have hbc : b ≠ c := hcs.2.2.2.2.2.1
  have hf'val : f'.val = {a, b, c} := face_vertices_of_three D.normalizedCover f' hne hac hbc hf'a hf'b hcs.1; exact ⟨f', c, hf'ne, hf'val, hrev, hac.symm, hbc.symm, adjacent_of_face D f' hac hf'a hcs.1, adjacent_of_face D f' hbc hf'b hcs.1⟩

private theorem c6_false_rim_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {u v : Fin D.m} {fDss : D.Face} (huDS : u ∈ deepShellSites D) (hvDS : v ∈ deepShellSites D) (huv : u ≠ v) (g : D2StepGeometry D u v fDss)
    (hOppDir : directedEdges (positiveTriangle g.oppFace) = {(v, u), (u, g.oppApex), (g.oppApex, v)}) (w' : Fin D.m) (hwP : g.oppApex ∈ pureShellSites D) (hw'P : w' ∈ pureShellSites D) (f2 : D.Face) (hf2Val : f2.val = {u, w', g.oppApex}) (hf2Dir : directedEdges (positiveTriangle f2) = {(g.oppApex, u), (u, w'), (w', g.oppApex)}) (hside1 : neighbors D.center w' ∩ deepShellSites D = {u})
    (hwDS : neighbors D.center g.oppApex ∩ deepShellSites D = {u, v}) (hDblPure : neighbors D.center g.oppApex ∩ pureShellSites D = {w'} ∧ neighbors D.center w' ∩ pureShellSites D = {g.oppApex}) :
    let P := extractCentralPatchData D hT hCore
    ∃ iL : Fin P.size, P.vertex iL = u ∧ P.vertex (finRotate P.size iL) = w' ∧ P.vertex (finRotate P.size (finRotate P.size iL)) = g.oppApex ∧
      P.vertex (finRotate P.size (finRotate P.size (finRotate P.size iL))) = v := by
  intro P; have huI : u ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1; have hvI : v ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hvDS).1; have hwI : g.oppApex ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hwP).1; have hw'I : w' ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hw'P).1
  have hshEq : ShellSites D = deepShellSites D ∪ pureShellSites D := by rw [S.shellSites_eq_union.1, S.deepShellSites_eq_union]
  obtain ⟨fL, oL, hfLne, hfLval, hfLrev, hoLu, _, _, hadjL2⟩ := twin_face_of_interior_directed_edge D huI (show (u, w') ∈ directedEdges (positiveTriangle f2) by
        rw [hf2Dir]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hoLB : oL ∈ BoundarySites D := by
    rcases site_trichotomy D oL with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oL ∈ neighbors D.center w' ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjL2, hDS⟩; rw [hside1, Finset.mem_singleton] at hm; exact hoLu hm
      · have hm : oL ∈ neighbors D.center w' ∩ pureShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjL2, hP⟩; rw [hDblPure.2, Finset.mem_singleton] at hm; exact hfLne (Subtype.ext (by rw [hfLval, hf2Val, hm]))
    · exact ((Finset.mem_filter.mp hw'P).2 oL hD hadjL2).elim
  obtain ⟨fM, oM, hfMne, hfMval, hfMrev, _, hoMw, hadjM1, _⟩ := twin_face_of_interior_directed_edge D hw'I (show (w', g.oppApex) ∈ directedEdges (positiveTriangle f2) by
        rw [hf2Dir]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hoMB : oM ∈ BoundarySites D := by
    rcases site_trichotomy D oM with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oM ∈ neighbors D.center w' ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjM1, hDS⟩; rw [hside1, Finset.mem_singleton] at hm
        exact hfMne (Subtype.ext (by
          rw [hfMval, hf2Val, hm]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      · have hm : oM ∈ neighbors D.center w' ∩ pureShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjM1, hP⟩; rw [hDblPure.2, Finset.mem_singleton] at hm; exact hoMw hm
    · exact ((Finset.mem_filter.mp hw'P).2 oM hD hadjM1).elim
  obtain ⟨fR, oR, hfRne, hfRval, hfRrev, _, hoRv, hadjR1, hadjR2⟩ := twin_face_of_interior_directed_edge D hwI (show (g.oppApex, v) ∈ directedEdges (positiveTriangle g.oppFace) by
        rw [hOppDir]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hoRB : oR ∈ BoundarySites D := by
    rcases site_trichotomy D oR with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oR ∈ neighbors D.center g.oppApex ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjR1, hDS⟩; rw [hwDS, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hfRne (Subtype.ext (by
            rw [hfRval, g.oppFace_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        · exact hoRv rfl
      · have hm : oR ∈ neighbors D.center g.oppApex ∩ pureShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjR1, hP⟩; rw [hDblPure.1, Finset.mem_singleton] at hm; have hvIn : v ∈ neighbors D.center w' ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hm ▸ hadjR2).symm, hvDS⟩; rw [hside1, Finset.mem_singleton] at hvIn; exact huv hvIn.symm
    · exact ((Finset.mem_filter.mp hwP).2 oR hD hadjR1).elim
  obtain ⟨iL, _, hL1, hL2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd huI hw'I hoLB hfLval hfLrev; obtain ⟨iM, _, hM1, hM2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd hw'I hwI hoMB hfMval hfMrev; obtain ⟨iR, _, hR1, hR2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd hwI hvI hoRB hfRval hfRrev
  have hiMEq : iM = finRotate P.size iL := P.vertex.injective (hM1.trans hL2.symm); have hiREq : iR = finRotate P.size iM := P.vertex.injective (hR1.trans hM2.symm); exact ⟨iL, hL1, hL2, hiMEq ▸ hM2, hiMEq ▸ hiREq ▸ hR2⟩

private theorem c6_true_rim_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {u v : Fin D.m} {fDss : D.Face} (huDS : u ∈ deepShellSites D) (hvDS : v ∈ deepShellSites D) (huv : u ≠ v) (g : D2StepGeometry D u v fDss)
    (hOppDir : directedEdges (positiveTriangle g.oppFace) = {(v, u), (u, g.oppApex), (g.oppApex, v)}) (w' : Fin D.m) (hwP : g.oppApex ∈ pureShellSites D) (hw'P : w' ∈ pureShellSites D) (f2 : D.Face) (hf2Val : f2.val = {v, g.oppApex, w'}) (hf2Dir : directedEdges (positiveTriangle f2) = {(v, g.oppApex), (g.oppApex, w'), (w', v)}) (hside1 : neighbors D.center w' ∩ deepShellSites D = {v})
    (hwDS : neighbors D.center g.oppApex ∩ deepShellSites D = {u, v}) (hDblPure : neighbors D.center g.oppApex ∩ pureShellSites D = {w'} ∧ neighbors D.center w' ∩ pureShellSites D = {g.oppApex}) :
    let P := extractCentralPatchData D hT hCore
    ∃ iL : Fin P.size, P.vertex iL = u ∧ P.vertex (finRotate P.size iL) = g.oppApex ∧ P.vertex (finRotate P.size (finRotate P.size iL)) = w' ∧
      P.vertex (finRotate P.size (finRotate P.size (finRotate P.size iL))) = v := by
  intro P; have huI : u ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1; have hvI : v ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hvDS).1; have hwI : g.oppApex ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hwP).1; have hw'I : w' ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hw'P).1
  have hshEq : ShellSites D = deepShellSites D ∪ pureShellSites D := by rw [S.shellSites_eq_union.1, S.deepShellSites_eq_union]
  obtain ⟨fL, oL, hfLne, hfLval, hfLrev, hoLu, _, hadjL1, hadjL2⟩ := twin_face_of_interior_directed_edge D huI (show (u, g.oppApex) ∈ directedEdges (positiveTriangle g.oppFace) by
        rw [hOppDir]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hoLB : oL ∈ BoundarySites D := by
    rcases site_trichotomy D oL with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oL ∈ neighbors D.center g.oppApex ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjL2, hDS⟩; rw [hwDS, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hoLu rfl
        · exact hfLne (Subtype.ext (by
            rw [hfLval, g.oppFace_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      · have hm : oL ∈ neighbors D.center g.oppApex ∩ pureShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjL2, hP⟩; rw [hDblPure.1, Finset.mem_singleton] at hm; have huIn : u ∈ neighbors D.center w' ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hm ▸ hadjL1).symm, huDS⟩; rw [hside1, Finset.mem_singleton] at huIn; exact huv huIn
    · exact ((Finset.mem_filter.mp hwP).2 oL hD hadjL2).elim
  obtain ⟨fM, oM, hfMne, hfMval, hfMrev, hoMw, _, _, hadjM2⟩ := twin_face_of_interior_directed_edge D hwI (show (g.oppApex, w') ∈ directedEdges (positiveTriangle f2) by
        rw [hf2Dir]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hoMB : oM ∈ BoundarySites D := by
    rcases site_trichotomy D oM with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oM ∈ neighbors D.center w' ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjM2, hDS⟩; rw [hside1, Finset.mem_singleton] at hm
        exact hfMne (Subtype.ext (by
          rw [hfMval, hf2Val, hm]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      · have hm : oM ∈ neighbors D.center w' ∩ pureShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjM2, hP⟩; rw [hDblPure.2, Finset.mem_singleton] at hm; exact hoMw hm
    · exact ((Finset.mem_filter.mp hw'P).2 oM hD hadjM2).elim
  obtain ⟨fR, oR, hfRne, hfRval, hfRrev, _, hoRv, hadjR1, _⟩ := twin_face_of_interior_directed_edge D hw'I (show (w', v) ∈ directedEdges (positiveTriangle f2) by
        rw [hf2Dir]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hoRB : oR ∈ BoundarySites D := by
    rcases site_trichotomy D oR with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oR ∈ neighbors D.center w' ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjR1, hDS⟩; rw [hside1, Finset.mem_singleton] at hm; exact hoRv hm
      · have hm : oR ∈ neighbors D.center w' ∩ pureShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjR1, hP⟩; rw [hDblPure.2, Finset.mem_singleton] at hm
        exact hfRne (Subtype.ext (by
          rw [hfRval, hf2Val, hm]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
    · exact ((Finset.mem_filter.mp hw'P).2 oR hD hadjR1).elim
  obtain ⟨iL, _, hL1, hL2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd huI hwI hoLB hfLval hfLrev; obtain ⟨iM, _, hM1, hM2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd hwI hw'I hoMB hfMval hfMrev; obtain ⟨iR, _, hR1, hR2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd hw'I hvI hoRB hfRval hfRrev
  have hiMEq : iM = finRotate P.size iL := P.vertex.injective (hM1.trans hL2.symm); have hiREq : iR = finRotate P.size iM := P.vertex.injective (hR1.trans hM2.symm); exact ⟨iL, hL1, hL2, hiMEq ▸ hM2, hiMEq ▸ hiREq ▸ hR2⟩

private theorem c4_rim_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {u v : Fin D.m} {fDss : D.Face} (huDS : u ∈ deepShellSites D) (hvDS : v ∈ deepShellSites D) (huv : u ≠ v) (g : D2StepGeometry D u v fDss)
    (hOppDir : directedEdges (positiveTriangle g.oppFace) = {(v, u), (u, g.oppApex), (g.oppApex, v)}) (hSingle : g.oppApex ∈ singlePocketSites D) :
    let P := extractCentralPatchData D hT hCore
    ∃ iL : Fin P.size, P.vertex iL = u ∧ P.vertex (finRotate P.size iL) = g.oppApex ∧
      P.vertex (finRotate P.size (finRotate P.size iL)) = v := by
  intro P; have huI : u ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1; have hvI : v ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hvDS).1
  have hshEq : ShellSites D = deepShellSites D ∪ pureShellSites D := by rw [S.shellSites_eq_union.1, S.deepShellSites_eq_union]
  have hsTP : g.oppApex ∈ pureShellSites D := (Finset.mem_filter.mp hSingle).1; have hsTI : g.oppApex ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hsTP).1; have hsTnoDeep : ∀ d ∈ DeepSites D, ¬ VoronoiAdjacent D.center g.oppApex d := (Finset.mem_filter.mp hsTP).2; have hsTnoPure : ∀ p ∈ pureShellSites D, ¬ VoronoiAdjacent D.center g.oppApex p := (Finset.mem_filter.mp hSingle).2
  have hsTDS : neighbors D.center g.oppApex ∩ deepShellSites D = {u, v} := by
    have huT : VoronoiAdjacent D.center u g.oppApex := adjacent_of_face D g.oppFace (fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS (h ▸ hsTP)) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
    have hvT : VoronoiAdjacent D.center v g.oppApex := adjacent_of_face D g.oppFace (fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS (h ▸ hsTP)) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]); exact pureShell_oppApex_deepShell_neighbors S huDS hvDS hsTP huv huT hvT
  obtain ⟨fL, oL, hfLne, hfLval, hfLrev, hoLu, _, _, hadjL2⟩ := twin_face_of_interior_directed_edge D huI (show (u, g.oppApex) ∈ directedEdges (positiveTriangle g.oppFace) by
        rw [hOppDir]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hoLB : oL ∈ BoundarySites D := by
    rcases site_trichotomy D oL with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oL ∈ neighbors D.center g.oppApex ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjL2, hDS⟩; rw [hsTDS, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hoLu rfl
        · exact hfLne (Subtype.ext (by
            rw [hfLval, g.oppFace_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      · exact hsTnoPure oL hP hadjL2
    · exact (hsTnoDeep oL hD hadjL2).elim
  obtain ⟨fR, oR, hfRne, hfRval, hfRrev, _, hoRv, hadjR1, _⟩ := twin_face_of_interior_directed_edge D hsTI (show (g.oppApex, v) ∈ directedEdges (positiveTriangle g.oppFace) by
        rw [hOppDir]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hoRB : oR ∈ BoundarySites D := by
    rcases site_trichotomy D oR with hB | hSh | hD
    · exact hB
    · exfalso; rw [hshEq] at hSh
      rcases Finset.mem_union.mp hSh with hDS | hP
      · have hm : oR ∈ neighbors D.center g.oppApex ∩ deepShellSites D := Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjR1, hDS⟩; rw [hsTDS, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hfRne (Subtype.ext (by
            rw [hfRval, g.oppFace_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        · exact hoRv rfl
      · exact hsTnoPure oR hP hadjR1
    · exact (hsTnoDeep oR hD hadjR1).elim
  obtain ⟨iL, _, hL1, hL2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd huI hsTI hoLB hfLval hfLrev; obtain ⟨iR, _, hR1, hR2, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd hsTI hvI hoRB hfRval hfRrev; have hiREq : iR = finRotate P.size iL := P.vertex.injective (hR1.trans hL2.symm); exact ⟨iL, hL1, hL2, hiREq ▸ hR2⟩

private theorem stepRimData_c6_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {u v : Fin D.m} {fDss : D.Face} (huDS : u ∈ deepShellSites D) (hvDS : v ∈ deepShellSites D) (huv : u ≠ v) (g : D2StepGeometry D u v fDss)
    (hOppDir : directedEdges (positiveTriangle g.oppFace) = {(v, u), (u, g.oppApex), (g.oppApex, v)}) (diag : Bool) (hk : g.kind = .c6 diag) :
    Nonempty (D2StepRimData D (extractCentralPatchData D hT hCore) u v fDss g) := by
  obtain ⟨w', hw'P, f2, h6⟩ := g.c6_spec diag hk; have hwP : g.oppApex ∈ pureShellSites D := g.pocketSites_sub (by rw [h6.2.2.1]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or])
  have hwDS : neighbors D.center g.oppApex ∩ deepShellSites D = {u, v} := by
    have huw : VoronoiAdjacent D.center u g.oppApex := adjacent_of_face D g.oppFace (fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS (h ▸ hwP)) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
    have hvw : VoronoiAdjacent D.center v g.oppApex := adjacent_of_face D g.oppFace (fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS (h ▸ hwP)) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) (by rw [g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]); exact pureShell_oppApex_deepShell_neighbors S huDS hvDS hwP huv huw hvw
  have hDblPure : neighbors D.center g.oppApex ∩ pureShellSites D = {w'} ∧
      neighbors D.center w' ∩ pureShellSites D = {g.oppApex} := by
    obtain ⟨_, a1, a2, _, _, _, hpair, hn1, hn2⟩ := Finset.mem_filter.mp h6.2.1
    have hmW : g.oppApex ∈ ({a1, a2} : Finset (Fin D.m)) := by rw [← hpair]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
    have hmW' : w' ∈ ({a1, a2} : Finset (Fin D.m)) := by rw [← hpair]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmW hmW'
    rcases hmW with hW1 | hW2 <;> rcases hmW' with hW'1 | hW'2
    · exact (h6.1 (hW1.trans hW'1.symm)).elim
    · rw [hW1, hW'2]; exact ⟨hn1, hn2⟩
    · rw [hW2, hW'1]; exact ⟨hn2, hn1⟩
    · exact (h6.1 (hW2.trans hW'2.symm)).elim
  cases hdg : diag with
  | false =>
    have hside := h6.2.2.2.2.2.1 hdg
    have hf2Val : f2.val = {u, w', g.oppApex} := by rw [hside.2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hf2Rev : (g.oppApex, u) ∈ directedEdges (positiveTriangle f2) := by
      have hwu : g.oppApex ≠ u := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 huDS (h ▸ hwP)
      have hor := (directed_or_swap_iff _ (positiveTriangle f2) (positiveTriangle_valid D.normalizedCover f2) u g.oppApex).mpr ⟨hwu.symm, by rw [positiveTriangle_vertices, hf2Val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or],
          by rw [positiveTriangle_vertices, hf2Val]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩
      exact hor.resolve_left fun hfor =>
        h6.2.2.2.1 (directed_edge_unique D.normalizedCover f2 g.oppFace (u, g.oppApex) hfor (by rw [hOppDir]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    have hf2Dir : directedEdges (positiveTriangle f2) =
        {(g.oppApex, u), (u, w'), (w', g.oppApex)} :=
      directedEdges_of_pair D (by rw [hf2Val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hf2Rev
    obtain ⟨iL, hiL1, hiL2, hiL3, hiL4⟩ := c6_false_rim_exists D hT S hCore hBnd huDS hvDS huv g hOppDir w' hwP hw'P f2 hf2Val hf2Dir hside.1 hwDS hDblPure
    exact ⟨{
      iStart := iL
      vStart_eq := hiL1
      vEnd_eq := by
        simp only [hk, blockEarDelta, Function.iterate_succ_apply', Function.iterate_zero_apply]; exact hiL4
      tipA := w'
      tipB := g.oppApex
      fSss1 := g.oppFace
      fSss2 := f2
      c2_rim := fun h => by rw [hk] at h; cases h
      c4_rim := fun h => by rw [hk] at h; cases h
      c6_rim := fun d hd => by
        have hdF : d = false := by rw [hk, hdg] at hd; injection hd with h; exact h.symm
        subst hdF
        refine ⟨hw'P, hwP, h6.1.symm, by rw [h6.2.2.1, Finset.pair_comm], hiL2,
          by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; exact hiL3,
          h6.2.2.2.1.symm, h6.2.2.2.2.1,
          (fun _ => ⟨g.oppFace_val, hf2Val, hOppDir, hf2Dir⟩), (fun h => by cases h)⟩
    }⟩
  | true =>
    have hside := h6.2.2.2.2.2.2 hdg; have hf2Val : f2.val = {v, g.oppApex, w'} := hside.2
    have hf2Rev : (v, g.oppApex) ∈ directedEdges (positiveTriangle f2) := by
      have hwv : g.oppApex ≠ v := fun h => Finset.disjoint_left.mp S.shellSites_eq_union.2 hvDS (h ▸ hwP)
      have hor := (directed_or_swap_iff _ (positiveTriangle f2) (positiveTriangle_valid D.normalizedCover f2) g.oppApex v).mpr ⟨hwv, by rw [positiveTriangle_vertices, hf2Val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
          by rw [positiveTriangle_vertices, hf2Val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]⟩
      exact hor.resolve_left fun hfor =>
        h6.2.2.2.1 (directed_edge_unique D.normalizedCover f2 g.oppFace (g.oppApex, v) hfor (by rw [hOppDir]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]))
    have hf2Dir : directedEdges (positiveTriangle f2) =
        {(v, g.oppApex), (g.oppApex, w'), (w', v)} :=
      directedEdges_of_pair D hf2Val hf2Rev
    obtain ⟨iL, hiL1, hiL2, hiL3, hiL4⟩ := c6_true_rim_exists D hT S hCore hBnd huDS hvDS huv g hOppDir w' hwP hw'P f2 hf2Val hf2Dir hside.1 hwDS hDblPure
    exact ⟨{
      iStart := iL
      vStart_eq := hiL1
      vEnd_eq := by
        simp only [hk, blockEarDelta, Function.iterate_succ_apply', Function.iterate_zero_apply]; exact hiL4
      tipA := g.oppApex
      tipB := w'
      fSss1 := g.oppFace
      fSss2 := f2
      c2_rim := fun h => by rw [hk] at h; cases h
      c4_rim := fun h => by rw [hk] at h; cases h
      c6_rim := fun d hd => by
        have hdT : d = true := by rw [hk, hdg] at hd; injection hd with h; exact h.symm
        subst hdT
        refine ⟨hwP, hw'P, h6.1, h6.2.2.1, hiL2,
          by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; exact hiL3,
          h6.2.2.2.1.symm, h6.2.2.2.2.1,
          (fun h => by cases h), (fun _ => ⟨g.oppFace_val, hf2Val, hOppDir, hf2Dir⟩)⟩
    }⟩

/-- Unconditional existence of `D2StepRimData` for ANY `D2StepGeometry D u v fDss`. -/
theorem stepRimData_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {u v : Fin D.m} {fDss : D.Face} (huDS : u ∈ deepShellSites D) (hvDS : v ∈ deepShellSites D) (huv : u ≠ v) (hDssEdge : (u, v) ∈ directedEdges (positiveTriangle fDss))
    (g : D2StepGeometry D u v fDss) :
    Nonempty (D2StepRimData D (extractCentralPatchData D hT hCore) u v fDss g) := by
  have huI : u ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1; have hvI : v ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hvDS).1
  have hOppRev : (v, u) ∈ directedEdges (positiveTriangle g.oppFace) := by
    have hor := (directed_or_swap_iff _ (positiveTriangle g.oppFace) (positiveTriangle_valid D.normalizedCover g.oppFace) u v).mpr ⟨huv, by rw [positiveTriangle_vertices, g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or],
        by rw [positiveTriangle_vertices, g.oppFace_val]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
    exact hor.resolve_left fun hfor =>
      g.oppFace_ne (directed_edge_unique D.normalizedCover g.oppFace fDss (u, v) hfor hDssEdge)
  have hOppDir : directedEdges (positiveTriangle g.oppFace) =
      {(v, u), (u, g.oppApex), (g.oppApex, v)} := by
    have hval' : g.oppFace.val = {v, u, g.oppApex} := by rw [g.oppFace_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact directedEdges_of_pair D hval' hOppRev
  cases hk : g.kind with
  | c2 =>
    have hc2 := g.c2_spec hk; obtain ⟨i0, hi0F, hi0Start, hi0End, _⟩ := mem_ssoFaces_of_directed_edge_boundary D hT hCore hBnd huI hvI hc2.1 g.oppFace_val hOppRev
    exact ⟨{
      iStart := i0
      vStart_eq := hi0Start
      vEnd_eq := by
        simp only [hk, blockEarDelta, Nat.add_zero, Function.iterate_one]; exact hi0End
      tipA := u
      tipB := v
      fSss1 := g.oppFace
      fSss2 := g.oppFace
      c2_rim := fun _ => hi0F.symm
      c4_rim := fun h => by rw [hk] at h; cases h
      c6_rim := fun _ h => by rw [hk] at h; cases h
    }⟩
  | c4 =>
    have hc4 := g.c4_spec hk; obtain ⟨iL, hiL1, hiL2, hiL3⟩ := c4_rim_exists D hT S hCore hBnd huDS hvDS huv g hOppDir hc4.1
    exact ⟨{
      iStart := iL
      vStart_eq := hiL1
      vEnd_eq := by
        simp only [hk, blockEarDelta, Function.iterate_succ_apply', Function.iterate_zero_apply]; exact hiL3
      tipA := g.oppApex
      tipB := v
      fSss1 := g.oppFace
      fSss2 := g.oppFace
      c2_rim := fun h => by rw [hk] at h; cases h
      c4_rim := fun _ => ⟨rfl, hiL2, rfl, hOppDir⟩
      c6_rim := fun _ h => by rw [hk] at h; cases h
    }⟩
  | c6 diag =>
    exact stepRimData_c6_exists D hT S hCore hBnd huDS hvDS huv g hOppDir diag hk

/-- Unconditional per-step rim & `SSO` extractor for any sector `0` step `r: Fin S.a0`. -/
def extractStepRimData0 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (r : Fin S.a0) : D2StepRimData D (extractCentralPatchData D hT hCore)
      (S.core0 r.castSucc) (S.core0 r.succ) (S.dss0 r)
      (extractStepGeo0 S hCore hPockets r) :=
  Classical.choice (stepRimData_exists D hT S hCore hBnd (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩) (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩)
    (S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))
    (S.dss0_edge r) (extractStepGeo0 S hCore hPockets r))

/-- Symmetric per-step rim & `SSO` extractor for sector `1` step `r: Fin S.a1`. -/
def extractStepRimData1 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (r : Fin S.a1) : D2StepRimData D (extractCentralPatchData D hT hCore)
      (S.core1 r.castSucc) (S.core1 r.succ) (S.dss1 r)
      (extractStepGeo1 S hCore hPockets r) :=
  extractStepRimData0 D hT S.swapBoth hCore hPockets hBnd r

/-! ### Full Rim-Cycle Bijection, `SSO` Partition, `ShellSites` Sum & Owner-Step Progression -/

private theorem finRotate_iterate_val {n : ℕ} (i : Fin n) (t : ℕ) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem finRotate_iterate_inj_lt {n : ℕ} (i : Fin n) {t1 t2 : ℕ} (ht1 : t1 < n) (ht2 : t2 < n)
    (hEq : (finRotate n)^[t1] i = (finRotate n)^[t2] i) : t1 = t2 := by
  have hv := congrArg Fin.val hEq; rw [finRotate_iterate_val, finRotate_iterate_val] at hv; have hi := i.isLt
  have h1 : (i.val + t1) % n = if i.val + t1 < n then i.val + t1 else i.val + t1 - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · conv_lhs => rw [show i.val + t1 = (i.val + t1 - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i.val + t2) % n = if i.val + t2 < n then i.val + t2 else i.val + t2 - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · conv_lhs => rw [show i.val + t2 = (i.val + t2 - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at hv
  split_ifs at hv <;> omega

private theorem finRotate_iterate_range_eq_univ {n : ℕ} (i : Fin n) :
    (Finset.range n).image (fun t => (finRotate n)^[t] i) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (fun a ha b hb h =>
    finRotate_iterate_inj_lt i (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h),
    Finset.card_range, Fintype.card_fin]

/-- Cumulative rim offset before step `k` in sector `0`. -/
def rimOff0 {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (k : ℕ) : ℕ :=
  ∑ r : Fin S.a0, if r.val < k then 1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind else 0

/-- Cumulative rim offset before step `k` in sector `1`. -/
def rimOff1 {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (k : ℕ) : ℕ :=
  ∑ r : Fin S.a1, if r.val < k then 1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind else 0

theorem rimOff0_zero {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) :
    rimOff0 S hCore hPockets 0 = 0 := by
  simp [rimOff0]

theorem rimOff0_succ {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (r : Fin S.a0) : rimOff0 S hCore hPockets (r.val + 1) =
      rimOff0 S hCore hPockets r.val + (1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind) := by
  unfold rimOff0; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]; simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, add_zero]; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : j.val < r.val + 1 ↔ j.val < r.val := by omega
  simp [hiff]

theorem rimOff1_zero {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) :
    rimOff1 S hCore hPockets 0 = 0 := by
  simp [rimOff1]

theorem rimOff1_succ {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (r : Fin S.a1) : rimOff1 S hCore hPockets (r.val + 1) =
      rimOff1 S hCore hPockets r.val + (1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind) := by
  unfold rimOff1; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]; simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, add_zero]; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : j.val < r.val + 1 ↔ j.val < r.val := by omega
  simp [hiff]

theorem rimOff0_mono {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    rimOff0 S hCore hPockets k1 ≤ rimOff0 S hCore hPockets k2 := by
  unfold rimOff0
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs <;> omega

theorem rimOff1_mono {D : RadialStrictVoronoiCover 30 radius} {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    rimOff1 S hCore hPockets k1 ≤ rimOff1 S hCore hPockets k2 := by
  unfold rimOff1
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs <;> omega

/-- Rim-index segment owned by sector `0` step `r`. -/
def stepRimIdxs0 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (r : Fin S.a0) :
    Finset (Fin (extractCentralPatchData D hT hCore).size) :=
  let P := extractCentralPatchData D hT hCore; let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
  (Finset.range (1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind)).image (fun d => (finRotate P.size)^[d] rim.iStart)

/-- Rim-index segment owned by sector `1` step `r`. -/
def stepRimIdxs1 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (r : Fin S.a1) :
    Finset (Fin (extractCentralPatchData D hT hCore).size) :=
  let P := extractCentralPatchData D hT hCore; let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
  (Finset.range (1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind)).image (fun d => (finRotate P.size)^[d] rim.iStart)

/-- **Unconditional Full Rim-Cycle Bijection & `SSO` Partition Theorem**:
walking `extractStepRimData0` across `Fin S.a0` from `iX` lands at `iY` in
`tot0 = S.a0 + pockets0.card` rim steps, walking `extractStepRimData1` across
`Fin S.a1` lands back at `iX` in `tot1 = S.a1 + pockets1.card` rim steps,
`tot0 + tot1 = P.size`, and the step segments `stepRimIdxs0 r` and `stepRimIdxs1 r`
form a pairwise-disjoint exact partition of `Fin P.size`. -/
theorem d2_rim_cycle_partition (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    let P := extractCentralPatchData D hT hCore; let rim0 := extractStepRimData0 D hT S hCore hPockets hBnd; let rim1 := extractStepRimData1 D hT S hCore hPockets hBnd
    let iX := (rim0 ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let iY := (rim1 ⟨0, by have := S.a1_ge_two; omega⟩).iStart
    let tot0 := rimOff0 S hCore hPockets S.a0; let tot1 := rimOff1 S hCore hPockets S.a1
    P.vertex iX = bridge.pX ∧ P.vertex iY = bridge.pY ∧
    (∀ r : Fin S.a0, (rim0 r).iStart = (finRotate P.size)^[rimOff0 S hCore hPockets r.val] iX) ∧
    iY = (finRotate P.size)^[tot0] iX ∧
    (∀ r : Fin S.a1, (rim1 r).iStart = (finRotate P.size)^[tot0 + rimOff1 S hCore hPockets r.val] iX) ∧
    tot0 + tot1 = P.size ∧
    ((Finset.univ : Finset (Fin S.a0)).biUnion (stepRimIdxs0 D hT S hCore hPockets hBnd) ∪ (Finset.univ : Finset (Fin S.a1)).biUnion (stepRimIdxs1 D hT S hCore hPockets hBnd) = Finset.univ) ∧
    Disjoint ((Finset.univ : Finset (Fin S.a0)).biUnion (stepRimIdxs0 D hT S hCore hPockets hBnd)) ((Finset.univ : Finset (Fin S.a1)).biUnion (stepRimIdxs1 D hT S hCore hPockets hBnd)) ∧
    (↑(Finset.univ : Finset (Fin S.a0)) : Set (Fin S.a0)).PairwiseDisjoint (stepRimIdxs0 D hT S hCore hPockets hBnd) ∧
    (↑(Finset.univ : Finset (Fin S.a1)) : Set (Fin S.a1)).PairwiseDisjoint
      (stepRimIdxs1 D hT S hCore hPockets hBnd) := by
  intro P rim0 rim1 iX iY tot0 tot1; have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have hX : P.vertex iX = bridge.pX := by exact (rim0 ⟨0, by have := S.a0_ge_two; omega⟩).vStart_eq.trans S.core0_start
  have hY : P.vertex iY = bridge.pY := by exact (rim1 ⟨0, by have := S.a1_ge_two; omega⟩).vStart_eq.trans S.core1_start
  have hWalk0 : ∀ k (hk : k ≤ S.a0), P.vertex ((finRotate P.size)^[rimOff0 S hCore hPockets k] iX) = S.core0 ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      rw [rimOff0_zero, Function.iterate_zero_apply]; exact hX.trans S.core0_start.symm
    | succ k ih =>
      let r : Fin S.a0 := ⟨k, by omega⟩
      have hStart : (rim0 r).iStart = (finRotate P.size)^[rimOff0 S hCore hPockets k] iX := P.vertex.injective ((rim0 r).vStart_eq.trans (ih (by omega)).symm); rw [rimOff0_succ S hCore hPockets r, Nat.add_comm, Function.iterate_add_apply, ← hStart]; exact (rim0 r).vEnd_eq
  have hR0 : ∀ r : Fin S.a0, (rim0 r).iStart = (finRotate P.size)^[rimOff0 S hCore hPockets r.val] iX := fun r =>
    P.vertex.injective ((rim0 r).vStart_eq.trans (hWalk0 r.val (by omega)).symm)
  have hiYEq : iY = (finRotate P.size)^[tot0] iX := by
    apply P.vertex.injective
    rw [hY, hWalk0 S.a0 le_rfl, S.core0_end]
  have hWalk1 : ∀ k (hk : k ≤ S.a1), P.vertex ((finRotate P.size)^[tot0 + rimOff1 S hCore hPockets k] iX) = S.core1 ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      rw [rimOff1_zero, Nat.add_zero, ← hiYEq]; exact hY.trans S.core1_start.symm
    | succ k ih =>
      let r : Fin S.a1 := ⟨k, by omega⟩
      have hStart : (rim1 r).iStart = (finRotate P.size)^[tot0 + rimOff1 S hCore hPockets k] iX := P.vertex.injective ((rim1 r).vStart_eq.trans (ih (by omega)).symm); rw [rimOff1_succ S hCore hPockets r, ← Nat.add_assoc, Nat.add_comm (tot0 + _), Function.iterate_add_apply, ← hStart]; exact (rim1 r).vEnd_eq
  have hR1 : ∀ r : Fin S.a1, (rim1 r).iStart = (finRotate P.size)^[tot0 + rimOff1 S hCore hPockets r.val] iX := fun r =>
    P.vertex.injective ((rim1 r).vStart_eq.trans (hWalk1 r.val (by omega)).symm)
  have hTot0 : tot0 = S.a0 + (Finset.univ.biUnion fun r : Fin S.a0 =>
      (extractStepGeo0 S hCore hPockets r).pocketSites).card := by
    rw [Finset.card_biUnion hpart.1]; dsimp only [tot0, rimOff0]
    have hsimp : (∑ r : Fin S.a0, if r.val < S.a0 then 1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind else 0) =
        ∑ r : Fin S.a0, (1 + (extractStepGeo0 S hCore hPockets r).pocketSites.card) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [r.isLt, ↓reduceIte, (extractStepGeo0 S hCore hPockets r).pocketSites_card]
    rw [hsimp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hTot1 : tot1 = S.a1 + (Finset.univ.biUnion fun r : Fin S.a1 =>
      (extractStepGeo1 S hCore hPockets r).pocketSites).card := by
    rw [Finset.card_biUnion hpart.2.1]; dsimp only [tot1, rimOff1]
    have hsimp : (∑ r : Fin S.a1, if r.val < S.a1 then 1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind else 0) =
        ∑ r : Fin S.a1, (1 + (extractStepGeo1 S hCore hPockets r).pocketSites.card) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [r.isLt, ↓reduceIte, (extractStepGeo1 S hCore hPockets r).pocketSites_card]
    rw [hsimp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hSumTot : tot0 + tot1 = P.size := by
    have hPSize : P.size = shellCount D := centralPatch_size_eq_shellCount P; have hCorePure : S.a0 + S.a1 + (pureShellSites D).card = shellCount D := S.shellCount_eq_core_add_pure
    have hPure : (pureShellSites D).card = (Finset.univ.biUnion fun r : Fin S.a0 => (extractStepGeo0 S hCore hPockets r).pocketSites).card +
        (Finset.univ.biUnion fun r : Fin S.a1 => (extractStepGeo1 S hCore hPockets r).pocketSites).card := by
      rw [← hpart.2.2.2.1, Finset.card_union_of_disjoint hpart.2.2.1]
    omega
  have hSeg0 (r : Fin S.a0) : stepRimIdxs0 D hT S hCore hPockets hBnd r = (Finset.Ico (rimOff0 S hCore hPockets r.val) (rimOff0 S hCore hPockets (r.val + 1))).image
        (fun t => (finRotate P.size)^[t] iX) := by
    unfold stepRimIdxs0
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨rimOff0 S hCore hPockets r.val + d, ⟨by omega, ?_⟩, ?_⟩
      · rw [rimOff0_succ S hCore hPockets r]; omega
      · rw [hR0 r, Nat.add_comm, Function.iterate_add_apply]
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [rimOff0_succ S hCore hPockets r] at ht2
      refine ⟨t - rimOff0 S hCore hPockets r.val, by omega, ?_⟩
      rw [hR0 r, ← Function.iterate_add_apply, show (t - rimOff0 S hCore hPockets r.val) + rimOff0 S hCore hPockets r.val = t by omega]
  have hSeg1 (r : Fin S.a1) : stepRimIdxs1 D hT S hCore hPockets hBnd r = (Finset.Ico (tot0 + rimOff1 S hCore hPockets r.val) (tot0 + rimOff1 S hCore hPockets (r.val + 1))).image
        (fun t => (finRotate P.size)^[t] iX) := by
    unfold stepRimIdxs1
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨tot0 + rimOff1 S hCore hPockets r.val + d, ⟨by omega, ?_⟩, ?_⟩
      · rw [rimOff1_succ S hCore hPockets r]; omega
      · rw [hR1 r, Nat.add_comm, Function.iterate_add_apply]
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [rimOff1_succ S hCore hPockets r] at ht2
      refine ⟨t - (tot0 + rimOff1 S hCore hPockets r.val), by omega, ?_⟩
      rw [hR1 r, ← Function.iterate_add_apply, show (t - (tot0 + rimOff1 S hCore hPockets r.val)) + (tot0 + rimOff1 S hCore hPockets r.val) = t by omega]
  have hCov0 : ∀ t < tot0, ∃ r : Fin S.a0, rimOff0 S hCore hPockets r.val ≤ t ∧ t < rimOff0 S hCore hPockets (r.val + 1) := by
    have haux : ∀ k (hk : k ≤ S.a0) (t : ℕ), t < rimOff0 S hCore hPockets k → ∃ r : Fin S.a0, r.val < k ∧
          rimOff0 S hCore hPockets r.val ≤ t ∧ t < rimOff0 S hCore hPockets (r.val + 1) := by
      intro k hk
      induction k with
      | zero => intro t ht; rw [rimOff0_zero] at ht; omega
      | succ k ih =>
        intro t ht
        by_cases hlt : t < rimOff0 S hCore hPockets k
        · obtain ⟨r, hrk, h1, h2⟩ := ih (by omega) t hlt; exact ⟨r, by omega, h1, h2⟩
        · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, by dsimp; omega, by simpa using ht⟩
    intro t ht; obtain ⟨r, _, h1, h2⟩ := haux S.a0 le_rfl t ht; exact ⟨r, h1, h2⟩
  have hCov1 : ∀ t < tot1, ∃ r : Fin S.a1, rimOff1 S hCore hPockets r.val ≤ t ∧ t < rimOff1 S hCore hPockets (r.val + 1) := by
    have haux : ∀ k (hk : k ≤ S.a1) (t : ℕ), t < rimOff1 S hCore hPockets k → ∃ r : Fin S.a1, r.val < k ∧
          rimOff1 S hCore hPockets r.val ≤ t ∧ t < rimOff1 S hCore hPockets (r.val + 1) := by
      intro k hk
      induction k with
      | zero => intro t ht; rw [rimOff1_zero] at ht; omega
      | succ k ih =>
        intro t ht
        by_cases hlt : t < rimOff1 S hCore hPockets k
        · obtain ⟨r, hrk, h1, h2⟩ := ih (by omega) t hlt; exact ⟨r, by omega, h1, h2⟩
        · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, by dsimp; omega, by simpa using ht⟩
    intro t ht; obtain ⟨r, _, h1, h2⟩ := haux S.a1 le_rfl t ht; exact ⟨r, h1, h2⟩
  have hUnion : (Finset.univ : Finset (Fin S.a0)).biUnion (stepRimIdxs0 D hT S hCore hPockets hBnd) ∪
      (Finset.univ : Finset (Fin S.a1)).biUnion (stepRimIdxs1 D hT S hCore hPockets hBnd) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]; intro i
    have hiMem : i ∈ (Finset.range P.size).image (fun t => (finRotate P.size)^[t] iX) := by rw [finRotate_iterate_range_eq_univ]; exact Finset.mem_univ i
    obtain ⟨t, htR, rfl⟩ := Finset.mem_image.mp hiMem; have htLt : t < P.size := Finset.mem_range.mp htR
    by_cases ht0 : t < tot0
    · obtain ⟨r, h1, h2⟩ := hCov0 t ht0
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)
      rw [hSeg0 r]; exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
    · obtain ⟨r, h1, h2⟩ := hCov1 (t - tot0) (by omega)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)
      rw [hSeg1 r]; exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  have hDisj01 : Disjoint ((Finset.univ : Finset (Fin S.a0)).biUnion (stepRimIdxs0 D hT S hCore hPockets hBnd))
      ((Finset.univ : Finset (Fin S.a1)).biUnion (stepRimIdxs1 D hT S hCore hPockets hBnd)) := by
    rw [Finset.disjoint_left]; intro i hi0 hi1; obtain ⟨r0, _, hr0⟩ := Finset.mem_biUnion.mp hi0; obtain ⟨r1, _, hr1⟩ := Finset.mem_biUnion.mp hi1; rw [hSeg0 r0] at hr0; rw [hSeg1 r1] at hr1; obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hr0; obtain ⟨t1, ht1, hEq⟩ := Finset.mem_image.mp hr1; have h0Lt : t0 < tot0 := lt_of_lt_of_le (Finset.mem_Ico.mp ht0).2 (rimOff0_mono S hCore hPockets r0.isLt)
    have h1Ge : tot0 ≤ t1 := le_trans (Nat.le_add_right _ _) (Finset.mem_Ico.mp ht1).1
    have h1Lt : t1 < P.size := by
      have hm : rimOff1 S hCore hPockets (r1.val + 1) ≤ tot1 := rimOff1_mono S hCore hPockets r1.isLt; have h2 := (Finset.mem_Ico.mp ht1).2; omega
    have h0LtP : t0 < P.size := by omega
    have := finRotate_iterate_inj_lt iX h0LtP h1Lt hEq.symm; omega
  have hPW0 : (↑(Finset.univ : Finset (Fin S.a0)) : Set (Fin S.a0)).PairwiseDisjoint
      (stepRimIdxs0 D hT S hCore hPockets hBnd) := by
    intro r1 _ r2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2; rw [hSeg0 r1] at h1; rw [hSeg0 r2] at h2; obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨t2, ht2, hEq⟩ := Finset.mem_image.mp h2
    have h1Lt : t1 < P.size := by
      have hm : rimOff0 S hCore hPockets (r1.val + 1) ≤ tot0 := rimOff0_mono S hCore hPockets r1.isLt; have h2' := (Finset.mem_Ico.mp ht1).2; omega
    have h2Lt : t2 < P.size := by
      have hm : rimOff0 S hCore hPockets (r2.val + 1) ≤ tot0 := rimOff0_mono S hCore hPockets r2.isLt; have h2' := (Finset.mem_Ico.mp ht2).2; omega
    have htEq : t1 = t2 := finRotate_iterate_inj_lt iX h1Lt h2Lt hEq.symm; subst htEq; have hlt1 := Finset.mem_Ico.mp ht1; have hlt2 := Finset.mem_Ico.mp ht2
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm : rimOff0 S hCore hPockets (r1.val + 1) ≤ rimOff0 S hCore hPockets r2.val := rimOff0_mono S hCore hPockets (Nat.succ_le_of_lt hlt); omega
    · have hm : rimOff0 S hCore hPockets (r2.val + 1) ≤ rimOff0 S hCore hPockets r1.val := rimOff0_mono S hCore hPockets (Nat.succ_le_of_lt hgt); omega
  have hPW1 : (↑(Finset.univ : Finset (Fin S.a1)) : Set (Fin S.a1)).PairwiseDisjoint
      (stepRimIdxs1 D hT S hCore hPockets hBnd) := by
    intro r1 _ r2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2; rw [hSeg1 r1] at h1; rw [hSeg1 r2] at h2; obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨t2, ht2, hEq⟩ := Finset.mem_image.mp h2
    have h1Lt : t1 < P.size := by
      have hm : rimOff1 S hCore hPockets (r1.val + 1) ≤ tot1 := rimOff1_mono S hCore hPockets r1.isLt; have h2' := (Finset.mem_Ico.mp ht1).2; omega
    have h2Lt : t2 < P.size := by
      have hm : rimOff1 S hCore hPockets (r2.val + 1) ≤ tot1 := rimOff1_mono S hCore hPockets r2.isLt; have h2' := (Finset.mem_Ico.mp ht2).2; omega
    have htEq : t1 = t2 := finRotate_iterate_inj_lt iX h1Lt h2Lt hEq.symm; subst htEq; have hlt1 := Finset.mem_Ico.mp ht1; have hlt2 := Finset.mem_Ico.mp ht2
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm : rimOff1 S hCore hPockets (r1.val + 1) ≤ rimOff1 S hCore hPockets r2.val := rimOff1_mono S hCore hPockets (Nat.succ_le_of_lt hlt); omega
    · have hm : rimOff1 S hCore hPockets (r2.val + 1) ≤ rimOff1 S hCore hPockets r1.val := rimOff1_mono S hCore hPockets (Nat.succ_le_of_lt hgt); omega
  exact ⟨hX, hY, hR0, hiYEq, hR1, hSumTot, hUnion, hDisj01, hPW0, hPW1⟩

/-- Exact per-step sum decomposition of `ssoFaces P` across all `a0 + a1` steps. -/
theorem ssoFaces_sum_by_step (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (f : D.Face → ℝ) :
    let P := extractCentralPatchData D hT hCore; let rim0 := extractStepRimData0 D hT S hCore hPockets hBnd; let rim1 := extractStepRimData1 D hT S hCore hPockets hBnd
    (∑ x ∈ ssoFaces P, f x) = (∑ r : Fin S.a0, ∑ d ∈ Finset.range (1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind), f (P.outsideFace ((finRotate P.size)^[d] (rim0 r).iStart))) + (∑ r : Fin S.a1, ∑ d ∈ Finset.range (1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind), f (P.outsideFace ((finRotate P.size)^[d] (rim1 r).iStart))) := by
  intro P rim0 rim1; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd
  have hSizeGe : 4 ≤ (extractCentralPatchData D hT hCore).size := by
    have h1 := S.a0_ge_two; have h2 := S.a1_ge_two
    have h3 : S.a0 ≤ rimOff0 S hCore hPockets S.a0 := by
      unfold rimOff0
      calc S.a0 = ∑ _r : Fin S.a0, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun r _ => by simp only [r.isLt, ↓reduceIte]; omega
    have h4 : S.a1 ≤ rimOff1 S hCore hPockets S.a1 := by
      unfold rimOff1
      calc S.a1 = ∑ _r : Fin S.a1, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun r _ => by simp only [r.isLt, ↓reduceIte]; omega
    have h5 : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 =
        (extractCentralPatchData D hT hCore).size := hcyc.2.2.2.2.2.1
    omega
  have hSSO : (∑ x ∈ ssoFaces P, f x) = ∑ i : Fin P.size, f (P.outsideFace i) := by
    unfold ssoFaces; exact Finset.sum_image fun a _ b _ h => outsideFace_injective P h
  rw [hSSO, ← hcyc.2.2.2.2.2.2.1, Finset.sum_union hcyc.2.2.2.2.2.2.2.1, Finset.sum_biUnion hcyc.2.2.2.2.2.2.2.2.1, Finset.sum_biUnion hcyc.2.2.2.2.2.2.2.2.2]; congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    unfold stepRimIdxs0
    have hbd : 1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind ≤ 3 := by
      cases (extractStepGeo0 S hCore hPockets r).kind <;> simp [blockEarDelta]
    exact Finset.sum_image fun a ha b hb h =>
      finRotate_iterate_inj_lt _ (lt_of_lt_of_le (Finset.mem_range.mp ha) (by omega)) (lt_of_lt_of_le (Finset.mem_range.mp hb) (by omega)) h
  · refine Finset.sum_congr rfl fun r _ => ?_
    unfold stepRimIdxs1
    have hbd : 1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind ≤ 3 := by
      cases (extractStepGeo1 S hCore hPockets r).kind <;> simp [blockEarDelta]
    exact Finset.sum_image fun a ha b hb h =>
      finRotate_iterate_inj_lt _ (lt_of_lt_of_le (Finset.mem_range.mp ha) (by omega)) (lt_of_lt_of_le (Finset.mem_range.mp hb) (by omega)) h

/-- Exact per-step sum decomposition of `ShellSites D` into ports `{pX, pY}`,
internal core sites (`0 < r.val`), and step pocket sites. -/
theorem shellSites_sum_by_step (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (F : Fin D.m → ℝ) : (∑ s ∈ ShellSites D, F s) = F bridge.pX + F bridge.pY +
      (∑ r : Fin S.a0, ((if 0 < r.val then F (S.core0 r.castSucc) else 0) + ∑ w ∈ (extractStepGeo0 S hCore hPockets r).pocketSites, F w)) +
      (∑ r : Fin S.a1, ((if 0 < r.val then F (S.core1 r.castSucc) else 0) +
        ∑ w ∈ (extractStepGeo1 S hCore hPockets r).pocketSites, F w)) := by
  have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets; obtain ⟨hun, hdisjDP⟩ := S.shellSites_eq_union; rw [← S.deepShellSites_eq_union] at hun; have hd0 := S.ports_disjoint_internalCore0; have hd1 := Finset.disjoint_union_left.mpr ⟨S.ports_disjoint_internalCore1, S.internalCore0_disjoint_internalCore1⟩
  have hIC0 : (∑ s ∈ S.internalCore0, F s) =
      ∑ r : Fin S.a0, if 0 < r.val then F (S.core0 r.castSucc) else 0 := by
    have hEqSet : S.internalCore0 =
        (Finset.univ.filter fun r : Fin S.a0 => 0 < r.val).image (fun r => S.core0 r.castSucc) := by
      ext x
      simp only [TwoDeepSectorData.internalCore0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨i.val, h2⟩, h1, rfl⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨r.castSucc, ⟨hr, r.isLt⟩, rfl⟩
    rw [hEqSet, Finset.sum_image (g := fun r : Fin S.a0 => S.core0 r.castSucc) (fun a _ b _ h => Fin.castSucc_inj.mp (S.core0_inj h)), Finset.sum_filter]
  have hIC1 : (∑ s ∈ S.internalCore1, F s) =
      ∑ r : Fin S.a1, if 0 < r.val then F (S.core1 r.castSucc) else 0 := by
    have hEqSet : S.internalCore1 =
        (Finset.univ.filter fun r : Fin S.a1 => 0 < r.val).image (fun r => S.core1 r.castSucc) := by
      ext x
      simp only [TwoDeepSectorData.internalCore1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨i.val, h2⟩, h1, rfl⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨r.castSucc, ⟨hr, r.isLt⟩, rfl⟩
    rw [hEqSet, Finset.sum_image (g := fun r : Fin S.a1 => S.core1 r.castSucc) (fun a _ b _ h => Fin.castSucc_inj.mp (S.core1_inj h)), Finset.sum_filter]
  rw [hun, Finset.sum_union hdisjDP, S.deepShellSites_eq_union, Finset.sum_union hd1, Finset.sum_union hd0, Finset.sum_pair bridge.pX_ne_pY, hIC0, hIC1, ← hpart.2.2.2.1, Finset.sum_union hpart.2.2.1, Finset.sum_biUnion hpart.1, Finset.sum_biUnion hpart.2.1, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

/-! ## Section 3: Deterministic `k302` Sector Execution & `D2GeneratedTransitionsContain` -/

private theorem isSubseq_of_strictMono_get {α : Type*} (xs : List α) : ∀ (m : Nat) (idx : Fin m → Nat) (hb : ∀ r : Fin m, idx r < xs.length), (∀ r1 r2 : Fin m, r1.val < r2.val → idx r1 < idx r2) →
      IsSubseq ((List.finRange m).map fun r => xs[idx r]'(hb r)) xs := by
  have haux : ∀ (l : List α) (off : Nat) (m : Nat) (idx : Fin m → Nat) (hb : ∀ r : Fin m, idx r < l.length) (hge : ∀ r : Fin m, off ≤ idx r) (hmono : ∀ r1 r2 : Fin m, r1.val < r2.val → idx r1 < idx r2), IsSubseq ((List.finRange m).map fun r => l[idx r]'(hb r)) (l.drop off) := by
    intro l
    have hdrop : ∀ (rem : Nat) (off : Nat), off + rem = l.length → ∀ (m : Nat) (idx : Fin m → Nat) (hb : ∀ r : Fin m, idx r < l.length) (hge : ∀ r : Fin m, off ≤ idx r) (hmono : ∀ r1 r2 : Fin m, r1.val < r2.val → idx r1 < idx r2), IsSubseq ((List.finRange m).map fun r => l[idx r]'(hb r)) (l.drop off) := by
      intro rem
      induction rem with
      | zero =>
        intro off hoff m idx hb hge _
        cases m with
        | zero => exact IsSubseq.nil _
        | succ m =>
          exfalso
          have h1 := hb ⟨0, Nat.zero_lt_succ m⟩; have h2 := hge ⟨0, Nat.zero_lt_succ m⟩; omega
      | succ rem ih =>
        intro off hoff m idx hb hge hmono
        have hoffLt : off < l.length := by omega
        rw [List.drop_eq_getElem_cons hoffLt]
        cases m with
        | zero => exact IsSubseq.nil _
        | succ m =>
          have h0ge : off ≤ idx 0 := hge 0
          by_cases hEq : idx 0 = off
          · rw [List.finRange_succ, List.map_cons]
            have hhead : l[idx 0]'(hb 0) = l[off]'hoffLt := by congr 1
            rw [hhead]
            apply IsSubseq.cons
            have htail := ih (off + 1) (by omega) m (fun r => idx r.succ) (fun r => hb r.succ) (fun r => by
                have hlt := hmono 0 r.succ (by simp)
                omega)
              (fun r1 r2 h => hmono r1.succ r2.succ (by simpa using h))
            simpa [List.map_map, Function.comp_def] using htail
          · apply IsSubseq.skip
            exact ih (off + 1) (by omega) (m + 1) idx hb (fun r => by
                by_cases hr0 : r.val = 0
                · have : r = 0 := Fin.ext hr0; subst this; omega
                · have hlt := hmono 0 r (by change 0 < r.val; omega)
                  omega)
              hmono
    intro off m idx hb hge hmono
    by_cases hle : off ≤ l.length
    · exact hdrop (l.length - off) off (by omega) m idx hb hge hmono
    · cases m with
      | zero => exact IsSubseq.nil _
      | succ m =>
        exfalso
        have h1 := hb 0; have h2 := hge 0; omega
  intro m idx hb hmono; simpa using haux xs 0 m idx hb (fun _ => Nat.zero_le _) hmono

private theorem foldl_walk_path : ∀ (a : Nat) (nodes : Fin (a + 1) → Nat) (path : List D2SectorTrans) (_hlen : path.length = a) (_hstep : ∀ r : Fin a, (path[r.val]'(by omega)).src = nodes r.castSucc ∧ (path[r.val]'(by omega)).dst = nodes r.succ) (init : Nat) (_h0 : nodes 0 = init), path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some init) =
        some (nodes ⟨a, Nat.lt_succ_self a⟩) := by
  intro a
  induction a with
  | zero =>
    intro nodes path hlen _ init h0
    cases path with
    | nil => simpa using congrArg some h0.symm
    | cons _ _ => simp at hlen
  | succ a ih =>
    intro nodes path hlen hstep init h0
    cases path with
    | nil => simp at hlen
    | cons tr rest =>
      have hlenR : rest.length = a := by simpa using hlen
      have h0step := hstep ⟨0, Nat.zero_lt_succ a⟩
      have hsrc : tr.src = init := by simpa [← h0] using h0step.1
      have hdst : tr.dst = nodes ⟨1, by omega⟩ := by simpa using h0step.2
      simp only [List.foldl_cons, hsrc, beq_self_eq_true, ↓reduceIte, hdst]
      exact ih (fun i => nodes i.succ) rest hlenR (fun r => by
          have hs := hstep r.succ
          simpa using hs)
        (nodes ⟨1, by omega⟩) rfl

/-- Helper: `buildD2SooFan` has `faces.length = g`, `bnds.length = g`, and when
`cert.e1Flag = true`, `cutOpts.length = g` with the `aCut`-th cut option referencing
`faces[aCut]` and `bnds[aCut]`. -/
theorem buildD2SooFan_spec (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) :
    let sp := buildD2SooFan cert bi b sig oL oR gbp gbn gLc endRole firstRad
    ∃ (hfl : sp.faces.length = sig.g) (hbl : sp.bnds.length = sig.g), cert.e1Flag = true → ∃ hcl : sp.cutOpts.length = sig.g, ∀ aCut : Fin sig.g, (sp.cutOpts[aCut.val]'(by omega)).1 = sp.faces[aCut.val]'(by omega) ∧
        (sp.cutOpts[aCut.val]'(by omega)).2.1 = sp.bnds[aCut.val]'(by omega) := by
  intro sp
  by_cases hg0 : sig.g = 0
  · refine ⟨by simp [sp, buildD2SooFan, hg0], by simp [sp, buildD2SooFan, hg0], fun _ => ?_⟩
    exact ⟨by simp [sp, buildD2SooFan, hg0], fun aCut => by have := aCut.isLt; omega⟩
  · have hgB : (sig.g == 0) = false := beq_false_of_ne hg0
    have hfl : sp.faces.length = sig.g := by simp [sp, buildD2SooFan, hgB]
    have hbl : sp.bnds.length = sig.g := by simp [sp, buildD2SooFan, hgB]
    refine ⟨hfl, hbl, fun he1 => ?_⟩
    have hcl : sp.cutOpts.length = sig.g := by simp [sp, buildD2SooFan, hgB, he1]
    refine ⟨hcl, fun aCut => ?_⟩
    simp [sp, buildD2SooFan, hgB, he1]

/-- Exact symbolic DAG node reached after `k ≤ a` steps of a sector walk. -/
def walkNode (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) : (k : Nat) → k ≤ a → D2DagNode
  | 0, _ => .root
  | k + 1, hk =>
      let prev := walkNode cert bi b sj a gNxt ch k (by omega)
      (buildD2StepSpec cert bi b sj prev (gNxt ⟨k, hk⟩) (ch ⟨k, hk⟩)).dst

/-- Exact symbolic step spec at step `r: Fin a` along `walkNode`. -/
def walkStepSpec (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool)
    (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) : D2SymStepSpec :=
  buildD2StepSpec cert bi b sj (walkNode cert bi b sj a gNxt ch r.val (Nat.le_of_lt r.isLt)) (gNxt r) (ch r)

/-- Prefix `L`-sum `∑_{r < k} ((if r+1 < a then gNxt r else 0) + (ch r).tipFanSum)`. -/
def walkPrefixL (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (k : Nat) : Nat := ∑ r : Fin a, if r.val < k then (if r.val + 1 < a then gNxt r else 0) + (ch r).tipFanSum else 0

/-- Prefix ear sum `∑_{r < k} (ch r).earDelta`. -/
def walkPrefixE (a : Nat) (ch : Fin a → D2StepChoice) (k : Nat) : Nat := ∑ r : Fin a, if r.val < k then (ch r).earDelta else 0

/-- Whether a step `r` triggers `gMinMax` (`3 ≤ gMinMax`) on its right core vertex or tips. -/
def stepHasH3 (gMinMax a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) : Bool :=
  decide (3 ≤ gMinMax) && ((decide (r.val + 1 < a) && decide (gMinMax ≤ gNxt r)) ||
     match ch r with
     | .c2 => false
     | .c4 gT => decide (gMinMax ≤ gT)
     | .c6 _ gA gB => decide (gMinMax ≤ gA ∨ gMinMax ≤ gB))

/-- Outward neighbor option `mkOutOpt` of the rim vertex immediately after `u = core r.castSucc`. -/
def stepFirstOut (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) : D2OutOpt :=
  match ch r with
  | .c2 => mkOutOpt (gNxt r) false
  | .c4 gT => ⟨min gT 2, true⟩
  | .c6 _ gA _ => mkOutOpt gA true

/-- Outward neighbor option `mkOutOpt` of the rim vertex immediately before `v = core r.succ`. -/
def stepLastOut (gStart : Nat) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice)
    (r : Fin a) : D2OutOpt :=
  let gCur := if h : 0 < r.val then gNxt ⟨r.val - 1, by omega⟩ else gStart
  match ch r with
  | .c2 => mkOutOpt gCur false
  | .c4 gT => ⟨min gT 2, true⟩
  | .c6 _ _ gB => mkOutOpt gB true

private theorem walkPrefixL_zero (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) :
    walkPrefixL a gNxt ch 0 = 0 := by simp [walkPrefixL]

private theorem walkPrefixL_succ (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) : walkPrefixL a gNxt ch (r.val + 1) =
      walkPrefixL a gNxt ch r.val + ((if r.val + 1 < a then gNxt r else 0) + (ch r).tipFanSum) := by
  unfold walkPrefixL; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]; simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, add_zero]; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : j.val < r.val + 1 ↔ j.val < r.val := by omega
  simp [hiff]

private theorem walkPrefixE_zero (a : Nat) (ch : Fin a → D2StepChoice) :
    walkPrefixE a ch 0 = 0 := by simp [walkPrefixE]

private theorem walkPrefixE_succ (a : Nat) (ch : Fin a → D2StepChoice) (r : Fin a) :
    walkPrefixE a ch (r.val + 1) = walkPrefixE a ch r.val + (ch r).earDelta := by
  unfold walkPrefixE; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]; simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, add_zero]; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : j.val < r.val + 1 ↔ j.val < r.val := by omega
  simp [hiff]

/-- **Universal Deterministic Sector-Walk Invariant & Admissibility Theorem**:
for ANY valid sector step sequence `(gNxt, ch)` of length `a = aj ≥ 2`, proves
exact intermediate node states (`t, lCur, eCur, gCur, prevG, firstOut, h3Cur`),
exact terminal `endNode` state (`lastOut, firstOut, eCur, h3Cur`), and exact
`d2StepAdmissible` at EVERY step `r: Fin a`. -/
theorem walkNode_invariants_and_admissible (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (ha : a = if sj then b.a1 else b.a0) (ha2 : 2 ≤ a) (hgEnd : gNxt ⟨a - 1, by omega⟩ = if sj then b.gX else b.gY) (hgCore : ∀ r : Fin a, r.val + 1 < a → gNxt r ≤ cert.gMaxCore) (hch : ∀ r : Fin a, match ch r with
      | .c2 => True
      | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip
      | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip)
    (hSumL : walkPrefixL a gNxt ch a = if sj then b.L1 else b.L0) (hSumE : walkPrefixE a ch a ≤ cert.K - b.a0 - b.a1) :
    (∀ k (hk : k < a), (walkNode cert bi b sj a gNxt ch k (Nat.le_of_lt hk)).layer (if sj then b.a1 else b.a0) = k ∧ (∀ hkPos : 0 < k, ∃ st : D2StepState, walkNode cert bi b sj a gNxt ch k (Nat.le_of_lt hk) = .mid st ∧ st.t = k ∧ st.lCur = walkPrefixL a gNxt ch k ∧ st.eCur = walkPrefixE a ch k ∧ st.gCur = gNxt ⟨k - 1, by omega⟩ ∧ st.prevG = (stepLastOut (if sj then b.gY else b.gX) a gNxt ch ⟨k - 1, by omega⟩).gCap ∧
        st.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧
        (st.h3Cur = true ↔ ∃ r : Fin a, r.val < k ∧ stepHasH3 cert.gMinMax a gNxt ch r = true))) ∧
    (∃ eEnd : D2EndState, walkNode cert bi b sj a gNxt ch a le_rfl = .endNode eEnd ∧ eEnd.lastOut = stepLastOut (if sj then b.gY else b.gX) a gNxt ch ⟨a - 1, by omega⟩ ∧ eEnd.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧ eEnd.eCur = walkPrefixE a ch a ∧ (eEnd.h3Cur = true ↔ ∃ r : Fin a, stepHasH3 cert.gMinMax a gNxt ch r = true)) ∧
    (∀ r : Fin a, d2StepAdmissible cert b sj
      (walkNode cert bi b sj a gNxt ch r.val (Nat.le_of_lt r.isLt)) (gNxt r) (ch r)) := by
  let gStart := if sj then b.gY else b.gX; let Lj := if sj then b.L1 else b.L0; let eTot := cert.K - b.a0 - b.a1; let sMaxEff : Nat := if cert.allowC6 then 2 else if cert.allowC4 then 1 else 0
  have hStepFields : ∀ k (hk : k < a) (prev : D2DagNode) (hPrev : (k = 0 ∧ prev = .root) ∨ (0 < k ∧ ∃ st : D2StepState, prev = .mid st ∧ st.t = k ∧ st.lCur = walkPrefixL a gNxt ch k ∧ st.eCur = walkPrefixE a ch k ∧ st.gCur = gNxt ⟨k - 1, by omega⟩ ∧ st.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧ (st.h3Cur = true ↔ ∃ r : Fin a, r.val < k ∧ stepHasH3 cert.gMinMax a gNxt ch r = true))),
      let r : Fin a := ⟨k, hk⟩; let dst := (buildD2StepSpec cert bi b sj prev (gNxt r) (ch r)).dst
      (∀ hk1 : k + 1 < a, ∃ st' : D2StepState, dst = .mid st' ∧ st'.t = k + 1 ∧ st'.lCur = walkPrefixL a gNxt ch (k + 1) ∧ st'.eCur = walkPrefixE a ch (k + 1) ∧ st'.gCur = gNxt r ∧ st'.prevG = (stepLastOut gStart a gNxt ch r).gCap ∧ st'.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧ (st'.h3Cur = true ↔ ∃ j : Fin a, j.val < k + 1 ∧ stepHasH3 cert.gMinMax a gNxt ch j = true)) ∧
      (k + 1 = a → ∃ eEnd : D2EndState, dst = .endNode eEnd ∧ eEnd.lastOut = stepLastOut gStart a gNxt ch r ∧ eEnd.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧ eEnd.eCur = walkPrefixE a ch a ∧
        (eEnd.h3Cur = true ↔ ∃ j : Fin a, stepHasH3 cert.gMinMax a gNxt ch j = true)) := by
    intro k hk prev hPrev r dst
    have hUnpack :
        let (t, lCur, eCur, sCurG, fo, h3Cur) : Nat × Nat × Nat × Nat × D2OutOpt × Bool :=
          match prev with
          | .root => (0, 0, 0, gStart, ⟨0, false⟩, false)
          | .mid st => (st.t, st.lCur, st.eCur, st.gCur, st.firstOut, st.h3Cur)
          | .endNode st => (if sj then b.a1 else b.a0, Lj, st.eCur, if sj then b.gX else b.gY, st.firstOut, st.h3Cur)
        t = k ∧ lCur = walkPrefixL a gNxt ch k ∧ eCur = walkPrefixE a ch k ∧
        sCurG = (if h : 0 < k then gNxt ⟨k - 1, by omega⟩ else gStart) ∧
        (0 < k → fo = stepFirstOut a gNxt ch ⟨0, by omega⟩) ∧
        (h3Cur = true ↔ ∃ j : Fin a, j.val < k ∧ stepHasH3 cert.gMinMax a gNxt ch j = true) := by
      rcases hPrev with ⟨rfl, rfl⟩ | ⟨hkPos, st, rfl, ht, hl, he, hg, hfo, hh3⟩
      · refine ⟨rfl, (walkPrefixL_zero a gNxt ch).symm, (walkPrefixE_zero a ch).symm,
          by simp, fun h => by omega, ?_⟩
        simp
      · refine ⟨ht, hl, he, by simp [hkPos, hg], fun _ => hfo, hh3⟩
    have hCoreEq : ∀ (isLastB : Bool) (hLastIff : isLastB = decide (k + 1 == if sj then b.a1 else b.a0)), (isLastB = false ↔ k + 1 < a) ∧ (isLastB = true ↔ k + 1 = a) := by
      intro isLastB hLI; rw [hLI, ← ha]
      constructor
      · simp; omega
      · simp
    rcases hPrev with ⟨rfl, rfl⟩ | ⟨hkPos, st, rfl, ht, hl, he, hg, hfo, hh3⟩
    · -- `k = 0, prev = .root`
      have hNotLast : (decide (0 + 1 == if sj then b.a1 else b.a0)) = false := by rw [← ha]; simp; omega
      have h1lt : 0 + 1 < a := by omega
      have hL1 : walkPrefixL a gNxt ch 1 = gNxt r + (ch r).tipFanSum := by
        rw [walkPrefixL_succ a gNxt ch r, walkPrefixL_zero, Nat.zero_add]; simp only [r, h1lt, ↓reduceIte]
      have hE1 : walkPrefixE a ch 1 = (ch r).earDelta := by rw [walkPrefixE_succ a ch r, walkPrefixE_zero, Nat.zero_add]
      constructor
      · intro _
        cases hcr : ch r with
        | c2 =>
          have hdst : dst = .mid ⟨1, gNxt r, 0, gNxt r, oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b sj (if sj then ⟨if d2XyOn cert.flags b then 12 else 1, b.gY, false, 0, 0⟩
                 else ⟨if d2XyOn cert.flags b then 11 else 1, b.gX, false, 0, 0⟩)
                ⟨0, gNxt r, false, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩ 0,
              (mkOutOpt gStart false).gCap,
              mkOutOpt (gNxt r) false,
              decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gNxt r)⟩ := by
            dsimp only [dst, buildD2StepSpec, gStart]; simp only [hcr, hNotLast, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.false_or, Bool.or_false, beq_self_eq_true, Nat.zero_add, Nat.add_zero]
            cases sj <;> rfl
          refine ⟨_, hdst, rfl,
            by rw [hL1, hcr, D2StepChoice.tipFanSum, Nat.add_zero],
            by rw [hE1, hcr, D2StepChoice.earDelta], rfl,
            by simp [stepLastOut, hcr, r, gStart],
            by simp [stepFirstOut, hcr, r], ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h3, hgn⟩
            exact ⟨r, by dsimp [r]; omega, by simp [stepHasH3, hcr, h3, r, h1lt, hgn]⟩
          · rintro ⟨j, hj, hst⟩
            have hj0 : j = r := Fin.ext (by dsimp [r]; omega); subst hj0; simp only [stepHasH3, hcr, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hst; exact ⟨hst.1, hst.2.2⟩
        | c4 gT =>
          have hdst : dst = .mid ⟨1, gNxt r + gT, 1, gNxt r, oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b sj ⟨0, gT, true, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩ ⟨0, gNxt r, false, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩ (0 + gT), (⟨min gT 2, true⟩ : D2OutOpt).gCap, ⟨min gT 2, true⟩, (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gNxt r)) ||
                (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gT))⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hNotLast, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.false_or, beq_self_eq_true, Nat.zero_add]
          refine ⟨_, hdst, rfl,
            by rw [hL1, hcr, D2StepChoice.tipFanSum],
            by rw [hE1, hcr, D2StepChoice.earDelta], rfl,
            by simp [stepLastOut, hcr],
            by simp [stepFirstOut, hcr, r], ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨h3, hgn⟩ | ⟨h3, hgt⟩)
            · exact ⟨r, by dsimp [r]; omega, by simp [stepHasH3, hcr, h3, r, h1lt, hgn]⟩
            · exact ⟨r, by dsimp [r]; omega, by simp [stepHasH3, hcr, h3, hgt]⟩
          · rintro ⟨j, hj, hst⟩
            have hj0 : j = r := Fin.ext (by dsimp [r]; omega); subst hj0; simp only [stepHasH3, hcr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hst
            rcases hst.2 with ⟨_, hgn⟩ | hgt
            · exact Or.inl ⟨hst.1, hgn⟩
            · exact Or.inr ⟨hst.1, hgt⟩
        | c6 diag gA gB =>
          have hdst : dst = .mid ⟨1, gNxt r + (gA + gB), 2, gNxt r, oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b sj ⟨0, gB, true, if hasSecTag cert.flags then (if sj then 1 else 0) else 0,
                  if hasSecTag cert.flags then 2 else 0⟩
                ⟨0, gNxt r, false, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩
                (0 + gA + gB),
              (mkOutOpt gB true).gCap,
              mkOutOpt gA true,
              (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gNxt r)) ||
                (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gA ∨ cert.gMinMax ≤ gB))⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hNotLast, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Bool.false_or, beq_self_eq_true, Nat.zero_add]
          refine ⟨_, hdst, rfl,
            by rw [hL1, hcr, D2StepChoice.tipFanSum],
            by rw [hE1, hcr, D2StepChoice.earDelta], rfl,
            by simp [stepLastOut, hcr],
            by simp [stepFirstOut, hcr, r], ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨h3, hgn⟩ | ⟨h3, hab⟩)
            · exact ⟨r, by dsimp [r]; omega, by simp [stepHasH3, hcr, h3, r, h1lt, hgn]⟩
            · exact ⟨r, by dsimp [r]; omega, by simp [stepHasH3, hcr, h3, hab]⟩
          · rintro ⟨j, hj, hst⟩
            have hj0 : j = r := Fin.ext (by dsimp [r]; omega); subst hj0; simp only [stepHasH3, hcr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hst
            rcases hst.2 with ⟨_, hgn⟩ | hab
            · exact Or.inl ⟨hst.1, hgn⟩
            · exact Or.inr ⟨hst.1, hab⟩
      · intro h1; omega
    · -- `0 < k, prev = .mid st`
      have hkt0 : (st.t == 0) = false := beq_false_of_ne (by omega)
      have hLNext : walkPrefixL a gNxt ch (k + 1) =
          st.lCur + (if k + 1 < a then gNxt r else 0) + (ch r).tipFanSum := by
        rw [walkPrefixL_succ a gNxt ch r, ← hl, Nat.add_assoc]
      have hENext : walkPrefixE a ch (k + 1) = st.eCur + (ch r).earDelta := by rw [walkPrefixE_succ a ch r, ← he]
      have hH3Step (h3V h3b : Bool) (hEqB : (h3V || h3b) = stepHasH3 cert.gMinMax a gNxt ch r) : (st.h3Cur || h3V || h3b) = true ↔
            ∃ j : Fin a, j.val < k + 1 ∧ stepHasH3 cert.gMinMax a gNxt ch j = true := by
        rw [Bool.or_assoc, hEqB, Bool.or_eq_true, hh3]
        constructor
        · rintro (⟨j, hj, hst⟩ | hr)
          · exact ⟨j, by omega, hst⟩
          · exact ⟨r, Nat.lt_succ_self k, hr⟩
        · rintro ⟨j, hj, hst⟩
          by_cases hlt : j.val < k
          · exact Or.inl ⟨j, hlt, hst⟩
          · have hjeq : j = r := Fin.ext (by dsimp [r]; omega); exact Or.inr (hjeq ▸ hst)
      constructor
      · intro hk1
        have hNotLast : (decide (st.t + 1 == if sj then b.a1 else b.a0)) = false := by rw [ht, ← ha]; simp; omega
        have hLMid : walkPrefixL a gNxt ch (k + 1) = st.lCur + gNxt r + (ch r).tipFanSum := by rw [hLNext]; simp only [hk1, ↓reduceIte]
        cases hcr : ch r with
        | c2 =>
          have hdst : dst = .mid ⟨st.t + 1, st.lCur + gNxt r + 0, st.eCur + 0, gNxt r, oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b sj ⟨0, st.gCur, false, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩ ⟨0, gNxt r, false, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩ st.lCur, (mkOutOpt st.gCur false).gCap, st.firstOut,
              st.h3Cur || (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gNxt r)) || false⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hNotLast, hkt0, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
          refine ⟨_, hdst, by dsimp; omega,
            by rw [hLMid, hcr, D2StepChoice.tipFanSum],
            by rw [hENext, hcr, D2StepChoice.earDelta], rfl,
            by simp [stepLastOut, hkPos, hg, hcr, r], hfo, ?_⟩
          exact hH3Step _ _ (by simp [stepHasH3, hcr, hk1, r])
        | c4 gT =>
          have hdst : dst = .mid ⟨st.t + 1, st.lCur + gNxt r + gT, st.eCur + 1, gNxt r, oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b sj ⟨0, gT, true, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩ ⟨0, gNxt r, false, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩ (st.lCur + gT), (⟨min gT 2, true⟩ : D2OutOpt).gCap, st.firstOut,
              st.h3Cur || (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gNxt r)) ||
                (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gT))⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hNotLast, hkt0, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
          refine ⟨_, hdst, by dsimp; omega,
            by rw [hLMid, hcr, D2StepChoice.tipFanSum],
            by rw [hENext, hcr, D2StepChoice.earDelta], rfl,
            by simp [stepLastOut, hcr], hfo, ?_⟩
          exact hH3Step _ _ (by
            cases h3 : decide (3 ≤ cert.gMinMax) <;> simp [stepHasH3, hcr, hk1, h3, r])
        | c6 diag gA gB =>
          have hdst : dst = .mid ⟨st.t + 1, st.lCur + gNxt r + (gA + gB), st.eCur + 2, gNxt r, oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b sj ⟨0, gB, true, if hasSecTag cert.flags then (if sj then 1 else 0) else 0,
                  if hasSecTag cert.flags then 2 else 0⟩
                ⟨0, gNxt r, false, if hasSecTag cert.flags then (if sj then 1 else 0) else 0, 0⟩
                (st.lCur + gA + gB),
              (mkOutOpt gB true).gCap, st.firstOut,
              st.h3Cur || (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gNxt r)) ||
                (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gA ∨ cert.gMinMax ≤ gB))⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hNotLast, hkt0, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
          refine ⟨_, hdst, by dsimp; omega,
            by rw [hLMid, hcr, D2StepChoice.tipFanSum],
            by rw [hENext, hcr, D2StepChoice.earDelta], rfl,
            by simp [stepLastOut, hcr], hfo, ?_⟩
          exact hH3Step _ _ (by
            cases h3 : decide (3 ≤ cert.gMinMax) <;> simp [stepHasH3, hcr, hk1, h3, r])
      · intro hkEq
        have hIsLast : (decide (st.t + 1 == if sj then b.a1 else b.a0)) = true := by rw [ht, ← ha]; simp [hkEq]
        have hNotLt : ¬ (k + 1 < a) := by omega
        have hEA : walkPrefixE a ch a = st.eCur + (ch r).earDelta := by rw [← hENext]; congr 1; exact hkEq.symm
        have hH3End (h3V h3b : Bool) (hEqB : (h3V || h3b) = stepHasH3 cert.gMinMax a gNxt ch r) : (st.h3Cur || h3V || h3b) = true ↔
              ∃ j : Fin a, stepHasH3 cert.gMinMax a gNxt ch j = true := by
          rw [hH3Step h3V h3b hEqB]; exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by have := j.isLt; omega, h⟩⟩
        cases hcr : ch r with
        | c2 =>
          have hdst : dst = .endNode ⟨mkOutOpt st.gCur false, st.firstOut, st.eCur + 0, st.h3Cur || false || false⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hIsLast, hkt0, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_and]
          refine ⟨_, hdst, by simp [stepLastOut, hkPos, hg, hcr, r], hfo,
            by rw [hEA, hcr, D2StepChoice.earDelta], ?_⟩
          exact hH3End _ _ (by simp [stepHasH3, hcr, hNotLt, r])
        | c4 gT =>
          have hdst : dst = .endNode ⟨⟨min gT 2, true⟩, st.firstOut, st.eCur + 1, st.h3Cur || false || (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gT))⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hIsLast, hkt0, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_and]
          refine ⟨_, hdst, by simp [stepLastOut, hcr], hfo,
            by rw [hEA, hcr, D2StepChoice.earDelta], ?_⟩
          exact hH3End _ _ (by simp [stepHasH3, hcr, hNotLt, r])
        | c6 diag gA gB =>
          have hdst : dst = .endNode ⟨mkOutOpt gB true, st.firstOut, st.eCur + 2, st.h3Cur || false ||
                (decide (3 ≤ cert.gMinMax) && decide (cert.gMinMax ≤ gA ∨ cert.gMinMax ≤ gB))⟩ := by
            dsimp only [dst, buildD2StepSpec]; simp only [hcr, hIsLast, hkt0, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_and]
          refine ⟨_, hdst, by simp [stepLastOut, hcr], hfo,
            by rw [hEA, hcr, D2StepChoice.earDelta], ?_⟩
          exact hH3End _ _ (by simp [stepHasH3, hcr, hNotLt, r])
  have hMid : ∀ k (hk : k < a), (walkNode cert bi b sj a gNxt ch k (Nat.le_of_lt hk)).layer (if sj then b.a1 else b.a0) = k ∧ (∀ hkPos : 0 < k, ∃ st : D2StepState, walkNode cert bi b sj a gNxt ch k (Nat.le_of_lt hk) = .mid st ∧ st.t = k ∧ st.lCur = walkPrefixL a gNxt ch k ∧ st.eCur = walkPrefixE a ch k ∧ st.gCur = gNxt ⟨k - 1, by omega⟩ ∧ st.prevG = (stepLastOut gStart a gNxt ch ⟨k - 1, by omega⟩).gCap ∧
        st.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧
        (st.h3Cur = true ↔ ∃ r : Fin a, r.val < k ∧ stepHasH3 cert.gMinMax a gNxt ch r = true)) := by
    intro k
    induction k with
    | zero =>
      intro hk; exact ⟨by simp [walkNode, D2DagNode.layer], fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hkLt : k < a := by omega
      have hPrev : (k = 0 ∧ walkNode cert bi b sj a gNxt ch k (Nat.le_of_lt hkLt) = .root) ∨ (0 < k ∧ ∃ st : D2StepState, walkNode cert bi b sj a gNxt ch k (Nat.le_of_lt hkLt) = .mid st ∧ st.t = k ∧ st.lCur = walkPrefixL a gNxt ch k ∧ st.eCur = walkPrefixE a ch k ∧ st.gCur = gNxt ⟨k - 1, by omega⟩ ∧ st.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧
            (st.h3Cur = true ↔ ∃ r : Fin a, r.val < k ∧ stepHasH3 cert.gMinMax a gNxt ch r = true)) := by
        cases k with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ k' =>
          obtain ⟨st, hEq, ht, hl, he, hg, _, hfo, hh3⟩ := (ih hkLt).2 (Nat.zero_lt_succ k'); exact Or.inr ⟨Nat.zero_lt_succ k', st, hEq, ht, hl, he, hg, hfo, hh3⟩
      obtain ⟨st', hEq', ht', hl', he', hg', hpg', hfo', hh3'⟩ := (hStepFields k hkLt _ hPrev).1 hk
      refine ⟨?_, fun _ => ⟨st', hEq', ht', hl', he', hg', hpg', hfo', hh3'⟩⟩
      rw [show walkNode cert bi b sj a gNxt ch (k + 1) (Nat.le_of_lt hk) = .mid st' from hEq', D2DagNode.layer, ht']
  have hEnd : ∃ eEnd : D2EndState, walkNode cert bi b sj a gNxt ch a le_rfl = .endNode eEnd ∧ eEnd.lastOut = stepLastOut gStart a gNxt ch ⟨a - 1, by omega⟩ ∧ eEnd.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩ ∧ eEnd.eCur = walkPrefixE a ch a ∧
      (eEnd.h3Cur = true ↔ ∃ r : Fin a, stepHasH3 cert.gMinMax a gNxt ch r = true) := by
    have ha1Pos : 0 < a - 1 := by omega
    have ha1Lt : a - 1 < a := by omega
    obtain ⟨st, hEq, ht, hl, he, hg, _, hfo, hh3⟩ := (hMid (a - 1) ha1Lt).2 ha1Pos; have hRes := (hStepFields (a - 1) ha1Lt _ (Or.inr ⟨ha1Pos, st, hEq, ht, hl, he, hg, hfo, hh3⟩)).2 (by omega)
    have hWN : walkNode cert bi b sj a gNxt ch a le_rfl = (buildD2StepSpec cert bi b sj (walkNode cert bi b sj a gNxt ch (a - 1) (Nat.le_of_lt ha1Lt))
          (gNxt ⟨a - 1, ha1Lt⟩) (ch ⟨a - 1, ha1Lt⟩)).dst := by
      have hStep : ∀ k (hk : k ≤ a) (hkPos : 0 < k), walkNode cert bi b sj a gNxt ch k hk = (buildD2StepSpec cert bi b sj (walkNode cert bi b sj a gNxt ch (k - 1) (by omega))
            (gNxt ⟨k - 1, by omega⟩) (ch ⟨k - 1, by omega⟩)).dst := by
        intro k
        cases k with
        | zero => intro _ h; omega
        | succ m => intro _ _; rfl
      exact hStep a le_rfl (by omega)
    obtain ⟨eEnd, hEqEnd, hrest⟩ := hRes; exact ⟨eEnd, hWN.trans hEqEnd, hrest⟩
  have hSuffixBound : ∀ k (hk1 : k + 1 < a), walkPrefixL a gNxt ch (k + 1) ≤ Lj ∧ Lj - walkPrefixL a gNxt ch (k + 1) ≤ (a - 2 - k) * cert.gMaxCore +
          min (eTot - walkPrefixE a ch (k + 1)) ((a - 1 - k) * sMaxEff) * cert.gMaxTip := by
    intro k hk1
    let remL : Nat := ∑ j : Fin a,
      if k + 1 ≤ j.val then (if j.val + 1 < a then gNxt j else 0) + (ch j).tipFanSum else 0
    let remE : Nat := ∑ j : Fin a, if k + 1 ≤ j.val then (ch j).earDelta else 0
    have hLsplit : walkPrefixL a gNxt ch (k + 1) + remL = Lj := by
      dsimp only [Lj]; rw [← hSumL]; unfold walkPrefixL; dsimp only [remL]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      by_cases hlt : j.val < k + 1
      · have hnot : ¬ (k + 1 ≤ j.val) := by omega
        simp [hlt, hnot, hj]
      · have hge : k + 1 ≤ j.val := by omega
        simp [hlt, hge, hj]
    have hEsplit : walkPrefixE a ch (k + 1) + remE = walkPrefixE a ch a := by
      unfold walkPrefixE; dsimp only [remE]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      by_cases hlt : j.val < k + 1
      · have hnot : ¬ (k + 1 ≤ j.val) := by omega
        simp [hlt, hnot, hj]
      · have hge : k + 1 ≤ j.val := by omega
        simp [hlt, hge, hj]
    have hRemELe1 : remE ≤ eTot - walkPrefixE a ch (k + 1) := by omega
    have hRemELe2 : remE ≤ (a - 1 - k) * sMaxEff := by
      have hcard : (Finset.univ.filter fun j : Fin a => k + 1 ≤ j.val).card = a - 1 - k := by
        have hbij : Finset.univ.filter (fun j : Fin a => k + 1 ≤ j.val) =
            (Finset.Ico (k + 1) a).attach.image (fun x => ⟨x.val, (Finset.mem_Ico.mp x.property).2⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]; exact ⟨fun h => ⟨j.val, ⟨h, j.isLt⟩, rfl⟩, fun ⟨v, ⟨hv, _⟩, hvEq⟩ => hvEq ▸ hv⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Nat.card_Ico]; omega
      calc remE
          = ∑ j ∈ Finset.univ.filter (fun j : Fin a => k + 1 ≤ j.val), (ch j).earDelta := by dsimp only [remE]; rw [Finset.sum_filter]
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin a => k + 1 ≤ j.val), sMaxEff := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj := hch j
              cases hcj : ch j with
              | c2 => simp [D2StepChoice.earDelta]
              | c4 gT =>
                rw [hcj] at hj; simp only [D2StepChoice.earDelta, sMaxEff, hj.1, ↓reduceIte]
                split_ifs <;> omega
              | c6 diag gA gB =>
                rw [hcj] at hj; simp only [D2StepChoice.earDelta, sMaxEff, hj.1, ↓reduceIte]; omega
        _ = (a - 1 - k) * sMaxEff := by rw [Finset.sum_const, hcard, smul_eq_mul]
    have hRemLLe : remL ≤ (a - 2 - k) * cert.gMaxCore + remE * cert.gMaxTip := by
      have hSplitTerm : remL = (∑ j : Fin a, if k + 1 ≤ j.val ∧ j.val + 1 < a then gNxt j else 0) +
          (∑ j : Fin a, if k + 1 ≤ j.val then (ch j).tipFanSum else 0) := by
        dsimp only [remL]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : k + 1 ≤ j.val <;> by_cases h2 : j.val + 1 < a <;> simp [h1, h2]
      rw [hSplitTerm]
      apply Nat.add_le_add
      · have hcardC : (Finset.univ.filter fun j : Fin a => k + 1 ≤ j.val ∧ j.val + 1 < a).card =
            a - 2 - k := by
          have hbij : Finset.univ.filter (fun j : Fin a => k + 1 ≤ j.val ∧ j.val + 1 < a) = (Finset.Ico (k + 1) (a - 1)).attach.image
                (fun x => ⟨x.val, by have := (Finset.mem_Ico.mp x.property).2; omega⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
            exact ⟨fun ⟨h1, h2⟩ => ⟨j.val, ⟨h1, by omega⟩, rfl⟩, fun ⟨v, ⟨h1, h2⟩, hvEq⟩ => ⟨by have := congrArg Fin.val hvEq; dsimp at this; omega,
                by have := congrArg Fin.val hvEq; dsimp at this; omega⟩⟩
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Nat.card_Ico]; omega
        calc (∑ j : Fin a, if k + 1 ≤ j.val ∧ j.val + 1 < a then gNxt j else 0)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin a => k + 1 ≤ j.val ∧ j.val + 1 < a), gNxt j := by rw [Finset.sum_filter]
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin a => k + 1 ≤ j.val ∧ j.val + 1 < a), cert.gMaxCore := Finset.sum_le_sum fun j hj => hgCore j (Finset.mem_filter.mp hj).2.2
          _ = (a - 2 - k) * cert.gMaxCore := by rw [Finset.sum_const, hcardC, smul_eq_mul]
      · rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · have hj := hch j
          cases hcj : ch j with
          | c2 => simp [D2StepChoice.tipFanSum, D2StepChoice.earDelta]
          | c4 gT =>
            rw [hcj] at hj; simp [D2StepChoice.tipFanSum, D2StepChoice.earDelta, hj.2.2]
          | c6 diag gA gB =>
            rw [hcj] at hj; simp only [D2StepChoice.tipFanSum, D2StepChoice.earDelta]; omega
        · simp
    have hMinLe : remE ≤ min (eTot - walkPrefixE a ch (k + 1)) ((a - 1 - k) * sMaxEff) := le_min hRemELe1 hRemELe2; have hMulLe := Nat.mul_le_mul_right cert.gMaxTip hMinLe; exact ⟨by omega, by omega⟩
  have hAdm : ∀ r : Fin a, d2StepAdmissible cert b sj
      (walkNode cert bi b sj a gNxt ch r.val (Nat.le_of_lt r.isLt)) (gNxt r) (ch r) := by
    intro r
    have hERBound : walkPrefixE a ch (r.val + 1) ≤ eTot := by
      have hle : walkPrefixE a ch (r.val + 1) ≤ walkPrefixE a ch a := by
        unfold walkPrefixE
        refine Finset.sum_le_sum fun j _ => ?_
        have := j.isLt; split_ifs <;> omega
      omega
    by_cases hr0 : r.val = 0
    · have hrEq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hrEq]
      have hER0 : walkPrefixE a ch 1 ≤ eTot := by simpa [hr0] using hERBound
      change d2StepAdmissible cert b sj .root (gNxt ⟨0, by omega⟩) (ch ⟨0, by omega⟩)
      unfold d2StepAdmissible
      have h1ne : (1 == if sj then b.a1 else b.a0) = false := by rw [← ha]; simp; omega
      simp only [h1ne, Bool.false_eq_true, ↓reduceIte]
      have hcr := hch ⟨0, by omega⟩
      have hL1 : gNxt ⟨0, by omega⟩ + (ch ⟨0, by omega⟩).tipFanSum = walkPrefixL a gNxt ch 1 := by
        rw [walkPrefixL_succ a gNxt ch ⟨0, by omega⟩, walkPrefixL_zero, Nat.zero_add]
        simp only [show 0 + 1 < a by omega, ↓reduceIte]
      have hE1 : (ch ⟨0, by omega⟩).earDelta = walkPrefixE a ch 1 := by rw [walkPrefixE_succ a ch ⟨0, by omega⟩, walkPrefixE_zero, Nat.zero_add]
      have hSuf := hSuffixBound 0 (by omega)
      refine ⟨by omega, hgCore ⟨0, by omega⟩ (by omega), ?_, ?_⟩
      · cases hcc : ch ⟨0, by omega⟩ with
        | c2 => trivial
        | c4 gT =>
          rw [hcc] at hcr hE1; exact ⟨hcr.1, hcr.2.1, hcr.2.2, by rw [D2StepChoice.earDelta] at hE1; omega⟩
        | c6 diag gA gB =>
          rw [hcc] at hcr hE1; exact ⟨hcr.1, hcr.2.1, hcr.2.2, by rw [D2StepChoice.earDelta] at hE1; omega⟩
      · rw [hL1, hE1, ← ha]; simpa [Lj, eTot, sMaxEff] using hSuf
    · have hkPos : 0 < r.val := by omega
      obtain ⟨st, hEq, ht, hl, he, hg, _, _, _⟩ := (hMid r.val r.isLt).2 hkPos; rw [hEq]; unfold d2StepAdmissible
      dsimp only
      have hcr := hch r
      have hEN : st.eCur + (ch r).earDelta = walkPrefixE a ch (r.val + 1) := by rw [walkPrefixE_succ a ch r, ← he]
      refine ⟨by omega, by rw [ht, ← ha]; exact r.isLt, hg ▸ hgCore ⟨r.val - 1, by have := r.isLt; omega⟩ (by have := r.isLt; dsimp; omega), ?_, ?_, ?_⟩
      · by_cases hlast : r.val + 1 = a
        · have hbt : (st.t + 1 == if sj then b.a1 else b.a0) = true := by rw [ht, ← ha]; simp [hlast]
          simp only [hbt, ↓reduceIte]
          have hrEq : r = ⟨a - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hrEq]; exact hgEnd
        · have hbf : (st.t + 1 == if sj then b.a1 else b.a0) = false := by
            rw [ht, ← ha]; simp; omega
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact hgCore r (by have := r.isLt; omega)
      · cases hcc : ch r with
        | c2 => trivial
        | c4 gT =>
          rw [hcc] at hcr hEN; exact ⟨hcr.1, hcr.2.1, hcr.2.2, by rw [D2StepChoice.earDelta] at hEN; omega⟩
        | c6 diag gA gB =>
          rw [hcc] at hcr hEN; exact ⟨hcr.1, hcr.2.1, hcr.2.2, by rw [D2StepChoice.earDelta] at hEN; omega⟩
      · by_cases hlast : r.val + 1 = a
        · have hbt : (st.t + 1 == if sj then b.a1 else b.a0) = true := by rw [ht, ← ha]; simp [hlast]
          simp only [hbt, ↓reduceIte, Nat.add_zero]
          have hLA : walkPrefixL a gNxt ch (r.val + 1) = walkPrefixL a gNxt ch a := by congr 1
          have hLN : st.lCur + (ch r).tipFanSum = walkPrefixL a gNxt ch a := by
            rw [← hLA, walkPrefixL_succ a gNxt ch r, ← hl]; simp only [show ¬ (r.val + 1 < a) by omega, ↓reduceIte, Nat.zero_add]
          rw [hLN]; exact hSumL
        · have hbf : (st.t + 1 == if sj then b.a1 else b.a0) = false := by
            rw [ht, ← ha]; simp; omega
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          have hLN : st.lCur + gNxt r + (ch r).tipFanSum = walkPrefixL a gNxt ch (r.val + 1) := by
            rw [walkPrefixL_succ a gNxt ch r, ← hl]; simp only [show r.val + 1 < a by have := r.isLt; omega, ↓reduceIte, Nat.add_assoc]
          rw [hLN, hEN, ht, ← ha]; simpa [Lj, eTot, sMaxEff] using hSuffixBound r.val (by have := r.isLt; omega)
  exact ⟨hMid, hEnd, hAdm⟩

/-! ### Physical `D2StepChoice` Extraction & Complete `D2GeneratedTransitionsContain` Constructor -/

/-- Extract the exact `D2StepChoice` (`c2`, `c4 gT`, or `c6 diag gA gB`) for one step
from its `D2StepRimData` and `effFan: Fin D.m → Nat`. -/
def physStepChoice {D : RadialStrictVoronoiCover 30 radius} {P : Data D.center D.interiorSites} {u v : Fin D.m} {fDss : D.Face} {g : D2StepGeometry D u v fDss} (rim : D2StepRimData D P u v fDss g)
    (effFan : Fin D.m → Nat) : D2StepChoice :=
  match g.kind with
  | .c2 => .c2
  | .c4 => .c4 (effFan rim.tipA)
  | .c6 diag => .c6 diag (effFan rim.tipA) (effFan rim.tipB)

theorem physStepChoice_toBlockKind {D : RadialStrictVoronoiCover 30 radius} {P : Data D.center D.interiorSites} {u v : Fin D.m} {fDss : D.Face} {g : D2StepGeometry D u v fDss} (rim : D2StepRimData D P u v fDss g) (effFan : Fin D.m → Nat) :
    (physStepChoice rim effFan).toBlockKind = g.kind := by
  unfold physStepChoice
  cases g.kind <;> rfl

theorem physStepChoice_earDelta {D : RadialStrictVoronoiCover 30 radius} {P : Data D.center D.interiorSites} {u v : Fin D.m} {fDss : D.Face} {g : D2StepGeometry D u v fDss} (rim : D2StepRimData D P u v fDss g) (effFan : Fin D.m → Nat) :
    (physStepChoice rim effFan).earDelta = g.pocketSites.card := by
  rw [g.pocketSites_card]; unfold physStepChoice
  cases g.kind <;> rfl

theorem physStepChoice_tipFanSum {D : RadialStrictVoronoiCover 30 radius} {P : Data D.center D.interiorSites} {u v : Fin D.m} {fDss : D.Face} {g : D2StepGeometry D u v fDss} (rim : D2StepRimData D P u v fDss g) (effFan : Fin D.m → Nat) :
    (physStepChoice rim effFan).tipFanSum = ∑ w ∈ g.pocketSites, effFan w := by
  unfold physStepChoice
  cases hk : g.kind with
  | c2 =>
    rw [(g.c2_spec hk).2.1, Finset.sum_empty]; rfl
  | c4 =>
    have h4 := g.c4_spec hk; have hr4 := rim.c4_rim hk; rw [h4.2.1, Finset.sum_singleton, hr4.1]; rfl
  | c6 diag =>
    have hr6 := rim.c6_rim diag hk; rw [hr6.2.2.2.1, Finset.sum_pair hr6.2.2.1]; rfl

/-- Exact physical sector-0 step choices `(gNxt0, ch0)` extracted from `D`. -/
def physGNxt0 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (r : Fin S.a0) : Nat :=
  physicalEffFan D hT hCore hBnd (S.core0 r.succ)

def physCh0 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (r : Fin S.a0) : D2StepChoice :=
  physStepChoice (extractStepRimData0 D hT S hCore hPockets hBnd r) (physicalEffFan D hT hCore hBnd)

/-- Exact physical sector-1 step choices `(gNxt1, ch1)` extracted from `D`. -/
def physGNxt1 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (r : Fin S.a1) : Nat :=
  physicalEffFan D hT hCore hBnd (S.core1 r.succ)

def physCh1 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (r : Fin S.a1) : D2StepChoice :=
  physStepChoice (extractStepRimData1 D hT S hCore hPockets hBnd r) (physicalEffFan D hT hCore hBnd)

/-- Helper: verify the exact physical sector-0 and sector-1 preconditions of
`walkNode_invariants_and_admissible` directly from `D` and `cert`. -/
theorem physSector_walk_preconditions (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (b : D2Bucket) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : b = (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0)
    (hC6 : cert.allowC6 = false → doublePocketCount D = 0) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd
    (S.a0 = b.a0 ∧ S.a1 = b.a1 ∧ (pureShellSites D).card = cert.K - b.a0 - b.a1 ∧
     gNxt0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ = b.gY ∧
     gNxt1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ = b.gX ∧
     (∀ r : Fin S.a0, r.val + 1 < S.a0 → gNxt0 r ≤ cert.gMaxCore) ∧
     (∀ r : Fin S.a1, r.val + 1 < S.a1 → gNxt1 r ≤ cert.gMaxCore) ∧
     (∀ r : Fin S.a0, match ch0 r with
       | .c2 => True
       | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip
       | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip) ∧
     (∀ r : Fin S.a1, match ch1 r with
       | .c2 => True
       | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip
       | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip) ∧
     walkPrefixL S.a0 gNxt0 ch0 S.a0 = b.L0 ∧
     walkPrefixL S.a1 gNxt1 ch1 S.a1 = b.L1 ∧
     walkPrefixE S.a0 ch0 S.a0 = L.pockets0.card ∧
     walkPrefixE S.a1 ch1 S.a1 = L.pockets1.card ∧
     walkPrefixE S.a0 ch0 S.a0 + walkPrefixE S.a1 ch1 S.a1 = cert.K - b.a0 - b.a1) := by
  intro L gNxt0 ch0 gNxt1 ch1; have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have ha0Eq : S.a0 = b.a0 := by rw [hbkt]; rfl
  have ha1Eq : S.a1 = b.a1 := by rw [hbkt]; rfl
  have hKEq : cert.K = shellCount D := by
    have hBS := hReg.2.2.2; have hK := hGen.B_add_K; have hN := hGen.nTarget_eq; omega
  have hPureEq : (pureShellSites D).card = cert.K - b.a0 - b.a1 := by
    have hsh := S.shellCount_eq_core_add_pure; omega
  have hEffX : physicalEffFan D hT hCore hBnd bridge.pX = b.gX := by
    rw [hbkt]; unfold PhysicalD2SectorLayout.toBucket PhysicalD2SectorLayout.gXEff physicalEffFan
    cases e1Flag with
    | false =>
      change fanDegree D bridge.pX = fanDegree D bridge.pX +
        if (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = some .portX
        then 1 else 0
      have hcr : (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = none := rfl; rw [hcr]; simp
    | true =>
      let P := extractCentralPatchData D hT hCore; let cd := extractSingleEarCutData D hT hCore P hBnd
      change fanDegree D bridge.pX + (if bridge.pX = cd.sCut then 1 else 0) = fanDegree D bridge.pX + (if some (classifyCutRegion S L.pockets0 cd.sCut) = some .portX then 1 else 0)
      congr 1; unfold classifyCutRegion
      by_cases h : cd.sCut = bridge.pX
      · simp [h]
      · have hne : bridge.pX ≠ cd.sCut := Ne.symm h; simp [h, hne]; split_ifs <;> simp
  have hEffY : physicalEffFan D hT hCore hBnd bridge.pY = b.gY := by
    rw [hbkt]; unfold PhysicalD2SectorLayout.toBucket PhysicalD2SectorLayout.gYEff physicalEffFan
    cases e1Flag with
    | false =>
      change fanDegree D bridge.pY = fanDegree D bridge.pY +
        if (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = some .portY
        then 1 else 0
      have hcr : (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = none := rfl; rw [hcr]; simp
    | true =>
      let P0 := extractCentralPatchData D hT hCore
      change fanDegree D bridge.pY + (if bridge.pY = (extractSingleEarCutData D hT hCore P0 hBnd).sCut then 1 else 0) = fanDegree D bridge.pY + (if some (classifyCutRegion S L.pockets0 (extractSingleEarCutData D hT hCore P0 hBnd).sCut) = some .portY then 1 else 0)
      congr 1; unfold classifyCutRegion; have hXY := bridge.pX_ne_pY
      by_cases hY : (extractSingleEarCutData D hT hCore P0 hBnd).sCut = bridge.pY
      · simp [hY, hXY.symm]
      · have hne : bridge.pY ≠ (extractSingleEarCutData D hT hCore P0 hBnd).sCut := Ne.symm hY; simp [hY, hne]; split_ifs <;> simp
  have hgEnd0 : gNxt0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ = b.gY := by
    dsimp only [gNxt0, physGNxt0]
    have hEq : (⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ : Fin S.a0).succ =
        ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext (by have := S.a0_ge_two; simp; omega)
    rw [hEq, S.core0_end]; exact hEffY
  have hgEnd1 : gNxt1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ = b.gX := by
    dsimp only [gNxt1, physGNxt1]
    have hEq : (⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ : Fin S.a1).succ =
        ⟨S.a1, Nat.lt_succ_self S.a1⟩ := Fin.ext (by have := S.a1_ge_two; simp; omega)
    rw [hEq, S.core1_end]; exact hEffX
  have hgCore0 : ∀ r : Fin S.a0, r.val + 1 < S.a0 → gNxt0 r ≤ cert.gMaxCore := fun r _ =>
    hgMaxCore (S.core0 r.succ) (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩)
  have hgCore1 : ∀ r : Fin S.a1, r.val + 1 < S.a1 → gNxt1 r ≤ cert.gMaxCore := fun r _ =>
    hgMaxCore (S.core1 r.succ) (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
  have hch_of_rim : ∀ {u v : Fin D.m} {fDss : D.Face} (g : D2StepGeometry D u v fDss) (rim : D2StepRimData D (extractCentralPatchData D hT hCore) u v fDss g),
      match physStepChoice rim (physicalEffFan D hT hCore hBnd) with
      | .c2 => True
      | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip
      | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip := by
    intro u v fDss g rim; unfold physStepChoice
    cases hk : g.kind with
    | c2 => trivial
    | c4 =>
      have h4 := g.c4_spec hk; have hr4 := rim.c4_rim hk
      have hAl4 : cert.allowC4 = true := by
        cases h : cert.allowC4 with
        | true => rfl
        | false =>
          exfalso
          have h0 : (singlePocketSites D).card = 0 := hC4 h; exact (Finset.card_pos.mpr ⟨g.oppApex, h4.1⟩).ne' h0
      refine ⟨hAl4, hr4.1 ▸ singlePocket_effFan_ge_one D hT S hCore hBnd h4.1, hgMaxTip rim.tipA (hr4.1 ▸ (Finset.mem_filter.mp h4.1).1)⟩
    | c6 diag =>
      obtain ⟨w', _, _, _, hDblMem, _⟩ := g.c6_spec diag hk; have hr6 := rim.c6_rim diag hk
      have hAl6 : cert.allowC6 = true := by
        cases h : cert.allowC6 with
        | true => rfl
        | false =>
          exfalso
          have h0 : (doublePocketEdges D).card = 0 := hC6 h; exact (Finset.card_pos.mpr ⟨{g.oppApex, w'}, hDblMem⟩).ne' h0
      exact ⟨hAl6, hgMaxTip rim.tipA hr6.1, hgMaxTip rim.tipB hr6.2.1⟩
  have hE0 : walkPrefixE S.a0 ch0 S.a0 = L.pockets0.card := by
    unfold walkPrefixE
    have hsimp : (∑ r : Fin S.a0, if r.val < S.a0 then (ch0 r).earDelta else 0) =
        ∑ r : Fin S.a0, (extractStepGeo0 S hCore hPockets r).pocketSites.card := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [r.isLt, ↓reduceIte, ch0, physCh0, physStepChoice_earDelta]
    rw [hsimp, ← Finset.card_biUnion hpart.1]; rfl
  have hE1 : walkPrefixE S.a1 ch1 S.a1 = L.pockets1.card := by
    unfold walkPrefixE
    have hsimp : (∑ r : Fin S.a1, if r.val < S.a1 then (ch1 r).earDelta else 0) =
        ∑ r : Fin S.a1, (extractStepGeo1 S hCore hPockets r).pocketSites.card := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [r.isLt, ↓reduceIte, ch1, physCh1, physStepChoice_earDelta]
    rw [hsimp, ← Finset.card_biUnion hpart.2.1]; rfl
  have hESum : walkPrefixE S.a0 ch0 S.a0 + walkPrefixE S.a1 ch1 S.a1 = cert.K - b.a0 - b.a1 := by rw [hE0, hE1, ← Finset.card_union_of_disjoint L.pockets_disj, L.pockets_union, hPureEq]
  have hIC0Sum : (∑ r : Fin S.a0, if r.val + 1 < S.a0 then gNxt0 r else 0) =
      ∑ s ∈ S.internalCore0, physicalEffFan D hT hCore hBnd s := by
    have hEqSet : S.internalCore0 =
        (Finset.univ.filter fun r : Fin S.a0 => r.val + 1 < S.a0).image (fun r => S.core0 r.succ) := by
      ext x
      simp only [TwoDeepSectorData.internalCore0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, by congr 1; apply Fin.ext; simp; omega⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨r.succ, ⟨Nat.zero_lt_succ _, hr⟩, rfl⟩
    rw [hEqSet, Finset.sum_image (g := fun r : Fin S.a0 => S.core0 r.succ) (fun a _ b _ h => Fin.succ_inj.mp (S.core0_inj h)), Finset.sum_filter]
    rfl
  have hIC1Sum : (∑ r : Fin S.a1, if r.val + 1 < S.a1 then gNxt1 r else 0) =
      ∑ s ∈ S.internalCore1, physicalEffFan D hT hCore hBnd s := by
    have hEqSet : S.internalCore1 =
        (Finset.univ.filter fun r : Fin S.a1 => r.val + 1 < S.a1).image (fun r => S.core1 r.succ) := by
      ext x
      simp only [TwoDeepSectorData.internalCore1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, by congr 1; apply Fin.ext; simp; omega⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨r.succ, ⟨Nat.zero_lt_succ _, hr⟩, rfl⟩
    rw [hEqSet, Finset.sum_image (g := fun r : Fin S.a1 => S.core1 r.succ) (fun a _ b _ h => Fin.succ_inj.mp (S.core1_inj h)), Finset.sum_filter]
    rfl
  have hSumL0 : walkPrefixL S.a0 gNxt0 ch0 S.a0 = b.L0 := by
    have hLHS : walkPrefixL S.a0 gNxt0 ch0 S.a0 = (∑ s ∈ S.internalCore0, physicalEffFan D hT hCore hBnd s) +
        (∑ s ∈ L.pockets0, physicalEffFan D hT hCore hBnd s) := by
      unfold walkPrefixL
      have h1 : (∑ r : Fin S.a0, if r.val < S.a0 then (if r.val + 1 < S.a0 then gNxt0 r else 0) + (ch0 r).tipFanSum else 0) = (∑ r : Fin S.a0, if r.val + 1 < S.a0 then gNxt0 r else 0) + (∑ r : Fin S.a0, ∑ w ∈ (extractStepGeo0 S hCore hPockets r).pocketSites, physicalEffFan D hT hCore hBnd w) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [r.isLt, ↓reduceIte, ch0, physCh0, physStepChoice_tipFanSum]
      rw [h1, hIC0Sum, ← Finset.sum_biUnion hpart.1]; rfl
    rw [hLHS, hbkt]; unfold PhysicalD2SectorLayout.toBucket PhysicalD2SectorLayout.L0
    cases e1Flag with
    | false =>
      have hcr : (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = none := rfl
      change (∑ s ∈ S.internalCore0, fanDegree D s) + (∑ s ∈ L.pockets0, fanDegree D s) = (∑ s ∈ S.internalCore0, fanDegree D s) + (∑ s ∈ L.pockets0, fanDegree D s) +
        if (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = some .sec0
        then 1 else 0
      rw [hcr]; simp
    | true =>
      let cd := extractSingleEarCutData D hT hCore (extractCentralPatchData D hT hCore) hBnd
      have hp0Sub : L.pockets0 ⊆ pureShellSites D := fun x hx => by rw [← L.pockets_union]; exact Finset.mem_union_left _ hx
      have hdisjIC0P0 : Disjoint S.internalCore0 L.pockets0 := Disjoint.mono (by rw [S.deepShellSites_eq_union]; exact fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)) hp0Sub S.shellSites_eq_union.2
      have hSumCut : (∑ s ∈ S.internalCore0 ∪ L.pockets0, if s = cd.sCut then 1 else 0) =
          if cd.sCut ∈ S.internalCore0 ∪ L.pockets0 then 1 else 0 := by
        rw [Finset.sum_ite_eq']
      have hEffSum (A : Finset (Fin D.m)) : (∑ s ∈ A, physicalEffFan D hT hCore hBnd s) =
          (∑ s ∈ A, fanDegree D s) + ∑ s ∈ A, if s = cd.sCut then 1 else 0 := by
        exact Finset.sum_add_distrib
      rw [hEffSum, hEffSum]; have hadd := Finset.sum_union hdisjIC0P0 (f := fun s => if s = cd.sCut then 1 else 0)
      have hReg0 : (if some (classifyCutRegion S L.pockets0 cd.sCut) = some .sec0 then 1 else 0) =
          if cd.sCut ∈ S.internalCore0 ∪ L.pockets0 then 1 else 0 := by
        unfold classifyCutRegion
        have hnotX : cd.sCut ∈ S.internalCore0 ∪ L.pockets0 → cd.sCut ≠ bridge.pX := fun hm hEq => by
          rw [hEq] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp) h1
          · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 (by rw [S.deepShellSites_eq_union]; simp) (hp0Sub h2)
        have hnotY : cd.sCut ∈ S.internalCore0 ∪ L.pockets0 → cd.sCut ≠ bridge.pY := fun hm hEq => by
          rw [hEq] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp) h1
          · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 (by rw [S.deepShellSites_eq_union]; simp) (hp0Sub h2)
        by_cases hm : cd.sCut ∈ S.internalCore0 ∪ L.pockets0
        · simp [hm, hnotX hm, hnotY hm]
        · simp [hm]; split_ifs <;> simp
      change _ = (∑ s ∈ S.internalCore0, fanDegree D s) + (∑ s ∈ L.pockets0, fanDegree D s) +
        if some (classifyCutRegion S L.pockets0 cd.sCut) = some .sec0 then 1 else 0
      omega
  have hSumL1 : walkPrefixL S.a1 gNxt1 ch1 S.a1 = b.L1 := by
    have hLHS : walkPrefixL S.a1 gNxt1 ch1 S.a1 = (∑ s ∈ S.internalCore1, physicalEffFan D hT hCore hBnd s) +
        (∑ s ∈ L.pockets1, physicalEffFan D hT hCore hBnd s) := by
      unfold walkPrefixL
      have h1 : (∑ r : Fin S.a1, if r.val < S.a1 then (if r.val + 1 < S.a1 then gNxt1 r else 0) + (ch1 r).tipFanSum else 0) = (∑ r : Fin S.a1, if r.val + 1 < S.a1 then gNxt1 r else 0) + (∑ r : Fin S.a1, ∑ w ∈ (extractStepGeo1 S hCore hPockets r).pocketSites, physicalEffFan D hT hCore hBnd w) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [r.isLt, ↓reduceIte, ch1, physCh1, physStepChoice_tipFanSum]
      rw [h1, hIC1Sum, ← Finset.sum_biUnion hpart.2.1]; rfl
    rw [hLHS, hbkt]; unfold PhysicalD2SectorLayout.toBucket PhysicalD2SectorLayout.L1
    cases e1Flag with
    | false =>
      have hcr : (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = none := rfl
      change (∑ s ∈ S.internalCore1, fanDegree D s) + (∑ s ∈ L.pockets1, fanDegree D s) = (∑ s ∈ S.internalCore1, fanDegree D s) + (∑ s ∈ L.pockets1, fanDegree D s) +
        if (physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd).cutRegion = some .sec1
        then 1 else 0
      rw [hcr]; simp
    | true =>
      let cd := extractSingleEarCutData D hT hCore (extractCentralPatchData D hT hCore) hBnd
      have hp0Sub : L.pockets0 ⊆ pureShellSites D := fun x hx => by rw [← L.pockets_union]; exact Finset.mem_union_left _ hx
      have hp1Sub : L.pockets1 ⊆ pureShellSites D := fun x hx => by rw [← L.pockets_union]; exact Finset.mem_union_right _ hx
      have hdisjIC1P1 : Disjoint S.internalCore1 L.pockets1 := Disjoint.mono (by rw [S.deepShellSites_eq_union]; exact fun x hx => Finset.mem_union_right _ hx) hp1Sub S.shellSites_eq_union.2
      have hSumCut : (∑ s ∈ S.internalCore1 ∪ L.pockets1, if s = cd.sCut then 1 else 0) =
          if cd.sCut ∈ S.internalCore1 ∪ L.pockets1 then 1 else 0 := by
        rw [Finset.sum_ite_eq']
      have hEffSum (A : Finset (Fin D.m)) : (∑ s ∈ A, physicalEffFan D hT hCore hBnd s) =
          (∑ s ∈ A, fanDegree D s) + ∑ s ∈ A, if s = cd.sCut then 1 else 0 := by
        exact Finset.sum_add_distrib
      rw [hEffSum, hEffSum]; have hadd := Finset.sum_union hdisjIC1P1 (f := fun s => if s = cd.sCut then 1 else 0)
      have hReg1 : (if some (classifyCutRegion S L.pockets0 cd.sCut) = some .sec1 then 1 else 0) =
          if cd.sCut ∈ S.internalCore1 ∪ L.pockets1 then 1 else 0 := by
        unfold classifyCutRegion; have hsCutSh : cd.sCut ∈ ShellSites D := cd.sCut_shell
        have hdisj01 : Disjoint (S.internalCore0 ∪ L.pockets0) (S.internalCore1 ∪ L.pockets1) := by
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨S.internalCore0_disjoint_internalCore1, Disjoint.mono (by rw [S.deepShellSites_eq_union]; exact fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)) hp1Sub S.shellSites_eq_union.2⟩, Finset.disjoint_union_right.mpr ⟨(Disjoint.mono (by rw [S.deepShellSites_eq_union]; exact fun x hx => Finset.mem_union_right _ hx)
               hp0Sub S.shellSites_eq_union.2).symm,
             L.pockets_disj⟩⟩
        have hnotX : cd.sCut ∈ S.internalCore1 ∪ L.pockets1 → cd.sCut ≠ bridge.pX := fun hm hEq => by
          rw [hEq] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp) h1
          · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 (by rw [S.deepShellSites_eq_union]; simp) (hp1Sub h2)
        have hnotY : cd.sCut ∈ S.internalCore1 ∪ L.pockets1 → cd.sCut ≠ bridge.pY := fun hm hEq => by
          rw [hEq] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp) h1
          · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 (by rw [S.deepShellSites_eq_union]; simp) (hp1Sub h2)
        have hMemPart : cd.sCut = bridge.pX ∨ cd.sCut = bridge.pY ∨
            cd.sCut ∈ S.internalCore0 ∪ L.pockets0 ∨ cd.sCut ∈ S.internalCore1 ∪ L.pockets1 := by
          obtain ⟨hun, _⟩ := S.shellSites_eq_union; rw [hun, ← L.pockets_union] at hsCutSh; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsCutSh
          rcases hsCutSh with (((h1 | h2) | h3) | h4) | (h5 | h6)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h3)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h4)))
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h5)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ h6)))
        by_cases hm : cd.sCut ∈ S.internalCore1 ∪ L.pockets1
        · have hnot0 : cd.sCut ∉ S.internalCore0 ∪ L.pockets0 := fun h0 =>
            Finset.disjoint_left.mp hdisj01 h0 hm
          simp [hm, hnotX hm, hnotY hm, hnot0]
        · have hXY := bridge.pX_ne_pY; simp only [hm, ↓reduceIte]
          rcases hMemPart with hX | hY | h0 | h1
          · simp [hX]
          · simp [hY, hXY.symm]
          · simp [h0]; split_ifs <;> simp
          · exact (hm h1).elim
      change _ = (∑ s ∈ S.internalCore1, fanDegree D s) + (∑ s ∈ L.pockets1, fanDegree D s) +
        if some (classifyCutRegion S L.pockets0 cd.sCut) = some .sec1 then 1 else 0
      omega
  exact ⟨ha0Eq, ha1Eq, hPureEq, hgEnd0, hgEnd1, hgCore0, hgCore1, fun r => hch_of_rim _ _, fun r => hch_of_rim _ _, hSumL0, hSumL1, hE0, hE1, hESum⟩

/-- Existence of the exact single-ear cut position `aCut` inside `cd.sCut`'s outer fan. -/
theorem physSingleEarCutPos_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hCore : CoreBlockCover D) (hBnd : D2OuterBoundaryRegime D true) :
    let P := extractCentralPatchData D hT hCore; let cd := extractSingleEarCutData D hT hCore P hBnd; let iCut := (exists_unique_rimIdx P cd.sCut_shell).choose; let a := supIdx P ((finRotate P.size).symm iCut); let b := supIdx P iCut
    ∃ aCut : Fin (physicalEffFan D hT hCore hBnd cd.sCut), ownerStep D aCut.val a = cd.kPrev ∧ ownerStep D (physicalEffFan D hT hCore hBnd cd.sCut + 1) a = b ∧ (∀ t : Fin (physicalEffFan D hT hCore hBnd cd.sCut), t ≠ aCut →
        let k := ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a
        k ∈ cd.ordBnd ∧ boundaryEdgeApex D k = cd.sCut) ∧
      shellBoundaryEdges D cd.sCut = (Finset.univ.erase aCut).image (fun t : Fin (physicalEffFan D hT hCore hBnd cd.sCut) =>
            ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a) := by
  intro P cd iCut a b; have hiCut : P.vertex iCut = cd.sCut := (exists_unique_rimIdx P cd.sCut_shell).choose_spec.1; have hsf := (singleEar_outer_fan_structure D P cd iCut).2.2 hiCut
  have hgEq : fanDegree D (P.vertex iCut) + (if P.vertex iCut = cd.sCut then 1 else 0) =
      physicalEffFan D hT hCore hBnd cd.sCut := by
    simp [hiCut, physicalEffFan, P, cd]
  have hEqS : shellBoundaryEdges D cd.sCut = shellBoundaryEdges D (P.vertex iCut) := by rw [hiCut]
  rw [hEqS]
  generalize hgE : physicalEffFan D hT hCore hBnd cd.sCut = gEff at hgEq ⊢
  subst hgEq; obtain ⟨aCut, h1, h2, h3, h4⟩ := hsf
  refine ⟨aCut, h1, h2, fun t ht => ?_, h4⟩
  have h3' := h3 t ht; exact ⟨h3'.1, h3'.2.trans hiCut⟩

/-- When `e1Flag = true`, extract the exact index `aCut: Fin (physicalEffFan ... cd.sCut)`
within `cd.sCut`'s outer fan (`singleEar_outer_fan_structure`). -/
def physSingleEarCutPos (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hCore : CoreBlockCover D) (hBnd : D2OuterBoundaryRegime D true) : Fin (physicalEffFan D hT hCore hBnd
      (extractSingleEarCutData D hT hCore (extractCentralPatchData D hT hCore) hBnd).sCut) :=
  (physSingleEarCutPos_exists D hT hCore hBnd).choose

theorem physSingleEarCutPos_spec (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hCore : CoreBlockCover D) (hBnd : D2OuterBoundaryRegime D true) :
    let P := extractCentralPatchData D hT hCore; let cd := extractSingleEarCutData D hT hCore P hBnd; let iCut := (exists_unique_rimIdx P cd.sCut_shell).choose; let a := supIdx P ((finRotate P.size).symm iCut); let b := supIdx P iCut; let aCut := physSingleEarCutPos D hT hCore hBnd
    ownerStep D aCut.val a = cd.kPrev ∧
    ownerStep D (physicalEffFan D hT hCore hBnd cd.sCut + 1) a = b ∧
    (∀ t : Fin (physicalEffFan D hT hCore hBnd cd.sCut), t ≠ aCut →
      let k := ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a
      k ∈ cd.ordBnd ∧ boundaryEdgeApex D k = cd.sCut) ∧
    shellBoundaryEdges D cd.sCut = (Finset.univ.erase aCut).image (fun t : Fin (physicalEffFan D hT hCore hBnd cd.sCut) =>
          ownerStep D (if t.val < aCut.val then t.val else t.val + 1) a) :=
  (physSingleEarCutPos_exists D hT hCore hBnd).choose_spec

/-- Exact `D2CutOption` compiled from a symbolic cut quadruple via `bg`'s slot maps. -/
def slotCutOpt {cert : D2BundleCert} {bi : Nat} {bktDP : D2BucketDP} (bg : D2BucketGeneratorComplete cert bi bktDP)
    (rawC : D2SymFace × D2SymBnd × D2SymFace × D2SymBnd) : D2CutOption :=
  ⟨bg.faceSlot rawC.1, bg.bndOrdSlot rawC.2.1, bg.faceSlot rawC.2.2.1, bg.bndCutSlot rawC.2.2.2⟩

/-- Exact symbolic-fan cut placement record: pairs `cutLoc: Option D2CutPlacement`
with the exact `aCut = physSingleEarCutPos` offset inside the matching port or step
`cutOpts` list, needed by Section 4's K2 oracle realization. -/
def D2CutLocExact (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (bi : Nat) (bktDP : D2BucketDP) (bg : D2BucketGeneratorComplete cert bi bktDP)
    (e0 e1 : D2EndState) (cutLoc : Option D2CutPlacement) : Prop :=
  match e1Flag, hBnd with
  | false, _ => cutLoc = none
  | true, hBndT =>
      let P := extractCentralPatchData D hT hCore; let cd := extractSingleEarCutData D hT hCore P hBndT; let aCut := physSingleEarCutPos D hT hCore hBndT; let b := bktDP.bucket; let gNxt0 := physGNxt0 D hT S hCore hBndT; let ch0 := physCh0 D hT S hCore hPockets hBndT; let gNxt1 := physGNxt1 D hT S hCore hBndT; let ch1 := physCh1 D hT S hCore hPockets hBndT; let rim0 := extractStepRimData0 D hT S hCore hPockets hBndT
      let rim1 := extractStepRimData1 D hT S hCore hPockets hBndT
      (cd.sCut = bridge.pX ∧
        let sp := buildD2PortFanSpec cert bi b false e1.lastOut e0.firstOut
        ∃ hlt : aCut.val < sp.cutOpts.length, cutLoc = some (.portX (slotCutOpt bg (sp.cutOpts[aCut.val]'hlt)))) ∨
      (cd.sCut = bridge.pY ∧
        let sp := buildD2PortFanSpec cert bi b true e0.lastOut e1.firstOut
        ∃ hlt : aCut.val < sp.cutOpts.length, cutLoc = some (.portY (slotCutOpt bg (sp.cutOpts[aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a0, 0 < r.val ∧ cd.sCut = S.core0 r.castSucc ∧
        let sp := walkStepSpec cert bi b false S.a0 gNxt0 ch0 r
        ∃ hlt : (ch0 r).tipFanSum + aCut.val < sp.cutOpts.length, cutLoc = some (.sec0 r.val (slotCutOpt bg (sp.cutOpts[(ch0 r).tipFanSum + aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a1, 0 < r.val ∧ cd.sCut = S.core1 r.castSucc ∧
        let sp := walkStepSpec cert bi b true S.a1 gNxt1 ch1 r
        ∃ hlt : (ch1 r).tipFanSum + aCut.val < sp.cutOpts.length, cutLoc = some (.sec1 r.val (slotCutOpt bg (sp.cutOpts[(ch1 r).tipFanSum + aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a0, (extractStepGeo0 S hCore hPockets r).kind = .c4 ∧ cd.sCut = (rim0 r).tipA ∧
        let sp := walkStepSpec cert bi b false S.a0 gNxt0 ch0 r
        ∃ hlt : aCut.val < sp.cutOpts.length, cutLoc = some (.sec0 r.val (slotCutOpt bg (sp.cutOpts[aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a0, ∃ diag, (extractStepGeo0 S hCore hPockets r).kind = .c6 diag ∧ cd.sCut = (rim0 r).tipA ∧
        let sp := walkStepSpec cert bi b false S.a0 gNxt0 ch0 r
        ∃ hlt : aCut.val < sp.cutOpts.length, cutLoc = some (.sec0 r.val (slotCutOpt bg (sp.cutOpts[aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a0, ∃ diag, (extractStepGeo0 S hCore hPockets r).kind = .c6 diag ∧ cd.sCut = (rim0 r).tipB ∧
        let sp := walkStepSpec cert bi b false S.a0 gNxt0 ch0 r
        ∃ hlt : physicalEffFan D hT hCore hBndT (rim0 r).tipA + aCut.val < sp.cutOpts.length, cutLoc = some (.sec0 r.val (slotCutOpt bg (sp.cutOpts[physicalEffFan D hT hCore hBndT (rim0 r).tipA + aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a1, (extractStepGeo1 S hCore hPockets r).kind = .c4 ∧ cd.sCut = (rim1 r).tipA ∧
        let sp := walkStepSpec cert bi b true S.a1 gNxt1 ch1 r
        ∃ hlt : aCut.val < sp.cutOpts.length, cutLoc = some (.sec1 r.val (slotCutOpt bg (sp.cutOpts[aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a1, ∃ diag, (extractStepGeo1 S hCore hPockets r).kind = .c6 diag ∧ cd.sCut = (rim1 r).tipA ∧
        let sp := walkStepSpec cert bi b true S.a1 gNxt1 ch1 r
        ∃ hlt : aCut.val < sp.cutOpts.length, cutLoc = some (.sec1 r.val (slotCutOpt bg (sp.cutOpts[aCut.val]'hlt)))) ∨
      (∃ r : Fin S.a1, ∃ diag, (extractStepGeo1 S hCore hPockets r).kind = .c6 diag ∧ cd.sCut = (rim1 r).tipB ∧
        let sp := walkStepSpec cert bi b true S.a1 gNxt1 ch1 r
        ∃ hlt : physicalEffFan D hT hCore hBndT (rim1 r).tipA + aCut.val < sp.cutOpts.length, cutLoc = some (.sec1 r.val (slotCutOpt bg (sp.cutOpts[physicalEffFan D hT hCore hBndT (rim1 r).tipA + aCut.val]'hlt))))

/-- Helper: extract the `aCutVal`-th cut option from `buildD2SooFan` when `cert.e1Flag = true`. -/
theorem buildD2SooFan_cutOpt_at (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) (he1 : cert.e1Flag = true) {aCutVal : Nat} (hlt : aCutVal < sig.g) :
    let sp := buildD2SooFan cert bi b sig oL oR gbp gbn gLc endRole firstRad
    ∃ hcl : aCutVal < sp.cutOpts.length,
      let rawC := sp.cutOpts[aCutVal]'hcl
      rawC ∈ sp.cutOpts ∧ rawC.1 ∈ sp.faces ∧ rawC.2.1 ∈ sp.bnds := by
  intro sp; obtain ⟨hfl, hbl, hcut⟩ := buildD2SooFan_spec cert bi b sig oL oR gbp gbn gLc endRole firstRad; obtain ⟨hcl, h0⟩ := hcut he1; have h0c := h0 ⟨aCutVal, hlt⟩
  have hcl' : aCutVal < sp.cutOpts.length := by dsimp only [sp]; omega
  refine ⟨hcl', List.getElem_mem _, ?_, ?_⟩
  · rw [h0c.1]; exact List.getElem_mem _
  · rw [h0c.2]; exact List.getElem_mem _

/-- Helper: extract the `aCutVal`-th cut option from `buildD2PortFanSpec`. -/
theorem buildD2PortFanSpec_cutOpt_at (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (isY : Bool) (op on : D2OutOpt) (he1 : cert.e1Flag = true) {aCutVal : Nat} (hlt : aCutVal < if isY then b.gY else b.gX) :
    let sp := buildD2PortFanSpec cert bi b isY op on
    ∃ hcl : aCutVal < sp.cutOpts.length,
      let rawC := sp.cutOpts[aCutVal]'hcl
      rawC ∈ sp.cutOpts ∧ rawC.1 ∈ sp.faces ∧ rawC.2.1 ∈ sp.bnds := by
  unfold buildD2PortFanSpec; exact buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt

private theorem cutOpt_idx_append_right {f1 : List D2SymFace} {b1 : List D2SymBnd} {c1 : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)} {fan : D2SymFanSpec} {off aCutVal : Nat} (hcLen : c1.length = off) (h : ∃ hcl : aCutVal < fan.cutOpts.length,
      let rawC := fan.cutOpts[aCutVal]'hcl
      rawC ∈ fan.cutOpts ∧ rawC.1 ∈ fan.faces ∧ rawC.2.1 ∈ fan.bnds) :
    ∃ hcl : off + aCutVal < (c1 ++ fan.cutOpts).length,
      let rawC := (c1 ++ fan.cutOpts)[off + aCutVal]'hcl
      rawC ∈ c1 ++ fan.cutOpts ∧ rawC.1 ∈ f1 ++ fan.faces ∧ rawC.2.1 ∈ b1 ++ fan.bnds := by
  obtain ⟨hcl, hc, hf, hb⟩ := h
  have hlt : off + aCutVal < (c1 ++ fan.cutOpts).length := by rw [List.length_append, hcLen]; omega
  refine ⟨hlt, ?_⟩
  have hge : c1.length ≤ off + aCutVal := by omega
  have hget : (c1 ++ fan.cutOpts)[off + aCutVal]'hlt = fan.cutOpts[aCutVal]'hcl := by rw [List.getElem_append_right hge]; congr 1; omega
  dsimp only; rw [hget]
  exact ⟨List.mem_append_right _ hc, List.mem_append_right _ hf, List.mem_append_right _ hb⟩

private theorem cutOpt_idx_append_left {f0 f2 : List D2SymFace} {b2 : List D2SymBnd} {c2 : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)} {fan : D2SymFanSpec} {aCutVal : Nat} (h : ∃ hcl : aCutVal < fan.cutOpts.length,
      let rawC := fan.cutOpts[aCutVal]'hcl
      rawC ∈ fan.cutOpts ∧ rawC.1 ∈ fan.faces ∧ rawC.2.1 ∈ fan.bnds) :
    ∃ hcl : aCutVal < (fan.cutOpts ++ c2).length,
      let rawC := (fan.cutOpts ++ c2)[aCutVal]'hcl
      rawC ∈ fan.cutOpts ++ c2 ∧ rawC.1 ∈ (f0 ++ fan.faces) ++ f2 ∧ rawC.2.1 ∈ fan.bnds ++ b2 := by
  obtain ⟨hcl, hc, hf, hb⟩ := h
  have hlt : aCutVal < (fan.cutOpts ++ c2).length := by rw [List.length_append]; omega
  refine ⟨hlt, ?_⟩
  have hget : (fan.cutOpts ++ c2)[aCutVal]'hlt = fan.cutOpts[aCutVal]'hcl := List.getElem_append_left hcl
  dsimp only; rw [hget]
  exact ⟨List.mem_append_left _ hc, List.mem_append_left _ (List.mem_append_right _ hf), List.mem_append_left _ hb⟩

private theorem cutOpt_idx_left_left {f0 f1 f2 : List D2SymFace} {b1 b2 : List D2SymBnd} {c1 c2 : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)} {fan : D2SymFanSpec} {aCutVal : Nat} (h : ∃ hcl : aCutVal < fan.cutOpts.length,
      let rawC := fan.cutOpts[aCutVal]'hcl
      rawC ∈ fan.cutOpts ∧ rawC.1 ∈ fan.faces ∧ rawC.2.1 ∈ fan.bnds) :
    ∃ hcl : aCutVal < ((fan.cutOpts ++ c1) ++ c2).length,
      let rawC := ((fan.cutOpts ++ c1) ++ c2)[aCutVal]'hcl
      rawC ∈ (fan.cutOpts ++ c1) ++ c2 ∧
        rawC.1 ∈ ((f0 ++ fan.faces) ++ f1) ++ f2 ∧ rawC.2.1 ∈ (fan.bnds ++ b1) ++ b2 := by
  obtain ⟨hcl, hc, hf, hb⟩ := h
  have hlt1 : aCutVal < (fan.cutOpts ++ c1).length := by rw [List.length_append]; omega
  have hlt : aCutVal < ((fan.cutOpts ++ c1) ++ c2).length := by rw [List.length_append]; omega
  refine ⟨hlt, ?_⟩
  have hget : ((fan.cutOpts ++ c1) ++ c2)[aCutVal]'hlt = fan.cutOpts[aCutVal]'hcl := by rw [List.getElem_append_left hlt1, List.getElem_append_left hcl]
  dsimp only; rw [hget]
  exact ⟨List.mem_append_left _ (List.mem_append_left _ hc), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hf)), List.mem_append_left _ (List.mem_append_left _ hb)⟩

private theorem cutOpt_idx_prefix_only {f0 : List D2SymFace} {fan : D2SymFanSpec} {aCutVal : Nat} (h : ∃ hcl : aCutVal < fan.cutOpts.length,
      let rawC := fan.cutOpts[aCutVal]'hcl
      rawC ∈ fan.cutOpts ∧ rawC.1 ∈ fan.faces ∧ rawC.2.1 ∈ fan.bnds) :
    ∃ hcl : aCutVal < fan.cutOpts.length,
      let rawC := fan.cutOpts[aCutVal]'hcl
      rawC ∈ fan.cutOpts ∧ rawC.1 ∈ f0 ++ fan.faces ∧ rawC.2.1 ∈ fan.bnds := by
  obtain ⟨hcl, hc, hf, hb⟩ := h; exact ⟨hcl, hc, List.mem_append_right _ hf, hb⟩

private theorem cutOpt_idx_mid {f0 f2 : List D2SymFace} {b1 b2 : List D2SymBnd} {c1 c2 : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)} {fan : D2SymFanSpec} {off aCutVal : Nat} (hcLen : c1.length = off) (h : ∃ hcl : aCutVal < fan.cutOpts.length,
      let rawC := fan.cutOpts[aCutVal]'hcl
      rawC ∈ fan.cutOpts ∧ rawC.1 ∈ fan.faces ∧ rawC.2.1 ∈ fan.bnds) :
    ∃ hcl : off + aCutVal < ((c1 ++ fan.cutOpts) ++ c2).length,
      let rawC := ((c1 ++ fan.cutOpts) ++ c2)[off + aCutVal]'hcl
      rawC ∈ (c1 ++ fan.cutOpts) ++ c2 ∧
        rawC.1 ∈ (f0 ++ fan.faces) ++ f2 ∧ rawC.2.1 ∈ (b1 ++ fan.bnds) ++ b2 := by
  obtain ⟨hcl, hc, hf, hb⟩ := h
  have hlt1 : off + aCutVal < (c1 ++ fan.cutOpts).length := by rw [List.length_append, hcLen]; omega
  have hlt : off + aCutVal < ((c1 ++ fan.cutOpts) ++ c2).length := by rw [List.length_append]; omega
  refine ⟨hlt, ?_⟩
  have hge : c1.length ≤ off + aCutVal := by omega
  have hget : ((c1 ++ fan.cutOpts) ++ c2)[off + aCutVal]'hlt = fan.cutOpts[aCutVal]'hcl := by rw [List.getElem_append_left hlt1, List.getElem_append_right hge]; congr 1; omega
  dsimp only; rw [hget]
  exact ⟨List.mem_append_left _ (List.mem_append_right _ hc), List.mem_append_left _ (List.mem_append_right _ hf), List.mem_append_left _ (List.mem_append_right _ hb)⟩

/-- Helper: extract the exact `(ch.tipFanSum + aCutVal)`-th cut option from `fanC` of
`buildD2StepSpec` at `src = .mid st`. -/
theorem buildD2StepSpec_cutOpt_of_core (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (st : D2StepState) (gNxt : Nat) (ch : D2StepChoice) (he1 : cert.e1Flag = true) (htPos : 0 < st.t) {aCutVal : Nat} (hlt : aCutVal < st.gCur) :
    let sp := buildD2StepSpec cert bi b sj (.mid st) gNxt ch
    ∃ hcl : ch.tipFanSum + aCutVal < sp.cutOpts.length,
      let rawC := sp.cutOpts[ch.tipFanSum + aCutVal]'hcl
      rawC ∈ sp.cutOpts ∧ rawC.1 ∈ sp.faces ∧ rawC.2.1 ∈ sp.bnds := by
  intro sp; dsimp only [sp]; unfold buildD2StepSpec; dsimp only; simp only [htPos, ↓reduceIte]
  cases ch with
  | c2 =>
    dsimp only [D2StepChoice.tipFanSum]; exact cutOpt_idx_append_right rfl (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)
  | c4 gT =>
    dsimp only [D2StepChoice.tipFanSum]; exact cutOpt_idx_append_right ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1 (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)
  | c6 diag gA gB =>
    dsimp only [D2StepChoice.tipFanSum]
    refine cutOpt_idx_append_right ?_ (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)
    rw [List.length_append, ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1, ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1]

/-- Helper: extract the exact `aCutVal`-th cut option from `fanT` of a `C4` step. -/
theorem buildD2StepSpec_cutOpt_of_c4 (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (src : D2DagNode) (gNxt gT : Nat) (he1 : cert.e1Flag = true) {aCutVal : Nat} (hlt : aCutVal < gT) :
    let sp := buildD2StepSpec cert bi b sj src gNxt (.c4 gT)
    ∃ hcl : aCutVal < sp.cutOpts.length,
      let rawC := sp.cutOpts[aCutVal]'hcl
      rawC ∈ sp.cutOpts ∧ rawC.1 ∈ sp.faces ∧ rawC.2.1 ∈ sp.bnds := by
  intro sp; dsimp only [sp]; unfold buildD2StepSpec; dsimp only
  cases src with
  | root =>
    simp only [Nat.lt_irrefl, ↓reduceIte]; exact cutOpt_idx_prefix_only (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)
  | mid st =>
    by_cases ht : 0 < st.t
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_append_left (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_prefix_only (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)
  | endNode st =>
    by_cases ht : 0 < if sj then b.a1 else b.a0
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_append_left (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_prefix_only (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hlt)

/-- Helper: extract the exact `aCutVal`-th cut option from `fanA` of a `C6` step. -/
theorem buildD2StepSpec_cutOpt_of_c6A (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (src : D2DagNode) (gNxt : Nat) (diag : Bool) (gA gB : Nat) (he1 : cert.e1Flag = true) {aCutVal : Nat} (hltA : aCutVal < gA) :
    let sp := buildD2StepSpec cert bi b sj src gNxt (.c6 diag gA gB)
    ∃ hcl : aCutVal < sp.cutOpts.length,
      let rawC := sp.cutOpts[aCutVal]'hcl
      rawC ∈ sp.cutOpts ∧ rawC.1 ∈ sp.faces ∧ rawC.2.1 ∈ sp.bnds := by
  intro sp; dsimp only [sp]; unfold buildD2StepSpec; dsimp only
  cases src with
  | root =>
    simp only [Nat.lt_irrefl, ↓reduceIte]; exact cutOpt_idx_append_left (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltA)
  | mid st =>
    by_cases ht : 0 < st.t
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_left_left (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltA)
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_append_left (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltA)
  | endNode st =>
    by_cases ht : 0 < if sj then b.a1 else b.a0
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_left_left (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltA)
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_append_left (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltA)

/-- Helper: extract the exact `(gA + aCutVal)`-th cut option from `fanB` of a `C6` step. -/
theorem buildD2StepSpec_cutOpt_of_c6B (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (src : D2DagNode) (gNxt : Nat) (diag : Bool) (gA gB : Nat) (he1 : cert.e1Flag = true) {aCutVal : Nat} (hltB : aCutVal < gB) :
    let sp := buildD2StepSpec cert bi b sj src gNxt (.c6 diag gA gB)
    ∃ hcl : gA + aCutVal < sp.cutOpts.length,
      let rawC := sp.cutOpts[gA + aCutVal]'hcl
      rawC ∈ sp.cutOpts ∧ rawC.1 ∈ sp.faces ∧ rawC.2.1 ∈ sp.bnds := by
  intro sp; dsimp only [sp]; unfold buildD2StepSpec; dsimp only
  cases src with
  | root =>
    simp only [Nat.lt_irrefl, ↓reduceIte]; exact cutOpt_idx_append_right ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1 (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltB)
  | mid st =>
    by_cases ht : 0 < st.t
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_mid ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1 (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltB)
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_append_right ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1 (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltB)
  | endNode st =>
    by_cases ht : 0 < if sj then b.a1 else b.a0
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_mid ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1 (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltB)
    · simp only [ht, ↓reduceIte]; exact cutOpt_idx_append_right ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1 (buildD2SooFan_cutOpt_at cert bi b _ _ _ _ _ _ _ _ he1 hltB)

/-- Standalone cut-placement existence theorem for `d2GeneratedTransitionsContain_of_complete_of_data`
(keeps the main constructor fast and modular). -/
theorem physCutLoc_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (bi : Nat) (bktDP : D2BucketDP)
    (bg : D2BucketGeneratorComplete cert bi bktDP) (he1 : cert.e1Flag = e1Flag) (hEffX : physicalEffFan D hT hCore hBnd bridge.pX = bktDP.bucket.gX) (hEffY : physicalEffFan D hT hCore hBnd bridge.pY = bktDP.bucket.gY) (e0 e1 : D2EndState) (hcapF0 : e0.firstOut.gCap ≤ 2) (hcapL0 : e0.lastOut.gCap ≤ 2) (hcapF1 : e1.firstOut.gCap ≤ 2) (hcapL1 : e1.lastOut.gCap ≤ 2) (sec0Path sec1Path : List D2SectorTrans)
    (hLen0 : sec0Path.length = S.a0) (hLen1 : sec1Path.length = S.a1) (hMid0 : ∀ r : Fin S.a0, 0 < r.val → ∃ st : D2StepState, walkNode cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt) = .mid st ∧ st.t = r.val ∧ st.gCur = physicalEffFan D hT hCore hBnd (S.core0 r.castSucc)) (hMid1 : ∀ r : Fin S.a1, 0 < r.val → ∃ st : D2StepState,
      walkNode cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt) = .mid st ∧
      st.t = r.val ∧ st.gCur = physicalEffFan D hT hCore hBnd (S.core1 r.castSucc))
    (hSpec0 : ∀ r : Fin S.a0,
      let tr := sec0Path[r.val]'(by rw [hLen0]; exact r.isLt); let sp := walkStepSpec cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r
      tr.faceIdxs.toList = sp.faces.map bg.faceSlot ∧
      tr.bndIdxs.toList = sp.bnds.map bg.bndOrdSlot ∧
      tr.cutOpts.toList = sp.cutOpts.map (slotCutOpt bg))
    (hSpec1 : ∀ r : Fin S.a1,
      let tr := sec1Path[r.val]'(by rw [hLen1]; exact r.isLt); let sp := walkStepSpec cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r
      tr.faceIdxs.toList = sp.faces.map bg.faceSlot ∧
      tr.bndIdxs.toList = sp.bnds.map bg.bndOrdSlot ∧
      tr.cutOpts.toList = sp.cutOpts.map (slotCutOpt bg)) :
    let jn : D2JoinSpec := ⟨bg.nodeId0 (.endNode e0), bg.nodeId1 (.endNode e1), bg.fanXId e1.lastOut e0.firstOut, bg.fanYId e0.lastOut e1.firstOut⟩
    ∃ cutLoc : Option D2CutPlacement, (match cert.e1Flag, cutLoc with
      | false, none => True
      | true, some (.sec0 idx c) =>
          ∃ hidx : idx < sec0Path.length, c ∈ sec0Path[idx].cutOpts.toList ∧ c.ordFaceIdx ∈ sec0Path[idx].faceIdxs.toList ∧ c.ordBndIdx ∈ sec0Path[idx].bndIdxs.toList
      | true, some (.sec1 idx c) =>
          ∃ hidx : idx < sec1Path.length, c ∈ sec1Path[idx].cutOpts.toList ∧ c.ordFaceIdx ∈ sec1Path[idx].faceIdxs.toList ∧ c.ordBndIdx ∈ sec1Path[idx].bndIdxs.toList
      | true, some (.portX c) =>
          let fanX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
          c ∈ fanX.cutOpts.toList ∧ c.ordFaceIdx ∈ fanX.faceIdxs.toList ∧ c.ordBndIdx ∈ fanX.bndIdxs.toList
      | true, some (.portY c) =>
          let fanY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
          c ∈ fanY.cutOpts.toList ∧ c.ordFaceIdx ∈ fanY.faceIdxs.toList ∧ c.ordBndIdx ∈ fanY.bndIdxs.toList
      | _, _ => False) ∧
      D2CutLocExact D hT S hCore hPockets hBnd cert bi bktDP bg e0 e1 cutLoc := by
  intro jn
  cases e1Flag with
  | false => exact ⟨none, by simp [he1], rfl⟩
  | true =>
    let P := extractCentralPatchData D hT hCore; let cd := extractSingleEarCutData D hT hCore P hBnd; let aCut := physSingleEarCutPos D hT hCore hBnd
    have hMk {fList : List D2SymFace} {bList : List D2SymBnd} {cList : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)} {rawC : D2SymFace × D2SymBnd × D2SymFace × D2SymBnd} (hc : rawC ∈ cList) (hf : rawC.1 ∈ fList) (hb : rawC.2.1 ∈ bList) :
        let c := slotCutOpt bg rawC
        c ∈ cList.map (slotCutOpt bg) ∧
        c.ordFaceIdx ∈ fList.map bg.faceSlot ∧
        c.ordBndIdx ∈ bList.map bg.bndOrdSlot :=
      ⟨List.mem_map.mpr ⟨rawC, hc, rfl⟩, List.mem_map.mpr ⟨rawC.1, hf, rfl⟩, List.mem_map.mpr ⟨rawC.2.1, hb, rfl⟩⟩
    have hsCutSh : cd.sCut ∈ ShellSites D := cd.sCut_shell; obtain ⟨hun, _⟩ := S.shellSites_eq_union; have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets; rw [hun, ← hpart.2.2.2.1] at hsCutSh; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsCutSh
    rcases hsCutSh with (((hX | hY) | hIC0) | hIC1) | (hP0 | hP1)
    · have hlt : aCut.val < bktDP.bucket.gX := by rw [← hEffX, ← hX]; exact aCut.isLt
      obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2PortFanSpec_cutOpt_at cert bi bktDP.bucket false e1.lastOut e0.firstOut he1 hlt; obtain ⟨hcM, hfM, hbM⟩ := hMk hrc hrf hrb; have hfx := bg.fanX_complete e1.lastOut e0.firstOut hcapL1 hcapF0
      refine ⟨some (.portX (slotCutOpt bg ((buildD2PortFanSpec cert bi bktDP.bucket false e1.lastOut e0.firstOut).cutOpts[aCut.val]'hcl))), ?_, Or.inl ⟨hX, hcl, rfl⟩⟩
      simp only [he1]; dsimp only [jn]; rw [hfx.2.1, hfx.2.2.1, hfx.2.2.2]; exact ⟨hcM, hfM, hbM⟩
    · have hlt : aCut.val < bktDP.bucket.gY := by rw [← hEffY, ← hY]; exact aCut.isLt
      obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2PortFanSpec_cutOpt_at cert bi bktDP.bucket true e0.lastOut e1.firstOut he1 hlt; obtain ⟨hcM, hfM, hbM⟩ := hMk hrc hrf hrb; have hfy := bg.fanY_complete e0.lastOut e1.firstOut hcapL0 hcapF1
      refine ⟨some (.portY (slotCutOpt bg ((buildD2PortFanSpec cert bi bktDP.bucket true e0.lastOut e1.firstOut).cutOpts[aCut.val]'hcl))), ?_, Or.inr (Or.inl ⟨hY, hcl, rfl⟩)⟩
      simp only [he1]; dsimp only [jn]; rw [hfy.2.1, hfy.2.2.1, hfy.2.2.2]; exact ⟨hcM, hfM, hbM⟩
    · obtain ⟨i, hi, hiEq⟩ := Finset.mem_image.mp hIC0; have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2; let r : Fin S.a0 := ⟨i.val, hi2⟩; obtain ⟨st, hstEq, ht, hg⟩ := hMid0 r hi1
      have hlt : aCut.val < st.gCur := by rw [hg, show S.core0 r.castSucc = cd.sCut from hiEq]; exact aCut.isLt
      obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_core cert bi bktDP.bucket false st (physGNxt0 D hT S hCore hBnd r) (physCh0 D hT S hCore hPockets hBnd r) he1 (by dsimp [r] at ht; omega) hlt; have hsp := hSpec0 r; let spW := walkStepSpec cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r
      have hwsEq : spW = buildD2StepSpec cert bi bktDP.bucket false (.mid st)
            (physGNxt0 D hT S hCore hBnd r) (physCh0 D hT S hCore hPockets hBnd r) := by
        dsimp only [spW]; unfold walkStepSpec; rw [hstEq]
      have hcl' : (physCh0 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val < spW.cutOpts.length := by rw [hwsEq]; exact hcl
      have hrc' : spW.cutOpts[(physCh0 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val]'hcl' ∈
          spW.cutOpts := by simpa only [hwsEq] using hrc
      have hrf' : (spW.cutOpts[(physCh0 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val]'hcl').1 ∈
          spW.faces := by simpa only [hwsEq] using hrf
      have hrb' : (spW.cutOpts[(physCh0 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val]'hcl').2.1 ∈
          spW.bnds := by simpa only [hwsEq] using hrb
      obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
      refine ⟨some (.sec0 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inl ⟨r, hi1, hiEq.symm, hcl', rfl⟩))⟩
      simp only [he1]; refine ⟨by rw [hLen0]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩
    · obtain ⟨i, hi, hiEq⟩ := Finset.mem_image.mp hIC1; have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2; let r : Fin S.a1 := ⟨i.val, hi2⟩; obtain ⟨st, hstEq, ht, hg⟩ := hMid1 r hi1
      have hlt : aCut.val < st.gCur := by rw [hg, show S.core1 r.castSucc = cd.sCut from hiEq]; exact aCut.isLt
      obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_core cert bi bktDP.bucket true st (physGNxt1 D hT S hCore hBnd r) (physCh1 D hT S hCore hPockets hBnd r) he1 (by dsimp [r] at ht; omega) hlt; have hsp := hSpec1 r; let spW := walkStepSpec cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r
      have hwsEq : spW = buildD2StepSpec cert bi bktDP.bucket true (.mid st)
            (physGNxt1 D hT S hCore hBnd r) (physCh1 D hT S hCore hPockets hBnd r) := by
        dsimp only [spW]; unfold walkStepSpec; rw [hstEq]
      have hcl' : (physCh1 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val < spW.cutOpts.length := by rw [hwsEq]; exact hcl
      have hrc' : spW.cutOpts[(physCh1 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val]'hcl' ∈
          spW.cutOpts := by simpa only [hwsEq] using hrc
      have hrf' : (spW.cutOpts[(physCh1 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val]'hcl').1 ∈
          spW.faces := by simpa only [hwsEq] using hrf
      have hrb' : (spW.cutOpts[(physCh1 D hT S hCore hPockets hBnd r).tipFanSum + aCut.val]'hcl').2.1 ∈
          spW.bnds := by simpa only [hwsEq] using hrb
      obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
      refine ⟨some (.sec1 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hi1, hiEq.symm, hcl', rfl⟩)))⟩
      simp only [he1]; refine ⟨by rw [hLen1]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩
    · obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP0; have hsp := hSpec0 r; let spW := walkStepSpec cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r
      cases hk : (extractStepGeo0 S hCore hPockets r).kind with
      | c2 =>
        rw [((extractStepGeo0 S hCore hPockets r).c2_spec hk).2.1] at hsr; exact (Finset.notMem_empty _ hsr).elim
      | c4 =>
        have h4 := (extractStepGeo0 S hCore hPockets r).c4_spec hk; have hr4 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c4_rim hk; rw [h4.2.1, Finset.mem_singleton] at hsr; have hsTEq : cd.sCut = (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA := hsr.trans hr4.1.symm
        have hch4 : physCh0 D hT S hCore hPockets hBnd r =
            .c4 (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA) := by
          unfold physCh0 physStepChoice; simp [hk]
        have hws4 : spW = buildD2StepSpec cert bi bktDP.bucket false (walkNode cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt0 D hT S hCore hBnd r)
              (.c4 (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA)) := by
          dsimp only [spW]; unfold walkStepSpec; rw [hch4]
        obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_c4 cert bi bktDP.bucket false (walkNode cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt0 D hT S hCore hBnd r) (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA) he1 (by rw [← hsTEq]; exact aCut.isLt)
        have hcl' : aCut.val < spW.cutOpts.length := by rw [hws4]; exact hcl
        have hrc' : spW.cutOpts[aCut.val]'hcl' ∈ spW.cutOpts := by simpa only [hws4] using hrc
        have hrf' : (spW.cutOpts[aCut.val]'hcl').1 ∈ spW.faces := by simpa only [hws4] using hrf
        have hrb' : (spW.cutOpts[aCut.val]'hcl').2.1 ∈ spW.bnds := by simpa only [hws4] using hrb
        obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
        refine ⟨some (.sec0 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hk, hsTEq, hcl', rfl⟩))))⟩
        simp only [he1]; refine ⟨by rw [hLen0]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩
      | c6 diag =>
        have hr6 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c6_rim diag hk
        have hch6 : physCh0 D hT S hCore hPockets hBnd r = .c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB) := by
          unfold physCh0 physStepChoice; simp [hk]
        have hws6 : spW = buildD2StepSpec cert bi bktDP.bucket false (walkNode cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt0 D hT S hCore hBnd r) (.c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA)
                (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB)) := by
          dsimp only [spW]; unfold walkStepSpec; rw [hch6]
        rw [hr6.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hsr
        rcases hsr with hA | hB'
        · obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_c6A cert bi bktDP.bucket false (walkNode cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt0 D hT S hCore hBnd r) diag (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB) he1
              (by rw [← hA]; exact aCut.isLt)
          have hcl' : aCut.val < spW.cutOpts.length := by rw [hws6]; exact hcl
          have hrc' : spW.cutOpts[aCut.val]'hcl' ∈ spW.cutOpts := by simpa only [hws6] using hrc
          have hrf' : (spW.cutOpts[aCut.val]'hcl').1 ∈ spW.faces := by simpa only [hws6] using hrf
          have hrb' : (spW.cutOpts[aCut.val]'hcl').2.1 ∈ spW.bnds := by simpa only [hws6] using hrb
          obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
          refine ⟨some (.sec0 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, diag, hk, hA, hcl', rfl⟩)))))⟩
          simp only [he1]; refine ⟨by rw [hLen0]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩
        · obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_c6B cert bi bktDP.bucket false (walkNode cert bi bktDP.bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt0 D hT S hCore hBnd r) diag (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB) he1
              (by rw [← hB']; exact aCut.isLt)
          have hcl' : physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA +
              aCut.val < spW.cutOpts.length := by rw [hws6]; exact hcl
          have hrc' : spW.cutOpts[physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA + aCut.val]'hcl' ∈
              spW.cutOpts := by simpa only [hws6] using hrc
          have hrf' : (spW.cutOpts[physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA + aCut.val]'hcl').1 ∈
              spW.faces := by simpa only [hws6] using hrf
          have hrb' : (spW.cutOpts[physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA + aCut.val]'hcl').2.1 ∈
              spW.bnds := by simpa only [hws6] using hrb
          obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
          refine ⟨some (.sec0 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, diag, hk, hB', hcl', rfl⟩))))))⟩
          simp only [he1]; refine ⟨by rw [hLen0]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩
    · obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP1; have hsp := hSpec1 r; let spW := walkStepSpec cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r
      cases hk : (extractStepGeo1 S hCore hPockets r).kind with
      | c2 =>
        rw [((extractStepGeo1 S hCore hPockets r).c2_spec hk).2.1] at hsr; exact (Finset.notMem_empty _ hsr).elim
      | c4 =>
        have h4 := (extractStepGeo1 S hCore hPockets r).c4_spec hk; have hr4 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c4_rim hk; rw [h4.2.1, Finset.mem_singleton] at hsr; have hsTEq : cd.sCut = (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA := hsr.trans hr4.1.symm
        have hch4 : physCh1 D hT S hCore hPockets hBnd r =
            .c4 (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA) := by
          unfold physCh1 physStepChoice; simp [hk]
        have hws4 : spW = buildD2StepSpec cert bi bktDP.bucket true (walkNode cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt1 D hT S hCore hBnd r)
              (.c4 (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA)) := by
          dsimp only [spW]; unfold walkStepSpec; rw [hch4]
        obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_c4 cert bi bktDP.bucket true (walkNode cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt1 D hT S hCore hBnd r) (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA) he1 (by rw [← hsTEq]; exact aCut.isLt)
        have hcl' : aCut.val < spW.cutOpts.length := by rw [hws4]; exact hcl
        have hrc' : spW.cutOpts[aCut.val]'hcl' ∈ spW.cutOpts := by simpa only [hws4] using hrc
        have hrf' : (spW.cutOpts[aCut.val]'hcl').1 ∈ spW.faces := by simpa only [hws4] using hrf
        have hrb' : (spW.cutOpts[aCut.val]'hcl').2.1 ∈ spW.bnds := by simpa only [hws4] using hrb
        obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
        refine ⟨some (.sec1 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hk, hsTEq, hcl', rfl⟩)))))))⟩
        simp only [he1]; refine ⟨by rw [hLen1]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩
      | c6 diag =>
        have hr6 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c6_rim diag hk
        have hch6 : physCh1 D hT S hCore hPockets hBnd r = .c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB) := by
          unfold physCh1 physStepChoice; simp [hk]
        have hws6 : spW = buildD2StepSpec cert bi bktDP.bucket true (walkNode cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt1 D hT S hCore hBnd r) (.c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA)
                (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB)) := by
          dsimp only [spW]; unfold walkStepSpec; rw [hch6]
        rw [hr6.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hsr
        rcases hsr with hA | hB'
        · obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_c6A cert bi bktDP.bucket true (walkNode cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt1 D hT S hCore hBnd r) diag (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB) he1
              (by rw [← hA]; exact aCut.isLt)
          have hcl' : aCut.val < spW.cutOpts.length := by rw [hws6]; exact hcl
          have hrc' : spW.cutOpts[aCut.val]'hcl' ∈ spW.cutOpts := by simpa only [hws6] using hrc
          have hrf' : (spW.cutOpts[aCut.val]'hcl').1 ∈ spW.faces := by simpa only [hws6] using hrf
          have hrb' : (spW.cutOpts[aCut.val]'hcl').2.1 ∈ spW.bnds := by simpa only [hws6] using hrb
          obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
          refine ⟨some (.sec1 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, diag, hk, hA, hcl', rfl⟩))))))))⟩
          simp only [he1]; refine ⟨by rw [hLen1]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩
        · obtain ⟨hcl, hrc, hrf, hrb⟩ := buildD2StepSpec_cutOpt_of_c6B cert bi bktDP.bucket true (walkNode cert bi bktDP.bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) r.val (Nat.le_of_lt r.isLt)) (physGNxt1 D hT S hCore hBnd r) diag (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB) he1
              (by rw [← hB']; exact aCut.isLt)
          have hcl' : physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA +
              aCut.val < spW.cutOpts.length := by rw [hws6]; exact hcl
          have hrc' : spW.cutOpts[physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA + aCut.val]'hcl' ∈
              spW.cutOpts := by simpa only [hws6] using hrc
          have hrf' : (spW.cutOpts[physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA + aCut.val]'hcl').1 ∈
              spW.faces := by simpa only [hws6] using hrf
          have hrb' : (spW.cutOpts[physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA + aCut.val]'hcl').2.1 ∈
              spW.bnds := by simpa only [hws6] using hrb
          obtain ⟨hcM, hfM, hbM⟩ := hMk hrc' hrf' hrb'
          refine ⟨some (.sec1 r.val (slotCutOpt bg _)), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, diag, hk, hB', hcl', rfl⟩))))))))⟩
          simp only [he1]; refine ⟨by rw [hLen1]; exact r.isLt, ?_⟩; rw [hsp.1, hsp.2.1, hsp.2.2]; exact ⟨hcM, hfM, hbM⟩

/-- Complete canonical automaton execution record for a physical cover `D` inside
bucket `bi` of a `D2BundleGeneratorComplete cert`: records the exact generated
sector-0 and sector-1 transition paths, join spec, and (when `e1Flag = true`)
exact cut-chord placement matching `extractSingleEarCutData`. -/
def d2GeneratedTransitionsContain_of_complete_of_data (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 3 ≤ cert.gMinMax → ∃ s ∈ ShellSites D, cert.gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    D2GeneratedTransitionsContain cert (cert.bucketDPs[bi]'hbi)
      (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd) := by
  let trace := extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd; let bktDP := cert.bucketDPs[bi]'hbi; let bg := hGen.bktGen bi hbi; let b := bktDP.bucket; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd
  have hpre := physSector_walk_preconditions D hT hReg S hCore hPockets hBnd cert hGen b hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6; have hESumAll : walkPrefixE S.a0 ch0 S.a0 + walkPrefixE S.a1 ch1 S.a1 = cert.K - b.a0 - b.a1 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw0 := walkNode_invariants_and_admissible cert bi b false S.a0 gNxt0 ch0 hpre.1 S.a0_ge_two hpre.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.1 (by omega); have hw1 := walkNode_invariants_and_admissible cert bi b true S.a1 gNxt1 ch1 hpre.2.1 S.a1_ge_two hpre.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.1 (by omega); let e0 := hw0.2.1.choose
  have he0 := hw0.2.1.choose_spec; let e1 := hw1.2.1.choose; have he1St := hw1.2.1.choose_spec; have hAdm0 := hw0.2.2; have hAdm1 := hw1.2.2; let idx0 (r : Fin S.a0) : Nat := bg.sec0Idx (walkNode cert bi b false S.a0 gNxt0 ch0 r.val (Nat.le_of_lt r.isLt)) (gNxt0 r) (ch0 r); let idx1 (r : Fin S.a1) : Nat := bg.sec1Idx (walkNode cert bi b true S.a1 gNxt1 ch1 r.val (Nat.le_of_lt r.isLt)) (gNxt1 r) (ch1 r)
  have htr0 (r : Fin S.a0) := bg.sec0_trans_complete _ (gNxt0 r) (ch0 r) (hAdm0 r); have htr1 (r : Fin S.a1) := bg.sec1_trans_complete _ (gNxt1 r) (ch1 r) (hAdm1 r); let sec0Path : List D2SectorTrans := (List.finRange S.a0).map fun r => bktDP.sec0Trans[idx0 r]'(htr0 r).1; let sec1Path : List D2SectorTrans := (List.finRange S.a1).map fun r => bktDP.sec1Trans[idx1 r]'(htr1 r).1
  let jn : D2JoinSpec := ⟨bg.nodeId0 (.endNode e0), bg.nodeId1 (.endNode e1), bg.fanXId e1.lastOut e0.firstOut, bg.fanYId e0.lastOut e1.firstOut⟩
  have hcapF0 : e0.firstOut.gCap ≤ 2 := by
    rw [he0.2.2.1]; unfold stepFirstOut
    cases ch0 ⟨0, by have := S.a0_ge_two; omega⟩ <;> simp [mkOutOpt]
  have hcapL0 : e0.lastOut.gCap ≤ 2 := by
    rw [he0.2.1]; unfold stepLastOut
    cases ch0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ <;> simp [mkOutOpt]
  have hcapF1 : e1.firstOut.gCap ≤ 2 := by
    rw [he1St.2.2.1]; unfold stepFirstOut
    cases ch1 ⟨0, by have := S.a1_ge_two; omega⟩ <;> simp [mkOutOpt]
  have hcapL1 : e1.lastOut.gCap ≤ 2 := by
    rw [he1St.2.1]; unfold stepLastOut
    cases ch1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ <;> simp [mkOutOpt]
  have hEffX : physicalEffFan D hT hCore hBnd bridge.pX = b.gX := by
    have := hpre.2.2.2.2.1; dsimp only [gNxt1, physGNxt1] at this
    have hEq : (⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ : Fin S.a1).succ =
        ⟨S.a1, Nat.lt_succ_self S.a1⟩ := Fin.ext (by have := S.a1_ge_two; simp; omega)
    rwa [hEq, S.core1_end] at this
  have hEffY : physicalEffFan D hT hCore hBnd bridge.pY = b.gY := by
    have := hpre.2.2.2.1; dsimp only [gNxt0, physGNxt0] at this
    have hEq : (⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ : Fin S.a0).succ =
        ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext (by have := S.a0_ge_two; simp; omega)
    rwa [hEq, S.core0_end] at this
  have hh3Act : 3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨ e0.h3Cur = true ∨ e1.h3Cur = true := by
    intro h3; obtain ⟨s, hsSh, hsGe⟩ := hMinMaxSite h3; obtain ⟨hun, _⟩ := S.shellSites_eq_union; have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets; rw [hun, ← hpart.2.2.2.1] at hsSh; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsSh
    rcases hsSh with (((hX | hY) | hIC0) | hIC1) | (hP0 | hP1)
    · left; rw [bg.portGe3_eq, decide_eq_true_eq]; left; rw [← hEffX, ← hX]; exact hsGe
    · left; rw [bg.portGe3_eq, decide_eq_true_eq]; right; rw [← hEffY, ← hY]; exact hsGe
    · right; left; rw [he0.2.2.2.2]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hIC0; have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
      let r : Fin S.a0 := ⟨i.val - 1, by omega⟩
      have hsucc : r.succ = i := Fin.ext (by simp [r]; omega)
      refine ⟨r, ?_⟩
      simp only [stepHasH3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨h3, Or.inl ⟨by dsimp [r]; omega, by dsimp [gNxt0, physGNxt0]; rwa [hsucc]⟩⟩
    · right; right; rw [he1St.2.2.2.2]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hIC1; have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
      let r : Fin S.a1 := ⟨i.val - 1, by omega⟩
      have hsucc : r.succ = i := Fin.ext (by simp [r]; omega)
      refine ⟨r, ?_⟩
      simp only [stepHasH3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨h3, Or.inl ⟨by dsimp [r]; omega, by dsimp [gNxt1, physGNxt1]; rwa [hsucc]⟩⟩
    · right; left; rw [he0.2.2.2.2]
      obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP0
      refine ⟨r, ?_⟩
      simp only [stepHasH3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨h3, Or.inr ?_⟩
      dsimp only [ch0, physCh0, physStepChoice]
      cases hk : (extractStepGeo0 S hCore hPockets r).kind with
      | c2 =>
        rw [((extractStepGeo0 S hCore hPockets r).c2_spec hk).2.1] at hsr; exact (Finset.notMem_empty _ hsr).elim
      | c4 =>
        have h4 := (extractStepGeo0 S hCore hPockets r).c4_spec hk; have hr4 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c4_rim hk; rw [h4.2.1, Finset.mem_singleton] at hsr; simp [hr4.1, ← hsr, hsGe]
      | c6 diag =>
        have hr6 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c6_rim diag hk; rw [hr6.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hsr
        rcases hsr with rfl | rfl <;> simp [hsGe]
    · right; right; rw [he1St.2.2.2.2]
      obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP1
      refine ⟨r, ?_⟩
      simp only [stepHasH3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨h3, Or.inr ?_⟩
      dsimp only [ch1, physCh1, physStepChoice]
      cases hk : (extractStepGeo1 S hCore hPockets r).kind with
      | c2 =>
        rw [((extractStepGeo1 S hCore hPockets r).c2_spec hk).2.1] at hsr; exact (Finset.notMem_empty _ hsr).elim
      | c4 =>
        have h4 := (extractStepGeo1 S hCore hPockets r).c4_spec hk; have hr4 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c4_rim hk; rw [h4.2.1, Finset.mem_singleton] at hsr; simp [hr4.1, ← hsr, hsGe]
      | c6 diag =>
        have hr6 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c6_rim diag hk; rw [hr6.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hsr
        rcases hsr with rfl | rfl <;> simp [hsGe]
  have hE01Sum : e0.eCur + e1.eCur = bktDP.eTot := by
    rw [he0.2.2.2.1, he1St.2.2.2.1, bg.eTot_eq]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hjnMem : jn ∈ bktDP.joins.toList := bg.joins_complete e0 e1 hcapF0 hcapL0 hcapF1 hcapL1 hE01Sum hh3Act
  have hCutEx := physCutLoc_exists D hT hReg S hCore hPockets hBnd cert bi bktDP bg he1 hEffX hEffY e0 e1 hcapF0 hcapL0 hcapF1 hcapL1 sec0Path sec1Path (by simp [sec0Path]) (by simp [sec1Path]) (fun r hr => by
      obtain ⟨st, hstEq, ht, _, _, hg, _, _, _⟩ := (hw0.1 r.val r.isLt).2 hr
      refine ⟨st, hstEq, ht, ?_⟩
      rw [hg]; dsimp only [gNxt0, physGNxt0]
      have hsucc : (⟨r.val - 1, by omega⟩ : Fin S.a0).succ = r.castSucc := Fin.ext (by simp; omega)
      rw [hsucc])
    (fun r hr => by
      obtain ⟨st, hstEq, ht, _, _, hg, _, _, _⟩ := (hw1.1 r.val r.isLt).2 hr
      refine ⟨st, hstEq, ht, ?_⟩
      rw [hg]; dsimp only [gNxt1, physGNxt1]
      have hsucc : (⟨r.val - 1, by omega⟩ : Fin S.a1).succ = r.castSucc := Fin.ext (by simp; omega)
      rw [hsucc])
    (fun r => by
      have hs := (htr0 r).2; simp only [sec0Path, List.getElem_map, List.getElem_finRange]
      exact ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩)
    (fun r => by
      have hs := (htr1 r).2; simp only [sec1Path, List.getElem_map, List.getElem_finRange]
      exact ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩)
  exact {
    e1_match := he1
    eTot_match := by rw [bg.eTot_eq]; exact hpre.2.2.1
    jn := jn
    jn_mem := hjnMem
    sec0Path := sec0Path
    sec1Path := sec1Path
    sec0_sub := by
      have h := isSubseq_of_strictMono_get bktDP.sec0Trans.toList S.a0 idx0 (fun r => by simpa using (htr0 r).1) (fun r1 r2 hlt => bg.sec0_idx_layer_mono _ _ _ _ _ _ (hAdm0 r1) (hAdm0 r2) (by
            have h1 := (hw0.1 r1.val r1.isLt).1; have h2 := (hw0.1 r2.val r2.isLt).1; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
            rw [h1, h2]; exact hlt))
      simpa [sec0Path] using h
    sec1_sub := by
      have h := isSubseq_of_strictMono_get bktDP.sec1Trans.toList S.a1 idx1 (fun r => by simpa using (htr1 r).1) (fun r1 r2 hlt => bg.sec1_idx_layer_mono _ _ _ _ _ _ (hAdm1 r1) (hAdm1 r2) (by
            have h1 := (hw1.1 r1.val r1.isLt).1; have h2 := (hw1.1 r2.val r2.isLt).1; simp only [↓reduceIte] at h1 h2
            rw [h1, h2]; exact hlt))
      simpa [sec1Path] using h
    sec0_len := by simp [sec0Path]
    sec1_len := by simp [sec1Path]
    sec0_kinds := fun r => by
      simp only [sec0Path, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]; have hbk : (bktDP.sec0Trans[idx0 r]'(htr0 r).1).blockKind = (ch0 r).toBlockKind := (htr0 r).2.2.2.1; rw [hbk]; exact physStepChoice_toBlockKind _ _
    sec1_kinds := fun r => by
      simp only [sec1Path, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]; have hbk : (bktDP.sec1Trans[idx1 r]'(htr1 r).1).blockKind = (ch1 r).toBlockKind := (htr1 r).2.2.2.1; rw [hbk]; exact physStepChoice_toBlockKind _ _
    sec0_walk := by
      have h := foldl_walk_path S.a0 (fun i => bg.nodeId0 (walkNode cert bi b false S.a0 gNxt0 ch0 i.val (Nat.le_of_lt_succ i.isLt))) sec0Path (by simp [sec0Path]) (fun r => by
          have hs := (htr0 r).2; simp only [sec0Path, List.getElem_map, List.getElem_finRange]
          exact ⟨hs.1, hs.2.1⟩)
        0 bg.root0_zero
      rw [he0.1] at h; exact h
    sec1_walk := by
      have h := foldl_walk_path S.a1 (fun i => bg.nodeId1 (walkNode cert bi b true S.a1 gNxt1 ch1 i.val (Nat.le_of_lt_succ i.isLt))) sec1Path (by simp [sec1Path]) (fun r => by
          have hs := (htr1 r).2; simp only [sec1Path, List.getElem_map, List.getElem_finRange]
          exact ⟨hs.1, hs.2.1⟩)
        0 bg.root1_zero
      rw [he1St.1] at h; exact h
    h3_active := fun h3 => by
      have heTot : e0.eCur + e1.eCur = (cert.bucketDPs[bi]'hbi).eTot := hE01Sum
      rcases hh3Act h3 with hp | h0 | h1
      · exact Or.inl hp
      · exact Or.inr (Or.inl (by rw [(bg.end0_node e0 (by omega)).2]; exact h0))
      · exact Or.inr (Or.inr (by rw [(bg.end1_node e1 (by omega)).2]; exact h1))
    cutLoc := hCutEx.choose
    cut_valid := hCutEx.choose_spec.1
  }

private theorem exists_choose_spec_right {α : Type*} {p q : α → Prop} (h : ∃ x, p x ∧ q x) :
    q h.choose :=
  h.choose_spec.2

private theorem map_finRange_get {α : Type*} {n : ℕ} (f : Fin n → α) (r : Fin n) (h : r.val < ((List.finRange n).map f).length) :
    ((List.finRange n).map f)[r.val]'h = f r := by
  simp

/-- Unpacking lemma exposing the exact symbolic walk endpoints, transitions, join,
and cut placement of `d2GeneratedTransitionsContain_of_complete_of_data` for Section 4. -/
theorem d2GeneratedTransitionsContain_of_complete_of_data_spec (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 3 ≤ cert.gMinMax → ∃ s ∈ ShellSites D, cert.gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    let bktDP := cert.bucketDPs[bi]'hbi; let bg := hGen.bktGen bi hbi; let b := bktDP.bucket; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd
    let auto := d2GeneratedTransitionsContain_of_complete_of_data D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite
    ∃ e0 e1 : D2EndState, walkNode cert bi b false S.a0 gNxt0 ch0 S.a0 le_rfl = .endNode e0 ∧ walkNode cert bi b true S.a1 gNxt1 ch1 S.a1 le_rfl = .endNode e1 ∧ e0.firstOut.gCap ≤ 2 ∧ e0.lastOut.gCap ≤ 2 ∧ e1.firstOut.gCap ≤ 2 ∧ e1.lastOut.gCap ≤ 2 ∧ auto.jn = ⟨bg.nodeId0 (.endNode e0), bg.nodeId1 (.endNode e1), bg.fanXId e1.lastOut e0.firstOut, bg.fanYId e0.lastOut e1.firstOut⟩ ∧ (∀ r : Fin S.a0,
        d2StepAdmissible cert b false (walkNode cert bi b false S.a0 gNxt0 ch0 r.val (Nat.le_of_lt r.isLt)) (gNxt0 r) (ch0 r) ∧
        let tr := auto.sec0Path[r.val]'(by rw [auto.sec0_len]; exact r.isLt); let sp := walkStepSpec cert bi b false S.a0 gNxt0 ch0 r
        tr.faceIdxs.toList = sp.faces.map bg.faceSlot ∧
        tr.bndIdxs.toList = sp.bnds.map bg.bndOrdSlot ∧
        tr.cutOpts.toList = sp.cutOpts.map (slotCutOpt bg) ∧
        tr.piAngleNum = sp.piAngleNum bg.T) ∧
      (∀ r : Fin S.a1, d2StepAdmissible cert b true (walkNode cert bi b true S.a1 gNxt1 ch1 r.val (Nat.le_of_lt r.isLt)) (gNxt1 r) (ch1 r) ∧
        let tr := auto.sec1Path[r.val]'(by rw [auto.sec1_len]; exact r.isLt); let sp := walkStepSpec cert bi b true S.a1 gNxt1 ch1 r
        tr.faceIdxs.toList = sp.faces.map bg.faceSlot ∧
        tr.bndIdxs.toList = sp.bnds.map bg.bndOrdSlot ∧
        tr.cutOpts.toList = sp.cutOpts.map (slotCutOpt bg) ∧
        tr.piAngleNum = sp.piAngleNum bg.T) ∧
      D2CutLocExact D hT S hCore hPockets hBnd cert bi bktDP bg e0 e1 auto.cutLoc := by
  intro bktDP bg b gNxt0 ch0 gNxt1 ch1 auto; have hpre := physSector_walk_preconditions D hT hReg S hCore hPockets hBnd cert hGen b hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6; have hESumAll : walkPrefixE S.a0 ch0 S.a0 + walkPrefixE S.a1 ch1 S.a1 = cert.K - b.a0 - b.a1 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw0 := walkNode_invariants_and_admissible cert bi b false S.a0 gNxt0 ch0 hpre.1 S.a0_ge_two hpre.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.1 (by omega); have hw1 := walkNode_invariants_and_admissible cert bi b true S.a1 gNxt1 ch1 hpre.2.1 S.a1_ge_two hpre.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  refine ⟨hw0.2.1.choose, hw1.2.1.choose, hw0.2.1.choose_spec.1, hw1.2.1.choose_spec.1, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [hw0.2.1.choose_spec.2.2.1]; unfold stepFirstOut
    cases ch0 ⟨0, by have := S.a0_ge_two; omega⟩ <;> simp [mkOutOpt]
  · rw [hw0.2.1.choose_spec.2.1]; unfold stepLastOut
    cases ch0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ <;> simp [mkOutOpt]
  · rw [hw1.2.1.choose_spec.2.2.1]; unfold stepFirstOut
    cases ch1 ⟨0, by have := S.a1_ge_two; omega⟩ <;> simp [mkOutOpt]
  · rw [hw1.2.1.choose_spec.2.1]; unfold stepLastOut
    cases ch1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ <;> simp [mkOutOpt]
  · intro r; have hAdm := hw0.2.2 r; have htr := (bg.sec0_trans_complete _ _ _ hAdm).2
    refine ⟨hAdm, ?_⟩
    have hget : auto.sec0Path[r.val]'(by rw [auto.sec0_len]; exact r.isLt) = bktDP.sec0Trans[bg.sec0Idx (walkNode cert bi b false S.a0 gNxt0 ch0 r.val (Nat.le_of_lt r.isLt))
          (gNxt0 r) (ch0 r)]'(bg.sec0_trans_complete _ _ _ hAdm).1 :=
      map_finRange_get (fun r' : Fin S.a0 =>
        bktDP.sec0Trans[bg.sec0Idx (walkNode cert bi b false S.a0 gNxt0 ch0 r'.val (Nat.le_of_lt r'.isLt)) (gNxt0 r') (ch0 r')]'(bg.sec0_trans_complete _ _ _ (hw0.2.2 r')).1) r _
    dsimp only; rw [hget]
    exact ⟨htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2⟩
  · intro r; have hAdm := hw1.2.2 r; have htr := (bg.sec1_trans_complete _ _ _ hAdm).2
    refine ⟨hAdm, ?_⟩
    have hget : auto.sec1Path[r.val]'(by rw [auto.sec1_len]; exact r.isLt) = bktDP.sec1Trans[bg.sec1Idx (walkNode cert bi b true S.a1 gNxt1 ch1 r.val (Nat.le_of_lt r.isLt))
          (gNxt1 r) (ch1 r)]'(bg.sec1_trans_complete _ _ _ hAdm).1 :=
      map_finRange_get (fun r' : Fin S.a1 =>
        bktDP.sec1Trans[bg.sec1Idx (walkNode cert bi b true S.a1 gNxt1 ch1 r'.val (Nat.le_of_lt r'.isLt)) (gNxt1 r') (ch1 r')]'(bg.sec1_trans_complete _ _ _ (hw1.2.2 r')).1) r _
    dsimp only; rw [hget]
    exact ⟨htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2⟩
  · exact exists_choose_spec_right _

/-- **Primary Hook 1 (`d2GeneratedTransitionsContain_of_complete`)**:
specialized to `extractD2PhysicalSectorTrace` (using `TwoDeepSectorData.ofBridge D bridge`). -/
def d2GeneratedTransitionsContain_of_complete (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 3 ≤ cert.gMinMax → ∃ s ∈ ShellSites D, cert.gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    D2GeneratedTransitionsContain cert (cert.bucketDPs[bi]'hbi)
      (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd) :=
  d2GeneratedTransitionsContain_of_complete_of_data D hT hReg (TwoDeepSectorData.ofBridge D bridge) hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite

/-! ## Section 4: K2 Oracle Matching Bridge (`d2OracleMatchesPhysical_of_certifiedK2`) -/

/-! ### Section 4a: Algebraic Linearity, `erase`-Sum Identities & Oracle Cert Adapter -/

/-- Normalized squared edge length `‖p_u - p_v‖² / (4 R²)` at fixed scale `upperRadius`. -/
def normSq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (u v : Fin D.m) : ℝ := sqDist (scaledCenter D u) (scaledCenter D v) / (4 * upperRadius ^ 2)

/-- Normalized edge length `‖p_v - p_u‖ / (2 R)` at fixed scale `upperRadius`. -/
def normLen {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (u v : Fin D.m) : ℝ := length (vsub (scaledCenter D v) (scaledCenter D u)) / (2 * upperRadius)

theorem normSq_symm {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (u v : Fin D.m) :
    normSq D u v = normSq D v u := by
  unfold normSq; rw [sqDist_swap]

theorem normLen_symm {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (u v : Fin D.m) :
    normLen D u v = normLen D v u := by
  unfold normLen; rw [length_vsub_swap]

/-- Exact CCW directed-edge characterization of any face triple `(v0, v1, v2)` with
`f.val = {v0, v1, v2}` and `(v0, v1) ∈ directedEdges (positiveTriangle f)`. -/
theorem directedEdges_of_ccw_triple {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : D.Face) {v0 v1 v2 : Fin D.m} (hval : f.val = {v0, v1, v2}) (hdir : (v0, v1) ∈ directedEdges (positiveTriangle f)) : v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
    directedEdges (positiveTriangle f) = {(v0, v1), (v1, v2), (v2, v0)} := by
  let t := positiveTriangle f; have htv : ({t.a, t.b, t.c} : Finset (Fin D.m)) = {v0, v1, v2} := (positiveTriangle_vertices f).trans hval; have hvalid := positiveTriangle_valid D.normalizedCover f
  have hcard : ({v0, v1, v2} : Finset (Fin D.m)).card = 3 := by rw [← hval]; exact face_val_card_three D f
  have h01 : v0 ≠ v1 := by
    intro h; subst h; rw [Finset.insert_idem] at hcard; have := Finset.card_le_two (a := v0) (b := v2); omega
  have h12 : v1 ≠ v2 := by
    intro h; subst h
    have heq : ({v0, v1, v1} : Finset (Fin D.m)) = {v0, v1} := by ext x; simp
    rw [heq] at hcard; have := Finset.card_le_two (a := v0) (b := v1); omega
  have h02 : v0 ≠ v2 := by
    intro h; subst h
    have heq : ({v0, v1, v0} : Finset (Fin D.m)) = {v0, v1} := by ext x; simp; tauto
    rw [heq] at hcard; have := Finset.card_le_two (a := v0) (b := v1); omega
  have hmem : ∀ x, x ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) ↔ x ∈ ({v0, v1, v2} : Finset (Fin D.m)) := by intro x; rw [htv]
  have hdir' : (v0, v1) = (t.a, t.b) ∨ (v0, v1) = (t.b, t.c) ∨ (v0, v1) = (t.c, t.a) := by simpa [directedEdges, Finset.mem_insert, Finset.mem_singleton] using hdir
  refine ⟨h01, h12, h02, ?_⟩
  rcases hdir' with h | h | h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    have hc : t.c = v2 := by
      have hm := (hmem t.c).mp (by simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact (hm.resolve_left hvalid.2.2.1).resolve_left hvalid.2.1.1.symm
    subst hc; rfl
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    have ha : t.a = v2 := by
      have hm := (hmem t.a).mp (by simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact (hm.resolve_left hvalid.1.1).resolve_left hvalid.2.2.1.symm
    subst ha; unfold directedEdges; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    have hb : t.b = v2 := by
      have hm := (hmem t.b).mp (by simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact (hm.resolve_left hvalid.2.1.1).resolve_left hvalid.1.1.symm
    subst hb; unfold directedEdges; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Exact linearity of `physicalTriangleWeight` minus `dualFaceWeight` on any positively
oriented triple `(v0, v1, v2)` of face `f`. -/
theorem physicalTriangleWeight_sub_dualFaceWeight {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec) {v0 v1 v2 : Fin D.m} (hval : f.val = {v0, v1, v2}) (hdir : (v0, v1) ∈ directedEdges (positiveTriangle f)) : physicalTriangleWeight sp (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) - dualFaceWeight W f =
      ((sp.p0 : ℝ) - W.p v0) * faceVertexAngle f v0 +
      ((sp.p1 : ℝ) - W.p v1) * faceVertexAngle f v1 +
      ((sp.p2 : ℝ) - W.p v2) * faceVertexAngle f v2 +
      ((sp.l0 : ℝ) - W.lx (v1, v2)) * normSq D v1 v2 +
      ((sp.l1 : ℝ) - W.lx (v2, v0)) * normSq D v2 v0 +
      ((sp.l2 : ℝ) - W.lx (v0, v1)) * normSq D v0 v1 +
      ((sp.m0 : ℝ) - W.le (v1, v2)) * normLen D v1 v2 +
      ((sp.m1 : ℝ) - W.le (v2, v0)) * normLen D v2 v0 +
      ((sp.m2 : ℝ) - W.le (v0, v1)) * normLen D v0 v1 := by
  obtain ⟨h01, h12, h02, hDE⟩ := directedEdges_of_ccw_triple D f hval hdir; have hlam := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hang_scale (x y z : Fin D.m) : angle (vsub (D.center y) (D.center x)) (vsub (D.center z) (D.center x)) = angle (vsub (scaledCenter D y) (scaledCenter D x))
        (vsub (scaledCenter D z) (scaledCenter D x)) := by
    have hs1 : vsub (scaledCenter D y) (scaledCenter D x) =
        DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • vsub (D.center y) (D.center x) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub (scaledCenter D z) (scaledCenter D x) =
        DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • vsub (D.center z) (D.center x) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    rw [hs1, hs2, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.angle_smul_of_pos hlam]
  let t := positiveTriangle f; have hValid := positiveTriangle_valid D.normalizedCover f
  have hEqRot : (v0, v1, v2) = (t.a, t.b, t.c) ∨ (v0, v1, v2) = (t.b, t.c, t.a) ∨
      (v0, v1, v2) = (t.c, t.a, t.b) := by
    have hdir' : (v0, v1) = (t.a, t.b) ∨ (v0, v1) = (t.b, t.c) ∨ (v0, v1) = (t.c, t.a) := by simpa [directedEdges, Finset.mem_insert, Finset.mem_singleton] using hdir
    have htv : ({t.a, t.b, t.c} : Finset (Fin D.m)) = {v0, v1, v2} := (positiveTriangle_vertices f).trans hval
    rcases hdir' with h | h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have hc : v2 = t.c := by
        have hm : v2 ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [htv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact (h02 h1.symm).elim
        · exact (h12 h2.symm).elim
        · exact h3
      exact Or.inl (by simp [hc])
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have ha : v2 = t.a := by
        have hm : v2 ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [htv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact h1
        · exact (h02 h2.symm).elim
        · exact (h12 h3.symm).elim
      exact Or.inr (Or.inl (by simp [ha]))
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have hb : v2 = t.b := by
        have hm : v2 ∈ ({t.a, t.b, t.c} : Finset (Fin D.m)) := by rw [htv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact (h12 h1.symm).elim
        · exact h2
        · exact (h02 h3.symm).elim
      exact Or.inr (Or.inr (by simp [hb]))
  have hFVAt : faceVertexAngle f t.a = angle (vsub (scaledCenter D t.b) (scaledCenter D t.a)) (vsub (scaledCenter D t.c) (scaledCenter D t.a)) ∧ faceVertexAngle f t.b = angle (vsub (scaledCenter D t.c) (scaledCenter D t.b)) (vsub (scaledCenter D t.a) (scaledCenter D t.b)) ∧ faceVertexAngle f t.c = angle (vsub (scaledCenter D t.a) (scaledCenter D t.c))
          (vsub (scaledCenter D t.b) (scaledCenter D t.c)) := by
    have hta := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.sum_faceVertexAngle_over_vertices D (fun v => if v = t.a then 1 else 0) f; have htb := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.sum_faceVertexAngle_over_vertices D (fun v => if v = t.b then 1 else 0) f; have htc := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.sum_faceVertexAngle_over_vertices D (fun v => if v = t.c then 1 else 0) f; have hab : (positiveTriangle f).a ≠ (positiveTriangle f).b := hValid.1.1
    have hbc : (positiveTriangle f).b ≠ (positiveTriangle f).c := hValid.2.1.1; have hca : (positiveTriangle f).c ≠ (positiveTriangle f).a := hValid.2.2.1; dsimp only [t] at hta htb htc ⊢; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hab, hab.symm, hbc, hbc.symm, hca, hca.symm, add_zero, zero_add] at hta htb htc
    exact ⟨hta.trans (hang_scale _ _ _), htb.trans (hang_scale _ _ _), htc.trans (hang_scale _ _ _)⟩
  have hpos_t : 0 < orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c) := by
    have hs1 : vsub (scaledCenter D t.b) (scaledCenter D t.a) =
        DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • vsub (D.center t.b) (D.center t.a) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    have hs2 : vsub (scaledCenter D t.c) (scaledCenter D t.a) =
        DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • vsub (D.center t.c) (D.center t.a) := by
      ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
    change 0 < cross (vsub (scaledCenter D t.b) (scaledCenter D t.a)) (vsub (scaledCenter D t.c) (scaledCenter D t.a)); rw [hs1, hs2, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.cross_smul]; exact mul_pos (sq_pos_of_pos hlam) (positiveTriangle_positive D.normalizedCover f)
  have hpos_and_ang : 0 < orient (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) ∧ faceVertexAngle f v0 = angle (vsub (scaledCenter D v1) (scaledCenter D v0)) (vsub (scaledCenter D v2) (scaledCenter D v0)) ∧ faceVertexAngle f v1 = angle (vsub (scaledCenter D v2) (scaledCenter D v1)) (vsub (scaledCenter D v0) (scaledCenter D v1)) ∧ faceVertexAngle f v2 = angle (vsub (scaledCenter D v0) (scaledCenter D v2))
          (vsub (scaledCenter D v1) (scaledCenter D v2)) := by
    rcases hEqRot with h | h | h
    · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      exact ⟨hpos_t, hFVAt⟩
    · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      have hor : orient (scaledCenter D t.b) (scaledCenter D t.c) (scaledCenter D t.a) =
          orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c) := by
        dsimp [orient, cross, vsub]; ring
      exact ⟨hor ▸ hpos_t, hFVAt.2.1, hFVAt.2.2, hFVAt.1⟩
    · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      have hor : orient (scaledCenter D t.c) (scaledCenter D t.a) (scaledCenter D t.b) =
          orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c) := by
        dsimp [orient, cross, vsub]; ring
      exact ⟨hor ▸ hpos_t, hFVAt.2.2, hFVAt.1, hFVAt.2.1⟩
  have hNe01_12 : (v0, v1) ≠ (v1, v2) := fun h => h01 (congrArg Prod.fst h); have hNe01_20 : (v0, v1) ≠ (v2, v0) := fun h => h02 (congrArg Prod.fst h); have hNe12_20 : (v1, v2) ≠ (v2, v0) := fun h => h12 (congrArg Prod.fst h)
  have harea : scaledFaceArea D f / upperRadius ^ 2 =
      |orient (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2)| /
        (2 * upperRadius ^ 2) := by
    unfold scaledFaceArea; change (∑ e ∈ directedEdges (positiveTriangle f), cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 / upperRadius ^ 2 = _; rw [hDE]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hNe01_12, hNe01_20, hNe12_20, or_self, not_false_eq_true, Finset.sum_singleton]; rw [abs_of_pos hpos_and_ang.1]; dsimp [orient, cross, vsub]; ring
  have hAngSum : (∑ v : Fin D.m, W.p v * faceVertexAngle f v) =
      W.p v0 * faceVertexAngle f v0 + W.p v1 * faceVertexAngle f v1 + W.p v2 * faceVertexAngle f v2 := by
    have h0 : (∑ v : Fin D.m, W.p v * faceVertexAngle f v) =
        ∑ v ∈ f.val, W.p v * faceVertexAngle f v := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnv => ?_
      simp [faceVertexAngle, hnv]
    rw [h0, hval]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12, or_self, not_false_eq_true, Finset.sum_singleton]; ring
  unfold dualFaceWeight physicalTriangleWeight normSq normLen; rw [hAngSum, harea, hDE]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hNe01_12, hNe01_20, hNe12_20, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [hpos_and_ang.2.1, hpos_and_ang.2.2.1, hpos_and_ang.2.2.2, length_vsub_swap (scaledCenter D v2) (scaledCenter D v1), length_vsub_swap (scaledCenter D v0) (scaledCenter D v2), length_vsub_swap (scaledCenter D v1) (scaledCenter D v0)]; ring

/-- Exact linearity of `boundaryEdgeWeight` minus `dualBoundaryWeight` (zero `wL`/`wR`,
matching `(pi, pj, lx, le, p2i, p2j)`). -/
theorem boundaryEdgeWeight_sub_dualBoundaryWeight {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (W : GlobalDualWeights D) (k : Fin D.B) (sp : BoundarySpec) (hwL : W.wL k = 0) (hwR : W.wR k = 0) (hwi : sp.wi = 0) (hwj : sp.wj = 0) (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner k)) (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (D.boundary.next k)))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner k, D.boundary.owner (D.boundary.next k))) (hle : (sp.le : ℝ) = W.le (D.boundary.owner k, D.boundary.owner (D.boundary.next k))) (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner k)) (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (D.boundary.next k))) :
    boundaryEdgeWeight sp D k (D.boundary.next k) - dualBoundaryWeight W k = ((sp.L : ℝ) - W.L) * scaledPolarGap D k + ((sp.p1i : ℝ) - W.phi1 (D.boundary.owner k)) * scaledNormRadius D (D.boundary.owner k) - ((sp.p1j : ℝ) - W.phi1 (D.boundary.owner (D.boundary.next k))) *
        scaledNormRadius D (D.boundary.owner (D.boundary.next k)) := by
  unfold dualBoundaryWeight boundaryEdgeWeight DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.physicalBoundaryWeight; rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2), hwL, hwR, hwi, hwj, hpi, hpj, hlx, hle, hp2i, hp2j]; unfold scaledPolarGap DiskCovering.N30.Lower.Geometry.FixedScaleBridge.starAngleLeft DiskCovering.N30.Lower.Geometry.FixedScaleBridge.starAngleRight scaledNormRadius; simp only [Rat.cast_zero, zero_mul, add_zero]; ring

/-- Erasing one element `x ∈ xs` from a list shifts the mapped real sum by `-f x`. -/
theorem list_sum_erase_map_real {α : Type*} [DecidableEq α] (xs : List α) {x : α} (hx : x ∈ xs) (f : α → ℝ) :
    ((xs.erase x).map f).sum + f x = (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
    by_cases hax : a = x
    · subst hax; simp [List.erase_cons_head]; ring
    · have hne : (a == x) = false := beq_false_of_ne hax; have hxr : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hax); simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; linarith [ih hxr]

theorem evalD2StepReal_none_eq (cert : D2BundleCert) (fv bv cv : Nat → ℝ) (tr : D2SectorTrans) : evalD2StepReal cert fv bv cv tr none = (tr.faceIdxs.toList.map fv).sum + (tr.bndIdxs.toList.map bv).sum +
        ((tr.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi := by
  unfold evalD2StepReal
  by_cases h0 : tr.piAngleNum = 0
  · simp [h0]
  · simp [beq_false_of_ne h0]

theorem evalD2StepReal_some_eq (cert : D2BundleCert) (fv bv cv : Nat → ℝ) (tr : D2SectorTrans) (c : D2CutOption) (hf : c.ordFaceIdx ∈ tr.faceIdxs.toList) (hb : c.ordBndIdx ∈ tr.bndIdxs.toList) : evalD2StepReal cert fv bv cv tr (some c) = (tr.faceIdxs.toList.map fv).sum - fv c.ordFaceIdx + fv c.cutFaceIdx + ((tr.bndIdxs.toList.map bv).sum - bv c.ordBndIdx + cv c.cutBndIdx) +
      ((tr.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi := by
  unfold evalD2StepReal; have hfE := list_sum_erase_map_real tr.faceIdxs.toList hf fv; have hbE := list_sum_erase_map_real tr.bndIdxs.toList hb bv
  by_cases h0 : tr.piAngleNum = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_div, zero_mul]; linarith
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; linarith

theorem evalD2EndpointFanReal_some_eq (fv bv cv : Nat → ℝ) (fan : D2EndpointFan) (c : D2CutOption) (hf : c.ordFaceIdx ∈ fan.faceIdxs.toList) (hb : c.ordBndIdx ∈ fan.bndIdxs.toList) : evalD2EndpointFanReal fv bv cv fan (some c) = (fan.faceIdxs.toList.map fv).sum - fv c.ordFaceIdx + fv c.cutFaceIdx +
      ((fan.bndIdxs.toList.map bv).sum - bv c.ordBndIdx + cv c.cutBndIdx) := by
  unfold evalD2EndpointFanReal; have hfE := list_sum_erase_map_real fan.faceIdxs.toList hf fv; have hbE := list_sum_erase_map_real fan.bndIdxs.toList hb bv; linarith

theorem attachCutAt_map_sum_none (trs : List D2SectorTrans) (F : D2SectorTrans → Option D2CutOption → ℝ) : ((attachCutAt trs none).map fun s => F s.1 s.2).sum =
      (trs.map fun tr => F tr none).sum := by
  induction trs with
  | nil => rfl
  | cons tr rest ih => simp [attachCutAt, ih]

theorem attachCutAt_map_sum_some (trs : List D2SectorTrans) (idx : Nat) (c : D2CutOption) (hidx : idx < trs.length) (F : D2SectorTrans → Option D2CutOption → ℝ) : ((attachCutAt trs (some (idx, c))).map fun s => F s.1 s.2).sum =
      (trs.map fun tr => F tr none).sum - F (trs[idx]'hidx) none + F (trs[idx]'hidx) (some c) := by
  induction trs generalizing idx with
  | nil => simp at hidx
  | cons tr rest ih =>
    cases idx with
    | zero =>
      simp only [attachCutAt, List.map_cons, List.sum_cons, List.getElem_cons_zero, attachCutAt_map_sum_none]; ring
    | succ k =>
      have hk : k < rest.length := by simpa using hidx
      simp only [attachCutAt, List.map_cons, List.sum_cons, List.getElem_cons_succ, ih k hk]; ring

/-- Direct `FlowAndDPRealization.D2PhysicalOracleCert` adapter from any
`Oracles.OracleAdapter.D2CertifiedK2Oracle cert` (backing every slot by its exact certified bound
`boundRaw / S`, which `O.faceCert` / `O.bndOrdCert` / `O.bndCutCert` dominate pointwise). -/
def d2PhysicalOracleCert_of_certifiedK2 (D : RadialStrictVoronoiCover 30 radius) {cert : D2BundleCert} (O : D2CertifiedK2Oracle cert) : D2PhysicalOracleCert D cert where
  faceSpec := O.faceSpec
  faceVal idx := (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  face_sound _ _ := Or.inr le_rfl
  bndOrdSpec := O.bndOrdSpec
  bndOrdVal idx := (cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndOrd_sound _ _ := Or.inr le_rfl
  bndCutSpec := O.bndCutSpec
  bndCutVal idx := (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndCut_sound _ _ := Or.inr le_rfl

/-- Exact `a_i`-th symbolic `ordF`, `ordB`, `cutF`, `cutB` extracted from `buildD2SooFan`. -/
theorem buildD2SooFan_getElem (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) {a_i : Nat} (hlt : a_i < sig.g) :
    let sp := buildD2SooFan cert bi b sig oL oR gbp gbn gLc endRole firstRad; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let keepO3Gb := hasKeepO3Gb cert.flags; let sv := svOf secTag xyOn sig
    let oa := if a_i == 0 then oL
              else o3Label secTag keepO3Gb sig.g (a_i - 1) sig.isTip gbp gbn sig.sjt sig.pt
    let ob := if a_i + 1 == sig.g then oR
              else o3Label secTag keepO3Gb sig.g a_i sig.isTip gbp gbn sig.sjt sig.pt
    let eka := soKey sv oa (if a_i == 0 then .soL else .soIn) sig.g; let ekb := soKey sv ob (if a_i + 1 == sig.g then .soR else .soIn) sig.g
    let (gl1, gl2) := match endRole with
      | none => (0, 0)
      | some isY => gamSoPortShiftsQ cert bi isY sig.g a_i
    let ordF : D2SymFace := ⟨⟨sv, some (.oo oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩
    let (gLb, gf1i, gf1j) := match endRole with
      | none =>
          (gLc, if a_i == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
      | some isY =>
          let (ri, rj) := gamPortRadShiftsQ cert bi b isY sig.g a_i
          (gamPortArcLShiftQ cert bi isY a_i, ri, rj)
    let ordB : D2SymBnd := ⟨oa, ob, .oo oa ob, gLb, gf1i, gf1j, false⟩; let cutF : D2SymFace := ⟨⟨sv, some (.ooCut oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩; let cutB : D2SymBnd := ⟨oa, ob, .ooCut oa ob, gLb, gf1i, gf1j, true⟩
    (∃ hf : a_i < sp.faces.length, sp.faces[a_i]'hf = ordF) ∧
    (∃ hb : a_i < sp.bnds.length, sp.bnds[a_i]'hb = ordB) ∧
    (cert.e1Flag = true →
      ∃ hc : a_i < sp.cutOpts.length, sp.cutOpts[a_i]'hc = (ordF, ordB, cutF, cutB)) := by
  intro sp secTag xyOn keepO3Gb sv oa ob eka ekb; have hgne : (sig.g == 0) = false := beq_false_of_ne (by omega); have hspec := buildD2SooFan_spec cert bi b sig oL oR gbp gbn gLc endRole firstRad
  have hfLt : a_i < sp.faces.length := by rw [hspec.1]; exact hlt
  have hbLt : a_i < sp.bnds.length := by rw [hspec.2.1]; exact hlt
  dsimp only
  refine ⟨⟨hfLt, ?_⟩, ⟨hbLt, ?_⟩, fun he1 => ?_⟩
  · dsimp only [sp]; unfold buildD2SooFan; simp only [hgne, Bool.false_eq_true, ↓reduceIte, List.getElem_map, List.getElem_range]; rfl
  · dsimp only [sp]; unfold buildD2SooFan; simp only [hgne, Bool.false_eq_true, ↓reduceIte, List.getElem_map, List.getElem_range]; rfl
  · have hcLt : a_i < sp.cutOpts.length := by rw [(hspec.2.2 he1).1]; exact hlt
    refine ⟨hcLt, ?_⟩
    let mkCut (a : ℕ) : D2SymFace × D2SymBnd × D2SymFace × D2SymBnd :=
      let oa := if a == 0 then oL else o3Label secTag keepO3Gb sig.g (a - 1) sig.isTip gbp gbn sig.sjt sig.pt; let ob := if a + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g a sig.isTip gbp gbn sig.sjt sig.pt; let eka := soKey sv oa (if a == 0 then .soL else .soIn) sig.g; let ekb := soKey sv ob (if a + 1 == sig.g then .soR else .soIn) sig.g
      let (gl1, gl2) := match endRole with | none => (0, 0) | some isY => gamSoPortShiftsQ cert bi isY sig.g a
      let ordF : D2SymFace := ⟨⟨sv, some (.oo oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩
      let (gLb, gf1i, gf1j) := match endRole with
        | none => (gLc, if a == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
        | some isY => let (ri, rj) := gamPortRadShiftsQ cert bi b isY sig.g a; (gamPortArcLShiftQ cert bi isY a, ri, rj)
      let ordB : D2SymBnd := ⟨oa, ob, .oo oa ob, gLb, gf1i, gf1j, false⟩; let cutF : D2SymFace := ⟨⟨sv, some (.ooCut oa ob), 1, none, 0, 0⟩, ⟨.outer oa, some ekb, -1, none, 0, gl1⟩, ⟨.outer ob, some eka, 1, none, 0, gl2⟩⟩; let cutB : D2SymBnd := ⟨oa, ob, .ooCut oa ob, gLb, gf1i, gf1j, true⟩
      (ordF, ordB, cutF, cutB)
    have hco : sp.cutOpts = (List.range sig.g).map mkCut := by
      dsimp only [sp]; unfold buildD2SooFan; simp only [hgne, Bool.false_eq_true, ↓reduceIte, he1, List.filterMap_map, Function.comp_def]
      induction List.range sig.g with
      | nil => rfl
      | cons x xs ih => exact congrArg (mkCut x :: ·) ih
    have hget : sp.cutOpts[a_i]'hcLt = ((List.range sig.g).map mkCut)[a_i]'(by rw [← hco]; exact hcLt) := by simp [hco]
    rw [hget, List.getElem_map, List.getElem_range]

/-! ### Section 4b: Unified Symbolic Bounds, Rim Coordinates & Outer-Label Gluing -/

/-- Real Delaunay opposite-angle multiplier `ilamInt e / den` attached to a symbolic corner. -/
def cornerIlam (den : Int) (T : D2DualTable) (c : D2SymCorner) : ℝ :=
  match c.ie with
  | none => 0
  | some e => (T.ilamInt e : ℝ) / (den : ℝ)

/-- Real base `lx` weight (`ek` + `ie`, excluding `gamLx`) attached to a symbolic corner. -/
def cornerBaseLx (den : Int) (T : D2DualTable) (c : D2SymCorner) : ℝ := (match c.ek with | none => 0 | some k => ((c.ekSgn * T.lxInt k : Int) : ℝ) / (den : ℝ)) + (match c.ie with | none => 0 | some e => ((c.ieSgn * T.ilxInt e : Int) : ℝ) / (den : ℝ))

/-- Real base `le` weight (`ek` + `ie`) attached to a symbolic corner. -/
def cornerBaseLe (den : Int) (T : D2DualTable) (c : D2SymCorner) : ℝ := (match c.ek with | none => 0 | some k => ((c.ekSgn * T.leInt k : Int) : ℝ) / (den : ℝ)) + (match c.ie with | none => 0 | some e => ((c.ieSgn * T.ileInt e : Int) : ℝ) / (den : ℝ))

private theorem evalCoeffs_real_eq (den : Int) (T : D2DualTable) (c : D2SymCorner) : ((c.evalCoeffs den T).1 : ℝ) = (T.pInt c.vert : ℝ) / (den : ℝ) - cornerIlam den T c ∧ ((c.evalCoeffs den T).2.1 : ℝ) = cornerBaseLx den T c + (c.gamLx : ℝ) ∧
    ((c.evalCoeffs den T).2.2 : ℝ) = cornerBaseLe den T c := by
  unfold D2SymCorner.evalCoeffs cornerIlam cornerBaseLx cornerBaseLe
  refine ⟨?_, ?_, ?_⟩
  · cases c.ie <;> simp [Rat.cast_sub, Rat.cast_div]
  · cases c.ek <;> cases c.ie <;> simp [Rat.cast_add, Rat.cast_div, Rat.cast_mul]
  · cases c.ek <;> cases c.ie <;> simp [Rat.cast_add, Rat.cast_div, Rat.cast_mul]

/-- **Unified Symbolic-Face K2 Bound**:
for any face `f` with CCW triple `(v0, v1, v2)` matching `sf: D2SymFace` in `W`,
transfers `O.faceCert` through `FaceSpecPermEquiv` and `physicalTriangleWeight_sub_dualFaceWeight`. -/
theorem symFace_dual_le_bound {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert} {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} (hbi : bi < cert.bucketDPs.size) (W : GlobalDualWeights D) (f : D.Face) {v0 v1 v2 : Fin D.m} (hval : f.val = {v0, v1, v2})
    (hdir : (v0, v1) ∈ directedEdges (positiveTriangle f)) (sf : D2SymFace) (hsf : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket sf) (hp0 : W.p v0 = ((hGen.bktGen bi hbi).T.pInt sf.c0.vert : ℝ) / (cert.den : ℝ)) (hp1 : W.p v1 = ((hGen.bktGen bi hbi).T.pInt sf.c1.vert : ℝ) / (cert.den : ℝ)) (hp2 : W.p v2 = ((hGen.bktGen bi hbi).T.pInt sf.c2.vert : ℝ) / (cert.den : ℝ))
    (hl0 : W.lx (v1, v2) = cornerBaseLx cert.den (hGen.bktGen bi hbi).T sf.c0) (hl1 : W.lx (v2, v0) = cornerBaseLx cert.den (hGen.bktGen bi hbi).T sf.c1) (hl2 : W.lx (v0, v1) = cornerBaseLx cert.den (hGen.bktGen bi hbi).T sf.c2) (hm0 : W.le (v1, v2) = cornerBaseLe cert.den (hGen.bktGen bi hbi).T sf.c0) (hm1 : W.le (v2, v0) = cornerBaseLe cert.den (hGen.bktGen bi hbi).T sf.c1)
    (hm2 : W.le (v0, v1) = cornerBaseLe cert.den (hGen.bktGen bi hbi).T sf.c2) :
    let bg := hGen.bktGen bi hbi
    dualFaceWeight W f - cornerIlam cert.den bg.T sf.c0 * faceVertexAngle f v0 - cornerIlam cert.den bg.T sf.c1 * faceVertexAngle f v1 - cornerIlam cert.den bg.T sf.c2 * faceVertexAngle f v2 + (sf.c0.gamLx : ℝ) * normSq D v1 v2 + (sf.c1.gamLx : ℝ) * normSq D v2 v0 + (sf.c2.gamLx : ℝ) * normSq D v0 v1 ≤
      (cert.faceBounds.getD (bg.faceSlot sf) 0 : ℝ) / (S : ℝ) := by
  intro bg; obtain ⟨h01, h12, h02, _⟩ := directedEdges_of_ccw_triple D f hval hdir
  obtain ⟨hlt, hperm⟩ := hOMatch.face_match bi hbi sf hsf
  have hcert := O.faceCert (bg.faceSlot sf) hlt; have hle := K2FaceCert.physicalTriangleWeight_le_of_permEquiv D hT.1 hcert hperm f h01 h12 h02 (by rw [hval]; simp) (by rw [hval]; simp) (by rw [hval]; simp); have hsub := physicalTriangleWeight_sub_dualFaceWeight D hT.1 W f (sf.toFaceSpec cert.den bg.T) hval hdir; have hc0 := evalCoeffs_real_eq cert.den bg.T sf.c0; have hc1 := evalCoeffs_real_eq cert.den bg.T sf.c1
  have hc2 := evalCoeffs_real_eq cert.den bg.T sf.c2
  have hsp : (sf.toFaceSpec cert.den bg.T).p0 = (sf.c0.evalCoeffs cert.den bg.T).1 ∧ (sf.toFaceSpec cert.den bg.T).p1 = (sf.c1.evalCoeffs cert.den bg.T).1 ∧ (sf.toFaceSpec cert.den bg.T).p2 = (sf.c2.evalCoeffs cert.den bg.T).1 ∧ (sf.toFaceSpec cert.den bg.T).l0 = (sf.c0.evalCoeffs cert.den bg.T).2.1 ∧ (sf.toFaceSpec cert.den bg.T).l1 = (sf.c1.evalCoeffs cert.den bg.T).2.1 ∧
      (sf.toFaceSpec cert.den bg.T).l2 = (sf.c2.evalCoeffs cert.den bg.T).2.1 ∧
      (sf.toFaceSpec cert.den bg.T).m0 = (sf.c0.evalCoeffs cert.den bg.T).2.2 ∧
      (sf.toFaceSpec cert.den bg.T).m1 = (sf.c1.evalCoeffs cert.den bg.T).2.2 ∧
      (sf.toFaceSpec cert.den bg.T).m2 = (sf.c2.evalCoeffs cert.den bg.T).2.2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2, hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2, hc2.1, hc2.2.1, hc2.2.2, hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2] at hsub; linarith

/-- **Unified Symbolic Ordinary-Boundary K2 Bound**:
transfers `O.bndOrdCert` through `BndSpecWeightsEq` and `boundaryEdgeWeight_sub_dualBoundaryWeight`. -/
theorem symBndOrd_dual_le_bound {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert} {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} (hbi : bi < cert.bucketDPs.size) (W : GlobalDualWeights D) (k : Fin D.B) (hwL : W.wL k = 0) (hwR : W.wR k = 0)
    (sb : D2SymBnd) (hsb : D2BucketGenOrdBndMem cert bi (cert.bucketDPs[bi]'hbi).bucket sb) (hL : W.L = ((hGen.bktGen bi hbi).T.LInt : ℝ) / (cert.den : ℝ)) (hpi : W.p (D.boundary.owner k) = ((hGen.bktGen bi hbi).T.pInt (.outer sb.ou) : ℝ) / (cert.den : ℝ)) (hpj : W.p (D.boundary.owner (D.boundary.next k)) = ((hGen.bktGen bi hbi).T.pInt (.outer sb.ov) : ℝ) / (cert.den : ℝ))
    (hlx : W.lx (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = ((hGen.bktGen bi hbi).T.lxInt sb.ek : ℝ) / (cert.den : ℝ)) (hle : W.le (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = ((hGen.bktGen bi hbi).T.leInt sb.ek : ℝ) / (cert.den : ℝ)) (hp1i : W.phi1 (D.boundary.owner k) = ((hGen.bktGen bi hbi).T.f1Int sb.ou : ℝ) / (cert.den : ℝ)) (hp1j : W.phi1 (D.boundary.owner (D.boundary.next k)) =
      ((hGen.bktGen bi hbi).T.f1Int sb.ov : ℝ) / (cert.den : ℝ))
    (hp2i : W.phi2 (D.boundary.owner k) = ((hGen.bktGen bi hbi).T.f2Int sb.ou : ℝ) / (cert.den : ℝ)) (hp2j : W.phi2 (D.boundary.owner (D.boundary.next k)) = ((hGen.bktGen bi hbi).T.f2Int sb.ov : ℝ) / (cert.den : ℝ)) :
    let bg := hGen.bktGen bi hbi
    dualBoundaryWeight W k + (sb.lShift : ℝ) * scaledPolarGap D k + (sb.f1iShift : ℝ) * scaledNormRadius D (D.boundary.owner k) - (sb.f1jShift : ℝ) * scaledNormRadius D (D.boundary.owner (D.boundary.next k)) ≤
      (cert.bndOrdBounds.getD (bg.bndOrdSlot sb) 0 : ℝ) / (S : ℝ) := by
  intro bg
  obtain ⟨hlt, hweq⟩ := hOMatch.bndOrd_match bi hbi sb hsb
  have hleB := (O.bndOrdCert (bg.bndOrdSlot sb) hlt).ordinary_boundary_le D hT.1 (O.bndOrdLmax (bg.bndOrdSlot sb) hlt) k; rw [← boundaryEdgeWeight_eq_of_weightsEq D hweq k (D.boundary.next k)] at hleB
  have hsub := boundaryEdgeWeight_sub_dualBoundaryWeight D W k (sb.toBndSpec cert.den bg.T) hwL hwR rfl rfl (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpi.symm) (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpj.symm) (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hlx.symm) (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hle.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2i.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2j.symm)
  have hLsp : ((sb.toBndSpec cert.den bg.T).L : ℝ) - W.L = (sb.lShift : ℝ) := by dsimp only [D2SymBnd.toBndSpec]; push_cast; rw [hL]; ring
  have hp1isp : ((sb.toBndSpec cert.den bg.T).p1i : ℝ) - W.phi1 (D.boundary.owner k) =
      (sb.f1iShift : ℝ) := by
    dsimp only [D2SymBnd.toBndSpec]; push_cast; rw [hp1i]; ring
  have hp1jsp : ((sb.toBndSpec cert.den bg.T).p1j : ℝ) -
      W.phi1 (D.boundary.owner (D.boundary.next k)) = (sb.f1jShift : ℝ) := by
    dsimp only [D2SymBnd.toBndSpec]; push_cast; rw [hp1j]; ring
  rw [hLsp, hp1isp, hp1jsp] at hsub; linarith

/-- **Unified Symbolic Single-Ear Cut-Chord K2 Bound** (`e1Flag = true`, zero `gam` shifts):
transfers `O.bndCutCert` directly through `dualCutBoundaryWeight_eq_boundaryEdgeWeight`. -/
theorem symBndCut_dual_le_bound {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {P : Data D.center D.interiorSites} (cd : SingleEarCutData D P) {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert} {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} (hbi : bi < cert.bucketDPs.size) (W : GlobalDualWeights D)
    (sb : D2SymBnd) (hsb : D2BucketGenCutBndMem cert bi (cert.bucketDPs[bi]'hbi).bucket sb) (hl0 : sb.lShift = 0) (hf1i0 : sb.f1iShift = 0) (hf1j0 : sb.f1jShift = 0) (hL : W.L = ((hGen.bktGen bi hbi).T.LInt : ℝ) / (cert.den : ℝ)) (hpi : W.p (D.boundary.owner cd.kPrev) = ((hGen.bktGen bi hbi).T.pInt (.outer sb.ou) : ℝ) / (cert.den : ℝ)) (hpj : W.p (D.boundary.owner (ownerStep D 2 cd.kPrev)) =
      ((hGen.bktGen bi hbi).T.pInt (.outer sb.ov) : ℝ) / (cert.den : ℝ))
    (hlx : W.lx (D.boundary.owner cd.kPrev, D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((hGen.bktGen bi hbi).T.lxInt sb.ek : ℝ) / (cert.den : ℝ)) (hle : W.le (D.boundary.owner cd.kPrev, D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((hGen.bktGen bi hbi).T.leInt sb.ek : ℝ) / (cert.den : ℝ)) (hp1i : W.phi1 (D.boundary.owner cd.kPrev) = ((hGen.bktGen bi hbi).T.f1Int sb.ou : ℝ) / (cert.den : ℝ))
    (hp1j : W.phi1 (D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((hGen.bktGen bi hbi).T.f1Int sb.ov : ℝ) / (cert.den : ℝ)) (hp2i : W.phi2 (D.boundary.owner cd.kPrev) = ((hGen.bktGen bi hbi).T.f2Int sb.ou : ℝ) / (cert.den : ℝ)) (hp2j : W.phi2 (D.boundary.owner (ownerStep D 2 cd.kPrev)) = ((hGen.bktGen bi hbi).T.f2Int sb.ov : ℝ) / (cert.den : ℝ)) :
    let bg := hGen.bktGen bi hbi
    dualCutBoundaryWeight W cd.kPrev 0 0 ≤
      (cert.bndCutBounds.getD (bg.bndCutSlot sb) 0 : ℝ) / (S : ℝ) := by
  intro bg
  obtain ⟨hlt, hweq⟩ := hOMatch.bndCut_match bi hbi sb hsb
  have hcert := O.bndCutCert (bg.bndCutSlot sb) hlt; let cutSp : CutChordSpec := ⟨O.bndCutSpec (bg.bndCutSlot sb), hcert.hQ, O.bndCutEnf _ hlt, O.bndCutCm _ hlt, O.bndCutLmax _ hlt⟩; have hleC := hcert.dcut_le_of_ear (sp := cutSp) D hT.1 cd.isSingle.1; rw [← cd.kPrev_eq, ← boundaryEdgeWeight_eq_of_weightsEq D hweq cd.kPrev (ownerStep D 2 cd.kPrev)] at hleC
  have heq := dualCutBoundaryWeight_eq_boundaryEdgeWeight W cd.kPrev 0 0 (sb.toBndSpec cert.den bg.T) (by dsimp only [D2SymBnd.toBndSpec]; rw [hl0, add_zero]; push_cast; exact hL.symm) (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpi.symm) (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hpj.symm) (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hlx.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hle.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; rw [hf1i0, add_zero]; push_cast; exact hp1i.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; rw [hf1j0, add_zero]; push_cast; exact hp1j.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2i.symm)
    (by dsimp only [D2SymBnd.toBndSpec]; push_cast; exact hp2j.symm)
    (by simp [D2SymBnd.toBndSpec])
    (by simp [D2SymBnd.toBndSpec])
  rw [heq]; exact hleC

/-- **Pure Combinatorial Cyclic Outer-Label Gluing Lemma**:
given `M` rim vertices with fan lengths `g k` summing to `B0 > 0`, left/right outer labels
`(oL k, oR k)` satisfying `oR k = oL ((k + 1) % M)` and `g k = 0 → oL k = oR k`, and
interior labels `oIn k pos`, produces a single conflict-free `lbl: Fin B0 → D2OuterLabel`
agreeing with EVERY vertex's left, interior, and right boundary labels simultaneously. -/
theorem cyclic_outer_label_glue {M B0 : ℕ} (hM : 0 < M) (hB0 : 0 < B0) (g : ℕ → ℕ) (oL oR : ℕ → D2OuterLabel) (oIn : ℕ → ℕ → D2OuterLabel) (hTot : (∑ j ∈ Finset.range M, g j) = B0) (hStep : ∀ k < M, oR k = oL ((k + 1) % M)) (hZero : ∀ k < M, g k = 0 → oL k = oR k) :
    let cum (k : ℕ) := ∑ j ∈ Finset.range k, g j
    ∃ lbl : Fin B0 → D2OuterLabel, (∀ k < M, lbl ⟨cum k % B0, Nat.mod_lt _ hB0⟩ = oL k) ∧ (∀ k < M, lbl ⟨(cum k + g k) % B0, Nat.mod_lt _ hB0⟩ = oR k) ∧ (∀ k < M, ∀ t, 1 ≤ t → t < g k →
        lbl ⟨(cum k + t) % B0, Nat.mod_lt _ hB0⟩ = oIn k (t - 1)) := by
  intro cum; have hCumSucc : ∀ k, cum (k + 1) = cum k + g k := fun k => Finset.sum_range_succ g k
  have hCumMono : ∀ {a b}, a ≤ b → cum a ≤ cum b := by
    intro a b hab; exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hFlat : ∀ d a, a + d ≤ M → cum a = cum (a + d) → oL (a % M) = oL ((a + d) % M) := by
    intro d
    induction d with
    | zero => intro a _ _; rfl
    | succ d ih =>
      intro a hle hEq
      have haLt : a < M := by omega
      have h1 : cum (a + 1) ≤ cum (a + (d + 1)) := hCumMono (by omega); have h2 : cum a ≤ cum (a + 1) := hCumMono (by omega)
      have hg0 : g a = 0 := by have := hCumSucc a; omega
      have hEq1 : cum (a + 1) = cum ((a + 1) + d) := by rw [show (a + 1) + d = a + (d + 1) by omega]; omega
      have hrec := ih (a + 1) (by omega) hEq1; rw [show (a + 1) + d = a + (d + 1) by omega] at hrec
      rw [Nat.mod_eq_of_lt haLt, hZero a haLt hg0, hStep a haLt, hrec]
  have hExists : ∀ u : Fin B0, ∃ k < M, cum k ≤ u.val ∧ u.val < cum (k + 1) := by
    have haux : ∀ m, m ≤ M → ∀ v < cum m, ∃ k < m, cum k ≤ v ∧ v < cum (k + 1) := by
      intro m
      induction m with
      | zero => intro _ v hv; simp [cum] at hv
      | succ m ih =>
        intro hm v hv
        by_cases hlt : v < cum m
        · obtain ⟨k, hkm, h1, h2⟩ := ih (by omega) v hlt; exact ⟨k, by omega, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, by omega, hv⟩
    intro u; exact haux M le_rfl u.val (by dsimp only [cum]; rw [hTot]; exact u.isLt)
  have hUniq : ∀ {u : Fin B0} {k1 k2 : ℕ}, cum k1 ≤ u.val → u.val < cum (k1 + 1) →
      cum k2 ≤ u.val → u.val < cum (k2 + 1) → k1 = k2 := by
    intro u k1 k2 h1a h1b h2a h2b
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : cum (k1 + 1) ≤ cum k2 := hCumMono (Nat.succ_le_of_lt hlt); omega
    · have hle : cum (k2 + 1) ≤ cum k1 := hCumMono (Nat.succ_le_of_lt hgt); omega
  let kOf (u : Fin B0) : ℕ := (hExists u).choose; have hkSpec (u : Fin B0) := (hExists u).choose_spec
  let lbl (u : Fin B0) : D2OuterLabel :=
    if u.val = cum (kOf u) then oL (kOf u) else oIn (kOf u) (u.val - cum (kOf u) - 1)
  have hLeft : ∀ j < M, lbl ⟨cum j % B0, Nat.mod_lt _ hB0⟩ = oL j := by
    intro j hj; let u : Fin B0 := ⟨cum j % B0, Nat.mod_lt _ hB0⟩; have hcuLe : cum j ≤ B0 := hTot ▸ hCumMono (Nat.le_of_lt hj); have hk := hkSpec u
    by_cases hlt : cum j < B0
    · have huVal : u.val = cum j := Nat.mod_eq_of_lt hlt; have hk1 : kOf u < M := hk.1; have hk2 : cum (kOf u) ≤ cum j := huVal ▸ hk.2.1; have hk3 : cum j < cum (kOf u + 1) := huVal ▸ hk.2.2
      have hjk : j ≤ kOf u := by
        by_contra hgt
        have hle : cum (kOf u + 1) ≤ cum j := hCumMono (show kOf u + 1 ≤ j by omega)
        omega
      have hEqCum : cum j = cum (kOf u) := by
        have hle : cum j ≤ cum (kOf u) := hCumMono hjk; omega
      have hEqL := hFlat (kOf u - j) j (by omega) (by rw [Nat.add_sub_of_le hjk]; exact hEqCum); rw [Nat.add_sub_of_le hjk, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk1] at hEqL
      change (if u.val = cum (kOf u) then oL (kOf u) else oIn (kOf u) (u.val - cum (kOf u) - 1)) = oL j
      simp only [show u.val = cum (kOf u) by omega, ↓reduceIte, ← hEqL]
    · have hEqB0 : cum j = B0 := by omega
      have huVal : u.val = 0 := by dsimp [u]; rw [hEqB0, Nat.mod_self]
      have hk1 : kOf u < M := hk.1; have hk2 : cum (kOf u) ≤ 0 := huVal ▸ hk.2.1
      have hck0 : cum (kOf u) = 0 := by omega
      have hEq1 := hFlat (M - j) j (by omega) (by rw [Nat.add_sub_of_le (Nat.le_of_lt hj)]; exact hEqB0.trans hTot.symm); rw [Nat.add_sub_of_le (Nat.le_of_lt hj), Nat.mod_eq_of_lt hj, Nat.mod_self] at hEq1; have hEq2 := hFlat (kOf u) 0 (by omega) (by simp [cum, hck0]); rw [Nat.zero_add, Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hk1] at hEq2
      change (if u.val = cum (kOf u) then oL (kOf u) else oIn (kOf u) (u.val - cum (kOf u) - 1)) = oL j
      simp only [show u.val = cum (kOf u) by omega, ↓reduceIte, ← hEq2, ← hEq1]
  refine ⟨lbl, hLeft, ?_, ?_⟩
  · intro j hj
    have hS : (⟨(cum j + g j) % B0, Nat.mod_lt _ hB0⟩ : Fin B0) =
        ⟨cum (j + 1) % B0, Nat.mod_lt _ hB0⟩ := Fin.ext (by simp [hCumSucc j])
    rw [hS]
    by_cases hlt : j + 1 < M
    · rw [hLeft (j + 1) hlt, hStep j hj, Nat.mod_eq_of_lt hlt]
    · have hEqM : j + 1 = M := by omega
      have hFin0 : (⟨cum (j + 1) % B0, Nat.mod_lt _ hB0⟩ : Fin B0) =
          ⟨cum 0 % B0, Nat.mod_lt _ hB0⟩ := Fin.ext (by simp [hEqM, cum, hTot])
      rw [hFin0, hLeft 0 hM, hStep j hj, hEqM, Nat.mod_self]
  · intro j hj t ht1 htg
    have hltB0 : cum j + t < B0 := by
      have h1 : cum (j + 1) ≤ B0 := hTot ▸ hCumMono (Nat.succ_le_of_lt hj); rw [hCumSucc] at h1; omega
    let u : Fin B0 := ⟨(cum j + t) % B0, Nat.mod_lt _ hB0⟩; have huVal : u.val = cum j + t := Nat.mod_eq_of_lt hltB0; have hkEq : kOf u = j := hUniq (hkSpec u).2.1 (hkSpec u).2.2 (by rw [huVal]; omega) (by rw [huVal, hCumSucc]; omega)
    change (if u.val = cum (kOf u) then oL (kOf u) else oIn (kOf u) (u.val - cum (kOf u) - 1)) = oIn j (t - 1)
    simp only [hkEq, huVal, show cum j + t ≠ cum j by omega, ↓reduceIte]
    congr 1; omega

/-- Helper: `ownerStep D m a = ownerStep D m' a` with `m, m' < D.B` implies `m = m'`. -/
theorem ownerStep_inj_lt {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (a : Fin D.B) {m1 m2 : ℕ} (h1 : m1 < D.B) (h2 : m2 < D.B)
    (heq : ownerStep D m1 a = ownerStep D m2 a) : m1 = m2 := by
  rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at heq; exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a h1 h2).mp heq

/-- Helper: full wraparound `ownerStep D D.B a = a`. -/
theorem ownerStep_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (a : Fin D.B) :
    ownerStep D D.B a = a := by
  apply Fin.ext
  rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- **Unified Rim-to-Boundary Cycle Coordinate Theorem** (both `e1Flag = false` and `e1Flag = true`):
maps every surviving boundary index `u: Fin B0` injectively to `bndNode u: Fin D.B`,
aligning every rim vertex's `supIdx`, ordinary boundary arcs, and (when `e1Flag = true`)
single-ear cut chord `(cd.kPrev, cd.kNext)`. -/
theorem rim_boundary_cycle_coords (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (_hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    let P := extractCentralPatchData D hT hCore; let B0 := D.B - if e1Flag then 1 else 0
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let aX := supIdx P ((finRotate P.size).symm iX); let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j
    6 ≤ B0 ∧ rimCum P.size = B0 ∧
    ∃ bndNode : ℕ → Fin D.B, (∀ u, bndNode (u + B0) = bndNode u) ∧ (∀ u1 u2 : Fin B0, bndNode u1.val = bndNode u2.val → u1 = u2) ∧ (e1Flag = false → ∀ u, bndNode u = ownerStep D u aX) ∧ (∀ k ≤ P.size, supIdx P ((finRotate P.size).symm (rimIdx k)) = bndNode (rimCum k)) ∧ (∀ k < P.size, supIdx P (rimIdx k) = bndNode (rimCum (k + 1))) ∧ (∀ k < P.size, ∀ t < rimG k,
        match e1Flag, hBnd with
        | false, _ =>
            ownerStep D t (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧
            D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)
        | true, hBndT =>
            let cd := extractSingleEarCutData D hT hCore P hBndT; let aCut := physSingleEarCutPos D hT hCore hBndT
            (P.vertex (rimIdx k) ≠ cd.sCut → ownerStep D t (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧ D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)) ∧
            (P.vertex (rimIdx k) = cd.sCut → (t = aCut.val → cd.kPrev = bndNode (rimCum k + t) ∧ ownerStep D 2 cd.kPrev = bndNode (rimCum k + t + 1) ∧ cd.kNext = bndNode (rimCum k + t + 1)) ∧ (t ≠ aCut.val → ownerStep D (if t < aCut.val then t else t + 1) (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧
                D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)))) := by
  intro P B0 iX aX rimIdx rimG rimCum; have h7 := seven_le_boundary D
  have hB0Ge6 : 6 ≤ B0 := by dsimp only [B0]; cases e1Flag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hB0Pos : 0 < B0 := by omega
  have hTotRim : rimCum P.size = B0 := by
    have hPSize : 0 < P.size := by
      have h1 := centralPatch_size_eq_shellCount P; have h2 := S.shellCount_eq_core_add_pure; have h3 := S.a0_ge_two; omega
    have hbij : Finset.univ = (Finset.range P.size).image rimIdx := (finRotate_iterate_range_eq_univ iX).symm
    have hSumIdx : (∑ i : Fin P.size, physicalEffFan D hT hCore hBnd (P.vertex i)) = rimCum P.size := by
      conv_lhs => rw [hbij]
      rw [Finset.sum_image (fun a ha b hb h =>
        finRotate_iterate_inj_lt iX (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)]
    have hSumShell : (∑ i : Fin P.size, physicalEffFan D hT hCore hBnd (P.vertex i)) =
        ∑ s ∈ ShellSites D, physicalEffFan D hT hCore hBnd s := by
      have hIm : (Finset.univ : Finset (Fin P.size)).image P.vertex = ShellSites D := by
        ext s; constructor
        · intro hs; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact centralPatch_vertex_mem_shell P i
        · intro hs; obtain ⟨i, hi, _⟩ := exists_unique_rimIdx P hs; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      rw [← hIm, Finset.sum_image (fun a _ b _ h => P.vertex.injective h)]
    have hEffSum : (∑ s ∈ ShellSites D, physicalEffFan D hT hCore hBnd s) = B0 := by
      cases e1Flag with
      | false =>
        have hClean : oooBoundaryEdges D = ∅ := hBnd
        have hsumF : (∑ s ∈ ShellSites D, fanDegree D s) = D.B := by
          have h1 := shellBoundaryEdges_partition (D := D) (P := P)
          have h2 : (∑ s ∈ ShellSites D, (shellBoundaryEdges D s).card) =
              (Finset.univ : Finset (Fin D.B)).card := by
            rw [← Finset.card_biUnion h1.1, h1.2.1 hClean]
          simpa [fanDegree] using h2
        simpa [physicalEffFan, B0] using hsumF
      | true =>
        let cd := extractSingleEarCutData D hT hCore P hBnd; have h1 := shellBoundaryEdges_partition (D := D) (P := P)
        have h2 : (∑ s ∈ ShellSites D, (shellBoundaryEdges D s).card) = D.B - 2 := by
          rw [← Finset.card_biUnion h1.1, h1.2.2 cd, cd.ordBnd_eq]
          have hne : cd.kPrev ≠ cd.kEar := by
            rw [cd.kPrev_eq]; intro heq; have hnext := congrArg D.boundary.next heq; rw [ownerNext_ownerPrev] at hnext; have h01 := ownerStep_inj_lt D cd.kEar (by omega) (by omega) (show ownerStep D 0 cd.kEar = ownerStep D 1 cd.kEar from hnext); omega
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        have h3 : (∑ s ∈ ShellSites D, physicalEffFan D hT hCore hBnd s) =
            (∑ s ∈ ShellSites D, fanDegree D s) + 1 := by
          have : (∑ s ∈ ShellSites D, physicalEffFan D hT hCore hBnd s) = (∑ s ∈ ShellSites D, fanDegree D s) +
              ∑ s ∈ ShellSites D, if s = cd.sCut then 1 else 0 := Finset.sum_add_distrib
          rw [this, Finset.sum_ite_eq']; simp only [cd.sCut_shell, ↓reduceIte]
        have hfan : (∑ s ∈ ShellSites D, fanDegree D s) = D.B - 2 := h2; have hB0Def : B0 = D.B - 1 := rfl; omega
    rw [← hSumIdx, hSumShell, hEffSum]
  have hCumSucc : ∀ k, rimCum (k + 1) = rimCum k + rimG k := fun k => Finset.sum_range_succ rimG k
  have hRotSymm : ∀ k, (finRotate P.size).symm (rimIdx (k + 1)) = rimIdx k := by
    intro k; dsimp only [rimIdx]; rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
  refine ⟨hB0Ge6, hTotRim, ?_⟩
  cases e1Flag with
  | false =>
    have hClean : oooBoundaryEdges D = ∅ := hBnd
    have hB0Eq : B0 = D.B := by simp [B0]
    let bndNode (u : ℕ) : Fin D.B := ownerStep D u aX
    have hSup : ∀ k ≤ P.size, supIdx P ((finRotate P.size).symm (rimIdx k)) = bndNode (rimCum k) := by
      intro k hk
      induction k with
      | zero => simp [rimCum, rimIdx, bndNode, aX, ownerStep]
      | succ k ih =>
        rw [hRotSymm k]; have hcf := clean_outer_fan_structure D hT hCore P hClean (rimIdx k)
        have hstep : ownerStep D (rimG k) (supIdx P ((finRotate P.size).symm (rimIdx k))) =
            supIdx P (rimIdx k) := hcf.1
        rw [← hstep, ih (by omega), hCumSucc k]; dsimp only [bndNode]; rw [ownerStep_add]
    refine ⟨bndNode, ?_, ?_, (fun _ _ => rfl), hSup, ?_, ?_⟩
    · intro u; dsimp only [bndNode]; rw [hB0Eq, Nat.add_comm, ← ownerStep_add, ownerStep_B]
    · intro u1 u2 heq; exact Fin.ext (ownerStep_inj_lt D aX (hB0Eq ▸ u1.isLt) (hB0Eq ▸ u2.isLt) heq)
    · intro k hk; have h := hSup (k + 1) (Nat.succ_le_of_lt hk); rwa [hRotSymm k] at h
    · intro k hk t _; rw [hSup k (Nat.le_of_lt hk)]; dsimp only [bndNode]
      refine ⟨ownerStep_add D (rimCum k) t aX, ?_⟩
      exact (Function.iterate_succ_apply' D.boundary.next (rimCum k + t) aX).symm
  | true =>
    let cd := extractSingleEarCutData D hT hCore P hBnd; let aCut := physSingleEarCutPos D hT hCore hBnd
    have hB0Succ : B0 + 1 = D.B := by have : B0 = D.B - 1 := rfl; omega
    let iCut := (exists_unique_rimIdx P cd.sCut_shell).choose; have hiCutV : P.vertex iCut = cd.sCut := (exists_unique_rimIdx P cd.sCut_shell).choose_spec.1
    have hjCutEx : ∃ j < P.size, rimIdx j = iCut := by
      have hm : iCut ∈ (Finset.range P.size).image rimIdx := by rw [finRotate_iterate_range_eq_univ]; exact Finset.mem_univ _
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm; exact ⟨j, Finset.mem_range.mp hj, heq⟩
    let jCut := hjCutEx.choose; have hjCutLt : jCut < P.size := hjCutEx.choose_spec.1; have hjCutEq : rimIdx jCut = iCut := hjCutEx.choose_spec.2
    have hCutAt : ∀ k < P.size, P.vertex (rimIdx k) = cd.sCut ↔ k = jCut := by
      intro k hk
      constructor
      · intro hv; have hiEq : rimIdx k = rimIdx jCut := P.vertex.injective (hv.trans (hjCutEq ▸ hiCutV).symm); exact finRotate_iterate_inj_lt iX hk hjCutLt hiEq
      · rintro rfl; rw [hjCutEq]; exact hiCutV
    have haCutLt : aCut.val < rimG jCut := by dsimp only [rimG]; rw [hjCutEq, hiCutV]; exact aCut.isLt
    let earOff : ℕ := rimCum jCut + aCut.val
    have hEarOffLt : earOff < B0 := by
      have h1 : rimCum (jCut + 1) ≤ B0 := hTotRim ▸ Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hjCutLt)); rw [hCumSucc] at h1; dsimp only [earOff]; omega
    let physStep (u : ℕ) : ℕ := if u % B0 ≤ earOff then u % B0 else u % B0 + 1; let bndNode (u : ℕ) : Fin D.B := ownerStep D (physStep u) aX
    have hRaw : ∀ k ≤ P.size, supIdx P ((finRotate P.size).symm (rimIdx k)) =
          ownerStep D (rimCum k + if jCut < k then 1 else 0) aX := by
      intro k hk
      induction k with
      | zero => simp [rimCum, rimIdx, aX, ownerStep]
      | succ k ih =>
        rw [hRotSymm k]
        have hkLt : k < P.size := by omega
        by_cases hkj : k = jCut
        · subst hkj; have hsp := physSingleEarCutPos_spec D hT hCore hBnd
          have h2 : ownerStep D (rimG jCut + 1) (supIdx P ((finRotate P.size).symm (rimIdx jCut))) =
              supIdx P (rimIdx jCut) := by
            have := hsp.2.1; dsimp only [rimG]; rw [hjCutEq, hiCutV]; simpa only [hjCutEq] using this
          rw [← h2, ih (by omega), hCumSucc]; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero, Nat.lt_succ_self]; rw [ownerStep_add, Nat.add_assoc]
        · have hneS : P.vertex (rimIdx k) ≠ cd.sCut := mt (hCutAt k hkLt).mp hkj; have hsf := (singleEar_outer_fan_structure D P cd (rimIdx k)).2.1 hneS
          have hstep : ownerStep D (rimG k) (supIdx P ((finRotate P.size).symm (rimIdx k))) =
              supIdx P (rimIdx k) := hsf.1
          rw [← hstep, ih (by omega), hCumSucc]
          have hltIff : (jCut < k + 1) ↔ (jCut < k) := by omega
          simp only [hltIff]; rw [ownerStep_add]; congr 1; omega
    have hSup : ∀ k ≤ P.size, supIdx P ((finRotate P.size).symm (rimIdx k)) = bndNode (rimCum k) := by
      intro k hk; rw [hRaw k hk]; dsimp only [bndNode, physStep]; have hCumLe : rimCum k ≤ B0 := hTotRim ▸ Finset.sum_le_sum_of_subset (Finset.range_mono hk)
      by_cases hle : k ≤ jCut
      · have hnot : ¬ (jCut < k) := by omega
        have hCumLeJ : rimCum k ≤ earOff := by
          have := Finset.sum_le_sum_of_subset (f := rimG) (Finset.range_mono hle); dsimp only [rimCum, earOff] at this ⊢; omega
        have hltB0 : rimCum k < B0 := by omega
        simp only [hnot, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt hltB0, hCumLeJ]
      · have hgt : jCut < k := by omega
        have hCumGt : earOff < rimCum k := by
          have := Finset.sum_le_sum_of_subset (f := rimG) (Finset.range_mono (Nat.succ_le_of_lt hgt)); rw [Finset.sum_range_succ] at this; dsimp only [rimCum, earOff] at this ⊢; omega
        by_cases hEqB0 : rimCum k = B0
        · simp only [hgt, ↓reduceIte, hEqB0, hB0Succ, Nat.mod_self, Nat.zero_le, ownerStep_B]; rfl
        · have hltB0 : rimCum k < B0 := by omega
          have hnotLe : ¬ (rimCum k ≤ earOff) := by omega
          simp only [hgt, ↓reduceIte, Nat.mod_eq_of_lt hltB0, hnotLe]
    have hBndNext : ∀ u < B0, u ≠ earOff → D.boundary.next (bndNode u) = bndNode (u + 1) := by
      intro u hu hne; dsimp only [bndNode, physStep]; rw [Nat.mod_eq_of_lt hu]
      by_cases hlt : u < earOff
      · have hle1 : u ≤ earOff := by omega
        have hle2 : u + 1 ≤ earOff := by omega
        have hu1 : u + 1 < B0 := by omega
        simp only [hle1, ↓reduceIte, Nat.mod_eq_of_lt hu1, hle2]; exact (Function.iterate_succ_apply' D.boundary.next u aX).symm
      · have hgt : ¬ (u ≤ earOff) := by omega
        simp only [hgt, ↓reduceIte]
        by_cases hlast : u + 1 = B0
        · rw [hlast, Nat.mod_self, show (if 0 ≤ earOff then 0 else 1) = 0 by simp]
          have hstepB : D.boundary.next (ownerStep D B0 aX) = ownerStep D D.B aX := by
            rw [← hB0Succ]; exact (Function.iterate_succ_apply' D.boundary.next B0 aX).symm
          rw [hstepB, ownerStep_B]; rfl
        · have hu1 : u + 1 < B0 := by omega
          have hnot2 : ¬ (u + 1 ≤ earOff) := by omega
          simp only [Nat.mod_eq_of_lt hu1, hnot2, ↓reduceIte]; exact (Function.iterate_succ_apply' D.boundary.next (u + 1) aX).symm
    refine ⟨bndNode, ?_, ?_, (fun h => by cases h), hSup, ?_, ?_⟩
    · intro u; dsimp only [bndNode, physStep]; rw [Nat.add_mod_right]
    · intro u1 u2 heq; dsimp only [bndNode, physStep] at heq; rw [Nat.mod_eq_of_lt u1.isLt, Nat.mod_eq_of_lt u2.isLt] at heq
      have hm1 : (if u1.val ≤ earOff then u1.val else u1.val + 1) < D.B := by split_ifs <;> omega
      have hm2 : (if u2.val ≤ earOff then u2.val else u2.val + 1) < D.B := by split_ifs <;> omega
      have hEqM := ownerStep_inj_lt D aX hm1 hm2 heq
      apply Fin.ext
      by_cases h1 : u1.val ≤ earOff <;> by_cases h2 : u2.val ≤ earOff <;> simp [h1, h2] at hEqM <;> omega
    · intro k hk; have h := hSup (k + 1) (Nat.succ_le_of_lt hk); rwa [hRotSymm k] at h
    · intro k hk t ht
      have huLt : rimCum k + t < B0 := by
        have h1 : rimCum (k + 1) ≤ B0 := hTotRim ▸ Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hk)); rw [hCumSucc] at h1; omega
      refine ⟨fun hneS => ?_, fun heqS => ?_⟩
      · have hkj : k ≠ jCut := mt (hCutAt k hk).mpr hneS; rw [hRaw k (Nat.le_of_lt hk)]
        have hneEar : rimCum k + t ≠ earOff := by
          rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
          · have h1 : rimCum (k + 1) ≤ rimCum jCut := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hlt)); rw [hCumSucc] at h1; dsimp only [earOff]; omega
          · have h1 : rimCum (jCut + 1) ≤ rimCum k := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hgt)); rw [hCumSucc] at h1; dsimp only [earOff]; omega
        refine ⟨?_, hBndNext (rimCum k + t) huLt hneEar⟩
        dsimp only [bndNode, physStep]; rw [Nat.mod_eq_of_lt huLt, ownerStep_add]
        rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
        · have hnot : ¬ (jCut < k) := by omega
          have hleE : rimCum k + t ≤ earOff := by
            have h1 : rimCum (k + 1) ≤ rimCum jCut := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hlt)); rw [hCumSucc] at h1; dsimp only [earOff]; omega
          simp only [hnot, hleE, ↓reduceIte, Nat.add_zero]
        · have hnotLe : ¬ (rimCum k + t ≤ earOff) := by
            have h1 : rimCum (jCut + 1) ≤ rimCum k := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hgt)); rw [hCumSucc] at h1; dsimp only [earOff]; omega
          simp only [hgt, hnotLe, ↓reduceIte]; congr 1; omega
      · have hkj : k = jCut := (hCutAt k hk).mp heqS; subst hkj; have hRawK := hRaw jCut (Nat.le_of_lt hk); simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at hRawK
        refine ⟨fun htEq => ?_, fun htNe => ?_⟩
        · have huEar : rimCum jCut + t = earOff := by dsimp only [earOff]; omega
          have hsp := physSingleEarCutPos_spec D hT hCore hBnd
          have hkPrev : cd.kPrev = ownerStep D earOff aX := by
            have h1 : ownerStep D aCut.val (supIdx P ((finRotate P.size).symm iCut)) = cd.kPrev := hsp.1; rw [← hjCutEq, hRawK, ownerStep_add] at h1; exact h1.symm
          have hBndEar : bndNode (rimCum jCut + t) = ownerStep D earOff aX := by
            rw [huEar]; dsimp only [bndNode, physStep]; simp only [Nat.mod_eq_of_lt hEarOffLt, le_rfl, ↓reduceIte]
          have hBndNext2 : ownerStep D 2 cd.kPrev = bndNode (rimCum jCut + t + 1) := by
            rw [hkPrev, huEar, ownerStep_add]; dsimp only [bndNode, physStep]
            by_cases hlast : earOff + 1 = B0
            · rw [hlast, Nat.mod_self, show (if 0 ≤ earOff then 0 else 1) = 0 by simp, show earOff + 2 = D.B by omega, ownerStep_B]; rfl
            · have hlt1 : earOff + 1 < B0 := by omega
              have hnot : ¬ (earOff + 1 ≤ earOff) := by omega
              simp only [Nat.mod_eq_of_lt hlt1, hnot, ↓reduceIte]
          have hkNextEq : cd.kNext = ownerStep D 2 cd.kPrev := by rw [cd.kPrev_eq, ownerStep_two_ownerPrev, cd.kNext_eq]
          exact ⟨hkPrev.trans hBndEar.symm, hBndNext2, hkNextEq.trans hBndNext2⟩
        · have hneEar : rimCum jCut + t ≠ earOff := by dsimp only [earOff]; omega
          refine ⟨?_, hBndNext (rimCum jCut + t) huLt hneEar⟩
          rw [hRawK, ownerStep_add]; dsimp only [bndNode, physStep]; rw [Nat.mod_eq_of_lt huLt]
          by_cases hlt : t < aCut.val
          · have hleE : rimCum jCut + t ≤ earOff := by dsimp only [earOff]; omega
            dsimp only [aCut] at hlt; simp only [hlt, hleE, ↓reduceIte]
          · have hnotLe : ¬ (rimCum jCut + t ≤ earOff) := by dsimp only [earOff]; omega
            dsimp only [aCut] at hlt; simp only [hlt, hnotLe, ↓reduceIte]; rw [Nat.add_assoc]

/-! ### Section 4b.3: Symbolic Walk `prevO`, Rim-Outer Label Gluing & Balanced `GlobalDualWeights` -/

/-- Exact right-hand `oBetween` label `stepBlkOR` emitted by step `r` of a sector walk. -/
def stepBlkOR (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (a : Nat)
    (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) : D2OuterLabel :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
  let sStart : D2SiteSig :=
    if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
  let sEnd : D2SiteSig :=
    if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  let sCur : D2SiteSig :=
    if h0 : r.val = 0 then sStart else ⟨0, gNxt ⟨r.val - 1, by omega⟩, false, sjt, 0⟩
  let sNxt : D2SiteSig :=
    if r.val + 1 == a then sEnd else ⟨0, gNxt r, false, sjt, 0⟩
  let lCur : Nat := walkPrefixL a gNxt ch r.val
  match ch r with
  | .c2 => oBetween secTag xyOn b sj sCur sNxt lCur
  | .c4 gT => oBetween secTag xyOn b sj ⟨0, gT, true, sjt, 0⟩ sNxt (lCur + gT)
  | .c6 _ gA gB =>
      let ptB : Nat := if secTag then 2 else 0
      oBetween secTag xyOn b sj ⟨0, gB, true, sjt, ptB⟩ sNxt (lCur + gA + gB)

/-- Exact left-hand `oBetween` label `stepBlkOL` emitted by step `r` of a sector walk. -/
def stepBlkOL (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (a : Nat)
    (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) : D2OuterLabel :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
  let sStart : D2SiteSig :=
    if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
  let sEnd : D2SiteSig :=
    if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  let sCur : D2SiteSig :=
    if h0 : r.val = 0 then sStart else ⟨0, gNxt ⟨r.val - 1, by omega⟩, false, sjt, 0⟩
  let sNxt : D2SiteSig :=
    if r.val + 1 == a then sEnd else ⟨0, gNxt r, false, sjt, 0⟩
  let lCur : Nat := walkPrefixL a gNxt ch r.val
  match ch r with
  | .c2 => oBetween secTag xyOn b sj sCur sNxt lCur
  | .c4 gT => oBetween secTag xyOn b sj sCur ⟨0, gT, true, sjt, 0⟩ lCur
  | .c6 _ gA _ =>
      let ptA : Nat := if secTag then 1 else 0
      oBetween secTag xyOn b sj sCur ⟨0, gA, true, sjt, ptA⟩ lCur

/-- Exact `prevO` invariant of `walkNode`: at every intermediate node `k` (`0 < k < a`),
`st.prevO = stepBlkOR cert b sj a gNxt ch ⟨k - 1, _⟩`. -/
theorem walkNode_prevO_eq (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (ha : a = if sj then b.a1 else b.a0) (ha2 : 2 ≤ a) (hgEnd : gNxt ⟨a - 1, by omega⟩ = if sj then b.gX else b.gY) (hgCore : ∀ r : Fin a, r.val + 1 < a → gNxt r ≤ cert.gMaxCore) (hch : ∀ r : Fin a, match ch r with
      | .c2 => True
      | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip
      | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip)
    (hSumL : walkPrefixL a gNxt ch a = if sj then b.L1 else b.L0) (hSumE : walkPrefixE a ch a ≤ cert.K - b.a0 - b.a1) (k : Nat) (hkPos : 0 < k) (hkLt : k < a) :
    ∃ st : D2StepState, walkNode cert bi b sj a gNxt ch k (Nat.le_of_lt hkLt) = .mid st ∧ st.t = k ∧ st.lCur = walkPrefixL a gNxt ch k ∧ st.gCur = gNxt ⟨k - 1, by omega⟩ ∧ st.prevO = stepBlkOR cert b sj a gNxt ch ⟨k - 1, by omega⟩ ∧
      st.prevG = (stepLastOut (if sj then b.gY else b.gX) a gNxt ch ⟨k - 1, by omega⟩).gCap := by
  have hw := walkNode_invariants_and_admissible cert bi b sj a gNxt ch ha ha2 hgEnd hgCore hch hSumL hSumE
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨st, hEq, ht, hl, _, hg, hpg, _, _⟩ := (hw.1 (k' + 1) hkLt).2 hkPos
    refine ⟨st, hEq, ht, hl, hg, ?_, hpg⟩
    let r : Fin a := ⟨k', by omega⟩
    have hWN : walkNode cert bi b sj a gNxt ch (k' + 1) (Nat.le_of_lt hkLt) = (buildD2StepSpec cert bi b sj
          (walkNode cert bi b sj a gNxt ch k' (by omega)) (gNxt r) (ch r)).dst := rfl
    rw [hEq] at hWN
    have hNotLast : (k' + 1 == if sj then b.a1 else b.a0) = false := by rw [← ha]; exact beq_false_of_ne (by omega)
    have hNotLastA : (k' + 1 == a) = false := beq_false_of_ne (by omega)
    by_cases hk1 : k' = 0
    · subst hk1; have hprev : walkNode cert bi b sj a gNxt ch 0 (by omega) = .root := rfl; rw [hprev] at hWN; unfold buildD2StepSpec at hWN; simp only [hNotLast, Bool.false_eq_true, decide_false, ↓reduceIte] at hWN; unfold stepBlkOR; have hL0 : walkPrefixL a gNxt ch 0 = 0 := walkPrefixL_zero a gNxt ch
      cases hcr : ch r with
      | c2 =>
        rw [hcr] at hWN; have hpo := congrArg D2StepState.prevO (D2DagNode.mid.inj hWN); simpa [r, hNotLastA, hL0, hcr] using hpo
      | c4 gT =>
        rw [hcr] at hWN; have hpo := congrArg D2StepState.prevO (D2DagNode.mid.inj hWN); simpa [r, hNotLastA, hL0, hcr] using hpo
      | c6 diag gA gB =>
        rw [hcr] at hWN; have hpo := congrArg D2StepState.prevO (D2DagNode.mid.inj hWN); simpa [r, hNotLastA, hL0, hcr] using hpo
    · have hk1Pos : 0 < k' := by omega
      obtain ⟨stp, hEqp, htp, hlp, _, hgp, _, _, _⟩ := (hw.1 k' (by omega)).2 hk1Pos; rw [hEqp] at hWN; unfold buildD2StepSpec at hWN; simp only [htp, hNotLast, Bool.false_eq_true, decide_false, ↓reduceIte] at hWN; unfold stepBlkOR
      cases hcr : ch r with
      | c2 =>
        rw [hcr] at hWN; have hpo := congrArg D2StepState.prevO (D2DagNode.mid.inj hWN); simpa [r, hk1, hNotLastA, hlp, hgp, hcr] using hpo
      | c4 gT =>
        rw [hcr] at hWN; have hpo := congrArg D2StepState.prevO (D2DagNode.mid.inj hWN); simpa [r, hk1, hNotLastA, hlp, hgp, hcr] using hpo
      | c6 diag gA gB =>
        rw [hcr] at hWN; have hpo := congrArg D2StepState.prevO (D2DagNode.mid.inj hWN); simpa [r, hk1, hNotLastA, hlp, hgp, hcr] using hpo

/-- Exact `rimCum` offsets along sector 0 and sector 1 matching `walkPrefixL` and `b.gX`/`b.gY`. -/
theorem rimCum_sector_offsets (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    let P := extractCentralPatchData D hT hCore
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j; let tot0 := rimOff0 S hCore hPockets S.a0; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd
    let gX := physicalEffFan D hT hCore hBnd bridge.pX; let gY := physicalEffFan D hT hCore hBnd bridge.pY
    rimCum 0 = 0 ∧
    rimCum 1 = gX ∧
    (∀ r : Fin S.a0, rimCum (rimOff0 S hCore hPockets r.val + 1) = gX + walkPrefixL S.a0 gNxt0 ch0 r.val ∧ (0 < r.val → rimCum (rimOff0 S hCore hPockets r.val) = gX + (walkPrefixL S.a0 gNxt0 ch0 r.val - physicalEffFan D hT hCore hBnd (S.core0 r.castSucc)))) ∧
    rimCum tot0 = gX + walkPrefixL S.a0 gNxt0 ch0 S.a0 ∧
    rimCum (tot0 + 1) = gX + walkPrefixL S.a0 gNxt0 ch0 S.a0 + gY ∧
    (∀ r : Fin S.a1, rimCum (tot0 + rimOff1 S hCore hPockets r.val + 1) = gX + walkPrefixL S.a0 gNxt0 ch0 S.a0 + gY + walkPrefixL S.a1 gNxt1 ch1 r.val ∧ (0 < r.val → rimCum (tot0 + rimOff1 S hCore hPockets r.val) = gX + walkPrefixL S.a0 gNxt0 ch0 S.a0 + gY +
            (walkPrefixL S.a1 gNxt1 ch1 r.val - physicalEffFan D hT hCore hBnd (S.core1 r.castSucc)))) := by
  intro P iX rimIdx rimG rimCum tot0 gNxt0 ch0 gNxt1 ch1 gX gY; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd; have hX : P.vertex iX = bridge.pX := hcyc.1
  have hY : P.vertex (rimIdx tot0) = bridge.pY := by
    have hiY := hcyc.2.2.2.1
    rw [show rimIdx tot0 = (extractStepRimData1 D hT S hCore hPockets hBnd
      ⟨0, by have := S.a1_ge_two; omega⟩).iStart from hiY.symm]
    exact hcyc.2.1
  have hCumSucc (k : ℕ) : rimCum (k + 1) = rimCum k + rimG k := Finset.sum_range_succ rimG k
  have hC1 : rimCum 1 = gX := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hCumSucc 0]; simp [rimCum, rimG, rimIdx, hX, gX]
  have hGe0 : ∀ (r : Fin S.a0), 0 < r.val →
      physicalEffFan D hT hCore hBnd (S.core0 r.castSucc) ≤ walkPrefixL S.a0 gNxt0 ch0 r.val := by
    intro r hrPos
    let rp : Fin S.a0 := ⟨r.val - 1, by omega⟩
    have h1 := walkPrefixL_succ S.a0 gNxt0 ch0 rp
    have hkEq : rp.val + 1 = r.val := by dsimp [rp]; omega
    have hlt1 : rp.val + 1 < S.a0 := by dsimp [rp]; omega
    have hsucc : rp.succ = r.castSucc := Fin.ext hkEq
    have hgEq : gNxt0 rp = physicalEffFan D hT hCore hBnd (S.core0 r.castSucc) := by dsimp only [gNxt0, physGNxt0]; rw [hsucc]
    simp only [hlt1, ↓reduceIte, hgEq] at h1; rw [hkEq] at h1; omega
  have hInd0 : ∀ k (hk : k ≤ S.a0), rimCum (rimOff0 S hCore hPockets k) = gX + walkPrefixL S.a0 gNxt0 ch0 k - (if hk0 : 0 < k then if hkA : k < S.a0 then
            physicalEffFan D hT hCore hBnd (S.core0 ⟨k, by omega⟩) else 0 else gX) := by
    intro k hk
    induction k with
    | zero => simp [rimOff0_zero, walkPrefixL_zero, rimCum]
    | succ k ih =>
      let r : Fin S.a0 := ⟨k, by omega⟩
      have hStep := rimOff0_succ S hCore hPockets r; have hWL := walkPrefixL_succ S.a0 gNxt0 ch0 r; dsimp only [r] at hStep hWL; have hR0 := hcyc.2.2.1 r
      have hV0 : P.vertex (rimIdx (rimOff0 S hCore hPockets k)) = S.core0 r.castSucc := by
        rw [show rimIdx (rimOff0 S hCore hPockets k) = (extractStepRimData0 D hT S hCore hPockets hBnd r).iStart from hR0.symm]; exact (extractStepRimData0 D hT S hCore hPockets hBnd r).vStart_eq
      have hG0 : rimG (rimOff0 S hCore hPockets k) = physicalEffFan D hT hCore hBnd (S.core0 r.castSucc) := by dsimp only [rimG]; rw [hV0]
      have hBase : rimCum (rimOff0 S hCore hPockets k + 1) = gX + walkPrefixL S.a0 gNxt0 ch0 k := by
        rw [hCumSucc, ih (by omega), hG0]
        by_cases hk0 : k = 0
        · subst hk0; have hc0 : S.core0 r.castSucc = bridge.pX := S.core0_start; rw [hc0]; simp [walkPrefixL_zero, gX]
        · have hkPos : 0 < k := by omega
          have hkLt : k < S.a0 := by omega
          have hGe := hGe0 r hkPos; dsimp only [r] at hGe; simp only [hkPos, hkLt, ↓reduceDIte]
          have hcs : r.castSucc = ⟨k, by omega⟩ := rfl
          rw [hcs] at hGe ⊢; omega
      have hEarSum : rimCum (rimOff0 S hCore hPockets (k + 1)) =
          rimCum (rimOff0 S hCore hPockets k + 1) + (ch0 r).tipFanSum := by
        rw [hStep]
        cases hknd : (extractStepGeo0 S hCore hPockets r).kind with
        | c2 =>
          have hch : ch0 r = .c2 := by unfold ch0 physCh0 physStepChoice; simp [hknd]
          simp [blockEarDelta, hch, D2StepChoice.tipFanSum]
        | c4 =>
          have hr4 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c4_rim hknd
          have hch : ch0 r = .c4 (physicalEffFan D hT hCore hBnd
              (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA) := by
            unfold ch0 physCh0 physStepChoice; simp [hknd]
          have hV1 : P.vertex (rimIdx (rimOff0 S hCore hPockets k + 1)) =
              (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA := by
            dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR0]; exact hr4.2.1
          simp only [blockEarDelta, hch, D2StepChoice.tipFanSum]
          rw [show rimOff0 S hCore hPockets k + (1 + 1) = (rimOff0 S hCore hPockets k + 1) + 1 by omega, hCumSucc, show rimG (rimOff0 S hCore hPockets k + 1) = physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA by
              dsimp only [rimG]; rw [hV1]]
        | c6 diag =>
          have hr6 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c6_rim diag hknd
          have hch : ch0 r = .c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB) := by
            unfold ch0 physCh0 physStepChoice; simp [hknd]
          have hV1 : P.vertex (rimIdx (rimOff0 S hCore hPockets k + 1)) =
              (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA := by
            dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR0]; exact hr6.2.2.2.2.1
          have hV2 : P.vertex (rimIdx (rimOff0 S hCore hPockets k + 2)) =
              (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB := by
            dsimp only [rimIdx]; rw [show rimOff0 S hCore hPockets k + 2 = 2 + rimOff0 S hCore hPockets k by omega, Function.iterate_add_apply, ← hR0]
            exact hr6.2.2.2.2.2.1
          simp only [blockEarDelta, hch, D2StepChoice.tipFanSum]; rw [show rimOff0 S hCore hPockets k + (1 + 2) = (rimOff0 S hCore hPockets k + 2) + 1 by omega, hCumSucc, show rimOff0 S hCore hPockets k + 2 = (rimOff0 S hCore hPockets k + 1) + 1 by omega, hCumSucc, Nat.add_assoc]
          congr 1; dsimp only [rimG]; rw [show (rimOff0 S hCore hPockets k + 1) + 1 = rimOff0 S hCore hPockets k + 2 by omega, hV1, hV2]
      dsimp only [r] at hEarSum; rw [hEarSum, hBase, hWL]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
      by_cases hlt : k + 1 < S.a0
      · have hgN : gNxt0 ⟨k, by omega⟩ = physicalEffFan D hT hCore hBnd (S.core0 ⟨k + 1, by omega⟩) := rfl
        simp only [hlt, ↓reduceDIte, ↓reduceIte]; rw [hgN]; omega
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]; omega
  have hTot0 : rimCum tot0 = gX + walkPrefixL S.a0 gNxt0 ch0 S.a0 := by
    have := hInd0 S.a0 le_rfl
    have h0 : 0 < S.a0 := by have := S.a0_ge_two; omega
    simp only [h0, Nat.lt_irrefl, ↓reduceDIte, Nat.sub_zero] at this; exact this
  have hTot01 : rimCum (tot0 + 1) = gX + walkPrefixL S.a0 gNxt0 ch0 S.a0 + gY := by
    rw [hCumSucc, hTot0]; congr 1; dsimp only [rimG]; rw [hY]
  let B00 := gX + walkPrefixL S.a0 gNxt0 ch0 S.a0
  have hGe1 : ∀ (r : Fin S.a1), 0 < r.val →
      physicalEffFan D hT hCore hBnd (S.core1 r.castSucc) ≤ walkPrefixL S.a1 gNxt1 ch1 r.val := by
    intro r hrPos
    let rp : Fin S.a1 := ⟨r.val - 1, by omega⟩
    have h1 := walkPrefixL_succ S.a1 gNxt1 ch1 rp
    have hkEq : rp.val + 1 = r.val := by dsimp [rp]; omega
    have hlt1 : rp.val + 1 < S.a1 := by dsimp [rp]; omega
    have hsucc : rp.succ = r.castSucc := Fin.ext hkEq
    have hgEq : gNxt1 rp = physicalEffFan D hT hCore hBnd (S.core1 r.castSucc) := by dsimp only [gNxt1, physGNxt1]; rw [hsucc]
    simp only [hlt1, ↓reduceIte, hgEq] at h1; rw [hkEq] at h1; omega
  have hInd1 : ∀ k (hk : k ≤ S.a1), rimCum (tot0 + rimOff1 S hCore hPockets k) = B00 + gY + walkPrefixL S.a1 gNxt1 ch1 k - (if hk0 : 0 < k then if hkA : k < S.a1 then
            physicalEffFan D hT hCore hBnd (S.core1 ⟨k, by omega⟩) else 0 else gY) := by
    intro k hk
    induction k with
    | zero => simp [rimOff1_zero, walkPrefixL_zero, hTot0, B00]
    | succ k ih =>
      let r : Fin S.a1 := ⟨k, by omega⟩
      have hStep := rimOff1_succ S hCore hPockets r; have hWL := walkPrefixL_succ S.a1 gNxt1 ch1 r; dsimp only [r] at hStep hWL; have hR1 := hcyc.2.2.2.2.1 r
      have hV0 : P.vertex (rimIdx (tot0 + rimOff1 S hCore hPockets k)) = S.core1 r.castSucc := by
        rw [show rimIdx (tot0 + rimOff1 S hCore hPockets k) = (extractStepRimData1 D hT S hCore hPockets hBnd r).iStart from hR1.symm]; exact (extractStepRimData1 D hT S hCore hPockets hBnd r).vStart_eq
      have hG0 : rimG (tot0 + rimOff1 S hCore hPockets k) =
          physicalEffFan D hT hCore hBnd (S.core1 r.castSucc) := by
        dsimp only [rimG]; rw [hV0]
      have hBase : rimCum (tot0 + rimOff1 S hCore hPockets k + 1) =
          B00 + gY + walkPrefixL S.a1 gNxt1 ch1 k := by
        rw [hCumSucc, ih (by omega), hG0]
        by_cases hk0 : k = 0
        · subst hk0; have hc1 : S.core1 r.castSucc = bridge.pY := S.core1_start; rw [hc1]; simp [walkPrefixL_zero, gY]
        · have hkPos : 0 < k := by omega
          have hkLt : k < S.a1 := by omega
          have hGe := hGe1 r hkPos; dsimp only [r] at hGe; simp only [hkPos, hkLt, ↓reduceDIte]
          have hcs : r.castSucc = ⟨k, by omega⟩ := rfl
          rw [hcs] at hGe ⊢; omega
      have hEarSum : rimCum (tot0 + rimOff1 S hCore hPockets (k + 1)) =
          rimCum (tot0 + rimOff1 S hCore hPockets k + 1) + (ch1 r).tipFanSum := by
        rw [hStep]
        cases hknd : (extractStepGeo1 S hCore hPockets r).kind with
        | c2 =>
          have hch : ch1 r = .c2 := by unfold ch1 physCh1 physStepChoice; simp [hknd]
          simp [blockEarDelta, hch, D2StepChoice.tipFanSum, Nat.add_assoc]
        | c4 =>
          have hr4 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c4_rim hknd
          have hch : ch1 r = .c4 (physicalEffFan D hT hCore hBnd
              (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA) := by
            unfold ch1 physCh1 physStepChoice; simp [hknd]
          have hV1 : P.vertex (rimIdx (tot0 + rimOff1 S hCore hPockets k + 1)) =
              (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA := by
            dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR1]; exact hr4.2.1
          simp only [blockEarDelta, hch, D2StepChoice.tipFanSum]
          rw [show tot0 + (rimOff1 S hCore hPockets k + (1 + 1)) = (tot0 + rimOff1 S hCore hPockets k + 1) + 1 by omega, hCumSucc, show rimG (tot0 + rimOff1 S hCore hPockets k + 1) = physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA by
              dsimp only [rimG]; rw [hV1]]
        | c6 diag =>
          have hr6 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c6_rim diag hknd
          have hch : ch1 r = .c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB) := by
            unfold ch1 physCh1 physStepChoice; simp [hknd]
          have hV1 : P.vertex (rimIdx (tot0 + rimOff1 S hCore hPockets k + 1)) =
              (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA := by
            dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR1]; exact hr6.2.2.2.2.1
          have hV2 : P.vertex (rimIdx (tot0 + rimOff1 S hCore hPockets k + 2)) =
              (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB := by
            dsimp only [rimIdx]; rw [show tot0 + rimOff1 S hCore hPockets k + 2 = 2 + (tot0 + rimOff1 S hCore hPockets k) by omega, Function.iterate_add_apply, ← hR1]
            exact hr6.2.2.2.2.2.1
          simp only [blockEarDelta, hch, D2StepChoice.tipFanSum]; rw [show tot0 + (rimOff1 S hCore hPockets k + (1 + 2)) = (tot0 + rimOff1 S hCore hPockets k + 2) + 1 by omega, hCumSucc, show tot0 + rimOff1 S hCore hPockets k + 2 = (tot0 + rimOff1 S hCore hPockets k + 1) + 1 by omega, hCumSucc, Nat.add_assoc]
          congr 1; dsimp only [rimG]; rw [show (tot0 + rimOff1 S hCore hPockets k + 1) + 1 = tot0 + rimOff1 S hCore hPockets k + 2 by omega, hV1, hV2]
      dsimp only [r] at hEarSum; rw [hEarSum, hBase, hWL]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
      by_cases hlt : k + 1 < S.a1
      · have hgN : gNxt1 ⟨k, by omega⟩ = physicalEffFan D hT hCore hBnd (S.core1 ⟨k + 1, by omega⟩) := rfl
        simp only [hlt, ↓reduceDIte, ↓reduceIte]; rw [hgN]; omega
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]; omega
  refine ⟨by simp [rimCum], hC1, fun r => ⟨?_, fun hrPos => ?_⟩, hTot0, hTot01, fun r => ⟨?_, fun hrPos => ?_⟩⟩
  · have h := hInd0 r.val (Nat.le_of_lt r.isLt); have hR0 := hcyc.2.2.1 r
    have hG0 : rimG (rimOff0 S hCore hPockets r.val) =
        physicalEffFan D hT hCore hBnd (S.core0 r.castSucc) := by
      dsimp only [rimG]; rw [show rimIdx (rimOff0 S hCore hPockets r.val) = (extractStepRimData0 D hT S hCore hPockets hBnd r).iStart from hR0.symm, (extractStepRimData0 D hT S hCore hPockets hBnd r).vStart_eq]
    rw [hCumSucc, h, hG0]
    by_cases hr0 : r.val = 0
    · have hc0 : S.core0 r.castSucc = bridge.pX := by
        rw [show r.castSucc = 0 from Fin.ext hr0]; exact S.core0_start
      rw [hr0, hc0]; simp [walkPrefixL_zero, gX]
    · have hGe := hGe0 r (by omega); simp only [show 0 < r.val by omega, r.isLt, ↓reduceDIte]
      have hcs : (⟨r.val, by omega⟩ : Fin (S.a0 + 1)) = r.castSucc := rfl
      rw [hcs]; omega
  · have h := hInd0 r.val (Nat.le_of_lt r.isLt); simp only [hrPos, r.isLt, ↓reduceDIte] at h; have hGe := hGe0 r hrPos
    have hcs : (⟨r.val, by omega⟩ : Fin (S.a0 + 1)) = r.castSucc := rfl
    rw [h, hcs]; omega
  · have h := hInd1 r.val (Nat.le_of_lt r.isLt); have hR1 := hcyc.2.2.2.2.1 r
    have hG0 : rimG (tot0 + rimOff1 S hCore hPockets r.val) =
        physicalEffFan D hT hCore hBnd (S.core1 r.castSucc) := by
      dsimp only [rimG]; rw [show rimIdx (tot0 + rimOff1 S hCore hPockets r.val) = (extractStepRimData1 D hT S hCore hPockets hBnd r).iStart from hR1.symm, (extractStepRimData1 D hT S hCore hPockets hBnd r).vStart_eq]
    rw [hCumSucc, h, hG0]
    by_cases hr0 : r.val = 0
    · have hc1 : S.core1 r.castSucc = bridge.pY := by
        rw [show r.castSucc = 0 from Fin.ext hr0]; exact S.core1_start
      rw [hr0, hc1]; simp [walkPrefixL_zero, gY, B00]
    · have hGe := hGe1 r (by omega); simp only [show 0 < r.val by omega, r.isLt, ↓reduceDIte]
      have hcs : (⟨r.val, by omega⟩ : Fin (S.a1 + 1)) = r.castSucc := rfl
      rw [hcs]; dsimp only [B00]; omega
  · have h := hInd1 r.val (Nat.le_of_lt r.isLt); simp only [hrPos, r.isLt, ↓reduceDIte] at h; have hGe := hGe1 r hrPos
    have hcs : (⟨r.val, by omega⟩ : Fin (S.a1 + 1)) = r.castSucc := rfl
    rw [h, hcs]; dsimp only [B00]; omega

/-! ### Section 4b.4: Rim Outer-Label Gluing & Balanced `GlobalDualWeights D` -/

/-- One symbolic rim-site entry `(sig, oL, oR, oIn)` in cyclic order around `P`. -/
structure D2RimEntry where
  sig : D2SiteSig
  oL : D2OuterLabel
  oR : D2OuterLabel
  oIn : Nat → D2OuterLabel

/-- Exact symbolic core-site entry at the start of step `r` (`stepRimEntries ... r[0]`). -/
def stepRimCoreEntry (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice)
    (ePrev eNext : D2EndState) (r : Fin a) : D2RimEntry :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let keepO3Gb := hasKeepO3Gb cert.flags; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let gPort : Nat := if sj then b.gY else b.gX
  let sStart : D2SiteSig :=
    if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
  let sEnd : D2SiteSig :=
    if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  let sCur : D2SiteSig :=
    if h0 : r.val = 0 then sStart else ⟨0, gNxt ⟨r.val - 1, by omega⟩, false, sjt, 0⟩
  let sNxt : D2SiteSig :=
    if r.val + 1 == a then sEnd else ⟨0, gNxt r, false, sjt, 0⟩
  let oRight : D2OutOpt := match ch r with
    | .c2 => mkOutOpt sNxt.g sNxt.isTip
    | .c4 gT => ⟨min gT 2, true⟩
    | .c6 _ gA _ => mkOutOpt gA true
  if h0 : r.val = 0 then ⟨sStart,
     if 1 ≤ gPort then portFanOL xyOn sj gPort ePrev.lastOut
     else stepBlkOL cert b sj a gNxt ch r,
     if 1 ≤ gPort then portFanOR xyOn sj gPort eNext.firstOut
     else stepBlkOL cert b sj a gNxt ch r,
     fun pos => o3Label secTag keepO3Gb gPort pos false (max 1 ePrev.lastOut.gCap) (max 1 eNext.firstOut.gCap) 0 0⟩
  else
    let prevG := (stepLastOut gPort a gNxt ch ⟨r.val - 1, by omega⟩).gCap
    ⟨sCur, stepBlkOR cert b sj a gNxt ch ⟨r.val - 1, by omega⟩, stepBlkOL cert b sj a gNxt ch r, fun pos => o3Label secTag keepO3Gb sCur.g pos false (max 1 prevG) (max 1 oRight.gCap) sjt 0⟩

/-- Exact symbolic rim-site entries emitted by sector step `r` (`1` for `c2`, `2` for `c4`,
`3` for `c6`), matching `stepRimIdxs0/1` and `buildD2StepSpec`/`buildD2PortFanSpec`. -/
def stepRimEntries (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice)
    (ePrev eNext : D2EndState) (r : Fin a) : List D2RimEntry :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let keepO3Gb := hasKeepO3Gb cert.flags; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
  let sStart : D2SiteSig :=
    if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
  let sEnd : D2SiteSig :=
    if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  let sCur : D2SiteSig :=
    if h0 : r.val = 0 then sStart else ⟨0, gNxt ⟨r.val - 1, by omega⟩, false, sjt, 0⟩
  let sNxt : D2SiteSig :=
    if r.val + 1 == a then sEnd else ⟨0, gNxt r, false, sjt, 0⟩
  let lCur : Nat := walkPrefixL a gNxt ch r.val; let coreEntry := stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r
  match ch r with
  | .c2 => [coreEntry]
  | .c4 gT =>
      let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩; let oL4 := oBetween secTag xyOn b sj sCur sT lCur; let oR4 := oBetween secTag xyOn b sj sT sNxt (lCur + gT)
      [coreEntry, ⟨sT, oL4, oR4, fun pos => o3Label secTag keepO3Gb gT pos true (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) sjt 0⟩]
  | .c6 _ gA gB =>
      let ptA : Nat := if secTag then 1 else 0; let ptB : Nat := if secTag then 2 else 0; let sA : D2SiteSig := ⟨0, gA, true, sjt, ptA⟩; let sB : D2SiteSig := ⟨0, gB, true, sjt, ptB⟩; let oL6 := oBetween secTag xyOn b sj sCur sA lCur; let oM6 := oBetween secTag xyOn b sj sA sB (lCur + gA); let oR6 := oBetween secTag xyOn b sj sB sNxt (lCur + gA + gB)
      [coreEntry, ⟨sA, oL6, oM6, fun pos => o3Label secTag keepO3Gb gA pos true (max 1 (min sCur.g 2)) (max 1 (min gB 2)) sjt ptA⟩, ⟨sB, oM6, oR6, fun pos => o3Label secTag keepO3Gb gB pos true (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) sjt ptB⟩]

theorem stepRimEntries_length (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (ePrev eNext : D2EndState) (r : Fin a) :
    (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length = 1 + (ch r).earDelta := by
  unfold stepRimEntries
  cases ch r <;> rfl

theorem stepRimEntries_get0 (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (ePrev eNext : D2EndState) (r : Fin a) (h0 : 0 < (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length) : (stepRimEntries cert b sj a gNxt ch ePrev eNext r)[0]'h0 =
      stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r := by
  revert h0
  unfold stepRimEntries
  cases ch r <;> intro h0 <;> rfl

private theorem flatMap_finRange_length_and_get {α : Type*} (a : Nat) (f : Fin a → List α) :
    let off (k : Nat) := ∑ j ∈ Finset.range k, (if hj : j < a then (f ⟨j, hj⟩).length else 0)
    ((List.finRange a).flatMap f).length = off a ∧
    (∀ (r : Fin a) (d : Nat) (hd : d < (f r).length), ∃ hlt : off r.val + d < ((List.finRange a).flatMap f).length, ((List.finRange a).flatMap f)[off r.val + d]'hlt = (f r)[d]'hd) := by
  induction a with
  | zero =>
    refine ⟨by simp, fun r => Fin.elim0 r⟩
  | succ n ih =>
    let f' : Fin n → List α := fun i => f i.castSucc; have ih' := ih f'
    dsimp only at ih'
    have hsplit : List.finRange (n + 1) =
        (List.finRange n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩] := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        by_cases hlt : i < n
        · simp [List.getElem_append_left, hlt]
        · have hi : i = n := by simp at h1; omega
          subst hi; simp
    have hfm : (List.finRange (n + 1)).flatMap f =
        (List.finRange n).flatMap f' ++ f ⟨n, Nat.lt_succ_self n⟩ := by
      rw [hsplit, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hoffEq : ∀ k ≤ n, (∑ j ∈ Finset.range k, (if hj : j < n + 1 then (f ⟨j, hj⟩).length else 0)) =
        (∑ j ∈ Finset.range k, (if hj : j < n then (f' ⟨j, hj⟩).length else 0)) := by
      intro k hk
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hk; simp [hjn, Nat.lt_succ_of_lt hjn, f']
    have hlen : ((List.finRange (n + 1)).flatMap f).length =
        ∑ j ∈ Finset.range (n + 1), (if hj : j < n + 1 then (f ⟨j, hj⟩).length else 0) := by
      rw [hfm, List.length_append, ih'.1, Finset.sum_range_succ, hoffEq n le_rfl]
      simp
    refine ⟨hlen, fun r d hd => ?_⟩
    by_cases hrn : r.val < n
    · let r' : Fin n := ⟨r.val, hrn⟩; have hrEq : r'.castSucc = r := Fin.ext rfl
      have hd' : d < (f' r').length := by dsimp [f']; rwa [hrEq]
      obtain ⟨hlt', hget'⟩ := ih'.2 r' d hd'
      have hoffR : (∑ j ∈ Finset.range r.val, (if hj : j < n + 1 then (f ⟨j, hj⟩).length else 0)) =
          (∑ j ∈ Finset.range r'.val, (if hj : j < n then (f' ⟨j, hj⟩).length else 0)) :=
        hoffEq r.val (Nat.le_of_lt hrn)
      have hltNew : (∑ j ∈ Finset.range r.val, (if hj : j < n + 1 then (f ⟨j, hj⟩).length else 0)) + d <
          ((List.finRange (n + 1)).flatMap f).length := by
        rw [hfm, List.length_append, hoffR]; omega
      refine ⟨hltNew, ?_⟩
      simp only [hfm, hoffR]; rw [List.getElem_append_left hlt', hget']; dsimp only [f']; cases hrEq; rfl
    · have hrVal : r.val = n := by omega
      have hrEq : r = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hrVal
      have hoffN : (∑ j ∈ Finset.range r.val, (if hj : j < n + 1 then (f ⟨j, hj⟩).length else 0)) =
          ((List.finRange n).flatMap f').length := by
        rw [hrVal, hoffEq n le_rfl, ← ih'.1]
      have hltNew : (∑ j ∈ Finset.range r.val, (if hj : j < n + 1 then (f ⟨j, hj⟩).length else 0)) + d <
          ((List.finRange (n + 1)).flatMap f).length := by
        rw [hfm, List.length_append, hoffN, ← hrEq]; omega
      refine ⟨hltNew, ?_⟩
      simp only [hfm, hoffN]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp [← hrEq]

private theorem stepRimEntries_local_laws (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (ePrev eNext : D2EndState) (ha2 : 2 ≤ a) (hFirst : eNext.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩) (hLast : eNext.lastOut = stepLastOut (if sj then b.gY else b.gX) a gNxt ch ⟨a - 1, by omega⟩) (hSumL : walkPrefixL a gNxt ch a = if sj then b.L1 else b.L0)
    (hch4 : ∀ r : Fin a, ∀ gT, ch r = .c4 gT → 1 ≤ gT) :
    let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b
    (∀ r : Fin a,
      let es := stepRimEntries cert b sj a gNxt ch ePrev eNext r
      (∀ k (hk : k + 1 < es.length), (es[k]'(by omega)).oR = (es[k + 1]'hk).oL) ∧
      (es[es.length - 1]'(by rw [stepRimEntries_length]; omega)).oR = stepBlkOR cert b sj a gNxt ch r ∧
      (∀ k (hk : k < es.length), (es[k]'hk).sig.g = 0 → (es[k]'hk).oL = (es[k]'hk).oR)) ∧
    (stepBlkOR cert b sj a gNxt ch ⟨a - 1, by omega⟩ =
      let gEnd := if sj then b.gX else b.gY
      let sEnd : D2SiteSig :=
        if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
        else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
      let Lj := if sj then b.L1 else b.L0
      if 1 ≤ gEnd then portFanOL xyOn (!sj) gEnd eNext.lastOut
      else oBetween secTag xyOn b sj
        ⟨0, eNext.lastOut.gCap, eNext.lastOut.isTip, 0, 0⟩ sEnd Lj) := by
  intro secTag xyOn; let gPort := if sj then b.gY else b.gX
  have hxyL : xyOn = true → 1 ≤ b.L0 ∧ 1 ≤ b.L1 := by
    intro h; dsimp only [xyOn, d2XyOn] at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  have hCoreR0 : (if 1 ≤ gPort then portFanOR xyOn sj gPort eNext.firstOut
      else stepBlkOL cert b sj a gNxt ch ⟨0, by omega⟩) =
      stepBlkOL cert b sj a gNxt ch ⟨0, by omega⟩ := by
    split_ifs with hgP
    · rw [hFirst]; unfold stepFirstOut stepBlkOL; have h0ne : (0 + 1 == a) = false := beq_false_of_ne (by omega); have hL0 : walkPrefixL a gNxt ch 0 = 0 := walkPrefixL_zero a gNxt ch
      cases hch0 : ch ⟨0, by omega⟩ with
      | c2 =>
        simp only [h0ne, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hL0]
        cases sj
        · simp only [Bool.false_eq_true, ↓reduceIte, gPort] at hgP ⊢; exact (oBetween_portX_right_eq_portFanOR secTag xyOn b ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ ⟨0, gNxt ⟨0, by omega⟩, false, if secTag then 0 else 0, 0⟩ rfl rfl hgP).symm
        · simp only [↓reduceIte, gPort] at hgP ⊢; exact (oBetween_portY_right_eq_portFanOR secTag xyOn b ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ ⟨0, gNxt ⟨0, by omega⟩, false, if secTag then 1 else 0, 0⟩ rfl rfl hgP (fun h => (hxyL h).2)).symm
      | c4 gT =>
        have h1 : 1 ≤ gT := hch4 ⟨0, by omega⟩ gT hch0
        have hgt0 : (gT == 0) = false := beq_false_of_ne (by omega); simp only [↓reduceDIte, hL0]
        have hmk : (⟨min gT 2, true⟩ : D2OutOpt) = mkOutOpt gT true := by unfold mkOutOpt; simp [hgt0]
        rw [hmk]
        cases sj
        · simp only [Bool.false_eq_true, ↓reduceIte, gPort] at hgP ⊢; exact (oBetween_portX_right_eq_portFanOR secTag xyOn b ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ ⟨0, gT, true, if secTag then 0 else 0, 0⟩ rfl rfl hgP).symm
        · simp only [↓reduceIte, gPort] at hgP ⊢; exact (oBetween_portY_right_eq_portFanOR secTag xyOn b ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ ⟨0, gT, true, if secTag then 1 else 0, 0⟩ rfl rfl hgP (fun h => (hxyL h).2)).symm
      | c6 diag gA gB =>
        simp only [↓reduceDIte, hL0]
        cases sj
        · simp only [Bool.false_eq_true, ↓reduceIte, gPort] at hgP ⊢; exact (oBetween_portX_right_eq_portFanOR secTag xyOn b ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ ⟨0, gA, true, if secTag then 0 else 0, if secTag then 1 else 0⟩ rfl rfl hgP).symm
        · simp only [↓reduceIte, gPort] at hgP ⊢; exact (oBetween_portY_right_eq_portFanOR secTag xyOn b ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ ⟨0, gA, true, if secTag then 1 else 0, if secTag then 1 else 0⟩ rfl rfl hgP (fun h => (hxyL h).2)).symm
    · rfl
  have hCoreZero : ∀ (r : Fin a) (hr : 0 < r.val), gNxt ⟨r.val - 1, by omega⟩ = 0 → stepBlkOR cert b sj a gNxt ch ⟨r.val - 1, by omega⟩ =
        stepBlkOL cert b sj a gNxt ch r := by
    intro r hr hg0
    let rp : Fin a := ⟨r.val - 1, by omega⟩
    have hWL := walkPrefixL_succ a gNxt ch rp
    have hsucc : rp.val + 1 = r.val := by dsimp [rp]; omega
    have hltA : rp.val + 1 < a := by omega
    simp only [hltA, ↓reduceIte, show gNxt rp = 0 from hg0, Nat.zero_add] at hWL; rw [hsucc] at hWL
    have hr0ne : ¬ (r.val = 0) := by omega
    unfold stepBlkOR stepBlkOL; simp only [hr0ne, ↓reduceDIte]; have hNotLast' : (r.val - 1 + 1 == a) = false := beq_false_of_ne (by omega); simp only [hNotLast', Bool.false_eq_true, ↓reduceIte]
    have hg0' : (⟨0, gNxt ⟨r.val - 1, by omega⟩, false,
        if secTag = true then if sj = true then 1 else 0 else 0, 0⟩ : D2SiteSig).g = 0 := hg0
    cases hcp : ch rp with
    | c2 =>
      simp only [hcp, D2StepChoice.tipFanSum, Nat.add_zero] at hWL; rw [hWL]
      cases ch r <;> exact oBetween_zero_fan_eq secTag xyOn b sj _ _ _ _ hg0'
    | c4 gT =>
      simp only [hcp, D2StepChoice.tipFanSum] at hWL; rw [hWL]
      cases ch r <;> exact oBetween_zero_fan_eq secTag xyOn b sj _ _ _ _ hg0'
    | c6 diag gA gB =>
      simp only [hcp, D2StepChoice.tipFanSum] at hWL; rw [hWL, ← Nat.add_assoc]
      cases ch r <;> exact oBetween_zero_fan_eq secTag xyOn b sj _ _ _ _ hg0'
  refine ⟨fun r => ?_, ?_⟩
  · have hCoreR : (stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r).oR =
        stepBlkOL cert b sj a gNxt ch r := by
      unfold stepRimCoreEntry
      by_cases hr0 : r.val = 0
      · have hrEq : r = ⟨0, by omega⟩ := Fin.ext hr0
        simp only [hr0, ↓reduceDIte]; rw [hrEq]; exact hCoreR0
      · simp [hr0]
    have hCoreZ : (stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r).sig.g = 0 → (stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r).oL =
        (stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r).oR := by
      intro hgz; unfold stepRimCoreEntry at hgz ⊢
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceDIte] at hgz ⊢
        have hgPort0 : gPort = 0 := by cases sj <;> simpa [gPort] using hgz
        have hnot1 : ¬ (1 ≤ gPort) := by omega
        simp [gPort, hnot1]
      · simp only [hr0, ↓reduceDIte] at hgz ⊢; exact hCoreZero r (by omega) hgz
    have hget0 := stepRimEntries_get0 cert b sj a gNxt ch ePrev eNext r (by rw [stepRimEntries_length]; omega)
    have hStepChoice : ∀ (c : D2StepChoice), ch r = c → (∀ k (hk : k + 1 < (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length), ((stepRimEntries cert b sj a gNxt ch ePrev eNext r)[k]'(by omega)).oR = ((stepRimEntries cert b sj a gNxt ch ePrev eNext r)[k + 1]'hk).oL) ∧
        ((stepRimEntries cert b sj a gNxt ch ePrev eNext r)[(stepRimEntries cert b sj a gNxt ch ePrev eNext r).length - 1]'(by rw [stepRimEntries_length]; omega)).oR = stepBlkOR cert b sj a gNxt ch r ∧
        (∀ k (hk : k < (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length), ((stepRimEntries cert b sj a gNxt ch ePrev eNext r)[k]'hk).sig.g = 0 → ((stepRimEntries cert b sj a gNxt ch ePrev eNext r)[k]'hk).oL =
              ((stepRimEntries cert b sj a gNxt ch ePrev eNext r)[k]'hk).oR) := by
      intro c hcr
      cases c with
      | c2 =>
        have hlen : (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length = 1 := by rw [stepRimEntries_length, hcr]; rfl
        refine ⟨fun k hk => by omega, ?_, fun k hk hgz => ?_⟩
        · have h0 : (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length - 1 = 0 := by omega
          simp only [h0, hget0, hCoreR]; unfold stepBlkOL stepBlkOR; rw [hcr]
        · have hk0 : k = 0 := by omega
          subst hk0; rw [hget0] at hgz ⊢; exact hCoreZ hgz
      | c4 gT =>
        have hlen : (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length = 2 := by rw [stepRimEntries_length, hcr]; rfl
        have h1gT : 1 ≤ gT := hch4 r gT hcr
        refine ⟨fun k hk => ?_, ?_, fun k hk hgz => ?_⟩
        · have hk0 : k = 0 := by omega
          subst hk0; rw [hget0, hCoreR]; unfold stepRimEntries stepBlkOL; simp [hcr]
        · have h1 : (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length - 1 = 1 := by omega
          simp only [h1]; unfold stepRimEntries stepBlkOR; simp [hcr]
        · have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · rw [hget0] at hgz ⊢; exact hCoreZ hgz
          · exfalso
            unfold stepRimEntries at hgz; simp [hcr] at hgz; omega
      | c6 diag gA gB =>
        have hlen : (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length = 3 := by rw [stepRimEntries_length, hcr]; rfl
        refine ⟨fun k hk => ?_, ?_, fun k hk hgz => ?_⟩
        · have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · rw [hget0, hCoreR]; unfold stepRimEntries stepBlkOL; simp [hcr]
          · unfold stepRimEntries; simp [hcr]
        · have h2 : (stepRimEntries cert b sj a gNxt ch ePrev eNext r).length - 1 = 2 := by omega
          simp only [h2]; unfold stepRimEntries stepBlkOR; simp [hcr]
        · have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk012 with rfl | rfl | rfl
          · rw [hget0] at hgz ⊢; exact hCoreZ hgz
          · have hgA0 : gA = 0 := by unfold stepRimEntries at hgz; simpa [hcr] using hgz
            unfold stepRimEntries; simp only [hcr, List.getElem_cons_succ, List.getElem_cons_zero, hgA0, Nat.add_zero]; exact oBetween_zero_fan_eq secTag xyOn b sj _ _ _ _ rfl
          · have hgB0 : gB = 0 := by unfold stepRimEntries at hgz; simpa [hcr] using hgz
            unfold stepRimEntries; simp only [hcr, List.getElem_cons_succ, List.getElem_cons_zero, hgB0, Nat.add_zero]; exact oBetween_zero_fan_eq secTag xyOn b sj _ _ _ _ rfl
    exact hStepChoice (ch r) rfl
  · let rL : Fin a := ⟨a - 1, by omega⟩
    have hWL := walkPrefixL_succ a gNxt ch rL
    have hsucc : rL.val + 1 = a := by dsimp [rL]; omega
    have hnotLt : ¬ (rL.val + 1 < a) := by omega
    have hisLast : (a - 1 + 1 == a) = true := beq_iff_eq.mpr (by omega); simp only [hnotLt, ↓reduceIte, Nat.zero_add] at hWL; rw [hsucc, hSumL] at hWL
    have hrLne0 : ¬ (a - 1 = 0) := by omega
    have hrLpos : 0 < a - 1 := by omega
    rw [hLast]; unfold stepBlkOR stepLastOut
    dsimp only
    simp only [hrLne0, hrLpos, ↓reduceDIte, hisLast, ↓reduceIte]
    by_cases hgE : 1 ≤ (if sj then b.gX else b.gY)
    · simp only [hgE, ↓reduceIte]
      cases hcr : ch rL with
      | c2 =>
        simp only [hcr, D2StepChoice.tipFanSum, Nat.add_zero] at hWL; dsimp only [rL] at hWL ⊢; rw [← hWL]
        cases sj
        · simp only [Bool.false_eq_true, ↓reduceIte] at hgE ⊢; exact oBetween_portY_left_eq_portFanOL secTag xyOn b ⟨0, gNxt ⟨a - 1 - 1, by omega⟩, false, if secTag then 0 else 0, 0⟩ ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ rfl rfl hgE (fun h => (hxyL h).1)
        · simp only [↓reduceIte] at hgE ⊢; exact oBetween_portX_left_eq_portFanOL secTag xyOn b ⟨0, gNxt ⟨a - 1 - 1, by omega⟩, false, if secTag then 1 else 0, 0⟩ ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ rfl rfl hgE
      | c4 gT =>
        simp only [hcr, D2StepChoice.tipFanSum] at hWL; dsimp only [rL] at hWL ⊢; rw [← hWL]; have h1 : 1 ≤ gT := hch4 rL gT hcr
        have hmk : (⟨min gT 2, true⟩ : D2OutOpt) = mkOutOpt gT true := by unfold mkOutOpt; simp [beq_false_of_ne (by omega : gT ≠ 0)]
        rw [hmk]
        cases sj
        · simp only [Bool.false_eq_true, ↓reduceIte] at hgE ⊢; exact oBetween_portY_left_eq_portFanOL secTag xyOn b ⟨0, gT, true, if secTag then 0 else 0, 0⟩ ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ rfl rfl hgE (fun h => (hxyL h).1)
        · simp only [↓reduceIte] at hgE ⊢; exact oBetween_portX_left_eq_portFanOL secTag xyOn b ⟨0, gT, true, if secTag then 1 else 0, 0⟩ ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ rfl rfl hgE
      | c6 diag gA gB =>
        simp only [hcr, D2StepChoice.tipFanSum] at hWL; dsimp only [rL] at hWL ⊢; rw [show walkPrefixL a gNxt ch (a - 1) + gA + gB = walkPrefixL a gNxt ch (a - 1) + (gA + gB) by omega, ← hWL]
        cases sj
        · simp only [Bool.false_eq_true, ↓reduceIte] at hgE ⊢; exact oBetween_portY_left_eq_portFanOL secTag xyOn b ⟨0, gB, true, if secTag then 0 else 0, if secTag then 2 else 0⟩ ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ rfl rfl hgE (fun h => (hxyL h).1)
        · simp only [↓reduceIte] at hgE ⊢; exact oBetween_portX_left_eq_portFanOL secTag xyOn b ⟨0, gB, true, if secTag then 1 else 0, if secTag then 2 else 0⟩ ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ rfl rfl hgE
    · simp only [hgE, ↓reduceIte]
      have hgE0 : (if sj then b.gX else b.gY) = 0 := by omega
      have hOBZero (sA sB : D2SiteSig) : oBetween secTag xyOn b sj sA (if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
             else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩)
            (if sj then b.L1 else b.L0) =
          oBetween secTag xyOn b sj sB (if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
             else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩)
            (if sj then b.L1 else b.L0) := by
        unfold oBetween
        cases sj <;> simp only [Bool.false_eq_true, ↓reduceIte] at hgE0 ⊢ <;>
          simp only [hgE0, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      cases hcr : ch rL with
      | c2 =>
        simp only [hcr, D2StepChoice.tipFanSum, Nat.add_zero] at hWL; dsimp only [rL] at hWL ⊢; rw [← hWL]; exact hOBZero _ _
      | c4 gT =>
        simp only [hcr, D2StepChoice.tipFanSum] at hWL; dsimp only [rL] at hWL ⊢; rw [← hWL]; exact hOBZero _ _
      | c6 diag gA gB =>
        simp only [hcr, D2StepChoice.tipFanSum] at hWL; dsimp only [rL] at hWL ⊢; rw [show walkPrefixL a gNxt ch (a - 1) + gA + gB = walkPrefixL a gNxt ch (a - 1) + (gA + gB) by omega, ← hWL]
        exact hOBZero _ _

/-- Exact cyclic rim-entry table + conflict-free global `outerLbl: Fin B0 → D2OuterLabel`
and `bndNode: ℕ → Fin D.B` glued across the entire shell rim (`e1 ∈ {0, 1}`). -/
theorem d2_rim_outer_labels_exist (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (he0 : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) S.a0 le_rfl = .endNode e0) (he1St : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket true S.a1
      (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) S.a1 le_rfl = .endNode e1) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let B0 := D.B - if e1Flag then 1 else 0
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd
    let allEntries : List D2RimEntry := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1))
    ∃ hB0 : 0 < B0, ∃ hLen : allEntries.length = P.size, (∀ (j : Nat) (hj : j < P.size), (allEntries[j]'(hLen.symm ▸ hj)).sig.g = rimG j) ∧ (∀ (r : Fin S.a0) (d : Nat) (hd : d < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length), ∃ hlt : rimOff0 S hCore hPockets r.val + d < P.size, allEntries[rimOff0 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) =
            (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r)[d]'hd) ∧
      (∀ (r : Fin S.a1) (d : Nat) (hd : d < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length), ∃ hlt : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d < P.size, allEntries[rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) = (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r)[d]'hd) ∧
      ∃ outerLbl : Fin B0 → D2OuterLabel, (∀ (k : Nat) (hk : k < P.size), outerLbl ⟨rimCum k % B0, Nat.mod_lt _ hB0⟩ = (allEntries[k]'(hLen.symm ▸ hk)).oL) ∧ (∀ (k : Nat) (hk : k < P.size), outerLbl ⟨(rimCum k + rimG k) % B0, Nat.mod_lt _ hB0⟩ = (allEntries[k]'(hLen.symm ▸ hk)).oR) ∧ (∀ (k : Nat) (hk : k < P.size), ∀ t, 1 ≤ t → t < rimG k →
          outerLbl ⟨(rimCum k + t) % B0, Nat.mod_lt _ hB0⟩ = (allEntries[k]'(hLen.symm ▸ hk)).oIn (t - 1)) := by
  intro P b B0 iX rimIdx rimG rimCum gNxt0 ch0 gNxt1 ch1 allEntries; have hpre := physSector_walk_preconditions D hT hReg S hCore hPockets hBnd cert hGen b hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6; have hESumAll : walkPrefixE S.a0 ch0 S.a0 + walkPrefixE S.a1 ch1 S.a1 = cert.K - b.a0 - b.a1 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw0 := walkNode_invariants_and_admissible cert bi b false S.a0 gNxt0 ch0 hpre.1 S.a0_ge_two hpre.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.1 (by omega); have hw1 := walkNode_invariants_and_admissible cert bi b true S.a1 gNxt1 ch1 hpre.2.1 S.a1_ge_two hpre.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have he0Eq : e0 = hw0.2.1.choose := D2DagNode.endNode.inj (he0.symm.trans hw0.2.1.choose_spec.1); have he1Eq : e1 = hw1.2.1.choose := D2DagNode.endNode.inj (he1St.symm.trans hw1.2.1.choose_spec.1)
  have he0L : e0.lastOut = stepLastOut b.gX S.a0 gNxt0 ch0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ := by rw [he0Eq]; exact hw0.2.1.choose_spec.2.1
  have he0F : e0.firstOut = stepFirstOut S.a0 gNxt0 ch0 ⟨0, by have := S.a0_ge_two; omega⟩ := by rw [he0Eq]; exact hw0.2.1.choose_spec.2.2.1
  have he1L : e1.lastOut = stepLastOut b.gY S.a1 gNxt1 ch1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ := by rw [he1Eq]; exact hw1.2.1.choose_spec.2.1
  have he1F : e1.firstOut = stepFirstOut S.a1 gNxt1 ch1 ⟨0, by have := S.a1_ge_two; omega⟩ := by rw [he1Eq]; exact hw1.2.1.choose_spec.2.2.1
  have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd; have hB7 : 7 ≤ D.B := seven_le_boundary D
  have hB0Pos : 0 < B0 := by dsimp only [B0]; cases e1Flag <;> simp <;> omega
  have hMpos : 0 < P.size := by
    have hmono : ∀ k (hk : k ≤ S.a0), k ≤ rimOff0 S hCore hPockets k := by
      intro k hk; induction k with
      | zero => simp [rimOff0_zero]
      | succ k ih =>
        have hs := rimOff0_succ S hCore hPockets ⟨k, by omega⟩
        have := ih (by omega); dsimp at hs; omega
    have h0 : S.a0 ≤ rimOff0 S hCore hPockets S.a0 := hmono S.a0 le_rfl; have ha0 := S.a0_ge_two; have hsum : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 = P.size := hcyc.2.2.2.2.2.1; omega
  have hfm0 := flatMap_finRange_length_and_get S.a0 (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0); have hfm1 := flatMap_finRange_length_and_get S.a1 (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1)
  have hoff0Eq : ∀ k ≤ S.a0, (∑ j ∈ Finset.range k,
        if hj : j < S.a0 then (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 ⟨j, hj⟩).length else 0) =
      rimOff0 S hCore hPockets k := by
    intro k hk
    induction k with
    | zero => simp [rimOff0_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), rimOff0_succ S hCore hPockets ⟨k, by omega⟩]
      simp only [show k < S.a0 by omega, ↓reduceDIte, stepRimEntries_length]
      congr 2; unfold ch0 physCh0 physStepChoice
      cases (extractStepGeo0 S hCore hPockets ⟨k, by omega⟩).kind <;> rfl
  have hoff1Eq : ∀ k ≤ S.a1, (∑ j ∈ Finset.range k,
        if hj : j < S.a1 then (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 ⟨j, hj⟩).length else 0) =
      rimOff1 S hCore hPockets k := by
    intro k hk
    induction k with
    | zero => simp [rimOff1_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), rimOff1_succ S hCore hPockets ⟨k, by omega⟩]
      simp only [show k < S.a1 by omega, ↓reduceDIte, stepRimEntries_length]
      congr 2; unfold ch1 physCh1 physStepChoice
      cases (extractStepGeo1 S hCore hPockets ⟨k, by omega⟩).kind <;> rfl
  let list0 := (List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0); let list1 := (List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1); have hLen0 : list0.length = rimOff0 S hCore hPockets S.a0 := hfm0.1.trans (hoff0Eq S.a0 le_rfl); have hLen1 : list1.length = rimOff1 S hCore hPockets S.a1 := hfm1.1.trans (hoff1Eq S.a1 le_rfl)
  have hLen : allEntries.length = P.size := by
    dsimp only [allEntries]; rw [List.length_append]; change list0.length + list1.length = P.size; rw [hLen0, hLen1]; exact hcyc.2.2.2.2.2.1
  have hGet0 : ∀ (r : Fin S.a0) (d : Nat) (hd : d < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length), ∃ hlt : rimOff0 S hCore hPockets r.val + d < P.size, allEntries[rimOff0 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) =
          (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r)[d]'hd := by
    intro r d hd; obtain ⟨hlt0, hget0⟩ := hfm0.2 r d hd
    dsimp only at hlt0 hget0
    simp only [hoff0Eq r.val (Nat.le_of_lt r.isLt)] at hlt0 hget0
    have hltP : rimOff0 S hCore hPockets r.val + d < P.size := by
      rw [← hLen]; dsimp only [allEntries]; rw [List.length_append]; change rimOff0 S hCore hPockets r.val + d < list0.length + list1.length; have hlt0' : rimOff0 S hCore hPockets r.val + d < list0.length := hlt0; omega
    refine ⟨hltP, ?_⟩
    dsimp only [allEntries]; rw [List.getElem_append_left hlt0]; exact hget0
  have hGet1 : ∀ (r : Fin S.a1) (d : Nat) (hd : d < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length), ∃ hlt : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d < P.size, allEntries[rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) =
          (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r)[d]'hd := by
    intro r d hd; obtain ⟨hlt1, hget1⟩ := hfm1.2 r d hd
    dsimp only at hlt1 hget1
    simp only [hoff1Eq r.val (Nat.le_of_lt r.isLt)] at hlt1 hget1
    have hltP : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d < P.size := by
      rw [← hLen]; dsimp only [allEntries]; rw [List.length_append]; change _ < list0.length + list1.length; have hlt1' : rimOff1 S hCore hPockets r.val + d < list1.length := hlt1; rw [hLen0]; omega
    refine ⟨hltP, ?_⟩
    dsimp only [allEntries]; rw [List.getElem_append_right (by change list0.length ≤ _; rw [hLen0]; omega)]
    have hidx : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d - ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0)).length =
        rimOff1 S hCore hPockets r.val + d := by
      change rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d - list0.length = _; rw [hLen0]; omega
    simp only [hidx]; exact hget1
  have hDecomp : ∀ j < P.size, (∃ (r : Fin S.a0) (d : Nat) (hd : d < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length), j = rimOff0 S hCore hPockets r.val + d) ∨ (∃ (r : Fin S.a1) (d : Nat) (hd : d < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length), j = rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d) := by
    have haux0 : ∀ k (hk : k ≤ S.a0) (j : Nat), j < rimOff0 S hCore hPockets k → ∃ (r : Fin S.a0) (d : Nat) (hd : d < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length), j = rimOff0 S hCore hPockets r.val + d := by
      intro k
      induction k with
      | zero => intro _ j hj; simp [rimOff0_zero] at hj
      | succ k ih =>
        intro hk j hj
        by_cases hlt : j < rimOff0 S hCore hPockets k
        · exact ih (by omega) j hlt
        · let r : Fin S.a0 := ⟨k, by omega⟩
          have hs := rimOff0_succ S hCore hPockets r
          have hlenR : (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length =
              1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind := by
            rw [stepRimEntries_length]; unfold ch0 physCh0 physStepChoice
            cases (extractStepGeo0 S hCore hPockets r).kind <;> rfl
          dsimp only [r] at hs hlenR
          have hltD : j - rimOff0 S hCore hPockets k < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length := by rw [hlenR]; omega
          refine ⟨r, j - rimOff0 S hCore hPockets k, hltD, by dsimp [r]; omega⟩
    have haux1 : ∀ k (hk : k ≤ S.a1) (j : Nat), j < rimOff1 S hCore hPockets k → ∃ (r : Fin S.a1) (d : Nat) (hd : d < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length), j = rimOff1 S hCore hPockets r.val + d := by
      intro k
      induction k with
      | zero => intro _ j hj; simp [rimOff1_zero] at hj
      | succ k ih =>
        intro hk j hj
        by_cases hlt : j < rimOff1 S hCore hPockets k
        · exact ih (by omega) j hlt
        · let r : Fin S.a1 := ⟨k, by omega⟩
          have hs := rimOff1_succ S hCore hPockets r
          have hlenR : (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length =
              1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind := by
            rw [stepRimEntries_length]; unfold ch1 physCh1 physStepChoice
            cases (extractStepGeo1 S hCore hPockets r).kind <;> rfl
          dsimp only [r] at hs hlenR
          have hltD : j - rimOff1 S hCore hPockets k < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length := by rw [hlenR]; omega
          refine ⟨r, j - rimOff1 S hCore hPockets k, hltD, by dsimp [r]; omega⟩
    intro j hj
    by_cases h0 : j < rimOff0 S hCore hPockets S.a0
    · exact Or.inl (haux0 S.a0 le_rfl j h0)
    · have hsum : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 = P.size := hcyc.2.2.2.2.2.1
      have h1 : j - rimOff0 S hCore hPockets S.a0 < rimOff1 S hCore hPockets S.a1 := by omega
      obtain ⟨r, d, hd, hEq⟩ := haux1 S.a1 le_rfl (j - rimOff0 S hCore hPockets S.a0) h1; exact Or.inr ⟨r, d, hd, by omega⟩
  have hEffX : physicalEffFan D hT hCore hBnd bridge.pX = b.gX := by
    have := hpre.2.2.2.2.1; dsimp only [physGNxt1] at this
    have hEq : (⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ : Fin S.a1).succ =
        ⟨S.a1, Nat.lt_succ_self S.a1⟩ := Fin.ext (by have := S.a1_ge_two; simp; omega)
    rwa [hEq, S.core1_end] at this
  have hEffY : physicalEffFan D hT hCore hBnd bridge.pY = b.gY := by
    have := hpre.2.2.2.1; dsimp only [physGNxt0] at this
    have hEq : (⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ : Fin S.a0).succ =
        ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext (by have := S.a0_ge_two; simp; omega)
    rwa [hEq, S.core0_end] at this
  have hSigG : ∀ (j : Nat) (hj : j < P.size), (allEntries[j]'(hLen.symm ▸ hj)).sig.g = rimG j := by
    intro j hj
    rcases hDecomp j hj with ⟨r, d, hd, rfl⟩ | ⟨r, d, hd, rfl⟩
    · rw [(hGet0 r d hd).2]; have hR0 := hcyc.2.2.1 r
      cases d with
      | zero =>
        rw [stepRimEntries_get0]
        have hV : P.vertex (rimIdx (rimOff0 S hCore hPockets r.val)) = S.core0 r.castSucc := by
          rw [show rimIdx (rimOff0 S hCore hPockets r.val) = (extractStepRimData0 D hT S hCore hPockets hBnd r).iStart from hR0.symm]; exact (extractStepRimData0 D hT S hCore hPockets hBnd r).vStart_eq
        change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets r.val))); rw [hV]; unfold stepRimCoreEntry
        by_cases hr0 : r.val = 0
        · have hc0 : S.core0 r.castSucc = bridge.pX := by
            rw [show r.castSucc = 0 from Fin.ext hr0]; exact S.core0_start
          rw [hc0, hEffX]; simp [hr0]
        · have hsucc : (⟨r.val - 1, by omega⟩ : Fin S.a0).succ = r.castSucc := Fin.ext (by simp; omega)
          simp [hr0, gNxt0, physGNxt0, hsucc]
      | succ d' =>
        cases hk : (extractStepGeo0 S hCore hPockets r).kind with
        | c2 =>
          have hch : ch0 r = .c2 := by unfold ch0 physCh0 physStepChoice; simp [hk]
          rw [stepRimEntries_length, hch] at hd; simp [D2StepChoice.earDelta] at hd
        | c4 =>
          have hr4 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c4_rim hk
          have hch : ch0 r = .c4 (physicalEffFan D hT hCore hBnd
              (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA) := by
            unfold ch0 physCh0 physStepChoice; simp [hk]
          rw [stepRimEntries_length, hch] at hd; simp [D2StepChoice.earDelta] at hd
          have hd0 : d' = 0 := by omega
          subst hd0
          have hV1 : P.vertex (rimIdx (rimOff0 S hCore hPockets r.val + 1)) =
              (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA := by
            dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR0]; exact hr4.2.1
          change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets r.val + 1))); rw [hV1]; unfold stepRimEntries; simp [hch]
        | c6 diag =>
          have hr6 := (extractStepRimData0 D hT S hCore hPockets hBnd r).c6_rim diag hk
          have hch : ch0 r = .c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB) := by
            unfold ch0 physCh0 physStepChoice; simp [hk]
          rw [stepRimEntries_length, hch] at hd; simp [D2StepChoice.earDelta] at hd
          have hd01 : d' = 0 ∨ d' = 1 := by omega
          rcases hd01 with rfl | rfl
          · have hV1 : P.vertex (rimIdx (rimOff0 S hCore hPockets r.val + 1)) =
                (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA := by
              dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR0]; exact hr6.2.2.2.2.1
            change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets r.val + 1))); rw [hV1]; unfold stepRimEntries; simp [hch]
          · have hV2 : P.vertex (rimIdx (rimOff0 S hCore hPockets r.val + 2)) =
                (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB := by
              dsimp only [rimIdx]; rw [show rimOff0 S hCore hPockets r.val + 2 = 2 + rimOff0 S hCore hPockets r.val by omega, Function.iterate_add_apply, ← hR0]; exact hr6.2.2.2.2.2.1
            change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets r.val + 2))); rw [hV2]; unfold stepRimEntries; simp [hch]
    · rw [(hGet1 r d hd).2]; have hR1 := hcyc.2.2.2.2.1 r
      cases d with
      | zero =>
        rw [stepRimEntries_get0]
        have hV : P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val)) =
            S.core1 r.castSucc := by
          rw [show rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val) = (extractStepRimData1 D hT S hCore hPockets hBnd r).iStart from hR1.symm]; exact (extractStepRimData1 D hT S hCore hPockets hBnd r).vStart_eq
        change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val))); rw [hV]; unfold stepRimCoreEntry
        by_cases hr0 : r.val = 0
        · have hc1 : S.core1 r.castSucc = bridge.pY := by
            rw [show r.castSucc = 0 from Fin.ext hr0]; exact S.core1_start
          rw [hc1, hEffY]; simp [hr0]
        · have hsucc : (⟨r.val - 1, by omega⟩ : Fin S.a1).succ = r.castSucc := Fin.ext (by simp; omega)
          simp [hr0, gNxt1, physGNxt1, hsucc]
      | succ d' =>
        cases hk : (extractStepGeo1 S hCore hPockets r).kind with
        | c2 =>
          have hch : ch1 r = .c2 := by unfold ch1 physCh1 physStepChoice; simp [hk]
          rw [stepRimEntries_length, hch] at hd; simp [D2StepChoice.earDelta] at hd
        | c4 =>
          have hr4 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c4_rim hk
          have hch : ch1 r = .c4 (physicalEffFan D hT hCore hBnd
              (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA) := by
            unfold ch1 physCh1 physStepChoice; simp [hk]
          rw [stepRimEntries_length, hch] at hd; simp [D2StepChoice.earDelta] at hd
          have hd0 : d' = 0 := by omega
          subst hd0
          have hV1 : P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + 1)) =
              (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA := by
            dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR1]; exact hr4.2.1
          change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + 1))); rw [hV1]; unfold stepRimEntries; simp [hch]
        | c6 diag =>
          have hr6 := (extractStepRimData1 D hT S hCore hPockets hBnd r).c6_rim diag hk
          have hch : ch1 r = .c6 diag (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA)
              (physicalEffFan D hT hCore hBnd (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB) := by
            unfold ch1 physCh1 physStepChoice; simp [hk]
          rw [stepRimEntries_length, hch] at hd; simp [D2StepChoice.earDelta] at hd
          have hd01 : d' = 0 ∨ d' = 1 := by omega
          rcases hd01 with rfl | rfl
          · have hV1 : P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + 1)) =
                (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA := by
              dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR1]; exact hr6.2.2.2.2.1
            change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + 1))); rw [hV1]; unfold stepRimEntries; simp [hch]
          · have hV2 : P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + 2)) =
                (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB := by
              dsimp only [rimIdx]; rw [show rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + 2 = 2 + (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val) by omega, Function.iterate_add_apply, ← hR1]; exact hr6.2.2.2.2.2.1
            change _ = physicalEffFan D hT hCore hBnd (P.vertex (rimIdx (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + 2))); rw [hV2]; unfold stepRimEntries; simp [hch]
  have hlaw0 := stepRimEntries_local_laws cert b false S.a0 gNxt0 ch0 e1 e0 S.a0_ge_two he0F he0L hpre.2.2.2.2.2.2.2.2.2.1 (fun r gT hcr => by
      have h := hpre.2.2.2.2.2.2.2.1 r; change _ at h; rw [show physCh0 D hT S hCore hPockets hBnd r = .c4 gT from hcr] at h; exact h.2.1)
  have hlaw1 := stepRimEntries_local_laws cert b true S.a1 gNxt1 ch1 e0 e1 S.a1_ge_two he1F he1L hpre.2.2.2.2.2.2.2.2.2.2.1 (fun r gT hcr => by
      have h := hpre.2.2.2.2.2.2.2.2.1 r; change _ at h; rw [show physCh1 D hT S hCore hPockets hBnd r = .c4 gT from hcr] at h; exact h.2.1)
  have hlaw0R : stepBlkOR cert b false S.a0 gNxt0 ch0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ =
      if 1 ≤ b.gY then portFanOL (d2XyOn cert.flags b) true b.gY e0.lastOut
      else oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b false ⟨0, e0.lastOut.gCap, e0.lastOut.isTip, 0, 0⟩
        ⟨if d2XyOn cert.flags b then 12 else 1, b.gY, false, 0, 0⟩ b.L0 := by
    simpa only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] using hlaw0.2
  have hlaw1R : stepBlkOR cert b true S.a1 gNxt1 ch1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ =
      if 1 ≤ b.gX then portFanOL (d2XyOn cert.flags b) false b.gX e1.lastOut
      else oBetween (hasSecTag cert.flags) (d2XyOn cert.flags b) b true ⟨0, e1.lastOut.gCap, e1.lastOut.isTip, 0, 0⟩
        ⟨if d2XyOn cert.flags b then 11 else 1, b.gX, false, 0, 0⟩ b.L1 := by
    simpa only [Bool.not_true, ↓reduceIte] using hlaw1.2
  have hxyL : d2XyOn cert.flags b = true → 1 ≤ b.L0 ∧ 1 ≤ b.L1 := by intro h; unfold d2XyOn at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  let dflt : D2RimEntry := ⟨⟨0, 0, false, 0, 0⟩, .o5 0, .o5 0, fun _ => .o5 0⟩; let oL (k : ℕ) : D2OuterLabel := (allEntries.getD k dflt).oL; let oR (k : ℕ) : D2OuterLabel := (allEntries.getD k dflt).oR; let oIn (k : ℕ) (p : ℕ) : D2OuterLabel := (allEntries.getD k dflt).oIn p
  have hgetD (k : ℕ) (hk : k < P.size) :
      allEntries.getD k dflt = allEntries[k]'(hLen.symm ▸ hk) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hLen.symm ▸ hk)]
  have hTotRim : (∑ j ∈ Finset.range P.size, rimG j) = B0 := (rim_boundary_cycle_coords D hT hReg S hCore hPockets hBnd).2.1
  have hStep : ∀ k < P.size, oR k = oL ((k + 1) % P.size) := by
    intro k hk
    have hOR_k : oR k = (allEntries[k]'(hLen.symm ▸ hk)).oR := by dsimp [oR]; rw [hgetD k hk]
    have hOL_k : oL ((k + 1) % P.size) = (allEntries[(k + 1) % P.size]'(hLen.symm ▸ Nat.mod_lt _ hMpos)).oL := by dsimp [oL]; rw [hgetD _ (Nat.mod_lt _ hMpos)]
    rw [hOR_k, hOL_k]
    rcases hDecomp k hk with ⟨r, d, hd, rfl⟩ | ⟨r, d, hd, rfl⟩
    · rw [(hGet0 r d hd).2]
      by_cases hdNxt : d + 1 < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length
      · have hmod : (rimOff0 S hCore hPockets r.val + d + 1) % P.size =
            rimOff0 S hCore hPockets r.val + (d + 1) := by
          have hlt := (hGet0 r (d + 1) hdNxt).1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hmod]; rw [(hGet0 r (d + 1) hdNxt).2]; exact (hlaw0.1 r).1 d hdNxt
      · have hdLast : d = (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length - 1 := by omega
        have hoR : ((stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r)[d]'hd).oR =
            stepBlkOR cert b false S.a0 gNxt0 ch0 r := by
          have := (hlaw0.1 r).2.1; simp only [← hdLast] at this; exact this
        rw [hoR]
        have hlenR : (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).length =
            1 + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind := by
          rw [stepRimEntries_length]; unfold ch0 physCh0 physStepChoice
          cases (extractStepGeo0 S hCore hPockets r).kind <;> rfl
        have hEqOff : rimOff0 S hCore hPockets r.val + d + 1 = rimOff0 S hCore hPockets (r.val + 1) := by
          have hs := rimOff0_succ S hCore hPockets r; omega
        by_cases hrNxt : r.val + 1 < S.a0
        · let r' : Fin S.a0 := ⟨r.val + 1, hrNxt⟩
          have hd0 : 0 < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r').length := by rw [stepRimEntries_length]; omega
          have hlt' := (hGet0 r' 0 hd0).1
          have hmod : (rimOff0 S hCore hPockets r.val + d + 1) % P.size =
              rimOff0 S hCore hPockets r'.val + 0 := by
            rw [hEqOff, show r'.val = r.val + 1 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by simpa [r'] using hlt')]; exact (Nat.add_zero _).symm
          simp only [hmod]; rw [(hGet0 r' 0 hd0).2, stepRimEntries_get0]; unfold stepRimCoreEntry
          have hr'ne0 : ¬ (r'.val = 0) := by dsimp [r']; omega
          have hrPred : (⟨r'.val - 1, by omega⟩ : Fin S.a0) = r := Fin.ext (by simp [r'])
          simp [hr'ne0, hrPred]
        · have hrVal : r.val = S.a0 - 1 := by omega
          have hrEnd : r = ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ := Fin.ext hrVal
          let r10 : Fin S.a1 := ⟨0, by have := S.a1_ge_two; omega⟩
          have hd0 : 0 < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r10).length := by rw [stepRimEntries_length]; omega
          have hlt' := (hGet1 r10 0 hd0).1
          have hOffEq : rimOff0 S hCore hPockets (r.val + 1) =
              rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r10.val + 0 := by
            have ha0 : r.val + 1 = S.a0 := by have := S.a0_ge_two; omega
            rw [ha0, show r10.val = 0 from rfl, rimOff1_zero]; omega
          have hmod : (rimOff0 S hCore hPockets r.val + d + 1) % P.size =
              rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r10.val + 0 := by
            rw [hEqOff, hOffEq, Nat.mod_eq_of_lt hlt']
          simp only [hmod]; rw [(hGet1 r10 0 hd0).2, stepRimEntries_get0, hrEnd, hlaw0R]; unfold stepRimCoreEntry; simp only [show r10.val = 0 from rfl, ↓reduceDIte, ↓reduceIte]
          by_cases hgY : 1 ≤ b.gY
          · simp only [hgY, ↓reduceIte]
          · simp only [hgY, ↓reduceIte]
            have hgY0 : b.gY = 0 := by omega
            unfold stepBlkOL; simp only [show r10.val = 0 from rfl, ↓reduceDIte, ↓reduceIte, walkPrefixL_zero]
            cases ch1 r10 <;>
              exact oBetween_zero_portY_eq (hasSecTag cert.flags) (d2XyOn cert.flags b) b _ _ _ hgY0 hgY0 hxyL
    · rw [(hGet1 r d hd).2]
      by_cases hdNxt : d + 1 < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length
      · have hmod : (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d + 1) % P.size =
            rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + (d + 1) := by
          have hlt := (hGet1 r (d + 1) hdNxt).1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hmod]; rw [(hGet1 r (d + 1) hdNxt).2]; exact (hlaw1.1 r).1 d hdNxt
      · have hdLast : d = (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length - 1 := by omega
        have hoR : ((stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r)[d]'hd).oR =
            stepBlkOR cert b true S.a1 gNxt1 ch1 r := by
          have := (hlaw1.1 r).2.1; simp only [← hdLast] at this; exact this
        rw [hoR]
        have hlenR : (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).length =
            1 + blockEarDelta (extractStepGeo1 S hCore hPockets r).kind := by
          rw [stepRimEntries_length]; unfold ch1 physCh1 physStepChoice
          cases (extractStepGeo1 S hCore hPockets r).kind <;> rfl
        have hEqOff : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d + 1 =
            rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets (r.val + 1) := by
          have hs := rimOff1_succ S hCore hPockets r; omega
        by_cases hrNxt : r.val + 1 < S.a1
        · let r' : Fin S.a1 := ⟨r.val + 1, hrNxt⟩
          have hd0 : 0 < (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r').length := by rw [stepRimEntries_length]; omega
          have hlt' := (hGet1 r' 0 hd0).1
          have hmod : (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d + 1) % P.size =
              rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r'.val + 0 := by
            rw [hEqOff, show r'.val = r.val + 1 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by simpa [r'] using hlt')]; exact (Nat.add_zero _).symm
          simp only [hmod]; rw [(hGet1 r' 0 hd0).2, stepRimEntries_get0]; unfold stepRimCoreEntry
          have hr'ne0 : ¬ (r'.val = 0) := by dsimp [r']; omega
          have hrPred : (⟨r'.val - 1, by omega⟩ : Fin S.a1) = r := Fin.ext (by simp [r'])
          simp [hr'ne0, hrPred]
        · have hrVal : r.val = S.a1 - 1 := by omega
          have hrEnd : r = ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ := Fin.ext hrVal
          let r00 : Fin S.a0 := ⟨0, by have := S.a0_ge_two; omega⟩
          have hd0 : 0 < (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r00).length := by rw [stepRimEntries_length]; omega
          have hWrap : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets (r.val + 1) = P.size := by
            have ha1 : r.val + 1 = S.a1 := by have := S.a1_ge_two; omega
            rw [ha1]; exact hcyc.2.2.2.2.2.1
          have hmod : (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d + 1) % P.size =
              rimOff0 S hCore hPockets r00.val + 0 := by
            rw [hEqOff, hWrap, Nat.mod_self, show r00.val = 0 from rfl, rimOff0_zero]
          simp only [hmod]; rw [(hGet0 r00 0 hd0).2, stepRimEntries_get0, hrEnd, hlaw1R]; unfold stepRimCoreEntry; simp only [show r00.val = 0 from rfl, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          by_cases hgX : 1 ≤ b.gX
          · simp only [hgX, ↓reduceIte]
          · simp only [hgX, ↓reduceIte]
            have hgX0 : b.gX = 0 := by omega
            unfold stepBlkOL; simp only [show r00.val = 0 from rfl, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, walkPrefixL_zero]
            cases ch0 r00 <;>
              exact oBetween_zero_portX_eq (hasSecTag cert.flags) (d2XyOn cert.flags b) b _ _ _ hgX0 hgX0
  have hZero : ∀ k < P.size, rimG k = 0 → oL k = oR k := by
    intro k hk hgk0; rw [show oL k = (allEntries[k]'(hLen.symm ▸ hk)).oL by dsimp [oL]; rw [hgetD k hk]]
    rw [show oR k = (allEntries[k]'(hLen.symm ▸ hk)).oR by dsimp [oR]; rw [hgetD k hk]]
    have hsg0 : (allEntries[k]'(hLen.symm ▸ hk)).sig.g = 0 := (hSigG k hk).trans hgk0
    rcases hDecomp k hk with ⟨r, d, hd, rfl⟩ | ⟨r, d, hd, rfl⟩
    · have hg := (hGet0 r d hd).2; rw [hg] at hsg0 ⊢; exact (hlaw0.1 r).2.2 d hd hsg0
    · have hg := (hGet1 r d hd).2; rw [hg] at hsg0 ⊢; exact (hlaw1.1 r).2.2 d hd hsg0
  obtain ⟨outerLbl, hOL, hOR, hOIn⟩ := cyclic_outer_label_glue hMpos hB0Pos rimG oL oR oIn hTotRim hStep hZero
  refine ⟨hB0Pos, hLen, hSigG, hGet0, hGet1, outerLbl, ?_, ?_, ?_⟩
  · intro k hk; rw [hOL k hk]; dsimp [oL]; rw [hgetD k hk]
  · intro k hk; rw [hOR k hk]; dsimp [oR]; rw [hgetD k hk]
  · intro k hk t ht1 ht2; rw [hOIn k hk t ht1 ht2]; dsimp [oIn]; rw [hgetD k hk]

private theorem mod_add_inj_lt {B0 c g a b : ℕ} (hg : g < B0) (ha : a ≤ g) (hb : b ≤ g)
    (h : (c + a) % B0 = (c + b) % B0) : a = b := by
  have haux : ∀ x y, x ≤ y → x ≤ g → y ≤ g → (c + x) % B0 = (c + y) % B0 → x = y := by
    intro x y hxy hx hy hmod
    have h1 : (c + x + (y - x)) % B0 = (c + x) % B0 := by rw [show c + x + (y - x) = c + y by omega, hmod]
    have h2 : ((c + x) % B0 + (y - x) % B0) % B0 = (c + x) % B0 := by rw [← Nat.add_mod, h1]
    have hB0 : 0 < B0 := by omega
    have hlt1 : (c + x) % B0 < B0 := Nat.mod_lt _ hB0; have hlt2 : (y - x) % B0 < B0 := Nat.mod_lt _ hB0
    have hsub0 : (y - x) % B0 = 0 := by
      rcases lt_or_ge ((c + x) % B0 + (y - x) % B0) B0 with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h2; omega
    rw [Nat.mod_eq_of_lt (by omega)] at hsub0; omega
  rcases le_total a b with hle | hge
  · exact haux a b hle ha hb h
  · exact (haux b a hge hb ha h.symm).symm

/-- Unified single-step internal-edge (`Shell × Shell`) label lookup. -/
def stepIeLabel (n : ℕ) (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (sv1 sv2 : D2VertLabel) (ch : D2StepChoice)
    (uS vS tipA tipB u v : Fin n) : Option D2IeLabel :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let tieC6Ie := hasTieC6Ie cert.flags; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
  match ch with
  | .c2 =>
      if u = uS ∧ v = vS then some (c2IeKey secTag xyOn sjt sv1 sv2) else none
  | .c4 gT =>
      let svT := svOf secTag xyOn ⟨0, gT, true, sjt, 0⟩
      if u = uS ∧ v = vS then some (c4IeKey secTag xyOn 0 sjt sv1 sv2 svT)
      else if u = uS ∧ v = tipA then some (c4IeKey secTag xyOn 1 sjt sv1 sv2 svT)
      else if u = tipA ∧ v = vS then some (c4IeKey secTag xyOn 2 sjt sv1 sv2 svT)
      else none
  | .c6 diag gA gB =>
      let ptA : Nat := if secTag then 1 else 0; let ptB : Nat := if secTag then 2 else 0; let svA := svOf secTag xyOn ⟨0, gA, true, sjt, ptA⟩; let svB := svOf secTag xyOn ⟨0, gB, true, sjt, ptB⟩
      if u = uS ∧ v = vS then some (c6IeKey secTag xyOn tieC6Ie 0 sjt sv1 sv2 svA svB diag)
      else if u = uS ∧ v = tipA then some (c6IeKey secTag xyOn tieC6Ie 1 sjt sv1 sv2 svA svB diag)
      else if u = tipA ∧ v = tipB then some (c6IeKey secTag xyOn tieC6Ie 2 sjt sv1 sv2 svA svB diag)
      else if u = tipB ∧ v = vS then some (c6IeKey secTag xyOn tieC6Ie 3 sjt sv1 sv2 svA svB diag)
      else if (if diag then u = tipA ∧ v = vS else u = uS ∧ v = tipB) then some (c6IeKey secTag xyOn tieC6Ie 4 sjt sv1 sv2 svA svB diag)
      else none

private theorem stepIeLabel_cases {n : ℕ} (cert : D2BundleCert) (b : D2Bucket) (sj : Bool) (sv1 sv2 : D2VertLabel) (ch : D2StepChoice) (uS vS tipA tipB u v : Fin n) {lbl : D2IeLabel} (h : stepIeLabel n cert b sj sv1 sv2 ch uS vS tipA tipB u v = some lbl) : (u = uS ∧ v = vS) ∨ (∃ gT, ch = .c4 gT ∧ ((u = uS ∧ v = tipA) ∨ (u = tipA ∧ v = vS))) ∨ (∃ diag gA gB, ch = .c6 diag gA gB ∧
      ((u = uS ∧ v = tipA) ∨ (u = tipA ∧ v = tipB) ∨ (u = tipB ∧ v = vS) ∨
       (diag = true ∧ u = tipA ∧ v = vS) ∨ (diag = false ∧ u = uS ∧ v = tipB))) := by
  unfold stepIeLabel at h
  cases ch with
  | c2 =>
    dsimp only at h
    by_cases h1 : u = uS ∧ v = vS
    · exact Or.inl h1
    · simp only [h1, ↓reduceIte] at h; cases h
  | c4 gT =>
    dsimp only at h
    by_cases h1 : u = uS ∧ v = vS
    · exact Or.inl h1
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : u = uS ∧ v = tipA
      · exact Or.inr (Or.inl ⟨gT, rfl, Or.inl h2⟩)
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : u = tipA ∧ v = vS
        · exact Or.inr (Or.inl ⟨gT, rfl, Or.inr h3⟩)
        · simp only [h3, ↓reduceIte] at h; cases h
  | c6 diag gA gB =>
    dsimp only at h
    by_cases h1 : u = uS ∧ v = vS
    · exact Or.inl h1
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : u = uS ∧ v = tipA
      · exact Or.inr (Or.inr ⟨diag, gA, gB, rfl, Or.inl h2⟩)
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : u = tipA ∧ v = tipB
        · exact Or.inr (Or.inr ⟨diag, gA, gB, rfl, Or.inr (Or.inl h3)⟩)
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : u = tipB ∧ v = vS
          · exact Or.inr (Or.inr ⟨diag, gA, gB, rfl, Or.inr (Or.inr (Or.inl h4))⟩)
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : (if diag = true then u = tipA ∧ v = vS else u = uS ∧ v = tipB)
            · cases diag
              · exact Or.inr (Or.inr ⟨false, gA, gB, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by simpa using h5⟩)))⟩)
              · exact Or.inr (Or.inr ⟨true, gA, gB, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simpa using h5⟩)))⟩)
            · simp only [h5, ↓reduceIte] at h; cases h

private theorem d2_stepIe_disjoint (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (b : D2Bucket) (e0 e1 : D2EndState) :
    let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd; let sv0_1 (r : Fin S.a0) : D2VertLabel := svOf secTag xyOn (stepRimCoreEntry cert b false S.a0 gNxt0 ch0 e1 e0 r).sig
    let sv0_2 (r : Fin S.a0) : D2VertLabel := svOf secTag xyOn (if r.val + 1 == S.a0 then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
        else ⟨0, gNxt0 r, false, if secTag then 0 else 0, 0⟩)
    let sv1_1 (r : Fin S.a1) : D2VertLabel := svOf secTag xyOn (stepRimCoreEntry cert b true S.a1 gNxt1 ch1 e0 e1 r).sig
    let sv1_2 (r : Fin S.a1) : D2VertLabel := svOf secTag xyOn (if r.val + 1 == S.a1 then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
        else ⟨0, gNxt1 r, false, if secTag then 1 else 0, 0⟩)
    let ie0 (r : Fin S.a0) (u v : Fin D.m) : Option D2IeLabel :=
      let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
      stepIeLabel D.m cert b false (sv0_1 r) (sv0_2 r) (ch0 r) (S.core0 r.castSucc) (S.core0 r.succ) rim.tipA rim.tipB u v
    let ie1 (r : Fin S.a1) (u v : Fin D.m) : Option D2IeLabel :=
      let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
      stepIeLabel D.m cert b true (sv1_1 r) (sv1_2 r) (ch1 r) (S.core1 r.castSucc) (S.core1 r.succ) rim.tipA rim.tipB u v
    (∀ (r : Fin S.a0) (u v : Fin D.m) (lbl : D2IeLabel), ie0 r u v = some lbl → u ∈ ShellSites D ∧ v ∈ ShellSites D) ∧
    (∀ (r : Fin S.a1) (u v : Fin D.m) (lbl : D2IeLabel), ie1 r u v = some lbl → u ∈ ShellSites D ∧ v ∈ ShellSites D) ∧
    (∀ (r1 r2 : Fin S.a0) (u v : Fin D.m) l1 l2, ie0 r1 u v = some l1 → ie0 r2 u v = some l2 → r1 = r2) ∧
    (∀ (r1 r2 : Fin S.a1) (u v : Fin D.m) l1 l2, ie1 r1 u v = some l1 → ie1 r2 u v = some l2 → r1 = r2) ∧
    (∀ (r0 : Fin S.a0) (r1 : Fin S.a1) (u v : Fin D.m) l0 l1, ie0 r0 u v = some l0 → (ie1 r1 u v = some l1 ∨ ie1 r1 v u = some l1) → False) ∧
    (∀ (r1 r2 : Fin S.a0) (u v : Fin D.m) l1 l2, ie0 r1 u v = some l1 → ie0 r2 v u = some l2 → False) ∧
    (∀ (r1 r2 : Fin S.a1) (u v : Fin D.m) l1 l2, ie1 r1 u v = some l1 → ie1 r2 v u = some l2 → False) := by
  intro secTag xyOn gNxt0 ch0 gNxt1 ch1 sv0_1 sv0_2 sv1_1 sv1_2 ie0 ie1; have hPart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have hIe0Class : ∀ (r : Fin S.a0) (u v : Fin D.m) (lbl : D2IeLabel), ie0 r u v = some lbl → u ∈ ShellSites D ∧ v ∈ ShellSites D ∧ ((u = S.core0 r.castSucc ∧ v = S.core0 r.succ) ∨ (u ∈ (extractStepGeo0 S hCore hPockets r).pocketSites ∨
        v ∈ (extractStepGeo0 S hCore hPockets r).pocketSites)) := by
    intro r u v lbl h; have hc := stepIeLabel_cases cert b false (sv0_1 r) (sv0_2 r) (ch0 r) _ _ _ _ u v h; have hUsh : S.core0 r.castSucc ∈ ShellSites D := S.core0_shell _; have hVsh : S.core0 r.succ ∈ ShellSites D := S.core0_shell _
    have hPsub : (extractStepGeo0 S hCore hPockets r).pocketSites ⊆ ShellSites D := fun z hz => by
      have hzP : z ∈ pureShellSites D := by rw [← hPart.2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩)
      rw [S.shellSites_eq_union.1]; exact Finset.mem_union_right _ hzP
    rcases hc with ⟨rfl, rfl⟩ | ⟨gT, hch, h4⟩ | ⟨diag, gA, gB, hch, h6⟩
    · exact ⟨hUsh, hVsh, Or.inl ⟨rfl, rfl⟩⟩
    · have hk : (extractStepGeo0 S hCore hPockets r).kind = .c4 := by
        unfold ch0 physCh0 physStepChoice at hch
        cases hk0 : (extractStepGeo0 S hCore hPockets r).kind <;> rw [hk0] at hch <;> cases hch
      have htip : (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA ∈
          (extractStepGeo0 S hCore hPockets r).pocketSites := by
        rw [((extractStepGeo0 S hCore hPockets r).c4_spec hk).2.1, (extractStepRimData0 D hT S hCore hPockets hBnd r).c4_rim hk |>.1]; simp
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hUsh, hPsub htip, Or.inr (Or.inr htip)⟩
      · exact ⟨hPsub htip, hVsh, Or.inr (Or.inl htip)⟩
    · have hk : (extractStepGeo0 S hCore hPockets r).kind = .c6 diag := by
        unfold ch0 physCh0 physStepChoice at hch
        cases hk0 : (extractStepGeo0 S hCore hPockets r).kind <;> rw [hk0] at hch <;> cases hch
        rfl
      have hps := ((extractStepRimData0 D hT S hCore hPockets hBnd r).c6_rim diag hk).2.2.2.1
      have hA : (extractStepRimData0 D hT S hCore hPockets hBnd r).tipA ∈
          (extractStepGeo0 S hCore hPockets r).pocketSites := by rw [hps]; simp
      have hB' : (extractStepRimData0 D hT S hCore hPockets hBnd r).tipB ∈
          (extractStepGeo0 S hCore hPockets r).pocketSites := by rw [hps]; simp
      rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact ⟨hUsh, hPsub hA, Or.inr (Or.inr hA)⟩
      · exact ⟨hPsub hA, hPsub hB', Or.inr (Or.inl hA)⟩
      · exact ⟨hPsub hB', hVsh, Or.inr (Or.inl hB')⟩
      · exact ⟨hPsub hA, hVsh, Or.inr (Or.inl hA)⟩
      · exact ⟨hUsh, hPsub hB', Or.inr (Or.inr hB')⟩
  have hIe1Class : ∀ (r : Fin S.a1) (u v : Fin D.m) (lbl : D2IeLabel), ie1 r u v = some lbl → u ∈ ShellSites D ∧ v ∈ ShellSites D ∧ ((u = S.core1 r.castSucc ∧ v = S.core1 r.succ) ∨ (u ∈ (extractStepGeo1 S hCore hPockets r).pocketSites ∨
        v ∈ (extractStepGeo1 S hCore hPockets r).pocketSites)) := by
    intro r u v lbl h; have hc := stepIeLabel_cases cert b true (sv1_1 r) (sv1_2 r) (ch1 r) _ _ _ _ u v h; have hUsh : S.core1 r.castSucc ∈ ShellSites D := S.core1_shell _; have hVsh : S.core1 r.succ ∈ ShellSites D := S.core1_shell _
    have hPsub : (extractStepGeo1 S hCore hPockets r).pocketSites ⊆ ShellSites D := fun z hz => by
      have hzP : z ∈ pureShellSites D := by rw [← hPart.2.2.2.1]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩)
      rw [S.shellSites_eq_union.1]; exact Finset.mem_union_right _ hzP
    rcases hc with ⟨rfl, rfl⟩ | ⟨gT, hch, h4⟩ | ⟨diag, gA, gB, hch, h6⟩
    · exact ⟨hUsh, hVsh, Or.inl ⟨rfl, rfl⟩⟩
    · have hk : (extractStepGeo1 S hCore hPockets r).kind = .c4 := by
        unfold ch1 physCh1 physStepChoice at hch
        cases hk1 : (extractStepGeo1 S hCore hPockets r).kind <;> rw [hk1] at hch <;> cases hch
      have htip : (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA ∈
          (extractStepGeo1 S hCore hPockets r).pocketSites := by
        rw [((extractStepGeo1 S hCore hPockets r).c4_spec hk).2.1, (extractStepRimData1 D hT S hCore hPockets hBnd r).c4_rim hk |>.1]; simp
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hUsh, hPsub htip, Or.inr (Or.inr htip)⟩
      · exact ⟨hPsub htip, hVsh, Or.inr (Or.inl htip)⟩
    · have hk : (extractStepGeo1 S hCore hPockets r).kind = .c6 diag := by
        unfold ch1 physCh1 physStepChoice at hch
        cases hk1 : (extractStepGeo1 S hCore hPockets r).kind <;> rw [hk1] at hch <;> cases hch
        rfl
      have hps := ((extractStepRimData1 D hT S hCore hPockets hBnd r).c6_rim diag hk).2.2.2.1
      have hA : (extractStepRimData1 D hT S hCore hPockets hBnd r).tipA ∈
          (extractStepGeo1 S hCore hPockets r).pocketSites := by rw [hps]; simp
      have hB' : (extractStepRimData1 D hT S hCore hPockets hBnd r).tipB ∈
          (extractStepGeo1 S hCore hPockets r).pocketSites := by rw [hps]; simp
      rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact ⟨hUsh, hPsub hA, Or.inr (Or.inr hA)⟩
      · exact ⟨hPsub hA, hPsub hB', Or.inr (Or.inl hA)⟩
      · exact ⟨hPsub hB', hVsh, Or.inr (Or.inl hB')⟩
      · exact ⟨hPsub hA, hVsh, Or.inr (Or.inl hA)⟩
      · exact ⟨hUsh, hPsub hB', Or.inr (Or.inr hB')⟩
  have hCore0DS : ∀ i : Fin (S.a0 + 1), S.core0 i ∈ deepShellSites D := fun i => by
    rw [S.deepShellSites_eq_union]
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0, S.core0_start]; simp
    · by_cases hEnd : i.val = S.a0
      · rw [show i = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext hEnd, S.core0_end]; simp
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, rfl⟩))
  have hCore1DS : ∀ i : Fin (S.a1 + 1), S.core1 i ∈ deepShellSites D := fun i => by
    rw [S.deepShellSites_eq_union]
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0, S.core1_start]; simp
    · by_cases hEnd : i.val = S.a1
      · rw [show i = ⟨S.a1, Nat.lt_succ_self S.a1⟩ from Fin.ext hEnd, S.core1_end]; simp
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, rfl⟩)
  have hP0NotDS : ∀ r z, z ∈ (extractStepGeo0 S hCore hPockets r).pocketSites → z ∉ deepShellSites D := fun r z hz hds => Finset.disjoint_left.mp S.shellSites_eq_union.2 hds (by rw [← hPart.2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩))
  have hP1NotDS : ∀ r z, z ∈ (extractStepGeo1 S hCore hPockets r).pocketSites → z ∉ deepShellSites D := fun r z hz hds => Finset.disjoint_left.mp S.shellSites_eq_union.2 hds (by rw [← hPart.2.2.2.1]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩))
  have hCore0HasIC0 : ∀ r : Fin S.a0, S.core0 r.castSucc ∈ S.internalCore0 ∨ S.core0 r.succ ∈ S.internalCore0 := by
    intro r
    by_cases hr0 : r.val = 0
    · right
      exact Finset.mem_image.mpr ⟨r.succ, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp, by have := S.a0_ge_two; simp; omega⟩, rfl⟩
    · left
      exact Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega, by simp⟩, rfl⟩
  have hCore1NotIC0 : ∀ i : Fin (S.a1 + 1), S.core1 i ∉ S.internalCore0 := by
    intro i hi
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0, S.core1_start] at hi; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hi; have hlt := (Finset.mem_filter.mp hj).2; have h1 := S.core0_inj (hEq.trans S.core0_end.symm); have hval := congrArg Fin.val h1; simp at hval; omega
    · by_cases hEnd : i.val = S.a1
      · rw [show i = ⟨S.a1, Nat.lt_succ_self S.a1⟩ from Fin.ext hEnd, S.core1_end] at hi; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hi; have hlt := (Finset.mem_filter.mp hj).2; have h1 := S.core0_inj (hEq.trans S.core0_start.symm)
        have hval : j.val = 0 := by simpa using congrArg Fin.val h1
        omega
      · exact Finset.disjoint_left.mp S.internalCore0_disjoint_internalCore1 hi (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega, by have := i.isLt; omega⟩, rfl⟩)
  refine ⟨fun r u v l h => ⟨(hIe0Class r u v l h).1, (hIe0Class r u v l h).2.1⟩, fun r u v l h => ⟨(hIe1Class r u v l h).1, (hIe1Class r u v l h).2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 u v l1 l2 h1 h2
    rcases (hIe0Class r1 u v l1 h1).2.2 with ⟨rfl, rfl⟩ | hP1
    · rcases (hIe0Class r2 _ _ l2 h2).2.2 with ⟨hu, _⟩ | hP2
      · exact Fin.ext (by have := congrArg Fin.val (S.core0_inj hu); simpa using this)
      · rcases hP2 with h | h <;> exact (hP0NotDS r2 _ h (hCore0DS _)).elim
    · rcases (hIe0Class r2 u v l2 h2).2.2 with ⟨rfl, rfl⟩ | hP2
      · rcases hP1 with h | h <;> exact (hP0NotDS r1 _ h (hCore0DS _)).elim
      · by_contra hne
        have hdisj := hPart.1 (Finset.mem_univ r1) (Finset.mem_univ r2) hne
        have hOne (z) (hz1 : z ∈ (extractStepGeo0 S hCore hPockets r1).pocketSites)
            (hz2 : z ∈ (extractStepGeo0 S hCore hPockets r2).pocketSites) : False :=
          Finset.disjoint_left.mp hdisj hz1 hz2
        rcases hP1 with hu1 | hv1 <;> rcases hP2 with hu2 | hv2
        · exact hOne u hu1 hu2
        · have hc2 := stepIeLabel_cases cert b false (sv0_1 r2) (sv0_2 r2) (ch0 r2) _ _ _ _ u v h2
          rcases hc2 with ⟨rfl, _⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
          · exact hP0NotDS r1 _ hu1 (hCore0DS _)
          · exact hP0NotDS r1 _ hu1 (hCore0DS _)
          · exact hP0NotDS r2 _ hv2 (hCore0DS _)
          · exact hP0NotDS r1 _ hu1 (hCore0DS _)
          · have hk2 : (extractStepGeo0 S hCore hPockets r2).kind = .c6 diag := by
              unfold ch0 physCh0 physStepChoice at hch
              cases hk' : (extractStepGeo0 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
            have hA2 : (extractStepRimData0 D hT S hCore hPockets hBnd r2).tipA ∈
                (extractStepGeo0 S hCore hPockets r2).pocketSites := by
              rw [((extractStepRimData0 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp
            exact hOne u hu1 (hA ▸ hA2)
          · exact hP0NotDS r2 _ hv2 (hCore0DS _)
          · exact hP0NotDS r2 _ hv2 (hCore0DS _)
          · exact hP0NotDS r1 _ hu1 (hCore0DS _)
        · have hc1 := stepIeLabel_cases cert b false (sv0_1 r1) (sv0_2 r1) (ch0 r1) _ _ _ _ u v h1
          rcases hc1 with ⟨_, rfl⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
          · exact hP0NotDS r1 _ hv1 (hCore0DS _)
          · exact hP0NotDS r2 _ hu2 (hCore0DS _)
          · exact hP0NotDS r1 _ hv1 (hCore0DS _)
          · exact hP0NotDS r2 _ hu2 (hCore0DS _)
          · have hk1 : (extractStepGeo0 S hCore hPockets r1).kind = .c6 diag := by
              unfold ch0 physCh0 physStepChoice at hch
              cases hk' : (extractStepGeo0 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
            have hA1 : (extractStepRimData0 D hT S hCore hPockets hBnd r1).tipA ∈
                (extractStepGeo0 S hCore hPockets r1).pocketSites := by
              rw [((extractStepRimData0 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp
            exact hOne u (hA ▸ hA1) hu2
          · exact hP0NotDS r1 _ hv1 (hCore0DS _)
          · exact hP0NotDS r1 _ hv1 (hCore0DS _)
          · exact hP0NotDS r2 _ hu2 (hCore0DS _)
        · exact hOne v hv1 hv2
  · intro r1 r2 u v l1 l2 h1 h2
    rcases (hIe1Class r1 u v l1 h1).2.2 with ⟨rfl, rfl⟩ | hP1
    · rcases (hIe1Class r2 _ _ l2 h2).2.2 with ⟨hu, _⟩ | hP2
      · exact Fin.ext (by have := congrArg Fin.val (S.core1_inj hu); simpa using this)
      · rcases hP2 with h | h <;> exact (hP1NotDS r2 _ h (hCore1DS _)).elim
    · rcases (hIe1Class r2 u v l2 h2).2.2 with ⟨rfl, rfl⟩ | hP2
      · rcases hP1 with h | h <;> exact (hP1NotDS r1 _ h (hCore1DS _)).elim
      · by_contra hne
        have hdisj := hPart.2.1 (Finset.mem_univ r1) (Finset.mem_univ r2) hne
        have hOne (z) (hz1 : z ∈ (extractStepGeo1 S hCore hPockets r1).pocketSites)
            (hz2 : z ∈ (extractStepGeo1 S hCore hPockets r2).pocketSites) : False :=
          Finset.disjoint_left.mp hdisj hz1 hz2
        rcases hP1 with hu1 | hv1 <;> rcases hP2 with hu2 | hv2
        · exact hOne u hu1 hu2
        · have hc2 := stepIeLabel_cases cert b true (sv1_1 r2) (sv1_2 r2) (ch1 r2) _ _ _ _ u v h2
          rcases hc2 with ⟨rfl, _⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
          · exact hP1NotDS r1 _ hu1 (hCore1DS _)
          · exact hP1NotDS r1 _ hu1 (hCore1DS _)
          · exact hP1NotDS r2 _ hv2 (hCore1DS _)
          · exact hP1NotDS r1 _ hu1 (hCore1DS _)
          · have hk2 : (extractStepGeo1 S hCore hPockets r2).kind = .c6 diag := by
              unfold ch1 physCh1 physStepChoice at hch
              cases hk' : (extractStepGeo1 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
            have hA2 : (extractStepRimData1 D hT S hCore hPockets hBnd r2).tipA ∈
                (extractStepGeo1 S hCore hPockets r2).pocketSites := by
              rw [((extractStepRimData1 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp
            exact hOne u hu1 (hA ▸ hA2)
          · exact hP1NotDS r2 _ hv2 (hCore1DS _)
          · exact hP1NotDS r2 _ hv2 (hCore1DS _)
          · exact hP1NotDS r1 _ hu1 (hCore1DS _)
        · have hc1 := stepIeLabel_cases cert b true (sv1_1 r1) (sv1_2 r1) (ch1 r1) _ _ _ _ u v h1
          rcases hc1 with ⟨_, rfl⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
          · exact hP1NotDS r1 _ hv1 (hCore1DS _)
          · exact hP1NotDS r2 _ hu2 (hCore1DS _)
          · exact hP1NotDS r1 _ hv1 (hCore1DS _)
          · exact hP1NotDS r2 _ hu2 (hCore1DS _)
          · have hk1 : (extractStepGeo1 S hCore hPockets r1).kind = .c6 diag := by
              unfold ch1 physCh1 physStepChoice at hch
              cases hk' : (extractStepGeo1 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
            have hA1 : (extractStepRimData1 D hT S hCore hPockets hBnd r1).tipA ∈
                (extractStepGeo1 S hCore hPockets r1).pocketSites := by
              rw [((extractStepRimData1 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp
            exact hOne u (hA ▸ hA1) hu2
          · exact hP1NotDS r1 _ hv1 (hCore1DS _)
          · exact hP1NotDS r1 _ hv1 (hCore1DS _)
          · exact hP1NotDS r2 _ hu2 (hCore1DS _)
        · exact hOne v hv1 hv2
  · intro r0 r1 u v l0 l1 h0 h1or
    have hP01 : ∀ z, z ∈ (extractStepGeo0 S hCore hPockets r0).pocketSites →
        z ∈ (extractStepGeo1 S hCore hPockets r1).pocketSites → False := fun z hz0 hz1 =>
      Finset.disjoint_left.mp hPart.2.2.1 (Finset.mem_biUnion.mpr ⟨r0, Finset.mem_univ _, hz0⟩) (Finset.mem_biUnion.mpr ⟨r1, Finset.mem_univ _, hz1⟩)
    have hC01 (x y : Fin D.m) (h1 : ie1 r1 x y = some l1)
        (hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) : False := by
      rcases (hIe0Class r0 u v l0 h0).2.2 with ⟨rfl, rfl⟩ | hP0
      · rcases (hIe1Class r1 x y l1 h1).2.2 with ⟨hx, hy⟩ | hP1
        · rcases hCore0HasIC0 r0 with hic | hic
          · rcases hpair with ⟨hxu, _⟩ | ⟨_, hyv⟩
            · exact hCore1NotIC0 _ (hx ▸ hxu ▸ hic)
            · exact hCore1NotIC0 _ (hy ▸ hyv ▸ hic)
          · rcases hpair with ⟨_, hyv⟩ | ⟨hxu, _⟩
            · exact hCore1NotIC0 _ (hy ▸ hyv ▸ hic)
            · exact hCore1NotIC0 _ (hx ▸ hxu ▸ hic)
        · rcases hP1 with h | h <;> rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hP1NotDS r1 _ h (hCore0DS _)
      · rcases (hIe1Class r1 x y l1 h1).2.2 with ⟨rfl, rfl⟩ | hP1
        · rcases hP0 with h | h <;> rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hP0NotDS r0 _ h (hCore1DS _)
        · rcases hP0 with hu0 | hv0 <;> rcases hP1 with hx1 | hy1 <;>
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hP01 _ hu0 hx1
          · have hc0 := stepIeLabel_cases cert b false (sv0_1 r0) (sv0_2 r0) (ch0 r0) _ _ _ _ _ _ h0
            rcases hc0 with ⟨rfl, _⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨_, hB'⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
            · exact hP1NotDS r1 _ hx1 (hCore0DS _)
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
            · have hk0 : (extractStepGeo0 S hCore hPockets r0).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r0).kind <;> rw [hk'] at hch <;> cases hch; rfl
              have hB0 : (extractStepRimData0 D hT S hCore hPockets hBnd r0).tipB ∈
                  (extractStepGeo0 S hCore hPockets r0).pocketSites := by
                rw [((extractStepRimData0 D hT S hCore hPockets hBnd r0).c6_rim diag hk0).2.2.2.1]; simp
              exact hP01 _ (hB' ▸ hB0) hx1
            · exact hP1NotDS r1 _ hx1 (hCore0DS _)
            · exact hP1NotDS r1 _ hx1 (hCore0DS _)
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
          · have hc0 := stepIeLabel_cases cert b false (sv0_1 r0) (sv0_2 r0) (ch0 r0) _ _ _ _ _ _ h0
            rcases hc0 with ⟨rfl, _⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨_, hB'⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
            · exact hP1NotDS r1 _ hy1 (hCore0DS _)
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
            · have hk0 : (extractStepGeo0 S hCore hPockets r0).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r0).kind <;> rw [hk'] at hch <;> cases hch; rfl
              have hB0 : (extractStepRimData0 D hT S hCore hPockets hBnd r0).tipB ∈
                  (extractStepGeo0 S hCore hPockets r0).pocketSites := by
                rw [((extractStepRimData0 D hT S hCore hPockets hBnd r0).c6_rim diag hk0).2.2.2.1]; simp
              exact hP01 _ (hB' ▸ hB0) hy1
            · exact hP1NotDS r1 _ hy1 (hCore0DS _)
            · exact hP1NotDS r1 _ hy1 (hCore0DS _)
            · exact hP0NotDS r0 _ hu0 (hCore0DS _)
          · exact hP01 _ hu0 hy1
          · have hc0 := stepIeLabel_cases cert b false (sv0_1 r0) (sv0_2 r0) (ch0 r0) _ _ _ _ _ _ h0
            rcases hc0 with ⟨_, rfl⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP1NotDS r1 _ hx1 (hCore0DS _)
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP1NotDS r1 _ hx1 (hCore0DS _)
            · have hk0 : (extractStepGeo0 S hCore hPockets r0).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r0).kind <;> rw [hk'] at hch <;> cases hch; rfl
              have hA0 : (extractStepRimData0 D hT S hCore hPockets hBnd r0).tipA ∈
                  (extractStepGeo0 S hCore hPockets r0).pocketSites := by
                rw [((extractStepRimData0 D hT S hCore hPockets hBnd r0).c6_rim diag hk0).2.2.2.1]; simp
              exact hP01 _ (hA ▸ hA0) hx1
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP1NotDS r1 _ hx1 (hCore0DS _)
          · exact hP01 _ hv0 hx1
          · exact hP01 _ hv0 hy1
          · have hc0 := stepIeLabel_cases cert b false (sv0_1 r0) (sv0_2 r0) (ch0 r0) _ _ _ _ _ _ h0
            rcases hc0 with ⟨_, rfl⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩⟩
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP1NotDS r1 _ hy1 (hCore0DS _)
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP1NotDS r1 _ hy1 (hCore0DS _)
            · have hk0 : (extractStepGeo0 S hCore hPockets r0).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r0).kind <;> rw [hk'] at hch <;> cases hch; rfl
              have hA0 : (extractStepRimData0 D hT S hCore hPockets hBnd r0).tipA ∈
                  (extractStepGeo0 S hCore hPockets r0).pocketSites := by
                rw [((extractStepRimData0 D hT S hCore hPockets hBnd r0).c6_rim diag hk0).2.2.2.1]; simp
              exact hP01 _ (hA ▸ hA0) hy1
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP0NotDS r0 _ hv0 (hCore0DS _)
            · exact hP1NotDS r1 _ hy1 (hCore0DS _)
    rcases h1or with h1 | h1
    · exact hC01 u v h1 (Or.inl ⟨rfl, rfl⟩)
    · exact hC01 v u h1 (Or.inr ⟨rfl, rfl⟩)
  · intro r1 r2 u v l1 l2 h1 h2
    have hSame : r1 = r2 → False := by
      rintro rfl
      have hneUV : S.core0 r1.castSucc ≠ S.core0 r1.succ :=
        S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have hc1 := stepIeLabel_cases cert b false (sv0_1 r1) (sv0_2 r1) (ch0 r1) _ _ _ _ u v h1; have hc2 := stepIeLabel_cases cert b false (sv0_1 r1) (sv0_2 r1) (ch0 r1) _ _ _ _ v u h2
      rcases hc1 with ⟨rfl, rfl⟩ | ⟨gT, hch, h4⟩ | ⟨diag, gA, gB, hch, h6⟩
      · rcases hc2 with ⟨h, _⟩ | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩⟩
        · exact hneUV h.symm
        all_goals
          have := (hIe0Class r1 _ _ l2 h2).2.2
          rcases this with ⟨h', _⟩ | hp
          · exact hneUV h'.symm
          · rcases hp with hp' | hp' <;> exact hP0NotDS r1 _ hp' (hCore0DS _)
      · have hk : (extractStepGeo0 S hCore hPockets r1).kind = .c4 := by
          unfold ch0 physCh0 physStepChoice at hch
          cases hk0 : (extractStepGeo0 S hCore hPockets r1).kind <;> rw [hk0] at hch <;> cases hch
        have htip : (extractStepRimData0 D hT S hCore hPockets hBnd r1).tipA ∈
            (extractStepGeo0 S hCore hPockets r1).pocketSites := by
          rw [((extractStepGeo0 S hCore hPockets r1).c4_spec hk).2.1, (extractStepRimData0 D hT S hCore hPockets hBnd r1).c4_rim hk |>.1]; simp
        rcases hc2 with ⟨hu, hv⟩ | ⟨_, _, ⟨hv, hu⟩ | ⟨hv, hu⟩⟩ | ⟨_, _, _, hch', _⟩
        · rcases h4 with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hP0NotDS r1 _ htip (by rw [hu]; exact hCore0DS _)
          · exact hP0NotDS r1 _ htip (by rw [hv]; exact hCore0DS _)
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hP0NotDS r1 _ htip (by rw [hv]; exact hCore0DS _)
          · exact hneUV hv.symm
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hneUV hu
          · exact hP0NotDS r1 _ htip (by rw [hu]; exact hCore0DS _)
        · rw [hch] at hch'; cases hch'
      · have hk : (extractStepGeo0 S hCore hPockets r1).kind = .c6 diag := by
          unfold ch0 physCh0 physStepChoice at hch
          cases hk0 : (extractStepGeo0 S hCore hPockets r1).kind <;> rw [hk0] at hch <;> cases hch
          rfl
        have hr6 := (extractStepRimData0 D hT S hCore hPockets hBnd r1).c6_rim diag hk
        have hneAB : (extractStepRimData0 D hT S hCore hPockets hBnd r1).tipA ≠
            (extractStepRimData0 D hT S hCore hPockets hBnd r1).tipB := hr6.2.2.1
        have hA : (extractStepRimData0 D hT S hCore hPockets hBnd r1).tipA ∈
            (extractStepGeo0 S hCore hPockets r1).pocketSites := by rw [hr6.2.2.2.1]; simp
        have hB' : (extractStepRimData0 D hT S hCore hPockets hBnd r1).tipB ∈
            (extractStepGeo0 S hCore hPockets r1).pocketSites := by rw [hr6.2.2.2.1]; simp
        rcases hc2 with ⟨hv, hu⟩ | ⟨_, hch', _⟩ | ⟨_, _, _, _, h6'⟩
        · rcases h6 with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩
          · exact hP0NotDS r1 _ hA (by rw [hv]; exact hCore0DS _)
          · exact hP0NotDS r1 _ hA (by rw [hu]; exact hCore0DS _)
          · exact hP0NotDS r1 _ hB' (by rw [hu]; exact hCore0DS _)
          · exact hP0NotDS r1 _ hA (by rw [hu]; exact hCore0DS _)
          · exact hP0NotDS r1 _ hB' (by rw [hv]; exact hCore0DS _)
        · rw [hch] at hch'; cases hch'
        · rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
          rcases h6' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩
          all_goals first
            | exact hneUV h1'.symm | exact hneUV h2'
            | exact hneAB h1'.symm | exact hneAB h2'
            | (exact hP0NotDS r1 _ hA (by rw [h1']; exact hCore0DS _))
            | (exact hP0NotDS r1 _ hA (by rw [← h1']; exact hCore0DS _))
            | (exact hP0NotDS r1 _ hA (by rw [h2']; exact hCore0DS _))
            | (exact hP0NotDS r1 _ hA (by rw [← h2']; exact hCore0DS _))
            | (exact hP0NotDS r1 _ hB' (by rw [h1']; exact hCore0DS _))
            | (exact hP0NotDS r1 _ hB' (by rw [← h1']; exact hCore0DS _))
            | (exact hP0NotDS r1 _ hB' (by rw [← h2']; exact hCore0DS _))
    by_cases heq : r1 = r2
    · exact hSame heq
    · rcases (hIe0Class r1 u v l1 h1).2.2 with ⟨rfl, rfl⟩ | hP1
      · rcases (hIe0Class r2 _ _ l2 h2).2.2 with ⟨hv, hu⟩ | hP2
        · have h1' := congrArg Fin.val (S.core0_inj hv); have h2' := congrArg Fin.val (S.core0_inj hu)
          simp at h1' h2'; omega
        · rcases hP2 with h | h <;> exact hP0NotDS r2 _ h (hCore0DS _)
      · rcases (hIe0Class r2 v u l2 h2).2.2 with ⟨rfl, rfl⟩ | hP2
        · rcases hP1 with h | h <;> exact hP0NotDS r1 _ h (hCore0DS _)
        · have hdisj := hPart.1 (Finset.mem_univ r1) (Finset.mem_univ r2) heq
          have hOne (z) (hz1 : z ∈ (extractStepGeo0 S hCore hPockets r1).pocketSites)
              (hz2 : z ∈ (extractStepGeo0 S hCore hPockets r2).pocketSites) : False :=
            Finset.disjoint_left.mp hdisj hz1 hz2
          rcases hP1 with hu1 | hv1 <;> rcases hP2 with hv2 | hu2
          · have hc2 := stepIeLabel_cases cert b false (sv0_1 r2) (sv0_2 r2) (ch0 r2) _ _ _ _ v u h2
            rcases hc2 with ⟨_, rfl⟩ | ⟨_, hch, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨_, rfl⟩ | ⟨_, hB'⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
            · exact hP0NotDS r1 _ hu1 (hCore0DS _)
            · have hk2 : (extractStepGeo0 S hCore hPockets r2).kind = .c4 := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch
              exact hOne _ hu1 (by rw [((extractStepGeo0 S hCore hPockets r2).c4_spec hk2).2.1, ((extractStepRimData0 D hT S hCore hPockets hBnd r2).c4_rim hk2).1]; simp)
            · exact hP0NotDS r1 _ hu1 (hCore0DS _)
            · have hk2 : (extractStepGeo0 S hCore hPockets r2).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ hu1 (by rw [((extractStepRimData0 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp)
            · have hk2 : (extractStepGeo0 S hCore hPockets r2).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ hu1 (hB' ▸ by rw [((extractStepRimData0 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp)
            · exact hP0NotDS r1 _ hu1 (hCore0DS _)
            · exact hP0NotDS r1 _ hu1 (hCore0DS _)
            · have hk2 : (extractStepGeo0 S hCore hPockets r2).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ hu1 (by rw [((extractStepRimData0 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp)
          · exact hOne u hu1 hu2
          · exact hOne v hv1 hv2
          · have hc1 := stepIeLabel_cases cert b false (sv0_1 r1) (sv0_2 r1) (ch0 r1) _ _ _ _ u v h1
            rcases hc1 with ⟨rfl, _⟩ | ⟨_, hch, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩
            · exact hP0NotDS r2 _ hu2 (hCore0DS _)
            · exact hP0NotDS r2 _ hu2 (hCore0DS _)
            · have hk1 : (extractStepGeo0 S hCore hPockets r1).kind = .c4 := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch
              exact hOne _ (by rw [((extractStepGeo0 S hCore hPockets r1).c4_spec hk1).2.1, ((extractStepRimData0 D hT S hCore hPockets hBnd r1).c4_rim hk1).1]; simp) hu2
            · exact hP0NotDS r2 _ hu2 (hCore0DS _)
            · have hk1 : (extractStepGeo0 S hCore hPockets r1).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ (hA ▸ by rw [((extractStepRimData0 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp) hu2
            · have hk1 : (extractStepGeo0 S hCore hPockets r1).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ (by rw [((extractStepRimData0 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp) hu2
            · have hk1 : (extractStepGeo0 S hCore hPockets r1).kind = .c6 diag := by
                unfold ch0 physCh0 physStepChoice at hch
                cases hk' : (extractStepGeo0 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ (by rw [((extractStepRimData0 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp) hu2
            · exact hP0NotDS r2 _ hu2 (hCore0DS _)
  · intro r1 r2 u v l1 l2 h1 h2
    have hSame : r1 = r2 → False := by
      rintro rfl
      have hneUV : S.core1 r1.castSucc ≠ S.core1 r1.succ :=
        S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have hc1 := stepIeLabel_cases cert b true (sv1_1 r1) (sv1_2 r1) (ch1 r1) _ _ _ _ u v h1; have hc2 := stepIeLabel_cases cert b true (sv1_1 r1) (sv1_2 r1) (ch1 r1) _ _ _ _ v u h2
      rcases hc1 with ⟨rfl, rfl⟩ | ⟨gT, hch, h4⟩ | ⟨diag, gA, gB, hch, h6⟩
      · rcases hc2 with ⟨h, _⟩ | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩⟩
        · exact hneUV h.symm
        all_goals
          have := (hIe1Class r1 _ _ l2 h2).2.2
          rcases this with ⟨h', _⟩ | hp
          · exact hneUV h'.symm
          · rcases hp with hp' | hp' <;> exact hP1NotDS r1 _ hp' (hCore1DS _)
      · have hk : (extractStepGeo1 S hCore hPockets r1).kind = .c4 := by
          unfold ch1 physCh1 physStepChoice at hch
          cases hk1 : (extractStepGeo1 S hCore hPockets r1).kind <;> rw [hk1] at hch <;> cases hch
        have htip : (extractStepRimData1 D hT S hCore hPockets hBnd r1).tipA ∈
            (extractStepGeo1 S hCore hPockets r1).pocketSites := by
          rw [((extractStepGeo1 S hCore hPockets r1).c4_spec hk).2.1, (extractStepRimData1 D hT S hCore hPockets hBnd r1).c4_rim hk |>.1]; simp
        rcases hc2 with ⟨hu, hv⟩ | ⟨_, _, ⟨hv, hu⟩ | ⟨hv, hu⟩⟩ | ⟨_, _, _, hch', _⟩
        · rcases h4 with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hP1NotDS r1 _ htip (by rw [hu]; exact hCore1DS _)
          · exact hP1NotDS r1 _ htip (by rw [hv]; exact hCore1DS _)
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hP1NotDS r1 _ htip (by rw [hv]; exact hCore1DS _)
          · exact hneUV hv.symm
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hneUV hu
          · exact hP1NotDS r1 _ htip (by rw [hu]; exact hCore1DS _)
        · rw [hch] at hch'; cases hch'
      · have hk : (extractStepGeo1 S hCore hPockets r1).kind = .c6 diag := by
          unfold ch1 physCh1 physStepChoice at hch
          cases hk1 : (extractStepGeo1 S hCore hPockets r1).kind <;> rw [hk1] at hch <;> cases hch
          rfl
        have hr6 := (extractStepRimData1 D hT S hCore hPockets hBnd r1).c6_rim diag hk
        have hneAB : (extractStepRimData1 D hT S hCore hPockets hBnd r1).tipA ≠
            (extractStepRimData1 D hT S hCore hPockets hBnd r1).tipB := hr6.2.2.1
        have hA : (extractStepRimData1 D hT S hCore hPockets hBnd r1).tipA ∈
            (extractStepGeo1 S hCore hPockets r1).pocketSites := by rw [hr6.2.2.2.1]; simp
        have hB' : (extractStepRimData1 D hT S hCore hPockets hBnd r1).tipB ∈
            (extractStepGeo1 S hCore hPockets r1).pocketSites := by rw [hr6.2.2.2.1]; simp
        rcases hc2 with ⟨hv, hu⟩ | ⟨_, hch', _⟩ | ⟨_, _, _, _, h6'⟩
        · rcases h6 with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩
          · exact hP1NotDS r1 _ hA (by rw [hv]; exact hCore1DS _)
          · exact hP1NotDS r1 _ hA (by rw [hu]; exact hCore1DS _)
          · exact hP1NotDS r1 _ hB' (by rw [hu]; exact hCore1DS _)
          · exact hP1NotDS r1 _ hA (by rw [hu]; exact hCore1DS _)
          · exact hP1NotDS r1 _ hB' (by rw [hv]; exact hCore1DS _)
        · rw [hch] at hch'; cases hch'
        · rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
          rcases h6' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩
          all_goals first
            | exact hneUV h1'.symm | exact hneUV h2'
            | exact hneAB h1'.symm | exact hneAB h2'
            | (exact hP1NotDS r1 _ hA (by rw [h1']; exact hCore1DS _))
            | (exact hP1NotDS r1 _ hA (by rw [← h1']; exact hCore1DS _))
            | (exact hP1NotDS r1 _ hA (by rw [h2']; exact hCore1DS _))
            | (exact hP1NotDS r1 _ hA (by rw [← h2']; exact hCore1DS _))
            | (exact hP1NotDS r1 _ hB' (by rw [h1']; exact hCore1DS _))
            | (exact hP1NotDS r1 _ hB' (by rw [← h1']; exact hCore1DS _))
            | (exact hP1NotDS r1 _ hB' (by rw [← h2']; exact hCore1DS _))
    by_cases heq : r1 = r2
    · exact hSame heq
    · rcases (hIe1Class r1 u v l1 h1).2.2 with ⟨rfl, rfl⟩ | hP1
      · rcases (hIe1Class r2 _ _ l2 h2).2.2 with ⟨hv, hu⟩ | hP2
        · have h1' := congrArg Fin.val (S.core1_inj hv); have h2' := congrArg Fin.val (S.core1_inj hu)
          simp at h1' h2'; omega
        · rcases hP2 with h | h <;> exact hP1NotDS r2 _ h (hCore1DS _)
      · rcases (hIe1Class r2 v u l2 h2).2.2 with ⟨rfl, rfl⟩ | hP2
        · rcases hP1 with h | h <;> exact hP1NotDS r1 _ h (hCore1DS _)
        · have hdisj := hPart.2.1 (Finset.mem_univ r1) (Finset.mem_univ r2) heq
          have hOne (z) (hz1 : z ∈ (extractStepGeo1 S hCore hPockets r1).pocketSites)
              (hz2 : z ∈ (extractStepGeo1 S hCore hPockets r2).pocketSites) : False :=
            Finset.disjoint_left.mp hdisj hz1 hz2
          rcases hP1 with hu1 | hv1 <;> rcases hP2 with hv2 | hu2
          · have hc2 := stepIeLabel_cases cert b true (sv1_1 r2) (sv1_2 r2) (ch1 r2) _ _ _ _ v u h2
            rcases hc2 with ⟨_, rfl⟩ | ⟨_, hch, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨diag, _, _, hch, ⟨_, rfl⟩ | ⟨_, hB'⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
            · exact hP1NotDS r1 _ hu1 (hCore1DS _)
            · have hk2 : (extractStepGeo1 S hCore hPockets r2).kind = .c4 := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch
              exact hOne _ hu1 (by rw [((extractStepGeo1 S hCore hPockets r2).c4_spec hk2).2.1, ((extractStepRimData1 D hT S hCore hPockets hBnd r2).c4_rim hk2).1]; simp)
            · exact hP1NotDS r1 _ hu1 (hCore1DS _)
            · have hk2 : (extractStepGeo1 S hCore hPockets r2).kind = .c6 diag := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ hu1 (by rw [((extractStepRimData1 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp)
            · have hk2 : (extractStepGeo1 S hCore hPockets r2).kind = .c6 diag := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ hu1 (hB' ▸ by rw [((extractStepRimData1 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp)
            · exact hP1NotDS r1 _ hu1 (hCore1DS _)
            · exact hP1NotDS r1 _ hu1 (hCore1DS _)
            · have hk2 : (extractStepGeo1 S hCore hPockets r2).kind = .c6 diag := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r2).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ hu1 (by rw [((extractStepRimData1 D hT S hCore hPockets hBnd r2).c6_rim diag hk2).2.2.2.1]; simp)
          · exact hOne u hu1 hu2
          · exact hOne v hv1 hv2
          · have hc1 := stepIeLabel_cases cert b true (sv1_1 r1) (sv1_2 r1) (ch1 r1) _ _ _ _ u v h1
            rcases hc1 with ⟨rfl, _⟩ | ⟨_, hch, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨diag, _, _, hch, ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩
            · exact hP1NotDS r2 _ hu2 (hCore1DS _)
            · exact hP1NotDS r2 _ hu2 (hCore1DS _)
            · have hk1 : (extractStepGeo1 S hCore hPockets r1).kind = .c4 := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch
              exact hOne _ (by rw [((extractStepGeo1 S hCore hPockets r1).c4_spec hk1).2.1, ((extractStepRimData1 D hT S hCore hPockets hBnd r1).c4_rim hk1).1]; simp) hu2
            · exact hP1NotDS r2 _ hu2 (hCore1DS _)
            · have hk1 : (extractStepGeo1 S hCore hPockets r1).kind = .c6 diag := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ (hA ▸ by rw [((extractStepRimData1 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp) hu2
            · have hk1 : (extractStepGeo1 S hCore hPockets r1).kind = .c6 diag := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ (by rw [((extractStepRimData1 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp) hu2
            · have hk1 : (extractStepGeo1 S hCore hPockets r1).kind = .c6 diag := by
                unfold ch1 physCh1 physStepChoice at hch
                cases hk' : (extractStepGeo1 S hCore hPockets r1).kind <;> rw [hk'] at hch <;> cases hch; rfl
              exact hOne _ (by rw [((extractStepRimData1 D hT S hCore hPockets hBnd r1).c6_rim diag hk1).2.2.2.1]; simp) hu2
            · exact hP1NotDS r2 _ hu2 (hCore1DS _)

private theorem d2_skew_edge_weight_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (he0 : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) S.a0 le_rfl = .endNode e0) (he1St : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket true S.a1
      (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) S.a1 le_rfl = .endNode e1)
    {hB0 : 0 < D.B - if e1Flag then 1 else 0} (bndNode : ℕ → Fin D.B) (hBndInj : Function.Injective (fun u : Fin (D.B - if e1Flag then 1 else 0) => bndNode u.val)) (outerLbl : Fin (D.B - if e1Flag then 1 else 0) → D2OuterLabel) (valE : D2EdgeLabel → Int) (valI : D2IeLabel → Int) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let B0 := D.B - if e1Flag then 1 else 0; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd
    let allEntries : List D2RimEntry := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1))
    ∃ hLen : allEntries.length = P.size,
    ∃ w : Fin D.m × Fin D.m → ℝ, (∀ e, w e.swap = -w e) ∧ w (bridge.d0, bridge.d1) = 0 ∧ w (bridge.pX, bridge.d0) = (valE (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧ w (bridge.pY, bridge.d0) = (valE (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧ (∀ u ∈ S.internalCore0, w (u, bridge.d0) = (valE (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.den : ℝ)) ∧
      w (bridge.pY, bridge.d1) = (valE (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧
      w (bridge.pX, bridge.d1) = (valE (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧
      (∀ u ∈ S.internalCore1, w (u, bridge.d1) = (valE (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.den : ℝ)) ∧
      (∀ (j : Nat) (hj : j < P.size) (t : Nat) (_ht : t ≤ rimG j),
        let sv := svOf secTag xyOn (allEntries[j]'(hLen.symm ▸ hj)).sig; let u : Fin B0 := ⟨(rimCum j + t) % B0, Nat.mod_lt _ hB0⟩; let tag : D2SoTag := if t == 0 then .soL else if t == rimG j then .soR else .soIn
        w (P.vertex (rimIdx j), D.boundary.owner (bndNode u.val)) = (valE (soKey sv (outerLbl u) tag (rimG j)) : ℝ) / (cert.den : ℝ)) ∧
      (∀ u : Fin B0,
        let uN : Fin B0 := ⟨(u.val + 1) % B0, Nat.mod_lt _ hB0⟩
        let isCut := match he1' : e1Flag with
          | false => false
          | true => decide (bndNode u.val = (extractSingleEarCutData D hT hCore P (he1' ▸ hBnd)).kPrev)
        let ek := if isCut then .ooCut (outerLbl u) (outerLbl uN) else .oo (outerLbl u) (outerLbl uN)
        w (D.boundary.owner (bndNode u.val), D.boundary.owner (bndNode uN.val)) = (valE ek : ℝ) / (cert.den : ℝ)) ∧
      (∀ (r : Fin S.a0) (u v : Fin D.m) (lbl : D2IeLabel),
        let sv1 := svOf secTag xyOn (stepRimCoreEntry cert b false S.a0 gNxt0 ch0 e1 e0 r).sig
        let sNxt : D2SiteSig :=
          if r.val + 1 == S.a0 then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
          else ⟨0, gNxt0 r, false, if secTag then 0 else 0, 0⟩
        let sv2 := svOf secTag xyOn sNxt; let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
        stepIeLabel D.m cert b false sv1 sv2 (ch0 r) (S.core0 r.castSucc) (S.core0 r.succ) rim.tipA rim.tipB u v = some lbl →
        w (u, v) = (valI lbl : ℝ) / (cert.den : ℝ)) ∧
      (∀ (r : Fin S.a1) (u v : Fin D.m) (lbl : D2IeLabel),
        let sv1 := svOf secTag xyOn (stepRimCoreEntry cert b true S.a1 gNxt1 ch1 e0 e1 r).sig
        let sNxt : D2SiteSig :=
          if r.val + 1 == S.a1 then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
          else ⟨0, gNxt1 r, false, if secTag then 1 else 0, 0⟩
        let sv2 := svOf secTag xyOn sNxt; let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
        stepIeLabel D.m cert b true sv1 sv2 (ch1 r) (S.core1 r.castSucc) (S.core1 r.succ) rim.tipA rim.tipB u v = some lbl →
        w (u, v) = (valI lbl : ℝ) / (cert.den : ℝ)) := by
  intro P b B0 secTag xyOn iX rimIdx rimG rimCum gNxt0 ch0 gNxt1 ch1 allEntries; obtain ⟨_, hLen, _, _, _, _, _, _, _⟩ := d2_rim_outer_labels_exist D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 he0 he1St; have hB0Ge6 : 6 ≤ B0 := (rim_boundary_cycle_coords D hT hReg S hCore hPockets hBnd).1
  have hB0EqCert : cert.B - (if cert.e1Flag then 1 else 0) = B0 := by rw [hB, he1]
  have hRimGLt : ∀ j < P.size, rimG j < B0 := by
    intro j _; have hs : P.vertex (rimIdx j) ∈ ShellSites D := centralPatch_vertex_mem_shell P (rimIdx j); rw [S.shellSites_eq_union.1, ← S.deepShellSites_eq_union] at hs; have hlt := hGen.gMax_lt_B0; rw [hB0EqCert] at hlt
    rcases Finset.mem_union.mp hs with hDS | hPS
    · have := hgMaxCore _ hDS; dsimp only [rimG]; omega
    · have := hgMaxTip _ hPS; dsimp only [rimG]; omega
  have hRimInj : Function.Injective (fun j : Fin P.size => P.vertex (rimIdx j.val)) := by
    intro j1 j2 heq; have hri := P.vertex.injective heq; have hval := congrArg Fin.val hri; dsimp only [rimIdx] at hval; rw [finRotate_iter_val, finRotate_iter_val] at hval
    have hlt : P.size - 1 < P.size := by have := j1.isLt; omega
    exact Fin.ext (mod_add_inj_lt hlt (by omega) (by omega) hval)
  have hOwnBndInj : Function.Injective (fun u : Fin B0 => D.boundary.owner (bndNode u.val)) := D.boundary.owner_injective.comp hBndInj
  have hNotDeepOfShell : ∀ {s}, s ∈ ShellSites D → s ∉ DeepSites D := fun hs hd =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) hs hd
  have hNotBndOfShell : ∀ {s}, s ∈ ShellSites D → s ∉ BoundarySites D := fun hs hb =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hs
  have hNotBndOfDeep : ∀ {s}, s ∈ DeepSites D → s ∉ BoundarySites D := fun hd hb =>
    Finset.disjoint_left.mp (disjoint_boundary_deep D) hb hd
  let sv0_1 (r : Fin S.a0) : D2VertLabel := svOf secTag xyOn (stepRimCoreEntry cert b false S.a0 gNxt0 ch0 e1 e0 r).sig
  let sv0_2 (r : Fin S.a0) : D2VertLabel := svOf secTag xyOn (if r.val + 1 == S.a0 then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
      else ⟨0, gNxt0 r, false, if secTag then 0 else 0, 0⟩)
  let sv1_1 (r : Fin S.a1) : D2VertLabel := svOf secTag xyOn (stepRimCoreEntry cert b true S.a1 gNxt1 ch1 e0 e1 r).sig
  let sv1_2 (r : Fin S.a1) : D2VertLabel := svOf secTag xyOn (if r.val + 1 == S.a1 then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨0, gNxt1 r, false, if secTag then 1 else 0, 0⟩)
  let ie0 (r : Fin S.a0) (u v : Fin D.m) : Option D2IeLabel :=
    let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
    stepIeLabel D.m cert b false (sv0_1 r) (sv0_2 r) (ch0 r) (S.core0 r.castSucc) (S.core0 r.succ) rim.tipA rim.tipB u v
  let ie1 (r : Fin S.a1) (u v : Fin D.m) : Option D2IeLabel :=
    let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
    stepIeLabel D.m cert b true (sv1_1 r) (sv1_2 r) (ch1 r) (S.core1 r.castSucc) (S.core1 r.succ) rim.tipA rim.tipB u v
  obtain ⟨hIe0Sh, hIe1Sh, hIe00Disj, hIe11Disj, hIe01Disj, hIe0Swap, hIe1Swap⟩ := d2_stepIe_disjoint D hT hReg S hCore hPockets hBnd cert b e0 e1
  let sdVal (u v : Fin D.m) : ℝ :=
    if v = bridge.d0 then
      if u = bridge.pX then (valE (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.den : ℝ)
      else if u = bridge.pY then (valE (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.den : ℝ)
      else if u ∈ S.internalCore0 then (valE (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.den : ℝ)
      else 0
    else if v = bridge.d1 then
      if u = bridge.pY then (valE (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.den : ℝ)
      else if u = bridge.pX then (valE (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.den : ℝ)
      else if u ∈ S.internalCore1 then (valE (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.den : ℝ)
      else 0
    else 0
  let soVal (u v : Fin D.m) : ℝ :=
    if h1 : ∃ j : Fin P.size, P.vertex (rimIdx j.val) = u then
      if h2 : ∃ w : Fin B0, D.boundary.owner (bndNode w.val) = v then
        let j := h1.choose; let w := h2.choose; let sv := svOf secTag xyOn (allEntries[j.val]'(hLen.symm ▸ j.isLt)).sig; let g := rimG j.val
        if g = 0 then
          if w.val = rimCum j.val % B0 then (valE (.soZ sv (outerLbl w)) : ℝ) / (cert.den : ℝ) else 0
        else if w.val = rimCum j.val % B0 then (valE (.so .soL sv (outerLbl w)) : ℝ) / (cert.den : ℝ)
        else if w.val = (rimCum j.val + g) % B0 then (valE (.so .soR sv (outerLbl w)) : ℝ) / (cert.den : ℝ)
        else if ∃ t, 1 ≤ t ∧ t < g ∧ w.val = (rimCum j.val + t) % B0 then (valE (.so .soIn sv (outerLbl w)) : ℝ) / (cert.den : ℝ)
        else 0
      else 0
    else 0
  let ooVal (u v : Fin D.m) : ℝ :=
    if h : ∃ w : Fin B0, D.boundary.owner (bndNode w.val) = u ∧ D.boundary.owner (bndNode ((w.val + 1) % B0)) = v then
      let w := h.choose; let wN : Fin B0 := ⟨(w.val + 1) % B0, Nat.mod_lt _ hB0⟩
      let isCut := match he1' : e1Flag with
        | false => false
        | true => decide (bndNode w.val = (extractSingleEarCutData D hT hCore P (he1' ▸ hBnd)).kPrev)
      let ek := if isCut then .ooCut (outerLbl w) (outerLbl wN) else .oo (outerLbl w) (outerLbl wN)
      (valE ek : ℝ) / (cert.den : ℝ)
    else 0
  let ieVal (u v : Fin D.m) : ℝ := (∑ r : Fin S.a0, match ie0 r u v with | none => 0 | some l => (valI l : ℝ) / (cert.den : ℝ)) + (∑ r : Fin S.a1, match ie1 r u v with | none => 0 | some l => (valI l : ℝ) / (cert.den : ℝ))
  let rawW (e : Fin D.m × Fin D.m) : ℝ := sdVal e.1 e.2 + soVal e.1 e.2 + ooVal e.1 e.2 + ieVal e.1 e.2; let skewW (e : Fin D.m × Fin D.m) : ℝ := rawW e - rawW e.swap
  have hpXsh : bridge.pX ∈ ShellSites D := by simpa [S.core0_start] using S.core0_shell 0
  have hpYsh : bridge.pY ∈ ShellSites D := by simpa [S.core1_start] using S.core1_shell 0
  have hSdZero : ∀ u v, (u ∉ ShellSites D ∨ v ∉ DeepSites D) → sdVal u v = 0 := by
    intro u v hor
    have hIC0sh : ∀ w ∈ S.internalCore0, w ∈ ShellSites D := fun w hw => by
      rw [S.shellSites_eq_union.1, ← S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hw))
    have hIC1sh : ∀ w ∈ S.internalCore1, w ∈ ShellSites D := fun w hw => by
      rw [S.shellSites_eq_union.1, ← S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hw)
    dsimp only [sdVal]
    split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
    · exact (hor.elim (fun hu => hu (h1 ▸ hpXsh)) (fun hv => hv (h0 ▸ bridge.d0_mem_deep))).elim
    · exact (hor.elim (fun hu => hu (h2 ▸ hpYsh)) (fun hv => hv (h0 ▸ bridge.d0_mem_deep))).elim
    · exact (hor.elim (fun hu => hu (hIC0sh u h3)) (fun hv => hv (h0 ▸ bridge.d0_mem_deep))).elim
    · rfl
    · exact (hor.elim (fun hu => hu (h5 ▸ hpYsh)) (fun hv => hv (h4 ▸ bridge.d1_mem_deep))).elim
    · exact (hor.elim (fun hu => hu (h6 ▸ hpXsh)) (fun hv => hv (h4 ▸ bridge.d1_mem_deep))).elim
    · exact (hor.elim (fun hu => hu (hIC1sh u h7)) (fun hv => hv (h4 ▸ bridge.d1_mem_deep))).elim
    · rfl
    · rfl
  have hSoZero : ∀ u v, (u ∉ ShellSites D ∨ v ∉ BoundarySites D) → soVal u v = 0 := by
    intro u v hor; dsimp only [soVal]
    by_cases h1 : ∃ j : Fin P.size, P.vertex (rimIdx j.val) = u
    · by_cases h2 : ∃ w : Fin B0, D.boundary.owner (bndNode w.val) = v
      · exfalso; rcases hor with hu | hv
        · exact hu (h1.choose_spec ▸ centralPatch_vertex_mem_shell P _)
        · exact hv (h2.choose_spec ▸ (mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩)
      · simp only [h1, h2, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte]
  have hOoZero : ∀ u v, (u ∉ BoundarySites D ∨ v ∉ BoundarySites D) → ooVal u v = 0 := by
    intro u v hor; dsimp only [ooVal]
    by_cases h : ∃ w : Fin B0, D.boundary.owner (bndNode w.val) = u ∧ D.boundary.owner (bndNode ((w.val + 1) % B0)) = v
    · exfalso; rcases hor with hu | hv
      · exact hu (h.choose_spec.1 ▸ (mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩)
      · exact hv (h.choose_spec.2 ▸ (mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩)
    · simp only [h, ↓reduceDIte]
  have hIeZero : ∀ u v, (u ∉ ShellSites D ∨ v ∉ ShellSites D) → ieVal u v = 0 := by
    intro u v hor; dsimp only [ieVal]
    have h0 : ∀ r : Fin S.a0, ie0 r u v = none := fun r => by
      cases h : ie0 r u v with
      | none => rfl
      | some l =>
        exfalso; have hc := hIe0Sh r u v l h
        rcases hor with hu | hv
        · exact hu hc.1
        · exact hv hc.2
    have h1 : ∀ r : Fin S.a1, ie1 r u v = none := fun r => by
      cases h : ie1 r u v with
      | none => rfl
      | some l =>
        exfalso; have hc := hIe1Sh r u v l h
        rcases hor with hu | hv
        · exact hu hc.1
        · exact hv hc.2
    simp [h0, h1]
  have hSkewSD : ∀ u v, u ∈ ShellSites D → v ∈ DeepSites D → skewW (u, v) = sdVal u v := by
    intro u v hu hv; dsimp only [skewW, rawW, Prod.swap]; rw [hSoZero _ _ (Or.inr (hNotBndOfDeep hv)), hOoZero _ _ (Or.inl (hNotBndOfShell hu)), hIeZero _ _ (Or.inr (fun hs => hNotDeepOfShell hs hv)), hSdZero _ _ (Or.inl (fun hs => hNotDeepOfShell hs hv)), hSoZero _ _ (Or.inl (fun hs => hNotDeepOfShell hs hv)), hOoZero _ _ (Or.inl (hNotBndOfDeep hv)), hIeZero _ _ (Or.inl (fun hs => hNotDeepOfShell hs hv))]
    ring
  have hpXNotIC0 : bridge.pX ∉ S.internalCore0 := by
    intro h; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp h; have h0 := congrArg Fin.val (S.core0_inj (hEq.trans S.core0_start.symm)); have h1 := (Finset.mem_filter.mp hj).2.1; simp only [Fin.val_zero] at h0; omega
  have hpYNotIC0 : bridge.pY ∉ S.internalCore0 := by
    intro h; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp h; have h0 := congrArg Fin.val (S.core0_inj (hEq.trans S.core0_end.symm)); have h2 := (Finset.mem_filter.mp hj).2.2; dsimp only at h0; omega
  have hpYNotIC1 : bridge.pY ∉ S.internalCore1 := by
    intro h; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp h; have h0 := congrArg Fin.val (S.core1_inj (hEq.trans S.core1_start.symm)); have h1 := (Finset.mem_filter.mp hj).2.1; simp only [Fin.val_zero] at h0; omega
  have hpXNotIC1 : bridge.pX ∉ S.internalCore1 := by
    intro h; obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp h; have h0 := congrArg Fin.val (S.core1_inj (hEq.trans S.core1_end.symm)); have h2 := (Finset.mem_filter.mp hj).2.2; dsimp only at h0; omega
  refine ⟨hLen, skewW, fun e => by dsimp only [skewW]; rw [Prod.swap_swap]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd0NS : bridge.d0 ∉ ShellSites D := fun h => hNotDeepOfShell h bridge.d0_mem_deep; have hd0NB : bridge.d0 ∉ BoundarySites D := hNotBndOfDeep bridge.d0_mem_deep; have hd1NS : bridge.d1 ∉ ShellSites D := fun h => hNotDeepOfShell h bridge.d1_mem_deep; have hd1NB : bridge.d1 ∉ BoundarySites D := hNotBndOfDeep bridge.d1_mem_deep; dsimp only [skewW, rawW, Prod.swap]
    rw [hSdZero _ _ (Or.inl hd0NS), hSoZero _ _ (Or.inl hd0NS), hOoZero _ _ (Or.inl hd0NB), hIeZero _ _ (Or.inl hd0NS), hSdZero _ _ (Or.inl hd1NS), hSoZero _ _ (Or.inl hd1NS), hOoZero _ _ (Or.inl hd1NB), hIeZero _ _ (Or.inl hd1NS)]; ring
  · rw [hSkewSD _ _ hpXsh bridge.d0_mem_deep]; dsimp only [sdVal]; simp only [↓reduceIte]
  · rw [hSkewSD _ _ hpYsh bridge.d0_mem_deep]; dsimp only [sdVal]; simp only [bridge.pX_ne_pY.symm, ↓reduceIte]
  · intro u hu
    have hush : u ∈ ShellSites D := by rw [S.shellSites_eq_union.1]; exact Finset.mem_union_left _ (by simp [hu])
    have hnx : u ≠ bridge.pX := fun h => hpXNotIC0 (h ▸ hu); have hny : u ≠ bridge.pY := fun h => hpYNotIC0 (h ▸ hu); rw [hSkewSD _ _ hush bridge.d0_mem_deep]; dsimp only [sdVal]; simp only [hnx, hny, hu, ↓reduceIte]
  · rw [hSkewSD _ _ hpYsh bridge.d1_mem_deep]; dsimp only [sdVal]; simp only [bridge.d0_ne_d1.symm, ↓reduceIte]
  · rw [hSkewSD _ _ hpXsh bridge.d1_mem_deep]; dsimp only [sdVal]; simp only [bridge.d0_ne_d1.symm, bridge.pX_ne_pY, ↓reduceIte]
  · intro u hu
    have hush : u ∈ ShellSites D := by rw [S.shellSites_eq_union.1]; exact Finset.mem_union_left _ (by simp [hu])
    have hnx : u ≠ bridge.pX := fun h => hpXNotIC1 (h ▸ hu); have hny : u ≠ bridge.pY := fun h => hpYNotIC1 (h ▸ hu); rw [hSkewSD _ _ hush bridge.d1_mem_deep]; dsimp only [sdVal]; simp only [bridge.d0_ne_d1.symm, hnx, hny, hu, ↓reduceIte]
  · intro j hj t ht sv u tag; have hsSh : P.vertex (rimIdx j) ∈ ShellSites D := centralPatch_vertex_mem_shell P _; have hoBnd : D.boundary.owner (bndNode u.val) ∈ BoundarySites D := (mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩; have hoNotSh : D.boundary.owner (bndNode u.val) ∉ ShellSites D := fun h => hNotBndOfShell h hoBnd; have hoNotDp : D.boundary.owner (bndNode u.val) ∉ DeepSites D := fun h => hNotBndOfDeep h hoBnd
    dsimp only [skewW, rawW, Prod.swap]; rw [hSdZero _ _ (Or.inr hoNotDp), hOoZero _ _ (Or.inl (hNotBndOfShell hsSh)), hIeZero _ _ (Or.inr hoNotSh), hSdZero _ _ (Or.inl hoNotSh), hSoZero _ _ (Or.inl hoNotSh), hOoZero _ _ (Or.inr (hNotBndOfShell hsSh)), hIeZero _ _ (Or.inl hoNotSh)]; simp only [zero_add, add_zero, sub_zero]; dsimp only [soVal]
    have hEx1 : ∃ j' : Fin P.size, P.vertex (rimIdx j'.val) = P.vertex (rimIdx j) := ⟨⟨j, hj⟩, rfl⟩; have hEx2 : ∃ w : Fin B0, D.boundary.owner (bndNode w.val) = D.boundary.owner (bndNode u.val) := ⟨u, rfl⟩; simp only [hEx1, hEx2, ↓reduceDIte]; have hjEq : hEx1.choose = ⟨j, hj⟩ := hRimInj hEx1.choose_spec; have hwEq : hEx2.choose = u := hOwnBndInj hEx2.choose_spec; rw [hjEq, hwEq]
    have hgLt : rimG j < B0 := hRimGLt j hj
    by_cases hg0 : rimG j = 0
    · have ht0 : t = 0 := by omega
      have huVal : u.val = rimCum j % B0 := by dsimp [u]; rw [ht0, Nat.add_zero]
      simp only [hg0, huVal, ↓reduceIte, soKey, beq_self_eq_true]; rfl
    · have hgne : (rimG j == 0) = false := beq_false_of_ne hg0; simp only [hg0, ↓reduceIte, soKey, hgne, Bool.false_eq_true]
      by_cases ht0 : t = 0
      · have huVal : u.val = rimCum j % B0 := by dsimp [u]; rw [ht0, Nat.add_zero]
        simp only [huVal, ↓reduceIte, tag, ht0, beq_self_eq_true]; rfl
      · have hne0 : u.val ≠ rimCum j % B0 := fun hEq => ht0 <|
          mod_add_inj_lt hgLt ht (Nat.zero_le _) (by simpa [u] using hEq)
        by_cases htg : t = rimG j
        · have huVal : u.val = (rimCum j + rimG j) % B0 := by dsimp [u]; rw [htg]
          have htagR : tag = .soR := by dsimp only [tag]; simp [htg, hg0]
          rw [htagR]; simp only [hne0, ↓reduceIte]; simp only [huVal, ↓reduceIte]; rfl
        · have hneg : u.val ≠ (rimCum j + rimG j) % B0 := fun hEq => htg <|
            mod_add_inj_lt hgLt ht le_rfl (by simpa [u] using hEq)
          have hExT : ∃ t', 1 ≤ t' ∧ t' < rimG j ∧ u.val = (rimCum j + t') % B0 := ⟨t, by omega, by omega, rfl⟩
          have htagI : tag = .soIn := by dsimp only [tag]; simp [ht0, htg]
          rw [htagI]; simp only [hne0, hneg, hExT, ↓reduceIte]; rfl
  · intro u uN isCut ek; have hoA : D.boundary.owner (bndNode u.val) ∈ BoundarySites D := (mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩; have hoB : D.boundary.owner (bndNode uN.val) ∈ BoundarySites D := (mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩; have hoANS : D.boundary.owner (bndNode u.val) ∉ ShellSites D := fun h => hNotBndOfShell h hoA
    have hoBNS : D.boundary.owner (bndNode uN.val) ∉ ShellSites D := fun h => hNotBndOfShell h hoB; dsimp only [skewW, rawW, Prod.swap]; rw [hSdZero _ _ (Or.inl hoANS), hSoZero _ _ (Or.inl hoANS), hIeZero _ _ (Or.inl hoANS), hSdZero _ _ (Or.inl hoBNS), hSoZero _ _ (Or.inl hoBNS), hIeZero _ _ (Or.inl hoBNS)]
    have hSwap0 : ooVal (D.boundary.owner (bndNode uN.val)) (D.boundary.owner (bndNode u.val)) = 0 := by
      dsimp only [ooVal]
      by_cases h : ∃ w : Fin B0, D.boundary.owner (bndNode w.val) = D.boundary.owner (bndNode uN.val) ∧ D.boundary.owner (bndNode ((w.val + 1) % B0)) = D.boundary.owner (bndNode u.val)
      · exfalso
        obtain ⟨h1, h2⟩ := h.choose_spec; have hwEq : h.choose = uN := hOwnBndInj h1; have hwN : (⟨(h.choose.val + 1) % B0, Nat.mod_lt _ hB0⟩ : Fin B0) = u := hOwnBndInj h2; have hval := congrArg Fin.val hwN; rw [hwEq] at hval; dsimp only [uN] at hval; rw [Nat.mod_add_mod] at hval
        have : (u.val + 2) % B0 = (u.val + 0) % B0 := by simpa only [Nat.add_zero, Nat.mod_eq_of_lt (show u.val < B0 from u.isLt)] using hval
        have := mod_add_inj_lt (show 2 < B0 by omega) le_rfl (Nat.zero_le _) this
        omega
      · simp only [h, ↓reduceDIte]
    rw [hSwap0]; simp only [zero_add, add_zero, sub_zero]; dsimp only [ooVal]
    have hEx : ∃ w : Fin B0, D.boundary.owner (bndNode w.val) = D.boundary.owner (bndNode u.val) ∧
        D.boundary.owner (bndNode ((w.val + 1) % B0)) = D.boundary.owner (bndNode uN.val) :=
      ⟨u, rfl, rfl⟩
    simp only [hEx, ↓reduceDIte]; have hwEq : hEx.choose = u := hOwnBndInj hEx.choose_spec.1; rw [hwEq]
  · intro r u v lbl _ _ _ _ h; change ie0 r u v = some lbl at h; have hc := hIe0Sh r u v lbl h; dsimp only [skewW, rawW, Prod.swap]; rw [hSdZero _ _ (Or.inr (hNotDeepOfShell hc.2)), hSoZero _ _ (Or.inr (hNotBndOfShell hc.2)), hOoZero _ _ (Or.inl (hNotBndOfShell hc.1)), hSdZero _ _ (Or.inr (hNotDeepOfShell hc.1)), hSoZero _ _ (Or.inr (hNotBndOfShell hc.1)), hOoZero _ _ (Or.inl (hNotBndOfShell hc.2))]
    have h1z : ∀ r1 : Fin S.a1, ie1 r1 u v = none := fun r1 => by
      cases h1 : ie1 r1 u v with | none => rfl | some l1 => exact (hIe01Disj r r1 u v lbl l1 h (Or.inl h1)).elim
    have h0sw : ∀ r0 : Fin S.a0, ie0 r0 v u = none := fun r0 => by
      cases h0 : ie0 r0 v u with | none => rfl | some l0 => exact (hIe0Swap r r0 u v lbl l0 h h0).elim
    have h1sw : ∀ r1 : Fin S.a1, ie1 r1 v u = none := fun r1 => by
      cases h1 : ie1 r1 v u with | none => rfl | some l1 => exact (hIe01Disj r r1 u v lbl l1 h (Or.inr h1)).elim
    have h0other : ∀ r0 : Fin S.a0, r0 ≠ r → ie0 r0 u v = none := fun r0 hne => by
      cases h0 : ie0 r0 u v with | none => rfl | some l0 => exact (hne (hIe00Disj r0 r u v l0 lbl h0 h)).elim
    dsimp only [ieVal]; rw [Finset.sum_eq_single r (fun r0 _ hne => by simp [h0other r0 hne]) (fun h => (h (Finset.mem_univ r)).elim), h]
    simp [h1z, h0sw, h1sw]
  · intro r u v lbl _ _ _ _ h; change ie1 r u v = some lbl at h; have hc := hIe1Sh r u v lbl h; dsimp only [skewW, rawW, Prod.swap]; rw [hSdZero _ _ (Or.inr (hNotDeepOfShell hc.2)), hSoZero _ _ (Or.inr (hNotBndOfShell hc.2)), hOoZero _ _ (Or.inl (hNotBndOfShell hc.1)), hSdZero _ _ (Or.inr (hNotDeepOfShell hc.1)), hSoZero _ _ (Or.inr (hNotBndOfShell hc.1)), hOoZero _ _ (Or.inl (hNotBndOfShell hc.2))]
    have h0z : ∀ r0 : Fin S.a0, ie0 r0 u v = none := fun r0 => by
      cases h0 : ie0 r0 u v with | none => rfl | some l0 => exact (hIe01Disj r0 r u v l0 lbl h0 (Or.inl h)).elim
    have h0sw : ∀ r0 : Fin S.a0, ie0 r0 v u = none := fun r0 => by
      cases h0 : ie0 r0 v u with | none => rfl | some l0 => exact (hIe01Disj r0 r v u l0 lbl h0 (Or.inr h)).elim
    have h1sw : ∀ r1 : Fin S.a1, ie1 r1 v u = none := fun r1 => by
      cases h1 : ie1 r1 v u with | none => rfl | some l1 => exact (hIe1Swap r r1 u v lbl l1 h h1).elim
    have h1other : ∀ r1 : Fin S.a1, r1 ≠ r → ie1 r1 u v = none := fun r1 hne => by
      cases h1 : ie1 r1 u v with | none => rfl | some l1 => exact (hne (hIe11Disj r1 r u v l1 lbl h1 h)).elim
    dsimp only [ieVal]; rw [Finset.sum_eq_single r (fun r1 _ hne => by simp [h1other r1 hne]) (fun h => (h (Finset.mem_univ r)).elim), h]
    simp [h0z, h0sw, h1sw]

/-- Construct a conflict-free balanced `GlobalDualWeights D` (`W.wL = W.wR = 0`) realizing
every dual vertex, boundary, `SD`, `SO`, `OO`/`OO_CUT`, and `IE` weight of `bg.T`. -/
theorem d2_balanced_dual_weights_exist (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (he0 : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) S.a0 le_rfl = .endNode e0) (he1St : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket true S.a1
      (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) S.a1 le_rfl = .endNode e1)
    {hB0 : 0 < D.B - if e1Flag then 1 else 0} (bndNode : ℕ → Fin D.B) (hBndInj : Function.Injective (fun u : Fin (D.B - if e1Flag then 1 else 0) => bndNode u.val)) (outerLbl : Fin (D.B - if e1Flag then 1 else 0) → D2OuterLabel) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let B0 := D.B - if e1Flag then 1 else 0; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd
    let allEntries : List D2RimEntry := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1))
    ∃ hLen : allEntries.length = P.size,
    ∃ W : GlobalDualWeights D, W.L = (bg.T.LInt : ℝ) / (cert.den : ℝ) ∧ (∀ k : Fin D.B, W.wL k = 0) ∧ (∀ k : Fin D.B, W.wR k = 0) ∧ W.p bridge.d0 = (bg.T.pInt (.deep (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧ W.p bridge.d1 = (bg.T.pInt (.deep (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧ (∀ (j : Nat) (hj : j < P.size), W.p (P.vertex (rimIdx j)) =
          (bg.T.pInt (svOf secTag xyOn (allEntries[j]'(hLen.symm ▸ hj)).sig) : ℝ) / (cert.den : ℝ)) ∧
      (∀ u : Fin B0, W.p (D.boundary.owner (bndNode u.val)) = (bg.T.pInt (.outer (outerLbl u)) : ℝ) / (cert.den : ℝ) ∧ W.phi1 (D.boundary.owner (bndNode u.val)) = (bg.T.f1Int (outerLbl u) : ℝ) / (cert.den : ℝ) ∧ W.phi2 (D.boundary.owner (bndNode u.val)) = (bg.T.f2Int (outerLbl u) : ℝ) / (cert.den : ℝ)) ∧
      (W.lx (bridge.d0, bridge.d1) = 0 ∧ W.le (bridge.d0, bridge.d1) = 0) ∧
      ((W.lx (bridge.pX, bridge.d0) = (bg.T.lxInt (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧ W.le (bridge.pX, bridge.d0) = (bg.T.leInt (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.den : ℝ)) ∧ (W.lx (bridge.pY, bridge.d0) = (bg.T.lxInt (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧ W.le (bridge.pY, bridge.d0) = (bg.T.leInt (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.den : ℝ)) ∧ (∀ u ∈ S.internalCore0,
        W.lx (u, bridge.d0) = (bg.T.lxInt (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧
        W.le (u, bridge.d0) = (bg.T.leInt (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.den : ℝ)) ∧
       (W.lx (bridge.pY, bridge.d1) = (bg.T.lxInt (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧ W.le (bridge.pY, bridge.d1) = (bg.T.leInt (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.den : ℝ)) ∧
       (W.lx (bridge.pX, bridge.d1) = (bg.T.lxInt (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧ W.le (bridge.pX, bridge.d1) = (bg.T.leInt (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.den : ℝ)) ∧
       (∀ u ∈ S.internalCore1, W.lx (u, bridge.d1) = (bg.T.lxInt (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧ W.le (u, bridge.d1) = (bg.T.leInt (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.den : ℝ))) ∧
      (∀ (j : Nat) (hj : j < P.size) (t : Nat) (_ht : t ≤ rimG j),
        let sv := svOf secTag xyOn (allEntries[j]'(hLen.symm ▸ hj)).sig; let u : Fin B0 := ⟨(rimCum j + t) % B0, Nat.mod_lt _ hB0⟩; let tag : D2SoTag := if t == 0 then .soL else if t == rimG j then .soR else .soIn; let ek := soKey sv (outerLbl u) tag (rimG j)
        W.lx (P.vertex (rimIdx j), D.boundary.owner (bndNode u.val)) = (bg.T.lxInt ek : ℝ) / (cert.den : ℝ) ∧
        W.le (P.vertex (rimIdx j), D.boundary.owner (bndNode u.val)) = (bg.T.leInt ek : ℝ) / (cert.den : ℝ)) ∧
      (∀ u : Fin B0,
        let uN : Fin B0 := ⟨(u.val + 1) % B0, Nat.mod_lt _ hB0⟩
        let isCut := match he1' : e1Flag with
          | false => false
          | true => decide (bndNode u.val = (extractSingleEarCutData D hT hCore P (he1' ▸ hBnd)).kPrev)
        let ek := if isCut then .ooCut (outerLbl u) (outerLbl uN) else .oo (outerLbl u) (outerLbl uN)
        W.lx (D.boundary.owner (bndNode u.val), D.boundary.owner (bndNode uN.val)) = (bg.T.lxInt ek : ℝ) / (cert.den : ℝ) ∧
        W.le (D.boundary.owner (bndNode u.val), D.boundary.owner (bndNode uN.val)) = (bg.T.leInt ek : ℝ) / (cert.den : ℝ)) ∧
      (∀ (r : Fin S.a0) (u v : Fin D.m) (lbl : D2IeLabel),
        let sv1 := svOf secTag xyOn (stepRimCoreEntry cert b false S.a0 gNxt0 ch0 e1 e0 r).sig
        let sNxt : D2SiteSig :=
          if r.val + 1 == S.a0 then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
          else ⟨0, gNxt0 r, false, if secTag then 0 else 0, 0⟩
        let sv2 := svOf secTag xyOn sNxt; let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
        stepIeLabel D.m cert b false sv1 sv2 (ch0 r) (S.core0 r.castSucc) (S.core0 r.succ) rim.tipA rim.tipB u v = some lbl →
        W.lx (u, v) = (bg.T.ilxInt lbl : ℝ) / (cert.den : ℝ) ∧
        W.le (u, v) = (bg.T.ileInt lbl : ℝ) / (cert.den : ℝ)) ∧
      (∀ (r : Fin S.a1) (u v : Fin D.m) (lbl : D2IeLabel),
        let sv1 := svOf secTag xyOn (stepRimCoreEntry cert b true S.a1 gNxt1 ch1 e0 e1 r).sig
        let sNxt : D2SiteSig :=
          if r.val + 1 == S.a1 then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
          else ⟨0, gNxt1 r, false, if secTag then 1 else 0, 0⟩
        let sv2 := svOf secTag xyOn sNxt; let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
        stepIeLabel D.m cert b true sv1 sv2 (ch1 r) (S.core1 r.castSucc) (S.core1 r.succ) rim.tipA rim.tipB u v = some lbl →
        W.lx (u, v) = (bg.T.ilxInt lbl : ℝ) / (cert.den : ℝ) ∧
        W.le (u, v) = (bg.T.ileInt lbl : ℝ) / (cert.den : ℝ)) ∧
      (∑ v ∈ D.interiorSites, W.p v) = ((bg.T.pInt (.deep (b.a0 + 2)) : ℝ) + (bg.T.pInt (.deep (b.a1 + 2)) : ℝ) + ∑ j : Fin P.size, (bg.T.pInt (svOf secTag xyOn (allEntries[j.val]'(hLen.symm ▸ j.isLt)).sig) : ℝ)) /
          (cert.den : ℝ) := by
  intro P b bg B0 secTag xyOn iX rimIdx rimG rimCum gNxt0 ch0 gNxt1 ch1 allEntries
  obtain ⟨hLen, lxFn, hlxAnti, hlxDD, hlxSD1, hlxSD2, hlxSD3, hlxSD4, hlxSD5, hlxSD6, hlxSO, hlxOO, hlxIE0, hlxIE1⟩ := d2_skew_edge_weight_exists D hT hReg S hCore hPockets hBnd cert hGen bi hbi
      hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 he0 he1St (hB0 := hB0) bndNode hBndInj outerLbl
      bg.T.lxInt bg.T.ilxInt
  obtain ⟨_, leFn, hleAnti, hleDD, hleSD1, hleSD2, hleSD3, hleSD4, hleSD5, hleSD6, hleSO, hleOO, hleIE0, hleIE1⟩ := d2_skew_edge_weight_exists D hT hReg S hCore hPockets hBnd cert hGen bi hbi
      hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 he0 he1St (hB0 := hB0) bndNode hBndInj outerLbl
      bg.T.leInt bg.T.ileInt
  have hRimInj : Function.Injective (fun j : Fin P.size => P.vertex (rimIdx j.val)) := by
    intro j1 j2 heq; have hri := P.vertex.injective heq; have hval := congrArg Fin.val hri; dsimp only [rimIdx] at hval; rw [finRotate_iter_val, finRotate_iter_val] at hval
    have hlt : P.size - 1 < P.size := by have := j1.isLt; omega
    exact Fin.ext (mod_add_inj_lt hlt (by omega) (by omega) hval)
  have hOwnBndInj : Function.Injective (fun u : Fin B0 => D.boundary.owner (bndNode u.val)) := D.boundary.owner_injective.comp hBndInj
  have hNotDeepOfShell : ∀ {s}, s ∈ ShellSites D → s ∉ DeepSites D := fun hs hd =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) hs hd
  have hNotBndOfShell : ∀ {s}, s ∈ ShellSites D → s ∉ BoundarySites D := fun hs hb =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hs
  have hNotBndOfDeep : ∀ {s}, s ∈ DeepSites D → s ∉ BoundarySites D := fun hd hb =>
    Finset.disjoint_left.mp (disjoint_boundary_deep D) hb hd
  have hDeepEq : DeepSites D = {bridge.d0, bridge.d1} := by
    have hsub : ({bridge.d0, bridge.d1} : Finset (Fin D.m)) ⊆ DeepSites D := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl; exact bridge.d0_mem_deep; exact bridge.d1_mem_deep
    have hcard : (DeepSites D).card ≤ ({bridge.d0, bridge.d1} : Finset (Fin D.m)).card := by
      rw [Finset.card_pair bridge.d0_ne_d1, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card]; exact le_of_eq hReg.2.1
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  let W : GlobalDualWeights D := {
    L := (bg.T.LInt : ℝ) / (cert.den : ℝ)
    p := fun v =>
      if v = bridge.d0 then (bg.T.pInt (.deep (b.a0 + 2)) : ℝ) / (cert.den : ℝ)
      else if v = bridge.d1 then (bg.T.pInt (.deep (b.a1 + 2)) : ℝ) / (cert.den : ℝ)
      else if h1 : ∃ j : Fin P.size, P.vertex (rimIdx j.val) = v then (bg.T.pInt (svOf secTag xyOn (allEntries[h1.choose.val]'(hLen.symm ▸ h1.choose.isLt)).sig) : ℝ) / (cert.den : ℝ)
      else if h2 : ∃ u : Fin B0, D.boundary.owner (bndNode u.val) = v then (bg.T.pInt (.outer (outerLbl h2.choose)) : ℝ) / (cert.den : ℝ)
      else 0
    lx := lxFn
    lx_antisymm := hlxAnti
    le := leFn
    le_antisymm := hleAnti
    phi1 := fun v =>
      if h : ∃ u : Fin B0, D.boundary.owner (bndNode u.val) = v then (bg.T.f1Int (outerLbl h.choose) : ℝ) / (cert.den : ℝ)
      else 0
    phi2 := fun v =>
      if h : ∃ u : Fin B0, D.boundary.owner (bndNode u.val) = v then (bg.T.f2Int (outerLbl h.choose) : ℝ) / (cert.den : ℝ)
      else 0
    wL := fun _ => 0
    wR := fun _ => 0
  }
  have hWpD0 : W.p bridge.d0 = (bg.T.pInt (.deep (b.a0 + 2)) : ℝ) / (cert.den : ℝ) := by simp [W]
  have hWpD1 : W.p bridge.d1 = (bg.T.pInt (.deep (b.a1 + 2)) : ℝ) / (cert.den : ℝ) := by simp [W, bridge.d0_ne_d1.symm]
  have hWpRim : ∀ (j : Nat) (hj : j < P.size), W.p (P.vertex (rimIdx j)) =
        (bg.T.pInt (svOf secTag xyOn (allEntries[j]'(hLen.symm ▸ hj)).sig) : ℝ) / (cert.den : ℝ) := by
    intro j hj; have hs := centralPatch_vertex_mem_shell P (rimIdx j); have hnd0 : P.vertex (rimIdx j) ≠ bridge.d0 := fun h => hNotDeepOfShell hs (h ▸ bridge.d0_mem_deep); have hnd1 : P.vertex (rimIdx j) ≠ bridge.d1 := fun h => hNotDeepOfShell hs (h ▸ bridge.d1_mem_deep); have hEx : ∃ j' : Fin P.size, P.vertex (rimIdx j'.val) = P.vertex (rimIdx j) := ⟨⟨j, hj⟩, rfl⟩; dsimp only [W]
    simp only [hnd0, hnd1, hEx, ↓reduceIte, ↓reduceDIte]; rw [hRimInj (a₂ := ⟨j, hj⟩) hEx.choose_spec]
  have hWpOut : ∀ u : Fin B0, W.p (D.boundary.owner (bndNode u.val)) = (bg.T.pInt (.outer (outerLbl u)) : ℝ) / (cert.den : ℝ) ∧ W.phi1 (D.boundary.owner (bndNode u.val)) = (bg.T.f1Int (outerLbl u) : ℝ) / (cert.den : ℝ) ∧
      W.phi2 (D.boundary.owner (bndNode u.val)) = (bg.T.f2Int (outerLbl u) : ℝ) / (cert.den : ℝ) := by
    intro u; have hb : D.boundary.owner (bndNode u.val) ∈ BoundarySites D := (mem_BoundarySites_iff D _).mpr ⟨_, rfl⟩; have hnd0 : D.boundary.owner (bndNode u.val) ≠ bridge.d0 := fun h => hNotBndOfDeep (h ▸ bridge.d0_mem_deep) hb; have hnd1 : D.boundary.owner (bndNode u.val) ≠ bridge.d1 := fun h => hNotBndOfDeep (h ▸ bridge.d1_mem_deep) hb
    have hnsh : ¬ ∃ j : Fin P.size, P.vertex (rimIdx j.val) = D.boundary.owner (bndNode u.val) := by rintro ⟨j, hj⟩; exact hNotBndOfShell (hj ▸ centralPatch_vertex_mem_shell P _) hb
    have hEx : ∃ u' : Fin B0, D.boundary.owner (bndNode u'.val) = D.boundary.owner (bndNode u.val) := ⟨u, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [W]; simp only [hnd0, hnd1, hnsh, hEx, ↓reduceIte, ↓reduceDIte]; rw [hOwnBndInj hEx.choose_spec]
    · dsimp only [W]; simp only [hEx, ↓reduceDIte]; rw [hOwnBndInj hEx.choose_spec]
    · dsimp only [W]; simp only [hEx, ↓reduceDIte]; rw [hOwnBndInj hEx.choose_spec]
  refine ⟨hLen, W, rfl, fun _ => rfl, fun _ => rfl, hWpD0, hWpD1, hWpRim, hWpOut, ⟨hlxDD, hleDD⟩, ⟨⟨hlxSD1, hleSD1⟩, ⟨hlxSD2, hleSD2⟩, fun u hu => ⟨hlxSD3 u hu, hleSD3 u hu⟩, ⟨hlxSD4, hleSD4⟩, ⟨hlxSD5, hleSD5⟩, fun u hu => ⟨hlxSD6 u hu, hleSD6 u hu⟩⟩, fun j hj t ht => ⟨hlxSO j hj t ht, hleSO j hj t ht⟩, fun u => ⟨hlxOO u, hleOO u⟩, fun r u v lbl h => ⟨hlxIE0 r u v lbl h, hleIE0 r u v lbl h⟩,
    fun r u v lbl h => ⟨hlxIE1 r u v lbl h, hleIE1 r u v lbl h⟩, ?_⟩
  · -- Interior vertex sum `∑ v ∈ D.interiorSites, W.p v`
    have hIntEq : D.interiorSites = DeepSites D ∪ ShellSites D := by
      ext v; constructor
      · intro hv
        rcases site_trichotomy D v with hb | hs | hd
        · obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D v).mp hb; exact ((mem_interiorSites_iff D _).mp hv (D.boundary.owner_boundary k)).elim
        · exact Finset.mem_union_right _ hs
        · exact Finset.mem_union_left _ hd
      · intro h; rcases Finset.mem_union.mp h with hd | hs
        · exact DeepSites_subset_interior D hd
        · exact ShellSites_subset_interior D hs
    have hShImg : ShellSites D = Finset.univ.image (fun j : Fin P.size => P.vertex (rimIdx j.val)) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro s hs; obtain ⟨i, hi, _⟩ := exists_unique_rimIdx P hs; have hM : 0 < P.size := Fin.pos i; have hiXLt : iX.val < P.size := iX.isLt; let d : ℕ := (i.val + P.size - iX.val) % P.size
        refine Finset.mem_image.mpr ⟨⟨d, Nat.mod_lt _ hM⟩, Finset.mem_univ _, ?_⟩
        have hri : rimIdx d = i := by
          apply Fin.ext; dsimp only [rimIdx]; rw [finRotate_iter_val]
          have : (iX.val + (i.val + P.size - iX.val) % P.size) % P.size = i.val := by rw [Nat.add_mod_mod, show iX.val + (i.val + P.size - iX.val) = i.val + P.size by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          exact this
        rw [hri, hi]
      · rw [Finset.card_image_of_injective _ hRimInj, Finset.card_univ, Fintype.card_fin, centralPatch_size_eq_shellCount P, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card]
    have hSumInt : (∑ v ∈ D.interiorSites, W.p v) = ∑ v ∈ DeepSites D ∪ ShellSites D, W.p v := Finset.sum_congr hIntEq (fun _ _ => rfl); rw [hSumInt, Finset.sum_union (disjoint_shell_deep D).symm, hDeepEq, Finset.sum_pair bridge.d0_ne_d1, hWpD0, hWpD1, hShImg, Finset.sum_image (fun a _ b _ h => hRimInj h)]
    have hSumR : (∑ j : Fin P.size, W.p (P.vertex (rimIdx j.val))) = (∑ j : Fin P.size, (bg.T.pInt (svOf secTag xyOn (allEntries[j.val]'(hLen.symm ▸ j.isLt)).sig) : ℝ)) /
        (cert.den : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => hWpRim j.val j.isLt
    rw [hSumR]; ring

/-! ### Section 4b.4: Unified Realization Context, `SOO` Fan & Base `SDD` Bounds -/

private theorem list_map_sum_eq_finset_range {α : Type*} (xs : List α) (f : α → ℝ) : (xs.map f).sum = ∑ t ∈ Finset.range xs.length,
      if h : t < xs.length then f (xs[t]'h) else 0 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change f x + _ = ∑ t ∈ Finset.range (rest.length + 1),
      if h : t < rest.length + 1 then f ((x :: rest)[t]'h) else 0
    rw [Finset.sum_range_succ']; simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, Nat.succ_lt_succ_iff, List.getElem_cons_succ, add_comm]

private theorem list_map_sum_eq_finset_range_of_len {α : Type*} (xs : List α) {n : ℕ} (hn : xs.length = n) (f : α → ℝ) : (xs.map f).sum = ∑ t ∈ Finset.range n,
      if h : t < n then f (xs[t]'(hn.symm ▸ h)) else 0 := by
  subst hn; exact list_map_sum_eq_finset_range xs f

private theorem gam_shifts_zero_of_empty (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (hempty : cert.gamEntries.isEmpty = true) : activeGamEntries cert bi = [] ∧ (∀ isY, gamSddShiftsQ cert bi isY = (0, 0, 0)) ∧ (∀ isY g a_i, gamSoPortShiftsQ cert bi isY g a_i = (0, 0)) ∧ (∀ isY, gamSoZeroPortShiftQ cert bi isY = 0) ∧ (∀ sj, gamSectorLShiftQ cert bi sj = 0) ∧ (∀ isY a_i, gamPortArcLShiftQ cert bi isY a_i = 0) ∧
    gamFirstSectorRadShiftQ cert bi = 0 ∧
    (∀ isY g a_i, gamPortRadShiftsQ cert bi b isY g a_i = (0, 0)) ∧
    gamBaseConstQ cert bi = 0 := by
  have hList : cert.gamEntries.toList = [] := by
    have hsz : cert.gamEntries.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hempty; exact List.eq_nil_of_length_eq_zero (by simpa using hsz)
  have hAct : activeGamEntries cert bi = [] := by unfold activeGamEntries; rw [hList]; rfl
  refine ⟨hAct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro isY; unfold gamSddShiftsQ; rw [hAct]; rfl
  · intro isY g a_i; unfold gamSoPortShiftsQ; rw [hAct]; rfl
  · intro isY; unfold gamSoZeroPortShiftQ; rw [hAct]; rfl
  · intro sj; unfold gamSectorLShiftQ; rw [hAct]; rfl
  · intro isY a_i; unfold gamPortArcLShiftQ; rw [hAct]; rfl
  · unfold gamFirstSectorRadShiftQ; rw [hAct]; rfl
  · intro isY g a_i; unfold gamPortRadShiftsQ; rw [hAct]; rfl
  · unfold gamBaseConstQ; rw [hAct]; rfl

private structure D2DualRealizationCtx
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size)
    (e0 e1 : D2EndState) where
  hB0Ge6 : 6 ≤ D.B - if e1Flag then 1 else 0
  hB0 : 0 < D.B - if e1Flag then 1 else 0
  hTotRim :
    let P := extractCentralPatchData D hT hCore
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    (∑ j ∈ Finset.range P.size, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX))) =
      D.B - if e1Flag then 1 else 0
  bndNode : ℕ → Fin D.B
  hBndPer : ∀ u, bndNode (u + (D.B - if e1Flag then 1 else 0)) = bndNode u
  hBndMod : ∀ u, bndNode (u % (D.B - if e1Flag then 1 else 0)) = bndNode u
  hBndInj : Function.Injective (fun u : Fin (D.B - if e1Flag then 1 else 0) => bndNode u.val)
  hBndClean : e1Flag = false → ∀ u, bndNode u =
    ownerStep D u (supIdx (extractCentralPatchData D hT hCore)
      ((finRotate (extractCentralPatchData D hT hCore).size).symm
        (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart))
  hSupPrev :
    let P := extractCentralPatchData D hT hCore
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    ∀ k ≤ P.size,
      supIdx P ((finRotate P.size).symm ((finRotate P.size)^[k] iX)) =
        bndNode (∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)))
  hSupCur :
    let P := extractCentralPatchData D hT hCore
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    ∀ k < P.size,
      supIdx P ((finRotate P.size)^[k] iX) =
        bndNode (∑ j ∈ Finset.range (k + 1), physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)))
  hRimArc :
    let P := extractCentralPatchData D hT hCore
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j
    ∀ k < P.size, ∀ t < rimG k,
      match e1Flag, hBnd with
      | false, _ =>
          ownerStep D t (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧
          D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)
      | true, hBndT =>
          let cd := extractSingleEarCutData D hT hCore P hBndT; let aCut := physSingleEarCutPos D hT hCore hBndT
          (P.vertex (rimIdx k) ≠ cd.sCut →
            ownerStep D t (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧
            D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)) ∧
          (P.vertex (rimIdx k) = cd.sCut →
            (t = aCut.val →
              cd.kPrev = bndNode (rimCum k + t) ∧
              ownerStep D 2 cd.kPrev = bndNode (rimCum k + t + 1) ∧
              cd.kNext = bndNode (rimCum k + t + 1)) ∧
            (t ≠ aCut.val →
              ownerStep D (if t < aCut.val then t else t + 1)
                (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧
              D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)))
  hLen :
    let b := (cert.bucketDPs[bi]'hbi).bucket
    (((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
        (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
     ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
        (physCh1 D hT S hCore hPockets hBnd) e0 e1))).length =
      (extractCentralPatchData D hT hCore).size
  hSigG :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (j : Nat) (hj : j < P.size),
      (allEntries[j]'(hLen.symm ▸ hj)).sig.g =
        physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX))
  hGet0 :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (r : Fin S.a0) (d : Nat)
      (hd : d < (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
        (physCh0 D hT S hCore hPockets hBnd) e1 e0 r).length),
      ∃ hlt : rimOff0 S hCore hPockets r.val + d < P.size,
        allEntries[rimOff0 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) =
          (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
            (physCh0 D hT S hCore hPockets hBnd) e1 e0 r)[d]'hd
  hGet1 :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (r : Fin S.a1) (d : Nat)
      (hd : d < (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
        (physCh1 D hT S hCore hPockets hBnd) e0 e1 r).length),
      ∃ hlt : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d < P.size,
        allEntries[rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) =
          (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
            (physCh1 D hT S hCore hPockets hBnd) e0 e1 r)[d]'hd
  outerLbl : Fin (D.B - if e1Flag then 1 else 0) → D2OuterLabel
  hOutL :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let B0 := D.B - if e1Flag then 1 else 0
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (k : Nat) (hk : k < P.size),
      outerLbl ⟨rimCum k % B0, Nat.mod_lt _ hB0⟩ = (allEntries[k]'(hLen.symm ▸ hk)).oL
  hOutR :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let B0 := D.B - if e1Flag then 1 else 0
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (k : Nat) (hk : k < P.size),
      outerLbl ⟨(rimCum k + rimG k) % B0, Nat.mod_lt _ hB0⟩ = (allEntries[k]'(hLen.symm ▸ hk)).oR
  hOutIn :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let B0 := D.B - if e1Flag then 1 else 0
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (k : Nat) (hk : k < P.size), ∀ t, 1 ≤ t → t < rimG k →
      outerLbl ⟨(rimCum k + t) % B0, Nat.mod_lt _ hB0⟩ = (allEntries[k]'(hLen.symm ▸ hk)).oIn (t - 1)
  W : GlobalDualWeights D
  hWL : W.L = ((hGen.bktGen bi hbi).T.LInt : ℝ) / (cert.den : ℝ)
  hWwL : ∀ k : Fin D.B, W.wL k = 0
  hWwR : ∀ k : Fin D.B, W.wR k = 0
  hWpD0 : W.p bridge.d0 = ((hGen.bktGen bi hbi).T.pInt (.deep ((cert.bucketDPs[bi]'hbi).bucket.a0 + 2)) : ℝ) / (cert.den : ℝ)
  hWpD1 : W.p bridge.d1 = ((hGen.bktGen bi hbi).T.pInt (.deep ((cert.bucketDPs[bi]'hbi).bucket.a1 + 2)) : ℝ) / (cert.den : ℝ)
  hWpRim :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (j : Nat) (hj : j < P.size),
      W.p (P.vertex ((finRotate P.size)^[j] iX)) =
        (bg.T.pInt (svOf (hasSecTag cert.flags) (d2XyOn cert.flags b)
          (allEntries[j]'(hLen.symm ▸ hj)).sig) : ℝ) / (cert.den : ℝ)
  hWpOut : ∀ u : Fin (D.B - if e1Flag then 1 else 0),
    W.p (D.boundary.owner (bndNode u.val)) = ((hGen.bktGen bi hbi).T.pInt (.outer (outerLbl u)) : ℝ) / (cert.den : ℝ) ∧
    W.phi1 (D.boundary.owner (bndNode u.val)) = ((hGen.bktGen bi hbi).T.f1Int (outerLbl u) : ℝ) / (cert.den : ℝ) ∧
    W.phi2 (D.boundary.owner (bndNode u.val)) = ((hGen.bktGen bi hbi).T.f2Int (outerLbl u) : ℝ) / (cert.den : ℝ)
  hWDD : W.lx (bridge.d0, bridge.d1) = 0 ∧ W.le (bridge.d0, bridge.d1) = 0
  hWSD :
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi
    (W.lx (bridge.pX, bridge.d0) = (bg.T.lxInt (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧
     W.le (bridge.pX, bridge.d0) = (bg.T.leInt (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.den : ℝ)) ∧
    (W.lx (bridge.pY, bridge.d0) = (bg.T.lxInt (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧
     W.le (bridge.pY, bridge.d0) = (bg.T.leInt (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.den : ℝ)) ∧
    (∀ u ∈ S.internalCore0,
     W.lx (u, bridge.d0) = (bg.T.lxInt (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.den : ℝ) ∧
     W.le (u, bridge.d0) = (bg.T.leInt (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.den : ℝ)) ∧
    (W.lx (bridge.pY, bridge.d1) = (bg.T.lxInt (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧
     W.le (bridge.pY, bridge.d1) = (bg.T.leInt (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.den : ℝ)) ∧
    (W.lx (bridge.pX, bridge.d1) = (bg.T.lxInt (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧
     W.le (bridge.pX, bridge.d1) = (bg.T.leInt (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.den : ℝ)) ∧
    (∀ u ∈ S.internalCore1,
     W.lx (u, bridge.d1) = (bg.T.lxInt (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.den : ℝ) ∧
     W.le (u, bridge.d1) = (bg.T.leInt (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.den : ℝ))
  hWSO :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let B0 := D.B - if e1Flag then 1 else 0
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let rimG (j : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, rimG j
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ (j : Nat) (hj : j < P.size) (t : Nat) (_ht : t ≤ rimG j),
      let sv := svOf (hasSecTag cert.flags) (d2XyOn cert.flags b) (allEntries[j]'(hLen.symm ▸ hj)).sig; let u : Fin B0 := ⟨(rimCum j + t) % B0, Nat.mod_lt _ hB0⟩; let tag : D2SoTag := if t == 0 then .soL else if t == rimG j then .soR else .soIn; let ek := soKey sv (outerLbl u) tag (rimG j)
      W.lx (P.vertex (rimIdx j), D.boundary.owner (bndNode u.val)) = (bg.T.lxInt ek : ℝ) / (cert.den : ℝ) ∧
      W.le (P.vertex (rimIdx j), D.boundary.owner (bndNode u.val)) = (bg.T.leInt ek : ℝ) / (cert.den : ℝ)
  hWOO :
    let P := extractCentralPatchData D hT hCore; let bg := hGen.bktGen bi hbi; let B0 := D.B - if e1Flag then 1 else 0
    ∀ u : Fin B0,
      let uN : Fin B0 := ⟨(u.val + 1) % B0, Nat.mod_lt _ hB0⟩
      let isCut := match he1' : e1Flag with
        | false => false
        | true => decide (bndNode u.val = (extractSingleEarCutData D hT hCore P (he1' ▸ hBnd)).kPrev)
      let ek := if isCut then .ooCut (outerLbl u) (outerLbl uN) else .oo (outerLbl u) (outerLbl uN)
      W.lx (D.boundary.owner (bndNode u.val), D.boundary.owner (bndNode uN.val)) =
        (bg.T.lxInt ek : ℝ) / (cert.den : ℝ) ∧
      W.le (D.boundary.owner (bndNode u.val), D.boundary.owner (bndNode uN.val)) =
        (bg.T.leInt ek : ℝ) / (cert.den : ℝ)
  hWIE0 :
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b
    ∀ (r : Fin S.a0) (u v : Fin D.m) (lbl : D2IeLabel),
      let sv1 := svOf secTag xyOn (stepRimCoreEntry cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
        (physCh0 D hT S hCore hPockets hBnd) e1 e0 r).sig
      let sNxt : D2SiteSig :=
        if r.val + 1 == S.a0 then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
        else ⟨0, physGNxt0 D hT S hCore hBnd r, false, if secTag then 0 else 0, 0⟩
      let sv2 := svOf secTag xyOn sNxt; let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
      stepIeLabel D.m cert b false sv1 sv2 (physCh0 D hT S hCore hPockets hBnd r)
        (S.core0 r.castSucc) (S.core0 r.succ) rim.tipA rim.tipB u v = some lbl →
      W.lx (u, v) = (bg.T.ilxInt lbl : ℝ) / (cert.den : ℝ) ∧
      W.le (u, v) = (bg.T.ileInt lbl : ℝ) / (cert.den : ℝ)
  hWIE1 :
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b
    ∀ (r : Fin S.a1) (u v : Fin D.m) (lbl : D2IeLabel),
      let sv1 := svOf secTag xyOn (stepRimCoreEntry cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
        (physCh1 D hT S hCore hPockets hBnd) e0 e1 r).sig
      let sNxt : D2SiteSig :=
        if r.val + 1 == S.a1 then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
        else ⟨0, physGNxt1 D hT S hCore hBnd r, false, if secTag then 1 else 0, 0⟩
      let sv2 := svOf secTag xyOn sNxt; let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
      stepIeLabel D.m cert b true sv1 sv2 (physCh1 D hT S hCore hPockets hBnd r)
        (S.core1 r.castSucc) (S.core1 r.succ) rim.tipA rim.tipB u v = some lbl →
      W.lx (u, v) = (bg.T.ilxInt lbl : ℝ) / (cert.den : ℝ) ∧
      W.le (u, v) = (bg.T.ileInt lbl : ℝ) / (cert.den : ℝ)
  hWpIntSum :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    (∑ v ∈ D.interiorSites, W.p v) =
      ((bg.T.pInt (.deep (b.a0 + 2)) : ℝ) + (bg.T.pInt (.deep (b.a1 + 2)) : ℝ) +
        ∑ j : Fin P.size,
          (bg.T.pInt (svOf (hasSecTag cert.flags) (d2XyOn cert.flags b)
            (allEntries[j.val]'(hLen.symm ▸ j.isLt)).sig) : ℝ)) /
        (cert.den : ℝ)

private theorem d2_dual_realization_ctx_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (he0 : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) S.a0 le_rfl = .endNode e0)
    (he1St : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) S.a1 le_rfl = .endNode e1) :
    Nonempty (D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) := by
  obtain ⟨hB0Ge6, hTotRim, bndNode, hBndPer, hBndInjRaw, hBndClean, hSupPrev, hSupCur, hRimArc⟩ := rim_boundary_cycle_coords D hT hReg S hCore hPockets hBnd; obtain ⟨hB0, hLen, hSigG, hGet0, hGet1, outerLbl, hOutL, hOutR, hOutIn⟩ := d2_rim_outer_labels_exist D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 he0 he1St; let B0 := D.B - if e1Flag then 1 else 0
  have hBndInj : Function.Injective (fun u : Fin B0 => bndNode u.val) := fun _ _ h => hBndInjRaw _ _ h; have hBndPer' : ∀ u, bndNode (u + B0) = bndNode u := hBndPer
  have hBndMod : ∀ u, bndNode (u % B0) = bndNode u := by
    intro u; have hdiv := Nat.div_add_mod u B0
    have hiter : ∀ q, bndNode (u % B0 + B0 * q) = bndNode (u % B0) := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hBndPer', ih]
    rw [← hiter (u / B0), show u % B0 + B0 * (u / B0) = u by omega]
  obtain ⟨_, W, hWL, hWwL, hWwR, hWpD0, hWpD1, hWpRim, hWpOut, hWDD, hWSD, hWSO, hWOO, hWIE0, hWIE1, hWpIntSum⟩ := d2_balanced_dual_weights_exist D hT hReg S hCore hPockets hBnd cert hGen bi hbi
      hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 he0 he1St (hB0 := hB0) bndNode hBndInj outerLbl
  exact ⟨{
    hB0Ge6 := hB0Ge6
    hB0 := hB0
    hTotRim := hTotRim
    bndNode := bndNode
    hBndPer := hBndPer
    hBndMod := hBndMod
    hBndInj := hBndInj
    hBndClean := hBndClean
    hSupPrev := hSupPrev
    hSupCur := hSupCur
    hRimArc := hRimArc
    hLen := hLen
    hSigG := hSigG
    hGet0 := hGet0
    hGet1 := hGet1
    outerLbl := outerLbl
    hOutL := hOutL
    hOutR := hOutR
    hOutIn := hOutIn
    W := W
    hWL := hWL
    hWwL := hWwL
    hWwR := hWwR
    hWpD0 := hWpD0
    hWpD1 := hWpD1
    hWpRim := hWpRim
    hWpOut := hWpOut
    hWDD := hWDD
    hWSD := hWSD
    hWSO := hWSO
    hWOO := hWOO
    hWIE0 := hWIE0
    hWIE1 := hWIE1
    hWpIntSum := hWpIntSum
  }⟩

private noncomputable def fanGamShift (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B) (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (s : Fin D.m) (cum0 g : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) : ℝ :=
  ∑ a_i ∈ Finset.range g,
    let kA := bndNode (cum0 + a_i); let kB := bndNode (cum0 + a_i + 1)
    let (gl1, gl2) := match endRole with
      | none => (0, 0)
      | some isY => gamSoPortShiftsQ cert bi isY g a_i
    let (gLb, gf1i, gf1j) := match endRole with
      | none => (gLc, if a_i == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
      | some isY =>
          let (ri, rj) := gamPortRadShiftsQ cert bi b isY g a_i
          (gamPortArcLShiftQ cert bi isY a_i, ri, rj)
    (gl1 : ℝ) * normSq D (D.boundary.owner kB) s +
    (gl2 : ℝ) * normSq D s (D.boundary.owner kA) +
    (gLb : ℝ) * scaledPolarGap D kA +
    (gf1i : ℝ) * scaledNormRadius D (D.boundary.owner kA) -
    (gf1j : ℝ) * scaledNormRadius D (D.boundary.owner kB)

private theorem fanGamShift_zero_of_empty (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B) (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (s : Fin D.m) (cum0 g : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) (hempty : cert.gamEntries.isEmpty = true) (hgLc : gLc = 0) :
    fanGamShift D bndNode cert bi b s cum0 g gLc endRole firstRad = 0 := by
  have hz := gam_shifts_zero_of_empty cert bi b hempty; unfold fanGamShift
  refine Finset.sum_eq_zero fun a_i _ => ?_
  cases endRole with
  | none =>
    simp [hz.2.2.2.2.2.2.1, hgLc]
  | some isY =>
    simp [hz.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1]

private theorem cornerBaseLx_ek_pos (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, some ek, 1, none, 0, g⟩ = (T.lxInt ek : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLx]; push_cast; ring

private theorem cornerBaseLx_ek_neg (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, some ek, -1, none, 0, g⟩ = -((T.lxInt ek : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLx]; push_cast; ring

private theorem cornerBaseLx_ie_pos (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, none, 0, some ie, 1, g⟩ = (T.ilxInt ie : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLx]; push_cast; ring

private theorem cornerBaseLx_ie_neg (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, none, 0, some ie, -1, g⟩ = -((T.ilxInt ie : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLx]; push_cast; ring

private theorem cornerBaseLe_ek_pos (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, some ek, 1, none, 0, g⟩ = (T.leInt ek : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLe]; push_cast; ring

private theorem cornerBaseLe_ek_neg (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, some ek, -1, none, 0, g⟩ = -((T.leInt ek : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLe]; push_cast; ring

private theorem cornerBaseLe_ie_pos (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, none, 0, some ie, 1, g⟩ = (T.ileInt ie : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLe]; push_cast; ring

private theorem cornerBaseLe_ie_neg (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, none, 0, some ie, -1, g⟩ = -((T.ileInt ie : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLe]; push_cast; ring

private theorem finset_triple_perm {α : Type*} [DecidableEq α] {a b c : α} : ({a, b, c} : Finset α) = {b, a, c} ∧ ({a, b, c} : Finset α) = {a, c, b} ∧ ({a, b, c} : Finset α) = {b, c, a} ∧ ({a, b, c} : Finset α) = {c, a, b} ∧
    ({a, b, c} : Finset α) = {c, b, a} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private theorem sooFan_ordSlot_le (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (e0 e1 : D2EndState) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) (k : Nat) (hk : k < (extractCentralPatchData D hT hCore).size) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) (hEntry :
      let b := (cert.bucketDPs[bi]'hbi).bucket; let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1)); let ent := allEntries[k]'(ctx.hLen.symm ▸ hk)
      sig = ent.sig ∧ (1 ≤ sig.g → oL = ent.oL ∧ oR = ent.oR) ∧
      (∀ pos, pos + 1 < sig.g → o3Label (hasSecTag cert.flags) (hasKeepO3Gb cert.flags) sig.g pos sig.isTip gbp gbn sig.sjt sig.pt = ent.oIn pos))
    (hFaceMem : ∀ sf ∈ (buildD2SooFan cert bi (cert.bucketDPs[bi]'hbi).bucket sig oL oR gbp gbn gLc endRole firstRad).faces, D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket sf) (hBndMem : ∀ sb ∈ (buildD2SooFan cert bi (cert.bucketDPs[bi]'hbi).bucket sig oL oR gbp gbn gLc endRole firstRad).bnds, D2BucketGenOrdBndMem cert bi (cert.bucketDPs[bi]'hbi).bucket sb) (t : Nat)
    (ht : t < physicalEffFan D hT hCore hBnd ((extractCentralPatchData D hT hCore).vertex ((finRotate (extractCentralPatchData D hT hCore).size)^[k]
        (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart)))
    (hkNext :
      let P := extractCentralPatchData D hT hCore
      let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
      let cum0 := ∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX))
      D.boundary.next (ctx.bndNode (cum0 + t)) = ctx.bndNode (cum0 + t + 1))
    (hApex :
      let P := extractCentralPatchData D hT hCore
      let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
      let cum0 := ∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX))
      boundaryEdgeApex D (ctx.bndNode (cum0 + t)) = P.vertex ((finRotate P.size)^[k] iX))
    (hNotCut :
      let P := extractCentralPatchData D hT hCore
      let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
      let cum0 := ∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX))
      ∀ hT1 : e1Flag = true, ctx.bndNode (cum0 + t) ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).kPrev) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let s := P.vertex ((finRotate P.size)^[k] iX); let g := physicalEffFan D hT hCore hBnd s; let cum0 := ∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)); let spFan := buildD2SooFan cert bi b sig oL oR gbp gbn gLc endRole firstRad; let oc := d2PhysicalOracleCert_of_certifiedK2 D O; let kA := ctx.bndNode (cum0 + t); let kB := ctx.bndNode (cum0 + t + 1)
    let (gl1, gl2) := match endRole with
      | none => (0, 0) | some isY => gamSoPortShiftsQ cert bi isY g t
    let (gLb, gf1i, gf1j) := match endRole with
      | none => (gLc, if t == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
      | some isY =>
          let (ri, rj) := gamPortRadShiftsQ cert bi b isY g t
          (gamPortArcLShiftQ cert bi isY t, ri, rj)
    ∃ (hfLt : t < spFan.faces.length) (hbLt : t < spFan.bnds.length), dualFaceWeight ctx.W (boundaryEdgeFace D kA) + dualBoundaryWeight ctx.W kA + ((gl1 : ℝ) * normSq D (D.boundary.owner kB) s + (gl2 : ℝ) * normSq D s (D.boundary.owner kA) + (gLb : ℝ) * scaledPolarGap D kA + (gf1i : ℝ) * scaledNormRadius D (D.boundary.owner kA) - (gf1j : ℝ) * scaledNormRadius D (D.boundary.owner kB)) ≤
        oc.faceVal (bg.faceSlot (spFan.faces[t]'hfLt)) +
        oc.bndOrdVal (bg.bndOrdSlot (spFan.bnds[t]'hbLt)) := by
  intro P b bg iX s g cum0 spFan oc kA kB; let B0 := D.B - if e1Flag then 1 else 0; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let keepO3Gb := hasKeepO3Gb cert.flags; have hgEq : sig.g = g := hEntry.1 ▸ ctx.hSigG k hk; have htG : t < g := ht; have hget := buildD2SooFan_getElem cert bi b sig oL oR gbp gbn gLc endRole firstRad (by rw [hgEq]; exact htG)
  obtain ⟨⟨hfLt, hfEq⟩, ⟨hbLt, hbEq⟩, _⟩ := hget
  refine ⟨hfLt, hbLt, ?_⟩
  let uA : Fin B0 := ⟨(cum0 + t) % B0, Nat.mod_lt _ ctx.hB0⟩; let uB : Fin B0 := ⟨(cum0 + (t + 1)) % B0, Nat.mod_lt _ ctx.hB0⟩; have huBN : uB = ⟨(uA.val + 1) % B0, Nat.mod_lt _ ctx.hB0⟩ := Fin.ext (by dsimp [uA, uB]; rw [Nat.mod_add_mod, Nat.add_assoc]); have hkAEq : ctx.bndNode uA.val = kA := ctx.hBndMod (cum0 + t)
  have hkBEq : ctx.bndNode uB.val = kB := by dsimp only [uB, kB]; rw [ctx.hBndMod (cum0 + (t + 1)), ← Nat.add_assoc]
  have hOA : ctx.outerLbl uA =
      if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt := by
    by_cases ht0 : t = 0
    · subst ht0; have hu : uA = ⟨cum0 % B0, Nat.mod_lt _ ctx.hB0⟩ := Fin.ext (by simp [uA]); rw [hu, ctx.hOutL k hk]; simp [(hEntry.2.1 (by omega)).1]
    · rw [ctx.hOutIn k hk t (by omega) htG]; simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte]; exact (hEntry.2.2 (t - 1) (by omega)).symm
  have hOB : ctx.outerLbl uB =
      if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt := by
    by_cases htg : t + 1 = g
    · have hu : uB = ⟨(cum0 + g) % B0, Nat.mod_lt _ ctx.hB0⟩ := Fin.ext (by simp [uB, htg]); rw [hu, ctx.hOutR k hk]; simp [hgEq, htg, (hEntry.2.1 (by omega)).2]
    · rw [ctx.hOutIn k hk (t + 1) (by omega) (by show t + 1 < g; omega)]; simp only [hgEq, beq_false_of_ne htg, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rw [← hgEq]; exact (hEntry.2.2 t (by omega)).symm
  have hfMem : spFan.faces[t]'hfLt ∈ spFan.faces := List.getElem_mem hfLt; have hbMem : spFan.bnds[t]'hbLt ∈ spFan.bnds := List.getElem_mem hbLt; have hkNext' : D.boundary.next kA = kB := hkNext; have hApex' : boundaryEdgeApex D kA = s := hApex; have hfDirAll := boundaryEdgeFace_directedEdges D kA; rw [hkNext', hApex'] at hfDirAll
  have hfDir : (s, D.boundary.owner kA) ∈ directedEdges (positiveTriangle (boundaryEdgeFace D kA)) := by rw [hfDirAll]; simp
  have hfVal : (boundaryEdgeFace D kA).val = {s, D.boundary.owner kA, D.boundary.owner kB} := by
    have h1 : s ∈ (boundaryEdgeFace D kA).val := (directed_edge_owners D.normalizedCover _ hfDir).choose_spec.2.1; have h2 : D.boundary.owner kA ∈ (boundaryEdgeFace D kA).val := boundaryEdgeFace_mem_left D kA
    have h3 : D.boundary.owner kB ∈ (boundaryEdgeFace D kA).val := by dsimp only [kB]; rw [← hkNext]; exact boundaryEdgeFace_mem_right D kA
    have hsub : ({s, D.boundary.owner kA, D.boundary.owner kB} : Finset (Fin D.m)) ⊆
        (boundaryEdgeFace D kA).val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
    have hneAB : D.boundary.owner kA ≠ D.boundary.owner kB := by dsimp only [kB]; rw [← hkNext]; exact D.boundary.neighbor_labels_ne (by omega) kA
    have hsI : s ∈ D.interiorSites := ShellSites_subset_interior D (centralPatch_vertex_mem_shell P _)
    have hneSA : s ≠ D.boundary.owner kA := fun h =>
      (mem_interiorSites_iff D s).mp hsI (h ▸ D.boundary.owner_boundary kA)
    have hneSB : s ≠ D.boundary.owner kB := fun h =>
      (mem_interiorSites_iff D s).mp hsI (h ▸ D.boundary.owner_boundary kB)
    have hcard : ({s, D.boundary.owner kA, D.boundary.owner kB} : Finset (Fin D.m)).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hneSA, hneSB]), Finset.card_pair hneAB]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, face_val_card_three D])).symm
  have hWOO := ctx.hWOO uA; rw [← huBN] at hWOO
  dsimp only at hWOO
  rw [hkAEq, hkBEq, hOA, hOB] at hWOO
  have hWOO' : ctx.W.lx (D.boundary.owner kA, D.boundary.owner kB) = (bg.T.lxInt (.oo (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (D.boundary.owner kA, D.boundary.owner kB) =
        (bg.T.leInt (.oo (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)) : ℝ) /
          (cert.den : ℝ) := by
    cases e1Flag with
    | false => simpa using hWOO
    | true =>
      have hnc : kA ≠ (extractSingleEarCutData D hT hCore P hBnd).kPrev := hNotCut rfl; simpa [P, hnc] using hWOO
  have hWSOA := ctx.hWSO k hk t (Nat.le_of_lt htG); have hWSOB := ctx.hWSO k hk (t + 1) (Nat.succ_le_of_lt htG)
  have htagA : (if t == 0 then D2SoTag.soL else if t == g then .soR else .soIn) =
      (if t == 0 then D2SoTag.soL else .soIn) := by
    by_cases h0 : t = 0 <;> simp [h0, beq_false_of_ne (by omega : t ≠ g)]
  have htagB : (if t + 1 == 0 then D2SoTag.soL else if t + 1 == g then .soR else .soIn) =
      (if t + 1 == g then D2SoTag.soR else .soIn) := by simp
  have hWpS : ctx.W.p s = (bg.T.pInt (svOf secTag xyOn sig) : ℝ) / (cert.den : ℝ) := by rw [hEntry.1]; exact ctx.hWpRim k hk
  have hWpA := ctx.hWpOut uA; rw [hkAEq, hOA] at hWpA; have hWpB := ctx.hWpOut uB; rw [hkBEq, hOB] at hWpB
  have hLxA : ctx.W.lx (s, D.boundary.owner kA) = (bg.T.lxInt (soKey (svOf secTag xyOn sig) (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt)
        (if t == 0 then .soL else .soIn) sig.g) : ℝ) / (cert.den : ℝ) := by
    have h := hWSOA.1
    change ctx.W.lx (s, D.boundary.owner (ctx.bndNode uA.val)) = (bg.T.lxInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uA) (if t == 0 then .soL else if t == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hkAEq, hOA, ← hEntry.1, htagA, ← hgEq] at h; exact h
  have hLeA : ctx.W.le (s, D.boundary.owner kA) = (bg.T.leInt (soKey (svOf secTag xyOn sig) (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt)
        (if t == 0 then .soL else .soIn) sig.g) : ℝ) / (cert.den : ℝ) := by
    have h := hWSOA.2
    change ctx.W.le (s, D.boundary.owner (ctx.bndNode uA.val)) = (bg.T.leInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uA) (if t == 0 then .soL else if t == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hkAEq, hOA, ← hEntry.1, htagA, ← hgEq] at h; exact h
  have hLxB : ctx.W.lx (D.boundary.owner kB, s) = - ((bg.T.lxInt (soKey (svOf secTag xyOn sig) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)
        (if t + 1 == sig.g then .soR else .soIn) sig.g) : ℝ) / (cert.den : ℝ)) := by
    rw [show (D.boundary.owner kB, s) = (s, D.boundary.owner kB).swap from rfl, ctx.W.lx_antisymm]; have h := hWSOB.1
    change ctx.W.lx (s, D.boundary.owner (ctx.bndNode uB.val)) = (bg.T.lxInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uB) (if t + 1 == 0 then .soL else if t + 1 == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hkBEq, hOB, ← hEntry.1, htagB, ← hgEq] at h; exact congrArg Neg.neg h
  have hLeB : ctx.W.le (D.boundary.owner kB, s) = - ((bg.T.leInt (soKey (svOf secTag xyOn sig) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)
        (if t + 1 == sig.g then .soR else .soIn) sig.g) : ℝ) / (cert.den : ℝ)) := by
    rw [show (D.boundary.owner kB, s) = (s, D.boundary.owner kB).swap from rfl, ctx.W.le_antisymm]; have h := hWSOB.2
    change ctx.W.le (s, D.boundary.owner (ctx.bndNode uB.val)) = (bg.T.leInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uB) (if t + 1 == 0 then .soL else if t + 1 == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hkBEq, hOB, ← hEntry.1, htagB, ← hgEq] at h; exact congrArg Neg.neg h
  have hF := symFace_dual_le_bound hT hOMatch hbi ctx.W (boundaryEdgeFace D kA) hfVal hfDir _ (hfEq ▸ hFaceMem _ hfMem) hWpS hWpA.1 hWpB.1 (by rw [hWOO'.1, cornerBaseLx_ek_pos]) (by rw [hLxB, cornerBaseLx_ek_neg]) (by rw [hLxA, cornerBaseLx_ek_pos]) (by rw [hWOO'.2, cornerBaseLe_ek_pos]) (by rw [hLeB, cornerBaseLe_ek_neg]) (by rw [hLeA, cornerBaseLe_ek_pos])
  have hBndLe := symBndOrd_dual_le_bound hT hOMatch hbi ctx.W kA (ctx.hWwL kA) (ctx.hWwR kA)
    _ (hbEq ▸ hBndMem _ hbMem) ctx.hWL
    hWpA.1
    (by rw [hkNext']; exact hWpB.1)
    (by rw [hkNext']; exact hWOO'.1)
    (by rw [hkNext']; exact hWOO'.2)
    hWpA.2.1
    (by rw [hkNext']; exact hWpB.2.1)
    hWpA.2.2
    (by rw [hkNext']; exact hWpB.2.2)
  dsimp only [cornerIlam, oc, d2PhysicalOracleCert_of_certifiedK2] at hF hBndLe ⊢; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hF hBndLe; rw [← hfEq] at hF; rw [← hbEq, hkNext'] at hBndLe; rw [hgEq] at hF hBndLe
  cases endRole <;> dsimp only at hF hBndLe ⊢ <;> linarith

private theorem sooFan_cutSlot_le (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (hBnd : D2OuterBoundaryRegime D true) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (he1 : cert.e1Flag = true) (e0 e1 : D2EndState) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) (k : Nat) (hk : k < (extractCentralPatchData D hT hCore).size) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat)
    (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) (hEntry :
      let b := (cert.bucketDPs[bi]'hbi).bucket; let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1)); let ent := allEntries[k]'(ctx.hLen.symm ▸ hk)
      sig = ent.sig ∧ (1 ≤ sig.g → oL = ent.oL ∧ oR = ent.oR) ∧
      (∀ pos, pos + 1 < sig.g → o3Label (hasSecTag cert.flags) (hasKeepO3Gb cert.flags) sig.g pos sig.isTip gbp gbn sig.sjt sig.pt = ent.oIn pos))
    (hgLcZ : gLc = 0) (hCutMem : ∀ c ∈ (buildD2SooFan cert bi (cert.bucketDPs[bi]'hbi).bucket sig oL oR gbp gbn gLc endRole firstRad).cutOpts, D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket c.2.2.1 ∧ D2BucketGenCutBndMem cert bi (cert.bucketDPs[bi]'hbi).bucket c.2.2.2) (hsCut : (extractCentralPatchData D hT hCore).vertex ((finRotate (extractCentralPatchData D hT hCore).size)^[k]
        (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart) =
      (extractSingleEarCutData D hT hCore (extractCentralPatchData D hT hCore) hBnd).sCut) :
    let P := extractCentralPatchData D hT hCore; let cd := extractSingleEarCutData D hT hCore P hBnd; let aCut := physSingleEarCutPos D hT hCore hBnd; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let spFan := buildD2SooFan cert bi b sig oL oR gbp gbn gLc endRole firstRad; let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    ∃ hcLt : aCut.val < spFan.cutOpts.length, dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0 ≤ oc.faceVal (bg.faceSlot (spFan.cutOpts[aCut.val]'hcLt).2.2.1) +
        oc.bndCutVal (bg.bndCutSlot (spFan.cutOpts[aCut.val]'hcLt).2.2.2) := by
  intro P cd aCut b bg spFan oc; let B0 := D.B - if true then 1 else 0; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let keepO3Gb := hasKeepO3Gb cert.flags
  let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
  let s := P.vertex ((finRotate P.size)^[k] iX); let g := physicalEffFan D hT hCore hBnd s; let cum0 := ∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)); have hgEq : sig.g = g := hEntry.1 ▸ ctx.hSigG k hk; have hspLen := buildD2SooFan_spec cert bi b sig oL oR gbp gbn gLc endRole firstRad
  have haCutLt : aCut.val < g := by dsimp only [g, s]; rw [hsCut]; exact aCut.isLt
  have hcLt : aCut.val < spFan.cutOpts.length := by rw [(hspLen.2.2 he1).1, hgEq]; exact haCutLt
  refine ⟨hcLt, ?_⟩
  have hGamZero := gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 he1); have hgetCut := buildD2SooFan_getElem cert bi b sig oL oR gbp gbn gLc endRole firstRad (hgEq.symm ▸ haCutLt); obtain ⟨_, _, hcutC⟩ := hgetCut; obtain ⟨_, hcutEqC⟩ := hcutC he1; let t := aCut.val; have htG : t < g := haCutLt; let uA : Fin B0 := ⟨(cum0 + t) % B0, Nat.mod_lt _ ctx.hB0⟩
  let uB : Fin B0 := ⟨(cum0 + (t + 1)) % B0, Nat.mod_lt _ ctx.hB0⟩; have huBN : uB = ⟨(uA.val + 1) % B0, Nat.mod_lt _ ctx.hB0⟩ := Fin.ext (by dsimp [uA, uB]; rw [Nat.mod_add_mod, Nat.add_assoc]); have huBNVal : (uA.val + 1) % B0 = uB.val := congrArg Fin.val huBN.symm; have hArcC := ((ctx.hRimArc k hk t haCutLt).2 hsCut).1 rfl; have hkAEq : ctx.bndNode uA.val = cd.kPrev := (ctx.hBndMod (cum0 + t)).trans hArcC.1.symm
  have hkBEq : ctx.bndNode uB.val = cd.kNext := by dsimp only [uB]; rw [ctx.hBndMod (cum0 + (t + 1)), ← Nat.add_assoc]; exact hArcC.2.2.symm
  have hkB2 : ownerStep D 2 cd.kPrev = cd.kNext := hArcC.2.1.trans hArcC.2.2.symm
  have hOA : ctx.outerLbl uA =
      if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt := by
    by_cases ht0 : t = 0
    · have hu : uA = ⟨cum0 % B0, Nat.mod_lt _ ctx.hB0⟩ := Fin.ext (by simp [uA, ht0]); rw [hu]; exact (ctx.hOutL k hk).trans (by simp [ht0, (hEntry.2.1 (by omega)).1])
    · have h1 := ctx.hOutIn k hk t (by omega) htG; change ctx.outerLbl uA = _ at h1; rw [h1]; simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte]; exact (hEntry.2.2 (t - 1) (by omega)).symm
  have hOB : ctx.outerLbl uB =
      if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt := by
    by_cases htg : t + 1 = g
    · have hu : uB = ⟨(cum0 + g) % B0, Nat.mod_lt _ ctx.hB0⟩ := Fin.ext (by simp [uB, htg]); rw [hu]; exact (ctx.hOutR k hk).trans (by simp [hgEq, htg, (hEntry.2.1 (by omega)).2])
    · have h1 := ctx.hOutIn k hk (t + 1) (by omega) (by show t + 1 < g; omega); change ctx.outerLbl uB = _ at h1; rw [h1]; simp only [hgEq, beq_false_of_ne htg, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rw [← hgEq]; exact (hEntry.2.2 t (by omega)).symm
  have hWOO := ctx.hWOO uA
  change let uN : Fin B0 := ⟨(uA.val + 1) % B0, Nat.mod_lt _ ctx.hB0⟩
    let isCut := decide (ctx.bndNode uA.val = cd.kPrev)
    let ek := if isCut then .ooCut (ctx.outerLbl uA) (ctx.outerLbl uN)
              else .oo (ctx.outerLbl uA) (ctx.outerLbl uN)
    ctx.W.lx (D.boundary.owner (ctx.bndNode uA.val), D.boundary.owner (ctx.bndNode uN.val)) = (bg.T.lxInt ek : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (D.boundary.owner (ctx.bndNode uA.val), D.boundary.owner (ctx.bndNode uN.val)) = (bg.T.leInt ek : ℝ) / (cert.den : ℝ) at hWOO
  dsimp only at hWOO
  rw [← huBN, huBNVal, hkAEq, hkBEq, hOA, hOB] at hWOO
  have hWOO' : ctx.W.lx (D.boundary.owner cd.kPrev, D.boundary.owner cd.kNext) = (bg.T.lxInt (.ooCut (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (D.boundary.owner cd.kPrev, D.boundary.owner cd.kNext) =
        (bg.T.leInt (.ooCut (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)) : ℝ) /
          (cert.den : ℝ) := by
    simpa using hWOO
  have hWSOA := ctx.hWSO k hk t (Nat.le_of_lt haCutLt); have hWSOB := ctx.hWSO k hk (t + 1) (Nat.succ_le_of_lt haCutLt)
  have htagA : (if t == 0 then D2SoTag.soL else if t == g then .soR else .soIn) =
      (if t == 0 then D2SoTag.soL else .soIn) := by
    by_cases h0 : t = 0 <;> simp [h0, beq_false_of_ne (by omega : t ≠ g)]
  have htagB : (if t + 1 == 0 then D2SoTag.soL else if t + 1 == g then .soR else .soIn) =
      (if t + 1 == g then D2SoTag.soR else .soIn) := by simp
  have hsCut' : s = cd.sCut := hsCut
  have hWpS : ctx.W.p cd.sCut = (bg.T.pInt (svOf secTag xyOn sig) : ℝ) / (cert.den : ℝ) := by rw [← hsCut', hEntry.1]; exact ctx.hWpRim k hk
  have hWpA := ctx.hWpOut uA; rw [hkAEq, hOA] at hWpA; have hWpB := ctx.hWpOut uB; rw [hkBEq, hOB] at hWpB
  have hLxA : ctx.W.lx (cd.sCut, D.boundary.owner cd.kPrev) = (bg.T.lxInt (soKey (svOf secTag xyOn sig) (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt)
        (if t == 0 then .soL else .soIn) sig.g) : ℝ) / (cert.den : ℝ) := by
    have h := hWSOA.1
    change ctx.W.lx (s, D.boundary.owner (ctx.bndNode uA.val)) = (bg.T.lxInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uA) (if t == 0 then .soL else if t == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hsCut', hkAEq, hOA, ← hEntry.1, htagA, ← hgEq] at h; exact h
  have hLeA : ctx.W.le (cd.sCut, D.boundary.owner cd.kPrev) = (bg.T.leInt (soKey (svOf secTag xyOn sig) (if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt)
        (if t == 0 then .soL else .soIn) sig.g) : ℝ) / (cert.den : ℝ) := by
    have h := hWSOA.2
    change ctx.W.le (s, D.boundary.owner (ctx.bndNode uA.val)) = (bg.T.leInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uA) (if t == 0 then .soL else if t == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hsCut', hkAEq, hOA, ← hEntry.1, htagA, ← hgEq] at h; exact h
  have hLxB : ctx.W.lx (D.boundary.owner cd.kNext, cd.sCut) = - ((bg.T.lxInt (soKey (svOf secTag xyOn sig) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)
        (if t + 1 == sig.g then .soR else .soIn) sig.g) : ℝ) / (cert.den : ℝ)) := by
    rw [show (D.boundary.owner cd.kNext, cd.sCut) = (cd.sCut, D.boundary.owner cd.kNext).swap from rfl, ctx.W.lx_antisymm]; have h := hWSOB.1
    change ctx.W.lx (s, D.boundary.owner (ctx.bndNode uB.val)) = (bg.T.lxInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uB) (if t + 1 == 0 then .soL else if t + 1 == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hsCut', hkBEq, hOB, ← hEntry.1, htagB, ← hgEq] at h; exact congrArg Neg.neg h
  have hLeB : ctx.W.le (D.boundary.owner cd.kNext, cd.sCut) = - ((bg.T.leInt (soKey (svOf secTag xyOn sig) (if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt)
        (if t + 1 == sig.g then .soR else .soIn) sig.g) : ℝ) / (cert.den : ℝ)) := by
    rw [show (D.boundary.owner cd.kNext, cd.sCut) = (cd.sCut, D.boundary.owner cd.kNext).swap from rfl, ctx.W.le_antisymm]; have h := hWSOB.2
    change ctx.W.le (s, D.boundary.owner (ctx.bndNode uB.val)) = (bg.T.leInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uB) (if t + 1 == 0 then .soL else if t + 1 == g then .soR else .soIn) g) : ℝ) / (cert.den : ℝ) at h
    rw [hsCut', hkBEq, hOB, ← hEntry.1, htagB, ← hgEq] at h; exact congrArg Neg.neg h
  have hcm := hCutMem _ (List.getElem_mem hcLt); have hfBackVal : cd.fBack.val = {cd.sCut, D.boundary.owner cd.kPrev, D.boundary.owner cd.kNext} := cd.fBack_val.trans finset_triple_perm.2.2.2.1
  have hfBackDir : (cd.sCut, D.boundary.owner cd.kPrev) ∈ directedEdges (positiveTriangle cd.fBack) := by rw [cd.fBack_dir]; simp
  have hF := symFace_dual_le_bound hT hOMatch hbi ctx.W cd.fBack hfBackVal hfBackDir (spFan.cutOpts[aCut.val]'hcLt).2.2.1 hcm.1 (by rw [hcutEqC]; exact hWpS) (by rw [hcutEqC]; exact hWpA.1) (by rw [hcutEqC]; exact hWpB.1) (by rw [hcutEqC, hWOO'.1, cornerBaseLx_ek_pos]) (by rw [hcutEqC, hLxB, cornerBaseLx_ek_neg]) (by rw [hcutEqC, hLxA, cornerBaseLx_ek_pos]) (by rw [hcutEqC, hWOO'.2, cornerBaseLe_ek_pos])
    (by rw [hcutEqC, hLeB, cornerBaseLe_ek_neg])
    (by rw [hcutEqC, hLeA, cornerBaseLe_ek_pos])
  have hZeroShifts : (spFan.cutOpts[aCut.val]'hcLt).2.2.2.lShift = 0 ∧ (spFan.cutOpts[aCut.val]'hcLt).2.2.2.f1iShift = 0 ∧ (spFan.cutOpts[aCut.val]'hcLt).2.2.2.f1jShift = 0 ∧ (spFan.cutOpts[aCut.val]'hcLt).2.2.1.c1.gamLx = 0 ∧
      (spFan.cutOpts[aCut.val]'hcLt).2.2.1.c2.gamLx = 0 := by
    rw [hcutEqC]
    cases endRole with
    | none => simp [hgLcZ, hGamZero.2.2.2.2.2.2.1]
    | some isY => simp [hGamZero.2.2.1, hGamZero.2.2.2.2.2.1, hGamZero.2.2.2.2.2.2.2.1]
  have hC := symBndCut_dual_le_bound hT cd hOMatch hbi ctx.W (spFan.cutOpts[aCut.val]'hcLt).2.2.2 hcm.2 hZeroShifts.1 hZeroShifts.2.1 hZeroShifts.2.2.1 ctx.hWL (by rw [hcutEqC]; exact hWpA.1) (by rw [hcutEqC, hkB2]; exact hWpB.1) (by rw [hcutEqC, hkB2]; exact hWOO'.1) (by rw [hcutEqC, hkB2]; exact hWOO'.2) (by rw [hcutEqC]; exact hWpA.2.1) (by rw [hcutEqC, hkB2]; exact hWpB.2.1) (by rw [hcutEqC]; exact hWpA.2.2)
    (by rw [hcutEqC, hkB2]; exact hWpB.2.2)
  dsimp only at hF
  have hc0z : (spFan.cutOpts[aCut.val]'hcLt).2.2.1.c0.gamLx = 0 := by rw [hcutEqC]
  have hie0 : cornerIlam cert.den bg.T (spFan.cutOpts[aCut.val]'hcLt).2.2.1.c0 = 0 := by rw [hcutEqC]; rfl
  have hie1 : cornerIlam cert.den bg.T (spFan.cutOpts[aCut.val]'hcLt).2.2.1.c1 = 0 := by rw [hcutEqC]; rfl
  have hie2 : cornerIlam cert.den bg.T (spFan.cutOpts[aCut.val]'hcLt).2.2.1.c2 = 0 := by rw [hcutEqC]; rfl
  rw [hZeroShifts.2.2.2.1, hZeroShifts.2.2.2.2, hc0z, hie0, hie1, hie2] at hF; dsimp only [oc, d2PhysicalOracleCert_of_certifiedK2]; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hF; linarith

private theorem sooFan_dual_le_oracle (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (e0 e1 : D2EndState)
    (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) (k : Nat) (hk : k < (extractCentralPatchData D hT hCore).size) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool) (hEntry :
      let b := (cert.bucketDPs[bi]'hbi).bucket; let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1)); let ent := allEntries[k]'(ctx.hLen.symm ▸ hk)
      sig = ent.sig ∧ (1 ≤ sig.g → oL = ent.oL ∧ oR = ent.oR) ∧
      (∀ pos, pos + 1 < sig.g → o3Label (hasSecTag cert.flags) (hasKeepO3Gb cert.flags) sig.g pos sig.isTip gbp gbn sig.sjt sig.pt = ent.oIn pos))
    (hgLc0 : e1Flag = true → gLc = 0) (hFaceMem : ∀ sf ∈ (buildD2SooFan cert bi (cert.bucketDPs[bi]'hbi).bucket sig oL oR gbp gbn gLc endRole firstRad).faces, D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket sf) (hBndMem : ∀ sb ∈ (buildD2SooFan cert bi (cert.bucketDPs[bi]'hbi).bucket sig oL oR gbp gbn gLc endRole firstRad).bnds, D2BucketGenOrdBndMem cert bi (cert.bucketDPs[bi]'hbi).bucket sb)
    (hCutMem : ∀ c ∈ (buildD2SooFan cert bi (cert.bucketDPs[bi]'hbi).bucket sig oL oR gbp gbn gLc endRole firstRad).cutOpts, D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket c.2.2.1 ∧ D2BucketGenCutBndMem cert bi (cert.bucketDPs[bi]'hbi).bucket c.2.2.2) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let s := P.vertex (rimIdx k); let g := physicalEffFan D hT hCore hBnd s; let cum0 := ∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j)); let spFan := buildD2SooFan cert bi b sig oL oR gbp gbn gLc endRole firstRad; let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, s ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut) → (∑ kE ∈ shellBoundaryEdges D s, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + fanGamShift D ctx.bndNode cert bi b s cum0 g gLc endRole firstRad ≤ ((spFan.faces.map bg.faceSlot).map oc.faceVal).sum + ((spFan.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      s = cd.sCut →
      ∃ hc : aCut.val < spFan.cutOpts.length,
        let c := spFan.cutOpts[aCut.val]'hc
        (∑ kE ∈ shellBoundaryEdges D s, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) +
        (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) ≤ ((spFan.faces.map bg.faceSlot).map oc.faceVal).sum - oc.faceVal (bg.faceSlot c.1) + oc.faceVal (bg.faceSlot c.2.2.1) + (((spFan.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum -
            oc.bndOrdVal (bg.bndOrdSlot c.2.1) + oc.bndCutVal (bg.bndCutSlot c.2.2.2))) := by
  intro P b bg iX rimIdx s g cum0 spFan oc; let B0 := D.B - if e1Flag then 1 else 0; have hgEq : sig.g = g := hEntry.1 ▸ ctx.hSigG k hk
  have hgLtB0 : g < B0 := by
    have hs : s ∈ ShellSites D := centralPatch_vertex_mem_shell P (rimIdx k); rw [S.shellSites_eq_union.1, ← S.deepShellSites_eq_union] at hs; have hlt := hGen.gMax_lt_B0
    have hB0Eq : cert.B - (if cert.e1Flag then 1 else 0) = B0 := by rw [hB, he1]
    rw [hB0Eq] at hlt
    rcases Finset.mem_union.mp hs with hDS | hPS
    · have := hgMaxCore _ hDS; omega
    · have := hgMaxTip _ hPS; omega
  have hspLen := buildD2SooFan_spec cert bi b sig oL oR gbp gbn gLc endRole firstRad
  constructor
  · intro hOrdCase
    have hMapF : ((spFan.faces.map bg.faceSlot).map oc.faceVal).sum = ∑ t ∈ Finset.range g,
          if h : t < g then oc.faceVal (bg.faceSlot (spFan.faces[t]'(by rw [hspLen.1, hgEq]; exact h))) else 0 := by
      rw [List.map_map]; exact list_map_sum_eq_finset_range_of_len spFan.faces (hspLen.1.trans hgEq) (oc.faceVal ∘ bg.faceSlot)
    have hMapB : ((spFan.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum = ∑ t ∈ Finset.range g,
          if h : t < g then oc.bndOrdVal (bg.bndOrdSlot (spFan.bnds[t]'(by rw [hspLen.2.1, hgEq]; exact h))) else 0 := by
      rw [List.map_map]; exact list_map_sum_eq_finset_range_of_len spFan.bnds (hspLen.2.1.trans hgEq) (oc.bndOrdVal ∘ bg.bndOrdSlot)
    have hShSum : (∑ kE ∈ shellBoundaryEdges D s, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) = ∑ t ∈ Finset.range g, (dualFaceWeight ctx.W (boundaryEdgeFace D (ctx.bndNode (cum0 + t))) +
           dualBoundaryWeight ctx.W (ctx.bndNode (cum0 + t))) := by
      let a := supIdx P ((finRotate P.size).symm (rimIdx k))
      have hImg : shellBoundaryEdges D s = Finset.univ.image (fun t : Fin g => ownerStep D t.val a) := by
        cases e1Flag with
        | false =>
          exact (clean_outer_fan_structure D hT hCore P hBnd (rimIdx k)).2.2.1
        | true =>
          have hne : s ≠ (extractSingleEarCutData D hT hCore P hBnd).sCut := (hOrdCase.resolve_left (by simp)) rfl; exact ((singleEar_outer_fan_structure D P (extractSingleEarCutData D hT hCore P hBnd) (rimIdx k)).2.1 hne).2.2
      have hgLtDB : g < D.B := by
        have : B0 ≤ D.B := Nat.sub_le _ _; omega
      have hInj : Function.Injective (fun t : Fin g => ownerStep D t.val a) := fun t1 t2 h =>
        Fin.ext (ownerStep_inj_lt D a (lt_trans t1.isLt hgLtDB) (lt_trans t2.isLt hgLtDB) h)
      rw [hImg, Finset.sum_image (fun _ _ _ _ h => hInj h), Fin.sum_univ_eq_sum_range (fun t => dualFaceWeight ctx.W (boundaryEdgeFace D (ownerStep D t a)) + dualBoundaryWeight ctx.W (ownerStep D t a)) g]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htLt : t < g := Finset.mem_range.mp ht
      have hStepEq : ownerStep D t a = ctx.bndNode (cum0 + t) := by
        have ha' := ctx.hRimArc k hk t htLt
        cases e1Flag with
        | false => exact ha'.1
        | true =>
          have hne : s ≠ (extractSingleEarCutData D hT hCore P hBnd).sCut := (hOrdCase.resolve_left (by simp)) rfl; exact (ha'.1 hne).1
      rw [hStepEq]
    unfold fanGamShift; rw [hShSum, hMapF, hMapB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have htLt : t < g := Finset.mem_range.mp ht; simp only [htLt, ↓reduceDIte]; have ha' := ctx.hRimArc k hk t htLt
    cases e1Flag with
    | false =>
      have hAp := (clean_outer_fan_structure D hT hCore P hBnd (rimIdx k)).2.1 t htLt; rw [ha'.1] at hAp
      obtain ⟨_, _, hle⟩ := sooFan_ordSlot_le D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi e0 e1 ctx k hk sig oL oR gbp gbn gLc endRole firstRad hEntry hFaceMem hBndMem t htLt ha'.2 hAp (fun h => by cases h)
      exact hle
    | true =>
      have hne : s ≠ (extractSingleEarCutData D hT hCore P hBnd).sCut := (hOrdCase.resolve_left (by simp)) rfl; have hSF := ((singleEar_outer_fan_structure D P (extractSingleEarCutData D hT hCore P hBnd) (rimIdx k)).2.1 hne).2.1 t htLt; rw [(ha'.1 hne).1] at hSF
      obtain ⟨_, _, hle⟩ := sooFan_ordSlot_le D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi e0 e1 ctx k hk sig oL oR gbp gbn gLc endRole firstRad hEntry hFaceMem hBndMem t htLt (ha'.1 hne).2 hSF.2 (fun _ hEq => by
          have hOrd := hSF.1; rw [(extractSingleEarCutData D hT hCore P hBnd).ordBnd_eq, hEq] at hOrd
          exact (Finset.mem_erase.mp hOrd).1 rfl)
      exact hle
  · intro hT1 cd aCut hsCut; subst hT1; have hE1Cert : cert.e1Flag = true := he1; have hGamEmpty : cert.gamEntries.isEmpty = true := hGen.gam_empty_of_e1 hE1Cert; have hGamZero := gam_shifts_zero_of_empty cert bi b hGamEmpty; have hgLcZ : gLc = 0 := hgLc0 rfl
    have haCutLt : aCut.val < g := by dsimp only [g]; rw [hsCut]; exact aCut.isLt
    obtain ⟨hcLt, hCutSlot⟩ := sooFan_cutSlot_le D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hE1Cert e0 e1 ctx k hk sig oL oR gbp gbn gLc endRole firstRad hEntry hgLcZ hCutMem hsCut
    refine ⟨hcLt, ?_⟩
    have hgetCut := buildD2SooFan_getElem cert bi b sig oL oR gbp gbn gLc endRole firstRad (hgEq.symm ▸ haCutLt); obtain ⟨⟨hfLtC, hfEqC⟩, ⟨hbLtC, hbEqC⟩, hcutC⟩ := hgetCut; obtain ⟨_, hcutEqC⟩ := hcutC hE1Cert; let a := supIdx P ((finRotate P.size).symm (rimIdx k)); have hSE := (singleEar_outer_fan_structure D P cd (rimIdx k)).2.2 hsCut; obtain ⟨aCut', hkPrev', _, hOrdAll', hShEq'⟩ := hSE; change Fin g at aCut'
    have hg1LtDB : g + 1 < D.B := by
      have hB0Eq : B0 = D.B - 1 := rfl; omega
    have haCutEq : aCut'.val = aCut.val := by
      have h1 : ownerStep D aCut.val a = cd.kPrev := by
        have hsp := physSingleEarCutPos_spec D hT hCore hBnd; have hiEq : (exists_unique_rimIdx P cd.sCut_shell).choose = rimIdx k := P.vertex.injective ((exists_unique_rimIdx P cd.sCut_shell).choose_spec.1.trans hsCut.symm); simpa only [a, hiEq] using hsp.1
      have hlt1 : aCut'.val < D.B := by have := aCut'.isLt; omega
      have hlt2 : aCut.val < D.B := by omega
      exact ownerStep_inj_lt D a hlt1 hlt2 (hkPrev'.trans h1.symm)
    have hInjCut : Function.Injective (fun t : Fin g =>
        ownerStep D (if t.val < aCut'.val then t.val else t.val + 1) a) := by
      intro t1 t2 h
      have h1 : (if t1.val < aCut'.val then t1.val else t1.val + 1) < D.B := by
        have := t1.isLt; split_ifs <;> omega
      have h2 : (if t2.val < aCut'.val then t2.val else t2.val + 1) < D.B := by
        have := t2.isLt; split_ifs <;> omega
      have heq := ownerStep_inj_lt D a h1 h2 h
      apply Fin.ext; by_cases c1 : t1.val < aCut'.val <;> by_cases c2 : t2.val < aCut'.val <;>
        simp [c1, c2] at heq <;> omega
    have hShEqG : shellBoundaryEdges D s = ((Finset.univ : Finset (Fin g)).erase aCut').image
          (fun t : Fin g => ownerStep D (if t.val < aCut'.val then t.val else t.val + 1) a) := hShEq'
    have hShSum : (∑ kE ∈ shellBoundaryEdges D s, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) = ∑ t ∈ (Finset.univ : Finset (Fin g)).erase aCut', (dualFaceWeight ctx.W (boundaryEdgeFace D (ctx.bndNode (cum0 + t.val))) +
           dualBoundaryWeight ctx.W (ctx.bndNode (cum0 + t.val))) := by
      rw [hShEqG, Finset.sum_image (fun _ _ _ _ h => hInjCut h)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t.val ≠ aCut.val := by intro hEq; exact (Finset.mem_erase.mp ht).1 (Fin.ext (hEq.trans haCutEq.symm))
      have hStepEq := (((ctx.hRimArc k hk t.val t.isLt).2 hsCut).2 hne).1; rw [haCutEq]; rw [hStepEq]
    have hMapF : ((spFan.faces.map bg.faceSlot).map oc.faceVal).sum =
        ∑ t : Fin g, oc.faceVal (bg.faceSlot (spFan.faces[t.val]'(by rw [hspLen.1, hgEq]; exact t.isLt))) := by
      rw [List.map_map, list_map_sum_eq_finset_range_of_len spFan.faces (hspLen.1.trans hgEq) (oc.faceVal ∘ bg.faceSlot), ← Fin.sum_univ_eq_sum_range (fun t => if h : t < g then (oc.faceVal ∘ bg.faceSlot) (spFan.faces[t]'((hspLen.1.trans hgEq).symm ▸ h)) else 0) g]
      refine Finset.sum_congr rfl fun t _ => by simp only [t.isLt, ↓reduceDIte, Function.comp_apply]
    have hMapB : ((spFan.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum =
        ∑ t : Fin g, oc.bndOrdVal (bg.bndOrdSlot (spFan.bnds[t.val]'(by rw [hspLen.2.1, hgEq]; exact t.isLt))) := by
      rw [List.map_map, list_map_sum_eq_finset_range_of_len spFan.bnds (hspLen.2.1.trans hgEq) (oc.bndOrdVal ∘ bg.bndOrdSlot), ← Fin.sum_univ_eq_sum_range (fun t => if h : t < g then (oc.bndOrdVal ∘ bg.bndOrdSlot) (spFan.bnds[t]'((hspLen.2.1.trans hgEq).symm ▸ h)) else 0) g]
      refine Finset.sum_congr rfl fun t _ => by simp only [t.isLt, ↓reduceDIte, Function.comp_apply]
    have hEraseF := Finset.add_sum_erase (Finset.univ : Finset (Fin g)) (fun t : Fin g => oc.faceVal (bg.faceSlot (spFan.faces[t.val]'(by rw [hspLen.1, hgEq]; exact t.isLt)))) (Finset.mem_univ aCut'); have hEraseB := Finset.add_sum_erase (Finset.univ : Finset (Fin g)) (fun t : Fin g => oc.bndOrdVal (bg.bndOrdSlot (spFan.bnds[t.val]'(by rw [hspLen.2.1, hgEq]; exact t.isLt)))) (Finset.mem_univ aCut')
    have hOrdFMatch : (spFan.cutOpts[aCut.val]'hcLt).1 =
        spFan.faces[aCut'.val]'(by rw [hspLen.1, hgEq]; exact aCut'.isLt) := by
      have h1 : (spFan.cutOpts[aCut.val]'hcLt).1 = spFan.faces[aCut.val]'hfLtC := by rw [hcutEqC, ← hfEqC]
      have hfin : (⟨aCut.val, haCutLt⟩ : Fin g) = aCut' := Fin.ext haCutEq.symm; rw [h1]; exact congrArg (fun idx : Fin g => spFan.faces[idx.val]'(by rw [hspLen.1, hgEq]; exact idx.isLt)) hfin
    have hOrdBMatch : (spFan.cutOpts[aCut.val]'hcLt).2.1 =
        spFan.bnds[aCut'.val]'(by rw [hspLen.2.1, hgEq]; exact aCut'.isLt) := by
      have h1 : (spFan.cutOpts[aCut.val]'hcLt).2.1 = spFan.bnds[aCut.val]'hbLtC := by rw [hcutEqC, ← hbEqC]
      have hfin : (⟨aCut.val, haCutLt⟩ : Fin g) = aCut' := Fin.ext haCutEq.symm; rw [h1]; exact congrArg (fun idx : Fin g => spFan.bnds[idx.val]'(by rw [hspLen.2.1, hgEq]; exact idx.isLt)) hfin
    have hRemLe : (∑ t ∈ (Finset.univ : Finset (Fin g)).erase aCut', (dualFaceWeight ctx.W (boundaryEdgeFace D (ctx.bndNode (cum0 + t.val))) + dualBoundaryWeight ctx.W (ctx.bndNode (cum0 + t.val)))) ≤ (∑ t ∈ (Finset.univ : Finset (Fin g)).erase aCut', oc.faceVal (bg.faceSlot (spFan.faces[t.val]'(by rw [hspLen.1, hgEq]; exact t.isLt)))) + (∑ t ∈ (Finset.univ : Finset (Fin g)).erase aCut',
          oc.bndOrdVal (bg.bndOrdSlot (spFan.bnds[t.val]'(by rw [hspLen.2.1, hgEq]; exact t.isLt)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht => ?_
      have hne' : t ≠ aCut' := (Finset.mem_erase.mp ht).1; have hne : t.val ≠ aCut.val := fun hEq => hne' (Fin.ext (hEq.trans haCutEq.symm)); have hArc := ((ctx.hRimArc k hk t.val t.isLt).2 hsCut).2 hne; have hSF := hOrdAll' t hne'
      dsimp only at hSF
      rw [haCutEq, hArc.1] at hSF
      obtain ⟨_, _, hSlot⟩ := sooFan_ordSlot_le D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi e0 e1 ctx k hk sig oL oR gbp gbn gLc endRole firstRad hEntry hFaceMem hBndMem t.val t.isLt hArc.2 hSF.2 (fun _ hEq => by
          have hOrd := hSF.1; rw [cd.ordBnd_eq, hEq] at hOrd
          exact (Finset.mem_erase.mp hOrd).1 rfl)
      have hZ : (let (gl1, gl2) := match endRole with | none => (0, 0) | some isY => gamSoPortShiftsQ cert bi isY g t.val
        let (gLb, gf1i, gf1j) := match endRole with
          | none => (gLc, if t.val == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
          | some isY => let (ri, rj) := gamPortRadShiftsQ cert bi b isY g t.val; (gamPortArcLShiftQ cert bi isY t.val, ri, rj)
        (gl1 : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (cum0 + t.val + 1))) s +
        (gl2 : ℝ) * normSq D s (D.boundary.owner (ctx.bndNode (cum0 + t.val))) +
        (gLb : ℝ) * scaledPolarGap D (ctx.bndNode (cum0 + t.val)) +
        (gf1i : ℝ) * scaledNormRadius D (D.boundary.owner (ctx.bndNode (cum0 + t.val))) -
        (gf1j : ℝ) * scaledNormRadius D (D.boundary.owner (ctx.bndNode (cum0 + t.val + 1)))) = 0 := by
        cases endRole with
        | none => simp [hgLcZ, hGamZero.2.2.2.2.2.2.1]
        | some isY => simp [hGamZero.2.2.1, hGamZero.2.2.2.2.2.1, hGamZero.2.2.2.2.2.2.2.1]
      linarith
    dsimp only
    rw [hShSum, hMapF, hMapB, ← hEraseF, ← hEraseB, hOrdFMatch, hOrdBMatch]; linarith

private noncomputable def sddGamShift (D : RadialStrictVoronoiCover 30 radius)
    (bridge : TwoDeepBridge D) (cert : D2BundleCert) (bi : Nat) : ℝ :=
  let (gx0, gx1, gx2) := gamSddShiftsQ cert bi false; let (gy0, gy1, gy2) := gamSddShiftsQ cert bi true
  (gx0 : ℝ) * normSq D bridge.d0 bridge.d1 +
  (gx1 : ℝ) * normSq D bridge.d1 bridge.pX +
  (gx2 : ℝ) * normSq D bridge.pX bridge.d0 +
  (gy0 : ℝ) * normSq D bridge.d1 bridge.d0 +
  (gy1 : ℝ) * normSq D bridge.d0 bridge.pY +
  (gy2 : ℝ) * normSq D bridge.pY bridge.d1

private theorem base_sdd_dual_le_oracle (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (e0 e1 : D2EndState) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) :
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    dualFaceWeight ctx.W bridge.fX + dualFaceWeight ctx.W bridge.fY + sddGamShift D bridge cert bi ≤
      (((buildD2BaseSddFaces cert bi b).map bg.faceSlot).map oc.faceVal).sum := by
  intro b bg oc; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd; have ha0 := S.a0_ge_two; have ha1 := S.a1_ge_two
  let r00 : Fin S.a0 := ⟨0, by omega⟩
  let r10 : Fin S.a1 := ⟨0, by omega⟩
  have h0Len : 0 < (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
      (physCh0 D hT S hCore hPockets hBnd) e1 e0 r00).length := by
    rw [stepRimEntries_length]; omega
  have h1Len : 0 < (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
      (physCh1 D hT S hCore hPockets hBnd) e0 e1 r10).length := by
    rw [stepRimEntries_length]; omega
  obtain ⟨hltX, hgetX⟩ := ctx.hGet0 r00 0 h0Len; obtain ⟨hltY, hgetY⟩ := ctx.hGet1 r10 0 h1Len; rw [stepRimEntries_get0] at hgetX hgetY
  have hoffX : rimOff0 S hCore hPockets r00.val + 0 = 0 := by simp [r00, rimOff0_zero]
  have hoffY : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r10.val + 0 =
      rimOff0 S hCore hPockets S.a0 := by simp [r10, rimOff1_zero]
  have hWpX : ctx.W.p bridge.pX = (bg.T.pInt (svOf (hasSecTag cert.flags) (d2XyOn cert.flags b)
        ⟨if d2XyOn cert.flags b then 11 else 1, b.gX, false, 0, 0⟩) : ℝ) / (cert.den : ℝ) := by
    have h := ctx.hWpRim 0 (hoffX ▸ hltX)
    have hv : (extractCentralPatchData D hT hCore).vertex ((finRotate _)^[0]
        (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by omega⟩).iStart) = bridge.pX := hcyc.1
    rw [hv] at h; rw [h]; congr 3
    have hsig : ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0) ++ (List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1))[0]'(ctx.hLen.symm ▸ (hoffX ▸ hltX)) = stepRimCoreEntry cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0 r00 := by
      simpa only [hoffX] using hgetX
    rw [hsig]; unfold stepRimCoreEntry; simp only [r00, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; rfl
  have hWpY : ctx.W.p bridge.pY = (bg.T.pInt (svOf (hasSecTag cert.flags) (d2XyOn cert.flags b)
        ⟨if d2XyOn cert.flags b then 12 else 1, b.gY, false, 0, 0⟩) : ℝ) / (cert.den : ℝ) := by
    have h := ctx.hWpRim (rimOff0 S hCore hPockets S.a0) (hoffY ▸ hltY)
    have hv : (extractCentralPatchData D hT hCore).vertex ((finRotate _)^[rimOff0 S hCore hPockets S.a0]
        (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by omega⟩).iStart) = bridge.pY := by
      rw [← hcyc.2.2.2.1]; exact hcyc.2.1
    rw [hv] at h; rw [h]; congr 3
    have hsig : ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0) ++ (List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1))[rimOff0 S hCore hPockets S.a0]'(ctx.hLen.symm ▸ (hoffY ▸ hltY)) =
        stepRimCoreEntry cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1 r10 := by
      simpa only [hoffY] using hgetY
    rw [hsig]; unfold stepRimCoreEntry; simp only [r10, ↓reduceDIte, ↓reduceIte]; rfl
  have hfXVal : bridge.fX.val = {bridge.pX, bridge.d0, bridge.d1} := by rw [bridge.fX_val]; ext z; simp; tauto
  have hfXDir : (bridge.pX, bridge.d0) ∈ directedEdges (positiveTriangle bridge.fX) := by rw [directedEdges_of_pair D bridge.fX_val bridge.d0_dir]; simp
  have hfYVal : bridge.fY.val = {bridge.pY, bridge.d1, bridge.d0} := by rw [bridge.fY_val]; ext z; simp; tauto
  have hfYDir : (bridge.pY, bridge.d1) ∈ directedEdges (positiveTriangle bridge.fY) := by
    have hYv : bridge.fY.val = {bridge.d1, bridge.d0, bridge.pY} := by rw [bridge.fY_val]; ext z; simp; tauto
    rw [directedEdges_of_pair D hYv bridge.d1_dir]; simp
  have hMemX : D2BucketGenFaceMem cert bi b ⟨⟨svOf (hasSecTag cert.flags) (d2XyOn cert.flags b) ⟨if d2XyOn cert.flags b then 11 else 1, b.gX, false, 0, 0⟩, none, 0, none, 0, (gamSddShiftsQ cert bi false).1⟩, ⟨.deep (b.a0 + 2), some (.sd .sdL (b.a1 + 2)), -1, none, 0, (gamSddShiftsQ cert bi false).2.1⟩, ⟨.deep (b.a1 + 2), some (.sd .sdR (b.a0 + 2)), 1, none, 0, (gamSddShiftsQ cert bi false).2.2⟩⟩ :=
    Or.inl (by unfold buildD2BaseSddFaces; simp)
  have hMemY : D2BucketGenFaceMem cert bi b ⟨⟨svOf (hasSecTag cert.flags) (d2XyOn cert.flags b) ⟨if d2XyOn cert.flags b then 12 else 1, b.gY, false, 0, 0⟩, none, 0, none, 0, (gamSddShiftsQ cert bi true).1⟩, ⟨.deep (b.a1 + 2), some (.sd .sdL (b.a0 + 2)), -1, none, 0, (gamSddShiftsQ cert bi true).2.1⟩, ⟨.deep (b.a0 + 2), some (.sd .sdR (b.a1 + 2)), 1, none, 0, (gamSddShiftsQ cert bi true).2.2⟩⟩ :=
    Or.inl (by unfold buildD2BaseSddFaces; simp)
  have hFX := symFace_dual_le_bound hT hOMatch hbi ctx.W bridge.fX hfXVal hfXDir _ hMemX hWpX ctx.hWpD0 ctx.hWpD1 (by simp [cornerBaseLx, ctx.hWDD.1]) (by
      rw [show (bridge.d1, bridge.pX) = (bridge.pX, bridge.d1).swap from rfl, ctx.W.lx_antisymm, ctx.hWSD.2.2.2.2.1.1]
      dsimp only [cornerBaseLx]; push_cast; ring)
    (by rw [ctx.hWSD.1.1]; dsimp only [cornerBaseLx]; push_cast; ring)
    (by simp [cornerBaseLe, ctx.hWDD.2])
    (by
      rw [show (bridge.d1, bridge.pX) = (bridge.pX, bridge.d1).swap from rfl, ctx.W.le_antisymm, ctx.hWSD.2.2.2.2.1.2]
      dsimp only [cornerBaseLe]; push_cast; ring)
    (by rw [ctx.hWSD.1.2]; dsimp only [cornerBaseLe]; push_cast; ring)
  have hFY := symFace_dual_le_bound hT hOMatch hbi ctx.W bridge.fY hfYVal hfYDir _ hMemY hWpY ctx.hWpD1 ctx.hWpD0 (by
      rw [show (bridge.d1, bridge.d0) = (bridge.d0, bridge.d1).swap from rfl, ctx.W.lx_antisymm, ctx.hWDD.1]
      simp [cornerBaseLx])
    (by
      rw [show (bridge.d0, bridge.pY) = (bridge.pY, bridge.d0).swap from rfl, ctx.W.lx_antisymm, ctx.hWSD.2.1.1]
      dsimp only [cornerBaseLx]; push_cast; ring)
    (by rw [ctx.hWSD.2.2.2.1.1]; dsimp only [cornerBaseLx]; push_cast; ring)
    (by
      rw [show (bridge.d1, bridge.d0) = (bridge.d0, bridge.d1).swap from rfl, ctx.W.le_antisymm, ctx.hWDD.2]
      simp [cornerBaseLe])
    (by
      rw [show (bridge.d0, bridge.pY) = (bridge.pY, bridge.d0).swap from rfl, ctx.W.le_antisymm, ctx.hWSD.2.1.2]
      dsimp only [cornerBaseLe]; push_cast; ring)
    (by rw [ctx.hWSD.2.2.2.1.2]; dsimp only [cornerBaseLe]; push_cast; ring)
  simp only [buildD2BaseSddFaces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; dsimp only [cornerIlam, sddGamShift, oc, d2PhysicalOracleCert_of_certifiedK2] at hFX hFY ⊢; simp only [zero_mul, sub_zero] at hFX hFY; linarith

/-! ### Section 4b.5: Non-Fan `C2`/`C4`/`C6` Step K2 Bounds & Port-Fan Wrappers -/

private theorem step_c2_nonFan_le {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert} {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} (hbi : bi < cert.bucketDPs.size) (W : GlobalDualWeights D) {u v dSite oR : Fin D.m} {fDss fSso : D.Face} (hfDssVal : fDss.val = {u, v, dSite})
    (hfDssDir : (u, v) ∈ directedEdges (positiveTriangle fDss)) (hfSsoVal : fSso.val = {u, oR, v}) (hfSsoDir : (u, oR) ∈ directedEdges (positiveTriangle fSso)) {sv1 sv2 tau : D2VertLabel} {oRLbl : D2OuterLabel} {ekSd1 ekSd2 ekSo1 ekSo2 : D2EdgeLabel} {eid : D2IeLabel} {glSo1 glSo2 : ℚ} (hWpU : W.p u = ((hGen.bktGen bi hbi).T.pInt sv1 : ℝ) / (cert.den : ℝ))
    (hWpV : W.p v = ((hGen.bktGen bi hbi).T.pInt sv2 : ℝ) / (cert.den : ℝ)) (hWpD : W.p dSite = ((hGen.bktGen bi hbi).T.pInt tau : ℝ) / (cert.den : ℝ)) (hWpO : W.p oR = ((hGen.bktGen bi hbi).T.pInt (.outer oRLbl) : ℝ) / (cert.den : ℝ)) (hLxVD : W.lx (v, dSite) = ((hGen.bktGen bi hbi).T.lxInt ekSd2 : ℝ) / (cert.den : ℝ)) (hLeVD : W.le (v, dSite) = ((hGen.bktGen bi hbi).T.leInt ekSd2 : ℝ) / (cert.den : ℝ))
    (hLxUD : W.lx (u, dSite) = ((hGen.bktGen bi hbi).T.lxInt ekSd1 : ℝ) / (cert.den : ℝ)) (hLeUD : W.le (u, dSite) = ((hGen.bktGen bi hbi).T.leInt ekSd1 : ℝ) / (cert.den : ℝ)) (hLxUO : W.lx (u, oR) = ((hGen.bktGen bi hbi).T.lxInt ekSo1 : ℝ) / (cert.den : ℝ)) (hLeUO : W.le (u, oR) = ((hGen.bktGen bi hbi).T.leInt ekSo1 : ℝ) / (cert.den : ℝ))
    (hLxVO : W.lx (v, oR) = ((hGen.bktGen bi hbi).T.lxInt ekSo2 : ℝ) / (cert.den : ℝ)) (hLeVO : W.le (v, oR) = ((hGen.bktGen bi hbi).T.leInt ekSo2 : ℝ) / (cert.den : ℝ)) (hLxUV : W.lx (u, v) = ((hGen.bktGen bi hbi).T.ilxInt eid : ℝ) / (cert.den : ℝ)) (hLeUV : W.le (u, v) = ((hGen.bktGen bi hbi).T.ileInt eid : ℝ) / (cert.den : ℝ)) (hMemDss : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket
      ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eid, 1, 0⟩⟩)
    (hMemSso : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨sv1, some ekSo2, -1, none, 0, glSo2⟩, ⟨.outer oRLbl, none, 0, some eid, -1, 0⟩, ⟨sv2, some ekSo1, 1, none, 0, glSo1⟩⟩) :
    let bg := hGen.bktGen bi hbi; let oc := d2PhysicalOracleCert_of_certifiedK2 D O; let fDssSym : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eid, 1, 0⟩⟩; let fSsoSym : D2SymFace := ⟨⟨sv1, some ekSo2, -1, none, 0, glSo2⟩, ⟨.outer oRLbl, none, 0, some eid, -1, 0⟩, ⟨sv2, some ekSo1, 1, none, 0, glSo1⟩⟩
    ∃ del : ℝ, 0 ≤ del ∧ dualFaceWeight W fDss + dualFaceWeight W fSso + del + (glSo1 : ℝ) * normSq D u oR + (glSo2 : ℝ) * normSq D oR v ≤ oc.faceVal (bg.faceSlot fDssSym) + oc.faceVal (bg.faceSlot fSsoSym) +
          ((bg.T.ilamInt eid : ℝ) / (cert.den : ℝ)) * Real.pi := by
  intro bg oc fDssSym fSsoSym; have hlam : 0 ≤ (bg.T.ilamInt eid : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg eid) (by exact_mod_cast hGen.den_pos.le)
  have hfSsoVU : (v, u) ∈ directedEdges (positiveTriangle fSso) := by rw [directedEdges_of_pair D hfSsoVal hfSsoDir]; simp
  have hfSsoVal' : fSso.val = {v, u, oR} := by rw [hfSsoVal]; ext z; simp; tauto
  have hCut := delaunay_cut_nonneg D hlam hfDssDir hfSsoVU hfDssVal hfSsoVal'
  have hF1 := symFace_dual_le_bound hT hOMatch hbi W fDss hfDssVal hfDssDir fDssSym hMemDss hWpU hWpV hWpD (by rw [hLxVD]; dsimp only [cornerBaseLx, fDssSym]; push_cast; ring) (by rw [show (dSite, u) = (u, dSite).swap from rfl, W.lx_antisymm, hLxUD]; dsimp only [cornerBaseLx, fDssSym]; push_cast; ring) (by rw [hLxUV]; dsimp only [cornerBaseLx, fDssSym]; push_cast; ring)
    (by rw [hLeVD]; dsimp only [cornerBaseLe, fDssSym]; push_cast; ring)
    (by rw [show (dSite, u) = (u, dSite).swap from rfl, W.le_antisymm, hLeUD]; dsimp only [cornerBaseLe, fDssSym]; push_cast; ring)
    (by rw [hLeUV]; dsimp only [cornerBaseLe, fDssSym]; push_cast; ring)
  have hF2 := symFace_dual_le_bound hT hOMatch hbi W fSso hfSsoVal hfSsoDir fSsoSym hMemSso hWpU hWpO hWpV (by rw [show (oR, v) = (v, oR).swap from rfl, W.lx_antisymm, hLxVO]; dsimp only [cornerBaseLx, fSsoSym]; push_cast; ring) (by rw [show (v, u) = (u, v).swap from rfl, W.lx_antisymm, hLxUV]; dsimp only [cornerBaseLx, fSsoSym]; push_cast; ring) (by rw [hLxUO]; dsimp only [cornerBaseLx, fSsoSym]; push_cast; ring)
    (by rw [show (oR, v) = (v, oR).swap from rfl, W.le_antisymm, hLeVO]; dsimp only [cornerBaseLe, fSsoSym]; push_cast; ring)
    (by rw [show (v, u) = (u, v).swap from rfl, W.le_antisymm, hLeUV]; dsimp only [cornerBaseLe, fSsoSym]; push_cast; ring)
    (by rw [hLeUO]; dsimp only [cornerBaseLe, fSsoSym]; push_cast; ring)
  refine ⟨((bg.T.ilamInt eid : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fDss dSite - faceVertexAngle fSso oR), hCut, ?_⟩
  dsimp only [cornerIlam, fDssSym, fSsoSym, oc, d2PhysicalOracleCert_of_certifiedK2] at hF1 hF2 ⊢; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hF1 hF2; linarith

private theorem step_c4_nonFan_le {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert} {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} (hbi : bi < cert.bucketDPs.size) (W : GlobalDualWeights D) {u v dSite tipA oL oR : Fin D.m} {fDss fSss fOL fOR : D.Face} (hfDssVal : fDss.val = {u, v, dSite})
    (hfDssDir : (u, v) ∈ directedEdges (positiveTriangle fDss)) (hfSssVal : fSss.val = {u, tipA, v}) (hfSssDir : (u, tipA) ∈ directedEdges (positiveTriangle fSss)) (hfOLVal : fOL.val = {u, oL, tipA}) (hfOLDir : (u, oL) ∈ directedEdges (positiveTriangle fOL)) (hfORVal : fOR.val = {tipA, oR, v}) (hfORDir : (tipA, oR) ∈ directedEdges (positiveTriangle fOR)) {sv1 sv2 svT tau : D2VertLabel} {oLLbl oRLbl : D2OuterLabel}
    {ekSd1 ekSd2 ekSoU ekSoTL ekSoTR ekSoV : D2EdgeLabel} {eR eL e2 : D2IeLabel} {glSo1 glSo2 : ℚ} (hWpU : W.p u = ((hGen.bktGen bi hbi).T.pInt sv1 : ℝ) / (cert.den : ℝ)) (hWpV : W.p v = ((hGen.bktGen bi hbi).T.pInt sv2 : ℝ) / (cert.den : ℝ)) (hWpT : W.p tipA = ((hGen.bktGen bi hbi).T.pInt svT : ℝ) / (cert.den : ℝ)) (hWpD : W.p dSite = ((hGen.bktGen bi hbi).T.pInt tau : ℝ) / (cert.den : ℝ))
    (hWpOL : W.p oL = ((hGen.bktGen bi hbi).T.pInt (.outer oLLbl) : ℝ) / (cert.den : ℝ)) (hWpOR : W.p oR = ((hGen.bktGen bi hbi).T.pInt (.outer oRLbl) : ℝ) / (cert.den : ℝ)) (hLxVD : W.lx (v, dSite) = ((hGen.bktGen bi hbi).T.lxInt ekSd2 : ℝ) / (cert.den : ℝ)) (hLeVD : W.le (v, dSite) = ((hGen.bktGen bi hbi).T.leInt ekSd2 : ℝ) / (cert.den : ℝ))
    (hLxUD : W.lx (u, dSite) = ((hGen.bktGen bi hbi).T.lxInt ekSd1 : ℝ) / (cert.den : ℝ)) (hLeUD : W.le (u, dSite) = ((hGen.bktGen bi hbi).T.leInt ekSd1 : ℝ) / (cert.den : ℝ)) (hLxUOL : W.lx (u, oL) = ((hGen.bktGen bi hbi).T.lxInt ekSoU : ℝ) / (cert.den : ℝ)) (hLeUOL : W.le (u, oL) = ((hGen.bktGen bi hbi).T.leInt ekSoU : ℝ) / (cert.den : ℝ))
    (hLxTOL : W.lx (tipA, oL) = ((hGen.bktGen bi hbi).T.lxInt ekSoTL : ℝ) / (cert.den : ℝ)) (hLeTOL : W.le (tipA, oL) = ((hGen.bktGen bi hbi).T.leInt ekSoTL : ℝ) / (cert.den : ℝ)) (hLxTOR : W.lx (tipA, oR) = ((hGen.bktGen bi hbi).T.lxInt ekSoTR : ℝ) / (cert.den : ℝ)) (hLeTOR : W.le (tipA, oR) = ((hGen.bktGen bi hbi).T.leInt ekSoTR : ℝ) / (cert.den : ℝ))
    (hLxVOR : W.lx (v, oR) = ((hGen.bktGen bi hbi).T.lxInt ekSoV : ℝ) / (cert.den : ℝ)) (hLeVOR : W.le (v, oR) = ((hGen.bktGen bi hbi).T.leInt ekSoV : ℝ) / (cert.den : ℝ)) (hLxUV : W.lx (u, v) = ((hGen.bktGen bi hbi).T.ilxInt eR : ℝ) / (cert.den : ℝ)) (hLeUV : W.le (u, v) = ((hGen.bktGen bi hbi).T.ileInt eR : ℝ) / (cert.den : ℝ)) (hLxUT : W.lx (u, tipA) = ((hGen.bktGen bi hbi).T.ilxInt eL : ℝ) / (cert.den : ℝ))
    (hLeUT : W.le (u, tipA) = ((hGen.bktGen bi hbi).T.ileInt eL : ℝ) / (cert.den : ℝ)) (hLxTV : W.lx (tipA, v) = ((hGen.bktGen bi hbi).T.ilxInt e2 : ℝ) / (cert.den : ℝ)) (hLeTV : W.le (tipA, v) = ((hGen.bktGen bi hbi).T.ileInt e2 : ℝ) / (cert.den : ℝ)) (hMemDss : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket
      ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eR, 1, 0⟩⟩)
    (hMemSss : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩) (hMemOL : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨sv1, some ekSoTL, -1, none, 0, 0⟩, ⟨.outer oLLbl, none, 0, some eL, -1, 0⟩, ⟨svT, some ekSoU, 1, none, 0, glSo1⟩⟩)
    (hMemOR : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨svT, some ekSoV, -1, none, 0, glSo2⟩, ⟨.outer oRLbl, none, 0, some e2, -1, 0⟩, ⟨sv2, some ekSoTR, 1, none, 0, 0⟩⟩) :
    let bg := hGen.bktGen bi hbi; let oc := d2PhysicalOracleCert_of_certifiedK2 D O; let fDssSym : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eR, 1, 0⟩⟩; let fSssSym : D2SymFace := ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩
    let fOLSym : D2SymFace := ⟨⟨sv1, some ekSoTL, -1, none, 0, 0⟩, ⟨.outer oLLbl, none, 0, some eL, -1, 0⟩, ⟨svT, some ekSoU, 1, none, 0, glSo1⟩⟩; let fORSym : D2SymFace := ⟨⟨svT, some ekSoV, -1, none, 0, glSo2⟩, ⟨.outer oRLbl, none, 0, some e2, -1, 0⟩, ⟨sv2, some ekSoTR, 1, none, 0, 0⟩⟩
    ∃ del : ℝ, 0 ≤ del ∧ dualFaceWeight W fDss + dualFaceWeight W fSss + dualFaceWeight W fOL + dualFaceWeight W fOR + del + (glSo1 : ℝ) * normSq D u oL + (glSo2 : ℝ) * normSq D oR v ≤ (([fDssSym, fSssSym, fOLSym, fORSym].map bg.faceSlot).map oc.faceVal).sum +
          ((([eR, eL, e2].map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi := by
  intro bg oc fDssSym fSssSym fOLSym fORSym; have hlamR : 0 ≤ (bg.T.ilamInt eR : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg eR) (by exact_mod_cast hGen.den_pos.le); have hlamL : 0 ≤ (bg.T.ilamInt eL : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg eL) (by exact_mod_cast hGen.den_pos.le)
  have hlam2 : 0 ≤ (bg.T.ilamInt e2 : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg e2) (by exact_mod_cast hGen.den_pos.le); have hfSssDirs := directedEdges_of_pair D hfSssVal hfSssDir; have hfOLDirs := directedEdges_of_pair D hfOLVal hfOLDir; have hfORDirs := directedEdges_of_pair D hfORVal hfORDir
  have hCutR := delaunay_cut_nonneg D (u := u) (v := v) (a := dSite) (b := tipA) hlamR hfDssDir (by rw [hfSssDirs]; simp) hfDssVal (by rw [hfSssVal]; ext z; simp; tauto); have hCutL := delaunay_cut_nonneg D (u := u) (v := tipA) (a := v) (b := oL) hlamL hfSssDir (by rw [hfOLDirs]; simp) hfSssVal (by rw [hfOLVal]; ext z; simp; tauto)
  have hCut2 := delaunay_cut_nonneg D (u := tipA) (v := v) (a := u) (b := oR) hlam2 (by rw [hfSssDirs]; simp) (by rw [hfORDirs]; simp) (by rw [hfSssVal]; ext z; simp; tauto) (by rw [hfORVal]; ext z; simp; tauto)
  have hF1 := symFace_dual_le_bound hT hOMatch hbi W fDss hfDssVal hfDssDir fDssSym hMemDss hWpU hWpV hWpD (by rw [hLxVD]; dsimp only [cornerBaseLx, fDssSym]; push_cast; ring) (by rw [show (dSite, u) = (u, dSite).swap from rfl, W.lx_antisymm, hLxUD]; dsimp only [cornerBaseLx, fDssSym]; push_cast; ring) (by rw [hLxUV]; dsimp only [cornerBaseLx, fDssSym]; push_cast; ring)
    (by rw [hLeVD]; dsimp only [cornerBaseLe, fDssSym]; push_cast; ring)
    (by rw [show (dSite, u) = (u, dSite).swap from rfl, W.le_antisymm, hLeUD]; dsimp only [cornerBaseLe, fDssSym]; push_cast; ring)
    (by rw [hLeUV]; dsimp only [cornerBaseLe, fDssSym]; push_cast; ring)
  have hF2 := symFace_dual_le_bound hT hOMatch hbi W fSss hfSssVal hfSssDir fSssSym hMemSss hWpU hWpT hWpV (by rw [hLxTV]; dsimp only [cornerBaseLx, fSssSym]; push_cast; ring) (by rw [show (v, u) = (u, v).swap from rfl, W.lx_antisymm, hLxUV]; dsimp only [cornerBaseLx, fSssSym]; push_cast; ring) (by rw [hLxUT]; dsimp only [cornerBaseLx, fSssSym]; push_cast; ring)
    (by rw [hLeTV]; dsimp only [cornerBaseLe, fSssSym]; push_cast; ring)
    (by rw [show (v, u) = (u, v).swap from rfl, W.le_antisymm, hLeUV]; dsimp only [cornerBaseLe, fSssSym]; push_cast; ring)
    (by rw [hLeUT]; dsimp only [cornerBaseLe, fSssSym]; push_cast; ring)
  have hF3 := symFace_dual_le_bound hT hOMatch hbi W fOL hfOLVal hfOLDir fOLSym hMemOL hWpU hWpOL hWpT (by rw [show (oL, tipA) = (tipA, oL).swap from rfl, W.lx_antisymm, hLxTOL]; dsimp only [cornerBaseLx, fOLSym]; push_cast; ring) (by rw [show (tipA, u) = (u, tipA).swap from rfl, W.lx_antisymm, hLxUT]; dsimp only [cornerBaseLx, fOLSym]; push_cast; ring)
    (by rw [hLxUOL]; dsimp only [cornerBaseLx, fOLSym]; push_cast; ring)
    (by rw [show (oL, tipA) = (tipA, oL).swap from rfl, W.le_antisymm, hLeTOL]; dsimp only [cornerBaseLe, fOLSym]; push_cast; ring)
    (by rw [show (tipA, u) = (u, tipA).swap from rfl, W.le_antisymm, hLeUT]; dsimp only [cornerBaseLe, fOLSym]; push_cast; ring)
    (by rw [hLeUOL]; dsimp only [cornerBaseLe, fOLSym]; push_cast; ring)
  have hF4 := symFace_dual_le_bound hT hOMatch hbi W fOR hfORVal hfORDir fORSym hMemOR hWpT hWpOR hWpV (by rw [show (oR, v) = (v, oR).swap from rfl, W.lx_antisymm, hLxVOR]; dsimp only [cornerBaseLx, fORSym]; push_cast; ring) (by rw [show (v, tipA) = (tipA, v).swap from rfl, W.lx_antisymm, hLxTV]; dsimp only [cornerBaseLx, fORSym]; push_cast; ring) (by rw [hLxTOR]; dsimp only [cornerBaseLx, fORSym]; push_cast; ring)
    (by rw [show (oR, v) = (v, oR).swap from rfl, W.le_antisymm, hLeVOR]; dsimp only [cornerBaseLe, fORSym]; push_cast; ring)
    (by rw [show (v, tipA) = (tipA, v).swap from rfl, W.le_antisymm, hLeTV]; dsimp only [cornerBaseLe, fORSym]; push_cast; ring)
    (by rw [hLeTOR]; dsimp only [cornerBaseLe, fORSym]; push_cast; ring)
  refine ⟨((bg.T.ilamInt eR : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fDss dSite - faceVertexAngle fSss tipA) + ((bg.T.ilamInt eL : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fSss v - faceVertexAngle fOL oL) + ((bg.T.ilamInt e2 : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fSss u - faceVertexAngle fOR oR), add_nonneg (add_nonneg hCutR hCutL) hCut2, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add]; dsimp only [cornerIlam, fDssSym, fSssSym, fOLSym, fORSym, oc, d2PhysicalOracleCert_of_certifiedK2] at hF1 hF2 hF3 hF4 ⊢; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hF1 hF2 hF3 hF4
  have hpi : ((bg.T.ilamInt eR : ℝ) + ((bg.T.ilamInt eL : ℝ) + (bg.T.ilamInt e2 : ℝ))) / (cert.den : ℝ) * Real.pi = (bg.T.ilamInt eR : ℝ) / (cert.den : ℝ) * Real.pi + (bg.T.ilamInt eL : ℝ) / (cert.den : ℝ) * Real.pi +
      (bg.T.ilamInt e2 : ℝ) / (cert.den : ℝ) * Real.pi := by ring
  linarith

private theorem step_c6_nonFan_le {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert} {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} (hbi : bi < cert.bucketDPs.size) (W : GlobalDualWeights D) (diag : Bool) {u v dSite tipA tipB oL oM oR : Fin D.m} {fDss fS1 fS2 fOL fOM fOR : D.Face}
    (hfDssVal : fDss.val = {u, v, dSite}) (hfDssDir : (u, v) ∈ directedEdges (positiveTriangle fDss)) (hfS_false : diag = false → fS1.val = {u, v, tipB} ∧ fS2.val = {u, tipA, tipB} ∧ directedEdges (positiveTriangle fS1) = {(v, u), (u, tipB), (tipB, v)} ∧ directedEdges (positiveTriangle fS2) = {(tipB, u), (u, tipA), (tipA, tipB)}) (hfS_true : diag = true → fS1.val = {u, v, tipA} ∧ fS2.val = {v, tipA, tipB} ∧
      directedEdges (positiveTriangle fS1) = {(v, u), (u, tipA), (tipA, v)} ∧
      directedEdges (positiveTriangle fS2) = {(v, tipA), (tipA, tipB), (tipB, v)})
    (hfOLVal : fOL.val = {u, oL, tipA}) (hfOLDir : (u, oL) ∈ directedEdges (positiveTriangle fOL)) (hfOMVal : fOM.val = {tipA, oM, tipB}) (hfOMDir : (tipA, oM) ∈ directedEdges (positiveTriangle fOM)) (hfORVal : fOR.val = {tipB, oR, v}) (hfORDir : (tipB, oR) ∈ directedEdges (positiveTriangle fOR)) {sv1 sv2 svA svB tau : D2VertLabel} {oLLbl oMLbl oRLbl : D2OuterLabel}
    {ekSd1 ekSd2 ekSoU ekSoAL ekSoAR ekSoBL ekSoBR ekSoV : D2EdgeLabel} {e12 e1A eAB eB2 eDg : D2IeLabel} {glSo1 glSo2 : ℚ} (hWpU : W.p u = ((hGen.bktGen bi hbi).T.pInt sv1 : ℝ) / (cert.den : ℝ)) (hWpV : W.p v = ((hGen.bktGen bi hbi).T.pInt sv2 : ℝ) / (cert.den : ℝ)) (hWpA : W.p tipA = ((hGen.bktGen bi hbi).T.pInt svA : ℝ) / (cert.den : ℝ)) (hWpB : W.p tipB = ((hGen.bktGen bi hbi).T.pInt svB : ℝ) / (cert.den : ℝ))
    (hWpD : W.p dSite = ((hGen.bktGen bi hbi).T.pInt tau : ℝ) / (cert.den : ℝ)) (hWpOL : W.p oL = ((hGen.bktGen bi hbi).T.pInt (.outer oLLbl) : ℝ) / (cert.den : ℝ)) (hWpOM : W.p oM = ((hGen.bktGen bi hbi).T.pInt (.outer oMLbl) : ℝ) / (cert.den : ℝ)) (hWpOR : W.p oR = ((hGen.bktGen bi hbi).T.pInt (.outer oRLbl) : ℝ) / (cert.den : ℝ)) (hLxVD : W.lx (v, dSite) = ((hGen.bktGen bi hbi).T.lxInt ekSd2 : ℝ) / (cert.den : ℝ))
    (hLeVD : W.le (v, dSite) = ((hGen.bktGen bi hbi).T.leInt ekSd2 : ℝ) / (cert.den : ℝ)) (hLxUD : W.lx (u, dSite) = ((hGen.bktGen bi hbi).T.lxInt ekSd1 : ℝ) / (cert.den : ℝ)) (hLeUD : W.le (u, dSite) = ((hGen.bktGen bi hbi).T.leInt ekSd1 : ℝ) / (cert.den : ℝ)) (hLxUOL : W.lx (u, oL) = ((hGen.bktGen bi hbi).T.lxInt ekSoU : ℝ) / (cert.den : ℝ))
    (hLeUOL : W.le (u, oL) = ((hGen.bktGen bi hbi).T.leInt ekSoU : ℝ) / (cert.den : ℝ)) (hLxAOL : W.lx (tipA, oL) = ((hGen.bktGen bi hbi).T.lxInt ekSoAL : ℝ) / (cert.den : ℝ)) (hLeAOL : W.le (tipA, oL) = ((hGen.bktGen bi hbi).T.leInt ekSoAL : ℝ) / (cert.den : ℝ)) (hLxAOM : W.lx (tipA, oM) = ((hGen.bktGen bi hbi).T.lxInt ekSoAR : ℝ) / (cert.den : ℝ))
    (hLeAOM : W.le (tipA, oM) = ((hGen.bktGen bi hbi).T.leInt ekSoAR : ℝ) / (cert.den : ℝ)) (hLxBOM : W.lx (tipB, oM) = ((hGen.bktGen bi hbi).T.lxInt ekSoBL : ℝ) / (cert.den : ℝ)) (hLeBOM : W.le (tipB, oM) = ((hGen.bktGen bi hbi).T.leInt ekSoBL : ℝ) / (cert.den : ℝ)) (hLxBOR : W.lx (tipB, oR) = ((hGen.bktGen bi hbi).T.lxInt ekSoBR : ℝ) / (cert.den : ℝ))
    (hLeBOR : W.le (tipB, oR) = ((hGen.bktGen bi hbi).T.leInt ekSoBR : ℝ) / (cert.den : ℝ)) (hLxVOR : W.lx (v, oR) = ((hGen.bktGen bi hbi).T.lxInt ekSoV : ℝ) / (cert.den : ℝ)) (hLeVOR : W.le (v, oR) = ((hGen.bktGen bi hbi).T.leInt ekSoV : ℝ) / (cert.den : ℝ)) (hLx12 : W.lx (u, v) = ((hGen.bktGen bi hbi).T.ilxInt e12 : ℝ) / (cert.den : ℝ))
    (hLe12 : W.le (u, v) = ((hGen.bktGen bi hbi).T.ileInt e12 : ℝ) / (cert.den : ℝ)) (hLx1A : W.lx (u, tipA) = ((hGen.bktGen bi hbi).T.ilxInt e1A : ℝ) / (cert.den : ℝ)) (hLe1A : W.le (u, tipA) = ((hGen.bktGen bi hbi).T.ileInt e1A : ℝ) / (cert.den : ℝ)) (hLxAB : W.lx (tipA, tipB) = ((hGen.bktGen bi hbi).T.ilxInt eAB : ℝ) / (cert.den : ℝ))
    (hLeAB : W.le (tipA, tipB) = ((hGen.bktGen bi hbi).T.ileInt eAB : ℝ) / (cert.den : ℝ)) (hLxB2 : W.lx (tipB, v) = ((hGen.bktGen bi hbi).T.ilxInt eB2 : ℝ) / (cert.den : ℝ)) (hLeB2 : W.le (tipB, v) = ((hGen.bktGen bi hbi).T.ileInt eB2 : ℝ) / (cert.den : ℝ)) (hLxDg : (if !diag then W.lx (u, tipB) else W.lx (tipA, v)) = ((hGen.bktGen bi hbi).T.ilxInt eDg : ℝ) / (cert.den : ℝ))
    (hLeDg : (if !diag then W.le (u, tipB) else W.le (tipA, v)) = ((hGen.bktGen bi hbi).T.ileInt eDg : ℝ) / (cert.den : ℝ)) (hMemDss : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some e12, 1, 0⟩⟩) (hMemS1 : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket
      (if !diag then ⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩
       else ⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩))
    (hMemS2 : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket (if !diag then ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩
       else ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩))
    (hMemOL : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨sv1, some ekSoAL, -1, none, 0, 0⟩, ⟨.outer oLLbl, none, 0, some e1A, -1, 0⟩, ⟨svA, some ekSoU, 1, none, 0, glSo1⟩⟩) (hMemOM : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨svA, some ekSoBL, -1, none, 0, 0⟩, ⟨.outer oMLbl, none, 0, some eAB, -1, 0⟩, ⟨svB, some ekSoAR, 1, none, 0, 0⟩⟩)
    (hMemOR : D2BucketGenFaceMem cert bi (cert.bucketDPs[bi]'hbi).bucket ⟨⟨svB, some ekSoV, -1, none, 0, glSo2⟩, ⟨.outer oRLbl, none, 0, some eB2, -1, 0⟩, ⟨sv2, some ekSoBR, 1, none, 0, 0⟩⟩) :
    let bg := hGen.bktGen bi hbi; let oc := d2PhysicalOracleCert_of_certifiedK2 D O; let fDssSym : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some e12, 1, 0⟩⟩
    let fS1Sym : D2SymFace :=
      if !diag then ⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩
      else ⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩
    let fS2Sym : D2SymFace :=
      if !diag then ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩
      else ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩
    let fOLSym : D2SymFace := ⟨⟨sv1, some ekSoAL, -1, none, 0, 0⟩, ⟨.outer oLLbl, none, 0, some e1A, -1, 0⟩, ⟨svA, some ekSoU, 1, none, 0, glSo1⟩⟩; let fOMSym : D2SymFace := ⟨⟨svA, some ekSoBL, -1, none, 0, 0⟩, ⟨.outer oMLbl, none, 0, some eAB, -1, 0⟩, ⟨svB, some ekSoAR, 1, none, 0, 0⟩⟩
    let fORSym : D2SymFace := ⟨⟨svB, some ekSoV, -1, none, 0, glSo2⟩, ⟨.outer oRLbl, none, 0, some eB2, -1, 0⟩, ⟨sv2, some ekSoBR, 1, none, 0, 0⟩⟩
    ∃ del : ℝ, 0 ≤ del ∧ dualFaceWeight W fDss + dualFaceWeight W fS1 + dualFaceWeight W fS2 + dualFaceWeight W fOL + dualFaceWeight W fOM + dualFaceWeight W fOR + del + (glSo1 : ℝ) * normSq D u oL + (glSo2 : ℝ) * normSq D oR v ≤ (([fDssSym, fS1Sym, fS2Sym, fOLSym, fOMSym, fORSym].map bg.faceSlot).map oc.faceVal).sum +
          ((([e12, e1A, eAB, eB2, eDg].map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi := by
  intro bg oc fDssSym; have hlam12 : 0 ≤ (bg.T.ilamInt e12 : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg e12) (by exact_mod_cast hGen.den_pos.le); have hlam1A : 0 ≤ (bg.T.ilamInt e1A : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg e1A) (by exact_mod_cast hGen.den_pos.le)
  have hlamAB : 0 ≤ (bg.T.ilamInt eAB : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg eAB) (by exact_mod_cast hGen.den_pos.le); have hlamB2 : 0 ≤ (bg.T.ilamInt eB2 : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg eB2) (by exact_mod_cast hGen.den_pos.le)
  have hlamDg : 0 ≤ (bg.T.ilamInt eDg : ℝ) / (cert.den : ℝ) := div_nonneg (by exact_mod_cast bg.T.ilam_nonneg eDg) (by exact_mod_cast hGen.den_pos.le); have hfOLDirs := directedEdges_of_pair D hfOLVal hfOLDir; have hfOMDirs := directedEdges_of_pair D hfOMVal hfOMDir; have hfORDirs := directedEdges_of_pair D hfORVal hfORDir
  let fOLSym : D2SymFace := ⟨⟨sv1, some ekSoAL, -1, none, 0, 0⟩, ⟨.outer oLLbl, none, 0, some e1A, -1, 0⟩, ⟨svA, some ekSoU, 1, none, 0, glSo1⟩⟩; let fOMSym : D2SymFace := ⟨⟨svA, some ekSoBL, -1, none, 0, 0⟩, ⟨.outer oMLbl, none, 0, some eAB, -1, 0⟩, ⟨svB, some ekSoAR, 1, none, 0, 0⟩⟩
  let fORSym : D2SymFace := ⟨⟨svB, some ekSoV, -1, none, 0, glSo2⟩, ⟨.outer oRLbl, none, 0, some eB2, -1, 0⟩, ⟨sv2, some ekSoBR, 1, none, 0, 0⟩⟩
  have hF1 := symFace_dual_le_bound hT hOMatch hbi W fDss hfDssVal hfDssDir fDssSym hMemDss hWpU hWpV hWpD (by rw [hLxVD, cornerBaseLx_ek_pos]) (by rw [show (dSite, u) = (u, dSite).swap from rfl, W.lx_antisymm, hLxUD, cornerBaseLx_ek_neg]) (by rw [hLx12, cornerBaseLx_ie_pos]) (by rw [hLeVD, cornerBaseLe_ek_pos]) (by rw [show (dSite, u) = (u, dSite).swap from rfl, W.le_antisymm, hLeUD, cornerBaseLe_ek_neg])
    (by rw [hLe12, cornerBaseLe_ie_pos])
  have hFOL := symFace_dual_le_bound hT hOMatch hbi W fOL hfOLVal hfOLDir fOLSym hMemOL hWpU hWpOL hWpA (by rw [show (oL, tipA) = (tipA, oL).swap from rfl, W.lx_antisymm, hLxAOL, cornerBaseLx_ek_neg]) (by rw [show (tipA, u) = (u, tipA).swap from rfl, W.lx_antisymm, hLx1A, cornerBaseLx_ie_neg]) (by rw [hLxUOL, cornerBaseLx_ek_pos])
    (by rw [show (oL, tipA) = (tipA, oL).swap from rfl, W.le_antisymm, hLeAOL, cornerBaseLe_ek_neg])
    (by rw [show (tipA, u) = (u, tipA).swap from rfl, W.le_antisymm, hLe1A, cornerBaseLe_ie_neg])
    (by rw [hLeUOL, cornerBaseLe_ek_pos])
  have hFOM := symFace_dual_le_bound hT hOMatch hbi W fOM hfOMVal hfOMDir fOMSym hMemOM hWpA hWpOM hWpB (by rw [show (oM, tipB) = (tipB, oM).swap from rfl, W.lx_antisymm, hLxBOM, cornerBaseLx_ek_neg]) (by rw [show (tipB, tipA) = (tipA, tipB).swap from rfl, W.lx_antisymm, hLxAB, cornerBaseLx_ie_neg]) (by rw [hLxAOM, cornerBaseLx_ek_pos])
    (by rw [show (oM, tipB) = (tipB, oM).swap from rfl, W.le_antisymm, hLeBOM, cornerBaseLe_ek_neg])
    (by rw [show (tipB, tipA) = (tipA, tipB).swap from rfl, W.le_antisymm, hLeAB, cornerBaseLe_ie_neg])
    (by rw [hLeAOM, cornerBaseLe_ek_pos])
  have hFOR := symFace_dual_le_bound hT hOMatch hbi W fOR hfORVal hfORDir fORSym hMemOR hWpB hWpOR hWpV (by rw [show (oR, v) = (v, oR).swap from rfl, W.lx_antisymm, hLxVOR, cornerBaseLx_ek_neg]) (by rw [show (v, tipB) = (tipB, v).swap from rfl, W.lx_antisymm, hLxB2, cornerBaseLx_ie_neg]) (by rw [hLxBOR, cornerBaseLx_ek_pos]) (by rw [show (oR, v) = (v, oR).swap from rfl, W.le_antisymm, hLeVOR, cornerBaseLe_ek_neg])
    (by rw [show (v, tipB) = (tipB, v).swap from rfl, W.le_antisymm, hLeB2, cornerBaseLe_ie_neg])
    (by rw [hLeBOR, cornerBaseLe_ek_pos])
  have hpi : ((bg.T.ilamInt e12 : ℝ) + ((bg.T.ilamInt e1A : ℝ) + ((bg.T.ilamInt eAB : ℝ) + ((bg.T.ilamInt eB2 : ℝ) + (bg.T.ilamInt eDg : ℝ))))) / (cert.den : ℝ) * Real.pi = (bg.T.ilamInt e12 : ℝ) / (cert.den : ℝ) * Real.pi + (bg.T.ilamInt e1A : ℝ) / (cert.den : ℝ) * Real.pi + (bg.T.ilamInt eAB : ℝ) / (cert.den : ℝ) * Real.pi + (bg.T.ilamInt eB2 : ℝ) / (cert.den : ℝ) * Real.pi +
      (bg.T.ilamInt eDg : ℝ) / (cert.den : ℝ) * Real.pi := by ring
  cases diag with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hLxDg hLeDg hMemS1 hMemS2 ⊢; obtain ⟨hS1Val, hS2Val, hS1Dir, hS2Dir⟩ := hfS_false rfl; have hCut12 := delaunay_cut_nonneg D (u := u) (v := v) (a := dSite) (b := tipB) hlam12 hfDssDir (by rw [hS1Dir]; simp) hfDssVal (hS1Val.trans finset_triple_perm.1)
    have hCutDg := delaunay_cut_nonneg D (u := u) (v := tipB) (a := v) (b := tipA) hlamDg (by rw [hS1Dir]; simp) (by rw [hS2Dir]; simp) (hS1Val.trans finset_triple_perm.2.1) (hS2Val.trans finset_triple_perm.2.2.2.1); have hCut1A := delaunay_cut_nonneg D (u := u) (v := tipA) (a := tipB) (b := oL) hlam1A (by rw [hS2Dir]; simp) (by rw [hfOLDirs]; simp) hS2Val (hfOLVal.trans finset_triple_perm.2.2.2.1)
    have hCutAB := delaunay_cut_nonneg D (u := tipA) (v := tipB) (a := u) (b := oM) hlamAB (by rw [hS2Dir]; simp) (by rw [hfOMDirs]; simp) (hS2Val.trans finset_triple_perm.2.2.1) (hfOMVal.trans finset_triple_perm.2.2.2.1)
    have hCutB2 := delaunay_cut_nonneg D (u := tipB) (v := v) (a := u) (b := oR) hlamB2 (by rw [hS1Dir]; simp) (by rw [hfORDirs]; simp) (hS1Val.trans finset_triple_perm.2.2.2.2) (hfORVal.trans finset_triple_perm.2.2.2.1)
    have hFS1 := symFace_dual_le_bound hT hOMatch hbi W fS1 (hS1Val.trans finset_triple_perm.2.1) (by rw [hS1Dir]; simp) _ hMemS1 hWpU hWpB hWpV (by rw [hLxB2, cornerBaseLx_ie_pos]) (by rw [show (v, u) = (u, v).swap from rfl, W.lx_antisymm, hLx12, cornerBaseLx_ie_neg]) (by rw [hLxDg, cornerBaseLx_ie_pos]) (by rw [hLeB2, cornerBaseLe_ie_pos])
      (by rw [show (v, u) = (u, v).swap from rfl, W.le_antisymm, hLe12, cornerBaseLe_ie_neg])
      (by rw [hLeDg, cornerBaseLe_ie_pos])
    have hFS2 := symFace_dual_le_bound hT hOMatch hbi W fS2 hS2Val (by rw [hS2Dir]; simp) _ hMemS2 hWpU hWpA hWpB (by rw [hLxAB, cornerBaseLx_ie_pos]) (by rw [show (tipB, u) = (u, tipB).swap from rfl, W.lx_antisymm, hLxDg, cornerBaseLx_ie_neg]) (by rw [hLx1A, cornerBaseLx_ie_pos]) (by rw [hLeAB, cornerBaseLe_ie_pos]) (by rw [show (tipB, u) = (u, tipB).swap from rfl, W.le_antisymm, hLeDg, cornerBaseLe_ie_neg])
      (by rw [hLe1A, cornerBaseLe_ie_pos])
    refine ⟨((bg.T.ilamInt e12 : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fDss dSite - faceVertexAngle fS1 tipB) + ((bg.T.ilamInt eDg : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS1 v - faceVertexAngle fS2 tipA) + ((bg.T.ilamInt e1A : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS2 tipB - faceVertexAngle fOL oL) +
        ((bg.T.ilamInt eAB : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS2 u - faceVertexAngle fOM oM) +
        ((bg.T.ilamInt eB2 : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS1 u - faceVertexAngle fOR oR),
        add_nonneg (add_nonneg (add_nonneg (add_nonneg hCut12 hCutDg) hCut1A) hCutAB) hCutB2, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add]; dsimp only [cornerIlam, fDssSym, fOLSym, fOMSym, fORSym, oc, d2PhysicalOracleCert_of_certifiedK2] at hF1 hFS1 hFS2 hFOL hFOM hFOR ⊢; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hF1 hFS1 hFS2 hFOL hFOM hFOR; linarith
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLxDg hLeDg hMemS1 hMemS2 ⊢; obtain ⟨hS1Val, hS2Val, hS1Dir, hS2Dir⟩ := hfS_true rfl; have hCut12 := delaunay_cut_nonneg D (u := u) (v := v) (a := dSite) (b := tipA) hlam12 hfDssDir (by rw [hS1Dir]; simp) hfDssVal (hS1Val.trans finset_triple_perm.1)
    have hCutDg := delaunay_cut_nonneg D (u := tipA) (v := v) (a := u) (b := tipB) hlamDg (by rw [hS1Dir]; simp) (by rw [hS2Dir]; simp) (hS1Val.trans finset_triple_perm.2.2.2.2) hS2Val; have hCut1A := delaunay_cut_nonneg D (u := u) (v := tipA) (a := v) (b := oL) hlam1A (by rw [hS1Dir]; simp) (by rw [hfOLDirs]; simp) (hS1Val.trans finset_triple_perm.2.1) (hfOLVal.trans finset_triple_perm.2.2.2.1)
    have hCutAB := delaunay_cut_nonneg D (u := tipA) (v := tipB) (a := v) (b := oM) hlamAB (by rw [hS2Dir]; simp) (by rw [hfOMDirs]; simp) (hS2Val.trans finset_triple_perm.2.2.1) (hfOMVal.trans finset_triple_perm.2.2.2.1)
    have hCutB2 := delaunay_cut_nonneg D (u := tipB) (v := v) (a := tipA) (b := oR) hlamB2 (by rw [hS2Dir]; simp) (by rw [hfORDirs]; simp) (hS2Val.trans finset_triple_perm.2.2.2.1) (hfORVal.trans finset_triple_perm.2.2.2.1)
    have hFS1 := symFace_dual_le_bound hT hOMatch hbi W fS1 (hS1Val.trans finset_triple_perm.2.1) (by rw [hS1Dir]; simp) _ hMemS1 hWpU hWpA hWpV (by rw [hLxDg, cornerBaseLx_ie_pos]) (by rw [show (v, u) = (u, v).swap from rfl, W.lx_antisymm, hLx12, cornerBaseLx_ie_neg]) (by rw [hLx1A, cornerBaseLx_ie_pos]) (by rw [hLeDg, cornerBaseLe_ie_pos])
      (by rw [show (v, u) = (u, v).swap from rfl, W.le_antisymm, hLe12, cornerBaseLe_ie_neg])
      (by rw [hLe1A, cornerBaseLe_ie_pos])
    have hFS2 := symFace_dual_le_bound hT hOMatch hbi W fS2 (hS2Val.trans finset_triple_perm.2.2.1) (by rw [hS2Dir]; simp) _ hMemS2 hWpA hWpB hWpV (by rw [hLxB2, cornerBaseLx_ie_pos]) (by rw [show (v, tipA) = (tipA, v).swap from rfl, W.lx_antisymm, hLxDg, cornerBaseLx_ie_neg]) (by rw [hLxAB, cornerBaseLx_ie_pos]) (by rw [hLeB2, cornerBaseLe_ie_pos])
      (by rw [show (v, tipA) = (tipA, v).swap from rfl, W.le_antisymm, hLeDg, cornerBaseLe_ie_neg])
      (by rw [hLeAB, cornerBaseLe_ie_pos])
    refine ⟨((bg.T.ilamInt e12 : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fDss dSite - faceVertexAngle fS1 tipA) + ((bg.T.ilamInt eDg : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS1 u - faceVertexAngle fS2 tipB) + ((bg.T.ilamInt e1A : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS1 v - faceVertexAngle fOL oL) +
        ((bg.T.ilamInt eAB : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS2 v - faceVertexAngle fOM oM) +
        ((bg.T.ilamInt eB2 : ℝ) / (cert.den : ℝ)) * (Real.pi - faceVertexAngle fS2 tipA - faceVertexAngle fOR oR),
        add_nonneg (add_nonneg (add_nonneg (add_nonneg hCut12 hCutDg) hCut1A) hCutAB) hCutB2, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add]; dsimp only [cornerIlam, fDssSym, fOLSym, fOMSym, fORSym, oc, d2PhysicalOracleCert_of_certifiedK2] at hF1 hFS1 hFS2 hFOL hFOM hFOR ⊢; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hF1 hFS1 hFS2 hFOL hFOM hFOR; linarith

/-! ### Section 4b.5b: `SSO` Support-Edge Helpers, Port & Sector Step Wrappers, and `paidVerts` Sum -/

private theorem soKey_right_tag (sv : D2VertLabel) (o : D2OuterLabel) (g : Nat) :
    soKey sv o (if g == 0 then .soL else .soR) g = soKey sv o .soR g := by
  unfold soKey
  cases g <;> simp

private theorem ctx_hWSO_right_pair (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (e0 e1 : D2EndState) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) (j : Nat) (hj : j < (extractCentralPatchData D hT hCore).size) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimIdx (k : ℕ) : Fin P.size := (finRotate P.size)^[k] iX; let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1)); let entJ := allEntries[j]'(ctx.hLen.symm ▸ hj)
    let jN := (j + 1) % P.size; let hjN : jN < P.size := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j) hj); let entN := allEntries[jN]'(ctx.hLen.symm ▸ hjN); let svJ := svOf (hasSecTag cert.flags) (d2XyOn cert.flags b) entJ.sig; let svN := svOf (hasSecTag cert.flags) (d2XyOn cert.flags b) entN.sig; let o := P.support (rimIdx j)
    ctx.W.p o = (bg.T.pInt (.outer entJ.oR) : ℝ) / (cert.den : ℝ) ∧
    ctx.W.lx (P.vertex (rimIdx j), o) = (bg.T.lxInt (soKey svJ entJ.oR .soR entJ.sig.g) : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (P.vertex (rimIdx j), o) = (bg.T.leInt (soKey svJ entJ.oR .soR entJ.sig.g) : ℝ) / (cert.den : ℝ) ∧
    ctx.W.lx (P.vertex (finRotate P.size (rimIdx j)), o) = (bg.T.lxInt (soKey svN entJ.oR .soL entN.sig.g) : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (P.vertex (finRotate P.size (rimIdx j)), o) =
      (bg.T.leInt (soKey svN entJ.oR .soL entN.sig.g) : ℝ) / (cert.den : ℝ) := by
  intro P b bg iX rimIdx allEntries entJ jN hjN entN svJ svN o; have hjP : j < P.size := hj; let B0 := D.B - if e1Flag then 1 else 0; let rimG (k : ℕ) : ℕ := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx k)); let rimCum (k : ℕ) : ℕ := ∑ t ∈ Finset.range k, rimG t; let u : Fin B0 := ⟨(rimCum j + rimG j) % B0, Nat.mod_lt _ ctx.hB0⟩
  have hSupJ : supIdx P (rimIdx j) = ctx.bndNode u.val := by rw [ctx.hSupCur j hj, Finset.sum_range_succ, ctx.hBndMod]
  have hoEq : o = D.boundary.owner (ctx.bndNode u.val) := by dsimp only [o]; rw [← owner_supIdx P (rimIdx j), hSupJ]
  have hOutU : ctx.outerLbl u = entJ.oR := ctx.hOutR j hj; have hgJ : entJ.sig.g = rimG j := ctx.hSigG j hj; have hgN : entN.sig.g = rimG jN := ctx.hSigG jN hjN
  have hRotEq : finRotate P.size (rimIdx j) = rimIdx jN := by
    apply Fin.ext
    dsimp only [rimIdx, jN]; rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, finRotate_iterate_val, finRotate_iterate_val]
    have hPpos : 0 < P.size := by omega
    by_cases hlt : j + 1 < P.size
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod, Nat.add_assoc]
    · have hjEq : j + 1 = P.size := by omega
      rw [hjEq, Nat.mod_self, Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc, hjEq, Nat.add_mod_right, Nat.add_zero]
  have huN : (⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩ : Fin B0) = u := by
    apply Fin.ext
    dsimp only [u, jN]
    by_cases hlt : j + 1 < P.size
    · rw [Nat.mod_eq_of_lt hlt, Nat.add_zero]
      exact congrArg (· % B0) (Finset.sum_range_succ rimG j)
    · have hjEq : j + 1 = P.size := by omega
      rw [hjEq, Nat.mod_self, Nat.add_zero]
      have h0 : rimCum 0 = 0 := by simp [rimCum]
      have htot : rimCum j + rimG j = B0 := by rw [← Finset.sum_range_succ, hjEq]; exact ctx.hTotRim
      rw [h0, htot, Nat.mod_self, Nat.zero_mod]
  have hR := ctx.hWSO j hj (rimG j) le_rfl; have hL := ctx.hWSO jN hjN 0 (Nat.zero_le _)
  have htagR : (if rimG j == 0 then D2SoTag.soL else if rimG j == rimG j then .soR else .soIn) =
      (if rimG j == 0 then D2SoTag.soL else .soR) := by simp
  have htagL : (if (0 : ℕ) == 0 then D2SoTag.soL else if 0 == rimG jN then .soR else .soIn) =
      .soL := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hoEq, (ctx.hWpOut u).1, hOutU]
  · rw [hoEq]; have h := hR.1
    change ctx.W.lx (P.vertex (rimIdx j), D.boundary.owner (ctx.bndNode u.val)) = (bg.T.lxInt (soKey svJ (ctx.outerLbl u) (if rimG j == 0 then .soL else if rimG j == rimG j then .soR else .soIn) (rimG j)) : ℝ) / (cert.den : ℝ) at h
    rw [hOutU, htagR, soKey_right_tag, ← hgJ] at h; exact h
  · rw [hoEq]; have h := hR.2
    change ctx.W.le (P.vertex (rimIdx j), D.boundary.owner (ctx.bndNode u.val)) = (bg.T.leInt (soKey svJ (ctx.outerLbl u) (if rimG j == 0 then .soL else if rimG j == rimG j then .soR else .soIn) (rimG j)) : ℝ) / (cert.den : ℝ) at h
    rw [hOutU, htagR, soKey_right_tag, ← hgJ] at h; exact h
  · rw [hRotEq, hoEq]; have h := hL.1
    change ctx.W.lx (P.vertex (rimIdx jN), D.boundary.owner (ctx.bndNode (⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩ : Fin B0).val)) = (bg.T.lxInt (soKey svN (ctx.outerLbl ⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩) (if (0 : ℕ) == 0 then .soL else if 0 == rimG jN then .soR else .soIn) (rimG jN)) : ℝ) / (cert.den : ℝ) at h
    rw [huN, hOutU, htagL, ← hgN] at h; exact h
  · rw [hRotEq, hoEq]; have h := hL.2
    change ctx.W.le (P.vertex (rimIdx jN), D.boundary.owner (ctx.bndNode (⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩ : Fin B0).val)) = (bg.T.leInt (soKey svN (ctx.outerLbl ⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩) (if (0 : ℕ) == 0 then .soL else if 0 == rimG jN then .soR else .soIn) (rimG jN)) : ℝ) / (cert.den : ℝ) at h
    rw [huN, hOutU, htagL, ← hgN] at h; exact h

private noncomputable def sectorArcGamTerm (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B) (cert : D2BundleCert) (bi : Nat) (b : D2Bucket)
    (sj : Bool) (u : Nat) : ℝ :=
  let secBase := if sj then b.gX + b.L0 + b.gY else b.gX; let gPort := if sj then b.gY else b.gX
  (gamSectorLShiftQ cert bi sj : ℝ) * scaledPolarGap D (bndNode (secBase + u)) +
  (if u = 0 ∧ gPort = 0 then (gamFirstSectorRadShiftQ cert bi : ℝ) * scaledNormRadius D (D.boundary.owner (bndNode secBase))
   else 0)

private theorem fanGamShift_sector_eq_Ico (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B) (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (s : Fin D.m) (off g : Nat) (firstRad : Bool) (hBound : off + g ≤ if sj then b.L1 else b.L0) (hFR : g ≠ 0 → (firstRad = true ↔ ((if sj then b.gY else b.gX) = 0 ∧ 1 ≤ (if sj then b.L1 else b.L0) ∧ off = 0))) :
    let secBase := if sj then b.gX + b.L0 + b.gY else b.gX
    fanGamShift D bndNode cert bi b s (secBase + off) g (gamSectorLShiftQ cert bi sj) none firstRad =
      ∑ u ∈ Finset.Ico off (off + g), sectorArcGamTerm D bndNode cert bi b sj u := by
  intro secBase; unfold fanGamShift sectorArcGamTerm
  rw [show Finset.Ico off (off + g) = (Finset.range g).image (fun a_i => off + a_i) by
    ext u; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨u - off, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega]
  rw [Finset.sum_image (fun a1 _ a2 _ h => by omega)]
  refine Finset.sum_congr rfl fun a_i ha => ?_
  have haLt : a_i < g := Finset.mem_range.mp ha
  have hgNe : g ≠ 0 := by omega
  have h1L : 1 ≤ if sj then b.L1 else b.L0 := by omega
  have hCond : ((a_i == 0 && firstRad) = true) ↔
      (off + a_i = 0 ∧ (if sj then b.gY else b.gX) = 0) := by
    simp only [Bool.and_eq_true, beq_iff_eq, hFR hgNe]
    constructor
    · rintro ⟨rfl, hg0, _, hoff0⟩; exact ⟨by omega, hg0⟩
    · rintro ⟨h0, hg0⟩; exact ⟨by omega, hg0, h1L, by omega⟩
  dsimp only [secBase]; simp only [Rat.cast_zero, zero_mul, zero_add, sub_zero]
  by_cases hc : off + a_i = 0 ∧ (if sj then b.gY else b.gX) = 0
  · have hct : (a_i == 0 && firstRad) = true := hCond.mpr hc; rw [Nat.add_assoc]; simp only [hct, ↓reduceIte, hc, and_self, Nat.add_zero]
  · have hcf : (a_i == 0 && firstRad) = false := Bool.eq_false_iff.mpr fun h => hc (hCond.mp h); rw [Nat.add_assoc]; simp only [hcf, Bool.false_eq_true, ↓reduceIte, hc, Rat.cast_zero, zero_mul, add_zero]

private theorem sum_Ico_telescope (a : Nat) (f : Nat → Nat) (g : Nat → ℝ) (hf0 : f 0 = 0) (hmono : ∀ k < a, f k ≤ f (k + 1)) : (∑ r : Fin a, ∑ u ∈ Finset.Ico (f r.val) (f (r.val + 1)), g u) =
      ∑ u ∈ Finset.range (f a), g u := by
  induction a with
  | zero => simp [hf0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (fun k hk => hmono k (Nat.lt_succ_of_lt hk))]
    have hle : f n ≤ f (n + 1) := hmono n (Nat.lt_succ_self n); have h0 : 0 ≤ f n := Nat.zero_le _; rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g h0 hle]

private theorem portX_dual_le_oracle (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (e0 e1 : D2EndState) (hcapL1 : e1.lastOut.gCap ≤ 2) (hcapF0 : e0.firstOut.gCap ≤ 2) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) :
    let P := extractCentralPatchData D hT hCore; let bktDP := cert.bucketDPs[bi]'hbi; let b := bktDP.bucket; let bg := hGen.bktGen bi hbi; let fanX := bktDP.fansX.getD (bg.fanXId e1.lastOut e0.firstOut) ⟨#[], #[], #[], #[]⟩; let spX := buildD2PortFanSpec cert bi b false e1.lastOut e0.firstOut; let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, bridge.pX ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut) → (∑ kE ∈ shellBoundaryEdges D bridge.pX, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + fanGamShift D ctx.bndNode cert bi b bridge.pX 0 b.gX 0 (some false) false ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanX none) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      bridge.pX = cd.sCut →
      ∀ hlt : aCut.val < spX.cutOpts.length, (∑ kE ∈ shellBoundaryEdges D bridge.pX, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanX
            (some (slotCutOpt bg (spX.cutOpts[aCut.val]'hlt)))) := by
  intro P bktDP b bg fanX spX oc; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd; have ha0 := S.a0_ge_two
  let r00 : Fin S.a0 := ⟨0, by omega⟩
  have h0Len : 0 < (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
      (physCh0 D hT S hCore hPockets hBnd) e1 e0 r00).length := by
    rw [stepRimEntries_length]; omega
  obtain ⟨hlt0, hget0⟩ := ctx.hGet0 r00 0 h0Len
  have hoff0 : rimOff0 S hCore hPockets r00.val + 0 = 0 := by simp [r00, rimOff0_zero]
  have hk0 : 0 < P.size := hoff0 ▸ hlt0; rw [stepRimEntries_get0] at hget0
  have hEnt0 :
      let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1))
      allEntries[0]'(ctx.hLen.symm ▸ hk0) = stepRimCoreEntry cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0 r00 := by
    simpa only [hoff0] using hget0
  have hEntry :
      let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1)); let ent := allEntries[0]'(ctx.hLen.symm ▸ hk0); let xyOn := d2XyOn cert.flags b
      let sX : D2SiteSig := ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      sX = ent.sig ∧
      (1 ≤ sX.g → portFanOL xyOn false b.gX e1.lastOut = ent.oL ∧ portFanOR xyOn false b.gX e0.firstOut = ent.oR) ∧
      (∀ pos, pos + 1 < sX.g → o3Label (hasSecTag cert.flags) (hasKeepO3Gb cert.flags) sX.g pos sX.isTip
          (max 1 e1.lastOut.gCap) (max 1 e0.firstOut.gCap) sX.sjt sX.pt = ent.oIn pos) := by
    dsimp only; rw [hEnt0]; unfold stepRimCoreEntry
    simp only [r00, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, fun h1 => ⟨by simp [h1], by simp [h1]⟩, fun _ _ => trivial⟩
  have hMem : (∀ sf ∈ spX.faces, D2BucketGenFaceMem cert bi b sf) ∧ (∀ sb ∈ spX.bnds, D2BucketGenOrdBndMem cert bi b sb) ∧
      (∀ c ∈ spX.cutOpts, D2BucketGenFaceMem cert bi b c.2.2.1 ∧ D2BucketGenCutBndMem cert bi b c.2.2.2) :=
    ⟨fun sf hf => Or.inr (Or.inr ⟨false, e1.lastOut, e0.firstOut, hcapL1, hcapF0, Or.inl hf⟩), fun sb hb => Or.inr ⟨false, e1.lastOut, e0.firstOut, hcapL1, hcapF0, hb⟩, fun c hc => ⟨Or.inr (Or.inr ⟨false, e1.lastOut, e0.firstOut, hcapL1, hcapF0, Or.inr ⟨c, hc, rfl⟩⟩), Or.inr ⟨false, e1.lastOut, e0.firstOut, hcapL1, hcapF0, c, hc, rfl⟩⟩⟩
  have hSoo := sooFan_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hgMaxCore hgMaxTip e0 e1 ctx 0 hk0 ⟨if d2XyOn cert.flags b then 11 else 1, b.gX, false, 0, 0⟩ (portFanOL (d2XyOn cert.flags b) false b.gX e1.lastOut) (portFanOR (d2XyOn cert.flags b) false b.gX e0.firstOut) (max 1 e1.lastOut.gCap) (max 1 e0.firstOut.gCap) 0 (some false) false
    hEntry (fun _ => rfl) hMem.1 hMem.2.1 hMem.2.2
  have hv0 : P.vertex ((finRotate P.size)^[0]
      (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by omega⟩).iStart) = bridge.pX := hcyc.1
  have hgXEq : physicalEffFan D hT hCore hBnd bridge.pX = b.gX := by
    have h := ctx.hSigG 0 hk0; rw [hEnt0, hv0] at h; simpa [stepRimCoreEntry, r00] using h.symm
  have hFanC := bg.fanX_complete e1.lastOut e0.firstOut hcapL1 hcapF0
  have hFaceEq : (fanX.faceIdxs.toList.map oc.faceVal).sum =
      ((spX.faces.map bg.faceSlot).map oc.faceVal).sum := by rw [hFanC.2.1]
  have hBndEq : (fanX.bndIdxs.toList.map oc.bndOrdVal).sum =
      ((spX.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum := by rw [hFanC.2.2.1]
  constructor
  · intro hOrd; have h1 := hSoo.1 (by rwa [hv0])
    dsimp only at h1
    rw [hv0, hgXEq] at h1; simp only [Finset.range_zero, Finset.sum_empty] at h1; unfold evalD2EndpointFanReal; rw [hFaceEq, hBndEq]; exact h1
  · intro hT1 cd aCut hsCut hlt; subst hT1; have h1 := hSoo.2 rfl (by rw [hv0]; exact hsCut); obtain ⟨hc', hle⟩ := h1
    dsimp only at hle
    rw [hv0] at hle
    have haCutLt : aCut.val < b.gX := by rw [← hgXEq, hsCut]; exact aCut.isLt
    have hAt := buildD2PortFanSpec_cutOpt_at cert bi b false e1.lastOut e0.firstOut he1 (by simpa using haCutLt); obtain ⟨hcl, _, hFMem, hBMem⟩ := hAt
    have hFM : (slotCutOpt bg (spX.cutOpts[aCut.val]'hlt)).ordFaceIdx ∈ fanX.faceIdxs.toList := by rw [hFanC.2.1]; exact List.mem_map_of_mem hFMem
    have hBM : (slotCutOpt bg (spX.cutOpts[aCut.val]'hlt)).ordBndIdx ∈ fanX.bndIdxs.toList := by rw [hFanC.2.2.1]; exact List.mem_map_of_mem hBMem
    rw [evalD2EndpointFanReal_some_eq oc.faceVal oc.bndOrdVal oc.bndCutVal fanX _ hFM hBM, hFaceEq, hBndEq]; simpa only [slotCutOpt, spX, buildD2PortFanSpec, Bool.false_eq_true, ↓reduceIte, b, bktDP] using hle

private theorem portY_dual_le_oracle (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (hcapL0 : e0.lastOut.gCap ≤ 2) (hcapF1 : e1.firstOut.gCap ≤ 2) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) :
    let P := extractCentralPatchData D hT hCore; let bktDP := cert.bucketDPs[bi]'hbi; let b := bktDP.bucket; let bg := hGen.bktGen bi hbi; let fanY := bktDP.fansY.getD (bg.fanYId e0.lastOut e1.firstOut) ⟨#[], #[], #[], #[]⟩; let spY := buildD2PortFanSpec cert bi b true e0.lastOut e1.firstOut; let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, bridge.pY ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut) → (∑ kE ∈ shellBoundaryEdges D bridge.pY, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + fanGamShift D ctx.bndNode cert bi b bridge.pY (b.gX + b.L0) b.gY 0 (some true) false ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanY none) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      bridge.pY = cd.sCut →
      ∀ hlt : aCut.val < spY.cutOpts.length, (∑ kE ∈ shellBoundaryEdges D bridge.pY, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanY
            (some (slotCutOpt bg (spY.cutOpts[aCut.val]'hlt)))) := by
  intro P bktDP b bg fanY spY oc; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd; have ha1 := S.a1_ge_two; let tot0 := rimOff0 S hCore hPockets S.a0
  let r10 : Fin S.a1 := ⟨0, by omega⟩
  have h1Len : 0 < (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
      (physCh1 D hT S hCore hPockets hBnd) e0 e1 r10).length := by
    rw [stepRimEntries_length]; omega
  obtain ⟨hlt1, hget1⟩ := ctx.hGet1 r10 0 h1Len
  have hoff1 : tot0 + rimOff1 S hCore hPockets r10.val + 0 = tot0 := by simp [r10, rimOff1_zero]
  have hkY : tot0 < P.size := hoff1 ▸ hlt1; rw [stepRimEntries_get0] at hget1
  have hEntY :
      let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1))
      allEntries[tot0]'(ctx.hLen.symm ▸ hkY) = stepRimCoreEntry cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1 r10 := by
    simpa only [hoff1, tot0, b] using hget1
  have hEntry :
      let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1)); let ent := allEntries[tot0]'(ctx.hLen.symm ▸ hkY); let xyOn := d2XyOn cert.flags b
      let sY : D2SiteSig := ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
      sY = ent.sig ∧
      (1 ≤ sY.g → portFanOL xyOn true b.gY e0.lastOut = ent.oL ∧ portFanOR xyOn true b.gY e1.firstOut = ent.oR) ∧
      (∀ pos, pos + 1 < sY.g → o3Label (hasSecTag cert.flags) (hasKeepO3Gb cert.flags) sY.g pos sY.isTip
          (max 1 e0.lastOut.gCap) (max 1 e1.firstOut.gCap) sY.sjt sY.pt = ent.oIn pos) := by
    dsimp only; rw [hEntY]; unfold stepRimCoreEntry
    simp only [r10, ↓reduceDIte, ↓reduceIte]; exact ⟨trivial, fun h1 => ⟨by simp [h1], by simp [h1]⟩, fun _ _ => trivial⟩
  have hMem : (∀ sf ∈ spY.faces, D2BucketGenFaceMem cert bi b sf) ∧ (∀ sb ∈ spY.bnds, D2BucketGenOrdBndMem cert bi b sb) ∧
      (∀ c ∈ spY.cutOpts, D2BucketGenFaceMem cert bi b c.2.2.1 ∧ D2BucketGenCutBndMem cert bi b c.2.2.2) :=
    ⟨fun sf hf => Or.inr (Or.inr ⟨true, e0.lastOut, e1.firstOut, hcapL0, hcapF1, Or.inl hf⟩), fun sb hb => Or.inr ⟨true, e0.lastOut, e1.firstOut, hcapL0, hcapF1, hb⟩, fun c hc => ⟨Or.inr (Or.inr ⟨true, e0.lastOut, e1.firstOut, hcapL0, hcapF1, Or.inr ⟨c, hc, rfl⟩⟩), Or.inr ⟨true, e0.lastOut, e1.firstOut, hcapL0, hcapF1, c, hc, rfl⟩⟩⟩
  have hSoo := sooFan_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hgMaxCore hgMaxTip e0 e1 ctx tot0 hkY ⟨if d2XyOn cert.flags b then 12 else 1, b.gY, false, 0, 0⟩ (portFanOL (d2XyOn cert.flags b) true b.gY e0.lastOut) (portFanOR (d2XyOn cert.flags b) true b.gY e1.firstOut) (max 1 e0.lastOut.gCap) (max 1 e1.firstOut.gCap) 0 (some true) false
    hEntry (fun _ => rfl) hMem.1 hMem.2.1 hMem.2.2
  have hvY : P.vertex ((finRotate P.size)^[tot0]
      (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart) = bridge.pY := by
    rw [← hcyc.2.2.2.1]; exact hcyc.2.1
  have hgYEq : physicalEffFan D hT hCore hBnd bridge.pY = b.gY := by
    have h := ctx.hSigG tot0 hkY; rw [hEntY, hvY] at h; simpa [stepRimCoreEntry, r10] using h.symm
  have hpre := physSector_walk_preconditions D hT hReg S hCore hPockets hBnd cert hGen b hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6
  have hEffX : physicalEffFan D hT hCore hBnd bridge.pX = b.gX := by
    have h := hpre.2.2.2.2.1; dsimp only [physGNxt1] at h
    have hEq : (⟨S.a1 - 1, by omega⟩ : Fin S.a1).succ = ⟨S.a1, Nat.lt_succ_self S.a1⟩ := Fin.ext (by simp; omega)
    rwa [hEq, S.core1_end] at h
  have hCumY : (∑ j ∈ Finset.range tot0, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j]
      (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart))) =
      b.gX + b.L0 := by
    have h := (rimCum_sector_offsets D hT hReg S hCore hPockets hBnd).2.2.2.1
    dsimp only at h
    rw [h, hEffX, hpre.2.2.2.2.2.2.2.2.2.1]
  have hFanC := bg.fanY_complete e0.lastOut e1.firstOut hcapL0 hcapF1
  have hFaceEq : (fanY.faceIdxs.toList.map oc.faceVal).sum =
      ((spY.faces.map bg.faceSlot).map oc.faceVal).sum := by rw [hFanC.2.1]
  have hBndEq : (fanY.bndIdxs.toList.map oc.bndOrdVal).sum =
      ((spY.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum := by rw [hFanC.2.2.1]
  constructor
  · intro hOrd; have h1 := hSoo.1 (by rwa [hvY])
    dsimp only at h1
    rw [hvY, hgYEq, hCumY] at h1; unfold evalD2EndpointFanReal; rw [hFaceEq, hBndEq]; exact h1
  · intro hT1 cd aCut hsCut hlt; subst hT1; have h1 := hSoo.2 rfl (by rw [hvY]; exact hsCut); obtain ⟨hc', hle⟩ := h1
    dsimp only at hle
    rw [hvY] at hle
    have haCutLt : aCut.val < b.gY := by rw [← hgYEq, hsCut]; exact aCut.isLt
    have hAt := buildD2PortFanSpec_cutOpt_at cert bi b true e0.lastOut e1.firstOut he1 (by simpa using haCutLt); obtain ⟨hcl, _, hFMem, hBMem⟩ := hAt
    have hFM : (slotCutOpt bg (spY.cutOpts[aCut.val]'hlt)).ordFaceIdx ∈ fanY.faceIdxs.toList := by rw [hFanC.2.1]; exact List.mem_map_of_mem hFMem
    have hBM : (slotCutOpt bg (spY.cutOpts[aCut.val]'hlt)).ordBndIdx ∈ fanY.bndIdxs.toList := by rw [hFanC.2.2.1]; exact List.mem_map_of_mem hBMem
    rw [evalD2EndpointFanReal_some_eq oc.faceVal oc.bndOrdVal oc.bndCutVal fanY _ hFM hBM, hFaceEq, hBndEq]; simpa only [slotCutOpt, spY, buildD2PortFanSpec, ↓reduceIte, b, bktDP] using hle

private theorem paidVerts_sum_eq_allEntries (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) :
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let gNxt0 := physGNxt0 D hT S hCore hBnd; let ch0 := physCh0 D hT S hCore hPockets hBnd; let gNxt1 := physGNxt1 D hT S hCore hBnd; let ch1 := physCh1 D hT S hCore hPockets hBnd; let sp0 (r : Fin S.a0) := walkStepSpec cert bi b false S.a0 gNxt0 ch0 r; let sp1 (r : Fin S.a1) := walkStepSpec cert bi b true S.a1 gNxt1 ch1 r
    (-2 : ℝ) * Real.pi * ctx.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, ctx.W.p v) = ((buildD2BasePiAngleNum cert b bg.T : ℝ) / (cert.den : ℝ)) * Real.pi - (∑ r : Fin S.a0, ((2 * ((sp0 r).paidVerts.map bg.T.pInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) -
      (∑ r : Fin S.a1, ((2 * ((sp1 r).paidVerts.map bg.T.pInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) := by
  intro b bg gNxt0 ch0 gNxt1 ch1 sp0 sp1; let P := extractCentralPatchData D hT hCore; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let svX := svOf secTag xyOn ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩; let svY := svOf secTag xyOn ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1)); have hpre := physSector_walk_preconditions D hT hReg S hCore hPockets hBnd cert hGen b hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6
  have hE01 : walkPrefixE S.a0 ch0 S.a0 + walkPrefixE S.a1 ch1 S.a1 = cert.K - b.a0 - b.a1 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStepPaid : ∀ (sj : Bool) (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (ePrev eNext : D2EndState) (ha : a = if sj then b.a1 else b.a0) (ha2 : 2 ≤ a) (hgEnd : gNxt ⟨a - 1, by omega⟩ = if sj then b.gX else b.gY) (hgCore : ∀ r : Fin a, r.val + 1 < a → gNxt r ≤ cert.gMaxCore) (hch : ∀ r : Fin a, match ch r with
        | .c2 => True
        | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip
        | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip)
      (hSumL : walkPrefixL a gNxt ch a = if sj then b.L1 else b.L0)
      (hSumE : walkPrefixE a ch a ≤ cert.K - b.a0 - b.a1) (r : Fin a),
      ((walkStepSpec cert bi b sj a gNxt ch r).paidVerts.map bg.T.pInt).sum + (if r.val = 0 then bg.T.pInt (if sj then svY else svX) else 0) =
      ((stepRimEntries cert b sj a gNxt ch ePrev eNext r).map
        (fun e => bg.T.pInt (svOf secTag xyOn e.sig))).sum := by
    intro sj a gNxt ch ePrev eNext ha ha2 hgEnd hgCore hch hSumL hSumE r; have hwn := walkNode_invariants_and_admissible cert bi b sj a gNxt ch ha ha2 hgEnd hgCore hch hSumL hSumE; unfold walkStepSpec buildD2StepSpec stepRimEntries stepRimCoreEntry
    by_cases hr0 : r.val = 0
    · have hroot : walkNode cert bi b sj a gNxt ch r.val (Nat.le_of_lt r.isLt) = .root := by
        simp [hr0, walkNode]
      rw [hroot]
      cases ch r <;> cases sj <;> simp [hr0, svX, svY, secTag, xyOn] <;> ring
    · obtain ⟨st, hst, ht, _, _, hg, _, _, _⟩ := (hwn.1 r.val r.isLt).2 (by omega); rw [hst]
      cases ch r <;> cases sj <;>
        simp [hr0, ht, hg, Nat.pos_of_ne_zero hr0, secTag, xyOn] <;> ring
  have hMapSumFin : ∀ (n : Nat) (f : Fin n → List D2RimEntry) (g : D2RimEntry → Int), (((List.finRange n).flatMap f).map g).sum = ∑ r : Fin n, ((f r).map g).sum := by
    intro n
    induction n with
    | zero => intro f g; simp
    | succ m ih =>
      intro f g; rw [List.finRange_succ, List.flatMap_cons, List.map_append, List.sum_append, List.flatMap_map, Fin.sum_univ_succ]; congr 1; exact ih (fun r => f r.succ) g
  have hAllSum : (∑ j : Fin P.size, (bg.T.pInt (svOf secTag xyOn (allEntries[j.val]'(ctx.hLen.symm ▸ j.isLt)).sig) : ℝ)) = ((bg.T.pInt svX : ℝ) + (bg.T.pInt svY : ℝ) + (∑ r : Fin S.a0, (((sp0 r).paidVerts.map bg.T.pInt).sum : ℝ)) +
        (∑ r : Fin S.a1, (((sp1 r).paidVerts.map bg.T.pInt).sum : ℝ))) := by
    have hL : (∑ j : Fin P.size, bg.T.pInt (svOf secTag xyOn (allEntries[j.val]'(ctx.hLen.symm ▸ j.isLt)).sig)) =
        (allEntries.map (fun e => bg.T.pInt (svOf secTag xyOn e.sig))).sum := by
      have h1 : ∀ (xs : List D2RimEntry) (n : Nat) (hn : xs.length = n) (F : D2RimEntry → Int), (∑ j : Fin n, F (xs[j.val]'(hn.symm ▸ j.isLt))) = (xs.map F).sum := by
        intro xs
        induction xs with
        | nil => intro n hn F; subst hn; simp
        | cons x rest ih =>
          intro n hn F; have hns : n = rest.length + 1 := hn.symm; subst hns; rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]; congr 1; exact ih rest.length rfl F
      exact h1 allEntries P.size ctx.hLen (fun e => bg.T.pInt (svOf secTag xyOn e.sig))
    have hInt : (allEntries.map (fun e => bg.T.pInt (svOf secTag xyOn e.sig))).sum = bg.T.pInt svX + bg.T.pInt svY + (∑ r : Fin S.a0, ((sp0 r).paidVerts.map bg.T.pInt).sum) +
          (∑ r : Fin S.a1, ((sp1 r).paidVerts.map bg.T.pInt).sum) := by
      dsimp only [allEntries]; rw [List.map_append, List.sum_append, hMapSumFin S.a0, hMapSumFin S.a1]
      have hS0 : (∑ r : Fin S.a0, ((stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).map (fun e => bg.T.pInt (svOf secTag xyOn e.sig))).sum) =
          (∑ r : Fin S.a0, ((sp0 r).paidVerts.map bg.T.pInt).sum) + bg.T.pInt svX := by
        have h : (∑ r : Fin S.a0, ((stepRimEntries cert b false S.a0 gNxt0 ch0 e1 e0 r).map (fun e => bg.T.pInt (svOf secTag xyOn e.sig))).sum) = ∑ r : Fin S.a0, (((sp0 r).paidVerts.map bg.T.pInt).sum +
              if r.val = 0 then bg.T.pInt svX else 0) :=
          Finset.sum_congr rfl fun r _ =>
            (hStepPaid false S.a0 gNxt0 ch0 e1 e0 hpre.1 S.a0_ge_two hpre.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.1 (by omega) r).symm
        rw [h, Finset.sum_add_distrib]; congr 1
        have h0 : (∑ r : Fin S.a0, if r.val = 0 then bg.T.pInt svX else 0) = bg.T.pInt svX := by
          have hmem : (⟨0, by have := S.a0_ge_two; omega⟩ : Fin S.a0) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem]; simp only [↓reduceIte]
          have hz : (∑ r ∈ Finset.univ.erase (⟨0, by have := S.a0_ge_two; omega⟩ : Fin S.a0),
              if r.val = 0 then bg.T.pInt svX else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by
              have hne : r.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0); simp [hne]
          rw [hz, add_zero]
        exact h0
      have hS1 : (∑ r : Fin S.a1, ((stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).map (fun e => bg.T.pInt (svOf secTag xyOn e.sig))).sum) =
          (∑ r : Fin S.a1, ((sp1 r).paidVerts.map bg.T.pInt).sum) + bg.T.pInt svY := by
        have h : (∑ r : Fin S.a1, ((stepRimEntries cert b true S.a1 gNxt1 ch1 e0 e1 r).map (fun e => bg.T.pInt (svOf secTag xyOn e.sig))).sum) = ∑ r : Fin S.a1, (((sp1 r).paidVerts.map bg.T.pInt).sum +
              if r.val = 0 then bg.T.pInt svY else 0) :=
          Finset.sum_congr rfl fun r _ =>
            (hStepPaid true S.a1 gNxt1 ch1 e0 e1 hpre.2.1 S.a1_ge_two hpre.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.1 (by omega) r).symm
        rw [h, Finset.sum_add_distrib]; congr 1
        have h0 : (∑ r : Fin S.a1, if r.val = 0 then bg.T.pInt svY else 0) = bg.T.pInt svY := by
          have hmem : (⟨0, by have := S.a1_ge_two; omega⟩ : Fin S.a1) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem]; simp only [↓reduceIte]
          have hz : (∑ r ∈ Finset.univ.erase (⟨0, by have := S.a1_ge_two; omega⟩ : Fin S.a1),
              if r.val = 0 then bg.T.pInt svY else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by
              have hne : r.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0); simp [hne]
          rw [hz, add_zero]
        exact h0
      rw [hS0, hS1]; ring
    have hCast := congrArg (Int.cast (R := ℝ)) (hL.trans hInt); simpa only [Int.cast_sum, Int.cast_add] using hCast
  rw [ctx.hWL, ctx.hWpIntSum]; rw [hAllSum]; unfold buildD2BasePiAngleNum; simp only [Int.cast_mul, Int.cast_add, Int.cast_neg, Int.cast_ofNat, mul_div_assoc, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]; ring

private theorem walkPrefixL_mono (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) {k1 k2 : Nat} (h : k1 ≤ k2) :
    walkPrefixL a gNxt ch k1 ≤ walkPrefixL a gNxt ch k2 :=
  Finset.sum_le_sum fun r _ => by split_ifs <;> omega

/-! ### Section 4c: Unified Sector-0 & Sector-1 Step K2 Bounds -/

private structure D2BlockSpecOut where
  oBlkL : D2OuterLabel
  oRight : D2OutOpt
  fb : List D2SymFace
  bb : List D2SymBnd
  cb : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)
  ieb : List D2IeLabel

private def d2BlockSpec (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (sCur sNxt : D2SiteSig) (lCur : Nat) (glSo1 glSo2 : ℚ) (radBlk : Bool)
    (ch : D2StepChoice) : D2BlockSpecOut :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let tieC6Ie := hasTieC6Ie cert.flags; let aj := if sj then b.a1 else b.a0; let tau : D2VertLabel := .deep (aj + 2); let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt; let ekSd1 : D2EdgeLabel := .sd (if sCur.xb == 0 then .sd0 else .sdR) (aj + 2)
  let ekSd2 : D2EdgeLabel := .sd (if sNxt.xb == 0 then .sd0 else .sdL) (aj + 2); let gLc : ℚ := gamSectorLShiftQ cert bi sj
  match ch with
  | .c2 =>
      let oR := oBetween secTag xyOn b sj sCur sNxt lCur; let eid := c2IeKey secTag xyOn sjt sv1 sv2; let fDss : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eid, 1, 0⟩⟩; let fSso : D2SymFace := ⟨⟨sv1, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eid, -1, 0⟩, ⟨sv2, some (soKey sv1 oR .soR sCur.g), 1, none, 0, glSo1⟩⟩
      ⟨oR, mkOutOpt sNxt.g sNxt.isTip, [fDss, fSso], [], [], [eid]⟩
  | .c4 gT =>
      let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩; let svT := svOf secTag xyOn sT; let oL := oBetween secTag xyOn b sj sCur sT lCur; let oR := oBetween secTag xyOn b sj sT sNxt (lCur + gT); let eR := c4IeKey secTag xyOn 0 sjt sv1 sv2 svT; let eL := c4IeKey secTag xyOn 1 sjt sv1 sv2 svT; let e2 := c4IeKey secTag xyOn 2 sjt sv1 sv2 svT
      let fDss : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eR, 1, 0⟩⟩; let fSss : D2SymFace := ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩
      let fOL : D2SymFace := ⟨⟨sv1, some (soKey svT oL .soL gT), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some eL, -1, 0⟩, ⟨svT, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩; let fOR : D2SymFace := ⟨⟨svT, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some e2, -1, 0⟩, ⟨sv2, some (soKey svT oR .soR gT), 1, none, 0, 0⟩⟩
      let fanT := buildD2SooFan cert bi b sT oL oR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) gLc none radBlk
      ⟨oL, ⟨min gT 2, true⟩, [fDss, fSss, fOL, fOR] ++ fanT.faces, fanT.bnds, fanT.cutOpts, [eR, eL, e2]⟩
  | .c6 diag gA gB =>
      let ptA : Nat := if secTag then 1 else 0; let ptB : Nat := if secTag then 2 else 0; let sA : D2SiteSig := ⟨0, gA, true, sjt, ptA⟩; let sB : D2SiteSig := ⟨0, gB, true, sjt, ptB⟩; let svA := svOf secTag xyOn sA; let svB := svOf secTag xyOn sB; let oL := oBetween secTag xyOn b sj sCur sA lCur; let oM := oBetween secTag xyOn b sj sA sB (lCur + gA); let oR := oBetween secTag xyOn b sj sB sNxt (lCur + gA + gB)
      let e12 := c6IeKey secTag xyOn tieC6Ie 0 sjt sv1 sv2 svA svB diag; let e1A := c6IeKey secTag xyOn tieC6Ie 1 sjt sv1 sv2 svA svB diag; let eAB := c6IeKey secTag xyOn tieC6Ie 2 sjt sv1 sv2 svA svB diag; let eB2 := c6IeKey secTag xyOn tieC6Ie 3 sjt sv1 sv2 svA svB diag; let eDg := c6IeKey secTag xyOn tieC6Ie 4 sjt sv1 sv2 svA svB diag
      let fDss : D2SymFace := ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some e12, 1, 0⟩⟩
      let (fS1, fS2) : D2SymFace × D2SymFace :=
        if !diag then (⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩, ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩)
        else (⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩, ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩)
      let fOL : D2SymFace := ⟨⟨sv1, some (soKey svA oL .soL gA), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some e1A, -1, 0⟩, ⟨svA, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩; let fOM : D2SymFace := ⟨⟨svA, some (soKey svB oM .soL gB), -1, none, 0, 0⟩, ⟨.outer oM, none, 0, some eAB, -1, 0⟩, ⟨svB, some (soKey svA oM .soR gA), 1, none, 0, 0⟩⟩
      let fOR : D2SymFace := ⟨⟨svB, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eB2, -1, 0⟩, ⟨sv2, some (soKey svB oR .soR gB), 1, none, 0, 0⟩⟩; let radA := radBlk && decide (1 ≤ gA); let radB := radBlk && gA == 0 && decide (1 ≤ gB); let fanA := buildD2SooFan cert bi b sA oL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) gLc none radA
      let fanB := buildD2SooFan cert bi b sB oM oR (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) gLc none radB
      ⟨oL, mkOutOpt gA true, [fDss, fS1, fS2, fOL, fOM, fOR] ++ fanA.faces ++ fanB.faces, fanA.bnds ++ fanB.bnds, fanA.cutOpts ++ fanB.cutOpts, [e12, e1A, eAB, eB2, eDg]⟩

private theorem buildD2StepSpec_root_eq (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (gNxt : Nat) (ch : D2StepChoice) :
    let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let aj := if sj then b.a1 else b.a0; let Lj := if sj then b.L1 else b.L0; let gPort := if sj then b.gY else b.gX; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
    let sCur : D2SiteSig :=
      if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
      else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if 0 + 1 == aj then sEnd else ⟨0, gNxt, false, sjt, 0⟩; let radBlk : Bool := (gPort == 0 && decide (1 ≤ Lj)); let glSo1 : ℚ := if !sj && (0 == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0; let glSo2 : ℚ := if !sj && (0 + 1 == aj) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0; let blk := d2BlockSpec cert bi b sj sCur sNxt 0 glSo1 glSo2 radBlk ch
    let sp := buildD2StepSpec cert bi b sj .root gNxt ch
    sp.faces = blk.fb ∧ sp.bnds = blk.bb ∧ sp.cutOpts = blk.cb ∧ sp.ieKeys = blk.ieb := by
  cases sj <;> cases ch <;>
    simp [buildD2StepSpec, d2BlockSpec]

private theorem buildD2StepSpec_mid_eq (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (st : D2StepState) (hPos : 0 < st.t) (gNxt : Nat) (ch : D2StepChoice) :
    let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let aj := if sj then b.a1 else b.a0; let Lj := if sj then b.L1 else b.L0; let gPort := if sj then b.gY else b.gX; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let sCur : D2SiteSig := ⟨0, st.gCur, false, sjt, 0⟩
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if st.t + 1 == aj then sEnd else ⟨0, gNxt, false, sjt, 0⟩; let needRad : Bool := (st.lCur - st.gCur == 0 && gPort == 0 && decide (1 ≤ Lj)); let radSCur : Bool := needRad && decide (0 < st.gCur); let radBlk : Bool := needRad && !decide (0 < st.gCur); let glSo1 : ℚ := if !sj && (st.t == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0
    let glSo2 : ℚ := if !sj && (st.t + 1 == aj) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0; let blk := d2BlockSpec cert bi b sj sCur sNxt st.lCur glSo1 glSo2 radBlk ch; let fanC := buildD2SooFan cert bi b sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ cert bi sj) none radSCur; let sp := buildD2StepSpec cert bi b sj (.mid st) gNxt ch
    sp.faces = blk.fb ++ fanC.faces ∧ sp.bnds = blk.bb ++ fanC.bnds ∧
    sp.cutOpts = blk.cb ++ fanC.cutOpts ∧ sp.ieKeys = blk.ieb := by
  have hNe0 : (st.t == 0) = false := beq_false_of_ne (by omega)
  cases sj <;> cases ch <;>
    simp [buildD2StepSpec, d2BlockSpec, hPos, hNe0]

private def secStepLEnd (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if hk : k < a then walkPrefixL a gNxt ch k - gNxt ⟨k - 1, by omega⟩
  else walkPrefixL a gNxt ch a

private theorem secStepLEnd_succ (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) :
    secStepLEnd a gNxt ch (r.val + 1) = walkPrefixL a gNxt ch r.val + (ch r).tipFanSum := by
  unfold secStepLEnd; have hne0 : r.val + 1 ≠ 0 := Nat.succ_ne_zero _; simp only [hne0, ↓reduceIte]; have hsucc := walkPrefixL_succ a gNxt ch r
  by_cases hlt : r.val + 1 < a
  · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hsucc ⊢
    have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin a) = r := Fin.ext (by simp)
    change walkPrefixL a gNxt ch (r.val + 1) - gNxt ⟨r.val + 1 - 1, by omega⟩ = _
    rw [hidx, hsucc]; omega
  · have heq : r.val + 1 = a := by omega
    simp only [hlt, ↓reduceDIte, ↓reduceIte] at hsucc ⊢; change walkPrefixL a gNxt ch a = _; rw [congrArg (walkPrefixL a gNxt ch) heq.symm, hsucc]; omega

private structure D2SecCtx
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size)
    (e0 e1 : D2EndState)
    (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1)
    (sj : Bool) where
  a : Nat
  haGe2 : 2 ≤ a
  haEq : a = if sj then (cert.bucketDPs[bi]'hbi).bucket.a1 else (cert.bucketDPs[bi]'hbi).bucket.a0
  dSite : Fin D.m
  hWpD : ctx.W.p dSite =
    ((hGen.bktGen bi hbi).T.pInt (.deep ((if sj then (cert.bucketDPs[bi]'hbi).bucket.a1
      else (cert.bucketDPs[bi]'hbi).bucket.a0) + 2)) : ℝ) / (cert.den : ℝ)
  core : Fin (a + 1) → Fin D.m
  dss : Fin a → D.Face
  hCoreDeep : ∀ j : Fin (a + 1), core j ∈ deepShellSites D
  hCoreStart : core 0 = if sj then bridge.pY else bridge.pX
  hCoreEnd : core ⟨a, Nat.lt_succ_self a⟩ = if sj then bridge.pX else bridge.pY
  hDssVal : ∀ r : Fin a, (dss r).val = {dSite, core r.castSucc, core r.succ}
  hDssEdge : ∀ r : Fin a, (core r.castSucc, core r.succ) ∈ directedEdges (positiveTriangle (dss r))
  geo : ∀ r : Fin a, D2StepGeometry D (core r.castSucc) (core r.succ) (dss r)
  rim : ∀ r : Fin a, D2StepRimData D (extractCentralPatchData D hT hCore)
    (core r.castSucc) (core r.succ) (dss r) (geo r)
  hPocketsSub : ∀ r : Fin a, (geo r).pocketSites ⊆ pureShellSites D
  gNxt : Fin a → Nat
  ch : Fin a → D2StepChoice
  hGNxtDef : ∀ r : Fin a, gNxt r = physicalEffFan D hT hCore hBnd (core r.succ)
  hChDef : ∀ r : Fin a, ch r = physStepChoice (rim r) (physicalEffFan D hT hCore hBnd)
  ePrev : D2EndState
  eNext : D2EndState
  heNext : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket sj a gNxt ch a le_rfl = .endNode eNext
  hGEnd : gNxt ⟨a - 1, by omega⟩ =
    if sj then (cert.bucketDPs[bi]'hbi).bucket.gX else (cert.bucketDPs[bi]'hbi).bucket.gY
  hGInt : ∀ r : Fin a, r.val + 1 < a → gNxt r ≤ cert.gMaxCore
  hChValid : ∀ r : Fin a, match ch r with
    | .c2 => True
    | .c4 gT => cert.allowC4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.gMaxTip
    | .c6 _ gA gB => cert.allowC6 = true ∧ gA ≤ cert.gMaxTip ∧ gB ≤ cert.gMaxTip
  hWalkL : walkPrefixL a gNxt ch a =
    if sj then (cert.bucketDPs[bi]'hbi).bucket.L1 else (cert.bucketDPs[bi]'hbi).bucket.L0
  hWalkE : walkPrefixE a ch a ≤
    cert.K - (cert.bucketDPs[bi]'hbi).bucket.a0 - (cert.bucketDPs[bi]'hbi).bucket.a1
  baseOff : Nat
  stepOff : Nat → Nat
  hStepOff0 : stepOff 0 = 0
  hStepOffSucc : ∀ r : Fin a, stepOff (r.val + 1) = stepOff r.val + 1 + blockEarDelta (geo r).kind
  hStepOffLt : ∀ r : Fin a, baseOff + stepOff r.val < (extractCentralPatchData D hT hCore).size
  hRimStart : ∀ r : Fin a, (rim r).iStart =
    (finRotate (extractCentralPatchData D hT hCore).size)^[baseOff + stepOff r.val]
      (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
  hGet : ∀ (r : Fin a) (d : Nat)
      (hd : d < (stepRimEntries cert (cert.bucketDPs[bi]'hbi).bucket sj a gNxt ch ePrev eNext r).length),
      let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket
      let allEntries :=
        ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
            (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
        ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
            (physCh1 D hT S hCore hPockets hBnd) e0 e1))
      ∃ hlt : baseOff + stepOff r.val + d < P.size,
        allEntries[baseOff + stepOff r.val + d]'(ctx.hLen.symm ▸ hlt) =
          (stepRimEntries cert b sj a gNxt ch ePrev eNext r)[d]'hd
  hEndSig :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket
    let allEntries :=
      ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
      ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    ∀ hlt : (baseOff + stepOff a) % P.size < P.size,
      (allEntries[(baseOff + stepOff a) % P.size]'(ctx.hLen.symm ▸ hlt)).sig =
        if sj then ⟨if d2XyOn cert.flags b then 11 else 1, b.gX, false, 0, 0⟩
        else ⟨if d2XyOn cert.flags b then 12 else 1, b.gY, false, 0, 0⟩
  hEndVert :
    let P := extractCentralPatchData D hT hCore
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    P.vertex ((finRotate P.size)^[(baseOff + stepOff a) % P.size] iX) = core ⟨a, Nat.lt_succ_self a⟩
  hWSDStart :
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let degD := (if sj then b.a1 else b.a0) + 2
    ctx.W.lx (core 0, dSite) = (bg.T.lxInt (.sd .sdR degD) : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (core 0, dSite) = (bg.T.leInt (.sd .sdR degD) : ℝ) / (cert.den : ℝ)
  hWSDEnd :
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let degD := (if sj then b.a1 else b.a0) + 2
    ctx.W.lx (core ⟨a, Nat.lt_succ_self a⟩, dSite) = (bg.T.lxInt (.sd .sdL degD) : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (core ⟨a, Nat.lt_succ_self a⟩, dSite) = (bg.T.leInt (.sd .sdL degD) : ℝ) / (cert.den : ℝ)
  hWSDInt : ∀ j : Fin (a + 1), 0 < j.val → j.val < a →
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let degD := (if sj then b.a1 else b.a0) + 2
    ctx.W.lx (core j, dSite) = (bg.T.lxInt (.sd .sd0 degD) : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (core j, dSite) = (bg.T.leInt (.sd .sd0 degD) : ℝ) / (cert.den : ℝ)
  hWIE : ∀ (r : Fin a) (u v : Fin D.m) (lbl : D2IeLabel),
    let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sv1 := svOf secTag xyOn (stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r).sig; let sNxt : D2SiteSig := if r.val + 1 == a then sEnd else ⟨0, gNxt r, false, sjt, 0⟩; let sv2 := svOf secTag xyOn sNxt
    stepIeLabel D.m cert b sj sv1 sv2 (ch r) (core r.castSucc) (core r.succ)
      (rim r).tipA (rim r).tipB u v = some lbl →
    ctx.W.lx (u, v) = (bg.T.ilxInt lbl : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (u, v) = (bg.T.ileInt lbl : ℝ) / (cert.den : ℝ)
  hCum :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let rimCum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX)); let secBase := if sj then b.gX + b.L0 + b.gY else b.gX
    ∀ r : Fin a,
      rimCum (baseOff + stepOff r.val + 1) = secBase + walkPrefixL a gNxt ch r.val ∧
      (0 < r.val → rimCum (baseOff + stepOff r.val) =
        secBase + (walkPrefixL a gNxt ch r.val - physicalEffFan D hT hCore hBnd (core r.castSucc)))
  hSupFirst0 : sj = false → ∀ r : Fin a, r.val = 0 → (cert.bucketDPs[bi]'hbi).bucket.gX = 0 →
    (extractCentralPatchData D hT hCore).support (rim r).iStart = D.boundary.owner (ctx.bndNode 0)
  hSupLast0 : sj = false → ∀ r : Fin a, r.val + 1 = a → (cert.bucketDPs[bi]'hbi).bucket.gY = 0 →
    (extractCentralPatchData D hT hCore).support
      ((finRotate (extractCentralPatchData D hT hCore).size)^[blockEarDelta (geo r).kind] (rim r).iStart) =
      D.boundary.owner (ctx.bndNode ((cert.bucketDPs[bi]'hbi).bucket.gX + (cert.bucketDPs[bi]'hbi).bucket.L0))

private noncomputable def d2SecCtx0 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (he0 : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) S.a0 le_rfl = .endNode e0) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) :
    D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx false :=
  let b := (cert.bucketDPs[bi]'hbi).bucket; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd; have hpre := physSector_walk_preconditions D hT hReg S hCore hPockets hBnd cert hGen b hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6; have ha0 := S.a0_ge_two; have ha1 := S.a1_ge_two
  have htot0Lt : rimOff0 S hCore hPockets S.a0 < (extractCentralPatchData D hT hCore).size := by
    have h1 := hcyc.2.2.2.2.2.1
    have h2 : S.a1 ≤ rimOff1 S hCore hPockets S.a1 := by
      unfold rimOff1
      calc S.a1 = ∑ _r : Fin S.a1, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => by simp only [j.isLt, ↓reduceIte]; omega
    omega
  have hEffX : physicalEffFan D hT hCore hBnd bridge.pX = b.gX := by
    have h := hpre.2.2.2.2.1; dsimp only [physGNxt1] at h
    have hEq : (⟨S.a1 - 1, by omega⟩ : Fin S.a1).succ = ⟨S.a1, Nat.lt_succ_self S.a1⟩ := Fin.ext (by simp; omega)
    rwa [hEq, S.core1_end] at h
  { a := S.a0
    haGe2 := ha0
    haEq := hpre.1
    dSite := bridge.d0
    hWpD := ctx.hWpD0
    core := S.core0
    dss := S.dss0
    hCoreDeep := fun j => Finset.mem_filter.mpr ⟨S.core0_shell j, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 j).symm⟩
    hCoreStart := S.core0_start
    hCoreEnd := S.core0_end
    hDssVal := S.dss0_val
    hDssEdge := S.dss0_edge
    geo := extractStepGeo0 S hCore hPockets
    rim := extractStepRimData0 D hT S hCore hPockets hBnd
    hPocketsSub := fun r z hz => by
      rw [← (stepGeo_partition_and_centralFaces hT hReg S hCore hPockets).2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩)
    gNxt := physGNxt0 D hT S hCore hBnd
    ch := physCh0 D hT S hCore hPockets hBnd
    hGNxtDef := fun _ => rfl
    hChDef := fun _ => rfl
    ePrev := e1
    eNext := e0
    heNext := he0
    hGEnd := hpre.2.2.2.1
    hGInt := hpre.2.2.2.2.2.1
    hChValid := hpre.2.2.2.2.2.2.2.1
    hWalkL := hpre.2.2.2.2.2.2.2.2.2.1
    hWalkE := Nat.le.intro hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
    baseOff := 0
    stepOff := rimOff0 S hCore hPockets
    hStepOff0 := rimOff0_zero S hCore hPockets
    hStepOffSucc := fun r => by rw [rimOff0_succ]; omega
    hStepOffLt := fun r => by
      have h0 : 0 < (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0 r).length := by rw [stepRimEntries_length]; omega
      obtain ⟨hlt, _⟩ := ctx.hGet0 r 0 h0; simpa using hlt
    hRimStart := fun r => by simpa using hcyc.2.2.1 r
    hGet := fun r d hd => by simpa using ctx.hGet0 r d hd
    hEndSig := fun hlt => by
      have hmod : (0 + rimOff0 S hCore hPockets S.a0) % (extractCentralPatchData D hT hCore).size =
          rimOff0 S hCore hPockets S.a0 := by rw [Nat.zero_add, Nat.mod_eq_of_lt htot0Lt]
      simp only [hmod]
      let r10 : Fin S.a1 := ⟨0, by omega⟩
      have hLen1 : 0 < (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1 r10).length := by rw [stepRimEntries_length]; omega
      obtain ⟨_, hget1⟩ := ctx.hGet1 r10 0 hLen1
      have hoff : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r10.val + 0 =
          rimOff0 S hCore hPockets S.a0 := by simp [r10, rimOff1_zero]
      rw [stepRimEntries_get0] at hget1
      trans (stepRimCoreEntry cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1 r10).sig
      · simpa only [hoff, b] using congrArg D2RimEntry.sig hget1
      · unfold stepRimCoreEntry; simp [r10, b]
    hEndVert := by
      dsimp only
      rw [Nat.zero_add, Nat.mod_eq_of_lt htot0Lt, ← hcyc.2.2.2.1, hcyc.2.1, S.core0_end]
    hWSDStart := by dsimp only; rw [S.core0_start]; exact ctx.hWSD.1
    hWSDEnd := by dsimp only; rw [S.core0_end]; exact ctx.hWSD.2.1
    hWSDInt := fun j hj0 hjA =>
      ctx.hWSD.2.2.1 _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hjA⟩, rfl⟩)
    hWIE := fun r u v lbl h => ctx.hWIE0 r u v lbl (by simpa using h)
    hCum := fun r => by
      have h := (rimCum_sector_offsets D hT hReg S hCore hPockets hBnd).2.2.1 r
      dsimp only at h ⊢; rw [hEffX] at h; simpa only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] using h
    hSupFirst0 := fun _ r hr0 hgX0 => by
      have hR0 := hcyc.2.2.1 r
      have hk0 : rimOff0 S hCore hPockets r.val = 0 := by rw [hr0, rimOff0_zero]
      have hkLt : 0 < (extractCentralPatchData D hT hCore).size := by omega
      rw [← owner_supIdx _ _, hR0, hk0, ctx.hSupCur 0 hkLt]; have hc1 := (rimCum_sector_offsets D hT hReg S hCore hPockets hBnd).2.1
      dsimp only at hc1; rw [hc1, hEffX, hgX0]
    hSupLast0 := fun _ r hlast _ => by
      have hR0 := hcyc.2.2.1 r
      have hsucc : rimOff0 S hCore hPockets r.val + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind + 1 =
          rimOff0 S hCore hPockets S.a0 := by
        have h1 := rimOff0_succ S hCore hPockets r
        have h2 : rimOff0 S hCore hPockets (r.val + 1) = rimOff0 S hCore hPockets S.a0 :=
          congrArg (rimOff0 S hCore hPockets) hlast
        omega
      have hlt : rimOff0 S hCore hPockets r.val + blockEarDelta (extractStepGeo0 S hCore hPockets r).kind <
          (extractCentralPatchData D hT hCore).size := by omega
      rw [← owner_supIdx _ _, hR0, ← Function.iterate_add_apply, Nat.add_comm, ctx.hSupCur _ hlt, hsucc]; have hct := (rimCum_sector_offsets D hT hReg S hCore hPockets hBnd).2.2.2.1
      dsimp only at hct; rw [hct, hEffX, hpre.2.2.2.2.2.2.2.2.2.1] }

private noncomputable def d2SecCtx1 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip)
    (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (e0 e1 : D2EndState) (he1St : walkNode cert bi (cert.bucketDPs[bi]'hbi).bucket true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) S.a1 le_rfl = .endNode e1) (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) :
    D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx true :=
  let b := (cert.bucketDPs[bi]'hbi).bucket; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd; have hpre := physSector_walk_preconditions D hT hReg S hCore hPockets hBnd cert hGen b hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6; have ha0 := S.a0_ge_two; have ha1 := S.a1_ge_two
  have hEffX : physicalEffFan D hT hCore hBnd bridge.pX = b.gX := by
    have h := hpre.2.2.2.2.1; dsimp only [physGNxt1] at h
    have hEq : (⟨S.a1 - 1, by omega⟩ : Fin S.a1).succ = ⟨S.a1, Nat.lt_succ_self S.a1⟩ := Fin.ext (by simp; omega)
    rwa [hEq, S.core1_end] at h
  have hEffY : physicalEffFan D hT hCore hBnd bridge.pY = b.gY := by
    have h := hpre.2.2.2.1; dsimp only [physGNxt0] at h
    have hEq : (⟨S.a0 - 1, by omega⟩ : Fin S.a0).succ = ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext (by simp; omega)
    rwa [hEq, S.core0_end] at h
  have hTotMod : (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1) %
      (extractCentralPatchData D hT hCore).size = 0 := by
    rw [hcyc.2.2.2.2.2.1, Nat.mod_self]
  { a := S.a1
    haGe2 := ha1
    haEq := hpre.2.1
    dSite := bridge.d1
    hWpD := ctx.hWpD1
    core := S.core1
    dss := S.dss1
    hCoreDeep := fun j => Finset.mem_filter.mpr ⟨S.core1_shell j, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 j).symm⟩
    hCoreStart := S.core1_start
    hCoreEnd := S.core1_end
    hDssVal := S.dss1_val
    hDssEdge := S.dss1_edge
    geo := extractStepGeo1 S hCore hPockets
    rim := extractStepRimData1 D hT S hCore hPockets hBnd
    hPocketsSub := fun r z hz => by
      rw [← (stepGeo_partition_and_centralFaces hT hReg S hCore hPockets).2.2.2.1]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩)
    gNxt := physGNxt1 D hT S hCore hBnd
    ch := physCh1 D hT S hCore hPockets hBnd
    hGNxtDef := fun _ => rfl
    hChDef := fun _ => rfl
    ePrev := e0
    eNext := e1
    heNext := he1St
    hGEnd := hpre.2.2.2.2.1
    hGInt := hpre.2.2.2.2.2.2.1
    hChValid := hpre.2.2.2.2.2.2.2.2.1
    hWalkL := hpre.2.2.2.2.2.2.2.2.2.2.1
    hWalkE := Nat.le.intro (by rw [Nat.add_comm]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2)
    baseOff := rimOff0 S hCore hPockets S.a0
    stepOff := rimOff1 S hCore hPockets
    hStepOff0 := rimOff1_zero S hCore hPockets
    hStepOffSucc := fun r => by rw [rimOff1_succ]; omega
    hStepOffLt := fun r => by
      have h1 : 0 < (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd)
          (physCh1 D hT S hCore hPockets hBnd) e0 e1 r).length := by rw [stepRimEntries_length]; omega
      obtain ⟨hlt, _⟩ := ctx.hGet1 r 0 h1; simpa using hlt
    hRimStart := hcyc.2.2.2.2.1
    hGet := ctx.hGet1
    hEndSig := fun hlt => by
      simp only [hTotMod]
      let r00 : Fin S.a0 := ⟨0, by omega⟩
      have hLen0 : 0 < (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd)
          (physCh0 D hT S hCore hPockets hBnd) e1 e0 r00).length := by rw [stepRimEntries_length]; omega
      obtain ⟨_, hget0⟩ := ctx.hGet0 r00 0 hLen0
      have hoff : rimOff0 S hCore hPockets r00.val + 0 = 0 := by simp [r00, rimOff0_zero]
      rw [stepRimEntries_get0] at hget0
      trans (stepRimCoreEntry cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0 r00).sig
      · simpa only [hoff, b] using congrArg D2RimEntry.sig hget0
      · unfold stepRimCoreEntry; simp [r00, b]
    hEndVert := by dsimp only; rw [hTotMod, Function.iterate_zero_apply, hcyc.1, S.core1_end]
    hWSDStart := by dsimp only; rw [S.core1_start]; exact ctx.hWSD.2.2.2.1
    hWSDEnd := by dsimp only; rw [S.core1_end]; exact ctx.hWSD.2.2.2.2.1
    hWSDInt := fun j hj0 hjA =>
      ctx.hWSD.2.2.2.2.2 _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hjA⟩, rfl⟩)
    hWIE := fun r u v lbl h => ctx.hWIE1 r u v lbl (by simpa using h)
    hCum := fun r => by
      have h := (rimCum_sector_offsets D hT hReg S hCore hPockets hBnd).2.2.2.2.2 r
      dsimp only at h ⊢
      rw [hEffX, hEffY, hpre.2.2.2.2.2.2.2.2.2.1] at h; exact h
    hSupFirst0 := fun h => by cases h
    hSupLast0 := fun h => by cases h }

private noncomputable def secStepPhysAtoms {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {bi : Nat} {hbi : bi < cert.bucketDPs.size} {e0 e1 : D2EndState} {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) : ℝ :=
  let P := extractCentralPatchData D hT hCore
  dualFaceWeight ctx.W (sec.dss r) +
  (∑ f ∈ (sec.geo r).sssFaces, dualFaceWeight ctx.W f) +
  (∑ d ∈ Finset.range (1 + blockEarDelta (sec.geo r).kind), dualFaceWeight ctx.W (P.outsideFace ((finRotate P.size)^[d] (sec.rim r).iStart))) +
  (if 0 < r.val then ∑ kE ∈ shellBoundaryEdges D (sec.core r.castSucc), (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)
   else 0) +
  (∑ w ∈ (sec.geo r).pocketSites, ∑ kE ∈ shellBoundaryEdges D w, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE))

private noncomputable def secStepGamShift {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {bi : Nat} {hbi : bi < cert.bucketDPs.size} {e0 e1 : D2EndState} {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) : ℝ :=
  let b := (cert.bucketDPs[bi]'hbi).bucket
  (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0))
   else 0) +
  (if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY
   else 0) +
  ∑ u ∈ Finset.Ico (secStepLEnd sec.a sec.gNxt sec.ch r.val) (secStepLEnd sec.a sec.gNxt sec.ch (r.val + 1)), sectorArcGamTerm D ctx.bndNode cert bi b sj u

private theorem step_endpoints_ctx {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {bi : Nat} {hbi : bi < cert.bucketDPs.size} {e0 e1 : D2EndState} {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let degD := (if sj then b.a1 else b.a0) + 2
    let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1))
    let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
    let k0 := sec.baseOff + sec.stepOff r.val
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sCur := (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).sig; let sNxt : D2SiteSig := if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩; let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt; let ekSd1 : D2EdgeLabel := .sd (if sCur.xb == 0 then .sd0 else .sdR) degD; let ekSd2 : D2EdgeLabel := .sd (if sNxt.xb == 0 then .sd0 else .sdL) degD
    (∃ hk0 : k0 < P.size, (sec.rim r).iStart = (finRotate P.size)^[k0] iX ∧ allEntries[k0]'(ctx.hLen.symm ▸ hk0) = stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r) ∧
    ctx.W.p (sec.core r.castSucc) = (bg.T.pInt sv1 : ℝ) / (cert.den : ℝ) ∧
    ctx.W.p (sec.core r.succ) = (bg.T.pInt sv2 : ℝ) / (cert.den : ℝ) ∧
    ctx.W.lx (sec.core r.castSucc, sec.dSite) = (bg.T.lxInt ekSd1 : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (sec.core r.castSucc, sec.dSite) = (bg.T.leInt ekSd1 : ℝ) / (cert.den : ℝ) ∧
    ctx.W.lx (sec.core r.succ, sec.dSite) = (bg.T.lxInt ekSd2 : ℝ) / (cert.den : ℝ) ∧
    ctx.W.le (sec.core r.succ, sec.dSite) = (bg.T.leInt ekSd2 : ℝ) / (cert.den : ℝ) ∧
    (∀ hjN : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size < P.size, (allEntries[(k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size]'(ctx.hLen.symm ▸ hjN)).sig = sNxt) ∧
    (0 < r.val → sCur.g ≤ walkPrefixL sec.a sec.gNxt sec.ch r.val) ∧
    (walkPrefixL sec.a sec.gNxt sec.ch r.val + (sec.ch r).tipFanSum ≤
      if sj then b.L1 else b.L0) := by
  intro P b bg secTag xyOn sjt degD allEntries iX k0 sEnd sCur sNxt sv1 sv2 ekSd1 ekSd2; have ha := sec.haGe2
  have h0Len : 0 < (stepRimEntries cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).length := by rw [stepRimEntries_length]; omega
  obtain ⟨hk0Raw, hget0Raw⟩ := sec.hGet r 0 h0Len
  have hk0 : k0 < P.size := by simpa [k0] using hk0Raw
  have hget0 : allEntries[k0]'(ctx.hLen.symm ▸ hk0) =
      stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r := by
    rw [stepRimEntries_get0] at hget0Raw; simpa only [k0, Nat.add_zero, allEntries, b] using hget0Raw
  have hR0 : (sec.rim r).iStart = (finRotate P.size)^[k0] iX := sec.hRimStart r
  have hWpU : ctx.W.p (sec.core r.castSucc) = (bg.T.pInt sv1 : ℝ) / (cert.den : ℝ) := by
    have h := ctx.hWpRim k0 hk0
    have hv : P.vertex ((finRotate P.size)^[k0] iX) = sec.core r.castSucc := by rw [← hR0]; exact (sec.rim r).vStart_eq
    rw [hv] at h; rw [h]; exact congrArg (fun e : D2RimEntry => (bg.T.pInt (svOf secTag xyOn e.sig) : ℝ) / (cert.den : ℝ)) hget0
  have hkNextEq : k0 + 1 + blockEarDelta (sec.geo r).kind = sec.baseOff + sec.stepOff (r.val + 1) := by dsimp only [k0]; rw [sec.hStepOffSucc r]; omega
  have hNextSig : ∀ hjN : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size < P.size, (allEntries[(k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size]'(ctx.hLen.symm ▸ hjN)).sig = sNxt := by
    intro hjN
    by_cases hlast : r.val + 1 < sec.a
    · let rN : Fin sec.a := ⟨r.val + 1, hlast⟩; have hkNLt : sec.baseOff + sec.stepOff (r.val + 1) < P.size := sec.hStepOffLt rN
      have hmod : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size =
          sec.baseOff + sec.stepOff (r.val + 1) := by
        rw [hkNextEq, Nat.mod_eq_of_lt hkNLt]
      simp only [hmod]
      have hLenN : 0 < (stepRimEntries cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext rN).length := by rw [stepRimEntries_length]; omega
      obtain ⟨_, hgetN⟩ := sec.hGet rN 0 hLenN; rw [stepRimEntries_get0] at hgetN
      have hgetN' : allEntries[sec.baseOff + sec.stepOff (r.val + 1)]'(ctx.hLen.symm ▸ hkNLt) =
          stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext rN := by
        simpa only [Nat.add_zero, allEntries, b, rN] using hgetN
      have hne : (r.val + 1 == sec.a) = false := beq_false_of_ne (by omega)
      have hrNPrev : (⟨rN.val - 1, by omega⟩ : Fin sec.a) = r := Fin.ext (by simp [rN])
      rw [hgetN']; unfold stepRimCoreEntry; simp only [rN, Nat.succ_ne_zero, ↓reduceDIte, sNxt, hne, Bool.false_eq_true, ↓reduceIte, hrNPrev]; rfl
    · have heq : r.val + 1 = sec.a := by omega
      have hmod : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size =
          (sec.baseOff + sec.stepOff sec.a) % P.size := by rw [hkNextEq, heq]
      simp only [hmod]; have hEnd := sec.hEndSig (Nat.mod_lt _ (by omega)); dsimp only [sNxt]; simp only [heq, beq_self_eq_true, ↓reduceIte]; exact hEnd
  have hWpV : ctx.W.p (sec.core r.succ) = (bg.T.pInt sv2 : ℝ) / (cert.den : ℝ) := by
    have hPpos : 0 < P.size := by omega
    let jN := (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size; have hjN : jN < P.size := Nat.mod_lt _ hPpos; have h := ctx.hWpRim jN hjN
    have hv : P.vertex ((finRotate P.size)^[jN] iX) = sec.core r.succ := by
      by_cases hlast : r.val + 1 < sec.a
      · let rN : Fin sec.a := ⟨r.val + 1, hlast⟩; have hkNLt : sec.baseOff + sec.stepOff (r.val + 1) < P.size := sec.hStepOffLt rN
        have hmod : jN = sec.baseOff + sec.stepOff (r.val + 1) := by dsimp only [jN]; rw [hkNextEq, Nat.mod_eq_of_lt hkNLt]
        rw [hmod, ← hkNextEq, show k0 + 1 + blockEarDelta (sec.geo r).kind = (1 + blockEarDelta (sec.geo r).kind) + k0 by omega, Function.iterate_add_apply, ← hR0]
        exact (sec.rim r).vEnd_eq
      · have heq : r.val + 1 = sec.a := by omega
        have hmod : jN = (sec.baseOff + sec.stepOff sec.a) % P.size := by dsimp only [jN]; rw [hkNextEq, heq]
        have hsEq : r.succ = ⟨sec.a, Nat.lt_succ_self sec.a⟩ := Fin.ext heq; rw [hmod, hsEq]; exact sec.hEndVert
    rw [hv] at h; rw [h]; exact congrArg (fun s : D2SiteSig => (bg.T.pInt (svOf secTag xyOn s) : ℝ) / (cert.den : ℝ)) (hNextSig hjN)
  have hSDU : ctx.W.lx (sec.core r.castSucc, sec.dSite) = (bg.T.lxInt ekSd1 : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (sec.core r.castSucc, sec.dSite) = (bg.T.leInt ekSd1 : ℝ) / (cert.den : ℝ) := by
    by_cases hr0 : r.val = 0
    · have hu : r.castSucc = 0 := Fin.ext hr0
      have hxb : (sCur.xb == 0) = false := by
        dsimp only [sCur]; unfold stepRimCoreEntry; simp only [hr0, ↓reduceDIte]
        cases sj <;> cases hxy : d2XyOn cert.flags b <;> simp
      rw [hu]; simp only [ekSd1, hxb, Bool.false_eq_true, ↓reduceIte]; exact sec.hWSDStart
    · have hxb : (sCur.xb == 0) = true := by
        dsimp only [sCur]; unfold stepRimCoreEntry; simp [hr0]
      simp only [ekSd1, hxb, ↓reduceIte]; exact sec.hWSDInt r.castSucc (by simp; omega) (by simp)
  have hSDV : ctx.W.lx (sec.core r.succ, sec.dSite) = (bg.T.lxInt ekSd2 : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (sec.core r.succ, sec.dSite) = (bg.T.leInt ekSd2 : ℝ) / (cert.den : ℝ) := by
    by_cases hlast : r.val + 1 = sec.a
    · have hv : r.succ = ⟨sec.a, Nat.lt_succ_self sec.a⟩ := Fin.ext hlast
      have hxb : (sNxt.xb == 0) = false := by
        dsimp only [sNxt]; simp only [hlast, beq_self_eq_true, ↓reduceIte]
        cases sj <;> cases hxy : xyOn <;> simp [sEnd, hxy]
      rw [hv]; simp only [ekSd2, hxb, Bool.false_eq_true, ↓reduceIte]; exact sec.hWSDEnd
    · have hxb : (sNxt.xb == 0) = true := by
        dsimp only [sNxt]; simp [beq_false_of_ne hlast]
      simp only [ekSd2, hxb, ↓reduceIte]; exact sec.hWSDInt r.succ (by simp) (by simp; omega)
  have hGe : 0 < r.val → sCur.g ≤ walkPrefixL sec.a sec.gNxt sec.ch r.val := by
    intro hrPos
    have hne : ¬ (r.val = 0) := by omega
    have hgEq : sCur.g = sec.gNxt ⟨r.val - 1, by omega⟩ := by dsimp only [sCur]; unfold stepRimCoreEntry; simp [hne]
    have hsucc := walkPrefixL_succ sec.a sec.gNxt sec.ch ⟨r.val - 1, by omega⟩
    have heq : r.val - 1 + 1 = r.val := by omega
    dsimp only at hsucc; rw [heq] at hsucc
    simp only [r.isLt, ↓reduceIte] at hsucc; omega
  have hLeL : walkPrefixL sec.a sec.gNxt sec.ch r.val + (sec.ch r).tipFanSum ≤
      if sj then b.L1 else b.L0 := by
    have h1 := walkPrefixL_succ sec.a sec.gNxt sec.ch r
    have h2 : walkPrefixL sec.a sec.gNxt sec.ch (r.val + 1) ≤
        walkPrefixL sec.a sec.gNxt sec.ch sec.a := walkPrefixL_mono sec.a sec.gNxt sec.ch r.isLt
    rw [sec.hWalkL] at h2; dsimp only [b] at h2 ⊢
    split_ifs at h1 <;> omega
  exact ⟨⟨hk0, hR0, hget0⟩, hWpU, hWpV, hSDU.1, hSDU.2, hSDV.1, hSDV.2, hNextSig, hGe, hLeL⟩

private theorem step_fanC_le {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} {hbi : bi < cert.bucketDPs.size} (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) {e0 e1 : D2EndState}
    {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) (hrPos : 0 < r.val) (st : D2StepState) (hstT : st.t = r.val) (hstL : st.lCur = walkPrefixL sec.a sec.gNxt sec.ch r.val) (hstG : st.gCur = sec.gNxt ⟨r.val - 1, by omega⟩)
    (hstO : st.prevO = stepBlkOR cert (cert.bucketDPs[bi]'hbi).bucket sj sec.a sec.gNxt sec.ch ⟨r.val - 1, by omega⟩)
    (hstPG : st.prevG = (stepLastOut (if sj then (cert.bucketDPs[bi]'hbi).bucket.gY
      else (cert.bucketDPs[bi]'hbi).bucket.gX) sec.a sec.gNxt sec.ch ⟨r.val - 1, by omega⟩).gCap)
    (hAdm : d2StepAdmissible cert (cert.bucketDPs[bi]'hbi).bucket sj (.mid st) (sec.gNxt r) (sec.ch r)) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let aj := if sj then b.a1 else b.a0; let Lj := if sj then b.L1 else b.L0; let gPort := if sj then b.gY else b.gX; let sCur : D2SiteSig := ⟨0, st.gCur, false, sjt, 0⟩
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if st.t + 1 == aj then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩; let needRad : Bool := (st.lCur - st.gCur == 0 && gPort == 0 && decide (1 ≤ Lj)); let radSCur : Bool := needRad && decide (0 < st.gCur); let radBlk : Bool := needRad && !decide (0 < st.gCur); let glSo1 : ℚ := if !sj && (st.t == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0
    let glSo2 : ℚ := if !sj && (st.t + 1 == aj) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0; let blk := d2BlockSpec cert bi b sj sCur sNxt st.lCur glSo1 glSo2 radBlk (sec.ch r); let fanC := buildD2SooFan cert bi b sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ cert bi sj) none radSCur; let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, sec.core r.castSucc ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut) → (∑ kE ∈ shellBoundaryEdges D (sec.core r.castSucc), (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + (∑ u ∈ Finset.Ico (secStepLEnd sec.a sec.gNxt sec.ch r.val) (walkPrefixL sec.a sec.gNxt sec.ch r.val), sectorArcGamTerm D ctx.bndNode cert bi b sj u) ≤
        ((fanC.faces.map bg.faceSlot).map oc.faceVal).sum +
        ((fanC.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      sec.core r.castSucc = cd.sCut →
      ∃ hc : aCut.val < fanC.cutOpts.length,
        let c := fanC.cutOpts[aCut.val]'hc
        (∑ kE ∈ shellBoundaryEdges D (sec.core r.castSucc), (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) +
        (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) ≤ ((fanC.faces.map bg.faceSlot).map oc.faceVal).sum - oc.faceVal (bg.faceSlot c.1) + oc.faceVal (bg.faceSlot c.2.2.1) + (((fanC.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum -
            oc.bndOrdVal (bg.bndOrdSlot c.2.1) + oc.bndCutVal (bg.bndCutSlot c.2.2.2))) := by
  intro P b bg secTag xyOn sjt aj Lj gPort sCur sEnd sNxt needRad radSCur radBlk glSo1 glSo2 blk fanC oc; have hep := step_endpoints_ctx sec r; obtain ⟨hk0, hR0, hget0⟩ := hep.1; let k0 := sec.baseOff + sec.stepOff r.val
  let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
  have hrNe0 : ¬ (r.val = 0) := by omega
  have hstPos : 0 < st.t := by omega
  have hEqLast : (st.t + 1 == aj) = (r.val + 1 == sec.a) := by rw [hstT]; exact congrArg (r.val + 1 == ·) sec.haEq.symm
  have hsNxtEq : sNxt = if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩ := by dsimp only [sNxt]; rw [hEqLast]
  have hoBlkEq : blk.oBlkL = stepBlkOL cert b sj sec.a sec.gNxt sec.ch r := by
    dsimp only [blk]; unfold stepBlkOL; simp only [hrNe0, ↓reduceDIte, hstL]; rw [hsNxtEq]
    cases sec.ch r <;> simp [d2BlockSpec, sCur, hstG, sjt, secTag, sEnd, xyOn]
  have hoRightEq : blk.oRight = match sec.ch r with
      | .c2 => mkOutOpt (if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩).g (if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩).isTip
      | .c4 gT => ⟨min gT 2, true⟩
      | .c6 _ gA _ => mkOutOpt gA true := by
    dsimp only [blk]; rw [hsNxtEq]; cases sec.ch r <;> simp [d2BlockSpec]
  have hEntry :
      let allEntries := ((List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++ ((List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1)); let ent := allEntries[k0]'(ctx.hLen.symm ▸ hk0)
      sCur = ent.sig ∧ (1 ≤ sCur.g → st.prevO = ent.oL ∧ blk.oBlkL = ent.oR) ∧
      (∀ pos, pos + 1 < sCur.g → o3Label secTag (hasKeepO3Gb cert.flags) sCur.g pos sCur.isTip
          (max 1 st.prevG) (max 1 blk.oRight.gCap) sCur.sjt sCur.pt = ent.oIn pos) := by
    dsimp only; rw [hget0, hoBlkEq, hoRightEq]; unfold stepRimCoreEntry
    simp only [hrNe0, ↓reduceDIte, sCur, hstG, hstO, hstPG]; exact ⟨rfl, fun _ => ⟨trivial, rfl⟩, fun _ _ => rfl⟩
  have hmid := buildD2StepSpec_mid_eq cert bi b sj st hstPos (sec.gNxt r) (sec.ch r)
  have hSoo := sooFan_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hgMaxCore hgMaxTip e0 e1 ctx k0 hk0 sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ cert bi sj) none radSCur hEntry (fun hT1 => (gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 (he1.trans hT1))).2.2.2.2.1 sj)
    (fun sf hf => Or.inr (Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdm, Or.inl (by rw [hmid.1]; exact List.mem_append_right _ hf)⟩))
    (fun sb hb => Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdm,
      by rw [hmid.2.1]; exact List.mem_append_right _ hb⟩)
    (fun c hc => ⟨Or.inr (Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdm, Or.inr ⟨c, by rw [hmid.2.2.1]; exact List.mem_append_right _ hc, rfl⟩⟩), Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdm, c,
      by rw [hmid.2.2.1]; exact List.mem_append_right _ hc, rfl⟩⟩)
  have hvK : P.vertex ((finRotate P.size)^[k0] iX) = sec.core r.castSucc := by rw [← hR0]; exact (sec.rim r).vStart_eq
  have hgCEq : physicalEffFan D hT hCore hBnd (sec.core r.castSucc) = st.gCur := by
    rw [hstG, sec.hGNxtDef]
    have hs : (⟨r.val - 1, by omega⟩ : Fin sec.a).succ = r.castSucc := Fin.ext (by simp; omega)
    rw [hs]
  have hlBefEq : st.lCur - st.gCur = secStepLEnd sec.a sec.gNxt sec.ch r.val := by unfold secStepLEnd; simp [hrNe0, r.isLt, hstL, hstG]
  have hCumK : (∑ j ∈ Finset.range k0, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] iX))) =
      (if sj then b.gX + b.L0 + b.gY else b.gX) + secStepLEnd sec.a sec.gNxt sec.ch r.val := by
    have h := (sec.hCum r).2 hrPos
    dsimp only at h
    rw [h, hgCEq, ← hstL, hlBefEq]
  have hgLe : st.gCur ≤ walkPrefixL sec.a sec.gNxt sec.ch r.val := by
    have h := hep.2.2.2.2.2.2.2.2.1 hrPos; simpa [stepRimCoreEntry, hrNe0, hstG] using h
  have hBound : secStepLEnd sec.a sec.gNxt sec.ch r.val + st.gCur ≤ Lj := by
    have h2 := hep.2.2.2.2.2.2.2.2.2; dsimp only [Lj, b] at h2 ⊢; rw [← hlBefEq, hstL]; omega
  have hAddEq : secStepLEnd sec.a sec.gNxt sec.ch r.val + st.gCur =
      walkPrefixL sec.a sec.gNxt sec.ch r.val := by
    rw [← hlBefEq, hstL]; omega
  constructor
  · intro hOrd; have h1 := hSoo.1 (by rwa [hvK]); rw [hvK, hCumK, hgCEq] at h1
    have hIco := fanGamShift_sector_eq_Ico D ctx.bndNode cert bi b sj (sec.core r.castSucc) (secStepLEnd sec.a sec.gNxt sec.ch r.val) st.gCur radSCur hBound (fun hgNe => by
        dsimp only [radSCur, needRad, gPort, Lj]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.pos_of_ne_zero hgNe, and_true, hlBefEq]
        tauto)
    dsimp only [b] at hIco h1 ⊢; rw [hIco, hAddEq] at h1; exact h1
  · intro hT1 cd aCut hsCut; subst hT1; obtain ⟨hc, hle⟩ := hSoo.2 rfl (by rw [hvK]; exact hsCut); rw [hvK] at hle; exact ⟨hc, hle⟩

private theorem not_sj_beq_and_false {sj : Bool} {a b c d : Nat} (h : ¬ (sj = false ∧ a = b ∧ c = d)) :
    (!sj && (a == b) && (c == d)) = false := by
  cases sj <;> by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp_all

private theorem step_blk_c2_le {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} {hbi : bi < cert.bucketDPs.size} {e0 e1 : D2EndState} {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) (hk : (sec.geo r).kind = .c2) (radBlk : Bool) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let sCur := (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).sig
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩; let glSo1 : ℚ := if !sj && (r.val == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0; let glSo2 : ℚ := if !sj && (r.val + 1 == sec.a) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0; let blk := d2BlockSpec cert bi b sj sCur sNxt (walkPrefixL sec.a sec.gNxt sec.ch r.val) glSo1 glSo2 radBlk .c2
    let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    (∀ sf ∈ blk.fb, D2BucketGenFaceMem cert bi b sf) →
    ∃ del : ℝ, 0 ≤ del ∧ dualFaceWeight ctx.W (sec.dss r) + dualFaceWeight ctx.W (P.outsideFace (sec.rim r).iStart) + del + (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0))
         else 0) +
        (if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY
         else 0) ≤
        ((blk.fb.map bg.faceSlot).map oc.faceVal).sum +
        (((blk.ieb.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi := by
  intro P b bg secTag xyOn sjt sCur sEnd sNxt glSo1 glSo2 blk oc hMemF; have hep := step_endpoints_ctx sec r; obtain ⟨hk0, hR0, hget0⟩ := hep.1; let k0 := sec.baseOff + sec.stepOff r.val
  have hchR : sec.ch r = .c2 := by rw [sec.hChDef]; unfold physStepChoice; simp [hk]
  have hw := walkNode_invariants_and_admissible cert bi b sj sec.a sec.gNxt sec.ch sec.haEq sec.haGe2 sec.hGEnd sec.hGInt sec.hChValid sec.hWalkL sec.hWalkE; have heNextEq : sec.eNext = hw.2.1.choose := D2DagNode.endNode.inj (sec.heNext.symm.trans hw.2.1.choose_spec.1)
  have hloc := (stepRimEntries_local_laws cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext sec.haGe2 (heNextEq ▸ hw.2.1.choose_spec.2.2.1) (heNextEq ▸ hw.2.1.choose_spec.2.1)
    sec.hWalkL (fun j gT hj => by have := sec.hChValid j; rw [hj] at this; exact this.2.1)).1 r
  let oR := oBetween secTag xyOn b sj sCur sNxt (walkPrefixL sec.a sec.gNxt sec.ch r.val)
  have hoREq : (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).oR = oR := by
    have h1 := hloc.2.1
    have hlen1 : (stepRimEntries cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).length = 1 := by rw [stepRimEntries_length, hchR]; rfl
    simp only [hlen1, Nat.sub_self, stepRimEntries_get0] at h1; rw [h1]; unfold stepBlkOR; rw [hchR]; dsimp only [oR, sCur, sNxt, sEnd, sjt, secTag, xyOn]
    unfold stepRimCoreEntry; by_cases hr0 : r.val = 0 <;> simp [hr0]
  have hPair := ctx_hWSO_right_pair D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx k0 hk0; have hNextSig := hep.2.2.2.2.2.2.2.1 (Nat.mod_lt _ (by omega)); simp only [hk, blockEarDelta, Nat.add_zero] at hNextSig
  have hRotV : P.vertex (finRotate P.size (sec.rim r).iStart) = sec.core r.succ := by
    have hv := (sec.rim r).vEnd_eq; simpa [hk, blockEarDelta] using hv
  have hPair' : ctx.W.p (P.support (sec.rim r).iStart) = (bg.T.pInt (.outer oR) : ℝ) / (cert.den : ℝ) ∧ ctx.W.lx (sec.core r.castSucc, P.support (sec.rim r).iStart) = (bg.T.lxInt (soKey (svOf secTag xyOn sCur) oR .soR sCur.g) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (sec.core r.castSucc, P.support (sec.rim r).iStart) = (bg.T.leInt (soKey (svOf secTag xyOn sCur) oR .soR sCur.g) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.lx (sec.core r.succ, P.support (sec.rim r).iStart) = (bg.T.lxInt (soKey (svOf secTag xyOn sNxt) oR .soL sNxt.g) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (sec.core r.succ, P.support (sec.rim r).iStart) =
        (bg.T.leInt (soKey (svOf secTag xyOn sNxt) oR .soL sNxt.g) : ℝ) / (cert.den : ℝ) := by
    dsimp only at hPair
    rw [← hR0, (sec.rim r).vStart_eq, hRotV, hget0, hoREq, hNextSig] at hPair; exact hPair
  let eid := c2IeKey secTag xyOn sjt (svOf secTag xyOn sCur) (svOf secTag xyOn sNxt); have hIE := sec.hWIE r (sec.core r.castSucc) (sec.core r.succ) eid (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, and_self, ↓reduceIte]; rfl); have hfDssVal : (sec.dss r).val = {sec.core r.castSucc, sec.core r.succ, sec.dSite} := (sec.hDssVal r).trans finset_triple_perm.2.2.1
  have hfSsoVal : (P.outsideFace (sec.rim r).iStart).val =
      {sec.core r.castSucc, P.support (sec.rim r).iStart, sec.core r.succ} := by
    rw [P.outside_vertices (sec.rim r).iStart, (sec.rim r).vStart_eq, hRotV]; exact finset_triple_perm.2.1
  have hfSsoDir : (sec.core r.castSucc, P.support (sec.rim r).iStart) ∈
      directedEdges (positiveTriangle (P.outsideFace (sec.rim r).iStart)) := by
    rw [outsideFace_directedEdges P (sec.rim r).iStart, (sec.rim r).vStart_eq]; simp
  obtain ⟨del, hdel, hle⟩ := step_c2_nonFan_le hT hOMatch hbi ctx.W hfDssVal (sec.hDssEdge r) hfSsoVal hfSsoDir hep.2.1 hep.2.2.1 sec.hWpD hPair'.1 hep.2.2.2.2.2.1 hep.2.2.2.2.2.2.1 hep.2.2.2.1 hep.2.2.2.2.1 hPair'.2.1 hPair'.2.2.1 hPair'.2.2.2.1 hPair'.2.2.2.2 hIE.1 hIE.2 (hMemF _ (List.mem_cons_self ..)) (hMemF _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hgl1 : (glSo1 : ℝ) * normSq D (sec.core r.castSucc) (P.support (sec.rim r).iStart) =
      if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0))
      else 0 := by
    by_cases h0 : sj = false ∧ r.val = 0 ∧ b.gX = 0
    · rcases h0 with ⟨hsj, hr0, hgX0⟩
      have hX : sec.core r.castSucc = bridge.pX := by rw [show r.castSucc = 0 from Fin.ext hr0, sec.hCoreStart, hsj]; rfl
      have hSup := sec.hSupFirst0 hsj r hr0 hgX0; dsimp only [P]; simp only [glSo1, hsj, hr0, hgX0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hX, hSup]
    · have hf : (!sj && (r.val == 0) && b.gX == 0) = false := by
        cases sj <;> simp_all
      simp only [glSo1, hf, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_mul, h0]
  have hgl2 : (glSo2 : ℝ) * normSq D (P.support (sec.rim r).iStart) (sec.core r.succ) =
      if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY
      else 0 := by
    by_cases h1 : sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0
    · rcases h1 with ⟨hsj, hlast, hgY0⟩
      have hY : sec.core r.succ = bridge.pY := by rw [show r.succ = ⟨sec.a, Nat.lt_succ_self sec.a⟩ from Fin.ext hlast, sec.hCoreEnd, hsj]; rfl
      have hSup := sec.hSupLast0 hsj r hlast hgY0; simp only [hk, blockEarDelta, Function.iterate_zero_apply] at hSup; dsimp only [P]; simp only [glSo2, hsj, hlast, hgY0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hSup, hY]; rfl
    · have hf : (!sj && (r.val + 1 == sec.a) && b.gY == 0) = false := not_sj_beq_and_false h1; simp only [glSo2, hf, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_mul, h1]
  refine ⟨del, hdel, ?_⟩
  rw [hgl1, hgl2] at hle; simpa only [blk, d2BlockSpec, oR, eid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hle

private theorem step_blk_c4_le {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} {hbi : bi < cert.bucketDPs.size} (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) {e0 e1 : D2EndState}
    {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) (hk : (sec.geo r).kind = .c4) (radBlk : Bool) (hRadBlk : radBlk = true ↔ ((if sj then (cert.bucketDPs[bi]'hbi).bucket.gY
      else (cert.bucketDPs[bi]'hbi).bucket.gX) = 0 ∧
      1 ≤ (if sj then (cert.bucketDPs[bi]'hbi).bucket.L1 else (cert.bucketDPs[bi]'hbi).bucket.L0) ∧
      walkPrefixL sec.a sec.gNxt sec.ch r.val = 0)) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let rim := sec.rim r; let geo := sec.geo r; let gT := physicalEffFan D hT hCore hBnd rim.tipA
    let sCur := (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).sig
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩; let lCur := walkPrefixL sec.a sec.gNxt sec.ch r.val; let glSo1 : ℚ := if !sj && (r.val == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0; let glSo2 : ℚ := if !sj && (r.val + 1 == sec.a) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0
    let blk := d2BlockSpec cert bi b sj sCur sNxt lCur glSo1 glSo2 radBlk (.c4 gT); let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    let blkAtoms : ℝ := dualFaceWeight ctx.W (sec.dss r) + (∑ f ∈ geo.sssFaces, dualFaceWeight ctx.W f) + (∑ d ∈ Finset.range (1 + blockEarDelta geo.kind), dualFaceWeight ctx.W (P.outsideFace ((finRotate P.size)^[d] rim.iStart))) + (∑ w ∈ geo.pocketSites, ∑ kE ∈ shellBoundaryEdges D w, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE))
    (∀ sf ∈ blk.fb, D2BucketGenFaceMem cert bi b sf) →
    (∀ sb ∈ blk.bb, D2BucketGenOrdBndMem cert bi b sb) →
    (∀ c ∈ blk.cb, D2BucketGenFaceMem cert bi b c.2.2.1 ∧ D2BucketGenCutBndMem cert bi b c.2.2.2) →
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, rim.tipA ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut) → ∃ del : ℝ, 0 ≤ del ∧ blkAtoms + del + (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0))
           else 0) +
          (if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY
           else 0) +
          (∑ u ∈ Finset.Ico lCur (lCur + gT), sectorArcGamTerm D ctx.bndNode cert bi b sj u) ≤
          ((blk.fb.map bg.faceSlot).map oc.faceVal).sum +
          ((blk.bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum +
          (((blk.ieb.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      rim.tipA = cd.sCut →
      ∃ hc : aCut.val < blk.cb.length,
        let c := blk.cb[aCut.val]'hc
        ∃ del : ℝ, 0 ≤ del ∧ blkAtoms + (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) + del ≤ ((blk.fb.map bg.faceSlot).map oc.faceVal).sum - oc.faceVal (bg.faceSlot c.1) + oc.faceVal (bg.faceSlot c.2.2.1) + (((blk.bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum - oc.bndOrdVal (bg.bndOrdSlot c.2.1) + oc.bndCutVal (bg.bndCutSlot c.2.2.2)) +
            (((blk.ieb.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) := by
  intro P b bg secTag xyOn sjt rim geo gT sCur sEnd sNxt lCur glSo1 glSo2 blk oc blkAtoms hMemF hMemB hMemC; have hep := step_endpoints_ctx sec r; obtain ⟨hk0, hR0, hget0⟩ := hep.1; let k0 := sec.baseOff + sec.stepOff r.val
  let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
  let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩; let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt; let svT := svOf secTag xyOn sT; let oL := oBetween secTag xyOn b sj sCur sT lCur; let oR := oBetween secTag xyOn b sj sT sNxt (lCur + gT); let eR := c4IeKey secTag xyOn 0 sjt sv1 sv2 svT; let eL := c4IeKey secTag xyOn 1 sjt sv1 sv2 svT
  let e2 := c4IeKey secTag xyOn 2 sjt sv1 sv2 svT; let fanT := buildD2SooFan cert bi b sT oL oR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) (gamSectorLShiftQ cert bi sj) none radBlk
  have hchR : sec.ch r = .c4 gT := by rw [sec.hChDef]; unfold physStepChoice; simp [hk, gT, rim]
  have hLen2 : (stepRimEntries cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).length = 2 := by rw [stepRimEntries_length, hchR]; rfl
  let allEntries : List D2RimEntry := (List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0) ++ (List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1); obtain ⟨hk1Raw, hget1⟩ := sec.hGet r 1 (hLen2 ▸ (by decide : 1 < 2))
  have hk1 : k0 + 1 < P.size := hk1Raw
  have hEnts4 : stepRimEntries cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r = [stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r, ⟨sT, oL, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gT pos true
         (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) sjt 0⟩] := by
    unfold stepRimEntries; rw [hchR]; dsimp only [sT, oL, oR, sCur, sNxt, sEnd, lCur, sjt, secTag, xyOn]
    unfold stepRimCoreEntry; by_cases hr0 : r.val = 0 <;> simp [hr0]
  have hget1' : allEntries[k0 + 1]'(ctx.hLen.symm ▸ hk1) = ⟨sT, oL, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gT pos true
        (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) sjt 0⟩ := by
    dsimp only [allEntries, b] at hEnts4 ⊢; rw [hget1]; simp only [hEnts4, List.getElem_cons_succ, List.getElem_cons_zero]
  have hr4 := rim.c4_rim hk; have hg4 := geo.c4_spec hk
  have hv1 : P.vertex (rimIdx (k0 + 1)) = rim.tipA := by dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR0]; exact hr4.2.1
  have hv2 : P.vertex (finRotate P.size (rimIdx (k0 + 1))) = sec.core r.succ := by
    dsimp only [rimIdx]; rw [← Function.iterate_succ_apply' (finRotate P.size) (k0 + 1) iX, show (k0 + 1).succ = 2 + k0 by omega, Function.iterate_add_apply, ← hR0]
    have hv := rim.vEnd_eq; simpa [hk, blockEarDelta] using hv
  have hWpT : ctx.W.p rim.tipA = (bg.T.pInt svT : ℝ) / (cert.den : ℝ) := by
    have h := ctx.hWpRim (k0 + 1) hk1; rw [hv1] at h; rw [h]; exact congrArg (fun e : D2RimEntry => (bg.T.pInt (svOf secTag xyOn e.sig) : ℝ) / (cert.den : ℝ)) hget1'
  have hw := walkNode_invariants_and_admissible cert bi b sj sec.a sec.gNxt sec.ch sec.haEq sec.haGe2 sec.hGEnd sec.hGInt sec.hChValid sec.hWalkL sec.hWalkE; have heNextEq : sec.eNext = hw.2.1.choose := D2DagNode.endNode.inj (sec.heNext.symm.trans hw.2.1.choose_spec.1)
  have hloc := (stepRimEntries_local_laws cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext sec.haGe2 (heNextEq ▸ hw.2.1.choose_spec.2.2.1) (heNextEq ▸ hw.2.1.choose_spec.2.1)
    sec.hWalkL (fun j gTj hj => by have := sec.hChValid j; rw [hj] at this; exact this.2.1)).1 r
  have hoLEq : (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).oR = oL := by
    have h1 := hloc.1 0 (by rw [hLen2]; decide); rw [stepRimEntries_get0] at h1; simpa only [hEnts4, List.getElem_cons_succ, List.getElem_cons_zero] using h1
  have hPairL := ctx_hWSO_right_pair D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx k0 hk0; have hPairR := ctx_hWSO_right_pair D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx (k0 + 1) hk1; have hk1Mod : (k0 + 1) % P.size = k0 + 1 := Nat.mod_eq_of_lt hk1
  have hget1Mod : allEntries[(k0 + 1) % P.size]'(ctx.hLen.symm ▸ Nat.mod_lt _ (by omega)) = ⟨sT, oL, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gT pos true
        (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) sjt 0⟩ := by
    simpa only [hk1Mod] using hget1'
  have hNextSig := hep.2.2.2.2.2.2.2.1 (Nat.mod_lt _ (by omega)); simp only [hk, blockEarDelta] at hNextSig
  have hPL : ctx.W.p (P.support rim.iStart) = (bg.T.pInt (.outer oL) : ℝ) / (cert.den : ℝ) ∧ ctx.W.lx (sec.core r.castSucc, P.support rim.iStart) = (bg.T.lxInt (soKey sv1 oL .soR sCur.g) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (sec.core r.castSucc, P.support rim.iStart) = (bg.T.leInt (soKey sv1 oL .soR sCur.g) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.lx (rim.tipA, P.support rim.iStart) = (bg.T.lxInt (soKey svT oL .soL gT) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (rim.tipA, P.support rim.iStart) = (bg.T.leInt (soKey svT oL .soL gT) : ℝ) / (cert.den : ℝ) := by
    dsimp only at hPairL
    have hrot0 : finRotate P.size rim.iStart = rimIdx (k0 + 1) := by dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR0]
    rw [← hR0, rim.vStart_eq, hrot0, hv1, hget0, hoLEq, hget1Mod] at hPairL; exact hPairL
  have hPR : ctx.W.p (P.support (finRotate P.size rim.iStart)) = (bg.T.pInt (.outer oR) : ℝ) / (cert.den : ℝ) ∧ ctx.W.lx (rim.tipA, P.support (finRotate P.size rim.iStart)) = (bg.T.lxInt (soKey svT oR .soR gT) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (rim.tipA, P.support (finRotate P.size rim.iStart)) = (bg.T.leInt (soKey svT oR .soR gT) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.lx (sec.core r.succ, P.support (finRotate P.size rim.iStart)) = (bg.T.lxInt (soKey sv2 oR .soL sNxt.g) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (sec.core r.succ, P.support (finRotate P.size rim.iStart)) = (bg.T.leInt (soKey sv2 oR .soL sNxt.g) : ℝ) / (cert.den : ℝ) := by
    dsimp only at hPairR
    have hrot0 : (finRotate P.size)^[k0 + 1] iX = finRotate P.size rim.iStart := by rw [Function.iterate_succ_apply', ← hR0]
    rw [hv1, hv2, hrot0, hget1', hNextSig] at hPairR; exact hPairR
  have hDisjDP : Disjoint (deepShellSites D) (pureShellSites D) := S.shellSites_eq_union.2; have huDS : sec.core r.castSucc ∈ deepShellSites D := sec.hCoreDeep r.castSucc; have hvDS : sec.core r.succ ∈ deepShellSites D := sec.hCoreDeep r.succ
  have htP : rim.tipA ∈ pureShellSites D := by rw [hr4.1]; exact (Finset.mem_filter.mp hg4.1).1
  have hneUT : sec.core r.castSucc ≠ (sec.rim r).tipA := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ huDS) htP; have hneVT : sec.core r.succ ≠ (sec.rim r).tipA := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ hvDS) htP; have hIE_R := sec.hWIE r (sec.core r.castSucc) (sec.core r.succ) eR (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, and_self, ↓reduceIte]; rfl)
  have hIE_L := sec.hWIE r (sec.core r.castSucc) (sec.rim r).tipA eL (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, hneVT.symm, and_false, and_self, ↓reduceIte]; rfl); have hIE_2 := sec.hWIE r (sec.rim r).tipA (sec.core r.succ) e2 (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, hneUT.symm, false_and, and_self, ↓reduceIte]; rfl)
  have hfDssVal : (sec.dss r).val = {sec.core r.castSucc, sec.core r.succ, sec.dSite} := (sec.hDssVal r).trans finset_triple_perm.2.2.1
  have hfSssVal : rim.fSss1.val = {sec.core r.castSucc, rim.tipA, sec.core r.succ} := by rw [hr4.2.2.1, geo.oppFace_val, ← hr4.1]; exact finset_triple_perm.2.1
  have hfSssDir : (sec.core r.castSucc, rim.tipA) ∈ directedEdges (positiveTriangle rim.fSss1) := by rw [hr4.2.2.2]; simp
  have hfOLVal : (P.outsideFace rim.iStart).val = {sec.core r.castSucc, P.support rim.iStart, rim.tipA} := by rw [P.outside_vertices rim.iStart, rim.vStart_eq, hr4.2.1]; exact finset_triple_perm.2.1
  have hfOLDir : (sec.core r.castSucc, P.support rim.iStart) ∈
      directedEdges (positiveTriangle (P.outsideFace rim.iStart)) := by
    rw [outsideFace_directedEdges P rim.iStart, rim.vStart_eq]; simp
  have hfORVal : (P.outsideFace (finRotate P.size rim.iStart)).val =
      {rim.tipA, P.support (finRotate P.size rim.iStart), sec.core r.succ} := by
    rw [P.outside_vertices (finRotate P.size rim.iStart), hr4.2.1]
    have h2 : P.vertex (finRotate P.size (finRotate P.size rim.iStart)) = sec.core r.succ := by
      have hv := rim.vEnd_eq; simpa [hk, blockEarDelta, Function.iterate_succ_apply'] using hv
    rw [h2]; exact finset_triple_perm.2.1
  have hfORDir : (rim.tipA, P.support (finRotate P.size rim.iStart)) ∈
      directedEdges (positiveTriangle (P.outsideFace (finRotate P.size rim.iStart))) := by
    rw [outsideFace_directedEdges P (finRotate P.size rim.iStart), hr4.2.1]; simp
  obtain ⟨del, hdel, hNF⟩ := step_c4_nonFan_le hT hOMatch hbi ctx.W hfDssVal (sec.hDssEdge r) hfSssVal hfSssDir hfOLVal hfOLDir hfORVal hfORDir hep.2.1 hep.2.2.1 hWpT sec.hWpD hPL.1 hPR.1 hep.2.2.2.2.2.1 hep.2.2.2.2.2.2.1 hep.2.2.2.1 hep.2.2.2.2.1 hPL.2.1 hPL.2.2.1 hPL.2.2.2.1 hPL.2.2.2.2 hPR.2.1 hPR.2.2.1 hPR.2.2.2.1 hPR.2.2.2.2 hIE_R.1 hIE_R.2 hIE_L.1 hIE_L.2 hIE_2.1 hIE_2.2
    (hMemF _ (List.mem_append_left _ (List.mem_cons_self ..))) (hMemF _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (hMemF _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) (hMemF _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  have hgl1 : (glSo1 : ℝ) * normSq D (sec.core r.castSucc) (P.support rim.iStart) =
      if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0))
      else 0 := by
    by_cases h0 : sj = false ∧ r.val = 0 ∧ b.gX = 0
    · rcases h0 with ⟨hsj, hr0, hgX0⟩
      have hX : sec.core r.castSucc = bridge.pX := by rw [show r.castSucc = 0 from Fin.ext hr0, sec.hCoreStart, hsj]; rfl
      have hSup := sec.hSupFirst0 hsj r hr0 hgX0; dsimp only [P, rim]; simp only [glSo1, hsj, hr0, hgX0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hX, hSup]
    · have hf : (!sj && (r.val == 0) && b.gX == 0) = false := not_sj_beq_and_false h0; simp only [glSo1, hf, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_mul, h0]
  have hgl2 : (glSo2 : ℝ) * normSq D (P.support (finRotate P.size rim.iStart)) (sec.core r.succ) =
      if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY
      else 0 := by
    by_cases h1 : sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0
    · rcases h1 with ⟨hsj, hlast, hgY0⟩
      have hY : sec.core r.succ = bridge.pY := by rw [show r.succ = ⟨sec.a, Nat.lt_succ_self sec.a⟩ from Fin.ext hlast, sec.hCoreEnd, hsj]; rfl
      have hSup := sec.hSupLast0 hsj r hlast hgY0; simp only [hk, blockEarDelta, Function.iterate_one] at hSup; dsimp only [P, rim]; simp only [glSo2, hsj, hlast, hgY0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hSup, hY]; rfl
    · have hf : (!sj && (r.val + 1 == sec.a) && b.gY == 0) = false := not_sj_beq_and_false h1; simp only [glSo2, hf, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_mul, h1]
  have hSooT := sooFan_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hgMaxCore hgMaxTip e0 e1 ctx (k0 + 1) hk1 sT oL oR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) (gamSectorLShiftQ cert bi sj) none radBlk (by dsimp only; rw [hget1']; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
    (fun hT1 => (gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 (he1.trans hT1))).2.2.2.2.1 sj)
    (fun sf hf => hMemF sf (List.mem_append_right _ hf)) hMemB hMemC
  have hCumT : (∑ j ∈ Finset.range (k0 + 1), physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j))) =
      (if sj then b.gX + b.L0 + b.gY else b.gX) + lCur := (sec.hCum r).1
  have hBlkEq : blkAtoms = dualFaceWeight ctx.W (sec.dss r) + dualFaceWeight ctx.W rim.fSss1 + dualFaceWeight ctx.W (P.outsideFace rim.iStart) + dualFaceWeight ctx.W (P.outsideFace (finRotate P.size rim.iStart)) + (∑ kE ∈ shellBoundaryEdges D rim.tipA, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) := by
    dsimp only [blkAtoms]; rw [hg4.2.2, ← hr4.2.2.1, hg4.2.1, ← hr4.1, hk]; simp [blockEarDelta, Finset.sum_range_succ]; ring
  have hFbMap : ((blk.fb.map bg.faceSlot).map oc.faceVal).sum = ((([⟨⟨sv1, some (.sd (if sNxt.xb == 0 then .sd0 else .sdL) ((if sj then b.a1 else b.a0) + 2)), 1, none, 0, 0⟩, ⟨sv2, some (.sd (if sCur.xb == 0 then .sd0 else .sdR) ((if sj then b.a1 else b.a0) + 2)), -1, none, 0, 0⟩, ⟨.deep ((if sj then b.a1 else b.a0) + 2), none, 0, some eR, 1, 0⟩⟩,
          ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩,
          ⟨⟨sv1, some (soKey svT oL .soL gT), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some eL, -1, 0⟩, ⟨svT, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩,
          ⟨⟨svT, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some e2, -1, 0⟩, ⟨sv2, some (soKey svT oR .soR gT), 1, none, 0, 0⟩⟩] : List D2SymFace).map bg.faceSlot).map oc.faceVal).sum +
      ((fanT.faces.map bg.faceSlot).map oc.faceVal).sum := by
    change (((_ ++ fanT.faces).map bg.faceSlot).map oc.faceVal).sum = _; rw [List.map_append, List.map_append, List.sum_append]
  have hBbEq : blk.bb = fanT.bnds := rfl; have hCbEq : blk.cb = fanT.cutOpts := rfl; have hIeEq : blk.ieb = [eR, eL, e2] := rfl
  have hBound : lCur + gT ≤ if sj then b.L1 else b.L0 := by
    have h := hep.2.2.2.2.2.2.2.2.2; simpa [hchR, D2StepChoice.tipFanSum, lCur] using h
  constructor
  · intro hOrd; have hT1 := hSooT.1 (by rwa [hv1]); rw [hv1, hCumT] at hT1
    have hIco := fanGamShift_sector_eq_Ico D ctx.bndNode cert bi b sj rim.tipA lCur gT radBlk hBound (fun _ => by simpa [lCur] using hRadBlk)
    dsimp only [b] at hIco hT1 ⊢; rw [hIco] at hT1
    refine ⟨del, hdel, ?_⟩
    rw [hBlkEq, hFbMap, hBbEq, hIeEq]; rw [hgl1, hgl2] at hNF; linarith
  · intro hT1 cd aCut hsCut; subst hT1; obtain ⟨hc, hTCut⟩ := hSooT.2 rfl (by rw [hv1]; exact hsCut); rw [hv1] at hTCut; have hz := gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 he1)
    have hgl1Z : (glSo1 : ℝ) = 0 := by dsimp only [glSo1]; split_ifs <;> simp [hz.2.2.2.1]
    have hgl2Z : (glSo2 : ℝ) = 0 := by dsimp only [glSo2]; split_ifs <;> simp [hz.2.2.2.1]
    refine ⟨hc, del, hdel, ?_⟩
    rw [hBlkEq, hFbMap, hBbEq, hIeEq]; simp only [hCbEq]; rw [hgl1Z, hgl2Z, zero_mul, zero_mul, add_zero, add_zero] at hNF; linarith

set_option maxHeartbeats 400000 in
private theorem step_blk_c6_le {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} {hbi : bi < cert.bucketDPs.size} (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) {e0 e1 : D2EndState}
    {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) (diag : Bool) (hk : (sec.geo r).kind = .c6 diag) (radBlk : Bool) (hRadBlk : radBlk = true ↔ ((if sj then (cert.bucketDPs[bi]'hbi).bucket.gY
      else (cert.bucketDPs[bi]'hbi).bucket.gX) = 0 ∧
      1 ≤ (if sj then (cert.bucketDPs[bi]'hbi).bucket.L1 else (cert.bucketDPs[bi]'hbi).bucket.L0) ∧
      walkPrefixL sec.a sec.gNxt sec.ch r.val = 0)) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let rim := sec.rim r; let geo := sec.geo r; let gA := physicalEffFan D hT hCore hBnd rim.tipA; let gB := physicalEffFan D hT hCore hBnd rim.tipB
    let sCur := (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).sig
    let sEnd : D2SiteSig :=
      if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
      else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩; let lCur := walkPrefixL sec.a sec.gNxt sec.ch r.val; let glSo1 : ℚ := if !sj && (r.val == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0; let glSo2 : ℚ := if !sj && (r.val + 1 == sec.a) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0
    let blk := d2BlockSpec cert bi b sj sCur sNxt lCur glSo1 glSo2 radBlk (.c6 diag gA gB); let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    let blkAtoms : ℝ := dualFaceWeight ctx.W (sec.dss r) + (∑ f ∈ geo.sssFaces, dualFaceWeight ctx.W f) + (∑ d ∈ Finset.range (1 + blockEarDelta geo.kind), dualFaceWeight ctx.W (P.outsideFace ((finRotate P.size)^[d] rim.iStart))) + (∑ w ∈ geo.pocketSites, ∑ kE ∈ shellBoundaryEdges D w, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE))
    (∀ sf ∈ blk.fb, D2BucketGenFaceMem cert bi b sf) →
    (∀ sb ∈ blk.bb, D2BucketGenOrdBndMem cert bi b sb) →
    (∀ c ∈ blk.cb, D2BucketGenFaceMem cert bi b c.2.2.1 ∧ D2BucketGenCutBndMem cert bi b c.2.2.2) →
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true,
        let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)
        rim.tipA ≠ cd.sCut ∧ rim.tipB ≠ cd.sCut) →
      ∃ del : ℝ, 0 ≤ del ∧ blkAtoms + del + (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0))
           else 0) +
          (if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY
           else 0) +
          (∑ u ∈ Finset.Ico lCur (lCur + (gA + gB)), sectorArcGamTerm D ctx.bndNode cert bi b sj u) ≤
          ((blk.fb.map bg.faceSlot).map oc.faceVal).sum +
          ((blk.bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum +
          (((blk.ieb.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      (rim.tipA = cd.sCut → ∃ hc : aCut.val < blk.cb.length,
          let c := blk.cb[aCut.val]'hc
          ∃ del : ℝ, 0 ≤ del ∧ blkAtoms + (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) + del ≤ ((blk.fb.map bg.faceSlot).map oc.faceVal).sum - oc.faceVal (bg.faceSlot c.1) + oc.faceVal (bg.faceSlot c.2.2.1) + (((blk.bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum - oc.bndOrdVal (bg.bndOrdSlot c.2.1) + oc.bndCutVal (bg.bndCutSlot c.2.2.2)) +
              (((blk.ieb.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) ∧
      (rim.tipB = cd.sCut → ∃ hc : gA + aCut.val < blk.cb.length,
          let c := blk.cb[gA + aCut.val]'hc
          ∃ del : ℝ, 0 ≤ del ∧ blkAtoms + (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) + del ≤ ((blk.fb.map bg.faceSlot).map oc.faceVal).sum - oc.faceVal (bg.faceSlot c.1) + oc.faceVal (bg.faceSlot c.2.2.1) + (((blk.bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum - oc.bndOrdVal (bg.bndOrdSlot c.2.1) + oc.bndCutVal (bg.bndCutSlot c.2.2.2)) +
              (((blk.ieb.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi)) := by
  intro P b bg secTag xyOn sjt rim geo gA gB sCur sEnd sNxt lCur glSo1 glSo2 blk oc blkAtoms hMemF hMemB hMemC; have hep := step_endpoints_ctx sec r; obtain ⟨hk0, hR0, hget0⟩ := hep.1; let k0 := sec.baseOff + sec.stepOff r.val
  let iX := (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart
  let rimIdx (j : ℕ) : Fin P.size := (finRotate P.size)^[j] iX; let tieC6Ie := hasTieC6Ie cert.flags; let ptA : Nat := if secTag then 1 else 0; let ptB : Nat := if secTag then 2 else 0; let sA : D2SiteSig := ⟨0, gA, true, sjt, ptA⟩; let sB : D2SiteSig := ⟨0, gB, true, sjt, ptB⟩; let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt; let svA := svOf secTag xyOn sA; let svB := svOf secTag xyOn sB
  let oL := oBetween secTag xyOn b sj sCur sA lCur; let oM := oBetween secTag xyOn b sj sA sB (lCur + gA); let oR := oBetween secTag xyOn b sj sB sNxt (lCur + gA + gB); let e12 := c6IeKey secTag xyOn tieC6Ie 0 sjt sv1 sv2 svA svB diag; let e1A := c6IeKey secTag xyOn tieC6Ie 1 sjt sv1 sv2 svA svB diag; let eAB := c6IeKey secTag xyOn tieC6Ie 2 sjt sv1 sv2 svA svB diag
  let eB2 := c6IeKey secTag xyOn tieC6Ie 3 sjt sv1 sv2 svA svB diag; let eDg := c6IeKey secTag xyOn tieC6Ie 4 sjt sv1 sv2 svA svB diag; let fanA := buildD2SooFan cert bi b sA oL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) (gamSectorLShiftQ cert bi sj) none (radBlk && decide (1 ≤ gA))
  let fanB := buildD2SooFan cert bi b sB oM oR (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) (gamSectorLShiftQ cert bi sj) none (radBlk && gA == 0 && decide (1 ≤ gB))
  have hchR : sec.ch r = .c6 diag gA gB := by rw [sec.hChDef]; unfold physStepChoice; simp [hk, gA, gB, rim]
  have hLen3 : (stepRimEntries cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).length = 3 := by rw [stepRimEntries_length, hchR]; rfl
  let allEntries : List D2RimEntry := (List.finRange S.a0).flatMap (stepRimEntries cert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0) ++ (List.finRange S.a1).flatMap (stepRimEntries cert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1); obtain ⟨hk1Raw, hget1⟩ := sec.hGet r 1 (hLen3 ▸ (by decide : 1 < 3))
  obtain ⟨hk2Raw, hget2⟩ := sec.hGet r 2 (hLen3 ▸ (by decide : 2 < 3)); have hk1 : k0 + 1 < P.size := hk1Raw; have hk2 : k0 + 2 < P.size := hk2Raw
  have hEnts6 : stepRimEntries cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r = [stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r, ⟨sA, oL, oM, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gA pos true (max 1 (min sCur.g 2)) (max 1 (min gB 2)) sjt ptA⟩, ⟨sB, oM, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gB pos true
         (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) sjt ptB⟩] := by
    unfold stepRimEntries; rw [hchR]; dsimp only [sA, sB, oL, oM, oR, sCur, sNxt, sEnd, lCur, sjt, ptA, ptB, secTag, xyOn]
    unfold stepRimCoreEntry; by_cases hr0 : r.val = 0 <;> simp [hr0]
  have hget1' : allEntries[k0 + 1]'(ctx.hLen.symm ▸ hk1) = ⟨sA, oL, oM, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gA pos true
        (max 1 (min sCur.g 2)) (max 1 (min gB 2)) sjt ptA⟩ := by
    dsimp only [allEntries, b] at hEnts6 ⊢; rw [hget1]; simp only [hEnts6, List.getElem_cons_succ, List.getElem_cons_zero]
  have hget2' : allEntries[k0 + 2]'(ctx.hLen.symm ▸ hk2) = ⟨sB, oM, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gB pos true
        (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) sjt ptB⟩ := by
    dsimp only [allEntries, b] at hEnts6 ⊢; rw [hget2]; simp only [hEnts6, List.getElem_cons_succ, List.getElem_cons_zero]
  have hr6 := rim.c6_rim diag hk
  have hv1 : P.vertex (rimIdx (k0 + 1)) = rim.tipA := by dsimp only [rimIdx]; rw [Function.iterate_succ_apply', ← hR0]; exact hr6.2.2.2.2.1
  have hv2 : P.vertex (rimIdx (k0 + 2)) = rim.tipB := by
    dsimp only [rimIdx]; rw [show k0 + 2 = 2 + k0 by omega, Function.iterate_add_apply, ← hR0]; exact hr6.2.2.2.2.2.1
  have hv3 : P.vertex (finRotate P.size (rimIdx (k0 + 2))) = sec.core r.succ := by
    dsimp only [rimIdx]; rw [← Function.iterate_succ_apply' (finRotate P.size) (k0 + 2) iX, show (k0 + 2).succ = 3 + k0 by omega, Function.iterate_add_apply, ← hR0]
    have hv := rim.vEnd_eq; simpa [hk, blockEarDelta] using hv
  have hWpA : ctx.W.p rim.tipA = (bg.T.pInt svA : ℝ) / (cert.den : ℝ) := by
    have h := ctx.hWpRim (k0 + 1) hk1; rw [hv1] at h; rw [h]; exact congrArg (fun e : D2RimEntry => (bg.T.pInt (svOf secTag xyOn e.sig) : ℝ) / (cert.den : ℝ)) hget1'
  have hWpB : ctx.W.p rim.tipB = (bg.T.pInt svB : ℝ) / (cert.den : ℝ) := by
    have h := ctx.hWpRim (k0 + 2) hk2; rw [hv2] at h; rw [h]; exact congrArg (fun e : D2RimEntry => (bg.T.pInt (svOf secTag xyOn e.sig) : ℝ) / (cert.den : ℝ)) hget2'
  have hw := walkNode_invariants_and_admissible cert bi b sj sec.a sec.gNxt sec.ch sec.haEq sec.haGe2 sec.hGEnd sec.hGInt sec.hChValid sec.hWalkL sec.hWalkE; have heNextEq : sec.eNext = hw.2.1.choose := D2DagNode.endNode.inj (sec.heNext.symm.trans hw.2.1.choose_spec.1)
  have hloc := (stepRimEntries_local_laws cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext sec.haGe2 (heNextEq ▸ hw.2.1.choose_spec.2.2.1) (heNextEq ▸ hw.2.1.choose_spec.2.1)
    sec.hWalkL (fun j gTj hj => by have := sec.hChValid j; rw [hj] at this; exact this.2.1)).1 r
  have hoLEq : (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).oR = oL := by
    have h1 := hloc.1 0 (by rw [hLen3]; decide); rw [stepRimEntries_get0] at h1; simpa only [hEnts6, List.getElem_cons_succ, List.getElem_cons_zero] using h1
  have hPairL := ctx_hWSO_right_pair D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx k0 hk0; have hPairM := ctx_hWSO_right_pair D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx (k0 + 1) hk1; have hPairR := ctx_hWSO_right_pair D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx (k0 + 2) hk2; have hk1Mod : (k0 + 1) % P.size = k0 + 1 := Nat.mod_eq_of_lt hk1
  have hk2Mod : (k0 + 1 + 1) % P.size = k0 + 2 := Nat.mod_eq_of_lt hk2
  have hget1Mod : allEntries[(k0 + 1) % P.size]'(ctx.hLen.symm ▸ Nat.mod_lt _ (by omega)) = ⟨sA, oL, oM, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gA pos true
        (max 1 (min sCur.g 2)) (max 1 (min gB 2)) sjt ptA⟩ := by
    simpa only [hk1Mod] using hget1'
  have hget2Mod : allEntries[(k0 + 1 + 1) % P.size]'(ctx.hLen.symm ▸ Nat.mod_lt _ (by omega)) = ⟨sB, oM, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.flags) gB pos true
        (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) sjt ptB⟩ := by
    simpa only [hk2Mod] using hget2'
  have hNextSig := hep.2.2.2.2.2.2.2.1 (Nat.mod_lt _ (by omega)); simp only [hk, blockEarDelta] at hNextSig
  have hRot1 : finRotate P.size rim.iStart = (finRotate P.size)^[k0 + 1] iX := by rw [Function.iterate_succ_apply', ← hR0]
  have hRot2 : (finRotate P.size)^[2] rim.iStart = (finRotate P.size)^[k0 + 2] iX := by rw [show k0 + 2 = 2 + k0 by omega, Function.iterate_add_apply, ← hR0]
  have hPL : ctx.W.p (P.support rim.iStart) = (bg.T.pInt (.outer oL) : ℝ) / (cert.den : ℝ) ∧ ctx.W.lx (sec.core r.castSucc, P.support rim.iStart) = (bg.T.lxInt (soKey sv1 oL .soR sCur.g) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (sec.core r.castSucc, P.support rim.iStart) = (bg.T.leInt (soKey sv1 oL .soR sCur.g) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.lx (rim.tipA, P.support rim.iStart) = (bg.T.lxInt (soKey svA oL .soL gA) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (rim.tipA, P.support rim.iStart) = (bg.T.leInt (soKey svA oL .soL gA) : ℝ) / (cert.den : ℝ) := by
    dsimp only at hPairL
    rw [← hR0, rim.vStart_eq, hRot1, hv1, hget0, hoLEq, hget1Mod] at hPairL; exact hPairL
  have hPM : ctx.W.p (P.support (finRotate P.size rim.iStart)) = (bg.T.pInt (.outer oM) : ℝ) / (cert.den : ℝ) ∧ ctx.W.lx (rim.tipA, P.support (finRotate P.size rim.iStart)) = (bg.T.lxInt (soKey svA oM .soR gA) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (rim.tipA, P.support (finRotate P.size rim.iStart)) = (bg.T.leInt (soKey svA oM .soR gA) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.lx (rim.tipB, P.support (finRotate P.size rim.iStart)) = (bg.T.lxInt (soKey svB oM .soL gB) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (rim.tipB, P.support (finRotate P.size rim.iStart)) = (bg.T.leInt (soKey svB oM .soL gB) : ℝ) / (cert.den : ℝ) := by
    dsimp only at hPairM
    have hfr : finRotate P.size ((finRotate P.size)^[k0 + 1] iX) = (finRotate P.size)^[k0 + 2] iX := by rw [← Function.iterate_succ_apply' (finRotate P.size) (k0 + 1) iX]
    rw [hv1, hfr, hv2, ← hRot1, hget1', hget2Mod] at hPairM; exact hPairM
  have hPR : ctx.W.p (P.support ((finRotate P.size)^[2] rim.iStart)) = (bg.T.pInt (.outer oR) : ℝ) / (cert.den : ℝ) ∧ ctx.W.lx (rim.tipB, P.support ((finRotate P.size)^[2] rim.iStart)) = (bg.T.lxInt (soKey svB oR .soR gB) : ℝ) / (cert.den : ℝ) ∧ ctx.W.le (rim.tipB, P.support ((finRotate P.size)^[2] rim.iStart)) = (bg.T.leInt (soKey svB oR .soR gB) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.lx (sec.core r.succ, P.support ((finRotate P.size)^[2] rim.iStart)) = (bg.T.lxInt (soKey sv2 oR .soL sNxt.g) : ℝ) / (cert.den : ℝ) ∧
      ctx.W.le (sec.core r.succ, P.support ((finRotate P.size)^[2] rim.iStart)) = (bg.T.leInt (soKey sv2 oR .soL sNxt.g) : ℝ) / (cert.den : ℝ) := by
    dsimp only at hPairR
    have hmod3 : (k0 + 2 + 1) % P.size = (k0 + 1 + 2) % P.size := rfl
    have hNextSig3 : (allEntries[(k0 + 2 + 1) % P.size]'(ctx.hLen.symm ▸ Nat.mod_lt _ (by omega))).sig = sNxt := by simpa only [hmod3] using hNextSig
    rw [hv2, hv3, ← hRot2, hget2', hNextSig3] at hPairR; exact hPairR
  have hDisjDP : Disjoint (deepShellSites D) (pureShellSites D) := S.shellSites_eq_union.2; have huDS : sec.core r.castSucc ∈ deepShellSites D := sec.hCoreDeep r.castSucc; have hvDS : sec.core r.succ ∈ deepShellSites D := sec.hCoreDeep r.succ; have hneUA : sec.core r.castSucc ≠ (sec.rim r).tipA := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ huDS) hr6.1
  have hneUB : sec.core r.castSucc ≠ (sec.rim r).tipB := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ huDS) hr6.2.1; have hneVA : sec.core r.succ ≠ (sec.rim r).tipA := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ hvDS) hr6.1; have hneVB : sec.core r.succ ≠ (sec.rim r).tipB := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ hvDS) hr6.2.1; have hneAB : (sec.rim r).tipA ≠ (sec.rim r).tipB := hr6.2.2.1
  have hIE12 := sec.hWIE r (sec.core r.castSucc) (sec.core r.succ) e12 (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, and_self, ↓reduceIte]; rfl); have hIE1A := sec.hWIE r (sec.core r.castSucc) (sec.rim r).tipA e1A (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, hneVA.symm, and_false, and_self, ↓reduceIte]; rfl)
  have hIEAB := sec.hWIE r (sec.rim r).tipA (sec.rim r).tipB eAB (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, hneUA.symm, false_and, and_self, ↓reduceIte]; rfl); have hIEB2 := sec.hWIE r (sec.rim r).tipB (sec.core r.succ) eB2 (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, hneUB.symm, hneAB.symm, false_and, and_self, ↓reduceIte]; rfl)
  have hIEDg : (if !diag then ctx.W.lx (sec.core r.castSucc, rim.tipB) else ctx.W.lx (rim.tipA, sec.core r.succ)) = (bg.T.ilxInt eDg : ℝ) / (cert.den : ℝ) ∧ (if !diag then ctx.W.le (sec.core r.castSucc, rim.tipB) else ctx.W.le (rim.tipA, sec.core r.succ)) =
        (bg.T.ileInt eDg : ℝ) / (cert.den : ℝ) := by
    cases diag with
    | false =>
      simpa using sec.hWIE r (sec.core r.castSucc) (sec.rim r).tipB eDg (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, hneVB.symm, hneAB.symm, hneUA, and_false, false_and, and_self, ↓reduceIte]; rfl)
    | true =>
      simpa using sec.hWIE r (sec.rim r).tipA (sec.core r.succ) eDg (by unfold stepIeLabel; rw [hchR]; simp only [eq_self, hneUA.symm, hneVB, hneAB, false_and, and_false, and_self, ↓reduceIte]; rfl)
  have hfDssVal : (sec.dss r).val = {sec.core r.castSucc, sec.core r.succ, sec.dSite} := (sec.hDssVal r).trans finset_triple_perm.2.2.1
  have hfOLVal : (P.outsideFace rim.iStart).val = {sec.core r.castSucc, P.support rim.iStart, rim.tipA} := by rw [P.outside_vertices rim.iStart, rim.vStart_eq, hr6.2.2.2.2.1]; exact finset_triple_perm.2.1
  have hfOLDir : (sec.core r.castSucc, P.support rim.iStart) ∈
      directedEdges (positiveTriangle (P.outsideFace rim.iStart)) := by
    rw [outsideFace_directedEdges P rim.iStart, rim.vStart_eq]; simp
  have hfOMVal : (P.outsideFace (finRotate P.size rim.iStart)).val =
      {rim.tipA, P.support (finRotate P.size rim.iStart), rim.tipB} := by
    rw [P.outside_vertices (finRotate P.size rim.iStart), hr6.2.2.2.2.1]; have h2 : P.vertex (finRotate P.size (finRotate P.size rim.iStart)) = rim.tipB := hr6.2.2.2.2.2.1; rw [h2]; exact finset_triple_perm.2.1
  have hfOMDir : (rim.tipA, P.support (finRotate P.size rim.iStart)) ∈
      directedEdges (positiveTriangle (P.outsideFace (finRotate P.size rim.iStart))) := by
    rw [outsideFace_directedEdges P (finRotate P.size rim.iStart), hr6.2.2.2.2.1]; simp
  have hfORVal : (P.outsideFace ((finRotate P.size)^[2] rim.iStart)).val =
      {rim.tipB, P.support ((finRotate P.size)^[2] rim.iStart), sec.core r.succ} := by
    rw [P.outside_vertices ((finRotate P.size)^[2] rim.iStart), hr6.2.2.2.2.2.1]
    have h3 : P.vertex (finRotate P.size ((finRotate P.size)^[2] rim.iStart)) = sec.core r.succ := by
      have hv := rim.vEnd_eq; simpa [hk, blockEarDelta, Function.iterate_succ_apply'] using hv
    rw [h3]; exact finset_triple_perm.2.1
  have hfORDir : (rim.tipB, P.support ((finRotate P.size)^[2] rim.iStart)) ∈
      directedEdges (positiveTriangle (P.outsideFace ((finRotate P.size)^[2] rim.iStart))) := by
    rw [outsideFace_directedEdges P ((finRotate P.size)^[2] rim.iStart), hr6.2.2.2.2.2.1]; simp
  let fS1Sym : D2SymFace :=
    if !diag then ⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩
    else ⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩
  let fS2Sym : D2SymFace :=
    if !diag then ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩
    else ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩
  have hFbSplit : blk.fb = [⟨⟨sv1, some (.sd (if sNxt.xb == 0 then .sd0 else .sdL) ((if sj then b.a1 else b.a0) + 2)), 1, none, 0, 0⟩, ⟨sv2, some (.sd (if sCur.xb == 0 then .sd0 else .sdR) ((if sj then b.a1 else b.a0) + 2)), -1, none, 0, 0⟩, ⟨.deep ((if sj then b.a1 else b.a0) + 2), none, 0, some e12, 1, 0⟩⟩, fS1Sym, fS2Sym, ⟨⟨sv1, some (soKey svA oL .soL gA), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some e1A, -1, 0⟩,
        ⟨svA, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩,
       ⟨⟨svA, some (soKey svB oM .soL gB), -1, none, 0, 0⟩, ⟨.outer oM, none, 0, some eAB, -1, 0⟩, ⟨svB, some (soKey svA oM .soR gA), 1, none, 0, 0⟩⟩,
       ⟨⟨svB, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eB2, -1, 0⟩, ⟨sv2, some (soKey svB oR .soR gB), 1, none, 0, 0⟩⟩] ++ fanA.faces ++ fanB.faces := by
    cases diag <;> rfl
  obtain ⟨del, hdel, hNF⟩ := step_c6_nonFan_le hT hOMatch hbi ctx.W diag hfDssVal (sec.hDssEdge r) hr6.2.2.2.2.2.2.2.2.1 hr6.2.2.2.2.2.2.2.2.2 hfOLVal hfOLDir hfOMVal hfOMDir hfORVal hfORDir hep.2.1 hep.2.2.1 hWpA hWpB sec.hWpD hPL.1 hPM.1 hPR.1 hep.2.2.2.2.2.1 hep.2.2.2.2.2.2.1 hep.2.2.2.1 hep.2.2.2.2.1 hPL.2.1 hPL.2.2.1 hPL.2.2.2.1 hPL.2.2.2.2 hPM.2.1 hPM.2.2.1 hPM.2.2.2.1 hPM.2.2.2.2
    hPR.2.1 hPR.2.2.1 hPR.2.2.2.1 hPR.2.2.2.2
    hIE12.1 hIE12.2 hIE1A.1 hIE1A.2 hIEAB.1 hIEAB.2 hIEB2.1 hIEB2.2 hIEDg.1 hIEDg.2
    (hMemF _ (by rw [hFbSplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))))
    (hMemF fS1Sym (by rw [hFbSplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    (hMemF fS2Sym (by rw [hFbSplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    (hMemF _ (by rw [hFbSplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    (hMemF _ (by rw [hFbSplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
    (hMemF _ (by rw [hFbSplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
  have hgl1 : (glSo1 : ℝ) * normSq D (sec.core r.castSucc) (P.support rim.iStart) =
      if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0))
      else 0 := by
    by_cases h0 : sj = false ∧ r.val = 0 ∧ b.gX = 0
    · rcases h0 with ⟨hsj, hr0, hgX0⟩
      have hX : sec.core r.castSucc = bridge.pX := by rw [show r.castSucc = 0 from Fin.ext hr0, sec.hCoreStart, hsj]; rfl
      have hSup := sec.hSupFirst0 hsj r hr0 hgX0; dsimp only [P, rim]; simp only [glSo1, hsj, hr0, hgX0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hX, hSup]
    · have hf : (!sj && (r.val == 0) && b.gX == 0) = false := not_sj_beq_and_false h0; simp only [glSo1, hf, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_mul, h0]
  have hgl2 : (glSo2 : ℝ) * normSq D (P.support ((finRotate P.size)^[2] rim.iStart)) (sec.core r.succ) =
      if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY
      else 0 := by
    by_cases h1 : sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0
    · rcases h1 with ⟨hsj, hlast, hgY0⟩
      have hY : sec.core r.succ = bridge.pY := by rw [show r.succ = ⟨sec.a, Nat.lt_succ_self sec.a⟩ from Fin.ext hlast, sec.hCoreEnd, hsj]; rfl
      have hSup := sec.hSupLast0 hsj r hlast hgY0; simp only [hk, blockEarDelta] at hSup; dsimp only [P, rim]; simp only [glSo2, hsj, hlast, hgY0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hSup, hY]; rfl
    · have hf : (!sj && (r.val + 1 == sec.a) && b.gY == 0) = false := not_sj_beq_and_false h1; simp only [glSo2, hf, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_mul, h1]
  have hBbSplit : blk.bb = fanA.bnds ++ fanB.bnds := rfl; have hCbSplit : blk.cb = fanA.cutOpts ++ fanB.cutOpts := rfl; have hIeEq : blk.ieb = [e12, e1A, eAB, eB2, eDg] := rfl
  have hSooA := sooFan_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hgMaxCore hgMaxTip e0 e1 ctx (k0 + 1) hk1 sA oL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) (gamSectorLShiftQ cert bi sj) none (radBlk && decide (1 ≤ gA)) (by dsimp only; rw [hget1']; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
    (fun hT1 => (gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 (he1.trans hT1))).2.2.2.2.1 sj)
    (fun sf hf => hMemF sf (by rw [hFbSplit]; exact List.mem_append_left _ (List.mem_append_right _ hf)))
    (fun sb hb => hMemB sb (by rw [hBbSplit]; exact List.mem_append_left _ hb))
    (fun c hc => hMemC c (by rw [hCbSplit]; exact List.mem_append_left _ hc))
  have hSooB := sooFan_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hgMaxCore hgMaxTip e0 e1 ctx (k0 + 2) hk2 sB oM oR (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) (gamSectorLShiftQ cert bi sj) none (radBlk && gA == 0 && decide (1 ≤ gB)) (by dsimp only; rw [hget2']; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
    (fun hT1 => (gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 (he1.trans hT1))).2.2.2.2.1 sj)
    (fun sf hf => hMemF sf (by rw [hFbSplit]; exact List.mem_append_right _ hf))
    (fun sb hb => hMemB sb (by rw [hBbSplit]; exact List.mem_append_right _ hb))
    (fun c hc => hMemC c (by rw [hCbSplit]; exact List.mem_append_right _ hc))
  have hCumA : (∑ j ∈ Finset.range (k0 + 1), physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j))) =
      (if sj then b.gX + b.L0 + b.gY else b.gX) + lCur := (sec.hCum r).1
  have hCumB : (∑ j ∈ Finset.range (k0 + 2), physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j))) =
      (if sj then b.gX + b.L0 + b.gY else b.gX) + (lCur + gA) := by
    rw [show k0 + 2 = (k0 + 1) + 1 by omega, Finset.sum_range_succ, hCumA, hv1, Nat.add_assoc]
  have hBlkEq : blkAtoms = dualFaceWeight ctx.W (sec.dss r) + dualFaceWeight ctx.W rim.fSss1 + dualFaceWeight ctx.W rim.fSss2 + dualFaceWeight ctx.W (P.outsideFace rim.iStart) + dualFaceWeight ctx.W (P.outsideFace (finRotate P.size rim.iStart)) + dualFaceWeight ctx.W (P.outsideFace ((finRotate P.size)^[2] rim.iStart)) + (∑ kE ∈ shellBoundaryEdges D rim.tipA,
        (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) +
      (∑ kE ∈ shellBoundaryEdges D rim.tipB, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) := by
    dsimp only [blkAtoms]; rw [hr6.2.2.2.2.2.2.2.1, Finset.sum_pair hr6.2.2.2.2.2.2.1, hr6.2.2.2.1, Finset.sum_pair hneAB, hk]; simp [blockEarDelta, Finset.sum_range_succ]; ring
  have hFbMap : ((blk.fb.map bg.faceSlot).map oc.faceVal).sum = ((([⟨⟨sv1, some (.sd (if sNxt.xb == 0 then .sd0 else .sdL) ((if sj then b.a1 else b.a0) + 2)), 1, none, 0, 0⟩, ⟨sv2, some (.sd (if sCur.xb == 0 then .sd0 else .sdR) ((if sj then b.a1 else b.a0) + 2)), -1, none, 0, 0⟩, ⟨.deep ((if sj then b.a1 else b.a0) + 2), none, 0, some e12, 1, 0⟩⟩, fS1Sym, fS2Sym,
          ⟨⟨sv1, some (soKey svA oL .soL gA), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some e1A, -1, 0⟩, ⟨svA, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩,
          ⟨⟨svA, some (soKey svB oM .soL gB), -1, none, 0, 0⟩, ⟨.outer oM, none, 0, some eAB, -1, 0⟩, ⟨svB, some (soKey svA oM .soR gA), 1, none, 0, 0⟩⟩,
          ⟨⟨svB, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eB2, -1, 0⟩, ⟨sv2, some (soKey svB oR .soR gB), 1, none, 0, 0⟩⟩] : List D2SymFace).map bg.faceSlot).map oc.faceVal).sum +
      ((fanA.faces.map bg.faceSlot).map oc.faceVal).sum +
      ((fanB.faces.map bg.faceSlot).map oc.faceVal).sum := by
    rw [hFbSplit, List.map_append, List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have hBbMap : ((blk.bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum = ((fanA.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum +
      ((fanB.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum := by
    rw [hBbSplit, List.map_append, List.map_append, List.sum_append]
  have hBoundAB : lCur + (gA + gB) ≤ if sj then b.L1 else b.L0 := by
    have h := hep.2.2.2.2.2.2.2.2.2; simpa [hchR, D2StepChoice.tipFanSum, lCur] using h
  constructor
  · intro hOrd
    have hA1 := hSooA.1 (by rcases hOrd with hF | hNe; exact Or.inl hF; exact Or.inr fun hT1 => by rw [hv1]; exact (hNe hT1).1)
    have hB1 := hSooB.1 (by rcases hOrd with hF | hNe; exact Or.inl hF; exact Or.inr fun hT1 => by rw [hv2]; exact (hNe hT1).2)
    rw [hv1, hCumA] at hA1; rw [hv2, hCumB] at hB1; have hBoundA : lCur + gA ≤ if sj then b.L1 else b.L0 := le_trans (Nat.add_le_add_left (Nat.le_add_right gA gB) lCur) hBoundAB
    have hBoundB : (lCur + gA) + gB ≤ if sj then b.L1 else b.L0 := by rw [Nat.add_assoc]; exact hBoundAB
    have hIcoA := fanGamShift_sector_eq_Ico D ctx.bndNode cert bi b sj rim.tipA lCur gA (radBlk && decide (1 ≤ gA)) hBoundA (fun hgNe => by
        have h1g : 1 ≤ gA := Nat.pos_of_ne_zero hgNe; simp only [Bool.and_eq_true, decide_eq_true_eq, h1g, and_true]
        exact hRadBlk)
    have hIcoB := fanGamShift_sector_eq_Ico D ctx.bndNode cert bi b sj rim.tipB (lCur + gA) gB (radBlk && gA == 0 && decide (1 ≤ gB)) hBoundB (fun hgNe => by
        have h1g : 1 ≤ gB := Nat.pos_of_ne_zero hgNe; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, h1g, and_true, hRadBlk]
        constructor
        · rintro ⟨⟨hgP, hL, hl0⟩, hga0⟩; exact ⟨hgP, hL, by dsimp only [lCur]; rw [hl0, hga0]⟩
        · rintro ⟨hgP, hL, hsum0⟩
          have ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp hsum0
          exact ⟨⟨hgP, hL, h1⟩, h2⟩)
    dsimp only [b] at hIcoA hIcoB hA1 hB1 ⊢; rw [hIcoA] at hA1; rw [hIcoB] at hB1; have hCons := Finset.sum_Ico_consecutive (sectorArcGamTerm D ctx.bndNode cert bi b sj) (Nat.le_add_right lCur gA) (Nat.add_le_add_left (Nat.le_add_right gA gB) lCur); rw [Nat.add_assoc] at hB1
    refine ⟨del, hdel, ?_⟩
    rw [hBlkEq, hFbMap, hBbMap, hIeEq]; rw [hgl1, hgl2] at hNF; linarith
  · intro hT1 cd aCut; subst hT1; have hz := gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 he1)
    have hgl1Z : (glSo1 : ℝ) = 0 := by dsimp only [glSo1]; split_ifs <;> simp [hz.2.2.2.1]
    have hgl2Z : (glSo2 : ℝ) = 0 := by dsimp only [glSo2]; split_ifs <;> simp [hz.2.2.2.1]
    have hFanALen : fanA.cutOpts.length = gA := ((buildD2SooFan_spec cert bi b sA oL oM _ _ _ _ _).2.2 he1).1
    constructor
    · intro hsCutA; obtain ⟨hcA, hACut⟩ := hSooA.2 rfl (by rw [hv1]; exact hsCutA)
      have hBOrd := hSooB.1 (Or.inr fun _ => by rw [hv2, ← hsCutA]; exact hneAB.symm)
      rw [hv1] at hACut; rw [hv2] at hBOrd; rw [fanGamShift_zero_of_empty (hempty := hGen.gam_empty_of_e1 he1) (hgLc := hz.2.2.2.2.1 sj), add_zero] at hBOrd
      have hcCb : aCut.val < blk.cb.length := by rw [hCbSplit, List.length_append]; exact Nat.lt_of_lt_of_le hcA (Nat.le_add_right _ _)
      have hgetCb : blk.cb[aCut.val]'hcCb = fanA.cutOpts[aCut.val]'hcA := by simp only [hCbSplit]; exact List.getElem_append_left hcA
      refine ⟨hcCb, del, hdel, ?_⟩
      rw [hgetCb, hBlkEq, hFbMap, hBbMap, hIeEq]; rw [hgl1Z, hgl2Z, zero_mul, zero_mul, add_zero, add_zero] at hNF; linarith
    · intro hsCutB; obtain ⟨hcB, hBCut⟩ := hSooB.2 rfl (by rw [hv2]; exact hsCutB)
      have hAOrd := hSooA.1 (Or.inr fun _ => by rw [hv1, ← hsCutB]; exact hneAB)
      rw [hv2] at hBCut; rw [hv1] at hAOrd; rw [fanGamShift_zero_of_empty (hempty := hGen.gam_empty_of_e1 he1) (hgLc := hz.2.2.2.2.1 sj), add_zero] at hAOrd
      have hcCb : gA + aCut.val < blk.cb.length := by rw [hCbSplit, List.length_append, hFanALen]; exact Nat.add_lt_add_left hcB gA
      have hgetCb : blk.cb[gA + aCut.val]'hcCb = fanB.cutOpts[aCut.val]'hcB := by simp only [hCbSplit]; rw [List.getElem_append_right (by omega)]; congr 1; omega
      refine ⟨hcCb, del, hdel, ?_⟩
      rw [hgetCb, hBlkEq, hFbMap, hBbMap, hIeEq]; rw [hgl1Z, hgl2Z, zero_mul, zero_mul, add_zero, add_zero] at hNF; linarith

private theorem step_dual_le_oracle {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} {hbi : bi < cert.bucketDPs.size} (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) {e0 e1 : D2EndState}
    {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (r : Fin sec.a) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let sp := walkStepSpec cert bi b sj sec.a sec.gNxt sec.ch r; let geo := sec.geo r; let rim := sec.rim r; let oc := d2PhysicalOracleCert_of_certifiedK2 D O
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true,
        let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)
        (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ geo.pocketSites) →
      ∃ del : ℝ, 0 ≤ del ∧ secStepPhysAtoms sec r + del + secStepGamShift sec r ≤ ((sp.faces.map bg.faceSlot).map oc.faceVal).sum + ((sp.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum + (((sp.ieKeys.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      ∀ (cIdx : Nat) (hlt : cIdx < sp.cutOpts.length), ((0 < r.val ∧ cd.sCut = sec.core r.castSucc ∧ cIdx = (sec.ch r).tipFanSum + aCut.val) ∨ (geo.kind = .c4 ∧ cd.sCut = rim.tipA ∧ cIdx = aCut.val) ∨ (∃ diag, geo.kind = .c6 diag ∧ cd.sCut = rim.tipA ∧ cIdx = aCut.val) ∨ (∃ diag, geo.kind = .c6 diag ∧ cd.sCut = rim.tipB ∧ cIdx = physicalEffFan D hT hCore (hT1 ▸ hBnd) rim.tipA + aCut.val)) →
        let c := sp.cutOpts[cIdx]'hlt
        ∃ del : ℝ, 0 ≤ del ∧ secStepPhysAtoms sec r + (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) + del ≤ ((sp.faces.map bg.faceSlot).map oc.faceVal).sum - oc.faceVal (bg.faceSlot c.1) + oc.faceVal (bg.faceSlot c.2.2.1) + (((sp.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum - oc.bndOrdVal (bg.bndOrdSlot c.2.1) + oc.bndCutVal (bg.bndCutSlot c.2.2.2)) +
            (((sp.ieKeys.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) := by
  intro P b bg sp geo rim oc; have hw := walkNode_invariants_and_admissible cert bi b sj sec.a sec.gNxt sec.ch sec.haEq sec.haGe2 sec.hGEnd sec.hGInt sec.hChValid sec.hWalkL sec.hWalkE; have hAdm := hw.2.2 r; have hep := step_endpoints_ctx sec r; have hDisjDP : Disjoint (deepShellSites D) (pureShellSites D) := S.shellSites_eq_union.2; have huDS : sec.core r.castSucc ∈ deepShellSites D := sec.hCoreDeep r.castSucc
  have hPsub : geo.pocketSites ⊆ pureShellSites D := sec.hPocketsSub r; have hlEndSucc := secStepLEnd_succ sec.a sec.gNxt sec.ch r
  have hgetR_of_len : ∀ {α : Type} {xs ys : List α} {n k : Nat}, xs.length = n → (h1 : n + k < (xs ++ ys).length) → (h2 : k < ys.length) →
      (xs ++ ys)[n + k]'h1 = ys[k]'h2 := fun hLen h1 h2 => by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  have hgetL_of_lt : ∀ {α : Type} {xs ys : List α} {k : Nat}, (h1 : k < (xs ++ ys).length) → (h2 : k < xs.length) →
      (xs ++ ys)[k]'h1 = xs[k]'h2 := fun _ h2 => List.getElem_append_left h2
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let sCur := (stepRimCoreEntry cert b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).sig
  let sEnd : D2SiteSig :=
    if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  let sNxt : D2SiteSig := if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩; let glSo1 : ℚ := if !sj && (r.val == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0; let glSo2 : ℚ := if !sj && (r.val + 1 == sec.a) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0; let lCur := walkPrefixL sec.a sec.gNxt sec.ch r.val
  let mkBlk (radB : Bool) (ch : D2StepChoice) := d2BlockSpec cert bi b sj sCur sNxt lCur glSo1 glSo2 radB ch
  have hOrdC4 : ∀ (hk : geo.kind = .c4), (e1Flag = false ∨ ∀ hT1 : e1Flag = true,
        let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)
        (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ geo.pocketSites) →
      e1Flag = false ∨ ∀ hT1 : e1Flag = true, rim.tipA ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut :=
    fun hk h => h.imp_right fun hN hT1 hEq => (hN hT1).2 (by rw [(geo.c4_spec hk).2.1, ← (rim.c4_rim hk).1, hEq]; simp)
  have hOrdC6 : ∀ {diag : Bool} (hk : geo.kind = .c6 diag), (e1Flag = false ∨ ∀ hT1 : e1Flag = true,
        let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)
        (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ geo.pocketSites) →
      e1Flag = false ∨ ∀ hT1 : e1Flag = true, rim.tipA ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut ∧
        rim.tipB ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut :=
    fun hk h => h.imp_right fun hN hT1 =>
      ⟨fun hEq => (hN hT1).2 (by rw [(rim.c6_rim _ hk).2.2.2.1, hEq]; simp), fun hEq => (hN hT1).2 (by rw [(rim.c6_rim _ hk).2.2.2.1, hEq]; simp)⟩
  by_cases hr0 : r.val = 0
  · have hsrc : walkNode cert bi b sj sec.a sec.gNxt sec.ch r.val (Nat.le_of_lt r.isLt) = .root := by
      have h0 : r = ⟨0, by have := sec.haGe2; omega⟩ := Fin.ext hr0; rw [h0]; rfl
    have hlEnd0 : secStepLEnd sec.a sec.gNxt sec.ch r.val = 0 := by unfold secStepLEnd; simp [hr0]
    have hlCur0 : lCur = 0 := by dsimp only [lCur]; rw [hr0, walkPrefixL_zero]
    let radBlk : Bool := ((if sj then b.gY else b.gX) == 0 && decide (1 ≤ if sj then b.L1 else b.L0))
    have hradBlk : radBlk = true ↔ ((if sj then b.gY else b.gX) = 0 ∧ 1 ≤ (if sj then b.L1 else b.L0) ∧ lCur = 0) := by simp [radBlk, hlCur0]
    have hsCur0 : sCur = if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
        else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ := by dsimp only [sCur]; unfold stepRimCoreEntry; simp [hr0, xyOn]
    have hspEq : sp = buildD2StepSpec cert bi b sj .root (sec.gNxt r) (sec.ch r) := by dsimp only [sp]; unfold walkStepSpec; rw [hsrc]
    have hAdmRoot : d2StepAdmissible cert b sj .root (sec.gNxt r) (sec.ch r) := by rw [← hsrc]; exact hAdm
    have hRoot := buildD2StepSpec_root_eq cert bi b sj (sec.gNxt r) (sec.ch r)
    have hBlkSame0 : d2BlockSpec cert bi b sj (if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩) (if 0 + 1 == (if sj then b.a1 else b.a0) then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩) 0 (if !sj && (0 == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0)
          (if !sj && (0 + 1 == (if sj then b.a1 else b.a0)) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0)
          radBlk (sec.ch r) = mkBlk radBlk (sec.ch r) := by
      have hsNxtEq : (if 0 + 1 == (if sj then b.a1 else b.a0) then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩) = sNxt := by dsimp only [sNxt]; rw [← sec.haEq, hr0]
      have hgl1Eq : (if !sj && (0 == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0) = glSo1 := by dsimp only [glSo1]; rw [hr0]
      have hgl2Eq : (if !sj && (0 + 1 == (if sj then b.a1 else b.a0)) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0) = glSo2 := by dsimp only [glSo2]; rw [← sec.haEq, hr0]
      dsimp only [mkBlk]; rw [← hsCur0, hsNxtEq, hgl1Eq, hgl2Eq, hlCur0]
    have hBlkEq : sp.faces = (mkBlk radBlk (sec.ch r)).fb ∧ sp.bnds = (mkBlk radBlk (sec.ch r)).bb ∧
        sp.cutOpts = (mkBlk radBlk (sec.ch r)).cb ∧ sp.ieKeys = (mkBlk radBlk (sec.ch r)).ieb := by
      rw [hspEq, hRoot.1, hRoot.2.1, hRoot.2.2.1, hRoot.2.2.2]
      exact ⟨congrArg D2BlockSpecOut.fb hBlkSame0, congrArg D2BlockSpecOut.bb hBlkSame0,
        congrArg D2BlockSpecOut.cb hBlkSame0, congrArg D2BlockSpecOut.ieb hBlkSame0⟩
    have hMemF : ∀ sf ∈ (mkBlk radBlk (sec.ch r)).fb, D2BucketGenFaceMem cert bi b sf := fun sf hf =>
      Or.inr (Or.inl ⟨sj, .root, sec.gNxt r, sec.ch r, hAdmRoot, Or.inl (by rw [← hspEq, hBlkEq.1]; exact hf)⟩)
    have hMemB : ∀ sb ∈ (mkBlk radBlk (sec.ch r)).bb, D2BucketGenOrdBndMem cert bi b sb := fun sb hb =>
      Or.inl ⟨sj, .root, sec.gNxt r, sec.ch r, hAdmRoot, by rw [← hspEq, hBlkEq.2.1]; exact hb⟩
    have hMemC : ∀ c ∈ (mkBlk radBlk (sec.ch r)).cb, D2BucketGenFaceMem cert bi b c.2.2.1 ∧ D2BucketGenCutBndMem cert bi b c.2.2.2 := fun c hc =>
      ⟨Or.inr (Or.inl ⟨sj, .root, sec.gNxt r, sec.ch r, hAdmRoot, Or.inr ⟨c, by rw [← hspEq, hBlkEq.2.2.1]; exact hc, rfl⟩⟩), Or.inl ⟨sj, .root, sec.gNxt r, sec.ch r, hAdmRoot, c, by rw [← hspEq, hBlkEq.2.2.1]; exact hc, rfl⟩⟩
    have hpa0 : secStepPhysAtoms sec r = dualFaceWeight ctx.W (sec.dss r) + (∑ f ∈ geo.sssFaces, dualFaceWeight ctx.W f) + (∑ d ∈ Finset.range (1 + blockEarDelta geo.kind), dualFaceWeight ctx.W (P.outsideFace ((finRotate P.size)^[d] rim.iStart))) + (∑ w ∈ geo.pocketSites, ∑ kE ∈ shellBoundaryEdges D w, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) := by
      unfold secStepPhysAtoms; simp [hr0]; rfl
    cases hk : (sec.geo r).kind with
    | c2 =>
      have hchR : sec.ch r = .c2 := by rw [sec.hChDef]; unfold physStepChoice; simp [hk]
      rw [hchR] at hBlkEq hMemF; have hblk := step_blk_c2_le hOMatch sec r hk radBlk hMemF
      constructor
      · intro _; obtain ⟨del, hdel, hle⟩ := hblk; refine ⟨del, hdel, ?_⟩
        have hpa : secStepPhysAtoms sec r = dualFaceWeight ctx.W (sec.dss r) + dualFaceWeight ctx.W (P.outsideFace rim.iStart) := by rw [hpa0, hk, (geo.c2_spec hk).2.1, (geo.c2_spec hk).2.2]; simp [blockEarDelta]
        have hgs : secStepGamShift sec r = (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else 0) +
            (if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) := by
          unfold secStepGamShift; rw [hlEnd0, hlEndSucc, show walkPrefixL sec.a sec.gNxt sec.ch r.val = 0 from hlCur0, hchR]; simp [D2StepChoice.tipFanSum]; rfl
        have hBndsZ : ((sp.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum = 0 := by rw [hBlkEq.2.1]; rfl
        rw [hpa, hgs, hBlkEq.1, hBndsZ, hBlkEq.2.2.2, add_zero]; linarith
      · intro _ _ _ _ _ hcCases
        rcases hcCases with ⟨hpos, _⟩ | ⟨hc4, _⟩ | ⟨_, hc6, _⟩ | ⟨_, hc6, _⟩ <;> [omega; cases hc4; cases hc6; cases hc6]
    | c4 =>
      let gT := physicalEffFan D hT hCore hBnd rim.tipA
      have hchR : sec.ch r = .c4 gT := by rw [sec.hChDef]; unfold physStepChoice; simp [hk, gT, rim]
      rw [hchR] at hBlkEq hMemF hMemB hMemC; have hblk := step_blk_c4_le hOMatch hB he1 hgMaxCore hgMaxTip sec r hk radBlk hradBlk hMemF hMemB hMemC
      constructor
      · intro hOrd; obtain ⟨del, hdel, hle⟩ := hblk.1 (hOrdC4 hk hOrd); refine ⟨del, hdel, ?_⟩; rw [hpa0, hBlkEq.1, hBlkEq.2.1, hBlkEq.2.2.2]; dsimp only [mkBlk, lCur]; unfold secStepGamShift; rw [hlEnd0, hlEndSucc, hchR]; simp only [D2StepChoice.tipFanSum]; rw [show walkPrefixL sec.a sec.gNxt sec.ch r.val = 0 from hlCur0] at hle ⊢; linarith
      · intro hT1 cd aCut cIdx hlt hcCases; subst hT1
        have hCase : rim.tipA = cd.sCut ∧ cIdx = aCut.val := by
          rcases hcCases with ⟨hpos, _⟩ | ⟨_, hs, hc⟩ | ⟨_, hc6, _⟩ | ⟨_, hc6, _⟩ <;> [omega; exact ⟨hs.symm, hc⟩; cases hc6; cases hc6]
        obtain ⟨hcF, del, hdel, hle⟩ := hblk.2 rfl hCase.1; refine ⟨del, hdel, ?_⟩
        have hget : sp.cutOpts[cIdx]'hlt = (mkBlk radBlk (.c4 gT)).cb[aCut.val]'hcF := by simp only [hBlkEq.2.2.1, hCase.2]
        rw [hpa0, hBlkEq.1, hBlkEq.2.1, hBlkEq.2.2.2, hget]; exact hle
    | c6 diag =>
      let gA := physicalEffFan D hT hCore hBnd rim.tipA; let gB := physicalEffFan D hT hCore hBnd rim.tipB
      have hchR : sec.ch r = .c6 diag gA gB := by rw [sec.hChDef]; unfold physStepChoice; simp [hk, gA, gB, rim]
      rw [hchR] at hBlkEq hMemF hMemB hMemC; have hblk := step_blk_c6_le hOMatch hB he1 hgMaxCore hgMaxTip sec r diag hk radBlk hradBlk hMemF hMemB hMemC
      constructor
      · intro hOrd; obtain ⟨del, hdel, hle⟩ := hblk.1 (hOrdC6 hk hOrd); refine ⟨del, hdel, ?_⟩; rw [hpa0, hBlkEq.1, hBlkEq.2.1, hBlkEq.2.2.2]; dsimp only [mkBlk, lCur]; unfold secStepGamShift; rw [hlEnd0, hlEndSucc, hchR]; simp only [D2StepChoice.tipFanSum]; rw [show walkPrefixL sec.a sec.gNxt sec.ch r.val = 0 from hlCur0] at hle ⊢; linarith
      · intro hT1 cd aCut cIdx hlt hcCases; subst hT1
        rcases hcCases with ⟨hpos, _⟩ | ⟨hc4, _⟩ | ⟨_, _, hsA, hc⟩ | ⟨_, _, hsB, hc⟩
        · omega
        · cases hc4
        · obtain ⟨hcA, del, hdel, hle⟩ := (hblk.2 rfl).1 hsA.symm; refine ⟨del, hdel, ?_⟩
          have hget : sp.cutOpts[cIdx]'hlt = (mkBlk radBlk (.c6 diag gA gB)).cb[aCut.val]'hcA := by simp only [hBlkEq.2.2.1, hc]
          rw [hpa0, hBlkEq.1, hBlkEq.2.1, hBlkEq.2.2.2, hget]; exact hle
        · obtain ⟨hcB, del, hdel, hle⟩ := (hblk.2 rfl).2 hsB.symm; refine ⟨del, hdel, ?_⟩; have hc' : cIdx = gA + aCut.val := hc
          have hget : sp.cutOpts[cIdx]'hlt = (mkBlk radBlk (.c6 diag gA gB)).cb[gA + aCut.val]'hcB := by simp only [hBlkEq.2.2.1, hc']
          rw [hpa0, hBlkEq.1, hBlkEq.2.1, hBlkEq.2.2.2, hget]; exact hle
  · have hrPos : 0 < r.val := Nat.pos_of_ne_zero hr0; obtain ⟨st, hst, hstT, hstL, hstG, hstO, hstPG⟩ := walkNode_prevO_eq cert bi b sj sec.a sec.gNxt sec.ch sec.haEq sec.haGe2 sec.hGEnd sec.hGInt sec.hChValid sec.hWalkL sec.hWalkE r.val hrPos r.isLt
    have hstPos : 0 < st.t := by omega
    have hAdmMid : d2StepAdmissible cert b sj (.mid st) (sec.gNxt r) (sec.ch r) := by rw [← hst]; exact hAdm
    have hFanC := step_fanC_le hOMatch hB he1 hgMaxCore hgMaxTip sec r hrPos st hstT hstL hstG hstO hstPG hAdmMid
    have hsCurMid : sCur = ⟨0, st.gCur, false, sjt, 0⟩ := by dsimp only [sCur]; unfold stepRimCoreEntry; simp [hr0, hstG, sjt, secTag]
    have hgLe : st.gCur ≤ lCur := by
      have h := hep.2.2.2.2.2.2.2.2.1 hrPos; change sCur.g ≤ lCur at h; simpa only [hsCurMid] using h
    have hlEndR : secStepLEnd sec.a sec.gNxt sec.ch r.val = st.lCur - st.gCur := by unfold secStepLEnd; simp only [hr0, ↓reduceIte, r.isLt, ↓reduceDIte, hstL, hstG]
    let needRad : Bool := (st.lCur - st.gCur == 0 && (if sj then b.gY else b.gX) == 0 && decide (1 ≤ if sj then b.L1 else b.L0)); let radSCur : Bool := needRad && decide (0 < st.gCur); let radBlk : Bool := needRad && !decide (0 < st.gCur)
    have hradBlk : radBlk = true ↔ ((if sj then b.gY else b.gX) = 0 ∧ 1 ≤ (if sj then b.L1 else b.L0) ∧ lCur = 0) := by
      simp only [radBlk, needRad, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt, Nat.le_zero, hstL]
      exact ⟨fun ⟨⟨⟨hsub, hgP⟩, hL⟩, hg0⟩ => ⟨hgP, hL, by omega⟩, fun ⟨hgP, hL, hl0⟩ => ⟨⟨⟨by omega, hgP⟩, hL⟩, by omega⟩⟩
    have hspEq : sp = buildD2StepSpec cert bi b sj (.mid st) (sec.gNxt r) (sec.ch r) := by dsimp only [sp]; unfold walkStepSpec; rw [hst]
    have hMid := buildD2StepSpec_mid_eq cert bi b sj st hstPos (sec.gNxt r) (sec.ch r); let blk := mkBlk radBlk (sec.ch r); let fanC := buildD2SooFan cert bi b sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ cert bi sj) none radSCur
    let blkRaw := d2BlockSpec cert bi b sj ⟨0, st.gCur, false, sjt, 0⟩ (if st.t + 1 == (if sj then b.a1 else b.a0) then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩) st.lCur (if !sj && (st.t == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0) (if !sj && (st.t + 1 == (if sj then b.a1 else b.a0)) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0) radBlk (sec.ch r)
    have hBlkSame : blkRaw = blk := by
      have hsNxtEq : (if st.t + 1 == (if sj then b.a1 else b.a0) then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩) = sNxt := by dsimp only [sNxt]; rw [hstT, ← sec.haEq]
      have hgl1Eq : (if !sj && (st.t == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0) = glSo1 := by dsimp only [glSo1]; rw [hstT]
      have hgl2Eq : (if !sj && (st.t + 1 == (if sj then b.a1 else b.a0)) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0) = glSo2 := by dsimp only [glSo2]; rw [hstT, ← sec.haEq]
      dsimp only [blkRaw, blk, mkBlk, lCur]; rw [← hsCurMid, hsNxtEq, hstL, hgl1Eq, hgl2Eq]
    have hSpSplit : sp.faces = blk.fb ++ fanC.faces ∧ sp.bnds = blk.bb ++ fanC.bnds ∧
        sp.cutOpts = blk.cb ++ fanC.cutOpts ∧ sp.ieKeys = blk.ieb := by
      have hBS := hBlkSame; dsimp only [blkRaw] at hBS; rw [hspEq]; dsimp only [fanC]
      exact ⟨by rw [hMid.1, hBS, ← hsCurMid], by rw [hMid.2.1, hBS, ← hsCurMid],
        by rw [hMid.2.2.1, hBS, ← hsCurMid], by rw [hMid.2.2.2, hBS]⟩
    have hFanCEq : buildD2SooFan cert bi b ⟨0, st.gCur, false, sjt, 0⟩ st.prevO blkRaw.oBlkL (max 1 st.prevG) (max 1 blkRaw.oRight.gCap)
          (gamSectorLShiftQ cert bi sj) none radSCur = fanC := by dsimp only [fanC]; rw [hBlkSame, ← hsCurMid]
    dsimp only [b, secTag, xyOn, sjt, sEnd, needRad, radSCur, radBlk, blkRaw] at hFanCEq hFanC; rw [hFanCEq] at hFanC
    have hFacesSum : ((sp.faces.map bg.faceSlot).map oc.faceVal).sum =
        ((blk.fb.map bg.faceSlot).map oc.faceVal).sum + ((fanC.faces.map bg.faceSlot).map oc.faceVal).sum := by
      rw [hSpSplit.1]; simp [List.map_append, List.sum_append]
    have hBndsSum : ((sp.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum =
        ((blk.bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum + ((fanC.bnds.map bg.bndOrdSlot).map oc.bndOrdVal).sum := by
      rw [hSpSplit.2.1]; simp [List.map_append, List.sum_append]
    have hMemF : ∀ sf ∈ blk.fb, D2BucketGenFaceMem cert bi b sf := fun sf hf =>
      Or.inr (Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdmMid, Or.inl (by rw [← hspEq, hSpSplit.1]; exact List.mem_append_left _ hf)⟩)
    have hMemB : ∀ sb ∈ blk.bb, D2BucketGenOrdBndMem cert bi b sb := fun sb hb =>
      Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdmMid, by rw [← hspEq, hSpSplit.2.1]; exact List.mem_append_left _ hb⟩
    have hMemC : ∀ c ∈ blk.cb, D2BucketGenFaceMem cert bi b c.2.2.1 ∧ D2BucketGenCutBndMem cert bi b c.2.2.2 := fun c hc =>
      ⟨Or.inr (Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdmMid, Or.inr ⟨c, by rw [← hspEq, hSpSplit.2.2.1]; exact List.mem_append_left _ hc, rfl⟩⟩), Or.inl ⟨sj, .mid st, sec.gNxt r, sec.ch r, hAdmMid, c, by rw [← hspEq, hSpSplit.2.2.1]; exact List.mem_append_left _ hc, rfl⟩⟩
    have hCons : ∀ d : Nat, (∑ u ∈ Finset.Ico (secStepLEnd sec.a sec.gNxt sec.ch r.val) lCur, sectorArcGamTerm D ctx.bndNode cert bi b sj u) + (∑ u ∈ Finset.Ico lCur (lCur + d), sectorArcGamTerm D ctx.bndNode cert bi b sj u) =
        ∑ u ∈ Finset.Ico (secStepLEnd sec.a sec.gNxt sec.ch r.val) (lCur + d), sectorArcGamTerm D ctx.bndNode cert bi b sj u :=
      fun d => Finset.sum_Ico_consecutive _ (by rw [hlEndR, hstL]; omega) (by omega)
    have hpaPos : secStepPhysAtoms sec r = (dualFaceWeight ctx.W (sec.dss r) + (∑ f ∈ geo.sssFaces, dualFaceWeight ctx.W f) + (∑ d ∈ Finset.range (1 + blockEarDelta geo.kind), dualFaceWeight ctx.W (P.outsideFace ((finRotate P.size)^[d] rim.iStart))) + (∑ w ∈ geo.pocketSites, ∑ kE ∈ shellBoundaryEdges D w, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE))) +
        (∑ kE ∈ shellBoundaryEdges D (sec.core r.castSucc), (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) := by
      unfold secStepPhysAtoms; simp [hrPos]; ring
    have hGamZOfE1 : cert.e1Flag = true → (∀ a1 a2, (∑ u ∈ Finset.Ico a1 a2, sectorArcGamTerm D ctx.bndNode cert bi b sj u) = 0) ∧ (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else 0) = 0 ∧
        (if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) = 0 := fun hE1 => by
      have hz := gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 hE1)
      exact ⟨fun _ _ => Finset.sum_eq_zero fun _ _ => by unfold sectorArcGamTerm; simp [hz.2.2.2.2.1 sj, hz.2.2.2.2.2.2.1],
        by split_ifs <;> simp [hz.2.2.2.1], by split_ifs <;> simp [hz.2.2.2.1]⟩
    cases hk : (sec.geo r).kind with
    | c2 =>
      have hchR : sec.ch r = .c2 := by rw [sec.hChDef]; unfold physStepChoice; simp [hk]
      have hBlkC2 : blk = d2BlockSpec cert bi b sj sCur sNxt (walkPrefixL sec.a sec.gNxt sec.ch r.val) glSo1 glSo2 radBlk .c2 := by dsimp only [blk, mkBlk, lCur]; rw [hchR]
      have hblk := step_blk_c2_le hOMatch sec r hk radBlk (by rwa [← hBlkC2])
      have hpa : secStepPhysAtoms sec r = dualFaceWeight ctx.W (sec.dss r) + dualFaceWeight ctx.W (P.outsideFace rim.iStart) +
          (∑ kE ∈ shellBoundaryEdges D (sec.core r.castSucc), (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) := by
        unfold secStepPhysAtoms; simp only [hrPos, ↓reduceIte]; rw [hk, (geo.c2_spec hk).2.1, (geo.c2_spec hk).2.2]; simp [blockEarDelta]; rfl
      have hBbZ : (((mkBlk radBlk .c2).bb.map bg.bndOrdSlot).map oc.bndOrdVal).sum = 0 := rfl
      constructor
      · intro hOrd; obtain ⟨del, hdel, hle⟩ := hblk; have hFC := hFanC.1 (hOrd.imp_right fun hN hT1 => (hN hT1).1 hrPos)
        refine ⟨del, hdel, ?_⟩
        rw [hpa, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC2, hBbZ, zero_add]; unfold secStepGamShift; rw [hlEndSucc, hchR]; simp only [D2StepChoice.tipFanSum, Nat.add_zero]; linarith
      · intro hT1 cd aCut cIdx hlt hcCases; subst hT1
        have hCase : cd.sCut = sec.core r.castSucc ∧ cIdx = aCut.val := by
          rcases hcCases with ⟨_, hs, hc⟩ | ⟨hc4, _⟩ | ⟨_, hc6, _⟩ | ⟨_, hc6, _⟩ <;> [exact ⟨hs, by simpa [hchR, D2StepChoice.tipFanSum] using hc⟩; cases hc4; cases hc6; cases hc6]
        obtain ⟨del, hdel, hle⟩ := hblk; obtain ⟨hcF, hFC⟩ := hFanC.2 rfl hCase.1.symm; have hGZ := hGamZOfE1 he1; rw [hGZ.2.1, hGZ.2.2, add_zero, add_zero] at hle
        have hCbZ : blk.cb = [] := by rw [hBlkC2]; rfl
        have hget : sp.cutOpts[cIdx]'hlt = fanC.cutOpts[aCut.val]'hcF := by simp only [hSpSplit.2.2.1, hCbZ, List.nil_append, hCase.2]
        refine ⟨del, hdel, ?_⟩; rw [hpa, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC2, hBbZ, zero_add, hget]; linarith
    | c4 =>
      let gT := physicalEffFan D hT hCore hBnd rim.tipA
      have hchR : sec.ch r = .c4 gT := by rw [sec.hChDef]; unfold physStepChoice; simp [hk, gT, rim]
      have hBlkC4 : blk = d2BlockSpec cert bi b sj sCur sNxt (walkPrefixL sec.a sec.gNxt sec.ch r.val) glSo1 glSo2 radBlk (.c4 gT) := by dsimp only [blk, mkBlk, lCur]; rw [hchR]
      have hblk := step_blk_c4_le hOMatch hB he1 hgMaxCore hgMaxTip sec r hk radBlk hradBlk (by rwa [← hBlkC4]) (by rwa [← hBlkC4]) (by rwa [← hBlkC4])
      constructor
      · intro hOrd; obtain ⟨del, hdel, hle⟩ := hblk.1 (hOrdC4 hk hOrd); have hFC := hFanC.1 (hOrd.imp_right fun hN hT1 => (hN hT1).1 hrPos)
        refine ⟨del, hdel, ?_⟩
        rw [hpaPos, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC4]; unfold secStepGamShift; rw [hlEndSucc, hchR]; simp only [D2StepChoice.tipFanSum]; rw [← hCons gT]; linarith
      · intro hT1 cd aCut cIdx hlt hcCases; subst hT1; have hGZ := hGamZOfE1 he1
        have hCbLen : blk.cb.length = gT := by rw [hBlkC4]; exact ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1
        rcases hcCases with ⟨_, hsC, hc⟩ | ⟨_, hsT, hc⟩ | ⟨_, hc6, _⟩ | ⟨_, hc6, _⟩
        · have hNotT : rim.tipA ≠ cd.sCut := fun hEq => Finset.disjoint_left.mp hDisjDP (hsC ▸ huDS) (hPsub (by rw [(geo.c4_spec hk).2.1, ← (rim.c4_rim hk).1, hEq]; simp)); obtain ⟨del, hdel, hle⟩ := hblk.1 (Or.inr fun _ => hNotT); obtain ⟨hcF, hFC⟩ := hFanC.2 rfl hsC.symm; rw [hGZ.1, hGZ.2.1, hGZ.2.2, add_zero, add_zero, add_zero] at hle
          have hcIdxEq : cIdx = gT + aCut.val := by simpa [hchR, D2StepChoice.tipFanSum] using hc
          have h1 : gT + aCut.val < (blk.cb ++ fanC.cutOpts).length := by rw [← hSpSplit.2.2.1, ← hcIdxEq]; exact hlt
          have hget : sp.cutOpts[cIdx]'hlt = fanC.cutOpts[aCut.val]'hcF := by
            calc sp.cutOpts[cIdx]'hlt = (blk.cb ++ fanC.cutOpts)[gT + aCut.val]'h1 := by simp only [hSpSplit.2.2.1, hcIdxEq]
              _ = fanC.cutOpts[aCut.val]'hcF := hgetR_of_len hCbLen h1 hcF
          refine ⟨del, hdel, ?_⟩; rw [hpaPos, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC4, hget]; linarith
        · have hNotC : sec.core r.castSucc ≠ cd.sCut := fun hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ huDS) (hPsub (by rw [(geo.c4_spec hk).2.1, ← (rim.c4_rim hk).1, hsT]; simp)); obtain ⟨hcT, del, hdel, hle⟩ := hblk.2 rfl hsT.symm; have hFC := hFanC.1 (Or.inr fun _ => hNotC); rw [hGZ.1, add_zero] at hFC
          have h1 : aCut.val < (blk.cb ++ fanC.cutOpts).length := by rw [← hSpSplit.2.2.1, ← hc]; exact hlt
          have h2 : aCut.val < blk.cb.length := by rw [hBlkC4]; exact hcT
          have hget : sp.cutOpts[cIdx]'hlt = (mkBlk radBlk (.c4 gT)).cb[aCut.val]'hcT := by
            calc sp.cutOpts[cIdx]'hlt = (blk.cb ++ fanC.cutOpts)[aCut.val]'h1 := by simp only [hSpSplit.2.2.1, hc]
              _ = blk.cb[aCut.val]'h2 := hgetL_of_lt h1 h2
              _ = _ := by simp only [hBlkC4]; rfl
          refine ⟨del, hdel, ?_⟩; rw [hpaPos, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC4, hget]; linarith
        · cases hc6
        · cases hc6
    | c6 diag =>
      let gA := physicalEffFan D hT hCore hBnd rim.tipA; let gB := physicalEffFan D hT hCore hBnd rim.tipB
      have hchR : sec.ch r = .c6 diag gA gB := by rw [sec.hChDef]; unfold physStepChoice; simp [hk, gA, gB, rim]
      have hBlkC6 : blk = d2BlockSpec cert bi b sj sCur sNxt (walkPrefixL sec.a sec.gNxt sec.ch r.val) glSo1 glSo2 radBlk (.c6 diag gA gB) := by dsimp only [blk, mkBlk, lCur]; rw [hchR]
      have hblk := step_blk_c6_le hOMatch hB he1 hgMaxCore hgMaxTip sec r diag hk radBlk hradBlk (by rwa [← hBlkC6]) (by rwa [← hBlkC6]) (by rwa [← hBlkC6])
      constructor
      · intro hOrd; obtain ⟨del, hdel, hle⟩ := hblk.1 (hOrdC6 hk hOrd); have hFC := hFanC.1 (hOrd.imp_right fun hN hT1 => (hN hT1).1 hrPos)
        refine ⟨del, hdel, ?_⟩
        rw [hpaPos, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC6]; unfold secStepGamShift; rw [hlEndSucc, hchR]; simp only [D2StepChoice.tipFanSum]; rw [← hCons (gA + gB)]; linarith
      · intro hT1 cd aCut cIdx hlt hcCases; subst hT1; have hGZ := hGamZOfE1 he1
        have hCbLen : blk.cb.length = gA + gB := by
          rw [hBlkC6]; dsimp only [mkBlk, d2BlockSpec]; rw [List.length_append, ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1, ((buildD2SooFan_spec _ _ _ _ _ _ _ _ _ _ _).2.2 he1).1]
        rcases hcCases with ⟨_, hsC, hc⟩ | ⟨hc4, _⟩ | ⟨_, _, hsA, hc⟩ | ⟨_, _, hsB, hc⟩
        · have hNotAB : rim.tipA ≠ cd.sCut ∧ rim.tipB ≠ cd.sCut := ⟨fun hEq => Finset.disjoint_left.mp hDisjDP (hsC ▸ huDS) (hPsub (by rw [(rim.c6_rim diag hk).2.2.2.1, hEq]; simp)), fun hEq => Finset.disjoint_left.mp hDisjDP (hsC ▸ huDS) (hPsub (by rw [(rim.c6_rim diag hk).2.2.2.1, hEq]; simp))⟩; obtain ⟨del, hdel, hle⟩ := hblk.1 (Or.inr fun _ => hNotAB); obtain ⟨hcF, hFC⟩ := hFanC.2 rfl hsC.symm
          rw [hGZ.1, hGZ.2.1, hGZ.2.2, add_zero, add_zero, add_zero] at hle
          have hcIdxEq : cIdx = (gA + gB) + aCut.val := by simpa [hchR, D2StepChoice.tipFanSum] using hc
          have h1 : (gA + gB) + aCut.val < (blk.cb ++ fanC.cutOpts).length := by rw [← hSpSplit.2.2.1, ← hcIdxEq]; exact hlt
          have hget : sp.cutOpts[cIdx]'hlt = fanC.cutOpts[aCut.val]'hcF := by
            calc sp.cutOpts[cIdx]'hlt = (blk.cb ++ fanC.cutOpts)[(gA + gB) + aCut.val]'h1 := by simp only [hSpSplit.2.2.1, hcIdxEq]
              _ = fanC.cutOpts[aCut.val]'hcF := hgetR_of_len hCbLen h1 hcF
          refine ⟨del, hdel, ?_⟩; rw [hpaPos, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC6, hget]; linarith
        · cases hc4
        · have hNotC : sec.core r.castSucc ≠ cd.sCut := fun hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ huDS) (hPsub (by rw [(rim.c6_rim diag hk).2.2.2.1, hsA]; simp)); obtain ⟨hcA, del, hdel, hle⟩ := (hblk.2 rfl).1 hsA.symm; have hFC := hFanC.1 (Or.inr fun _ => hNotC); rw [hGZ.1, add_zero] at hFC
          have h1 : aCut.val < (blk.cb ++ fanC.cutOpts).length := by rw [← hSpSplit.2.2.1, ← hc]; exact hlt
          have h2 : aCut.val < blk.cb.length := by rw [hBlkC6]; exact hcA
          have hget : sp.cutOpts[cIdx]'hlt = (mkBlk radBlk (.c6 diag gA gB)).cb[aCut.val]'hcA := by
            calc sp.cutOpts[cIdx]'hlt = (blk.cb ++ fanC.cutOpts)[aCut.val]'h1 := by simp only [hSpSplit.2.2.1, hc]
              _ = blk.cb[aCut.val]'h2 := hgetL_of_lt h1 h2
              _ = _ := by simp only [hBlkC6]; rfl
          refine ⟨del, hdel, ?_⟩; rw [hpaPos, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC6, hget]; linarith
        · have hNotC : sec.core r.castSucc ≠ cd.sCut := fun hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ huDS) (hPsub (by rw [(rim.c6_rim diag hk).2.2.2.1, hsB]; simp)); obtain ⟨hcB, del, hdel, hle⟩ := (hblk.2 rfl).2 hsB.symm; have hFC := hFanC.1 (Or.inr fun _ => hNotC); rw [hGZ.1, add_zero] at hFC; have hc' : cIdx = gA + aCut.val := hc
          have h1 : gA + aCut.val < (blk.cb ++ fanC.cutOpts).length := by rw [← hSpSplit.2.2.1, ← hc']; exact hlt
          have h2 : gA + aCut.val < blk.cb.length := by rw [hBlkC6]; exact hcB
          have hget : sp.cutOpts[cIdx]'hlt = (mkBlk radBlk (.c6 diag gA gB)).cb[gA + aCut.val]'hcB := by
            calc sp.cutOpts[cIdx]'hlt = (blk.cb ++ fanC.cutOpts)[gA + aCut.val]'h1 := by simp only [hSpSplit.2.2.1, hc']
              _ = blk.cb[gA + aCut.val]'h2 := hgetL_of_lt h1 h2
              _ = _ := by simp only [hBlkC6]; rfl
          refine ⟨del, hdel, ?_⟩; rw [hpaPos, hFacesSum, hBndsSum, hSpSplit.2.2.2, hBlkC6, hget]; linarith

/-! ### Section 4d: `Eq. (7)-(8)` Total `gam` Slack Nonnegativity -/

private theorem foldl_rat_add {α : Type*} (f : α → ℚ) : ∀ (xs : List α) (a : ℚ), xs.foldl (fun acc x => acc + f x) a = a + (xs.map f).sum
  | [], a => by simp
  | x :: xs, a => by simp [List.foldl_cons, foldl_rat_add f xs, add_assoc]

private theorem foldl_rat_ite {α : Type*} (p : α → Bool) (f : α → ℚ) : ∀ (xs : List α) (a : ℚ), xs.foldl (fun acc x => if p x then acc + f x else acc) a = a + (xs.map fun x => if p x then f x else 0).sum
  | [], a => by simp
  | x :: xs, a => by cases hx : p x <;> simp [List.foldl_cons, hx, foldl_rat_ite p f xs, add_assoc]

private theorem foldl_rat2_add {α : Type*} (f1 f2 : α → ℚ) : ∀ (xs : List α) (a1 a2 : ℚ), xs.foldl (fun acc x => (acc.1 + f1 x, acc.2 + f2 x)) (a1, a2) = (a1 + (xs.map f1).sum, a2 + (xs.map f2).sum)
  | [], a1, a2 => by simp
  | x :: xs, a1, a2 => by simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_rat2_add f1 f2 xs, add_assoc]

private theorem foldl_rat3_add {α : Type*} (f1 f2 f3 : α → ℚ) : ∀ (xs : List α) (a1 a2 a3 : ℚ), xs.foldl (fun acc x => (acc.1 + f1 x, acc.2.1 + f2 x, acc.2.2 + f3 x)) (a1, a2, a3) = (a1 + (xs.map f1).sum, a2 + (xs.map f2).sum, a3 + (xs.map f3).sum)
  | [], a1, a2, a3 => by simp
  | x :: xs, a1, a2, a3 => by simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_rat3_add f1 f2 f3 xs, add_assoc]

private theorem list_sum_map_mul_right {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map f).sum * c = (xs.map fun x => f x * c).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [add_mul, ih]

private theorem list_sum_map_add {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun x => f x + g x).sum := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

private theorem list_sum_map_sub {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map f).sum - (xs.map g).sum = (xs.map fun x => f x - g x).sum := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

private theorem finset_sum_list_map {ι α : Type*} (s : Finset ι) (xs : List α) (f : ι → α → ℝ) :
    (∑ i ∈ s, (xs.map (f i)).sum) = (xs.map fun x => ∑ i ∈ s, f i x).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [Finset.sum_add_distrib, ih]

private theorem rat_list_map_sum_cast {α : Type*} (xs : List α) (f : α → ℚ) :
    (((xs.map f).sum : ℚ) : ℝ) = (xs.map fun x => ((f x : ℚ) : ℝ)).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]

private theorem list_map_sum_eq_fin_sum {α : Type*} (xs : List α) (n : Nat) (hn : xs.length = n) (f : α → ℝ) :
    (xs.map f).sum = ∑ r : Fin n, f (xs[r.val]'(hn.symm ▸ r.isLt)) := by
  subst hn
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

private theorem gam_foldl_eqs (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) :
    let xs := activeGamEntries cert bi
    (∀ isY, gamSddShiftsQ cert bi isY = ((xs.map fun g => (-1 / (if isY then (g.wc100 : ℚ) / 100 else (g.wb100 : ℚ) / 100)) * gamFracQ cert g).sum, (xs.map fun g => (2 / (if isY then (g.wc100 : ℚ) / 100 else (g.wb100 : ℚ) / 100)) * gamFracQ cert g).sum, (xs.map fun g => (2 / (if isY then (g.wc100 : ℚ) / 100 else (g.wb100 : ℚ) / 100)) * gamFracQ cert g).sum)) ∧
    (∀ isY gP a_i, gamSoPortShiftsQ cert bi isY gP a_i = ((xs.map fun g =>
          let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then (4 / w) * gamFracQ cert g else 0).sum,
       (xs.map fun g =>
          let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if uH < gP && a_i == uH then (4 / w) * gamFracQ cert g else 0).sum)) ∧
    (∀ isY, gamSoZeroPortShiftQ cert bi isY = (xs.map fun g => (4 / (if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100)) * gamFracQ cert g).sum) ∧
    (∀ sj, gamSectorLShiftQ cert bi sj = (xs.map fun g => if (if sj then g.side == 1 else g.side == 0) then (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else 0).sum) ∧
    (∀ isY a_i, gamPortArcLShiftQ cert bi isY a_i = (xs.map fun g =>
        let inArc : Bool := if !isY then (if g.side == 0 then decide (g.uX ≤ a_i) else decide (a_i < g.uX))
          else (if g.side == 0 then decide (a_i < g.uY) else decide (g.uY ≤ a_i))
        if inArc then (-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g else 0).sum) ∧
    (gamFirstSectorRadShiftQ cert bi = (xs.map fun g => (-4 * M0Q * (gamEq8CoeffsQ cert g).2.2) * gamFracQ cert g).sum) ∧
    (∀ isY gP a_i, gamPortRadShiftsQ cert bi b isY gP a_i = ((xs.map fun g =>
          let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g; let uH := if isY then g.uY else g.uX
          (if uH < gP && a_i == uH then -t else 0) +
          (if b.gX == 0 && b.L0 == 0 && isY && a_i == 0 then -t else 0) +
          (if b.gY == 0 && b.L1 == 0 && !isY && a_i == 0 then -t else 0)).sum,
       (xs.map fun g =>
          let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g; let uH := if isY then g.uY else g.uX
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then t else 0).sum)) ∧
    (gamBaseConstQ cert bi = (xs.map fun g => (8 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).2.2 - 4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).2.1) *
        gamFracQ cert g).sum) := by
  refine ⟨fun isY => ?_, fun isY gP a_i => ?_, fun isY => ?_, fun sj => ?_, fun isY a_i => ?_, ?_, fun isY gP a_i => ?_, ?_⟩
  · unfold gamSddShiftsQ; simpa using foldl_rat3_add _ _ _ (activeGamEntries cert bi) 0 0 0
  · unfold gamSoPortShiftsQ
    have hstep : ∀ (acc : ℚ × ℚ) (g : D2GamEntry), (let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
         let d := (4 / w) * gamFracQ cert g
         if uH < gP && a_i == uH then (acc.1, acc.2 + d)
         else if uH == gP && a_i + 1 == gP then (acc.1 + d, acc.2) else acc) =
        (acc.1 + (let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then (4 / w) * gamFracQ cert g else 0),
         acc.2 + (let uH := if isY then g.uY else g.uX; let w : ℚ := if isY then (g.wd100 : ℚ) / 100 else (g.wa100 : ℚ) / 100
          if uH < gP && a_i == uH then (4 / w) * gamFracQ cert g else 0)) := fun acc g => by
      dsimp only
      by_cases h1 : ((if isY then g.uY else g.uX) < gP && (a_i == if isY then g.uY else g.uX)) = true
      · simp [h1]
      · by_cases h2 : ((if isY then g.uY else g.uX) == gP && (a_i + 1 == gP)) = true <;> simp [h1, h2]
    simpa only [hstep, zero_add] using foldl_rat2_add _ _ (activeGamEntries cert bi) 0 0
  · unfold gamSoZeroPortShiftQ; simpa using foldl_rat_add _ (activeGamEntries cert bi) 0
  · unfold gamSectorLShiftQ; simpa only [zero_add] using foldl_rat_ite _ _ (activeGamEntries cert bi) 0
  · unfold gamPortArcLShiftQ; simpa only [zero_add] using foldl_rat_ite _ _ (activeGamEntries cert bi) 0
  · unfold gamFirstSectorRadShiftQ; simpa using foldl_rat_add _ (activeGamEntries cert bi) 0
  · unfold gamPortRadShiftsQ
    have hstep : ∀ (acc : ℚ × ℚ) (g : D2GamEntry), (let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
         let uH := if isY then g.uY else g.uX
         let acc1 := if uH < gP && a_i == uH then (acc.1 - t, acc.2)
           else if uH == gP && a_i + 1 == gP then (acc.1, acc.2 + t) else acc
         let acc2 := if b.gX == 0 && b.L0 == 0 && isY && a_i == 0 then (acc1.1 - t, acc1.2) else acc1
         if b.gY == 0 && b.L1 == 0 && !isY && a_i == 0 then (acc2.1 - t, acc2.2) else acc2) =
        (acc.1 + (let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
          let uH := if isY then g.uY else g.uX
          (if uH < gP && a_i == uH then -t else 0) +
          (if b.gX == 0 && b.L0 == 0 && isY && a_i == 0 then -t else 0) +
          (if b.gY == 0 && b.L1 == 0 && !isY && a_i == 0 then -t else 0)),
         acc.2 + (let t := 4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g
          let uH := if isY then g.uY else g.uX
          if !(uH < gP && a_i == uH) && (uH == gP && a_i + 1 == gP) then t else 0)) := fun acc g => by
      dsimp only
      by_cases h1 : ((if isY then g.uY else g.uX) < gP && (a_i == if isY then g.uY else g.uX)) = true <;>
      by_cases h2 : ((if isY then g.uY else g.uX) == gP && (a_i + 1 == gP)) = true <;>
      by_cases h3 : (b.gX == 0 && b.L0 == 0 && isY && a_i == 0) = true <;>
      by_cases h4 : (b.gY == 0 && b.L1 == 0 && !isY && a_i == 0) = true <;>
      simp only [h1, h2, h3, h4, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> exact Prod.ext (by ring) (by ring)
    simpa only [hstep, zero_add] using foldl_rat2_add _ _ (activeGamEntries cert bi) 0 0
  · unfold gamBaseConstQ; simpa using foldl_rat_add _ (activeGamEntries cert bi) 0

private theorem port_so_sum_single (gP u : Nat) (hu : u ≤ gP) (c : ℝ) (f : Nat → ℝ) : (∑ a ∈ Finset.range gP, ((if !(u < gP && a == u) && (u == gP && a + 1 == gP) then c else 0) * f (a + 1) + (if u < gP && a == u then c else 0) * f a)) +
    (if gP = 0 then c * f 0 else 0) = c * f u := by
  by_cases hg0 : gP = 0
  · have hu0 : u = 0 := by omega
    simp [hg0, hu0]
  · simp only [hg0, ↓reduceIte, add_zero]
    by_cases hlt : u < gP
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlt)]
      rw [Finset.sum_eq_zero (fun a ha => by
        have hne : a ≠ u := (Finset.mem_erase.mp ha).1
        simp [hlt, hne, Nat.ne_of_lt hlt])]
      simp [hlt]
    · have heq : u = gP := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show gP - 1 < gP by omega))]
      rw [Finset.sum_eq_zero (fun a ha => by
        have hne : a ≠ gP - 1 := (Finset.mem_erase.mp ha).1; have haLt : a < gP := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
        simp [heq, show a + 1 ≠ gP by omega])]
      simp [heq, show gP - 1 + 1 = gP by omega]

private theorem port_rad_sum_single (gP L gOther u : Nat) (hu : u ≤ gP) (hPos : gP = 0 → L = 0 → 0 < gOther) (c : ℝ) (f : Nat → ℝ) (fO : Nat → ℝ) (hEnd : gP = 0 → L = 0 → fO 0 = f 0) : (∑ a ∈ Finset.range gP, ((if u < gP && a == u then -c else 0) * f a - (if !(u < gP && a == u) && (u == gP && a + 1 == gP) then c else 0) * f (a + 1))) +
    (∑ a ∈ Finset.range gOther, (if gP == 0 && L == 0 && a == 0 then -c else 0) * fO a) +
    (∑ a ∈ Finset.range L, if a = 0 ∧ gP = 0 then -c * f 0 else 0) = -c * f u := by
  by_cases hg0 : gP = 0
  · have hu0 : u = 0 := by omega
    simp only [hg0, hu0, Finset.range_zero, Finset.sum_empty, zero_add]
    by_cases hL0 : L = 0
    · simp only [hL0, Finset.range_zero, Finset.sum_empty, add_zero]; rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (hPos hg0 hL0))]; rw [Finset.sum_eq_zero (fun a ha => by simp [(Finset.mem_erase.mp ha).1])]
      simp [hEnd hg0 hL0]
    · have hO : (∑ a ∈ Finset.range gOther, (if (0 == 0) && (L == 0) && (a == 0) then -c else 0) * fO a) = 0 := Finset.sum_eq_zero fun _ _ => by simp [beq_false_of_ne hL0]
      rw [hO, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.pos_of_ne_zero hL0))]; rw [Finset.sum_eq_zero (fun a ha => by simp [(Finset.mem_erase.mp ha).1])]
      simp
  · have h2 : (∑ a ∈ Finset.range gOther, (if gP == 0 && L == 0 && a == 0 then -c else 0) * fO a) = 0 := Finset.sum_eq_zero fun _ _ => by simp [beq_false_of_ne hg0]
    have h3 : (∑ a ∈ Finset.range L, if a = 0 ∧ gP = 0 then -c * f 0 else 0) = 0 := Finset.sum_eq_zero fun _ _ => by simp [hg0]
    rw [h2, h3, add_zero, add_zero]
    by_cases hlt : u < gP
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlt)]
      rw [Finset.sum_eq_zero (fun a ha => by
        have hne : a ≠ u := (Finset.mem_erase.mp ha).1
        simp [hlt, hne, Nat.ne_of_lt hlt])]
      simp [hlt]
    · have heq : u = gP := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show gP - 1 < gP by omega))]
      rw [Finset.sum_eq_zero (fun a ha => by
        have hne : a ≠ gP - 1 := (Finset.mem_erase.mp ha).1; have haLt : a < gP := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
        simp [heq, show a + 1 ≠ gP by omega])]
      simp [heq, show gP - 1 + 1 = gP by omega]

private theorem d2_total_gam_slack_nonneg (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) (hCert : checkD2Bundle cert = true) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket) (e0 e1 : D2EndState)
    (ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1) :
    let b := (cert.bucketDPs[bi]'hbi).bucket
    0 ≤ sddGamShift D bridge cert bi + fanGamShift D ctx.bndNode cert bi b bridge.pX 0 b.gX 0 (some false) false + fanGamShift D ctx.bndNode cert bi b bridge.pY (b.gX + b.L0) b.gY 0 (some true) false + (if b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else 0) +
      (if b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) +
      (∑ u ∈ Finset.range b.L0, sectorArcGamTerm D ctx.bndNode cert bi b false u) +
      (∑ u ∈ Finset.range b.L1, sectorArcGamTerm D ctx.bndNode cert bi b true u) +
      ((gamBaseConstQ cert bi : ℚ) : ℝ) := by
  intro b
  cases e1Flag with
  | true =>
    have hempty := hGen.gam_empty_of_e1 he1; have hz := gam_shifts_zero_of_empty cert bi b hempty
    have hsdd : sddGamShift D bridge cert bi = 0 := by unfold sddGamShift; rw [hz.2.1 false, hz.2.1 true]; simp
    have hfX := fanGamShift_zero_of_empty D ctx.bndNode cert bi b bridge.pX 0 b.gX 0 (some false) false hempty rfl; have hfY := fanGamShift_zero_of_empty D ctx.bndNode cert bi b bridge.pY (b.gX + b.L0) b.gY 0 (some true) false hempty rfl
    have hs0 : (∑ u ∈ Finset.range b.L0, sectorArcGamTerm D ctx.bndNode cert bi b false u) = 0 := Finset.sum_eq_zero fun _ _ => by unfold sectorArcGamTerm; simp [hz.2.2.2.2.1 false, hz.2.2.2.2.2.2.1]
    have hs1 : (∑ u ∈ Finset.range b.L1, sectorArcGamTerm D ctx.bndNode cert bi b true u) = 0 := Finset.sum_eq_zero fun _ _ => by unfold sectorArcGamTerm; simp [hz.2.2.2.2.1 true, hz.2.2.2.2.2.2.1]
    rw [hsdd, hfX, hfY, hs0, hs1, hz.2.2.2.1 false, hz.2.2.2.1 true, hz.2.2.2.2.2.2.2.2]; simp
  | false =>
    have hClean : ctx.bndNode = fun u => ownerStep D u (supIdx (extractCentralPatchData D hT hCore) ((finRotate (extractCentralPatchData D hT hCore).size).symm
          (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart)) :=
      funext (ctx.hBndClean rfl)
    have hBndAdd : ∀ u t : Nat, ownerStep D t (ctx.bndNode u) = ctx.bndNode (u + t) := fun u t => by rw [hClean]; dsimp only; rw [ownerStep_add, Nat.add_comm]
    have hBndPerB : ∀ u : Nat, ctx.bndNode (u + D.B) = ctx.bndNode u := fun u => by simpa using ctx.hBndPer u
    have hBTot : b.gX + b.L0 + b.gY + b.L1 = D.B := by
      have h := (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.outer_sum_eq_B0; have hb1 : b.gX = _ := congrArg D2Bucket.gX hbkt; have hb2 : b.gY = _ := congrArg D2Bucket.gY hbkt; have hb3 : b.L0 = _ := congrArg D2Bucket.L0 hbkt; have hb4 : b.L1 = _ := congrArg D2Bucket.L1 hbkt; dsimp only [PhysicalD2SectorLayout.toBucket] at hb1 hb2 hb3 hb4
      change _ = D.B - (if false = true then 1 else 0) at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at h; omega
    unfold checkD2Bundle at hCert; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCert; have hAllEq8 := List.all_eq_true.mp hCert.2.1.1.1; have hAllGam := List.all_eq_true.mp hCert.2.1.1.2; let xs := activeGamEntries cert bi
    let perEntry (g : D2GamEntry) : ℝ :=
      let gam : ℝ := ((gamFracQ cert g : ℚ) : ℝ); let wa : ℝ := (g.wa100 : ℝ) / 100; let wb : ℝ := (g.wb100 : ℝ) / 100; let wc : ℝ := (g.wc100 : ℝ) / 100; let wd : ℝ := (g.wd100 : ℝ) / 100; let Ak : ℝ := ((gamEq8CoeffsQ cert g).1 : ℝ); let B0k : ℝ := ((gamEq8CoeffsQ cert g).2.1 : ℝ); let ck : ℝ := ((gamEq8CoeffsQ cert g).2.2 : ℝ); let qX := D.boundary.owner (ctx.bndNode g.uX)
      let qY := D.boundary.owner (ctx.bndNode (b.gX + b.L0 + g.uY))
      (-1 / wb * gam) * normSq D bridge.d0 bridge.d1 + (2 / wb * gam) * normSq D bridge.d1 bridge.pX +
      (2 / wb * gam) * normSq D bridge.pX bridge.d0 + (-1 / wc * gam) * normSq D bridge.d1 bridge.d0 +
      (2 / wc * gam) * normSq D bridge.d0 bridge.pY + (2 / wc * gam) * normSq D bridge.pY bridge.d1 +
      (4 / wa * gam) * normSq D bridge.pX qX + (4 / wd * gam) * normSq D qY bridge.pY +
      (-4 * M0 ^ 2 * Ak * gam) * (if g.side == 0 then (∑ a ∈ Finset.Ico g.uX b.gX, scaledPolarGap D (ctx.bndNode a)) + (∑ u ∈ Finset.range b.L0, scaledPolarGap D (ctx.bndNode (b.gX + u))) + (∑ a ∈ Finset.range g.uY, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a)))
         else (∑ a ∈ Finset.Ico g.uY b.gY, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a))) + (∑ u ∈ Finset.range b.L1, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + b.gY + u))) + (∑ a ∈ Finset.range g.uX, scaledPolarGap D (ctx.bndNode a))) +
      (-4 * M0 * ck * gam) * (scaledNormRadius D qX + scaledNormRadius D qY) +
      (8 * M0 ^ 2 * ck - 4 * M0 ^ 2 * B0k) * gam
    have hGamInfo : ∀ g ∈ xs, (0 : Int) ≤ g.gInt ∧ 0 < g.wa100 ∧ 0 < g.wb100 ∧ 0 < g.wc100 ∧ 0 < g.wd100 ∧ g.wa100 + g.wb100 + g.wc100 + g.wd100 = 100 ∧ g.uX ≤ b.gX ∧ g.uY ≤ b.gY ∧ ((g.side = 0 ∧ g.k = b.gX - g.uX + b.L0 + g.uY ∧ b.gX - g.uX + b.L0 + g.uY ≤ g.uX + b.L1 + (b.gY - g.uY)) ∨ (g.side = 1 ∧ g.k = g.uX + b.L1 + (b.gY - g.uY) ∧ g.uX + b.L1 + (b.gY - g.uY) ≤ b.gX - g.uX + b.L0 + g.uY)) ∧
        ∃ row ∈ cert.eq8Rows.toList, lookupEq8Row cert g.k = some row ∧ row.k = g.k := by
      intro g hg; have hfg := List.mem_filter.mp hg; have hbiEq : g.bktIdx = bi := beq_iff_eq.mp hfg.2; have hgChk := hAllGam g hfg.1; unfold checkD2GamEntry at hgChk; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hgChk
      have hBktGet : (cert.bucketDPs.map (fun x => x.bucket)).getD g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩ = b := by simp [Array.getD, hbiEq, hbi, b]
      rw [hBktGet] at hgChk
      rcases hgChk with ⟨⟨⟨⟨⟨⟨⟨_, hgInt⟩, hwa⟩, hwb⟩, hwc⟩, hwd⟩, hsum100⟩, ⟨⟨⟨huXLe, huYLe⟩, hSide⟩, row0, hrow0M, hrow0K⟩⟩
      have hFS : (lookupEq8Row cert g.k).isSome = true := by unfold lookupEq8Row; rw [List.find?_isSome]; exact ⟨row0, hrow0M, by simp [hrow0K]⟩
      obtain ⟨row, hRowEq⟩ := Option.isSome_iff_exists.mp hFS; exact ⟨hgInt, hwa, hwb, hwc, hwd, hsum100, huXLe, huYLe, hSide.imp (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩), row, List.mem_of_find?_eq_some hRowEq, hRowEq, beq_iff_eq.mp (List.find?_some (p := fun r : D2Eq8Row => r.k == g.k) (by unfold lookupEq8Row at hRowEq; exact hRowEq))⟩
    have hPerNN : ∀ g ∈ xs, 0 ≤ perEntry g := by
      intro g hg; obtain ⟨hgInt, hwa, hwb, hwc, hwd, hsum100, huXLe, huYLe, hSide, row, hRowMem, hRowEq, hRowK⟩ := hGamInfo g hg
      have hRowChk : checkD2Eq8Row D.B cert.eqDen row = true := by
        have h := hAllEq8 row hRowMem; rwa [hB, he1, show (if false = true then 1 else 0) = 0 from rfl, Nat.sub_zero] at h
      have hRowBnd := hOMatch.eq8_bounds row hRowMem; rw [hB, he1, show (if false = true then 1 else 0) = 0 from rfl, Nat.sub_zero, hRowK] at hRowBnd
      have hgamNN : (0 : ℝ) ≤ ((gamFracQ cert g : ℚ) : ℝ) := by
        unfold gamFracQ; push_cast; exact div_nonneg (by exact_mod_cast hgInt) (by exact_mod_cast hGen.den_pos.le)
      have hCoeff : gamEq8CoeffsQ cert g =
          ((row.aNum : ℚ) / (cert.eqDen : ℚ), (row.b0Num : ℚ) / (cert.eqDen : ℚ), (row.cNum : ℚ) / (cert.eqDen : ℚ)) := by
        unfold gamEq8CoeffsQ; rw [hRowEq]
      have hkLe : g.k ≤ D.B := by rcases hSide with ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;> omega
      have hIcoImg : ∀ (u n : Nat) (F : Nat → ℝ), u ≤ n →
          (∑ t ∈ Finset.range (n - u), F (u + t)) = ∑ a ∈ Finset.Ico u n, F a := fun u n F hun => by
        rw [show Finset.Ico u n = (Finset.range (n - u)).image (fun t => u + t) by
          ext z; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨z - u, by omega, by omega⟩, fun ⟨t, ht, hEq⟩ => by omega⟩,
          Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hNS : normSq D bridge.d1 bridge.pX = normSq D bridge.pX bridge.d1 ∧ normSq D bridge.d1 bridge.d0 = normSq D bridge.d0 bridge.d1 ∧ normSq D bridge.d0 bridge.pY = normSq D bridge.pY bridge.d0 ∧ normSq D bridge.pX (D.boundary.owner (ctx.bndNode g.uX)) = normSq D (D.boundary.owner (ctx.bndNode g.uX)) bridge.pX ∧ normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0 + g.uY))) bridge.pY =
            normSq D bridge.pY (D.boundary.owner (ctx.bndNode (b.gX + b.L0 + g.uY))) :=
        ⟨normSq_symm .., normSq_symm .., normSq_symm .., normSq_symm .., normSq_symm ..⟩
      rcases hSide with ⟨hs0, hk0, _⟩ | ⟨hs1, hk1, _⟩
      · have hCut := d2_physical_eq78_cut_nonneg D hT bridge hRowChk (ctx.bndNode g.uX)
          (kSteps := g.k) hkLe false hwa hwb hwc hwd hsum100 hgamNN (hRowK ▸ hRowBnd.1) (hRowK ▸ hRowBnd.2)
        have hkEnd : ownerStep D g.k (ctx.bndNode g.uX) = ctx.bndNode (b.gX + b.L0 + g.uY) := by rw [hBndAdd, show g.uX + g.k = b.gX + b.L0 + g.uY by omega]
        have hArcEq : (∑ t : Fin g.k, scaledPolarGap D (ownerStep D t.val (ctx.bndNode g.uX))) = (∑ a ∈ Finset.Ico g.uX b.gX, scaledPolarGap D (ctx.bndNode a)) + (∑ u ∈ Finset.range b.L0, scaledPolarGap D (ctx.bndNode (b.gX + u))) +
            (∑ a ∈ Finset.range g.uY, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a))) := by
          rw [Fin.sum_univ_eq_sum_range (fun t => scaledPolarGap D (ownerStep D t (ctx.bndNode g.uX)))]
          simp_rw [hBndAdd]; rw [hk0, Finset.sum_range_add, Finset.sum_range_add, hIcoImg g.uX b.gX (fun a => scaledPolarGap D (ctx.bndNode a)) huXLe]
          congr 1; congr 1
          · exact Finset.sum_congr rfl fun u _ => by congr 2; omega
          · exact Finset.sum_congr rfl fun u _ => by congr 2; omega
        dsimp only [perEntry] at hCut ⊢; rw [hkEnd, hArcEq] at hCut; simp only [Bool.false_eq_true, ↓reduceIte] at hCut; simp only [hs0, beq_self_eq_true, ↓reduceIte, hCoeff, Rat.cast_div, Rat.cast_intCast]; rw [hNS.1, hNS.2.1, hNS.2.2.1, hNS.2.2.2.1, hNS.2.2.2.2]; unfold normSq; exact le_of_le_of_eq hCut (by ring)
      · have hCut := d2_physical_eq78_cut_nonneg D hT bridge hRowChk
          (ctx.bndNode (b.gX + b.L0 + g.uY)) (kSteps := g.k) hkLe true hwa hwb hwc hwd hsum100
          hgamNN (hRowK ▸ hRowBnd.1) (hRowK ▸ hRowBnd.2)
        have hkEnd : ownerStep D g.k (ctx.bndNode (b.gX + b.L0 + g.uY)) = ctx.bndNode g.uX := by rw [hBndAdd, show b.gX + b.L0 + g.uY + g.k = g.uX + D.B by omega, hBndPerB]
        have hArcEq : (∑ t : Fin g.k, scaledPolarGap D (ownerStep D t.val (ctx.bndNode (b.gX + b.L0 + g.uY)))) = (∑ a ∈ Finset.Ico g.uY b.gY, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a))) + (∑ u ∈ Finset.range b.L1, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + b.gY + u))) +
            (∑ a ∈ Finset.range g.uX, scaledPolarGap D (ctx.bndNode a)) := by
          rw [Fin.sum_univ_eq_sum_range (fun t => scaledPolarGap D (ownerStep D t (ctx.bndNode (b.gX + b.L0 + g.uY))))]
          simp_rw [hBndAdd]; rw [show g.k = (b.gY - g.uY) + b.L1 + g.uX by omega, Finset.sum_range_add, Finset.sum_range_add, ← hIcoImg g.uY b.gY (fun a => scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a))) huYLe]
          congr 1; congr 1
          · exact Finset.sum_congr rfl fun t _ => by congr 2; omega
          · exact Finset.sum_congr rfl fun u _ => by congr 2; omega
          · exact Finset.sum_congr rfl fun u _ => by rw [show b.gX + b.L0 + g.uY + (b.gY - g.uY + b.L1 + u) = u + D.B by omega, hBndPerB]
        dsimp only [perEntry] at hCut ⊢; rw [hkEnd, hArcEq] at hCut; simp only [↓reduceIte] at hCut; simp only [hs1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hCoeff, Rat.cast_div, Rat.cast_intCast]; rw [hNS.1, hNS.2.1, hNS.2.2.1, hNS.2.2.2.1, hNS.2.2.2.2]; unfold normSq; exact le_of_le_of_eq hCut (by ring)
    have hEqSum : sddGamShift D bridge cert bi + fanGamShift D ctx.bndNode cert bi b bridge.pX 0 b.gX 0 (some false) false + fanGamShift D ctx.bndNode cert bi b bridge.pY (b.gX + b.L0) b.gY 0 (some true) false + (if b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else 0) +
        (if b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) +
        (∑ u ∈ Finset.range b.L0, sectorArcGamTerm D ctx.bndNode cert bi b false u) +
        (∑ u ∈ Finset.range b.L1, sectorArcGamTerm D ctx.bndNode cert bi b true u) +
        ((gamBaseConstQ cert bi : ℚ) : ℝ) = (xs.map perEntry).sum := by
      have hf := gam_foldl_eqs cert bi b; unfold sddGamShift fanGamShift sectorArcGamTerm; simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2, rat_list_map_sum_cast, list_sum_map_mul_right]
      have hIte : ∀ (L : List D2GamEntry) (P : Prop) [Decidable P] (f : D2GamEntry → ℝ), (if P then (L.map f).sum else 0) = (L.map fun g => if P then f g else 0).sum := fun L P _ f => by split_ifs <;> simp
      simp only [Bool.false_eq_true, ↓reduceIte, hIte, list_sum_map_add, list_sum_map_sub, finset_sum_list_map]
      congr 1; refine List.map_congr_left fun g hg => ?_
      obtain ⟨_, _, _, _, _, _, huXLe, huYLe, hSide, row, hRowM, _, hRowK⟩ := hGamInfo g hg; have hR0 := hAllEq8 row hRowM; unfold checkD2Eq8Row at hR0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hR0
      have hk1P : 1 ≤ g.k := by have := hR0.1.1.1.1.1.2; omega
      have hk0P : 1 ≤ b.gX - g.uX + b.L0 + g.uY := by rcases hSide with ⟨_, h1, _⟩ | ⟨_, h1, h2⟩ <;> omega
      have hk1P' : 1 ≤ g.uX + b.L1 + (b.gY - g.uY) := by rcases hSide with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ <;> omega
      let cX : ℝ := 4 / ((g.wa100 : ℝ) / 100) * ((gamFracQ cert g : ℚ) : ℝ); let cY : ℝ := 4 / ((g.wd100 : ℝ) / 100) * ((gamFracQ cert g : ℚ) : ℝ); let cR : ℝ := 4 * M0 * ((gamEq8CoeffsQ cert g).2.2 : ℝ) * ((gamFracQ cert g : ℚ) : ℝ); let cA : ℝ := -4 * M0 ^ 2 * ((gamEq8CoeffsQ cert g).1 : ℝ) * ((gamFracQ cert g : ℚ) : ℝ)
      have hcX : (((4 / ((g.wa100 : ℚ) / 100)) * gamFracQ cert g : ℚ) : ℝ) = cX := by dsimp [cX]; push_cast; rfl
      have hcY : (((4 / ((g.wd100 : ℚ) / 100)) * gamFracQ cert g : ℚ) : ℝ) = cY := by dsimp [cY]; push_cast; rfl
      have hcR : ((4 * M0Q * (gamEq8CoeffsQ cert g).2.2 * gamFracQ cert g : ℚ) : ℝ) = cR := by dsimp [cR]; push_cast; rw [M0Q_cast]
      have hcRN : (((-4 * M0Q * (gamEq8CoeffsQ cert g).2.2) * gamFracQ cert g : ℚ) : ℝ) = -cR := by dsimp [cR]; push_cast; rw [M0Q_cast]; ring
      have hcA : (((-4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).1) * gamFracQ cert g : ℚ) : ℝ) = cA := by dsimp [cA]; push_cast; rw [M0Q_cast]
      have hSoX := port_so_sum_single b.gX g.uX huXLe cX (fun u => normSq D bridge.pX (D.boundary.owner (ctx.bndNode u))); have hSoY := port_so_sum_single b.gY g.uY huYLe cY (fun u => normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0 + u))) bridge.pY)
      have hRX := port_rad_sum_single b.gX b.L0 b.gY g.uX huXLe (fun h1 h2 => by omega) cR (fun u => scaledNormRadius D (D.boundary.owner (ctx.bndNode u))) (fun u => scaledNormRadius D (D.boundary.owner (ctx.bndNode (b.gX + b.L0 + u)))) (fun h1 h2 => by simp [h1, h2])
      have hRY := port_rad_sum_single b.gY b.L1 b.gX g.uY huYLe (fun h1 h2 => by omega) cR (fun u => scaledNormRadius D (D.boundary.owner (ctx.bndNode (b.gX + b.L0 + u)))) (fun u => scaledNormRadius D (D.boundary.owner (ctx.bndNode u))) (fun h1 h2 => by rw [show b.gX + b.L0 + 0 = 0 + D.B by omega, hBndPerB])
      have hFiltIco : ∀ (u n : Nat) (F : Nat → ℝ), u ≤ n →
          (∑ a ∈ Finset.range n, (if u ≤ a then cA else 0) * F a) = cA * ∑ a ∈ Finset.Ico u n, F a := fun u n F hun => by
        rw [Finset.mul_sum, show Finset.Ico u n = (Finset.range n).filter (fun a => u ≤ a) by
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_filter]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      have hFiltLt : ∀ (u n : Nat) (F : Nat → ℝ), u ≤ n →
          (∑ a ∈ Finset.range n, (if a < u then cA else 0) * F a) = cA * ∑ a ∈ Finset.range u, F a := fun u n F hun => by
        rw [Finset.mul_sum, show Finset.range u = (Finset.range n).filter (fun a => a < u) by
          ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_filter]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      have hArc : (∑ a ∈ Finset.range b.gX, (if (if g.side == 0 then decide (g.uX ≤ a) else decide (a < g.uX)) then cA else 0) * scaledPolarGap D (ctx.bndNode a)) + (∑ a ∈ Finset.range b.gY, (if (if g.side == 0 then decide (a < g.uY) else decide (g.uY ≤ a)) then cA else 0) * scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a))) +
          (∑ u ∈ Finset.range b.L0, (if g.side == 0 then cA else 0) * scaledPolarGap D (ctx.bndNode (b.gX + u))) +
          (∑ u ∈ Finset.range b.L1, (if g.side == 1 then cA else 0) * scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + b.gY + u))) =
          cA * (if g.side == 0 then (∑ a ∈ Finset.Ico g.uX b.gX, scaledPolarGap D (ctx.bndNode a)) + (∑ u ∈ Finset.range b.L0, scaledPolarGap D (ctx.bndNode (b.gX + u))) + (∑ a ∈ Finset.range g.uY, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a)))
           else (∑ a ∈ Finset.Ico g.uY b.gY, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a))) + (∑ u ∈ Finset.range b.L1, scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + b.gY + u))) +
            (∑ a ∈ Finset.range g.uX, scaledPolarGap D (ctx.bndNode a))) := by
        rcases hSide with ⟨hs0, _, _⟩ | ⟨hs1, _, _⟩
        · simp only [hs0, beq_self_eq_true, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, zero_mul, Finset.sum_const_zero, add_zero]; rw [hFiltIco g.uX b.gX _ huXLe, hFiltLt g.uY b.gY _ huYLe, ← Finset.mul_sum]; ring
        · simp only [hs1, beq_self_eq_true, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, zero_mul, Finset.sum_const_zero, add_zero]; rw [hFiltLt g.uX b.gX _ huXLe, hFiltIco g.uY b.gY _ huYLe, ← Finset.mul_sum]; ring
      have hBC : (((8 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).2.2 - 4 * M0Q ^ 2 * (gamEq8CoeffsQ cert g).2.1) * gamFracQ cert g : ℚ) : ℝ) =
          (8 * M0 ^ 2 * ((gamEq8CoeffsQ cert g).2.2 : ℝ) - 4 * M0 ^ 2 * ((gamEq8CoeffsQ cert g).2.1 : ℝ)) * ((gamFracQ cert g : ℚ) : ℝ) := by
        push_cast; rw [M0Q_cast]
      have hSC : (((-1 / ((g.wb100 : ℚ) / 100)) * gamFracQ cert g : ℚ) : ℝ) = -1 / ((g.wb100 : ℝ) / 100) * ((gamFracQ cert g : ℚ) : ℝ) ∧ (((2 / ((g.wb100 : ℚ) / 100)) * gamFracQ cert g : ℚ) : ℝ) = 2 / ((g.wb100 : ℝ) / 100) * ((gamFracQ cert g : ℚ) : ℝ) ∧ (((-1 / ((g.wc100 : ℚ) / 100)) * gamFracQ cert g : ℚ) : ℝ) = -1 / ((g.wc100 : ℝ) / 100) * ((gamFracQ cert g : ℚ) : ℝ) ∧
          (((2 / ((g.wc100 : ℚ) / 100)) * gamFracQ cert g : ℚ) : ℝ) = 2 / ((g.wc100 : ℝ) / 100) * ((gamFracQ cert g : ℚ) : ℝ) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
      have hXNS : ∀ a, normSq D (D.boundary.owner (ctx.bndNode (a + 1))) bridge.pX =
          normSq D bridge.pX (D.boundary.owner (ctx.bndNode (a + 1))) := fun _ => normSq_symm ..
      have hYNS : ∀ a, normSq D bridge.pY (D.boundary.owner (ctx.bndNode (b.gX + (b.L0 + a)))) =
          normSq D (D.boundary.owner (ctx.bndNode (b.gX + (b.L0 + a)))) bridge.pY := fun _ => normSq_symm ..
      have hRY0 : ∀ u, (if u = 0 ∧ b.gY = 0 then -cR * scaledNormRadius D (D.boundary.owner (ctx.bndNode (b.gX + (b.L0 + b.gY)))) else 0) =
          (if u = 0 ∧ b.gY = 0 then -cR * scaledNormRadius D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) else 0) := fun u => by
        split_ifs with h <;> [rw [h.2, Nat.add_zero]; rfl]
      have hRX0 : ∀ u, (if u = 0 ∧ b.gX = 0 then -cR * scaledNormRadius D (D.boundary.owner (ctx.bndNode b.gX)) else 0) =
          (if u = 0 ∧ b.gX = 0 then -cR * scaledNormRadius D (D.boundary.owner (ctx.bndNode 0)) else 0) := fun u => by
        split_ifs with h <;> [rw [h.2]; rfl]
      have hCastIte : ∀ (P : Prop) [Decidable P] (q1 q2 : ℚ), (((if P then q1 else q2 : ℚ) : ℝ)) = if P then (q1 : ℝ) else (q2 : ℝ) := fun P _ q1 q2 => by split_ifs <;> rfl
      dsimp only [perEntry, cX, cY, cR, cA] at hSoX hSoY hRX hRY hArc hRX0 hRY0 ⊢
      simp only [Nat.zero_add, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte, add_zero, Rat.cast_add, hCastIte, Rat.cast_neg, Rat.cast_zero, hcX, hcY, hcR, hcRN, hcA, hBC, hSC.1, hSC.2.1, hSC.2.2.1, hSC.2.2.2, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.add_assoc] at hSoX hSoY hRX hRY hArc ⊢
      dsimp only [cX, cY, cR, cA] at hSoX hSoY hRX hRY hArc hRX0 hRY0 ⊢; simp only [hXNS, hYNS, hRX0, hRY0]; linarith
    rw [hEqSum]; exact List.sum_nonneg fun x hx => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx; exact hPerNN g hg

/-! ### Section 4e: K2 Oracle Matching Hook (`d2OracleMatchesPhysical_of_certifiedK2`) -/

private theorem sector_sum_dual_le_oracle {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D} {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D} {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card} {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag} {cert : D2BundleCert} {hGen : D2BundleGeneratorComplete cert}
    {O : D2CertifiedK2Oracle cert} (hOMatch : D2OracleMatchesGenerator cert hGen O) {bi : Nat} {hbi : bi < cert.bucketDPs.size} (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) {e0 e1 : D2EndState}
    {ctx : D2DualRealizationCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1} {sj : Bool} (sec : D2SecCtx D hT hReg S hCore hPockets hBnd cert hGen bi hbi e0 e1 ctx sj) (trs : List D2SectorTrans) (hlen : trs.length = sec.a) (htrSpec : ∀ r : Fin sec.a,
      let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let tr := trs[r.val]'(hlen.symm ▸ r.isLt); let sp := walkStepSpec cert bi b sj sec.a sec.gNxt sec.ch r
      tr.faceIdxs.toList = sp.faces.map bg.faceSlot ∧
      tr.bndIdxs.toList = sp.bnds.map bg.bndOrdSlot ∧
      tr.cutOpts.toList = sp.cutOpts.map (slotCutOpt bg) ∧
      tr.piAngleNum = sp.piAngleNum bg.T) :
    let P := extractCentralPatchData D hT hCore; let b := (cert.bucketDPs[bi]'hbi).bucket; let bg := hGen.bktGen bi hbi; let oc := d2PhysicalOracleCert_of_certifiedK2 D O; let spF (r : Fin sec.a) := walkStepSpec cert bi b sj sec.a sec.gNxt sec.ch r; let paidSum : ℝ := ∑ r : Fin sec.a, ((2 * ((spF r).paidVerts.map bg.T.pInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true,
        let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)
        ∀ r : Fin sec.a, (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (sec.geo r).pocketSites) →
      ∃ del : ℝ, 0 ≤ del ∧ (∑ r : Fin sec.a, secStepPhysAtoms sec r) + del + (∑ r : Fin sec.a, secStepGamShift sec r) ≤ ((attachCutAt trs none).map fun s => evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + paidSum) ∧
    (∀ hT1 : e1Flag = true,
      let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      ∀ (rCut : Fin sec.a) (cIdx : Nat) (hlt : cIdx < (spF rCut).cutOpts.length),
        let cRaw := (spF rCut).cutOpts[cIdx]'hlt; let cOpt := slotCutOpt bg cRaw
        cRaw.1 ∈ (spF rCut).faces → cRaw.2.1 ∈ (spF rCut).bnds →
        (∀ r : Fin sec.a, r ≠ rCut → (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (sec.geo r).pocketSites) →
        ((0 < rCut.val ∧ cd.sCut = sec.core rCut.castSucc ∧ cIdx = (sec.ch rCut).tipFanSum + aCut.val) ∨ ((sec.geo rCut).kind = .c4 ∧ cd.sCut = (sec.rim rCut).tipA ∧ cIdx = aCut.val) ∨ (∃ diag, (sec.geo rCut).kind = .c6 diag ∧ cd.sCut = (sec.rim rCut).tipA ∧ cIdx = aCut.val) ∨ (∃ diag, (sec.geo rCut).kind = .c6 diag ∧ cd.sCut = (sec.rim rCut).tipB ∧
           cIdx = physicalEffFan D hT hCore (hT1 ▸ hBnd) (sec.rim rCut).tipA + aCut.val)) →
        ∃ del : ℝ, 0 ≤ del ∧ (∑ r : Fin sec.a, secStepPhysAtoms sec r) + (dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0) + del ≤ ((attachCutAt trs (some (rCut.val, cOpt))).map fun s =>
              evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + paidSum) := by
  intro P b bg oc spF paidSum
  have hPiEq : ∀ r : Fin sec.a, (((trs[r.val]'(hlen.symm ▸ r.isLt)).piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi + ((2 * (((spF r).paidVerts.map bg.T.pInt).sum) : Int) : ℝ) / (cert.den : ℝ) * Real.pi =
      ((((spF r).ieKeys.map bg.T.ilamInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi := fun r => by
    rw [(htrSpec r).2.2.2]; unfold D2SymStepSpec.piAngleNum; push_cast; ring
  constructor
  · intro hOrd
    have hStep : ∀ r : Fin sec.a, ∃ del : ℝ, 0 ≤ del ∧ secStepPhysAtoms sec r + del + secStepGamShift sec r ≤ evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[r.val]'(hlen.symm ▸ r.isLt)) none +
          ((2 * (((spF r).paidVerts.map bg.T.pInt).sum) : Int) : ℝ) / (cert.den : ℝ) * Real.pi := fun r => by
      obtain ⟨del, hdel, hle⟩ := (step_dual_le_oracle hOMatch hB he1 hgMaxCore hgMaxTip sec r).1 (hOrd.imp_right fun h hT1 => h hT1 r)
      refine ⟨del, hdel, ?_⟩
      rw [evalD2StepReal_none_eq, (htrSpec r).1, (htrSpec r).2.1]; linarith [hPiEq r]
    refine ⟨∑ r : Fin sec.a, (hStep r).choose, Finset.sum_nonneg fun r _ => (hStep r).choose_spec.1, ?_⟩
    rw [attachCutAt_map_sum_none, list_map_sum_eq_fin_sum trs sec.a hlen]; have hSum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => (hStep r).choose_spec.2; simp only [Finset.sum_add_distrib] at hSum; dsimp only [paidSum]; linarith
  · intro hT1 cd aCut rCut cIdx hlt cRaw cOpt hfRaw hbRaw hOther hCutCase; subst hT1; have hz := gam_shifts_zero_of_empty cert bi b (hGen.gam_empty_of_e1 he1)
    have hGamZ : ∀ r : Fin sec.a, secStepGamShift sec r = 0 := fun r => by
      unfold secStepGamShift; simp only [hz.2.2.2.1, Rat.cast_zero, zero_mul, ite_self, zero_add]; exact Finset.sum_eq_zero fun _ _ => by unfold sectorArcGamTerm; simp [hz.2.2.2.2.1 sj, hz.2.2.2.2.2.2.1]
    have hStep : ∀ r : Fin sec.a, ∃ del : ℝ, 0 ≤ del ∧ secStepPhysAtoms sec r + (if r = rCut then dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0 else 0) + del ≤ evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[r.val]'(hlen.symm ▸ r.isLt)) (if r = rCut then some cOpt else none) +
          ((2 * (((spF r).paidVerts.map bg.T.pInt).sum) : Int) : ℝ) / (cert.den : ℝ) * Real.pi := fun r => by
      by_cases hr : r = rCut
      · subst hr; obtain ⟨del, hdel, hle⟩ := (step_dual_le_oracle hOMatch hB he1 hgMaxCore hgMaxTip sec r).2 rfl cIdx hlt hCutCase
        have hfM : cOpt.ordFaceIdx ∈ (trs[r.val]'(hlen.symm ▸ r.isLt)).faceIdxs.toList := by rw [(htrSpec r).1]; exact List.mem_map_of_mem hfRaw
        have hbM : cOpt.ordBndIdx ∈ (trs[r.val]'(hlen.symm ▸ r.isLt)).bndIdxs.toList := by rw [(htrSpec r).2.1]; exact List.mem_map_of_mem hbRaw
        refine ⟨del, hdel, ?_⟩
        simp only [↓reduceIte]; rw [evalD2StepReal_some_eq cert oc.faceVal oc.bndOrdVal oc.bndCutVal _ cOpt hfM hbM, (htrSpec r).1, (htrSpec r).2.1]; dsimp only [cOpt, cRaw, slotCutOpt] at hle ⊢; linarith [hPiEq r]
      · obtain ⟨del, hdel, hle⟩ := (step_dual_le_oracle hOMatch hB he1 hgMaxCore hgMaxTip sec r).1 (Or.inr fun _ => hOther r hr); rw [hGamZ r, add_zero] at hle
        refine ⟨del, hdel, ?_⟩
        simp only [hr, ↓reduceIte, add_zero]; rw [evalD2StepReal_none_eq, (htrSpec r).1, (htrSpec r).2.1]; linarith [hPiEq r]
    refine ⟨∑ r : Fin sec.a, (hStep r).choose, Finset.sum_nonneg fun r _ => (hStep r).choose_spec.1, ?_⟩
    rw [attachCutAt_map_sum_some trs rCut.val cOpt (hlen.symm ▸ rCut.isLt), list_map_sum_eq_fin_sum trs sec.a hlen]; have hSum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => (hStep r).choose_spec.2
    have hCutSum : (∑ r : Fin sec.a, if r = rCut then dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0 else 0) =
        dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0 := by simp
    have hEvalSplit : (∑ r : Fin sec.a, evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[r.val]'(hlen.symm ▸ r.isLt)) (if r = rCut then some cOpt else none)) = (∑ r : Fin sec.a, evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[r.val]'(hlen.symm ▸ r.isLt)) none) - evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[rCut.val]'(hlen.symm ▸ rCut.isLt)) none +
        evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[rCut.val]'(hlen.symm ▸ rCut.isLt)) (some cOpt) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rCut), ← Finset.add_sum_erase (f := fun r : Fin sec.a => evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[r.val]'(hlen.symm ▸ r.isLt)) none) _ (Finset.mem_univ rCut)]
      have hEr : (∑ r ∈ Finset.univ.erase rCut, evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal (trs[r.val]'(hlen.symm ▸ r.isLt)) (if r = rCut then some cOpt else none)) = ∑ r ∈ Finset.univ.erase rCut, evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal
            (trs[r.val]'(hlen.symm ▸ r.isLt)) none :=
        Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
      rw [hEr]; simp only [↓reduceIte]; ring
    simp only [Finset.sum_add_distrib, hCutSum, hEvalSplit] at hSum; dsimp only [paidSum]; linarith

set_option maxHeartbeats 400000 in
/-- Existence of `D2OracleMatchesPhysical` for ANY `S: TwoDeepSectorData D bridge`
directly from `D2BundleGeneratorComplete cert`, `D2CertifiedK2Oracle cert`,
`D2OracleMatchesGenerator cert hGen O`, and `checkD2Bundle cert = true`. -/
theorem d2OracleMatchesPhysical_of_certifiedK2_of_data_exists (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert) (O : D2CertifiedK2Oracle cert) (hOMatch : D2OracleMatchesGenerator cert hGen O) (hCert : checkD2Bundle cert = true) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket)
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 3 ≤ cert.gMinMax → ∃ s ∈ ShellSites D, cert.gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    Nonempty (D2OracleMatchesPhysical D cert (cert.bucketDPs[bi]'hbi) (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd) (d2GeneratedTransitionsContain_of_complete_of_data D hT hReg S hCore hPockets hBnd
        cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite)) := by
  let bktDP := cert.bucketDPs[bi]'hbi; let bg := hGen.bktGen bi hbi; let b := bktDP.bucket; let auto := d2GeneratedTransitionsContain_of_complete_of_data D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite
  have hSpec := d2GeneratedTransitionsContain_of_complete_of_data_spec D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite; let e0 := hSpec.choose; let e1 := hSpec.choose_spec.choose; have hE := hSpec.choose_spec.choose_spec
  let ctx := Classical.choice (d2_dual_realization_ctx_exists D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 hE.1 hE.2.1); let sec0 := d2SecCtx0 D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 hE.1 ctx
  let sec1 := d2SecCtx1 D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 hE.2.1 ctx; let oc := d2PhysicalOracleCert_of_certifiedK2 D O; let P := extractCentralPatchData D hT hCore; let sp0 := walkStepSpec cert bi b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd)
  let sp1 := walkStepSpec cert bi b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd); let g0 := extractStepGeo0 S hCore hPockets; let g1 := extractStepGeo1 S hCore hPockets; let rm0 := extractStepRimData0 D hT S hCore hPockets hBnd; let rm1 := extractStepRimData1 D hT S hCore hPockets hBnd
  have hCoreShellDecomp : (dualFaceWeight ctx.W bridge.fX + dualFaceWeight ctx.W bridge.fY) + (∑ r : Fin S.a0, (dualFaceWeight ctx.W (S.dss0 r) + ∑ f ∈ (g0 r).sssFaces, dualFaceWeight ctx.W f)) + (∑ r : Fin S.a1, (dualFaceWeight ctx.W (S.dss1 r) + ∑ f ∈ (g1 r).sssFaces, dualFaceWeight ctx.W f)) + (∑ f ∈ ssoFaces P, dualFaceWeight ctx.W f) + (∑ s ∈ ShellSites D, ∑ k ∈ shellBoundaryEdges D s,
        (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k)) =
      (dualFaceWeight ctx.W bridge.fX + dualFaceWeight ctx.W bridge.fY) +
      (∑ kE ∈ shellBoundaryEdges D bridge.pX, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) +
      (∑ kE ∈ shellBoundaryEdges D bridge.pY, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) +
      (∑ r : Fin S.a0, secStepPhysAtoms sec0 r) + (∑ r : Fin S.a1, secStepPhysAtoms sec1 r) := by
    rw [ssoFaces_sum_by_step D hT hReg S hCore hPockets hBnd (dualFaceWeight ctx.W), shellSites_sum_by_step D hT hReg S hCore hPockets (fun s => ∑ k ∈ shellBoundaryEdges D s, (dualFaceWeight ctx.W (boundaryEdgeFace D k) + dualBoundaryWeight ctx.W k))]
    simp only [secStepPhysAtoms, sec0, sec1, d2SecCtx0, d2SecCtx1, g0, g1, Finset.sum_add_distrib]; ring
  have hGam0Sum : (∑ r : Fin S.a0, secStepGamShift sec0 r) = (if b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else 0) + (if b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) +
      (∑ u ∈ Finset.range b.L0, sectorArcGamTerm D ctx.bndNode cert bi b false u) := by
    unfold secStepGamShift; simp only [sec0, d2SecCtx0, true_and, Finset.sum_add_distrib]
    have h0 : (∑ r : Fin S.a0, if r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else (0 : ℝ)) =
        if b.gX = 0 then (gamSoZeroPortShiftQ cert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else 0 := by
      let r0 : Fin S.a0 := ⟨0, by have := S.a0_ge_two; omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0), Finset.sum_eq_zero (fun r hr => by simp [show r.val ≠ 0 from fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)]), add_zero]; simp [r0]
    have h1 : (∑ r : Fin S.a0, if r.val + 1 = S.a0 ∧ b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else (0 : ℝ)) =
        if b.gY = 0 then (gamSoZeroPortShiftQ cert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0 := by
      let rL : Fin S.a0 := ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rL), Finset.sum_eq_zero (fun r hr => by simp [show r.val + 1 ≠ S.a0 from fun h => (Finset.mem_erase.mp hr).1 (Fin.ext (by dsimp [rL]; omega))]), add_zero]; simp [rL, show S.a0 - 1 + 1 = S.a0 by have := S.a0_ge_two; omega]
    have h2 : (∑ r : Fin S.a0, ∑ u ∈ Finset.Ico (secStepLEnd S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) r.val) (secStepLEnd S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) (r.val + 1)), sectorArcGamTerm D ctx.bndNode cert bi b false u) =
        ∑ u ∈ Finset.range b.L0, sectorArcGamTerm D ctx.bndNode cert bi b false u := by
      rw [sum_Ico_telescope S.a0 _ _ rfl (fun k hk => by rw [secStepLEnd_succ S.a0 _ _ ⟨k, hk⟩]; unfold secStepLEnd; dsimp only; split_ifs <;> omega)]
      have hEnd : secStepLEnd S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) S.a0 = b.L0 := by unfold secStepLEnd; simp only [show S.a0 ≠ 0 by have := S.a0_ge_two; omega, lt_self_iff_false, ↓reduceIte, ↓reduceDIte]; exact sec0.hWalkL
      rw [hEnd]
    rw [h0, h1, h2]
  have hGam1Sum : (∑ r : Fin S.a1, secStepGamShift sec1 r) =
      ∑ u ∈ Finset.range b.L1, sectorArcGamTerm D ctx.bndNode cert bi b true u := by
    unfold secStepGamShift; simp only [sec1, d2SecCtx1, Bool.true_eq_false, false_and, ↓reduceIte, add_zero, zero_add]; rw [sum_Ico_telescope S.a1 _ _ rfl (fun k hk => by rw [secStepLEnd_succ S.a1 _ _ ⟨k, hk⟩]; unfold secStepLEnd; dsimp only; split_ifs <;> omega)]
    have hEnd : secStepLEnd S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) S.a1 = b.L1 := by unfold secStepLEnd; simp only [show S.a1 ≠ 0 by have := S.a1_ge_two; omega, lt_self_iff_false, ↓reduceIte, ↓reduceDIte]; exact sec1.hWalkL
    rw [hEnd]
  have hBaseSdd := base_sdd_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi e0 e1 ctx; have hPortX := portX_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hgMaxCore hgMaxTip e0 e1 hE.2.2.2.2.2.1 hE.2.2.1 ctx
  have hPortY := portY_dual_le_oracle D hT hReg S hCore hPockets hBnd cert hGen hOMatch bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 hE.2.2.2.1 hE.2.2.2.2.1 ctx; have hSec0 := sector_sum_dual_le_oracle hOMatch hB he1 hgMaxCore hgMaxTip sec0 auto.sec0Path auto.sec0_len (fun r => (hE.2.2.2.2.2.2.2.1 r).2)
  have hSec1 := sector_sum_dual_le_oracle hOMatch hB he1 hgMaxCore hgMaxTip sec1 auto.sec1Path auto.sec1_len (fun r => (hE.2.2.2.2.2.2.2.2.1 r).2); have hPaid := paidVerts_sum_eq_allEntries D hT hReg S hCore hPockets hBnd cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 e0 e1 ctx; have hGamNN := d2_total_gam_slack_nonneg D hT hReg S hCore hPockets hBnd cert hGen hOMatch hCert bi hbi hB he1 hbkt e0 e1 ctx
  have hTel := d2_physical_telescoping_partition_of_data D hT hReg S hCore hPockets ctx.W
  have hBaseFacesEq : (bktDP.baseFaceIdxs.toList.map oc.faceVal).sum =
      (((buildD2BaseSddFaces cert bi b).map bg.faceSlot).map oc.faceVal).sum := by rw [bg.base_faces]
  have hBasePiEq : (if bktDP.basePiAngleNum == 0 then (0 : ℝ) else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) =
      ((buildD2BasePiAngleNum cert b bg.T : ℝ) / (cert.den : ℝ)) * Real.pi := by
    rw [bg.base_pi]; dsimp only [b, bktDP]; by_cases h0 : buildD2BasePiAngleNum cert (cert.bucketDPs[bi]'hbi).bucket bg.T = 0 <;> simp [h0]
  have hBaseB0Le : ((gamBaseConstQ cert bi : ℚ) : ℝ) ≤ (bktDP.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := bg.base_b0; have hJnEq := hE.2.2.2.2.2.2.1; have hCutLoc := hE.2.2.2.2.2.2.2.2.2; let lhs0 : ℝ := (∑ f : D.Face, dualFaceWeight ctx.W f) + (∑ k : Fin D.B, dualBoundaryWeight ctx.W k) - 2 * Real.pi * ctx.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, ctx.W.p v)
  let rhs0 : ℝ := (bktDP.baseFaceIdxs.toList.map oc.faceVal).sum + (if bktDP.basePiAngleNum == 0 then 0 else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) + (bktDP.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) + ((attachCutAt auto.sec0Path (D2CutPlacement.optSec0 auto.cutLoc)).map fun s =>
        evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
      ((attachCutAt auto.sec1Path (D2CutPlacement.optSec1 auto.cutLoc)).map fun s =>
        evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
      evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (bktDP.fansX.getD auto.jn.fanXIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX auto.cutLoc) +
      evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (bktDP.fansY.getD auto.jn.fanYIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY auto.cutLoc)
  have hMain : ∃ (del eq78 : ℝ), 0 ≤ del ∧ 0 ≤ eq78 ∧ lhs0 + del + eq78 ≤ rhs0 := by
    cases e1Flag with
    | false =>
      obtain ⟨del0, hdel0, hle0⟩ := hSec0.1 (Or.inl rfl); obtain ⟨del1, hdel1, hle1⟩ := hSec1.1 (Or.inl rfl)
      refine ⟨del0 + del1, _, add_nonneg hdel0 hdel1, hGamNN, ?_⟩
      dsimp only [lhs0, rhs0]; rw [hTel.1 hBnd, hCoreShellDecomp, hBaseFacesEq, hBasePiEq, hCutLoc, hJnEq]; dsimp only [D2CutPlacement.optSec0, D2CutPlacement.optSec1, D2CutPlacement.optPortX, D2CutPlacement.optPortY, b, bktDP, bg, oc, sp0, sp1, e0, e1] at hBaseSdd hPortX hPortY hle0 hle1 hPaid hGamNN hBaseB0Le hGam0Sum hGam1Sum ⊢
      change (∑ r : Fin S.a0, secStepPhysAtoms sec0 r) + del0 + (∑ r : Fin S.a0, secStepGamShift sec0 r) ≤ _ + (∑ r : Fin S.a0, ((2 * ((sp0 r).paidVerts.map bg.T.pInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) at hle0
      change (∑ r : Fin S.a1, secStepPhysAtoms sec1 r) + del1 + (∑ r : Fin S.a1, secStepGamShift sec1 r) ≤ _ + (∑ r : Fin S.a1, ((2 * ((sp1 r).paidVerts.map bg.T.pInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi) at hle1; dsimp only [b, bktDP, bg, oc, sp0, sp1] at hle0 hle1; rw [hGam0Sum] at hle0; rw [hGam1Sum] at hle1; linarith [hBaseSdd, hPortX.1 (Or.inl rfl), hPortY.1 (Or.inl rfl), hle0, hle1, hPaid, hBaseB0Le]
    | true =>
      let cd := extractSingleEarCutData D hT hCore P hBnd; let aCut := physSingleEarCutPos D hT hCore hBnd; have hempty := hGen.gam_empty_of_e1 he1; have hz := gam_shifts_zero_of_empty cert bi b hempty
      have hSddZ : sddGamShift D bridge cert bi = 0 := by unfold sddGamShift; rw [hz.2.1 false, hz.2.1 true]; simp
      have hPXGZ := fanGamShift_zero_of_empty D ctx.bndNode cert bi b bridge.pX 0 b.gX 0 (some false) false hempty rfl; have hPYGZ := fanGamShift_zero_of_empty D ctx.bndNode cert bi b bridge.pY (b.gX + b.L0) b.gY 0 (some true) false hempty rfl
      have hG0Z : (∑ r : Fin sec0.a, secStepGamShift sec0 r) = 0 := by
        change (∑ r : Fin S.a0, secStepGamShift sec0 r) = 0; rw [hGam0Sum, hz.2.2.2.1 false, hz.2.2.2.1 true, Finset.sum_eq_zero (fun _ _ => by unfold sectorArcGamTerm; simp [hz.2.2.2.2.1 false, hz.2.2.2.2.2.2.1])]; simp
      have hG1Z : (∑ r : Fin sec1.a, secStepGamShift sec1 r) = 0 := by
        change (∑ r : Fin S.a1, secStepGamShift sec1 r) = 0; rw [hGam1Sum]; exact Finset.sum_eq_zero fun _ _ => by unfold sectorArcGamTerm; simp [hz.2.2.2.2.1 true, hz.2.2.2.2.2.2.1]
      have hB0NN : (0 : ℝ) ≤ (bktDP.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := by
        have := hBaseB0Le; rw [hz.2.2.2.2.2.2.2.2, Rat.cast_zero] at this; exact this
      rw [hSddZ, add_zero] at hBaseSdd; have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets; have hDisjDP := S.shellSites_eq_union.2
      have hIC0 : ∀ r : Fin S.a0, 0 < r.val → S.core0 r.castSucc ∈ S.internalCore0 := fun r hr =>
        Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, r.isLt⟩, rfl⟩
      have hIC1 : ∀ r : Fin S.a1, 0 < r.val → S.core1 r.castSucc ∈ S.internalCore1 := fun r hr =>
        Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, r.isLt⟩, rfl⟩
      have hDeepX : bridge.pX ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp
      have hDeepY : bridge.pY ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp
      let cutW : ℝ := dualFaceWeight ctx.W cd.fBack + dualCutBoundaryWeight ctx.W cd.kPrev 0 0
      have hFinish : ∀ {del0 del1 cutX cutY cut0 cut1 : ℝ}, 0 ≤ del0 → 0 ≤ del1 → cutX + cutY + cut0 + cut1 = cutW → (∑ kE ∈ shellBoundaryEdges D bridge.pX, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + cutX ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (bktDP.fansX.getD (bg.fanXId e1.lastOut e0.firstOut) ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX auto.cutLoc) →
          (∑ kE ∈ shellBoundaryEdges D bridge.pY, (dualFaceWeight ctx.W (boundaryEdgeFace D kE) + dualBoundaryWeight ctx.W kE)) + cutY ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (bktDP.fansY.getD (bg.fanYId e0.lastOut e1.firstOut) ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY auto.cutLoc) →
          (∑ r : Fin S.a0, secStepPhysAtoms sec0 r) + cut0 + del0 ≤ ((attachCutAt auto.sec0Path (D2CutPlacement.optSec0 auto.cutLoc)).map fun s =>
              evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
            ∑ r : Fin S.a0, ((2 * ((sp0 r).paidVerts.map bg.T.pInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi →
          (∑ r : Fin S.a1, secStepPhysAtoms sec1 r) + cut1 + del1 ≤ ((attachCutAt auto.sec1Path (D2CutPlacement.optSec1 auto.cutLoc)).map fun s =>
              evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
            ∑ r : Fin S.a1, ((2 * ((sp1 r).paidVerts.map bg.T.pInt).sum : Int) : ℝ) / (cert.den : ℝ) * Real.pi →
          ∃ (del eq78 : ℝ), 0 ≤ del ∧ 0 ≤ eq78 ∧ lhs0 + del + eq78 ≤ rhs0 := fun {del0 del1 _ _ _ _} hd0 hd1 hcs hX hY h0 h1 => by
        refine ⟨del0 + del1, 0, add_nonneg hd0 hd1, le_rfl, ?_⟩
        dsimp only [lhs0, rhs0, cutW] at hcs ⊢; rw [hTel.2 cd ctx.hWwL ctx.hWwR, hCoreShellDecomp, hBaseFacesEq, hBasePiEq, hJnEq]; dsimp only [b, bktDP, bg, oc, sp0, sp1, e0, e1] at hBaseSdd hX hY h0 h1 hPaid hB0NN ⊢; linarith [hBaseSdd, hX, hY, h0, h1, hPaid, hB0NN, hcs]
      have hCutP0 : ∀ (rC : Fin S.a0) (cIdx : Nat) (hlt : cIdx < (sp0 rC).cutOpts.length), cd.sCut ∈ (g0 rC).pocketSites → auto.cutLoc = some (.sec0 rC.val (slotCutOpt bg ((sp0 rC).cutOpts[cIdx]'hlt))) → ((sp0 rC).cutOpts[cIdx]'hlt).1 ∈ (sp0 rC).faces → ((sp0 rC).cutOpts[cIdx]'hlt).2.1 ∈ (sp0 rC).bnds → (((g0 rC).kind = .c4 ∧ cd.sCut = (rm0 rC).tipA ∧ cIdx = aCut.val) ∨
           (∃ diag, (g0 rC).kind = .c6 diag ∧ cd.sCut = (rm0 rC).tipA ∧ cIdx = aCut.val) ∨
           (∃ diag, (g0 rC).kind = .c6 diag ∧ cd.sCut = (rm0 rC).tipB ∧ cIdx = physicalEffFan D hT hCore hBnd (rm0 rC).tipA + aCut.val)) →
          ∃ (del eq78 : ℝ), 0 ≤ del ∧ 0 ≤ eq78 ∧ lhs0 + del + eq78 ≤ rhs0 := by
        intro rC cIdx hlt hsM hLoc hfR hbR hCase; have hPX := hPortX.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ hDeepX) (sec0.hPocketsSub rC hsM)); have hPY := hPortY.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ hDeepY) (sec0.hPocketsSub rC hsM)); rw [hPXGZ, add_zero] at hPX; rw [hPYGZ, add_zero] at hPY
        obtain ⟨del0, hdel0, hle0⟩ := hSec0.2 rfl rC cIdx hlt hfR hbR (fun r hr => ⟨fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ sec0.hCoreDeep r.castSucc) (sec0.hPocketsSub rC hsM), fun hM => Finset.disjoint_left.mp (hpart.1 (Finset.mem_univ r) (Finset.mem_univ rC) hr) hM hsM⟩) (Or.inr hCase)
        obtain ⟨del1, hdel1, hle1⟩ := hSec1.1 (Or.inr fun _ r =>
          ⟨fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ sec1.hCoreDeep r.castSucc) (sec0.hPocketsSub rC hsM), fun hM => Finset.disjoint_left.mp hpart.2.2.1 (Finset.mem_biUnion.mpr ⟨rC, Finset.mem_univ _, hsM⟩) (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hM⟩)⟩)
        rw [hG1Z, add_zero] at hle1; exact hFinish hdel0 hdel1 (cutX := 0) (cutY := 0) (cut0 := cutW) (cut1 := 0) (by ring) (by rw [hLoc, add_zero]; exact hPX) (by rw [hLoc, add_zero]; exact hPY) (by rw [hLoc]; exact hle0) (by rw [hLoc, add_zero]; exact hle1)
      have hCutP1 : ∀ (rC : Fin S.a1) (cIdx : Nat) (hlt : cIdx < (sp1 rC).cutOpts.length), cd.sCut ∈ (g1 rC).pocketSites → auto.cutLoc = some (.sec1 rC.val (slotCutOpt bg ((sp1 rC).cutOpts[cIdx]'hlt))) → ((sp1 rC).cutOpts[cIdx]'hlt).1 ∈ (sp1 rC).faces → ((sp1 rC).cutOpts[cIdx]'hlt).2.1 ∈ (sp1 rC).bnds → (((g1 rC).kind = .c4 ∧ cd.sCut = (rm1 rC).tipA ∧ cIdx = aCut.val) ∨
           (∃ diag, (g1 rC).kind = .c6 diag ∧ cd.sCut = (rm1 rC).tipA ∧ cIdx = aCut.val) ∨
           (∃ diag, (g1 rC).kind = .c6 diag ∧ cd.sCut = (rm1 rC).tipB ∧ cIdx = physicalEffFan D hT hCore hBnd (rm1 rC).tipA + aCut.val)) →
          ∃ (del eq78 : ℝ), 0 ≤ del ∧ 0 ≤ eq78 ∧ lhs0 + del + eq78 ≤ rhs0 := by
        intro rC cIdx hlt hsM hLoc hfR hbR hCase; have hPX := hPortX.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ hDeepX) (sec1.hPocketsSub rC hsM)); have hPY := hPortY.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ hDeepY) (sec1.hPocketsSub rC hsM)); rw [hPXGZ, add_zero] at hPX; rw [hPYGZ, add_zero] at hPY
        obtain ⟨del1, hdel1, hle1⟩ := hSec1.2 rfl rC cIdx hlt hfR hbR (fun r hr => ⟨fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ sec1.hCoreDeep r.castSucc) (sec1.hPocketsSub rC hsM), fun hM => Finset.disjoint_left.mp (hpart.2.1 (Finset.mem_univ r) (Finset.mem_univ rC) hr) hM hsM⟩) (Or.inr hCase)
        obtain ⟨del0, hdel0, hle0⟩ := hSec0.1 (Or.inr fun _ r =>
          ⟨fun _ hEq => Finset.disjoint_left.mp hDisjDP (hEq ▸ sec0.hCoreDeep r.castSucc) (sec1.hPocketsSub rC hsM), fun hM => Finset.disjoint_left.mp hpart.2.2.1 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hM⟩) (Finset.mem_biUnion.mpr ⟨rC, Finset.mem_univ _, hsM⟩)⟩)
        rw [hG0Z, add_zero] at hle0; exact hFinish hdel0 hdel1 (cutX := 0) (cutY := 0) (cut0 := 0) (cut1 := cutW) (by ring) (by rw [hLoc, add_zero]; exact hPX) (by rw [hLoc, add_zero]; exact hPY) (by rw [hLoc, add_zero]; exact hle0) (by rw [hLoc]; exact hle1)
      dsimp only [D2CutLocExact] at hCutLoc
      rcases hCutLoc with ⟨hsX, hlt, hLoc⟩ | ⟨hsY, hlt, hLoc⟩ |
        ⟨rC, hrPos, hsC, hlt, hLoc⟩ | ⟨rC, hrPos, hsC, hlt, hLoc⟩ |
        ⟨rC, hk, hsT, hlt, hLoc⟩ | ⟨rC, diag, hk, hsA, hlt, hLoc⟩ |
        ⟨rC, diag, hk, hsB, hlt, hLoc⟩ | ⟨rC, hk, hsT, hlt, hLoc⟩ |
        ⟨rC, diag, hk, hsA, hlt, hLoc⟩ | ⟨rC, diag, hk, hsB, hlt, hLoc⟩
      · have hPX := hPortX.2 rfl hsX.symm hlt
        have hPY := hPortY.1 (Or.inr fun _ => by rw [hsX]; exact bridge.pX_ne_pY.symm); rw [hPYGZ, add_zero] at hPY
        obtain ⟨del0, hdel0, hle0⟩ := hSec0.1 (Or.inr fun _ r =>
          ⟨fun hr hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp : bridge.pX ∈ _) (by rw [← hsX, ← hEq]; exact hIC0 r hr), fun hM => Finset.disjoint_left.mp hDisjDP (hsX ▸ hDeepX) (sec0.hPocketsSub r hM)⟩)
        obtain ⟨del1, hdel1, hle1⟩ := hSec1.1 (Or.inr fun _ r =>
          ⟨fun hr hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp : bridge.pX ∈ _) (by rw [← hsX, ← hEq]; exact hIC1 r hr), fun hM => Finset.disjoint_left.mp hDisjDP (hsX ▸ hDeepX) (sec1.hPocketsSub r hM)⟩)
        rw [hG0Z, add_zero] at hle0; rw [hG1Z, add_zero] at hle1; exact hFinish hdel0 hdel1 (cutX := cutW) (cutY := 0) (cut0 := 0) (cut1 := 0) (by ring) (by rw [hLoc]; exact hPX) (by rw [hLoc, add_zero]; exact hPY) (by rw [hLoc, add_zero]; exact hle0) (by rw [hLoc, add_zero]; exact hle1)
      · have hPY := hPortY.2 rfl hsY.symm hlt
        have hPX := hPortX.1 (Or.inr fun _ => by rw [hsY]; exact bridge.pX_ne_pY); rw [hPXGZ, add_zero] at hPX
        obtain ⟨del0, hdel0, hle0⟩ := hSec0.1 (Or.inr fun _ r =>
          ⟨fun hr hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp : bridge.pY ∈ _) (by rw [← hsY, ← hEq]; exact hIC0 r hr), fun hM => Finset.disjoint_left.mp hDisjDP (hsY ▸ hDeepY) (sec0.hPocketsSub r hM)⟩)
        obtain ⟨del1, hdel1, hle1⟩ := hSec1.1 (Or.inr fun _ r =>
          ⟨fun hr hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp : bridge.pY ∈ _) (by rw [← hsY, ← hEq]; exact hIC1 r hr), fun hM => Finset.disjoint_left.mp hDisjDP (hsY ▸ hDeepY) (sec1.hPocketsSub r hM)⟩)
        rw [hG0Z, add_zero] at hle0; rw [hG1Z, add_zero] at hle1; exact hFinish hdel0 hdel1 (cutX := 0) (cutY := cutW) (cut0 := 0) (cut1 := 0) (by ring) (by rw [hLoc, add_zero]; exact hPX) (by rw [hLoc]; exact hPY) (by rw [hLoc, add_zero]; exact hle0) (by rw [hLoc, add_zero]; exact hle1)
      · have hPX := hPortX.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp : bridge.pX ∈ _) (by rw [hEq, hsC]; exact hIC0 rC hrPos)); have hPY := hPortY.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp : bridge.pY ∈ _) (by rw [hEq, hsC]; exact hIC0 rC hrPos)); rw [hPXGZ, add_zero] at hPX; rw [hPYGZ, add_zero] at hPY
        obtain ⟨st, hst, hstT, _, hstG, _, _⟩ := walkNode_prevO_eq cert bi b false S.a0 _ _ sec0.haEq sec0.haGe2 sec0.hGEnd sec0.hGInt sec0.hChValid sec0.hWalkL sec0.hWalkE rC.val hrPos rC.isLt
        have hStG : st.gCur = physicalEffFan D hT hCore hBnd (S.core0 rC.castSucc) := by
          rw [hstG]; dsimp only [sec0, d2SecCtx0, physGNxt0]; rw [show (⟨rC.val - 1, by omega⟩ : Fin S.a0).succ = rC.castSucc from Fin.ext (by simp; omega)]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_core cert bi b false st (physGNxt0 D hT S hCore hBnd rC) (physCh0 D hT S hCore hPockets hBnd rC) he1 (by omega) (by rw [hStG, ← hsC]; exact aCut.isLt)
        have hws : walkStepSpec cert bi cert.bucketDPs[bi].bucket false sec0.a sec0.gNxt sec0.ch rC = buildD2StepSpec cert bi b false (.mid st) (physGNxt0 D hT S hCore hBnd rC)
              (physCh0 D hT S hCore hPockets hBnd rC) := by
          unfold walkStepSpec; dsimp only [b, bktDP, sec0, d2SecCtx0] at hst ⊢; rw [hst]
        obtain ⟨del0, hdel0, hle0⟩ := hSec0.2 rfl rC _ hlt (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (fun r hr => ⟨fun _ hEq => hr (Fin.castSucc_inj.mp (S.core0_inj (hEq.trans hsC))), fun hM => Finset.disjoint_left.mp hDisjDP (hsC ▸ sec0.hCoreDeep rC.castSucc) (sec0.hPocketsSub r hM)⟩) (Or.inl ⟨hrPos, hsC, rfl⟩)
        obtain ⟨del1, hdel1, hle1⟩ := hSec1.1 (Or.inr fun _ r =>
          ⟨fun hr hEq => Finset.disjoint_left.mp S.internalCore0_disjoint_internalCore1 (hsC ▸ hIC0 rC hrPos) (hEq ▸ hIC1 r hr), fun hM => Finset.disjoint_left.mp hDisjDP (hsC ▸ sec0.hCoreDeep rC.castSucc) (sec1.hPocketsSub r hM)⟩)
        rw [hG1Z, add_zero] at hle1; exact hFinish hdel0 hdel1 (cutX := 0) (cutY := 0) (cut0 := cutW) (cut1 := 0) (by ring) (by rw [hLoc, add_zero]; exact hPX) (by rw [hLoc, add_zero]; exact hPY) (by rw [hLoc]; exact hle0) (by rw [hLoc, add_zero]; exact hle1)
      · have hPX := hPortX.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp : bridge.pX ∈ _) (by rw [hEq, hsC]; exact hIC1 rC hrPos)); have hPY := hPortY.1 (Or.inr fun _ hEq => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp : bridge.pY ∈ _) (by rw [hEq, hsC]; exact hIC1 rC hrPos)); rw [hPXGZ, add_zero] at hPX; rw [hPYGZ, add_zero] at hPY
        obtain ⟨st, hst, hstT, _, hstG, _, _⟩ := walkNode_prevO_eq cert bi b true S.a1 _ _ sec1.haEq sec1.haGe2 sec1.hGEnd sec1.hGInt sec1.hChValid sec1.hWalkL sec1.hWalkE rC.val hrPos rC.isLt
        have hStG : st.gCur = physicalEffFan D hT hCore hBnd (S.core1 rC.castSucc) := by
          rw [hstG]; dsimp only [sec1, d2SecCtx1, physGNxt1]; rw [show (⟨rC.val - 1, by omega⟩ : Fin S.a1).succ = rC.castSucc from Fin.ext (by simp; omega)]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_core cert bi b true st (physGNxt1 D hT S hCore hBnd rC) (physCh1 D hT S hCore hPockets hBnd rC) he1 (by omega) (by rw [hStG, ← hsC]; exact aCut.isLt)
        have hws : walkStepSpec cert bi cert.bucketDPs[bi].bucket true sec1.a sec1.gNxt sec1.ch rC = buildD2StepSpec cert bi b true (.mid st) (physGNxt1 D hT S hCore hBnd rC)
              (physCh1 D hT S hCore hPockets hBnd rC) := by
          unfold walkStepSpec; dsimp only [b, bktDP, sec1, d2SecCtx1] at hst ⊢; rw [hst]
        obtain ⟨del1, hdel1, hle1⟩ := hSec1.2 rfl rC _ hlt (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (fun r hr => ⟨fun _ hEq => hr (Fin.castSucc_inj.mp (S.core1_inj (hEq.trans hsC))), fun hM => Finset.disjoint_left.mp hDisjDP (hsC ▸ sec1.hCoreDeep rC.castSucc) (sec1.hPocketsSub r hM)⟩) (Or.inl ⟨hrPos, hsC, rfl⟩)
        obtain ⟨del0, hdel0, hle0⟩ := hSec0.1 (Or.inr fun _ r =>
          ⟨fun hr hEq => Finset.disjoint_left.mp S.internalCore0_disjoint_internalCore1 (hEq ▸ hIC0 r hr) (hsC ▸ hIC1 rC hrPos), fun hM => Finset.disjoint_left.mp hDisjDP (hsC ▸ sec1.hCoreDeep rC.castSucc) (sec0.hPocketsSub r hM)⟩)
        rw [hG0Z, add_zero] at hle0; exact hFinish hdel0 hdel1 (cutX := 0) (cutY := 0) (cut0 := 0) (cut1 := cutW) (by ring) (by rw [hLoc, add_zero]; exact hPX) (by rw [hLoc, add_zero]; exact hPY) (by rw [hLoc, add_zero]; exact hle0) (by rw [hLoc]; exact hle1)
      · let gT := physicalEffFan D hT hCore hBnd (rm0 rC).tipA; let src := walkNode cert bi b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) rC.val (Nat.le_of_lt rC.isLt)
        have hch : physCh0 D hT S hCore hPockets hBnd rC = .c4 gT := by unfold physCh0 physStepChoice; simp [hk, gT, rm0]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_c4 cert bi b false src (physGNxt0 D hT S hCore hBnd rC) gT he1 (by dsimp only [gT]; rw [← hsT]; exact aCut.isLt)
        have hws : sp0 rC = buildD2StepSpec cert bi b false src (physGNxt0 D hT S hCore hBnd rC) (.c4 gT) := by dsimp only [sp0, src]; unfold walkStepSpec; rw [hch]
        exact hCutP0 rC _ hlt (by rw [((g0 rC).c4_spec hk).2.1, ← ((rm0 rC).c4_rim hk).1, hsT]; simp [rm0]) hLoc (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (Or.inl ⟨hk, hsT, rfl⟩)
      · let gA := physicalEffFan D hT hCore hBnd (rm0 rC).tipA; let gB := physicalEffFan D hT hCore hBnd (rm0 rC).tipB; let src := walkNode cert bi b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) rC.val (Nat.le_of_lt rC.isLt)
        have hch : physCh0 D hT S hCore hPockets hBnd rC = .c6 diag gA gB := by unfold physCh0 physStepChoice; simp [hk, gA, gB, rm0]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_c6A cert bi b false src (physGNxt0 D hT S hCore hBnd rC) diag gA gB he1 (by dsimp only [gA]; rw [← hsA]; exact aCut.isLt)
        have hws : sp0 rC = buildD2StepSpec cert bi b false src (physGNxt0 D hT S hCore hBnd rC) (.c6 diag gA gB) := by dsimp only [sp0, src]; unfold walkStepSpec; rw [hch]
        exact hCutP0 rC _ hlt (by rw [((rm0 rC).c6_rim diag hk).2.2.2.1, hsA]; simp [rm0]) hLoc (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (Or.inr (Or.inl ⟨diag, hk, hsA, rfl⟩))
      · let gA := physicalEffFan D hT hCore hBnd (rm0 rC).tipA; let gB := physicalEffFan D hT hCore hBnd (rm0 rC).tipB; let src := walkNode cert bi b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) rC.val (Nat.le_of_lt rC.isLt)
        have hch : physCh0 D hT S hCore hPockets hBnd rC = .c6 diag gA gB := by unfold physCh0 physStepChoice; simp [hk, gA, gB, rm0]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_c6B cert bi b false src (physGNxt0 D hT S hCore hBnd rC) diag gA gB he1 (by dsimp only [gB]; rw [← hsB]; exact aCut.isLt)
        have hws : sp0 rC = buildD2StepSpec cert bi b false src (physGNxt0 D hT S hCore hBnd rC) (.c6 diag gA gB) := by dsimp only [sp0, src]; unfold walkStepSpec; rw [hch]
        exact hCutP0 rC _ hlt (by rw [((rm0 rC).c6_rim diag hk).2.2.2.1, hsB]; simp [rm0]) hLoc (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (Or.inr (Or.inr ⟨diag, hk, hsB, rfl⟩))
      · let gT := physicalEffFan D hT hCore hBnd (rm1 rC).tipA; let src := walkNode cert bi b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) rC.val (Nat.le_of_lt rC.isLt)
        have hch : physCh1 D hT S hCore hPockets hBnd rC = .c4 gT := by unfold physCh1 physStepChoice; simp [hk, gT, rm1]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_c4 cert bi b true src (physGNxt1 D hT S hCore hBnd rC) gT he1 (by dsimp only [gT]; rw [← hsT]; exact aCut.isLt)
        have hws : sp1 rC = buildD2StepSpec cert bi b true src (physGNxt1 D hT S hCore hBnd rC) (.c4 gT) := by dsimp only [sp1, src]; unfold walkStepSpec; rw [hch]
        exact hCutP1 rC _ hlt (by rw [((g1 rC).c4_spec hk).2.1, ← ((rm1 rC).c4_rim hk).1, hsT]; simp [rm1]) hLoc (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (Or.inl ⟨hk, hsT, rfl⟩)
      · let gA := physicalEffFan D hT hCore hBnd (rm1 rC).tipA; let gB := physicalEffFan D hT hCore hBnd (rm1 rC).tipB; let src := walkNode cert bi b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) rC.val (Nat.le_of_lt rC.isLt)
        have hch : physCh1 D hT S hCore hPockets hBnd rC = .c6 diag gA gB := by unfold physCh1 physStepChoice; simp [hk, gA, gB, rm1]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_c6A cert bi b true src (physGNxt1 D hT S hCore hBnd rC) diag gA gB he1 (by dsimp only [gA]; rw [← hsA]; exact aCut.isLt)
        have hws : sp1 rC = buildD2StepSpec cert bi b true src (physGNxt1 D hT S hCore hBnd rC) (.c6 diag gA gB) := by dsimp only [sp1, src]; unfold walkStepSpec; rw [hch]
        exact hCutP1 rC _ hlt (by rw [((rm1 rC).c6_rim diag hk).2.2.2.1, hsA]; simp [rm1]) hLoc (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (Or.inr (Or.inl ⟨diag, hk, hsA, rfl⟩))
      · let gA := physicalEffFan D hT hCore hBnd (rm1 rC).tipA; let gB := physicalEffFan D hT hCore hBnd (rm1 rC).tipB; let src := walkNode cert bi b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) rC.val (Nat.le_of_lt rC.isLt)
        have hch : physCh1 D hT S hCore hPockets hBnd rC = .c6 diag gA gB := by unfold physCh1 physStepChoice; simp [hk, gA, gB, rm1]
        obtain ⟨_, _, hfR, hbR⟩ := buildD2StepSpec_cutOpt_of_c6B cert bi b true src (physGNxt1 D hT S hCore hBnd rC) diag gA gB he1 (by dsimp only [gB]; rw [← hsB]; exact aCut.isLt)
        have hws : sp1 rC = buildD2StepSpec cert bi b true src (physGNxt1 D hT S hCore hBnd rC) (.c6 diag gA gB) := by dsimp only [sp1, src]; unfold walkStepSpec; rw [hch]
        exact hCutP1 rC _ hlt (by rw [((rm1 rC).c6_rim diag hk).2.2.2.1, hsB]; simp [rm1]) hLoc (by simpa only [hws] using hfR) (by simpa only [hws] using hbR) (Or.inr (Or.inr ⟨diag, hk, hsB, rfl⟩))
  exact ⟨{ W := ctx.W
           hpsi := fun k => by rw [ctx.hWwL k, ctx.hWwR (ownerPrev D k)]; norm_num
           oracleCert := oc
           delaunaySlack := hMain.choose
           eq78Slack := hMain.choose_spec.choose
           delaunaySlack_nonneg := hMain.choose_spec.choose_spec.1
           eq78Slack_nonneg := hMain.choose_spec.choose_spec.2.1
           partition_atom_le := hMain.choose_spec.choose_spec.2.2 }⟩

/-- **K2 Oracle Matching Hook (general sector-data form)**:
constructs `D2OracleMatchesPhysical` for ANY `S: TwoDeepSectorData D bridge`. -/
noncomputable def d2OracleMatchesPhysical_of_certifiedK2_of_data (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert) (O : D2CertifiedK2Oracle cert) (hOMatch : D2OracleMatchesGenerator cert hGen O) (hCert : checkD2Bundle cert = true) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket)
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 3 ≤ cert.gMinMax → ∃ s ∈ ShellSites D, cert.gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    D2OracleMatchesPhysical D cert (cert.bucketDPs[bi]'hbi) (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd) (d2GeneratedTransitionsContain_of_complete_of_data D hT hReg S hCore hPockets hBnd
        cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite) :=
  Classical.choice (d2OracleMatchesPhysical_of_certifiedK2_of_data_exists D hT hReg S hCore hPockets hBnd cert hGen O hOMatch hCert bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite)

/-- **Primary Hook 2 (`d2OracleMatchesPhysical_of_certifiedK2`)**:
specialized to `extractD2PhysicalSectorTrace` (`TwoDeepSectorData.ofBridge D bridge`). -/
noncomputable def d2OracleMatchesPhysical_of_certifiedK2 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (cert : D2BundleCert) (hGen : D2BundleGeneratorComplete cert)
    (O : D2CertifiedK2Oracle cert) (hOMatch : D2OracleMatchesGenerator cert hGen O) (hCert : checkD2Bundle cert = true) (bi : Nat) (hbi : bi < cert.bucketDPs.size) (hB : cert.B = D.B) (he1 : cert.e1Flag = e1Flag) (hbkt : (cert.bucketDPs[bi]'hbi).bucket = (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd).layout.toBucket)
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.gMaxTip) (hC4 : cert.allowC4 = false → singlePocketCount D = 0) (hC6 : cert.allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 3 ≤ cert.gMinMax → ∃ s ∈ ShellSites D, cert.gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    D2OracleMatchesPhysical D cert (cert.bucketDPs[bi]'hbi) (extractD2PhysicalSectorTrace D hT hReg bridge hCore hPockets hBnd) (d2GeneratedTransitionsContain_of_complete D hT hReg bridge hCore hPockets hBnd
        cert hGen bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite) :=
  d2OracleMatchesPhysical_of_certifiedK2_of_data D hT hReg (TwoDeepSectorData.ofBridge D bridge) hCore hPockets hBnd cert hGen O hOMatch hCert bi hbi hB he1 hbkt hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite

/-! ## Section 5: End-to-End Exclusion (`d2_adjacent_excluded_of_complete_k2_bundles`) -/

private theorem physicalEffFan_le_fanDegree_add (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (s : Fin D.m) :
    physicalEffFan D hT hCore hBnd s ≤ fanDegree D s + (if e1Flag then 1 else 0) := by
  cases e1Flag with
  | false => simp [physicalEffFan]
  | true => simp only [physicalEffFan, ↓reduceIte]; split_ifs <;> omega

private theorem bucket_hMinMax_of_site (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {gMaxCore gMaxTip gMinMax : Nat}
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ gMaxTip) (hMinMaxSite : 0 < gMinMax → ∃ s ∈ ShellSites D, gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
    (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
    (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
    (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
    (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip) := by
  intro L; by_cases h0 : gMinMax = 0
  · exact Or.inl h0
  · obtain ⟨s, hsSh, hsGe⟩ := hMinMaxSite (Nat.pos_of_ne_zero h0)
    have hEffX : physicalEffFan D hT hCore hBnd bridge.pX ≤ L.gXEff := by
      unfold PhysicalD2SectorLayout.gXEff physicalEffFan
      cases e1Flag with
      | false => exact Nat.le_add_right _ _
      | true =>
        change fanDegree D bridge.pX + (if bridge.pX = _ then 1 else 0) ≤ fanDegree D bridge.pX + (if some (classifyCutRegion S L.pockets0 _) = some .portX then 1 else 0)
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2; unfold classifyCutRegion; simp [h1.symm]
        · omega
        · exact le_rfl
    have hEffY : physicalEffFan D hT hCore hBnd bridge.pY ≤ L.gYEff := by
      unfold PhysicalD2SectorLayout.gYEff physicalEffFan
      cases e1Flag with
      | false => exact Nat.le_add_right _ _
      | true =>
        change fanDegree D bridge.pY + (if bridge.pY = _ then 1 else 0) ≤ fanDegree D bridge.pY + (if some (classifyCutRegion S L.pockets0 _) = some .portY then 1 else 0)
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2; unfold classifyCutRegion; simp [h1.symm, bridge.pX_ne_pY.symm]
        · omega
        · exact le_rfl
    have hEffL0 : ∀ u ∈ S.internalCore0 ∪ L.pockets0, physicalEffFan D hT hCore hBnd u ≤ L.L0 := fun u hu => by
      have hBase : fanDegree D u ≤ (∑ w ∈ S.internalCore0, fanDegree D w) + (∑ w ∈ L.pockets0, fanDegree D w) := by
        rcases Finset.mem_union.mp hu with h | h
        · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h) (Nat.le_add_right _ _)
        · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h) (Nat.le_add_left _ _)
      unfold PhysicalD2SectorLayout.L0 physicalEffFan
      cases e1Flag with
      | false => exact le_trans hBase (Nat.le_add_right _ _)
      | true =>
        change fanDegree D u + (if u = _ then 1 else 0) ≤ _ + _ + (if some (classifyCutRegion S L.pockets0 _) = some .sec0 then 1 else 0)
        split_ifs with h1 h2
        · omega
        · exfalso; apply h2; unfold classifyCutRegion
          have huNotX : u ≠ bridge.pX := fun h => by
            rcases Finset.mem_union.mp hu with hM | hM
            · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp) (h ▸ hM)
            · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2) (a := bridge.pX) (by rw [S.deepShellSites_eq_union]; simp) (by rw [← L.pockets_union]; exact Finset.mem_union_left _ (h ▸ hM))
          have huNotY : u ≠ bridge.pY := fun h => by
            rcases Finset.mem_union.mp hu with hM | hM
            · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp) (h ▸ hM)
            · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2) (a := bridge.pY) (by rw [S.deepShellSites_eq_union]; simp) (by rw [← L.pockets_union]; exact Finset.mem_union_left _ (h ▸ hM))
          rw [← h1]; simp [huNotX, huNotY, Finset.mem_union.mp hu]
        · omega
        · omega
    have hEffL1 : ∀ u ∈ S.internalCore1 ∪ L.pockets1, physicalEffFan D hT hCore hBnd u ≤ L.L1 := fun u hu => by
      have hBase : fanDegree D u ≤ (∑ w ∈ S.internalCore1, fanDegree D w) + (∑ w ∈ L.pockets1, fanDegree D w) := by
        rcases Finset.mem_union.mp hu with h | h
        · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h) (Nat.le_add_right _ _)
        · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h) (Nat.le_add_left _ _)
      unfold PhysicalD2SectorLayout.L1 physicalEffFan
      cases e1Flag with
      | false => exact le_trans hBase (Nat.le_add_right _ _)
      | true =>
        change fanDegree D u + (if u = _ then 1 else 0) ≤ _ + _ + (if some (classifyCutRegion S L.pockets0 _) = some .sec1 then 1 else 0)
        split_ifs with h1 h2
        · omega
        · exfalso; apply h2; unfold classifyCutRegion
          have huNotX : u ≠ bridge.pX := fun h => by
            rcases Finset.mem_union.mp hu with hM | hM
            · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp) (h ▸ hM)
            · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2) (a := bridge.pX) (by rw [S.deepShellSites_eq_union]; simp) (by rw [← L.pockets_union]; exact Finset.mem_union_right _ (h ▸ hM))
          have huNotY : u ≠ bridge.pY := fun h => by
            rcases Finset.mem_union.mp hu with hM | hM
            · exact Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp) (h ▸ hM)
            · exact (Finset.disjoint_left.mp S.shellSites_eq_union.2) (a := bridge.pY) (by rw [S.deepShellSites_eq_union]; simp) (by rw [← L.pockets_union]; exact Finset.mem_union_right _ (h ▸ hM))
          have huNot0 : u ∉ S.internalCore0 ∧ u ∉ L.pockets0 := by
            rcases Finset.mem_union.mp hu with hM | hM
            · exact ⟨fun h0 => Finset.disjoint_left.mp S.internalCore0_disjoint_internalCore1 h0 hM, fun h0 => (Finset.disjoint_left.mp S.shellSites_eq_union.2) (a := u) (by rw [S.deepShellSites_eq_union]; simp [hM]) (by rw [← L.pockets_union]; exact Finset.mem_union_left _ h0)⟩
            · exact ⟨fun h0 => (Finset.disjoint_left.mp S.shellSites_eq_union.2) (a := u) (by rw [S.deepShellSites_eq_union]; simp [h0]) (by rw [← L.pockets_union]; exact Finset.mem_union_right _ hM), fun h0 => Finset.disjoint_left.mp L.pockets_disj h0 hM⟩
          rw [← h1]; simp [huNotX, huNotY, huNot0.1, huNot0.2]
        · omega
        · omega
    obtain ⟨hun, _⟩ := S.shellSites_eq_union; rw [hun, ← L.pockets_union] at hsSh; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsSh
    rcases hsSh with (((rfl | rfl) | hIC0) | hIC1) | (hP0 | hP1)
    · exact Or.inr (Or.inl (le_trans hsGe hEffX))
    · exact Or.inr (Or.inr (Or.inl (le_trans hsGe hEffY)))
    · have hsD : s ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hIC0]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S.a0_ge_two, le_trans hsGe (hEffL0 s (Finset.mem_union_left _ hIC0)), le_trans hsGe (hgMaxCore s hsD)⟩)))
    · have hsD : s ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hIC1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨S.a1_ge_two, le_trans hsGe (hEffL1 s (Finset.mem_union_left _ hIC1)), le_trans hsGe (hgMaxCore s hsD)⟩))))
    · have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_left _ hP0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_pos.mpr ⟨s, hP0⟩, le_trans hsGe (hEffL0 s (Finset.mem_union_right _ hP0)), le_trans hsGe (hgMaxTip s hsP)⟩)))))
    · have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_right _ hP1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Finset.card_pos.mpr ⟨s, hP1⟩, le_trans hsGe (hEffL1 s (Finset.mem_union_right _ hP1)), le_trans hsGe (hgMaxTip s hsP)⟩)))))

/-- **Complement-Bundle End-to-End Adjacent `d = 2` Exclusion**:
eliminates ALL `D2GeneratedTransitionsContain` and `D2OracleMatchesPhysical` hypotheses
in favor of `D2BundleGeneratorComplete` + `D2CertifiedK2Oracle` + `D2OracleMatchesGenerator`. -/
theorem d2_adjacent_excluded_of_complete_k2_complement_bundles (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {bkts : Array D2Bucket} {bundles : List D2BundleCert} {excl : List D2Bucket} (hEnum : enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6 (if e1Flag then 1 else 0) 1 = some bkts) (hCov : checkD2FamilyComplement bkts.toList bundles excl = true) (hAllBundles : bundles.all checkD2Bundle = true) (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip) (hC4 : allowC4 = false → singlePocketCount D = 0) (hC6 : allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 0 < gMinMax → ∃ s ∈ ShellSites D, gMinMax ≤ physicalEffFan D hT hCore hBnd s) (hCertParams : ∀ cert ∈ bundles,
      cert.B = D.B ∧ cert.e1Flag = e1Flag ∧
      cert.gMaxCore = gMaxCore ∧ cert.gMaxTip = gMaxTip ∧
      cert.gMinMax = gMinMax ∧ cert.allowC4 = allowC4 ∧ cert.allowC6 = allowC6)
    (hComplete : ∀ cert ∈ bundles, ∃ (hGen : D2BundleGeneratorComplete cert) (O : D2CertifiedK2Oracle cert), D2OracleMatchesGenerator cert hGen O) (hExcl : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
      trace'.layout.toBucket.isCanonical = true →
      trace'.layout.toBucket ∈ excl → False) : False := by
  have hgC : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ gMaxCore := fun s hs =>
    le_trans (physicalEffFan_le_fanDegree_add D hT hCore hBnd s) (hgMaxCore s hs)
  have hgT : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ gMaxTip := fun s hs =>
    le_trans (physicalEffFan_le_fanDegree_add D hT hCore hBnd s) (hgMaxTip s hs)
  have hMinMax := bucket_hMinMax_of_site D hT hReg (TwoDeepSectorData.ofBridge D bridge) hCore hPockets hBnd hgC hgT hMinMaxSite
  exact d2_adjacent_excluded_of_generated_complement_bundles D hT hReg bridge hCore hPockets hBnd hEnum hCov hAllBundles hPairMem hgMaxCore hgMaxTip hC4 hC6 hMinMax (fun bridge' S' hCan =>
      ⟨fun cert hcert bktDP hbktMem hbktEq => by
        obtain ⟨hGen, O, hOMatch⟩ := hComplete cert hcert; obtain ⟨hB, he1, hgMC, hgMT, hgMM, hAC4, hAC6⟩ := hCertParams cert hcert; obtain ⟨bi, hbi, hbEq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hbktMem); subst hbEq; have hCert : checkD2Bundle cert = true := List.all_eq_true.mp hAllBundles cert hcert
        refine ⟨d2GeneratedTransitionsContain_of_complete_of_data D hT hReg S' hCore hPockets hBnd cert hGen bi hbi hB he1 hbktEq (hgMC ▸ hgC) (hgMT ▸ hgT) (hAC4 ▸ hC4) (hAC6 ▸ hC6) (fun h3 => hgMM ▸ hMinMaxSite (by omega)), ⟨d2OracleMatchesPhysical_of_certifiedK2_of_data D hT hReg S' hCore hPockets hBnd cert hGen O hOMatch hCert bi hbi hB he1 hbktEq (hgMC ▸ hgC) (hgMT ▸ hgT)
            (hAC4 ▸ hC4) (hAC6 ▸ hC6) (fun h3 => hgMM ▸ hMinMaxSite (by omega))⟩⟩,
       hExcl bridge' S' hCan⟩)

/-- **End-to-End Adjacent `d = 2` Exclusion (`d2_adjacent_excluded_of_complete_k2_bundles`)**:
eliminates ALL `D2GeneratedTransitionsContain` and `D2OracleMatchesPhysical` hypotheses,
requiring ONLY `D2BundleGeneratorComplete` + `D2CertifiedK2Oracle` + `D2OracleMatchesGenerator`
on each bundle in `bundles`. -/
theorem d2_adjacent_excluded_of_complete_k2_bundles (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) (bridge : TwoDeepBridge D) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {bkts : Array D2Bucket} {bundles : List D2BundleCert} (hEnum : enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6 (if e1Flag then 1 else 0) 1 = some bkts) (hPart : checkD2BundlePartition bkts.toList bundles = true) (hAllBundles : bundles.all checkD2Bundle = true) (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip) (hC4 : allowC4 = false → singlePocketCount D = 0) (hC6 : allowC6 = false → doublePocketCount D = 0) (hMinMaxSite : 0 < gMinMax → ∃ s ∈ ShellSites D, gMinMax ≤ physicalEffFan D hT hCore hBnd s) (hCertParams : ∀ cert ∈ bundles,
      cert.B = D.B ∧ cert.e1Flag = e1Flag ∧
      cert.gMaxCore = gMaxCore ∧ cert.gMaxTip = gMaxTip ∧
      cert.gMinMax = gMinMax ∧ cert.allowC4 = allowC4 ∧ cert.allowC6 = allowC6)
    (hComplete : ∀ cert ∈ bundles, ∃ (hGen : D2BundleGeneratorComplete cert) (O : D2CertifiedK2Oracle cert), D2OracleMatchesGenerator cert hGen O) : False :=
  d2_adjacent_excluded_of_complete_k2_complement_bundles D hT hReg bridge hCore hPockets hBnd hEnum (by
      unfold checkD2FamilyComplement; unfold checkD2BundlePartition at hPart; simp only [List.all_eq_true, Bool.or_eq_true] at hPart ⊢
      exact fun b hb => Or.inl (hPart b hb))
    hAllBundles hPairMem hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite hCertParams hComplete
    (excl := []) (fun _ _ _ h => List.not_mem_nil h)

end

end DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
