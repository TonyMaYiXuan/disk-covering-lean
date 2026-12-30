module

public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Residual.FlowDuality.Realization
public import DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
import Mathlib.Tactic

@[expose] public section

/-!
Unified physical K2-oracle adapter from any prepared strict 30-disk competitor
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`) across all three
forward realization backends (`K4ForwardRealization`, `Frontend.SkeletonForward`,
and `TwoDeep.ForwardRealization`):

1. **Unified Certified K2 Slot & Oracle Abstraction (`K2SlotCert`, `CertifiedK2Oracle`)**:
   - Represents certified integer upper bounds at fixed scale `S = 2^64` for every
     K2 primitive family:
     * Delaunay face capacities (`FaceSpec`, `K2FaceCert`),
     * ordinary boundary arcs (`BoundarySpec`, `C_ij`, `K2BoundaryCert`),
     * single-ear 1-skip cut chords (`CutChordSpec`, `D_cut`),
     * quadrilateral 2-skip caps (`QuadCapSpec`, `C_e2`),
     * degree-4 attached-leaf chords (`LeafChordSpec`, `C_leaf`, `r ∈ {2, 3}`),
     * virtual leaf pad triangles (`PadParams` / `PadSpec`, `T_pad`, CCW and CW, `K2PadCert`),
     * and Eq. (8) `sin²(d / 2)` chord minorants (`K2Eq8Cert`).
   - Instantiated uniformly from explicit `BoxTree` certificates (`checkFaceTree`,
     `checkBoundaryTree`, `checkPadTree`), adaptive subdivision (`autoCheckFace`,
     `autoCheckBoundary`, `autoCheckPad`), `CoordinateMVT.checkEq8Interval` /
     `checkD2Eq8Row`, OR ANY proved-sound fast evaluator via
     `CertifiedK2Oracle.ofFastEvaluators`.
   - Transfers unconditionally to physical Voronoi faces (under ALL 6 vertex
     permutations via `FaceVertexAlignment`), boundary arcs, cut chords, quad
     caps, leaf chords, virtual leaf pads, and Eq. (7)-(8) midpoint cuts on `D`.

2. **Flow-Duality Backend (`K4ForwardRealization` & `FlowAndDPRealization`)**:
   - Automatically constructs concrete `PhysicalFaceSlot`, `PhysicalBoundarySlot`
     (across all 6 `K4ExcisionBlock` variants: ordinary, single-ear, forward/backward
     quad cap, degree-4 leaf, and ear-adjacent `cut_mult = 4` leaf), and
     `PhysicalPadSlot` instances directly from raw `D` and `E: K4ExcisedComplex`.
   - Exports `k4CertifiedSlotOracle_of_cover: K4CertifiedSlotOracle D cert E P`
     and the evaluator-agnostic `k4PhysicalOracleCert_of_cover: K4PhysicalOracleCert D cert`
     (supporting both `BoxTree`/`autoCheck` and any proved-sound fast evaluator).

3. **Fixed-Skeleton Cyclic DP & Direct Physical-Price Leaf Backend (`Frontend.SkeletonForward`)**:
   - Explicitly builds `physLeafFaceSpec` and `physLeafBndSpec` matching
     `physTriFaceWeight` and `physTriBndWeight`, discharging `hFaceK2` and `hBndK2`
     of `Frontend.SkeletonForward.phys_leaf_forward_excluded_of_cover` via
     `physLeaf_faceK2_of_cover` and `physLeaf_bndK2_of_cover`.
   - Exports `k301_k2Oracle_of_cover` and `k301_excisedEar_k2Oracle_of_cover`
     discharging `PhysicalFaceBound` and `PhysicalBndBound` (including `D_cut`
     cut-chord adjacency from `isRawOOOEars D kEar`), plus evaluator-agnostic
     `fixed_skeleton_excluded_of_certifiedK2` and `phys_leaf_excluded_of_certifiedK2`.

4. **Two-Deep Sector DP & Eq. (7)-(8) Backend (`TwoDeep.ForwardRealization`)**:
   - Exports `d2_k2Oracle_of_cover: D2PhysicalOracleCert D cert` (evaluator-agnostic:
     accepts both `BoxTree`/`autoCheck` and any proved-sound fast evaluator)
     together with pointwise dominance on all surviving faces, ordinary boundary
     edges, and excised single-ear cut chords.
   - Discharges `D2Eq8Row` / `D2GamEntry` midpoint-cut nonnegativity and boundary
     cycle Eq. (8) bounds directly from `checkD2Bundle cert = true` or semantic
     `K2Eq8Cert`, and combines them into `D2PhysicalBinding.real_decomposition`.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledPolarGap scaled_owner_length_pos
   lemma_B1_radial_band lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT
  (Box1 Box2 Box3 BoxTree sinHalfSq checkEq8Interval checkEq8Interval_sound)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS
   checkBoundaryTree autoCheckBoundary checkBoundaryTree_sound autoCheckBoundary_sound
   chordSq_eq_cos sampleCijSpecU30 sampleCijSpecU30_certified splitDeltaTree)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj PadSpec PadDomain padObj
   checkFaceTree autoCheckFace checkFaceTree_sound autoCheckFace_sound
   checkPadTree autoCheckPad checkPadTree_sound autoCheckPad_sound
   pureAreaFaceSpec pureAreaFaceSpec_certified)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   isRawOOOEars isForwardQuadCap isBackwardQuadCap)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 Q0_eq_u30_frac ownerStep ownerPrev IsSymmetricFaceSpec
   boundaryEdgeWeight physicalTriangleWeight physicalFaceWeight physicalPadWeight
   physicalBoundaryWeight_eq_boundaryObj ordinary_boundary_domain cut_chord_boundary_domain
   chain_polar_span_eq physicalTriangleWeight_eq_faceObj exists_sorted_faceDomain
   physical_pad_domain physicalPadWeight_eq_padObj
   scaled_voronoiAdjacent_sqDist_lt scaled_voronoiAdjacent_length_lt scaled_two_step_sqDist_lt
   sqDist_div_U_sq_eq_chordSq
   GlobalDualWeights dualFaceWeight dualBoundaryWeight
   dualFaceWeight_eq_physicalFaceWeight dualBoundaryWeight_eq_boundaryEdgeWeight
   global_telescoping_nonneg)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4SliceCert K4OracleValid)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2Eq8Row D2GamEntry D2SectorTrans D2EndpointFan D2JoinSpec
   D2BucketDP D2BundleCert D2OracleValid
   checkD2Eq8Row checkD2Eq8Row_sound checkD2GamEntry checkD2Bundle
   eq78_cauchy_midpoint_bound)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DPFilterSpec DPState TableTermSpec DPTransEdge FixedSkeletonDPCert
   checkFixedSkeletonDP K3OracleValid evalTableTermReal FixedSkeletonDPRealization
   fixed_skeleton_dp_excluded PhysWordTri PhysLeafCert checkPhysEdgeBalance
   decodePhysVecs checkPhysWord checkPhysLeaf PhysLeafRealization phys_leaf_excluded)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (finsetSupOr le_finsetSupOr finsetSupOr_le
   PhysicalFaceSlot PhysicalBoundarySlot PadParams PhysicalPadSlot
   K4PhysicalOracleCert D2PhysicalOracleCert TwoDeepBridge)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (ear_face_structure ownerStep_two_ownerPrev dualCutBoundaryWeight
   dualCutBoundaryWeight_eq_boundaryEdgeWeight excisedPsiCoeff
   excised_ear_telescoping_nonneg oracleBoundVal k3OracleValid_of_oracleBoundVal
   PhysicalFaceBound PhysicalBndBound allTableFaceIdxs allTableBndIdxs allTablePiAngleNum
   sum_evalTableTermReal_eq_flattened physTriFaceWeight physTriBndWeight
   physTri_telescoping_conservation)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (dualStepBoundaryWeight dualStepBoundaryWeight_eq_boundaryEdgeWeight
   forwardQuadCap_excision backwardQuadCap_excision
   PhysicalLeaf4 eq17LeftWeight eq17RightWeight K4ExcisionBlock K4ExcisedComplex
   K4DualPriceData buildK4GlobalDualWeights K4CertifiedSlotOracle)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (boundary_arc_sinHalfSq_eq apollonius_midpoint_sqDist d2_bridge_midpoint_eq78_nonneg
   d2_boundary_cycle_eq8_of_residual checkD2Bundle_extract
   evalD2StepReal evalD2EndpointFanReal D2CutPlacement attachCutAt
   D2PhysicalBinding real_decomposition_of_cut_slacks)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (physEdgeSqW physEdgeLenW physTriFaceWeight_eq_physicalFaceWeight
   physTriBndWeight_eq_boundaryEdgeWeight_of_phys
   physicalFaceBound_of_dualFaceWeight_tree physicalFaceBound_of_dualFaceWeight_auto
   physicalBndBound_of_dualBoundaryWeight_tree physicalBndBound_of_dualBoundaryWeight_auto
   physicalBndBound_of_dualCutBoundaryWeight_tree physicalBndBound_of_dualCutBoundaryWeight_auto)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic
  (cross sqNorm length length_nonneg length_sq length_vsub_swap vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_symm)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid directedEdges)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Unified Certified K2 Slot & Oracle Abstraction -/

/-- Certified semantic upper bound for a Delaunay face specification `sp: FaceSpec`
at scale `S = 2^64`: holds for explicit `BoxTree 2` certificates, adaptive
subdivision (`autoCheckFace`), or any proved-sound fast face evaluator. -/
structure K2FaceCert (sp : FaceSpec) (boundRaw : Int) : Prop where
  hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp
  hsound : ∀ {ρ t0 t1 t2 : ℝ},
    FaceDomain sp.ordered ρ t0 t1 t2 →
    faceObj sp ρ t0 t1 t2 ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Construct `K2FaceCert` from an explicit `BoxTree 2` face certificate. -/
theorem K2FaceCert.ofCheckTree {sp : FaceSpec} {boundRaw : Int} {t : BoxTree 2}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : checkFaceTree sp boundRaw t = true) :
    K2FaceCert sp boundRaw :=
  ⟨hord, fun hdom => checkFaceTree_sound hcert hdom⟩

/-- Construct `K2FaceCert` from an adaptive `autoCheckFace` certificate. -/
theorem K2FaceCert.ofAutoCheck {sp : FaceSpec} {boundRaw : Int} {depth : Nat}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : autoCheckFace sp boundRaw depth = true) :
    K2FaceCert sp boundRaw :=
  ⟨hord, fun hdom => autoCheckFace_sound hcert hdom⟩

/-- Construct `K2FaceCert` from ANY proved-sound fast face evaluator
`evalFace: FaceSpec → Int → Bool`. -/
theorem K2FaceCert.ofFastEval {evalFace : FaceSpec → Int → Bool}
    (hevalSound : ∀ sp b, evalFace sp b = true →
      ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
        faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ))
    {sp : FaceSpec} {boundRaw : Int}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : evalFace sp boundRaw = true) :
    K2FaceCert sp boundRaw :=
  ⟨hord, fun hdom => hevalSound sp boundRaw hcert hdom⟩

/-- Concrete `BoxTree`/`autoCheck` face certificate witness (compatible with
frozen structures requiring `checkFaceTree ∨ autoCheckFace`). -/
structure K2FaceBoxCert (sp : FaceSpec) (boundRaw : Int) : Prop where
  hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp
  hcert : (∃ t : BoxTree 2, checkFaceTree sp boundRaw t = true) ∨
    (∃ depth : Nat, autoCheckFace sp boundRaw depth = true)

theorem K2FaceBoxCert.toCert {sp : FaceSpec} {boundRaw : Int}
    (c : K2FaceBoxCert sp boundRaw) : K2FaceCert sp boundRaw := by
  rcases c.hcert with ⟨t, hc⟩ | ⟨d, hc⟩
  · exact K2FaceCert.ofCheckTree c.hord hc
  · exact K2FaceCert.ofAutoCheck c.hord hc

/-- Certified semantic upper bound for a boundary specification `sp: BoundarySpec`
at `N = 30` scale `Q0 = 1 / upperRadius` and fixed scale `S = 2^64`. -/
structure K2BoundaryCert (sp : BoundarySpec) (boundRaw : Int) : Prop where
  hQ : AtScaleU30 sp
  hsound : ∀ {si sj d etaI : ℝ},
    BoundaryDomain sp si sj d etaI →
    boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
      (boundRaw : ℝ) / (S : ℝ)

/-- Construct `K2BoundaryCert` from an explicit `BoxTree 3` boundary certificate. -/
theorem K2BoundaryCert.ofCheckTree {sp : BoundarySpec} {boundRaw : Int} {t : BoxTree 3}
    (hQ : AtScaleU30 sp) (hcert : checkBoundaryTree sp boundRaw t = true) :
    K2BoundaryCert sp boundRaw :=
  ⟨hQ, fun hdom => by
    have hb := checkBoundaryTree_sound hcert hdom
    have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
    dsimp only at hb
    rwa [hQs] at hb⟩

/-- Construct `K2BoundaryCert` from an adaptive `autoCheckBoundary` certificate. -/
theorem K2BoundaryCert.ofAutoCheck {sp : BoundarySpec} {boundRaw : Int} {depth : Nat}
    (hQ : AtScaleU30 sp) (hcert : autoCheckBoundary sp boundRaw depth = true) :
    K2BoundaryCert sp boundRaw :=
  ⟨hQ, fun hdom => by
    have hb := autoCheckBoundary_sound hcert hdom
    have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
    dsimp only at hb
    rwa [hQs] at hb⟩

/-- Construct `K2BoundaryCert` from ANY proved-sound fast boundary evaluator
`evalBnd: BoundarySpec → Int → Bool`. -/
theorem K2BoundaryCert.ofFastEval {evalBnd : BoundarySpec → Int → Bool}
    (hevalSound : ∀ sp b, AtScaleU30 sp → evalBnd sp b = true →
      ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
        boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
          (b : ℝ) / (S : ℝ))
    {sp : BoundarySpec} {boundRaw : Int}
    (hQ : AtScaleU30 sp) (hcert : evalBnd sp boundRaw = true) :
    K2BoundaryCert sp boundRaw :=
  ⟨hQ, fun hdom => hevalSound sp boundRaw hQ hcert hdom⟩

/-- Concrete `BoxTree`/`autoCheck` boundary certificate witness. -/
structure K2BoundaryBoxCert (sp : BoundarySpec) (boundRaw : Int) : Prop where
  hQ : AtScaleU30 sp
  hcert : (∃ t : BoxTree 3, checkBoundaryTree sp boundRaw t = true) ∨
    (∃ depth : Nat, autoCheckBoundary sp boundRaw depth = true)

theorem K2BoundaryBoxCert.toCert {sp : BoundarySpec} {boundRaw : Int}
    (c : K2BoundaryBoxCert sp boundRaw) : K2BoundaryCert sp boundRaw := by
  rcases c.hcert with ⟨t, hc⟩ | ⟨d, hc⟩
  · exact K2BoundaryCert.ofCheckTree c.hQ hc
  · exact K2BoundaryCert.ofAutoCheck c.hQ hc

/-- Typed 1-skip single-ear cut-chord specification (`D_cut`: `r = 2`,
`enforceLo = false`, `2 ≤ cutMult`, `4 ≤ lMaxSq`, at scale `Q0`). -/
structure CutChordSpec where
  sp : BoundarySpec
  hQ : AtScaleU30 sp
  henf : sp.enforceLo = false
  hcm : 2 ≤ sp.cutMult
  hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ)

/-- Typed 2-skip quadrilateral cap specification (`C_e2`: `r = 3`,
`enforceLo = false`, `4 ≤ cutMult`, `4 ≤ lMaxSq`, at scale `Q0`). -/
structure QuadCapSpec where
  sp : BoundarySpec
  hQ : AtScaleU30 sp
  henf : sp.enforceLo = false
  hcm : 4 ≤ sp.cutMult
  hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ)

/-- Typed degree-4 attached-leaf chord specification (`C_leaf`: `1 ≤ r ≤ 3`,
`enforceLo = false`, `2(r - 1) ≤ cutMult`, `16 ≤ lMaxSq`, at scale `Q0`). -/
structure LeafChordSpec where
  sp : BoundarySpec
  r : ℕ
  hr1 : 1 ≤ r
  hr3 : r ≤ 3
  hQ : AtScaleU30 sp
  henf : sp.enforceLo = false
  hcm : 2 * (r - 1) ≤ sp.cutMult
  hlmax : (16 : ℝ) ≤ (sp.lMaxSq : ℝ)

/-- Certified semantic upper bound for a virtual leaf pad triangle `T_pad`
(`PadParams`) covering both CCW (`ccw = true`) and CW (`ccw = false`) orientations. -/
structure K2PadCert (pp : PadParams) (boundRaw : Int) : Prop where
  hsoundCCW : ∀ {u v th thA : ℝ},
    PadDomain u v th thA →
    padObj (pp.toSpec true) u v th thA ≤ (boundRaw : ℝ) / (S : ℝ)
  hsoundCW : ∀ {u v th thA : ℝ},
    PadDomain u v th thA →
    padObj (pp.toSpec false) u v th thA ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Construct `K2PadCert` from explicit `BoxTree 3` CCW & CW pad certificates. -/
theorem K2PadCert.ofCheckTree {pp : PadParams} {boundRaw : Int} {tCCW tCW : BoxTree 3}
    (hCCW : checkPadTree (pp.toSpec true) boundRaw tCCW = true)
    (hCW : checkPadTree (pp.toSpec false) boundRaw tCW = true) :
    K2PadCert pp boundRaw :=
  ⟨fun hdom => checkPadTree_sound hCCW hdom, fun hdom => checkPadTree_sound hCW hdom⟩

/-- Construct `K2PadCert` from adaptive `autoCheckPad` CCW & CW pad certificates. -/
theorem K2PadCert.ofAutoCheck {pp : PadParams} {boundRaw : Int} {depth : Nat}
    (hCCW : autoCheckPad (pp.toSpec true) boundRaw depth = true)
    (hCW : autoCheckPad (pp.toSpec false) boundRaw depth = true) :
    K2PadCert pp boundRaw :=
  ⟨fun hdom => autoCheckPad_sound hCCW hdom, fun hdom => autoCheckPad_sound hCW hdom⟩

/-- Construct `K2PadCert` from ANY proved-sound fast pad evaluator
`evalPad: PadSpec → Int → Bool`. -/
theorem K2PadCert.ofFastEval {evalPad : PadSpec → Int → Bool}
    (hevalSound : ∀ sp b, evalPad sp b = true →
      ∀ {u v th thA : ℝ}, PadDomain u v th thA →
        padObj sp u v th thA ≤ (b : ℝ) / (S : ℝ))
    {pp : PadParams} {boundRaw : Int}
    (hCCW : evalPad (pp.toSpec true) boundRaw = true)
    (hCW : evalPad (pp.toSpec false) boundRaw = true) :
    K2PadCert pp boundRaw :=
  ⟨fun hdom => hevalSound _ boundRaw hCCW hdom, fun hdom => hevalSound _ boundRaw hCW hdom⟩

/-- Concrete `BoxTree`/`autoCheck` virtual leaf-pad certificate witness. -/
structure K2PadBoxCert (pp : PadParams) (boundRaw : Int) : Prop where
  hcert : (∃ tCCW tCW : BoxTree 3,
      checkPadTree (pp.toSpec true) boundRaw tCCW = true ∧
      checkPadTree (pp.toSpec false) boundRaw tCW = true) ∨
    (∃ depth : Nat,
      autoCheckPad (pp.toSpec true) boundRaw depth = true ∧
      autoCheckPad (pp.toSpec false) boundRaw depth = true)

theorem K2PadBoxCert.toCert {pp : PadParams} {boundRaw : Int}
    (c : K2PadBoxCert pp boundRaw) : K2PadCert pp boundRaw := by
  rcases c.hcert with ⟨t1, t2, h1, h2⟩ | ⟨d, h1, h2⟩
  · exact K2PadCert.ofCheckTree h1 h2
  · exact K2PadCert.ofAutoCheck h1 h2

/-- Certified semantic Eq. (8) `sin²(d / 2)` lower-bound witness on `[dLoRaw / S, dHiRaw / S]`:
certifies both the affine minorant `A * d + B0 ≤ sin²(d / 2)` and the nonnegative
constant floor `0 ≤ c ≤ sin²(d / 2)`. -/
structure K2Eq8Cert (dLoRaw dHiRaw : Int) (A B0 c : ℝ) : Prop where
  hc_nonneg : 0 ≤ c
  hsound : ∀ {d : ℝ},
    (dLoRaw : ℝ) / (S : ℝ) ≤ d → d ≤ (dHiRaw : ℝ) / (S : ℝ) →
    A * d + B0 ≤ sinHalfSq d ∧ c ≤ sinHalfSq d

/-- Construct `K2Eq8Cert` directly from a checked `D2Eq8Row`. -/
theorem K2Eq8Cert.ofD2Eq8Row {B0 : Nat} {eqDen : Int} {row : D2Eq8Row}
    (hRow : checkD2Eq8Row B0 eqDen row = true) :
    K2Eq8Cert row.dLoRaw row.dHiRaw
      ((row.aNum : ℝ) / (eqDen : ℝ))
      ((row.b0Num : ℝ) / (eqDen : ℝ))
      ((row.cNum : ℝ) / (eqDen : ℝ)) := by
  have hchk := hRow
  unfold checkD2Eq8Row at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hdenPos : 0 < eqDen := hchk.1.1.1.1.1.1
  have hcNonneg : 0 ≤ row.cNum := hchk.1.1.1.2
  refine ⟨div_nonneg (by exact_mod_cast hcNonneg) (by exact_mod_cast hdenPos.le), ?_⟩
  intro d hdLo hdHi
  have hs := checkD2Eq8Row_sound hRow hdLo hdHi
  exact ⟨hs.1, hs.2.2⟩

/-- Construct `K2Eq8Cert` directly from `CoordinateMVT.checkEq8Interval`. -/
theorem K2Eq8Cert.ofCheckEq8Interval {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    {depth : Nat} {dLoRaw dHiRaw : Int}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    (hcNonneg : 0 ≤ c)
    (hcert : checkEq8Interval aIv b0Iv cIv depth ⟨⟨dLoRaw, dHiRaw⟩⟩ = true) :
    K2Eq8Cert dLoRaw dHiRaw A B0 c :=
  ⟨hcNonneg, fun hdLo hdHi =>
    checkEq8Interval_sound hA hB0 hc depth ⟨⟨dLoRaw, dHiRaw⟩⟩ hcert ⟨hdLo, hdHi⟩⟩

/-- Construct `K2Eq8Cert` from any proved-sound fast Eq. (8) evaluator. -/
theorem K2Eq8Cert.ofFastEval {α : Type*} {evalEq8 : α → Bool}
    {dLoRaw dHiRaw : α → Int} {A B0 c : α → ℝ}
    (hsound : ∀ x, evalEq8 x = true →
      0 ≤ c x ∧ ∀ {d : ℝ},
        (dLoRaw x : ℝ) / (S : ℝ) ≤ d → d ≤ (dHiRaw x : ℝ) / (S : ℝ) →
        A x * d + B0 x ≤ sinHalfSq d ∧ c x ≤ sinHalfSq d)
    {x : α} (hcert : evalEq8 x = true) :
    K2Eq8Cert (dLoRaw x) (dHiRaw x) (A x) (B0 x) (c x) :=
  ⟨(hsound x hcert).1, fun hdLo hdHi => (hsound x hcert).2 hdLo hdHi⟩

/-- Unified single-slot certified K2 bound spanning all six geometric K2 families:
Delaunay faces, ordinary boundary arcs, single-ear cut chords, quad caps,
leaf chords, and virtual leaf pads. -/
inductive K2SlotCert (boundRaw : Int) : Prop where
  | face (sp : FaceSpec) (cert : K2FaceCert sp boundRaw)
  | ordinaryBoundary (sp : BoundarySpec) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (cert : K2BoundaryCert sp boundRaw)
  | cutChord (sp : CutChordSpec) (cert : K2BoundaryCert sp.sp boundRaw)
  | quadCap (sp : QuadCapSpec) (cert : K2BoundaryCert sp.sp boundRaw)
  | leafChord (sp : LeafChordSpec) (cert : K2BoundaryCert sp.sp boundRaw)
  | pad (pp : PadParams) (cert : K2PadCert pp boundRaw)

theorem K2SlotCert.ofFaceBox {sp : FaceSpec} {boundRaw : Int}
    (c : K2FaceBoxCert sp boundRaw) : K2SlotCert boundRaw :=
  .face sp c.toCert

theorem K2SlotCert.ofOrdinaryBoundaryBox {sp : BoundarySpec} {boundRaw : Int}
    (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ)) (c : K2BoundaryBoxCert sp boundRaw) :
    K2SlotCert boundRaw :=
  .ordinaryBoundary sp hlmax c.toCert

theorem K2SlotCert.ofCutChordBox {sp : CutChordSpec} {boundRaw : Int}
    (c : K2BoundaryBoxCert sp.sp boundRaw) : K2SlotCert boundRaw :=
  .cutChord sp c.toCert

theorem K2SlotCert.ofQuadCapBox {sp : QuadCapSpec} {boundRaw : Int}
    (c : K2BoundaryBoxCert sp.sp boundRaw) : K2SlotCert boundRaw :=
  .quadCap sp c.toCert

theorem K2SlotCert.ofLeafChordBox {sp : LeafChordSpec} {boundRaw : Int}
    (c : K2BoundaryBoxCert sp.sp boundRaw) : K2SlotCert boundRaw :=
  .leafChord sp c.toCert

theorem K2SlotCert.ofPadBox {pp : PadParams} {boundRaw : Int}
    (c : K2PadBoxCert pp boundRaw) : K2SlotCert boundRaw :=
  .pad pp c.toCert

/-- Unified evaluator-agnostic certified K2 oracle bundle backing face, boundary,
and virtual-pad bound arrays at scale `S = 2^64`.
Works identically whether backed by `BoxTree` certificates, adaptive subdivision,
or any proved-sound fast evaluator via `CertifiedK2Oracle.ofFastEvaluators`. -/
structure CertifiedK2Oracle (faceBounds bndBounds padBounds : Array Int) where
  faceSpec : Nat → FaceSpec
  faceCert : ∀ idx < faceBounds.size, K2FaceCert (faceSpec idx) (faceBounds.getD idx 0)
  bndSpec : Nat → BoundarySpec
  bndCert : ∀ idx < bndBounds.size, K2BoundaryCert (bndSpec idx) (bndBounds.getD idx 0)
  padParams : Nat → PadParams
  padCert : ∀ idx < padBounds.size, K2PadCert (padParams idx) (padBounds.getD idx 0)

/-- Single unified plug-in constructor turning ANY triple of proved-sound fast
evaluators `(evalFace, evalBnd, evalPad)` directly into `CertifiedK2Oracle`,
immediately unlocking all physical realization backends. -/
def CertifiedK2Oracle.ofFastEvaluators
    {faceBounds bndBounds padBounds : Array Int}
    (evalFace : FaceSpec → Int → Bool)
    (hFaceSound : ∀ sp b, evalFace sp b = true →
      ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
        faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ))
    (evalBnd : BoundarySpec → Int → Bool)
    (hBndSound : ∀ sp b, AtScaleU30 sp → evalBnd sp b = true →
      ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
        boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
          (b : ℝ) / (S : ℝ))
    (evalPad : PadSpec → Int → Bool)
    (hPadSound : ∀ sp b, evalPad sp b = true →
      ∀ {u v th thA : ℝ}, PadDomain u v th thA →
        padObj sp u v th thA ≤ (b : ℝ) / (S : ℝ))
    (faceSpec : Nat → FaceSpec)
    (hFaceOrd : ∀ idx < faceBounds.size,
      (faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx))
    (hFaceEval : ∀ idx < faceBounds.size,
      evalFace (faceSpec idx) (faceBounds.getD idx 0) = true)
    (bndSpec : Nat → BoundarySpec)
    (hBndScale : ∀ idx < bndBounds.size, AtScaleU30 (bndSpec idx))
    (hBndEval : ∀ idx < bndBounds.size,
      evalBnd (bndSpec idx) (bndBounds.getD idx 0) = true)
    (padParams : Nat → PadParams)
    (hPadEval : ∀ idx < padBounds.size,
      evalPad ((padParams idx).toSpec true) (padBounds.getD idx 0) = true ∧
      evalPad ((padParams idx).toSpec false) (padBounds.getD idx 0) = true) :
    CertifiedK2Oracle faceBounds bndBounds padBounds where
  faceSpec := faceSpec
  faceCert idx hlt := K2FaceCert.ofFastEval hFaceSound (hFaceOrd idx hlt) (hFaceEval idx hlt)
  bndSpec := bndSpec
  bndCert idx hlt := K2BoundaryCert.ofFastEval hBndSound (hBndScale idx hlt) (hBndEval idx hlt)
  padParams := padParams
  padCert idx hlt := K2PadCert.ofFastEval hPadSound (hPadEval idx hlt).1 (hPadEval idx hlt).2

/-- Concrete `BoxTree`/`autoCheck`-backed certified K2 oracle bundle, providing
both direct compatibility with frozen `BoxTree` interfaces and canonical
embedding into `CertifiedK2Oracle`. -/
structure CertifiedK2BoxOracle (faceBounds bndBounds padBounds : Array Int) where
  faceSpec : Nat → FaceSpec
  faceCert : ∀ idx < faceBounds.size, K2FaceBoxCert (faceSpec idx) (faceBounds.getD idx 0)
  bndSpec : Nat → BoundarySpec
  bndCert : ∀ idx < bndBounds.size, K2BoundaryBoxCert (bndSpec idx) (bndBounds.getD idx 0)
  padParams : Nat → PadParams
  padCert : ∀ idx < padBounds.size, K2PadBoxCert (padParams idx) (padBounds.getD idx 0)

def CertifiedK2BoxOracle.toCertifiedK2Oracle
    {faceBounds bndBounds padBounds : Array Int}
    (O : CertifiedK2BoxOracle faceBounds bndBounds padBounds) :
    CertifiedK2Oracle faceBounds bndBounds padBounds where
  faceSpec := O.faceSpec
  faceCert idx hlt := (O.faceCert idx hlt).toCert
  bndSpec := O.bndSpec
  bndCert idx hlt := (O.bndCert idx hlt).toCert
  padParams := O.padParams
  padCert idx hlt := (O.padCert idx hlt).toCert

/-! ## Section 2: Unconditional Semantic-to-Physical Transfer & Slot Builders on Raw `D` -/

private theorem sqDist_pos_of_cross_pos {p q : Point} (hcr : 0 < cross p q) :
    0 < sqDist p q := by
  by_contra! h0
  have hzero : sqDist p q = 0 := le_antisymm h0 (by dsimp [sqDist]; positivity)
  have heq : p = q := by
    apply Prod.ext <;> dsimp [sqDist] at hzero <;> nlinarith
  have hcr0 : cross p q = 0 := by rw [heq]; dsimp [cross]; ring
  linarith

/-- Unconditional Delaunay face transfer from ANY `K2FaceCert` (including fast
evaluators) directly onto any ordered vertex triple `(v0, v1, v2)` of `f: D.Face`. -/
theorem K2FaceCert.physicalTriangleWeight_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {sp : FaceSpec} {boundRaw : Int} (c : K2FaceCert sp boundRaw)
    (f : D.Face) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val) :
    physicalTriangleWeight sp (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  obtain ⟨hdom, heq⟩ := physicalTriangleWeight_eq_faceObj D hU sp f h01 h12 h02 hv0 hv1 hv2
  rw [heq]
  cases ho : sp.ordered
  · exact c.hsound (ho.symm ▸ hdom)
  · rcases c.hord with hf | hsym
    · rw [ho] at hf; cases hf
    · obtain ⟨t0, t1, t2, hdomT, hvalEq⟩ := exists_sorted_faceDomain hsym hdom
      rw [← hvalEq]
      exact c.hsound (ho.symm ▸ hdomT)

/-- Unconditional canonical `positiveTriangle f` transfer from ANY `K2FaceCert`. -/
theorem K2FaceCert.physicalFaceWeight_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {sp : FaceSpec} {boundRaw : Int} (c : K2FaceCert sp boundRaw) (f : D.Face) :
    physicalFaceWeight sp D f ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hva : (positiveTriangle f).a ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvb : (positiveTriangle f).b ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hvc : (positiveTriangle f).c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  exact c.physicalTriangleWeight_le D hU f ht.1.1 ht.2.1.1 ht.2.2.1.symm hva hvb hvc

/-- Unconditional `PhysicalFaceSlot` transfer from ANY `K2FaceCert`. -/
theorem K2FaceCert.physicalFaceSlot_weight_le {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {sp : FaceSpec} {boundRaw : Int}
    (c : K2FaceCert sp boundRaw) (slot : PhysicalFaceSlot D sp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) :=
  c.physicalTriangleWeight_le D hU slot.face slot.h01 slot.h12 slot.h02
    slot.hv0 slot.hv1 slot.hv2

/-- Unconditional ordinary boundary edge (`C_ij`) transfer from ANY `K2BoundaryCert`. -/
theorem K2BoundaryCert.ordinary_boundary_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {sp : BoundarySpec} {boundRaw : Int} (c : K2BoundaryCert sp boundRaw)
    (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ)) (k : Fin D.B) :
    boundaryEdgeWeight sp D k (D.boundary.next k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (ordinary_boundary_domain D hU c.hQ hlmax k).1
  have hcr := (lemma_B4_ccw_order D hU).2.1 k
  have hsq_pos := sqDist_pos_of_cross_pos hcr
  have heq := physicalBoundaryWeight_eq_boundaryObj c.hQ
    (scaled_owner_length_pos D hU k) (scaled_owner_length_pos D hU (D.boundary.next k))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact c.hsound hdom

/-- Unconditional general `r`-step (`1 ≤ r ≤ 3`) cut-chord / quad-cap / leaf-chord
transfer from ANY `K2BoundaryCert`. -/
theorem K2BoundaryCert.cut_chord_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {sp : BoundarySpec} {boundRaw : Int} (c : K2BoundaryCert sp boundRaw)
    (henf : sp.enforceLo = false) {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hcm : 2 * (r - 1) ≤ sp.cutMult) (k : Fin D.B)
    (hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2) :
    boundaryEdgeWeight sp D k (ownerStep D r k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (cut_chord_boundary_domain D hU c.hQ henf hr1 hr3 hcm k hdist).1
  have hcr := (chain_polar_span_eq D hU k hr1 hr3).1
  have hsq_pos := sqDist_pos_of_cross_pos hcr
  have heq := physicalBoundaryWeight_eq_boundaryObj c.hQ
    (scaled_owner_length_pos D hU k) (scaled_owner_length_pos D hU (ownerStep D r k))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact c.hsound hdom

/-- Unconditional `D_cut` (`r = 2`) transfer directly from a raw `OOO` ear
`hEar: isRawOOOEars D kEar` and ANY `K2BoundaryCert`. -/
theorem K2BoundaryCert.dcut_le_of_ear {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {sp : CutChordSpec} {boundRaw : Int} (c : K2BoundaryCert sp.sp boundRaw)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar) :
    boundaryEdgeWeight sp.sp D (ownerPrev D kEar) (ownerStep D 2 (ownerPrev D kEar)) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  have hadj : VoronoiAdjacent D.center (D.boundary.owner (ownerPrev D kEar))
      (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := by
    rw [ownerStep_two_ownerPrev D kEar]
    exact (ear_face_structure D hEar).2.2
  have hdist : sqDist (scaledCenter D (D.boundary.owner (ownerPrev D kEar)))
      (scaledCenter D (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))) ≤
      (sp.sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
      (mul_le_mul_of_nonneg_right sp.hlmax (sq_nonneg _))
  exact c.cut_chord_le D hU sp.henf (r := 2) (by omega) (by omega) sp.hcm (ownerPrev D kEar) hdist

/-- Unconditional `C_e2` (`r = 3`) transfer from a 2-skip Voronoi edge and ANY `K2BoundaryCert`. -/
theorem K2BoundaryCert.ce2_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {sp : QuadCapSpec} {boundRaw : Int} (c : K2BoundaryCert sp.sp boundRaw)
    (k : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
      (D.boundary.owner (ownerStep D 3 k))) :
    boundaryEdgeWeight sp.sp D k (ownerStep D 3 k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D 3 k))) ≤
      (sp.sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
      (mul_le_mul_of_nonneg_right sp.hlmax (sq_nonneg _))
  exact c.cut_chord_le D hU sp.henf (r := 3) (by omega) (by omega) sp.hcm k hdist

/-- Unconditional `C_leaf` (`1 ≤ r ≤ 3`) transfer from a 2-step Voronoi path and ANY `K2BoundaryCert`. -/
theorem K2BoundaryCert.cleaf_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {sp : LeafChordSpec} {boundRaw : Int} (c : K2BoundaryCert sp.sp boundRaw)
    (k : Fin D.B) {u : Fin D.m}
    (hau : VoronoiAdjacent D.center (D.boundary.owner k) u)
    (hub : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D sp.r k))) :
    boundaryEdgeWeight sp.sp D k (ownerStep D sp.r k) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdist : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (ownerStep D sp.r k))) ≤
      (sp.sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (scaled_two_step_sqDist_lt D hU hau hub).le.trans
      (mul_le_mul_of_nonneg_right sp.hlmax (sq_nonneg _))
  exact c.cut_chord_le D hU sp.henf sp.hr1 sp.hr3 sp.hcm k hdist

/-- Unconditional `PhysicalBoundarySlot` transfer (all 4 constructors: ordinary,
1-skip cut, 2-skip quad cap, and leaf chord) from ANY `K2BoundaryCert`. -/
theorem K2BoundaryCert.physicalBoundarySlot_weight_le {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {sp : BoundarySpec} {boundRaw : Int}
    (c : K2BoundaryCert sp boundRaw) (slot : PhysicalBoundarySlot D sp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) := by
  cases slot with
  | ordinary k hlmax =>
    exact c.ordinary_boundary_le D hU hlmax k
  | cut1Skip k henf hcm hlmax hadj =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 2 k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact c.cut_chord_le D hU henf (r := 2) (by omega) (by omega) hcm k hdist
  | quad2Skip k henf hcm hlmax hadj =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 3 k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact c.cut_chord_le D hU henf (r := 3) (by omega) (by omega) hcm k hdist
  | leafChord r k u hr1 hr3 henf hcm hlmax hau hub =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_two_step_sqDist_lt D hU hau hub).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact c.cut_chord_le D hU henf hr1 hr3 hcm k hdist

/-- Unconditional virtual leaf pad (`T_pad`, CCW and CW) transfer from ANY `K2PadCert`. -/
theorem K2PadCert.physicalPadWeight_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {pp : PadParams} {boundRaw : Int} (c : K2PadCert pp boundRaw)
    {vP vA vD : Fin D.m}
    (hPA : VoronoiAdjacent D.center vP vA) (hPD : VoronoiAdjacent D.center vP vD) :
    physicalPadWeight pp.pP pp.pA pp.pD pp.lxAD pp.leAD pp.lxD pp.leD pp.lxA pp.leA
      (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  have hlPA := (scaled_voronoiAdjacent_length_lt D hU hPA).le
  have hlPD := (scaled_voronoiAdjacent_length_lt D hU hPD).le
  have hdom := (physical_pad_domain hlPA hlPD).2.2
  have heqs := physicalPadWeight_eq_padObj pp.pP pp.pA pp.pD pp.lxAD pp.leAD
    pp.lxD pp.leD pp.lxA pp.leA hlPA hlPD
  by_cases hor : 0 ≤ orient (scaledCenter D vP) (scaledCenter D vA) (scaledCenter D vD)
  · rw [heqs.1 hor]; exact c.hsoundCCW hdom
  · rw [heqs.2 (lt_of_not_ge hor)]; exact c.hsoundCW hdom

/-- Unconditional `PhysicalPadSlot` transfer from ANY `K2PadCert`. -/
theorem K2PadCert.physicalPadSlot_weight_le {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {pp : PadParams} {boundRaw : Int}
    (c : K2PadCert pp boundRaw) (slot : PhysicalPadSlot D pp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) :=
  c.physicalPadWeight_le D hU slot.hPA slot.hPD

/-! ### Face & Boundary Parameter Alignments (Supporting All 6 Face Permutations) -/

/-- Ordered vertex alignment between an actual Delaunay face `f: D.Face` under
global dual weights `W` and a `FaceSpec`. Supports ALL 6 vertex permutations of
`positiveTriangle f` (essential for asymmetric `DSS`, `DDS`, `SSO`, `SOO` specs). -/
structure FaceVertexAlignment {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec) where
  v0 : Fin D.m
  v1 : Fin D.m
  v2 : Fin D.m
  h01 : v0 ≠ v1
  h12 : v1 ≠ v2
  h02 : v0 ≠ v2
  hv0 : v0 ∈ f.val
  hv1 : v1 ∈ f.val
  hv2 : v2 ∈ f.val
  hp0 : (sp.p0 : ℝ) = W.p v0
  hp1 : (sp.p1 : ℝ) = W.p v1
  hp2 : (sp.p2 : ℝ) = W.p v2
  hl0 : (sp.l0 : ℝ) =
    if (v1, v2) ∈ directedEdges (positiveTriangle f) then W.lx (v1, v2) else W.lx (v2, v1)
  hl1 : (sp.l1 : ℝ) =
    if (v2, v0) ∈ directedEdges (positiveTriangle f) then W.lx (v2, v0) else W.lx (v0, v2)
  hl2 : (sp.l2 : ℝ) =
    if (v0, v1) ∈ directedEdges (positiveTriangle f) then W.lx (v0, v1) else W.lx (v1, v0)
  hm0 : (sp.m0 : ℝ) =
    if (v1, v2) ∈ directedEdges (positiveTriangle f) then W.le (v1, v2) else W.le (v2, v1)
  hm1 : (sp.m1 : ℝ) =
    if (v2, v0) ∈ directedEdges (positiveTriangle f) then W.le (v2, v0) else W.le (v0, v2)
  hm2 : (sp.m2 : ℝ) =
    if (v0, v1) ∈ directedEdges (positiveTriangle f) then W.le (v0, v1) else W.le (v1, v0)

/-- Canonical alignment directly on `(positiveTriangle f).a, b, c`. -/
def FaceVertexAlignment.ofPositiveTriangle {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec)
    (hp0 : (sp.p0 : ℝ) = W.p (positiveTriangle f).a)
    (hp1 : (sp.p1 : ℝ) = W.p (positiveTriangle f).b)
    (hp2 : (sp.p2 : ℝ) = W.p (positiveTriangle f).c)
    (hl0 : (sp.l0 : ℝ) = W.lx ((positiveTriangle f).b, (positiveTriangle f).c))
    (hl1 : (sp.l1 : ℝ) = W.lx ((positiveTriangle f).c, (positiveTriangle f).a))
    (hl2 : (sp.l2 : ℝ) = W.lx ((positiveTriangle f).a, (positiveTriangle f).b))
    (hm0 : (sp.m0 : ℝ) = W.le ((positiveTriangle f).b, (positiveTriangle f).c))
    (hm1 : (sp.m1 : ℝ) = W.le ((positiveTriangle f).c, (positiveTriangle f).a))
    (hm2 : (sp.m2 : ℝ) = W.le ((positiveTriangle f).a, (positiveTriangle f).b)) :
    FaceVertexAlignment D W f sp where
  v0 := (positiveTriangle f).a
  v1 := (positiveTriangle f).b
  v2 := (positiveTriangle f).c
  h01 := (positiveTriangle_valid D.normalizedCover f).1.1
  h12 := (positiveTriangle_valid D.normalizedCover f).2.1.1
  h02 := (positiveTriangle_valid D.normalizedCover f).2.2.1.symm
  hv0 := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  hv1 := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  hv2 := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  hp0 := hp0
  hp1 := hp1
  hp2 := hp2
  hl0 := by simpa [directedEdges] using hl0
  hl1 := by simpa [directedEdges] using hl1
  hl2 := by simpa [directedEdges] using hl2
  hm0 := by simpa [directedEdges] using hm0
  hm1 := by simpa [directedEdges] using hm1
  hm2 := by simpa [directedEdges] using hm2

/-- Convert a `FaceVertexAlignment` directly into a concrete `PhysicalFaceSlot`. -/
def FaceVertexAlignment.toSlot {D : RadialStrictVoronoiCover 30 radius}
    {W : GlobalDualWeights D} {f : D.Face} {sp : FaceSpec}
    (A : FaceVertexAlignment D W f sp) : PhysicalFaceSlot D sp where
  face := f
  v0 := A.v0
  v1 := A.v1
  v2 := A.v2
  h01 := A.h01
  h12 := A.h12
  h02 := A.h02
  hv0 := A.hv0
  hv1 := A.hv1
  hv2 := A.hv2

private theorem physicalTriangleWeight_rot1 (sp : FaceSpec) (p0 p1 p2 : Point) :
    physicalTriangleWeight sp p1 p2 p0 =
      physicalTriangleWeight
        ⟨sp.p2, sp.p0, sp.p1, sp.l2, sp.l0, sp.l1, sp.m2, sp.m0, sp.m1, false⟩ p0 p1 p2 := by
  unfold physicalTriangleWeight
  have hor : orient p1 p2 p0 = orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  rw [hor]
  ring

private theorem physicalTriangleWeight_rot2 (sp : FaceSpec) (p0 p1 p2 : Point) :
    physicalTriangleWeight sp p2 p0 p1 =
      physicalTriangleWeight
        ⟨sp.p1, sp.p2, sp.p0, sp.l1, sp.l2, sp.l0, sp.m1, sp.m2, sp.m0, false⟩ p0 p1 p2 := by
  unfold physicalTriangleWeight
  have hor : orient p2 p0 p1 = orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  rw [hor]
  ring

private theorem physicalTriangleWeight_swap12 (sp : FaceSpec) (p0 p1 p2 : Point) :
    physicalTriangleWeight sp p0 p2 p1 =
      physicalTriangleWeight
        ⟨sp.p0, sp.p2, sp.p1, sp.l0, sp.l2, sp.l1, sp.m0, sp.m2, sp.m1, false⟩ p0 p1 p2 := by
  unfold physicalTriangleWeight
  have hor : orient p0 p2 p1 = -orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  rw [hor, abs_neg, angle_symm (vsub p2 p0) (vsub p1 p0),
    angle_symm (vsub p1 p2) (vsub p0 p2), angle_symm (vsub p0 p1) (vsub p2 p1),
    sqDist_swap p2 p1, sqDist_swap p1 p0, sqDist_swap p0 p2,
    length_vsub_swap p1 p2, length_vsub_swap p0 p1, length_vsub_swap p2 p0]
  ring

private theorem physicalTriangleWeight_swap01 (sp : FaceSpec) (p0 p1 p2 : Point) :
    physicalTriangleWeight sp p1 p0 p2 =
      physicalTriangleWeight
        ⟨sp.p1, sp.p0, sp.p2, sp.l1, sp.l0, sp.l2, sp.m1, sp.m0, sp.m2, false⟩ p0 p1 p2 := by
  unfold physicalTriangleWeight
  have hor : orient p1 p0 p2 = -orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  rw [hor, abs_neg, angle_symm (vsub p0 p1) (vsub p2 p1),
    angle_symm (vsub p2 p0) (vsub p1 p0), angle_symm (vsub p1 p2) (vsub p0 p2),
    sqDist_swap p0 p2, sqDist_swap p2 p1, sqDist_swap p1 p0,
    length_vsub_swap p2 p0, length_vsub_swap p1 p2, length_vsub_swap p0 p1]
  ring

private theorem physicalTriangleWeight_swap02 (sp : FaceSpec) (p0 p1 p2 : Point) :
    physicalTriangleWeight sp p2 p1 p0 =
      physicalTriangleWeight
        ⟨sp.p2, sp.p1, sp.p0, sp.l2, sp.l1, sp.l0, sp.m2, sp.m1, sp.m0, false⟩ p0 p1 p2 := by
  unfold physicalTriangleWeight
  have hor : orient p2 p1 p0 = -orient p0 p1 p2 := by dsimp [orient, cross, vsub]; ring
  rw [hor, abs_neg, angle_symm (vsub p1 p2) (vsub p0 p2),
    angle_symm (vsub p0 p1) (vsub p2 p1), angle_symm (vsub p2 p0) (vsub p1 p0),
    sqDist_swap p1 p0, sqDist_swap p0 p2, sqDist_swap p2 p1,
    length_vsub_swap p0 p1, length_vsub_swap p2 p0, length_vsub_swap p1 p2]
  ring

/-- **All-6-Permutations Face Weight Identity**:
for ANY `FaceVertexAlignment D W f sp`, `dualFaceWeight W f` equals
`physicalTriangleWeight sp (scaledCenter D A.v0) (scaledCenter D A.v1) (scaledCenter D A.v2)`. -/
theorem FaceVertexAlignment.dualFaceWeight_eq {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} (hU : D.rho < upperRadius)
    {W : GlobalDualWeights D} {f : D.Face} {sp : FaceSpec}
    (A : FaceVertexAlignment D W f sp) :
    dualFaceWeight W f =
      physicalTriangleWeight sp
        (scaledCenter D A.v0) (scaledCenter D A.v1) (scaledCenter D A.v2) := by
  rcases A with ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2,
    hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2⟩
  set t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : t.a ≠ t.b := ht.1.1
  have hbc : t.b ≠ t.c := ht.2.1.1
  have hca : t.c ≠ t.a := ht.2.2.1
  have hmem (v : Fin D.m) (hv : v ∈ f.val) : v = t.a ∨ v = t.b ∨ v = t.c := by
    rw [← positiveTriangle_vertices f] at hv
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hv
  have hba_not : (t.b, t.a) ∉ directedEdges t := by
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hab h.1.symm, fun h => hca h.2.symm, fun h => hbc h.1⟩
  have hcb_not : (t.c, t.b) ∉ directedEdges t := by
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hca h.1, fun h => hbc h.1.symm, fun h => hab h.2.symm⟩
  have hac_not : (t.a, t.c) ∉ directedEdges t := by
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hbc h.2.symm, fun h => hab h.1, fun h => hca h.1.symm⟩
  have hab_in : (t.a, t.b) ∈ directedEdges t := by simp [directedEdges]
  have hbc_in : (t.b, t.c) ∈ directedEdges t := by simp [directedEdges]
  have hca_in : (t.c, t.a) ∈ directedEdges t := by simp [directedEdges]
  have hv0' := hmem v0 hv0
  have hv1' := hmem v1 hv1
  have hv2' := hmem v2 hv2
  dsimp only at hv0' hv1' hv2' ⊢
  rcases hv0' with rfl | rfl | rfl <;>
    rcases hv1' with rfl | rfl | rfl <;>
    rcases hv2' with rfl | rfl | rfl
  all_goals try exact absurd rfl h01
  all_goals try exact absurd rfl h12
  all_goals try exact absurd rfl h02
  · -- (a, b, c)
    simp only [hbc_in, hca_in, hab_in, ↓reduceIte] at hl0 hl1 hl2 hm0 hm1 hm2
    exact dualFaceWeight_eq_physicalFaceWeight hU W f sp hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2
  · -- (a, c, b)
    simp only [hcb_not, hba_not, hac_not, ↓reduceIte] at hl0 hl1 hl2 hm0 hm1 hm2
    rw [physicalTriangleWeight_swap12]
    exact dualFaceWeight_eq_physicalFaceWeight hU W f _ hp0 hp2 hp1 hl0 hl2 hl1 hm0 hm2 hm1
  · -- (b, a, c)
    simp only [hac_not, hcb_not, hba_not, ↓reduceIte] at hl0 hl1 hl2 hm0 hm1 hm2
    rw [physicalTriangleWeight_swap01]
    exact dualFaceWeight_eq_physicalFaceWeight hU W f _ hp1 hp0 hp2 hl1 hl0 hl2 hm1 hm0 hm2
  · -- (b, c, a)
    simp only [hca_in, hab_in, hbc_in, ↓reduceIte] at hl0 hl1 hl2 hm0 hm1 hm2
    rw [physicalTriangleWeight_rot1]
    exact dualFaceWeight_eq_physicalFaceWeight hU W f _ hp2 hp0 hp1 hl2 hl0 hl1 hm2 hm0 hm1
  · -- (c, a, b)
    simp only [hab_in, hbc_in, hca_in, ↓reduceIte] at hl0 hl1 hl2 hm0 hm1 hm2
    rw [physicalTriangleWeight_rot2]
    exact dualFaceWeight_eq_physicalFaceWeight hU W f _ hp1 hp2 hp0 hl1 hl2 hl0 hm1 hm2 hm0
  · -- (c, b, a)
    simp only [hba_not, hac_not, hcb_not, ↓reduceIte] at hl0 hl1 hl2 hm0 hm1 hm2
    rw [physicalTriangleWeight_swap02]
    exact dualFaceWeight_eq_physicalFaceWeight hU W f _ hp2 hp1 hp0 hl2 hl1 hl0 hm2 hm1 hm0

theorem FaceVertexAlignment.dualFaceWeight_le_of_cert {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} (hU : D.rho < upperRadius)
    {W : GlobalDualWeights D} {f : D.Face} {sp : FaceSpec} {boundRaw : Int}
    (A : FaceVertexAlignment D W f sp) (c : K2FaceCert sp boundRaw) :
    dualFaceWeight W f ≤ (boundRaw : ℝ) / (S : ℝ) := by
  rw [A.dualFaceWeight_eq hU]
  exact c.physicalTriangleWeight_le D hU f A.h01 A.h12 A.h02 A.hv0 A.hv1 A.hv2

/-- Parameter alignment between a `BoundarySpec` and `W: GlobalDualWeights D`
on an `r`-step boundary chord `(O_k, O_{k+r})` with endpoint footprint weights `(wL, wR)`. -/
structure BoundaryWeightAlignment {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (W : GlobalDualWeights D) (k : Fin D.B) (r : ℕ) (wL wR : ℝ) (sp : BoundarySpec) : Prop where
  hL : (sp.L : ℝ) = W.L
  hpi : (sp.pi : ℝ) = W.p (D.boundary.owner k)
  hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (ownerStep D r k))
  hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner k, D.boundary.owner (ownerStep D r k))
  hle : (sp.le : ℝ) = W.le (D.boundary.owner k, D.boundary.owner (ownerStep D r k))
  hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner k)
  hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (ownerStep D r k))
  hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner k)
  hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (ownerStep D r k))
  hwi : (sp.wi : ℝ) = wL
  hwj : (sp.wj : ℝ) = wR

theorem BoundaryWeightAlignment.dualStepBoundaryWeight_eq {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {W : GlobalDualWeights D}
    {k : Fin D.B} {r : ℕ} {wL wR : ℝ} {sp : BoundarySpec}
    (A : BoundaryWeightAlignment D W k r wL wR sp) :
    dualStepBoundaryWeight W k r wL wR = boundaryEdgeWeight sp D k (ownerStep D r k) :=
  dualStepBoundaryWeight_eq_boundaryEdgeWeight W k r wL wR sp
    A.hL A.hpi A.hpj A.hlx A.hle A.hp1i A.hp1j A.hp2i A.hp2j A.hwi A.hwj

theorem BoundaryWeightAlignment.dualBoundaryWeight_eq {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {W : GlobalDualWeights D}
    {k : Fin D.B} {sp : BoundarySpec}
    (A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) sp) :
    dualBoundaryWeight W k = boundaryEdgeWeight sp D k (D.boundary.next k) :=
  dualBoundaryWeight_eq_boundaryEdgeWeight W k sp
    A.hL A.hpi A.hpj A.hlx A.hle A.hp1i A.hp1j A.hp2i A.hp2j A.hwi A.hwj

theorem BoundaryWeightAlignment.dualCutBoundaryWeight_eq {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {W : GlobalDualWeights D}
    {kPrev : Fin D.B} {wCutL wCutR : ℝ} {sp : BoundarySpec}
    (A : BoundaryWeightAlignment D W kPrev 2 wCutL wCutR sp) :
    dualCutBoundaryWeight W kPrev wCutL wCutR =
      boundaryEdgeWeight sp D kPrev (ownerStep D 2 kPrev) :=
  dualCutBoundaryWeight_eq_boundaryEdgeWeight W kPrev wCutL wCutR sp
    A.hL A.hpi A.hpj A.hlx A.hle A.hp1i A.hp1j A.hp2i A.hp2j A.hwi A.hwj

/-! ### Automatic Excision-Block Slot Construction on Raw `D` -/

/-- Zero global dual weight assignment used to extract geometric adjacencies
from quad-cap excision lemmas without introducing extra parameters. -/
def zeroGlobalDualWeights {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) : GlobalDualWeights D where
  L := 0
  p := fun _ => 0
  lx := fun _ => 0
  lx_antisymm := fun _ => by simp
  le := fun _ => 0
  le_antisymm := fun _ => by simp
  phi1 := fun _ => 0
  phi2 := fun _ => 0
  wL := fun _ => 0
  wR := fun _ => 0

/-- Spec compatibility guard for each of the 6 `K4ExcisionBlock` variants
(ordinary `C_ij`, single-ear `D_cut`, forward/backward quad caps `C_e2`,
degree-4 leaf `C_leaf` with `r = 2`, and ear-adjacent `cut_mult = 4` leaf with `r = 3`). -/
def BlockBoundarySpecCompat {D : RadialStrictVoronoiCover 30 radius}
    (blk : K4ExcisionBlock D) (sp : BoundarySpec) : Prop :=
  match blk with
  | .ordinary _ => (4 : ℝ) ≤ (sp.lMaxSq : ℝ)
  | .singleEar _ _ =>
      sp.enforceLo = false ∧ 2 ≤ sp.cutMult ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ)
  | .forwardQuad _ _ =>
      sp.enforceLo = false ∧ 4 ≤ sp.cutMult ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ)
  | .backwardQuad _ _ =>
      sp.enforceLo = false ∧ 4 ≤ sp.cutMult ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ)
  | .leaf4 _ _ =>
      sp.enforceLo = false ∧ 2 ≤ sp.cutMult ∧ (16 : ℝ) ≤ (sp.lMaxSq : ℝ)
  | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
      sp.enforceLo = false ∧ 4 ≤ sp.cutMult ∧ (16 : ℝ) ≤ (sp.lMaxSq : ℝ)

/-- Unconditional `PhysicalBoundarySlot` constructor for ALL 6 `K4ExcisionBlock`
variants directly from raw `D` and `hU: D.rho < upperRadius`, automatically
discharging every Voronoi cut-chord / quad-cap / 2-step leaf adjacency. -/
def k4ExcisionBlock_boundarySlot (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (blk : K4ExcisionBlock D) (sp : BoundarySpec)
    (hCompat : BlockBoundarySpecCompat blk sp) :
    PhysicalBoundarySlot D sp :=
  match blk, hCompat with
  | .ordinary k, hlmax =>
      .ordinary k hlmax
  | .singleEar kEar hEar, ⟨henf, hcm, hlmax⟩ =>
      .cut1Skip (ownerPrev D kEar) henf hcm hlmax (by
        rw [ownerStep_two_ownerPrev D kEar]
        exact (ear_face_structure D hEar).2.2)
  | .forwardQuad kEar hQ, ⟨henf, hcm, hlmax⟩ =>
      .quad2Skip (ownerPrev D kEar) henf hcm hlmax
        (forwardQuadCap_excision D hU hQ (zeroGlobalDualWeights D) 0 0).2.1
  | .backwardQuad kEar hQ, ⟨henf, hcm, hlmax⟩ =>
      .quad2Skip (ownerPrev D (ownerPrev D kEar)) henf hcm hlmax (by
        have hbw := backwardQuadCap_excision D hU hQ (zeroGlobalDualWeights D) 0 0
        rw [hbw.2.1]
        exact hbw.2.2.1)
  | .leaf4 lf _, ⟨henf, hcm, hlmax⟩ =>
      .leafChord 2 lf.k0 lf.x (by omega) (by omega) henf hcm hlmax
        lf.adjacencies.2.2.1 lf.adjacencies.2.2.2
  | .leaf4Cm4 kStart uMid _ _ _ _ _ _ hAu hUb _, ⟨henf, hcm, hlmax⟩ =>
      .leafChord 3 kStart uMid (by omega) (by omega) henf hcm hlmax hAu hUb

theorem k4ExcisionBlock_boundarySlot_weight (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (blk : K4ExcisionBlock D) (sp : BoundarySpec)
    (hCompat : BlockBoundarySpecCompat blk sp) :
    (k4ExcisionBlock_boundarySlot D hU blk sp hCompat).weight =
      boundaryEdgeWeight sp D blk.startIdx (ownerStep D blk.stepLen blk.startIdx) := by
  cases blk <;> rfl

/-- Unconditional fallback `PhysicalPadSlot` on any `D: RadialStrictVoronoiCover 30 radius`
(constructed from consecutive boundary edge `0`, whose endpoints are Voronoi-adjacent
in `boundaryEdgeFace D 0`). -/
def defaultPhysicalPadSlot (D : RadialStrictVoronoiCover 30 radius) (pp : PadParams) :
    PhysicalPadSlot D pp :=
  let k0 : Fin D.B := ⟨0, by have := seven_le_boundary D; omega⟩
  have hne : D.boundary.owner k0 ≠ D.boundary.owner (D.boundary.next k0) := by
    intro heq
    have hk := D.boundary.owner_injective heq
    have hval := congrArg Fin.val hk
    have h7 := seven_le_boundary D
    have hlt : (0 + 1) % D.B = 1 := Nat.mod_eq_of_lt (by omega)
    change 0 = (0 + 1) % D.B at hval
    omega
  have hadj : VoronoiAdjacent D.center (D.boundary.owner k0)
      (D.boundary.owner (D.boundary.next k0)) :=
    adjacent_of_face D (boundaryEdgeFace D k0) hne
      (boundaryEdgeFace_mem_left D k0) (boundaryEdgeFace_mem_right D k0)
  ⟨D.boundary.owner k0, D.boundary.owner (D.boundary.next k0),
    D.boundary.owner (D.boundary.next k0), hadj, hadj⟩

/-- Predicate identifying excised leaf blocks carrying a virtual `T_pad` triangle. -/
def blockIsLeafPad {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Bool
  | .leaf4 _ _ => true
  | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- Optional `PadParams` carried by an excision block (`some pp` for leaf blocks). -/
def blockPadParamsOpt {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Option PadParams
  | .leaf4 _ pp => some pp
  | .leaf4Cm4 _ _ _ _ _ pp _ _ _ _ _ => some pp
  | _ => none

/-- Exact `Finset` of `Fin B0` block indices carrying virtual leaf pads in `E`. -/
def excisedLeafPadBlocks {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Fin B0) :=
  (Finset.univ : Finset (Fin B0)).filter fun i => blockIsLeafPad (E.blocks i) = true

theorem padWeight_zero_of_not_mem_excisedLeafPadBlocks
    {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) {i : Fin B0} (hi : i ∉ excisedLeafPadBlocks E) :
    (E.blocks i).padWeight = 0 := by
  have hnot : blockIsLeafPad (E.blocks i) ≠ true := by
    intro h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  cases hblk : E.blocks i
  all_goals simp [blockIsLeafPad, hblk] at hnot
  all_goals simp [K4ExcisionBlock.padWeight]

/-- Unconditional `PhysicalPadSlot` constructor for any `K4ExcisionBlock D`. -/
def k4ExcisionBlock_padSlot (D : RadialStrictVoronoiCover 30 radius)
    (blk : K4ExcisionBlock D) (pp : PadParams) : PhysicalPadSlot D pp :=
  match blk with
  | .leaf4 lf _ =>
      ⟨lf.p, D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 2 lf.k0),
        lf.adjacencies.1, lf.adjacencies.2.1⟩
  | .leaf4Cm4 _ _ _ _ padV _ hPA hPD _ _ _ =>
      ⟨padV.1, padV.2.1, padV.2.2, hPA, hPD⟩
  | _ => defaultPhysicalPadSlot D pp

theorem k4ExcisionBlock_padSlot_weight (D : RadialStrictVoronoiCover 30 radius)
    (blk : K4ExcisionBlock D) (pp : PadParams)
    (hpp : blockPadParamsOpt blk = some pp) :
    (k4ExcisionBlock_padSlot D blk pp).weight = blk.padWeight := by
  cases blk with
  | leaf4 lf pp0 =>
    simp only [blockPadParamsOpt, Option.some.injEq] at hpp
    subst hpp
    rfl
  | leaf4Cm4 kStart uMid leafSite leafShell padV pp0 hPA hPD hAu hUb excFaces =>
    simp only [blockPadParamsOpt, Option.some.injEq] at hpp
    subst hpp
    rfl
  | ordinary _ => simp [blockPadParamsOpt] at hpp
  | singleEar _ _ => simp [blockPadParamsOpt] at hpp
  | forwardQuad _ _ => simp [blockPadParamsOpt] at hpp
  | backwardQuad _ _ => simp [blockPadParamsOpt] at hpp

/-! ## Section 3: Backend 1 — Flow-Duality (`K4ForwardRealization`) Oracle Adapters -/

/-- **Unconditional `K4CertifiedSlotOracle` Constructor Directly from Raw `D`**:
constructs a complete `K4ForwardRealization.K4CertifiedSlotOracle D cert E P`
directly from raw `D`, `hT: ResidualTarget D`, `E: K4ExcisedComplex D cert.B0`,
`P: K4DualPriceData D cert`, and a `CertifiedK2BoxOracle` covering `cert`'s
face, boundary (`C_ij`, `D_cut`, `C_e2`, `C_leaf`), and virtual-pad (`T_pad`) slots.
Automatically constructs every `PhysicalFaceSlot`, `PhysicalBoundarySlot`,
and `PhysicalPadSlot` with zero remaining geometric obligations. -/
def k4CertifiedSlotOracle_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds cert.padBounds)
    (faceIdxOf : D.Face → Nat)
    (hFaceIdxLt : ∀ f ∈ E.survivingFaces, faceIdxOf f < cert.faceBounds.size)
    (hFaceAlign : ∀ f ∈ E.survivingFaces,
      FaceVertexAlignment D (buildK4GlobalDualWeights D cert P) f (O.faceSpec (faceIdxOf f)))
    (bndIdxOf : Fin cert.B0 → Nat)
    (hBndIdxLt : ∀ i : Fin cert.B0, bndIdxOf i < cert.bndBounds.size)
    (hBndCompat : ∀ i : Fin cert.B0,
      BlockBoundarySpecCompat (E.blocks i) (O.bndSpec (bndIdxOf i)))
    (hBndAlign : ∀ i : Fin cert.B0,
      BoundaryWeightAlignment D (buildK4GlobalDualWeights D cert P)
        (E.blocks i).startIdx (E.blocks i).stepLen
        (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i)
        (O.bndSpec (bndIdxOf i)))
    (padIdxOf : Fin cert.B0 → Nat)
    (hPadIdxLt : ∀ i ∈ excisedLeafPadBlocks E, padIdxOf i < cert.padBounds.size)
    (hPadMatch : ∀ i ∈ excisedLeafPadBlocks E,
      blockPadParamsOpt (E.blocks i) = some (O.padParams (padIdxOf i))) :
    K4CertifiedSlotOracle D cert E P where
  faceSpec := O.faceSpec
  face_ord idx hlt := (O.faceCert idx hlt).hord
  face_cert idx hlt := (O.faceCert idx hlt).hcert
  faceIdxOf := faceIdxOf
  faceIdx_lt := hFaceIdxLt
  faceSlot f :=
    if hf : f ∈ E.survivingFaces then
      (hFaceAlign f hf).toSlot
    else
      PhysicalFaceSlot.ofPositiveTriangle D (O.faceSpec (faceIdxOf f)) f
  faceSlot_weight f hf := by
    simp only [hf, ↓reduceDIte]
    exact (hFaceAlign f hf).dualFaceWeight_eq hT.1
  bndSpec := O.bndSpec
  bnd_scale idx hlt := (O.bndCert idx hlt).hQ
  bnd_cert idx hlt := (O.bndCert idx hlt).hcert
  bndIdxOf := bndIdxOf
  bndIdx_lt := hBndIdxLt
  bndSlot i := k4ExcisionBlock_boundarySlot D hT.1 (E.blocks i) (O.bndSpec (bndIdxOf i)) (hBndCompat i)
  bndSlot_weight i := by
    rw [k4ExcisionBlock_boundarySlot_weight D hT.1 (E.blocks i) (O.bndSpec (bndIdxOf i)) (hBndCompat i)]
    exact (hBndAlign i).dualStepBoundaryWeight_eq
  padParams := O.padParams
  pad_cert idx hlt := (O.padCert idx hlt).hcert
  padBlocks := excisedLeafPadBlocks E
  pad_zero_outside i hi := padWeight_zero_of_not_mem_excisedLeafPadBlocks E hi
  padIdxOf := padIdxOf
  padIdx_lt := hPadIdxLt
  padSlot i := k4ExcisionBlock_padSlot D (E.blocks i) (O.padParams (padIdxOf i))
  padSlot_weight i hi :=
    (k4ExcisionBlock_padSlot_weight D (E.blocks i) (O.padParams (padIdxOf i)) (hPadMatch i hi)).symm

/-- **Evaluator-Agnostic `K4PhysicalOracleCert` Constructor Directly from Raw `D`**:
accepts ANY `CertifiedK2Oracle` (including any proved-sound fast evaluator via
`CertifiedK2Oracle.ofFastEvaluators`, without requiring `BoxTree` witnesses!),
constructs `FlowAndDPRealization.K4PhysicalOracleCert D cert` using exact realized
physical slot suprema on `D`, and proves pointwise dominance + `K4OracleValid`. -/
def k4PhysicalOracleCert_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds)
    (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ E.survivingFaces,
      FaceVertexAlignment D (buildK4GlobalDualWeights D cert P) f (O.faceSpec (faceIdxOf f)))
    (bndIdxOf : Fin cert.B0 → Nat)
    (hBndCompat : ∀ i : Fin cert.B0,
      BlockBoundarySpecCompat (E.blocks i) (O.bndSpec (bndIdxOf i)))
    (hBndAlign : ∀ i : Fin cert.B0,
      BoundaryWeightAlignment D (buildK4GlobalDualWeights D cert P)
        (E.blocks i).startIdx (E.blocks i).stepLen
        (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i)
        (O.bndSpec (bndIdxOf i)))
    (padIdxOf : Fin cert.B0 → Nat)
    (hPadMatch : ∀ i ∈ excisedLeafPadBlocks E,
      blockPadParamsOpt (E.blocks i) = some (O.padParams (padIdxOf i))) :
    K4PhysicalOracleCert D cert where
  faceSpec := O.faceSpec
  faceVal idx :=
    finsetSupOr (E.survivingFaces.filter fun f => faceIdxOf f = idx)
      (dualFaceWeight (buildK4GlobalDualWeights D cert P))
      ((cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
  face_sound idx hlt := Or.inr <| finsetSupOr_le le_rfl fun f hf => by
    obtain ⟨hfs, hfi⟩ := Finset.mem_filter.mp hf
    have hcert : K2FaceCert (O.faceSpec (faceIdxOf f)) (cert.faceBounds.getD idx 0) :=
      hfi.symm ▸ O.faceCert idx hlt
    exact (hFaceAlign f hfs).dualFaceWeight_le_of_cert hT.1 hcert
  bndSpec := O.bndSpec
  bndVal idx :=
    finsetSupOr ((Finset.univ : Finset (Fin cert.B0)).filter fun i => bndIdxOf i = idx)
      (fun i =>
        dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
          (E.blocks i).startIdx (E.blocks i).stepLen
          (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i))
      ((cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ))
  bnd_sound idx hlt := Or.inr <| finsetSupOr_le le_rfl fun i hi => by
    have hii : bndIdxOf i = idx := (Finset.mem_filter.mp hi).2
    have hcert : K2BoundaryCert (O.bndSpec (bndIdxOf i)) (cert.bndBounds.getD idx 0) :=
      hii.symm ▸ O.bndCert idx hlt
    let slot := k4ExcisionBlock_boundarySlot D hT.1 (E.blocks i) (O.bndSpec (bndIdxOf i)) (hBndCompat i)
    rw [(hBndAlign i).dualStepBoundaryWeight_eq, ← k4ExcisionBlock_boundarySlot_weight D hT.1
      (E.blocks i) (O.bndSpec (bndIdxOf i)) (hBndCompat i)]
    exact hcert.physicalBoundarySlot_weight_le hT.1 slot
  padParams := O.padParams
  padVal idx :=
    finsetSupOr ((excisedLeafPadBlocks E).filter fun i => padIdxOf i = idx)
      (fun i => (E.blocks i).padWeight)
      ((cert.padBounds.getD idx 0 : ℝ) / (S : ℝ))
  pad_sound idx hlt := Or.inr <| finsetSupOr_le le_rfl fun i hi => by
    obtain ⟨hip, hii⟩ := Finset.mem_filter.mp hi
    have hcert : K2PadCert (O.padParams (padIdxOf i)) (cert.padBounds.getD idx 0) :=
      hii.symm ▸ O.padCert idx hlt
    let slot := k4ExcisionBlock_padSlot D (E.blocks i) (O.padParams (padIdxOf i))
    rw [← k4ExcisionBlock_padSlot_weight D (E.blocks i) (O.padParams (padIdxOf i)) (hPadMatch i hip)]
    exact hcert.physicalPadSlot_weight_le hT.1 slot

/-- Pointwise dominance + `K4OracleValid` guarantee for `k4PhysicalOracleCert_of_cover`. -/
theorem k4PhysicalOracleCert_of_cover_spec
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds)
    (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ E.survivingFaces,
      FaceVertexAlignment D (buildK4GlobalDualWeights D cert P) f (O.faceSpec (faceIdxOf f)))
    (bndIdxOf : Fin cert.B0 → Nat)
    (hBndCompat : ∀ i : Fin cert.B0,
      BlockBoundarySpecCompat (E.blocks i) (O.bndSpec (bndIdxOf i)))
    (hBndAlign : ∀ i : Fin cert.B0,
      BoundaryWeightAlignment D (buildK4GlobalDualWeights D cert P)
        (E.blocks i).startIdx (E.blocks i).stepLen
        (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i)
        (O.bndSpec (bndIdxOf i)))
    (padIdxOf : Fin cert.B0 → Nat)
    (hPadMatch : ∀ i ∈ excisedLeafPadBlocks E,
      blockPadParamsOpt (E.blocks i) = some (O.padParams (padIdxOf i))) :
    let oc := k4PhysicalOracleCert_of_cover D hT E P O faceIdxOf hFaceAlign
      bndIdxOf hBndCompat hBndAlign padIdxOf hPadMatch
    K4OracleValid cert oc.faceVal oc.bndVal oc.padVal ∧
    (∀ f ∈ E.survivingFaces,
      dualFaceWeight (buildK4GlobalDualWeights D cert P) f ≤ oc.faceVal (faceIdxOf f)) ∧
    (∀ i : Fin cert.B0,
      dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
        (E.blocks i).startIdx (E.blocks i).stepLen
        (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i) ≤
        oc.bndVal (bndIdxOf i)) ∧
    (∀ i ∈ excisedLeafPadBlocks E, (E.blocks i).padWeight ≤ oc.padVal (padIdxOf i)) := by
  intro oc
  refine ⟨oc.toOracleValid hT.1, ?_, ?_, ?_⟩
  · intro f hf
    exact le_finsetSupOr (s := E.survivingFaces.filter fun g => faceIdxOf g = faceIdxOf f)
      (Finset.mem_filter.mpr ⟨hf, rfl⟩)
  · intro i
    exact le_finsetSupOr
      (s := (Finset.univ : Finset (Fin cert.B0)).filter fun j => bndIdxOf j = bndIdxOf i)
      (g := fun j =>
        dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
          (E.blocks j).startIdx (E.blocks j).stepLen
          (eq17LeftWeight E.cutBit P.cp j) (eq17RightWeight E.cutBit P.cp j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  · intro i hi
    exact le_finsetSupOr
      (s := (excisedLeafPadBlocks E).filter fun j => padIdxOf j = padIdxOf i)
      (g := fun j => (E.blocks j).padWeight)
      (Finset.mem_filter.mpr ⟨hi, rfl⟩)

/-! ## Section 4: Backend 2 — `Frontend.SkeletonForward` (`PhysLeaf` & `FixedSkeletonDP`) -/

/-- Exact rational `FaceSpec` induced by a direct physical-price vector `pvec` on
face `f: D.Face` in canonical `positiveTriangle f` orientation. -/
def physLeafFaceSpec {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (vMap : Fin D.m → Nat) (f : D.Face)
    (e0 e1 e2 : Nat) (s0 s1 s2 : Int) (ordered : Bool) : FaceSpec where
  p0 := (pvec.getD (1 + vMap (positiveTriangle f).a) 0 : ℚ) / (den : ℚ)
  p1 := (pvec.getD (1 + vMap (positiveTriangle f).b) 0 : ℚ) / (den : ℚ)
  p2 := (pvec.getD (1 + vMap (positiveTriangle f).c) 0 : ℚ) / (den : ℚ)
  l0 := ((s0 * pvec.getD (1 + tri.nVerts + e0) 0 : Int) : ℚ) / (den : ℚ)
  l1 := ((s1 * pvec.getD (1 + tri.nVerts + e1) 0 : Int) : ℚ) / (den : ℚ)
  l2 := ((s2 * pvec.getD (1 + tri.nVerts + e2) 0 : Int) : ℚ) / (den : ℚ)
  m0 := ((s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0 : Int) : ℚ) / (den : ℚ)
  m1 := ((s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0 : Int) : ℚ) / (den : ℚ)
  m2 := ((s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0 : Int) : ℚ) / (den : ℚ)
  ordered := ordered

/-- Exact rational `BoundarySpec` at `N = 30` scale `Q0 = 10^9 / 218039432`
induced by a direct physical-price vector `pvec` on boundary edge `k: Fin D.B`. -/
def physLeafBndSpec {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int) (k : Fin D.B) : BoundarySpec where
  qNum := 1000000000
  qDen := 218039432
  L := (pvec.getD 0 0 : ℚ) / (den : ℚ)
  pi := (pvec.getD (1 + k.val) 0 : ℚ) / (den : ℚ)
  pj := (pvec.getD (1 + (D.boundary.next k).val) 0 : ℚ) / (den : ℚ)
  lx := (pvec.getD (1 + tri.nVerts + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℚ) / (den : ℚ)
  le := (pvec.getD (1 + tri.nVerts + tri.nEdges + (tri.bndEdges.getD k.val (0, 0, 0)).2.2) 0 : ℚ) / (den : ℚ)
  p1i := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + k.val) 0 : ℚ) / (den : ℚ)
  p1j := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + (D.boundary.next k).val) 0 : ℚ) / (den : ℚ)
  p2i := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + D.B + k.val) 0 : ℚ) / (den : ℚ)
  p2j := (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + D.B + (D.boundary.next k).val) 0 : ℚ) / (den : ℚ)
  wi := 0
  wj := 0
  enforceLo := true
  cutMult := 0
  lMaxSq := 4

theorem physLeafBndSpec_atScaleU30 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int) (k : Fin D.B) :
    AtScaleU30 (physLeafBndSpec D den tri pvec k) := by
  unfold AtScaleU30 physLeafBndSpec
  simpa using Q0_eq_u30_frac.symm

theorem physLeafBndSpec_lMaxSq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int) (k : Fin D.B) :
    (4 : ℝ) ≤ ((physLeafBndSpec D den tri pvec k).lMaxSq : ℝ) := by
  simp [physLeafBndSpec]

theorem physLeafFaceSpec_weight_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (vMap : Fin D.m → Nat) (fMap : D.Face → Nat)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (f : D.Face) (w0 w1 w2 e0 e1 e2 : Nat) (s0 s1 s2 : Int) (ordered : Bool)
    (hCornersPerm : (tri.faces.getD (fMap f) #[]).toList.Perm
      [(w0, e0, s0), (w1, e1, s1), (w2, e2, s2)])
    (he0 : edgeVerts e0 = ((positiveTriangle f).b, (positiveTriangle f).c) ∨
      edgeVerts e0 = ((positiveTriangle f).c, (positiveTriangle f).b))
    (he1 : edgeVerts e1 = ((positiveTriangle f).c, (positiveTriangle f).a) ∨
      edgeVerts e1 = ((positiveTriangle f).a, (positiveTriangle f).c))
    (he2 : edgeVerts e2 = ((positiveTriangle f).a, (positiveTriangle f).b) ∨
      edgeVerts e2 = ((positiveTriangle f).b, (positiveTriangle f).a)) :
    physTriFaceWeight D den tri pvec vMap fMap
        (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f =
      physicalFaceWeight (physLeafFaceSpec D den tri pvec vMap f e0 e1 e2 s0 s1 s2 ordered) D f :=
  physTriFaceWeight_eq_physicalFaceWeight D hU den tri pvec vMap fMap edgeVerts f
    (physLeafFaceSpec D den tri pvec vMap f e0 e1 e2 s0 s1 s2 ordered)
    w0 w1 w2 e0 e1 e2 s0 s1 s2 hCornersPerm he0 he1 he2
    (by simp [physLeafFaceSpec]) (by simp [physLeafFaceSpec]) (by simp [physLeafFaceSpec])
    (by simp [physLeafFaceSpec]) (by simp [physLeafFaceSpec]) (by simp [physLeafFaceSpec])
    (by simp [physLeafFaceSpec]) (by simp [physLeafFaceSpec]) (by simp [physLeafFaceSpec])

theorem physLeafBndSpec_weight_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (edgeVerts : Nat → Fin D.m × Fin D.m) (k : Fin D.B)
    (hB : tri.B = D.B)
    (hEdge : edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
        (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
      edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
        (D.boundary.owner (D.boundary.next k), D.boundary.owner k)) :
    physTriBndWeight D den tri pvec (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k =
      boundaryEdgeWeight (physLeafBndSpec D den tri pvec k) D k (D.boundary.next k) :=
  physTriBndWeight_eq_boundaryEdgeWeight_of_phys D den tri pvec edgeVerts k
    (physLeafBndSpec D den tri pvec k) hB hEdge
    (by simp [physLeafBndSpec]) (by simp [physLeafBndSpec]) (by simp [physLeafBndSpec])
    (by simp [physLeafBndSpec]) (by simp [physLeafBndSpec]) (by simp [physLeafBndSpec])
    (by simp [physLeafBndSpec]) (by simp [physLeafBndSpec]) (by simp [physLeafBndSpec])
    rfl rfl

/-- **Direct Discharger of `hFaceK2` for `Frontend.SkeletonForward.phys_leaf_forward_excluded_of_cover`**:
transfers `K2FaceBoxCert` on `physLeafFaceSpec` directly from raw `D`, `hT`, and
triangulation corner-edge alignment `(vMap, fMap, edgeVerts)`. -/
theorem physLeaf_faceK2_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : PhysLeafCert} (wordIdx : Nat)
    (vMap : Fin D.m ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).nVerts)
    (fMap : D.Face ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hFaceAlignCert : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ f : D.Face,
        ∃ w0 w1 w2 e0 e1 e2 s0 s1 s2 ordered,
          (tri.faces.getD (fMap f).val #[]).toList.Perm
            [(w0, e0, s0), (w1, e1, s1), (w2, e2, s2)] ∧
          (edgeVerts e0 = ((positiveTriangle f).b, (positiveTriangle f).c) ∨
           edgeVerts e0 = ((positiveTriangle f).c, (positiveTriangle f).b)) ∧
          (edgeVerts e1 = ((positiveTriangle f).c, (positiveTriangle f).a) ∨
           edgeVerts e1 = ((positiveTriangle f).a, (positiveTriangle f).c)) ∧
          (edgeVerts e2 = ((positiveTriangle f).a, (positiveTriangle f).b) ∨
           edgeVerts e2 = ((positiveTriangle f).b, (positiveTriangle f).a)) ∧
          K2FaceBoxCert
            (physLeafFaceSpec D cert.den tri pvec (fun v => (vMap v).val) f e0 e1 e2 s0 s1 s2 ordered)
            (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0)) :
    ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ f : D.Face,
        ∃ (sp : FaceSpec),
          (sp.ordered = false ∨ IsSymmetricFaceSpec sp) ∧
          ((∃ t : BoxTree 2,
              checkFaceTree sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0) t = true) ∨
           (∃ depth : Nat,
              autoCheckFace sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0) depth = true)) ∧
          physTriFaceWeight D cert.den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val)
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f ≤
            physicalFaceWeight sp D f := by
  intro pvecs hpv tri pvec f
  obtain ⟨w0, w1, w2, e0, e1, e2, s0, s1, s2, ordered, hPerm, he0, he1, he2, hCert⟩ :=
    hFaceAlignCert pvecs hpv f
  refine ⟨physLeafFaceSpec D cert.den tri pvec (fun v => (vMap v).val) f e0 e1 e2 s0 s1 s2 ordered,
    hCert.hord, hCert.hcert, le_of_eq ?_⟩
  exact physLeafFaceSpec_weight_eq D hT.1 cert.den tri pvec
    (fun v => (vMap v).val) (fun f => (fMap f).val) edgeVerts f
    w0 w1 w2 e0 e1 e2 s0 s1 s2 ordered hPerm he0 he1 he2

/-- **Direct Discharger of `hBndK2` for `Frontend.SkeletonForward.phys_leaf_forward_excluded_of_cover`**:
transfers `K2BoundaryBoxCert` on `physLeafBndSpec` directly from raw `D` and
boundary edge alignment. -/
theorem physLeaf_bndK2_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    {cert : PhysLeafCert} (wordIdx : Nat)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hB : (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).B = D.B)
    (hBndAlignCert : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ k : Fin D.B,
        (edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
            (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
         edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
            (D.boundary.owner (D.boundary.next k), D.boundary.owner k)) ∧
        K2BoundaryBoxCert (physLeafBndSpec D cert.den tri pvec k)
          (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0)) :
    ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ k : Fin D.B,
        ∃ (sp : BoundarySpec),
          AtScaleU30 sp ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ) ∧
          ((∃ t : BoxTree 3,
              checkBoundaryTree sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) t = true) ∨
           (∃ depth : Nat,
              autoCheckBoundary sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) depth = true)) ∧
          physTriBndWeight D cert.den tri pvec
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k ≤
            boundaryEdgeWeight sp D k (D.boundary.next k) := by
  intro pvecs hpv tri pvec k
  obtain ⟨hEdge, hCert⟩ := hBndAlignCert pvecs hpv k
  refine ⟨physLeafBndSpec D cert.den tri pvec k,
    physLeafBndSpec_atScaleU30 D cert.den tri pvec k,
    physLeafBndSpec_lMaxSq D cert.den tri pvec k,
    hCert.hcert, le_of_eq ?_⟩
  exact physLeafBndSpec_weight_eq D cert.den tri pvec edgeVerts k hB hEdge

/-- **Evaluator-Agnostic `PhysLeafRealization` & Exclusion Directly from Raw `D`**:
discharges `FixedSkeletonDP.checkPhysLeaf cert = true → False` using ANY
`K2FaceCert` and `K2BoundaryCert` (whether `BoxTree`, `autoCheck`, or ANY
proved-sound fast evaluator via `CertifiedK2Oracle.ofFastEvaluators`). -/
theorem phys_leaf_excluded_of_certifiedK2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : PhysLeafCert} (hchk : checkPhysLeaf cert = true)
    (wordIdx : Nat) (hWordLt : wordIdx < cert.words.size)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (vMap : Fin D.m ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).nVerts)
    (hVBound : ∀ k : Fin D.B, (vMap (D.boundary.owner k)).val = k.val)
    (fMap : D.Face ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hFaceK2 : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ f : D.Face,
        ∃ (sp : FaceSpec),
          K2FaceCert sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (fMap f).val 0) 0) ∧
          physTriFaceWeight D cert.den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val)
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f ≤
            physicalFaceWeight sp D f)
    (hBndK2 : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ k : Fin D.B,
        ∃ (sp : BoundarySpec),
          (4 : ℝ) ≤ (sp.lMaxSq : ℝ) ∧
          K2BoundaryCert sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) ∧
          physTriBndWeight D cert.den tri pvec
            (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k ≤
            boundaryEdgeWeight sp D k (D.boundary.next k)) :
    False := by
  have hchkSave := hchk
  unfold checkPhysLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hdenPos, _⟩, _⟩, _⟩, _⟩, _⟩, hDec⟩ := hchk
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  refine phys_leaf_excluded hchkSave
    { faceVal := oracleBoundVal cert.faceBounds
      bndVal := oracleBoundVal cert.bndBounds
      oracle := k3OracleValid_of_oracleBoundVal cert.faceBounds cert.bndBounds
      wordIdx := wordIdx
      hWordLt := hWordLt
      telescoping := fun pvecs hpv => by
        rw [hpv] at hDec
        simp only [Bool.and_eq_true, beq_iff_eq] at hDec
        have hWordOk := List.all_eq_true.mp hDec.2 wordIdx (List.mem_range.mpr hWordLt)
        let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD wordIdx #[]
        change checkPhysWord cert tri pvec = true at hWordOk
        unfold checkPhysWord at hWordOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hWordOk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTriN, hTriB⟩, hTriE⟩, _⟩, _⟩, hTriFsz⟩, hTriBsz⟩,
          hFaceIdxSz⟩, hBndIdxSz⟩, _⟩, _⟩, ⟨hBal, _⟩⟩ := hWordOk
        have hTriND : tri.nVerts = D.m := hTriN.trans hN
        have hTriBD : tri.B = D.B := hTriB.trans hB
        have hTriBCard : tri.bndEdges.size = D.B := by omega
        have hBal' : checkPhysEdgeBalance tri
            ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
            ((List.range tri.nEdges).toArray.map fun ei =>
              pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true := by
          simpa [hTriN, hTriE] using hBal
        have hCons := physTri_telescoping_conservation D hT.1 hdenNe hTriND hTriBD hTriBCard
          vMap hVBound fMap hBal' (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts)
        have hFaceLe :
            (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
              (fun v => (vMap v).val) (fun f => (fMap f).val)
              (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f) ≤
            (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
          have h1 :
              (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
                (fun v => (vMap v).val) (fun f => (fMap f).val)
                (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) f) ≤
              ∑ f : D.Face,
                oracleBoundVal cert.faceBounds (tri.faceBoundIdxs.getD (fMap f).val 0) :=
            Finset.sum_le_sum fun f _ => by
              obtain ⟨sp, hCert, hle⟩ := hFaceK2 pvecs hpv f
              exact hle.trans (hCert.physicalFaceWeight_le D hT.1 f)
          have h2 :
              (∑ f : D.Face,
                oracleBoundVal cert.faceBounds (tri.faceBoundIdxs.getD (fMap f).val 0)) =
              (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
            rw [← Equiv.sum_comp fMap.symm]
            simp only [Equiv.apply_symm_apply]
            have hSzEq : tri.faces.size = tri.faceBoundIdxs.size := by omega
            rw [← Equiv.sum_comp (finCongr hSzEq.symm), Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.cast_mk]
            have hiLt : i < tri.faceBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hiLt]
          linarith
        have hBndLe :
            (∑ k : Fin D.B, physTriBndWeight D cert.den tri pvec
              (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k) ≤
            (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
          have h1 :
              (∑ k : Fin D.B, physTriBndWeight D cert.den tri pvec
                (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) k) ≤
              ∑ k : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD k.val 0) :=
            Finset.sum_le_sum fun k _ => by
              obtain ⟨sp, hlmax, hCert, hle⟩ := hBndK2 pvecs hpv k
              exact hle.trans (hCert.ordinary_boundary_le D hT.1 hlmax k)
          have h2 :
              (∑ k : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD k.val 0)) =
              (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
            have hSzEq : D.B = tri.bndBoundIdxs.size := by omega
            rw [← Equiv.sum_comp (finCongr hSzEq.symm), Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.cast_mk]
            have hiLt : i < tri.bndBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hiLt]
          linarith
        have hIntEq :
            ((List.range (cert.nTarget - cert.B)).map fun k => pvec.getD (1 + cert.B + k) 0).sum =
            ((List.range (tri.nVerts - tri.B)).map fun k => pvec.getD (1 + tri.B + k) 0).sum := by
          rw [hTriN, hTriB]
        have hPiNeg :
            (((-2 * (pvec.getD 0 0 +
              ((List.range (cert.nTarget - cert.B)).map fun k =>
                pvec.getD (1 + cert.B + k) 0).sum) : Int) : ℝ) / (cert.den : ℝ)) * Real.pi =
            -(2 * Real.pi * (((pvec.getD 0 0 +
              ((List.range (tri.nVerts - tri.B)).map fun k =>
                pvec.getD (1 + tri.B + k) 0).sum : Int) : ℝ) / (cert.den : ℝ))) := by
          rw [hIntEq]
          push_cast
          ring
        dsimp only
        rw [hPiNeg]
        linarith }

/-- **Single-Oracle `PhysLeaf` Exclusion Directly from `CertifiedK2Oracle`**:
plugs any `O: CertifiedK2Oracle cert.faceBounds cert.bndBounds #[]` (including
fast evaluators via `CertifiedK2Oracle.ofFastEvaluators`) directly into
`phys_leaf_excluded_of_certifiedK2` by matching `physLeafFaceSpec` and
`physLeafBndSpec` against `O.faceSpec` and `O.bndSpec`. -/
theorem phys_leaf_excluded_of_certifiedK2_oracle
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : PhysLeafCert} (hchk : checkPhysLeaf cert = true)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds #[])
    (wordIdx : Nat) (hWordLt : wordIdx < cert.words.size)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (vMap : Fin D.m ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).nVerts)
    (hVBound : ∀ k : Fin D.B, (vMap (D.boundary.owner k)).val = k.val)
    (fMap : D.Face ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hTriB : (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).B = D.B)
    (hFaceMatch : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ f : D.Face,
        let fIdx := tri.faceBoundIdxs.getD (fMap f).val 0
        fIdx < cert.faceBounds.size ∧
        ∃ w0 w1 w2 e0 e1 e2 s0 s1 s2 ordered,
          (tri.faces.getD (fMap f).val #[]).toList.Perm
            [(w0, e0, s0), (w1, e1, s1), (w2, e2, s2)] ∧
          (edgeVerts e0 = ((positiveTriangle f).b, (positiveTriangle f).c) ∨
           edgeVerts e0 = ((positiveTriangle f).c, (positiveTriangle f).b)) ∧
          (edgeVerts e1 = ((positiveTriangle f).c, (positiveTriangle f).a) ∨
           edgeVerts e1 = ((positiveTriangle f).a, (positiveTriangle f).c)) ∧
          (edgeVerts e2 = ((positiveTriangle f).a, (positiveTriangle f).b) ∨
           edgeVerts e2 = ((positiveTriangle f).b, (positiveTriangle f).a)) ∧
          O.faceSpec fIdx =
            physLeafFaceSpec D cert.den tri pvec (fun v => (vMap v).val) f e0 e1 e2 s0 s1 s2 ordered)
    (hBndMatch : ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
      let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      let pvec := pvecs.getD wordIdx #[]
      ∀ k : Fin D.B,
        let bIdx := tri.bndBoundIdxs.getD k.val 0
        bIdx < cert.bndBounds.size ∧
        (edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
            (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
         edgeVerts (tri.bndEdges.getD k.val (0, 0, 0)).2.2 =
            (D.boundary.owner (D.boundary.next k), D.boundary.owner k)) ∧
        O.bndSpec bIdx = physLeafBndSpec D cert.den tri pvec k) :
    False := by
  refine phys_leaf_excluded_of_certifiedK2 D hT hchk wordIdx hWordLt hN hB
    vMap hVBound fMap edgeVerts ?_ ?_
  · intro pvecs hpv tri pvec f
    obtain ⟨hIdxLt, w0, w1, w2, e0, e1, e2, s0, s1, s2, ordered, hPerm, he0, he1, he2, hSpEq⟩ :=
      hFaceMatch pvecs hpv f
    refine ⟨O.faceSpec (tri.faceBoundIdxs.getD (fMap f).val 0),
      O.faceCert _ hIdxLt, ?_⟩
    rw [hSpEq]
    exact le_of_eq (physLeafFaceSpec_weight_eq D hT.1 cert.den tri pvec
      (fun v => (vMap v).val) (fun f => (fMap f).val) edgeVerts f
      w0 w1 w2 e0 e1 e2 s0 s1 s2 ordered hPerm he0 he1 he2)
  · intro pvecs hpv tri pvec k
    obtain ⟨hIdxLt, hEdge, hSpEq⟩ := hBndMatch pvecs hpv k
    refine ⟨O.bndSpec (tri.bndBoundIdxs.getD k.val 0),
      ?_, O.bndCert _ hIdxLt, ?_⟩
    · rw [hSpEq]; exact physLeafBndSpec_lMaxSq D cert.den tri pvec k
    · rw [hSpEq]
      exact le_of_eq (physLeafBndSpec_weight_eq D cert.den tri pvec edgeVerts k hTriB hEdge)

/-- **Fixed-Skeleton Cyclic DP (`FixedSkeletonDP`) `BoxTree` K2 Oracle Discharger (Full Complex)**:
discharges both `hFaceBound` and `hBndBound` of
`Frontend.SkeletonForward.physicalTableTelescoping_fullComplex_of_cover` directly
from raw `D`, `hT`, `W: GlobalDualWeights D`, and `CertifiedK2BoxOracle`. -/
theorem k301_k2Oracle_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} (W : GlobalDualWeights D)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds #[])
    (faceSlot : D.Face → Nat)
    (hFaceLt : ∀ f : D.Face, faceSlot f < cert.faceBounds.size)
    (hFaceAlign : ∀ f : D.Face,
      let t := positiveTriangle f
      let sp := O.faceSpec (faceSlot f)
      (sp.p0 : ℝ) = W.p t.a ∧ (sp.p1 : ℝ) = W.p t.b ∧ (sp.p2 : ℝ) = W.p t.c ∧
      (sp.l0 : ℝ) = W.lx (t.b, t.c) ∧ (sp.l1 : ℝ) = W.lx (t.c, t.a) ∧ (sp.l2 : ℝ) = W.lx (t.a, t.b) ∧
      (sp.m0 : ℝ) = W.le (t.b, t.c) ∧ (sp.m1 : ℝ) = W.le (t.c, t.a) ∧ (sp.m2 : ℝ) = W.le (t.a, t.b))
    (bndSlot : Fin D.B → Nat)
    (hBndLt : ∀ k : Fin D.B, bndSlot k < cert.bndBounds.size)
    (hBndLmax : ∀ k : Fin D.B, (4 : ℝ) ≤ ((O.bndSpec (bndSlot k)).lMaxSq : ℝ))
    (hBndAlign : ∀ k : Fin D.B,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndSpec (bndSlot k))) :
    (∀ f : D.Face,
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f)) ∧
    (∀ k : Fin D.B,
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k)) := by
  constructor
  · intro f
    have hc := O.faceCert (faceSlot f) (hFaceLt f)
    obtain ⟨hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2⟩ := hFaceAlign f
    rcases hc.hcert with ⟨t, htree⟩ | ⟨depth, hauto⟩
    · exact physicalFaceBound_of_dualFaceWeight_tree hT.1 W f (O.faceSpec (faceSlot f))
        (cert.faceBounds.getD (faceSlot f) 0) t hc.hord htree
        hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2
    · exact physicalFaceBound_of_dualFaceWeight_auto hT.1 W f (O.faceSpec (faceSlot f))
        (cert.faceBounds.getD (faceSlot f) 0) depth hc.hord hauto
        hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2
  · intro k
    have hc := O.bndCert (bndSlot k) (hBndLt k)
    have hA := hBndAlign k
    rcases hc.hcert with ⟨t, htree⟩ | ⟨depth, hauto⟩
    · exact physicalBndBound_of_dualBoundaryWeight_tree W k (O.bndSpec (bndSlot k))
        (cert.bndBounds.getD (bndSlot k) 0) t hc.hQ (hBndLmax k) htree
        hA.hL hA.hpi hA.hpj hA.hlx hA.hle hA.hp1i hA.hp1j hA.hp2i hA.hp2j hA.hwi hA.hwj
    · exact physicalBndBound_of_dualBoundaryWeight_auto W k (O.bndSpec (bndSlot k))
        (cert.bndBounds.getD (bndSlot k) 0) depth hc.hQ (hBndLmax k) hauto
        hA.hL hA.hpi hA.hpj hA.hlx hA.hle hA.hp1i hA.hp1j hA.hp2i hA.hp2j hA.hwi hA.hwj

/-- **Fixed-Skeleton Cyclic DP (`FixedSkeletonDP`) `BoxTree` K2 Oracle Discharger (Excised Ear `e_1 = 1`)**:
discharges `hFaceBound`, `hBndBound`, AND `hCutBound` (`D_cut`, auto-discharging
cut-chord adjacency from `hEar: isRawOOOEars D kEar`) of
`Frontend.SkeletonForward.physicalTableTelescoping_excisedEar_of_cover`. -/
theorem k301_excisedEar_k2Oracle_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert}
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (O : CertifiedK2BoxOracle cert.faceBounds cert.bndBounds #[])
    (faceSlot : D.Face → Nat)
    (hFaceLt : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      faceSlot f < cert.faceBounds.size)
    (hFaceAlign : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      let t := positiveTriangle f
      let sp := O.faceSpec (faceSlot f)
      (sp.p0 : ℝ) = W.p t.a ∧ (sp.p1 : ℝ) = W.p t.b ∧ (sp.p2 : ℝ) = W.p t.c ∧
      (sp.l0 : ℝ) = W.lx (t.b, t.c) ∧ (sp.l1 : ℝ) = W.lx (t.c, t.a) ∧ (sp.l2 : ℝ) = W.lx (t.a, t.b) ∧
      (sp.m0 : ℝ) = W.le (t.b, t.c) ∧ (sp.m1 : ℝ) = W.le (t.c, t.a) ∧ (sp.m2 : ℝ) = W.le (t.a, t.b))
    (bndSlot : Fin D.B → Nat)
    (hBndLt : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      bndSlot k < cert.bndBounds.size)
    (hBndLmax : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      (4 : ℝ) ≤ ((O.bndSpec (bndSlot k)).lMaxSq : ℝ))
    (hBndAlign : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndSpec (bndSlot k)))
    (cutSlot : Nat)
    (hCutLt : cutSlot < cert.bndBounds.size)
    (hCutEnf : (O.bndSpec cutSlot).enforceLo = false)
    (hCutCm : 2 ≤ (O.bndSpec cutSlot).cutMult)
    (hCutLmax : (4 : ℝ) ≤ ((O.bndSpec cutSlot).lMaxSq : ℝ))
    (hCutAlign : BoundaryWeightAlignment D W (ownerPrev D kEar) 2 wCutL wCutR (O.bndSpec cutSlot)) :
    (∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot f) 0) (dualFaceWeight W f)) ∧
    (∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot k) 0) (dualBoundaryWeight W k)) ∧
    PhysicalBndBound D (cert.bndBounds.getD cutSlot 0)
      (dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    have hc := O.faceCert (faceSlot f) (hFaceLt f hf)
    obtain ⟨hp0, hp1, hp2, hl0, hl1, hl2, hm0, hm1, hm2⟩ := hFaceAlign f hf
    rcases hc.hcert with ⟨t, htree⟩ | ⟨depth, hauto⟩
    · exact physicalFaceBound_of_dualFaceWeight_tree hT.1 W f (O.faceSpec (faceSlot f))
        (cert.faceBounds.getD (faceSlot f) 0) t hc.hord htree
        hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2
    · exact physicalFaceBound_of_dualFaceWeight_auto hT.1 W f (O.faceSpec (faceSlot f))
        (cert.faceBounds.getD (faceSlot f) 0) depth hc.hord hauto
        hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2
  · intro k hk
    have hc := O.bndCert (bndSlot k) (hBndLt k hk)
    have hA := hBndAlign k hk
    rcases hc.hcert with ⟨t, htree⟩ | ⟨depth, hauto⟩
    · exact physicalBndBound_of_dualBoundaryWeight_tree W k (O.bndSpec (bndSlot k))
        (cert.bndBounds.getD (bndSlot k) 0) t hc.hQ (hBndLmax k hk) htree
        hA.hL hA.hpi hA.hpj hA.hlx hA.hle hA.hp1i hA.hp1j hA.hp2i hA.hp2j hA.hwi hA.hwj
    · exact physicalBndBound_of_dualBoundaryWeight_auto W k (O.bndSpec (bndSlot k))
        (cert.bndBounds.getD (bndSlot k) 0) depth hc.hQ (hBndLmax k hk) hauto
        hA.hL hA.hpi hA.hpj hA.hlx hA.hle hA.hp1i hA.hp1j hA.hp2i hA.hp2j hA.hwi hA.hwj
  · have hc := O.bndCert cutSlot hCutLt
    rcases hc.hcert with ⟨t, htree⟩ | ⟨depth, hauto⟩
    · exact physicalBndBound_of_dualCutBoundaryWeight_tree hEar W wCutL wCutR (O.bndSpec cutSlot)
        (cert.bndBounds.getD cutSlot 0) t hc.hQ hCutEnf hCutCm hCutLmax htree
        hCutAlign.hL hCutAlign.hpi hCutAlign.hpj hCutAlign.hlx hCutAlign.hle
        hCutAlign.hp1i hCutAlign.hp1j hCutAlign.hp2i hCutAlign.hp2j hCutAlign.hwi hCutAlign.hwj
    · exact physicalBndBound_of_dualCutBoundaryWeight_auto hEar W wCutL wCutR (O.bndSpec cutSlot)
        (cert.bndBounds.getD cutSlot 0) depth hc.hQ hCutEnf hCutCm hCutLmax hauto
        hCutAlign.hL hCutAlign.hpi hCutAlign.hpj hCutAlign.hlx hCutAlign.hle
        hCutAlign.hp1i hCutAlign.hp1j hCutAlign.hp2i hCutAlign.hp2j hCutAlign.hwi hCutAlign.hwj

private theorem finset_sum_eq_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- **Evaluator-Agnostic Full-Complex Telescoping Inequality for `FixedSkeletonDP`**:
discharges table `j`'s real telescoping lower bound directly from raw `D`, `hT`,
and ANY `CertifiedK2Oracle` (including fast evaluators and ALL 6 face permutations). -/
theorem k301_fullComplex_telescoping_of_certifiedK2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds #[])
    (faceSlot : D.Face → Nat)
    (hFaceLt : ∀ f : D.Face, faceSlot f < cert.faceBounds.size)
    (hFaceAlign : ∀ f : D.Face, FaceVertexAlignment D W f (O.faceSpec (faceSlot f)))
    (bndSlot : Fin D.B → Nat)
    (hBndLt : ∀ k : Fin D.B, bndSlot k < cert.bndBounds.size)
    (hBndLmax : ∀ k : Fin D.B, (4 : ℝ) ≤ ((O.bndSpec (bndSlot k)).lMaxSq : ℝ))
    (hBndAlign : ∀ k : Fin D.B,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndSpec (bndSlot k)))
    (hFacePerm : ((Finset.univ : Finset D.Face).toList.map faceSlot).Perm
      (allTableFaceIdxs cert cycleSteps j))
    (hBndPerm : ((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).Perm
      (allTableBndIdxs cert cycleSteps j))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    0 ≤ evalTableTermReal cert.den
        (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
        (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den
          (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
          (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
  rw [sum_evalTableTermReal_eq_flattened]
  have htel := global_telescoping_nonneg D hT.1 W hpsi
  have hFaceLe : (∑ f : D.Face, dualFaceWeight W f) ≤
      ((allTableFaceIdxs cert cycleSteps j).map (oracleBoundVal cert.faceBounds)).sum := by
    have h1 : (∑ f : D.Face, dualFaceWeight W f) ≤
        ∑ f : D.Face, oracleBoundVal cert.faceBounds (faceSlot f) :=
      Finset.sum_le_sum fun f _ =>
        (hFaceAlign f).dualFaceWeight_le_of_cert hT.1 (O.faceCert (faceSlot f) (hFaceLt f))
    have h2 : (∑ f : D.Face, oracleBoundVal cert.faceBounds (faceSlot f)) =
        (((Finset.univ : Finset D.Face).toList.map faceSlot).map
          (oracleBoundVal cert.faceBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum]; rfl
    rw [h2, (hFacePerm.map (oracleBoundVal cert.faceBounds)).sum_eq] at h1
    exact h1
  have hBndLe : (∑ k : Fin D.B, dualBoundaryWeight W k) ≤
      ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum := by
    have h1 : (∑ k : Fin D.B, dualBoundaryWeight W k) ≤
        ∑ k : Fin D.B, oracleBoundVal cert.bndBounds (bndSlot k) :=
      Finset.sum_le_sum fun k _ => by
        rw [(hBndAlign k).dualBoundaryWeight_eq]
        exact (O.bndCert (bndSlot k) (hBndLt k)).ordinary_boundary_le D hT.1 (hBndLmax k) k
    have h2 : (∑ k : Fin D.B, oracleBoundVal cert.bndBounds (bndSlot k)) =
        (((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).map
          (oracleBoundVal cert.bndBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum]; rfl
    rw [h2, (hBndPerm.map (oracleBoundVal cert.bndBounds)).sum_eq] at h1
    exact h1
  have hPiLe : -(2 * W.L + 2 * ∑ v ∈ D.interiorSites, W.p v) * Real.pi ≤
      ((allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) * Real.pi :=
    mul_le_mul_of_nonneg_right hPiMatch Real.pi_pos.le
  linarith

/-- **Evaluator-Agnostic Excised-Ear (`e_1 = 1`) Telescoping Inequality for `FixedSkeletonDP`**:
discharges table `j`'s real telescoping lower bound directly from raw `D`, `hT`,
raw `hEar: isRawOOOEars D kEar`, and ANY `CertifiedK2Oracle` (including fast evaluators). -/
theorem k301_excisedEar_telescoping_of_certifiedK2
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : FixedSkeletonDPCert} {cycleSteps : List DPTransEdge} {j : Nat}
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ)
    (hpsi : ∀ k : Fin D.B, k ≠ kEar → excisedPsiCoeff W kEar wCutL wCutR k ≤ 0)
    (O : CertifiedK2Oracle cert.faceBounds cert.bndBounds #[])
    (faceSlot : D.Face → Nat)
    (hFaceLt : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      faceSlot f < cert.faceBounds.size)
    (hFaceAlign : ∀ f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar),
      FaceVertexAlignment D W f (O.faceSpec (faceSlot f)))
    (bndSlot : Fin D.B → Nat)
    (hBndLt : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      bndSlot k < cert.bndBounds.size)
    (hBndLmax : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      (4 : ℝ) ≤ ((O.bndSpec (bndSlot k)).lMaxSq : ℝ))
    (hBndAlign : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndSpec (bndSlot k)))
    (cutSlot : Nat)
    (hCutLt : cutSlot < cert.bndBounds.size)
    (hCutEnf : (O.bndSpec cutSlot).enforceLo = false)
    (hCutCm : 2 ≤ (O.bndSpec cutSlot).cutMult)
    (hCutLmax : (4 : ℝ) ≤ ((O.bndSpec cutSlot).lMaxSq : ℝ))
    (hCutAlign : BoundaryWeightAlignment D W (ownerPrev D kEar) 2 wCutL wCutR (O.bndSpec cutSlot))
    (hFacePerm : (((Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)).toList.map faceSlot).Perm
      (allTableFaceIdxs cert cycleSteps j))
    (hBndPerm : (cutSlot :: (((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)).toList.map bndSlot).Perm
      (allTableBndIdxs cert cycleSteps j))
    (hPiMatch : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) ≤
      (allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) :
    0 ≤ evalTableTermReal cert.den
        (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
        (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
      (cycleSteps.map fun tr =>
        evalTableTermReal cert.den
          (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
          (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
  rw [sum_evalTableTermReal_eq_flattened]
  have htel := excised_ear_telescoping_nonneg D hT.1 hEar W wCutL wCutR hpsi
  let sExc := (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)
  let bOrd := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)
  have hFaceLe : (∑ f ∈ sExc, dualFaceWeight W f) ≤
      ((allTableFaceIdxs cert cycleSteps j).map (oracleBoundVal cert.faceBounds)).sum := by
    have h1 : (∑ f ∈ sExc, dualFaceWeight W f) ≤
        ∑ f ∈ sExc, oracleBoundVal cert.faceBounds (faceSlot f) :=
      Finset.sum_le_sum fun f hf =>
        (hFaceAlign f hf).dualFaceWeight_le_of_cert hT.1 (O.faceCert (faceSlot f) (hFaceLt f hf))
    have h2 : (∑ f ∈ sExc, oracleBoundVal cert.faceBounds (faceSlot f)) =
        ((sExc.toList.map faceSlot).map (oracleBoundVal cert.faceBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum]; rfl
    rw [h2, (hFacePerm.map (oracleBoundVal cert.faceBounds)).sum_eq] at h1
    exact h1
  have hBndLe : (∑ k ∈ bOrd, dualBoundaryWeight W k) +
      dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR ≤
      ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum := by
    have h1 : (∑ k ∈ bOrd, dualBoundaryWeight W k) ≤
        ∑ k ∈ bOrd, oracleBoundVal cert.bndBounds (bndSlot k) :=
      Finset.sum_le_sum fun k hk => by
        rw [(hBndAlign k hk).dualBoundaryWeight_eq]
        exact (O.bndCert (bndSlot k) (hBndLt k hk)).ordinary_boundary_le D hT.1 (hBndLmax k hk) k
    have h2 : (∑ k ∈ bOrd, oracleBoundVal cert.bndBounds (bndSlot k)) =
        ((bOrd.toList.map bndSlot).map (oracleBoundVal cert.bndBounds)).sum := by
      rw [List.map_map, ← finset_sum_eq_toList_map_sum]; rfl
    have hCutCert := O.bndCert cutSlot hCutLt
    let cutSp : CutChordSpec := ⟨O.bndSpec cutSlot, hCutCert.hQ, hCutEnf, hCutCm, hCutLmax⟩
    have hCut : dualCutBoundaryWeight W (ownerPrev D kEar) wCutL wCutR ≤
        oracleBoundVal cert.bndBounds cutSlot := by
      rw [hCutAlign.dualCutBoundaryWeight_eq]
      exact hCutCert.dcut_le_of_ear (sp := cutSp) D hT.1 hEar
    have h3 : oracleBoundVal cert.bndBounds cutSlot +
        ((bOrd.toList.map bndSlot).map (oracleBoundVal cert.bndBounds)).sum =
        ((allTableBndIdxs cert cycleSteps j).map (oracleBoundVal cert.bndBounds)).sum := by
      have hp := (hBndPerm.map (oracleBoundVal cert.bndBounds)).sum_eq
      simpa [List.map_cons, List.sum_cons] using hp
    linarith
  have hPiLe : -(2 * W.L + 2 * ∑ v ∈ D.interiorSites, W.p v) * Real.pi ≤
      ((allTablePiAngleNum cert cycleSteps j : ℝ) / (cert.den : ℝ)) * Real.pi :=
    mul_le_mul_of_nonneg_right hPiMatch Real.pi_pos.le
  linarith

/-- **Evaluator-Agnostic Fixed-Skeleton Exclusion Theorem**:
directly combines a checked `FixedSkeletonDPCert` with any per-table semantic
telescoping proof (from `k301_fullComplex_telescoping_of_certifiedK2` or
`k301_excisedEar_telescoping_of_certifiedK2`) to conclude `False`. -/
theorem fixed_skeleton_excluded_of_certifiedK2
    {cert : FixedSkeletonDPCert} (hchk : checkFixedSkeletonDP cert = true)
    (s0Local g0 e1Prox0 : Nat)
    (hStartMem : (s0Local, g0) ∈ cert.startStates.toList)
    (hProxMem : e1Prox0 ∈
      (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]))
    (cycleSteps : List DPTransEdge)
    (hKPos : 0 < cert.K) (hLen : cycleSteps.length = cert.K)
    (hStepMem : ∀ (t : Nat) (ht : t < cert.K),
      cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList)
    (states : List DPState) (hStatesLen : states.length = cert.K)
    (hInit : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState cert.filter s0Local g0 e1Prox0 =
      some (states[0]'(by omega)))
    (hAdvance : ∀ (t : Nat) (ht : t + 1 < cert.K),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState cert.filter t (states[t]'(by omega))
        (cycleSteps[t]'(by omega)) = some (states[t + 1]'(by omega)))
    (hAccept : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState cert.filter s0Local g0 e1Prox0
      (states[cert.K - 1]'(by omega)) (cycleSteps[cert.K - 1]'(by omega)) = true)
    (hTel : ∀ j < cert.kTables,
      0 ≤ evalTableTermReal cert.den
          (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
          (cert.fixedTerms.getD j ⟨#[], #[], 0⟩) +
        (cycleSteps.map fun tr =>
          evalTableTermReal cert.den
            (oracleBoundVal cert.faceBounds) (oracleBoundVal cert.bndBounds)
            (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum) :
    False :=
  fixed_skeleton_dp_excluded hchk
    { faceVal := oracleBoundVal cert.faceBounds
      bndVal := oracleBoundVal cert.bndBounds
      oracle := k3OracleValid_of_oracleBoundVal cert.faceBounds cert.bndBounds
      s0Local := s0Local
      g0 := g0
      e1Prox0 := e1Prox0
      hStartMem := hStartMem
      hProxMem := hProxMem
      cycleSteps := cycleSteps
      hKPos := hKPos
      hLen := hLen
      hStepMem := hStepMem
      states := states
      hStatesLen := hStatesLen
      hInit := hInit
      hAdvance := hAdvance
      hAccept := hAccept
      telescoping := hTel }

/-! ## Section 5: Backend 3 — Two-Deep Sector DP (`TwoDeep.ForwardRealization`) & Eq. (7)-(8) -/

/-- Evaluator-agnostic certified K2 oracle bundle specialized for a
`TwoDeepSectorDP.D2BundleCert` (`faceBounds`, `bndOrdBounds`, `bndCutBounds`). -/
structure D2CertifiedK2Oracle (cert : D2BundleCert) where
  faceSpec : Nat → FaceSpec
  faceCert : ∀ idx < cert.faceBounds.size,
    K2FaceCert (faceSpec idx) (cert.faceBounds.getD idx 0)
  bndOrdSpec : Nat → BoundarySpec
  bndOrdLmax : ∀ idx < cert.bndOrdBounds.size, (4 : ℝ) ≤ ((bndOrdSpec idx).lMaxSq : ℝ)
  bndOrdCert : ∀ idx < cert.bndOrdBounds.size,
    K2BoundaryCert (bndOrdSpec idx) (cert.bndOrdBounds.getD idx 0)
  bndCutSpec : Nat → BoundarySpec
  bndCutEnf : ∀ idx < cert.bndCutBounds.size, (bndCutSpec idx).enforceLo = false
  bndCutCm : ∀ idx < cert.bndCutBounds.size, 2 ≤ (bndCutSpec idx).cutMult
  bndCutLmax : ∀ idx < cert.bndCutBounds.size, (4 : ℝ) ≤ ((bndCutSpec idx).lMaxSq : ℝ)
  bndCutCert : ∀ idx < cert.bndCutBounds.size,
    K2BoundaryCert (bndCutSpec idx) (cert.bndCutBounds.getD idx 0)

/-- Construct `D2CertifiedK2Oracle` from a SINGLE unified
`CertifiedK2Oracle cert.faceBounds (cert.bndOrdBounds ++ cert.bndCutBounds) #[]`
(allowing ONE `CertifiedK2Oracle.ofFastEvaluators` call to feed ALL three
backends `K4`, `Skeleton`/`PhysLeaf`, and `D2` uniformly!). -/
def D2CertifiedK2Oracle.ofCertifiedK2Oracle {cert : D2BundleCert}
    (O : CertifiedK2Oracle cert.faceBounds (cert.bndOrdBounds ++ cert.bndCutBounds) #[])
    (hOrdLmax : ∀ idx < cert.bndOrdBounds.size, (4 : ℝ) ≤ ((O.bndSpec idx).lMaxSq : ℝ))
    (hCutEnf : ∀ idx < cert.bndCutBounds.size,
      (O.bndSpec (cert.bndOrdBounds.size + idx)).enforceLo = false)
    (hCutCm : ∀ idx < cert.bndCutBounds.size,
      2 ≤ (O.bndSpec (cert.bndOrdBounds.size + idx)).cutMult)
    (hCutLmax : ∀ idx < cert.bndCutBounds.size,
      (4 : ℝ) ≤ ((O.bndSpec (cert.bndOrdBounds.size + idx)).lMaxSq : ℝ)) :
    D2CertifiedK2Oracle cert where
  faceSpec := O.faceSpec
  faceCert := O.faceCert
  bndOrdSpec := O.bndSpec
  bndOrdLmax := hOrdLmax
  bndOrdCert idx hlt := by
    have hlt' : idx < (cert.bndOrdBounds ++ cert.bndCutBounds).size := by
      rw [Array.size_append]; omega
    have hget : (cert.bndOrdBounds ++ cert.bndCutBounds).getD idx 0 =
        cert.bndOrdBounds.getD idx 0 := by
      simp only [Array.getD, hlt, hlt', ↓reduceDIte]
      exact Array.getElem_append_left hlt
    simpa [hget] using O.bndCert idx hlt'
  bndCutSpec idx := O.bndSpec (cert.bndOrdBounds.size + idx)
  bndCutEnf := hCutEnf
  bndCutCm := hCutCm
  bndCutLmax := hCutLmax
  bndCutCert idx hlt := by
    have hlt' : cert.bndOrdBounds.size + idx < (cert.bndOrdBounds ++ cert.bndCutBounds).size := by
      rw [Array.size_append]; omega
    have hget : (cert.bndOrdBounds ++ cert.bndCutBounds).getD (cert.bndOrdBounds.size + idx) 0 =
        cert.bndCutBounds.getD idx 0 := by
      have hge : cert.bndOrdBounds.size ≤ cert.bndOrdBounds.size + idx := Nat.le_add_right _ _
      simp only [Array.getD, hlt, hlt', ↓reduceDIte]
      change (cert.bndOrdBounds ++ cert.bndCutBounds)[cert.bndOrdBounds.size + idx]'hlt' =
        cert.bndCutBounds[idx]'hlt
      rw [Array.getElem_append_right hge]
      simp
    simpa [hget] using O.bndCert (cert.bndOrdBounds.size + idx) hlt'

/-- Construct `D2CertifiedK2Oracle` from a `CertifiedK2BoxOracle`. -/
def D2CertifiedK2Oracle.ofBoxOracle {cert : D2BundleCert}
    (O : CertifiedK2BoxOracle cert.faceBounds (cert.bndOrdBounds ++ cert.bndCutBounds) #[])
    (hOrdLmax : ∀ idx < cert.bndOrdBounds.size, (4 : ℝ) ≤ ((O.bndSpec idx).lMaxSq : ℝ))
    (hCutEnf : ∀ idx < cert.bndCutBounds.size,
      (O.bndSpec (cert.bndOrdBounds.size + idx)).enforceLo = false)
    (hCutCm : ∀ idx < cert.bndCutBounds.size,
      2 ≤ (O.bndSpec (cert.bndOrdBounds.size + idx)).cutMult)
    (hCutLmax : ∀ idx < cert.bndCutBounds.size,
      (4 : ℝ) ≤ ((O.bndSpec (cert.bndOrdBounds.size + idx)).lMaxSq : ℝ)) :
    D2CertifiedK2Oracle cert :=
  D2CertifiedK2Oracle.ofCertifiedK2Oracle O.toCertifiedK2Oracle hOrdLmax hCutEnf hCutCm hCutLmax

/-- Construct `D2CertifiedK2Oracle` from ANY pair of proved-sound fast evaluators
`(evalFace, evalBnd)`. -/
def D2CertifiedK2Oracle.ofFastEvaluators {cert : D2BundleCert}
    (evalFace : FaceSpec → Int → Bool)
    (hFaceSound : ∀ sp b, evalFace sp b = true →
      ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
        faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ))
    (evalBnd : BoundarySpec → Int → Bool)
    (hBndSound : ∀ sp b, AtScaleU30 sp → evalBnd sp b = true →
      ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
        boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
          (b : ℝ) / (S : ℝ))
    (faceSpec : Nat → FaceSpec)
    (hFaceOrd : ∀ idx < cert.faceBounds.size,
      (faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx))
    (hFaceEval : ∀ idx < cert.faceBounds.size,
      evalFace (faceSpec idx) (cert.faceBounds.getD idx 0) = true)
    (bndOrdSpec : Nat → BoundarySpec)
    (hOrdScale : ∀ idx < cert.bndOrdBounds.size, AtScaleU30 (bndOrdSpec idx))
    (hOrdLmax : ∀ idx < cert.bndOrdBounds.size, (4 : ℝ) ≤ ((bndOrdSpec idx).lMaxSq : ℝ))
    (hOrdEval : ∀ idx < cert.bndOrdBounds.size,
      evalBnd (bndOrdSpec idx) (cert.bndOrdBounds.getD idx 0) = true)
    (bndCutSpec : Nat → BoundarySpec)
    (hCutScale : ∀ idx < cert.bndCutBounds.size, AtScaleU30 (bndCutSpec idx))
    (hCutEnf : ∀ idx < cert.bndCutBounds.size, (bndCutSpec idx).enforceLo = false)
    (hCutCm : ∀ idx < cert.bndCutBounds.size, 2 ≤ (bndCutSpec idx).cutMult)
    (hCutLmax : ∀ idx < cert.bndCutBounds.size, (4 : ℝ) ≤ ((bndCutSpec idx).lMaxSq : ℝ))
    (hCutEval : ∀ idx < cert.bndCutBounds.size,
      evalBnd (bndCutSpec idx) (cert.bndCutBounds.getD idx 0) = true) :
    D2CertifiedK2Oracle cert where
  faceSpec := faceSpec
  faceCert idx hlt := K2FaceCert.ofFastEval hFaceSound (hFaceOrd idx hlt) (hFaceEval idx hlt)
  bndOrdSpec := bndOrdSpec
  bndOrdLmax := hOrdLmax
  bndOrdCert idx hlt := K2BoundaryCert.ofFastEval hBndSound (hOrdScale idx hlt) (hOrdEval idx hlt)
  bndCutSpec := bndCutSpec
  bndCutEnf := hCutEnf
  bndCutCm := hCutCm
  bndCutLmax := hCutLmax
  bndCutCert idx hlt := K2BoundaryCert.ofFastEval hBndSound (hCutScale idx hlt) (hCutEval idx hlt)

/-- Concrete physical single-ear cut datum for a two-deep cover (`e_1 = 1`):
bundles the raw `OOO` ear `kEar`, cut-chord footprint weights `(wCutL, wCutR)`,
and the cut-boundary index `cutIdx` inside `cert.bndCutBounds`. -/
structure D2PhysicalEarCut (D : RadialStrictVoronoiCover 30 radius)
    (W : GlobalDualWeights D) (cert : D2BundleCert) (O : D2CertifiedK2Oracle cert) where
  kEar : Fin D.B
  hEar : isRawOOOEars D kEar
  wCutL : ℝ
  wCutR : ℝ
  cutIdx : Nat
  hCutLt : cutIdx < cert.bndCutBounds.size
  hCutAlign : BoundaryWeightAlignment D W (ownerPrev D kEar) 2 wCutL wCutR (O.bndCutSpec cutIdx)

/-- **Unconditional `D2PhysicalOracleCert` Constructor Directly from Raw `D`**:
works for ANY `D2CertifiedK2Oracle cert` (`BoxTree`, `autoCheck`, OR any
proved-sound fast evaluator via `D2CertifiedK2Oracle.ofFastEvaluators`).
Constructs `FlowAndDPRealization.D2PhysicalOracleCert D cert` directly for
`TwoDeep.ForwardRealization.D2PhysicalBinding.oracleCert` using realized physical
slot suprema across surviving faces, ordinary boundary edges, and optional
excised single-ear cut chord. -/
def d2_k2Oracle_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : D2BundleCert} (W : GlobalDualWeights D)
    (O : D2CertifiedK2Oracle cert)
    (survFaces : Finset D.Face)
    (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ survFaces, FaceVertexAlignment D W f (O.faceSpec (faceIdxOf f)))
    (ordBnds : Finset (Fin D.B))
    (bndOrdIdxOf : Fin D.B → Nat)
    (hOrdAlign : ∀ k ∈ ordBnds,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndOrdSpec (bndOrdIdxOf k)))
    (optCut : Option (D2PhysicalEarCut D W cert O)) :
    D2PhysicalOracleCert D cert where
  faceSpec := O.faceSpec
  faceVal idx :=
    finsetSupOr (survFaces.filter fun f => faceIdxOf f = idx)
      (dualFaceWeight W) ((cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
  face_sound idx hlt := Or.inr <| finsetSupOr_le le_rfl fun f hf => by
    obtain ⟨hfs, hfi⟩ := Finset.mem_filter.mp hf
    have hcert : K2FaceCert (O.faceSpec (faceIdxOf f)) (cert.faceBounds.getD idx 0) :=
      hfi.symm ▸ O.faceCert idx hlt
    exact (hFaceAlign f hfs).dualFaceWeight_le_of_cert hT.1 hcert
  bndOrdSpec := O.bndOrdSpec
  bndOrdVal idx :=
    finsetSupOr (ordBnds.filter fun k => bndOrdIdxOf k = idx)
      (dualBoundaryWeight W) ((cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ))
  bndOrd_sound idx hlt := Or.inr <| finsetSupOr_le le_rfl fun k hk => by
    obtain ⟨hko, hki⟩ := Finset.mem_filter.mp hk
    have hcert : K2BoundaryCert (O.bndOrdSpec (bndOrdIdxOf k)) (cert.bndOrdBounds.getD idx 0) :=
      hki.symm ▸ O.bndOrdCert idx hlt
    have hlmax : (4 : ℝ) ≤ ((O.bndOrdSpec (bndOrdIdxOf k)).lMaxSq : ℝ) :=
      hki.symm ▸ O.bndOrdLmax idx hlt
    rw [(hOrdAlign k hko).dualBoundaryWeight_eq]
    exact hcert.ordinary_boundary_le D hT.1 hlmax k
  bndCutSpec := O.bndCutSpec
  bndCutVal idx :=
    match optCut with
    | none => (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)
    | some cut =>
        if cut.cutIdx = idx then
          dualCutBoundaryWeight W (ownerPrev D cut.kEar) cut.wCutL cut.wCutR
        else
          (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndCut_sound idx hlt := Or.inr <| by
    cases optCut with
    | none => exact le_rfl
    | some cut =>
      dsimp only
      by_cases heq : cut.cutIdx = idx
      · simp only [heq, ↓reduceIte]
        subst heq
        have hcert := O.bndCutCert cut.cutIdx hlt
        let cutSp : CutChordSpec :=
          ⟨O.bndCutSpec cut.cutIdx, hcert.hQ, O.bndCutEnf cut.cutIdx hlt,
            O.bndCutCm cut.cutIdx hlt, O.bndCutLmax cut.cutIdx hlt⟩
        rw [cut.hCutAlign.dualCutBoundaryWeight_eq]
        exact hcert.dcut_le_of_ear (sp := cutSp) D hT.1 cut.hEar
      · simp only [heq, ↓reduceIte]
        exact le_rfl

/-- Pointwise face, ordinary-boundary, cut-chord dominance, and `D2OracleValid`
for `d2_k2Oracle_of_cover`. -/
theorem d2_k2Oracle_of_cover_spec
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : D2BundleCert} (W : GlobalDualWeights D)
    (O : D2CertifiedK2Oracle cert)
    (survFaces : Finset D.Face)
    (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ survFaces, FaceVertexAlignment D W f (O.faceSpec (faceIdxOf f)))
    (ordBnds : Finset (Fin D.B))
    (bndOrdIdxOf : Fin D.B → Nat)
    (hOrdAlign : ∀ k ∈ ordBnds,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndOrdSpec (bndOrdIdxOf k)))
    (optCut : Option (D2PhysicalEarCut D W cert O)) :
    let oc := d2_k2Oracle_of_cover D hT W O survFaces faceIdxOf hFaceAlign ordBnds bndOrdIdxOf
      hOrdAlign optCut
    D2OracleValid cert oc.faceVal oc.bndOrdVal oc.bndCutVal ∧
    (∀ f ∈ survFaces, dualFaceWeight W f ≤ oc.faceVal (faceIdxOf f)) ∧
    (∀ k ∈ ordBnds, dualBoundaryWeight W k ≤ oc.bndOrdVal (bndOrdIdxOf k)) ∧
    (∀ cut, optCut = some cut →
      dualCutBoundaryWeight W (ownerPrev D cut.kEar) cut.wCutL cut.wCutR ≤
        oc.bndCutVal cut.cutIdx) := by
  intro oc
  refine ⟨oc.toOracleValid hT.1, ?_, ?_, ?_⟩
  · intro f hf
    exact le_finsetSupOr (Finset.mem_filter.mpr ⟨hf, rfl⟩)
  · intro k hk
    exact le_finsetSupOr (Finset.mem_filter.mpr ⟨hk, rfl⟩)
  · intro cut hEq
    dsimp only [oc, d2_k2Oracle_of_cover]
    rw [hEq]
    simp

/-! ### Two-Deep Eq. (7)-(8) & `gam` Midpoint-Cut Oracle Bridges -/

/-- Extract checked Eq. (8) rows and checked `gam` midpoint-cut entries directly
from `TwoDeepSectorDP.checkD2Bundle cert = true`. -/
theorem checkD2Bundle_eq8_gam_valid {cert : D2BundleCert}
    (hBundle : checkD2Bundle cert = true) :
    let B0 := cert.B - (if cert.e1Flag then 1 else 0)
    0 < cert.den ∧
    (∀ row ∈ cert.eq8Rows.toList, checkD2Eq8Row B0 cert.eqDen row = true) ∧
    (∀ g ∈ cert.gamEntries.toList,
      0 ≤ g.gInt ∧
      0 < g.wa100 ∧ 0 < g.wb100 ∧ 0 < g.wc100 ∧ 0 < g.wd100 ∧
      g.wa100 + g.wb100 + g.wc100 + g.wd100 = 100 ∧
      ∃ row ∈ cert.eq8Rows.toList, row.k = g.k ∧ checkD2Eq8Row B0 cert.eqDen row = true) := by
  intro B0
  unfold checkD2Bundle at hBundle
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBundle
  obtain ⟨⟨⟨⟨hdenPos, _⟩, _⟩, _⟩, ⟨⟨⟨hEq8All, hGamAll⟩, _⟩, _⟩⟩ := hBundle
  have hRowOk : ∀ row ∈ cert.eq8Rows.toList, checkD2Eq8Row B0 cert.eqDen row = true :=
    fun row hrow => List.all_eq_true.mp hEq8All row hrow
  refine ⟨hdenPos, hRowOk, fun g hg => ?_⟩
  have hGamOk := List.all_eq_true.mp hGamAll g hg
  unfold checkD2GamEntry at hGamOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hGamOk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hgInt⟩, hwa⟩, hwb⟩, hwc⟩, hwd⟩, hsum100⟩, ⟨_, hAnyRow⟩⟩ := hGamOk
  obtain ⟨row, hrowMem, hrowK⟩ := List.any_eq_true.mp hAnyRow
  exact ⟨hgInt, hwa, hwb, hwc, hwd, hsum100, row, hrowMem, beq_iff_eq.mp hrowK, hRowOk row hrowMem⟩

/-- **Unconditional `D2GamEntry` Midpoint-Cut Discharger Directly from `checkD2Bundle = true`**:
automatically extracts `0 ≤ g.gInt / cert.den`, positive weights summing to `100`,
and the matching checked `D2Eq8Row` directly from `checkD2Bundle cert = true`,
discharging `TwoDeep.ForwardRealization.d2_bridge_midpoint_eq78_nonneg` on raw `D`. -/
theorem d2_gamEntry_midpoint_cut_nonneg (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (bridge : TwoDeepBridge D)
    {cert : D2BundleCert} (hBundle : checkD2Bundle cert = true)
    {g : D2GamEntry} (hgMem : g ∈ cert.gamEntries.toList)
    (kStart : Fin D.B) (hSwap : Bool)
    (hSpan : ∀ row ∈ cert.eq8Rows.toList, row.k = g.k →
      (row.dLoRaw : ℝ) / (S : ℝ) ≤
        ∑ t : Fin g.k, scaledPolarGap D (ownerStep D t.val kStart) ∧
      (∑ t : Fin g.k, scaledPolarGap D (ownerStep D t.val kStart)) ≤
        (row.dHiRaw : ℝ) / (S : ℝ)) :
    ∃ row ∈ cert.eq8Rows.toList,
      row.k = g.k ∧
      let kEnd := ownerStep D g.k kStart
      let kX := if hSwap then kEnd else kStart
      let kY := if hSwap then kStart else kEnd
      let qX := scaledCenter D (D.boundary.owner kX)
      let qY := scaledCenter D (D.boundary.owner kY)
      let pX := scaledCenter D bridge.pX
      let pY := scaledCenter D bridge.pY
      let d0 := scaledCenter D bridge.d0
      let d1 := scaledCenter D bridge.d1
      let sX := scaledNormRadius D (D.boundary.owner kX)
      let sY := scaledNormRadius D (D.boundary.owner kY)
      let δArc := ∑ t : Fin g.k, scaledPolarGap D (ownerStep D t.val kStart)
      let wa := (g.wa100 : ℝ) / 100
      let wb := (g.wb100 : ℝ) / 100
      let wc := (g.wc100 : ℝ) / 100
      let wd := (g.wd100 : ℝ) / 100
      let Ak := (row.aNum : ℝ) / (cert.eqDen : ℝ)
      let B0k := (row.b0Num : ℝ) / (cert.eqDen : ℝ)
      let ck := (row.cNum : ℝ) / (cert.eqDen : ℝ)
      let gam := (g.gInt : ℝ) / (cert.den : ℝ)
      0 ≤ gam * (
        (4 / wa) * (sqDist qX pX / (4 * upperRadius ^ 2)) +
        (2 / wb) * (sqDist pX d0 / (4 * upperRadius ^ 2)) +
        (2 / wb) * (sqDist pX d1 / (4 * upperRadius ^ 2)) -
        (1 / wb) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
        (2 / wc) * (sqDist pY d0 / (4 * upperRadius ^ 2)) +
        (2 / wc) * (sqDist pY d1 / (4 * upperRadius ^ 2)) -
        (1 / wc) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
        (4 / wd) * (sqDist pY qY / (4 * upperRadius ^ 2)) -
        4 * M0 ^ 2 * (Ak * δArc + B0k) -
        4 * M0 * ck * ((sX - M0) + (sY - M0))) := by
  obtain ⟨hdenPos, _, hGam⟩ := checkD2Bundle_eq8_gam_valid hBundle
  obtain ⟨hgInt, hwa, hwb, hwc, hwd, hsum100, row, hrowMem, hrowK, hrowOk⟩ := hGam g hgMem
  obtain ⟨hdLo, hdHi⟩ := hSpan row hrowMem hrowK
  have hgam : 0 ≤ (g.gInt : ℝ) / (cert.den : ℝ) :=
    div_nonneg (by exact_mod_cast hgInt) (by exact_mod_cast hdenPos.le)
  exact ⟨row, hrowMem, hrowK,
    d2_bridge_midpoint_eq78_nonneg D hT.1 bridge hrowOk kStart g.k hSwap
      hwa hwb hwc hwd hsum100 hgam hdLo hdHi⟩

private theorem length_vsub_tri_four (a b c d e : Point) :
    length (vsub e a) ≤
      length (vsub b a) + length (vsub c b) + length (vsub d c) + length (vsub e d) := by
  have htri (u v w : Point) : length (vsub w u) ≤ length (vsub v u) + length (vsub w v) := by
    have hsplit : vsub w u =
        ((vsub v u).1 + (vsub w v).1, (vsub v u).2 + (vsub w v).2) := by
      ext <;> dsimp [vsub] <;> ring
    have hsq : sqNorm (vsub w u) ≤ (length (vsub v u) + length (vsub w v)) ^ 2 := by
      rw [hsplit]
      have h1 : (vsub v u).1 * (vsub w v).1 + (vsub v u).2 * (vsub w v).2 ≤
          length (vsub v u) * length (vsub w v) := by
        have hcs : ((vsub v u).1 * (vsub w v).1 + (vsub v u).2 * (vsub w v).2) ^ 2 ≤
            sqNorm (vsub v u) * sqNorm (vsub w v) := by
          dsimp [sqNorm]
          nlinarith [sq_nonneg ((vsub v u).1 * (vsub w v).2 - (vsub v u).2 * (vsub w v).1)]
        have hprod : sqNorm (vsub v u) * sqNorm (vsub w v) =
            (length (vsub v u) * length (vsub w v)) ^ 2 := by
          rw [mul_pow, length_sq, length_sq]
        nlinarith [mul_nonneg (length_nonneg (vsub v u)) (length_nonneg (vsub w v))]
      have h2 := length_sq (vsub v u)
      have h3 := length_sq (vsub w v)
      dsimp [sqNorm] at h2 h3 ⊢
      nlinarith
    have hnn : 0 ≤ length (vsub v u) + length (vsub w v) :=
      add_nonneg (length_nonneg _) (length_nonneg _)
    calc length (vsub w u)
        = Real.sqrt (sqNorm (vsub w u)) := rfl
      _ ≤ Real.sqrt ((length (vsub v u) + length (vsub w v)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = length (vsub v u) + length (vsub w v) := Real.sqrt_sq hnn
  linarith [htri a b e, htri b c e, htri c d e]

/-- **Evaluator-Agnostic Eq. (7)-(8) Apollonius Midpoint-Cut Theorem on Raw `D`**:
proves the exact 4-segment `gam`-weighted Cauchy-midpoint cut directly from ANY
`K2Eq8Cert dLoRaw dHiRaw Ak B0k ck` (including fast Eq. (8) evaluators). -/
theorem d2_eq8_midpoint_cut_of_k2 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (bridge : TwoDeepBridge D)
    {dLoRaw dHiRaw : Int} {Ak B0k ck : ℝ}
    (hEq8 : K2Eq8Cert dLoRaw dHiRaw Ak B0k ck)
    (kStart : Fin D.B) (kSteps : ℕ) (hSwap : Bool)
    {wa wb wc wd gam : ℝ}
    (hwa : 0 < wa) (hwb : 0 < wb) (hwc : 0 < wc) (hwd : 0 < wd)
    (hsum : wa + wb + wc + wd = 1) (hgam : 0 ≤ gam)
    (hdLo : (dLoRaw : ℝ) / (S : ℝ) ≤
      ∑ t : Fin kSteps, scaledPolarGap D (ownerStep D t.val kStart))
    (hdHi : (∑ t : Fin kSteps, scaledPolarGap D (ownerStep D t.val kStart)) ≤
      (dHiRaw : ℝ) / (S : ℝ)) :
    let kEnd := ownerStep D kSteps kStart
    let kX := if hSwap then kEnd else kStart
    let kY := if hSwap then kStart else kEnd
    let qX := scaledCenter D (D.boundary.owner kX)
    let qY := scaledCenter D (D.boundary.owner kY)
    let pX := scaledCenter D bridge.pX
    let pY := scaledCenter D bridge.pY
    let d0 := scaledCenter D bridge.d0
    let d1 := scaledCenter D bridge.d1
    let sX := scaledNormRadius D (D.boundary.owner kX)
    let sY := scaledNormRadius D (D.boundary.owner kY)
    let δArc := ∑ t : Fin kSteps, scaledPolarGap D (ownerStep D t.val kStart)
    0 ≤ gam * (
      (4 / wa) * (sqDist qX pX / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d0 / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d1 / (4 * upperRadius ^ 2)) -
      (1 / wb) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d0 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d1 / (4 * upperRadius ^ 2)) -
      (1 / wc) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
      (4 / wd) * (sqDist pY qY / (4 * upperRadius ^ 2)) -
      4 * M0 ^ 2 * (Ak * δArc + B0k) -
      4 * M0 * ck * ((sX - M0) + (sY - M0))) := by
  intro kEnd kX kY qX qY pX pY d0 d1 sX sY δArc
  have hu : 0 < upperRadius := upperRadius_pos
  have hu2 : upperRadius ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hsX : M0 ≤ sX := (lemma_B1_radial_band D hT.1 kX).1.le
  have hsY : M0 ≤ sY := (lemma_B1_radial_band D hT.1 kY).1.le
  obtain ⟨hAff, hcLe⟩ := hEq8.hsound hdLo hdHi
  have harc := boundary_arc_sinHalfSq_eq D hT.1 kStart kSteps
  have hcos_xy : Real.cos (angle qX qY) = Real.cos δArc := by
    cases hSwap
    · exact harc.1
    · rw [angle_symm]; exact harc.1
  let mDD : Point := ((d0.1 + d1.1) / 2, (d0.2 + d1.2) / 2)
  let seg1 := length (vsub pX qX) / upperRadius
  let seg2 := length (vsub mDD pX) / upperRadius
  let seg3 := length (vsub pY mDD) / upperRadius
  let seg4 := length (vsub qY pY) / upperRadius
  let L : ℝ := length (vsub qY qX) / upperRadius
  have hL0 : 0 ≤ L := div_nonneg (length_nonneg _) hu.le
  have htri : L ≤ seg1 + seg2 + seg3 + seg4 := by
    have h4 := length_vsub_tri_four qX pX mDD pY qY
    have hdiv := div_le_div_of_nonneg_right h4 hu.le
    simpa only [L, seg1, seg2, seg3, seg4, add_div] using hdiv
  have hcos_ineq : sX ^ 2 + sY ^ 2 - 2 * sX * sY * Real.cos δArc ≤ L ^ 2 := by
    have hsq := sqDist_div_U_sq_eq_chordSq qX qY
    rw [chordSq_eq_cos, hcos_xy] at hsq
    have hLsq : L ^ 2 = sqDist qX qY / upperRadius ^ 2 := by
      dsimp [L]
      rw [div_pow, length_sq, show sqNorm (vsub qY qX) = sqDist qX qY by
        dsimp [sqNorm, vsub, sqDist]; ring]
    rw [hLsq]
    exact le_of_eq hsq.symm
  have hcs := eq78_cauchy_midpoint_bound hwa hwb hwc hwd hsum hL0 htri
    hM0_pos hsX hsY hcos_ineq hAff hEq8.hc_nonneg hcLe
  have hs1 : seg1 ^ 2 / wa = (4 / wa) * (sqDist qX pX / (4 * upperRadius ^ 2)) := by
    dsimp [seg1]
    rw [div_pow, length_sq, show sqNorm (vsub pX qX) = sqDist qX pX by dsimp [sqNorm, vsub, sqDist]; ring]
    field_simp [hu2, hwa.ne']
  have hs4 : seg4 ^ 2 / wd = (4 / wd) * (sqDist pY qY / (4 * upperRadius ^ 2)) := by
    dsimp [seg4]
    rw [div_pow, length_sq, show sqNorm (vsub qY pY) = sqDist pY qY by dsimp [sqNorm, vsub, sqDist]; ring]
    field_simp [hu2, hwd.ne']
  have hap2 := apollonius_midpoint_sqDist pX d0 d1
  have hap3 := apollonius_midpoint_sqDist pY d0 d1
  have hs2 : seg2 ^ 2 / wb =
      (2 / wb) * (sqDist pX d0 / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d1 / (4 * upperRadius ^ 2)) -
      (1 / wb) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) := by
    have hsq2 : seg2 ^ 2 = sqDist pX mDD / upperRadius ^ 2 := by
      dsimp [seg2]
      rw [div_pow, length_sq, show sqNorm (vsub mDD pX) = sqDist pX mDD by dsimp [sqNorm, vsub, sqDist]; ring]
    rw [hsq2, hap2]
    field_simp [hwb.ne']
  have hs3 : seg3 ^ 2 / wc =
      (2 / wc) * (sqDist pY d0 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d1 / (4 * upperRadius ^ 2)) -
      (1 / wc) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) := by
    have hsq3 : seg3 ^ 2 = sqDist pY mDD / upperRadius ^ 2 := by
      dsimp [seg3]
      rw [div_pow, length_sq, show sqNorm (vsub pY mDD) = sqDist pY mDD by rfl]
    rw [hsq3, hap3]
    field_simp [hwc.ne']
  rw [hs1, hs2, hs3, hs4] at hcs
  exact mul_nonneg hgam (by linarith)

/-- **Evaluator-Agnostic Boundary-Cycle Eq. (8) Sum Bound Directly from `K2Eq8Cert`**:
transfers ANY `K2Eq8Cert` covering every consecutive polar gap `scaledPolarGap D k`
directly into `2π A + B · B0 ≤ ∑_k sin²(δ'_k / 2)`. -/
theorem d2_boundary_cycle_eq8_of_k2 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {dLoRaw dHiRaw : Int} {Ak B0k ck : ℝ}
    (hEq8 : K2Eq8Cert dLoRaw dHiRaw Ak B0k ck)
    (hGap : ∀ k : Fin D.B,
      (dLoRaw : ℝ) / (S : ℝ) ≤ scaledPolarGap D k ∧
      scaledPolarGap D k ≤ (dHiRaw : ℝ) / (S : ℝ)) :
    2 * Real.pi * Ak + (D.B : ℝ) * B0k ≤ ∑ k : Fin D.B, sinHalfSq (scaledPolarGap D k) := by
  have hpt (k : Fin D.B) : Ak * scaledPolarGap D k + B0k ≤ sinHalfSq (scaledPolarGap D k) :=
    (hEq8.hsound (hGap k).1 (hGap k).2).1
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (lemma_B4_ccw_order D hT.1).2.2.2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- **Direct `D2PhysicalBinding.real_decomposition` from `d2_k2Oracle_of_cover` + Eq. (7)-(8)**:
combines `d2_k2Oracle_of_cover`, nonnegative Delaunay opposite-angle slacks,
and nonnegative Eq. (7)-(8) midpoint-cut slacks (`d2_gamEntry_midpoint_cut_nonneg` /
`d2_eq8_midpoint_cut_of_k2`) directly into the exact inequality required by
`TwoDeep.ForwardRealization.D2PhysicalBinding.real_decomposition`. -/
theorem d2_k2Oracle_real_decomposition
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (W : GlobalDualWeights D) (O : D2CertifiedK2Oracle cert)
    (survFaces : Finset D.Face) (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ survFaces, FaceVertexAlignment D W f (O.faceSpec (faceIdxOf f)))
    (ordBnds : Finset (Fin D.B)) (bndOrdIdxOf : Fin D.B → Nat)
    (hOrdAlign : ∀ k ∈ ordBnds,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndOrdSpec (bndOrdIdxOf k)))
    (optCut : Option (D2PhysicalEarCut D W cert O))
    (jn : D2JoinSpec) (sec0Path sec1Path : List D2SectorTrans)
    (cutLoc : Option D2CutPlacement)
    {delaunaySlack eq78Slack : ℝ}
    (hDel : 0 ≤ delaunaySlack) (hEq78 : 0 ≤ eq78Slack)
    (hPart :
      let oc := d2_k2Oracle_of_cover D hT W O survFaces faceIdxOf hFaceAlign
        ordBnds bndOrdIdxOf hOrdAlign optCut
      let sec0Steps := attachCutAt sec0Path (D2CutPlacement.optSec0 cutLoc)
      let sec1Steps := attachCutAt sec1Path (D2CutPlacement.optSec1 cutLoc)
      let fanXCut := D2CutPlacement.optPortX cutLoc
      let fanYCut := D2CutPlacement.optPortY cutLoc
      let fanX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
      let fanY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
      (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
        delaunaySlack + eq78Slack ≤
      (bktDP.baseFaceIdxs.toList.map oc.faceVal).sum +
        (if bktDP.basePiAngleNum == 0 then 0
         else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
        (bktDP.baseB0Raw : ℝ) / (S : ℝ) +
        (sec0Steps.map fun s => evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        (sec1Steps.map fun s => evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanX fanXCut +
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanY fanYCut) :
    let oc := d2_k2Oracle_of_cover D hT W O survFaces faceIdxOf hFaceAlign
      ordBnds bndOrdIdxOf hOrdAlign optCut
    let sec0Steps := attachCutAt sec0Path (D2CutPlacement.optSec0 cutLoc)
    let sec1Steps := attachCutAt sec1Path (D2CutPlacement.optSec1 cutLoc)
    let fanXCut := D2CutPlacement.optPortX cutLoc
    let fanYCut := D2CutPlacement.optPortY cutLoc
    let fanX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
    let fanY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
    (bktDP.baseFaceIdxs.toList.map oc.faceVal).sum +
      (if bktDP.basePiAngleNum == 0 then 0
       else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
      (bktDP.baseB0Raw : ℝ) / (S : ℝ) +
      (sec0Steps.map fun s => evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
      (sec1Steps.map fun s => evalD2StepReal cert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
      evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanX fanXCut +
      evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanY fanYCut :=
  real_decomposition_of_cut_slacks hDel hEq78 hPart

/-! ## Section 6: Concrete `N = 30` Instantiation Self-Checks -/

/-- Concrete `K2BoundaryBoxCert` at `N = 30` scale `U_30` instantiated from
`BoundaryOracle.sampleCijSpecU30_certified`. -/
theorem n30_sampleCij_k2BoundaryBoxCert :
    K2BoundaryBoxCert sampleCijSpecU30 (-(5 * S / 4)) :=
  ⟨by unfold AtScaleU30 sampleCijSpecU30; simpa using Q0_eq_u30_frac.symm,
   Or.inl ⟨splitDeltaTree 3, sampleCijSpecU30_certified⟩⟩

/-- Concrete `K2FaceBoxCert` instantiated from `FaceAndRadialOracle.pureAreaFaceSpec_certified`. -/
theorem n30_pureAreaFace_k2FaceBoxCert :
    K2FaceBoxCert pureAreaFaceSpec (14 * S / 10) :=
  ⟨Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr ⟨6, pureAreaFaceSpec_certified⟩⟩

/-- Concrete end-to-end `CertifiedK2Oracle` instantiating both `pureAreaFaceSpec`
and `sampleCijSpecU30` directly on any `D: RadialStrictVoronoiCover 30 radius`. -/
def n30_sample_certifiedK2Oracle :
    CertifiedK2Oracle #[14 * S / 10] #[-(5 * S / 4)] #[] where
  faceSpec _ := pureAreaFaceSpec
  faceCert idx hlt := by
    have h0 : idx = 0 := by simp at hlt; omega
    subst h0
    simpa using n30_pureAreaFace_k2FaceBoxCert.toCert
  bndSpec _ := sampleCijSpecU30
  bndCert idx hlt := by
    have h0 : idx = 0 := by simp at hlt; omega
    subst h0
    simpa using n30_sampleCij_k2BoundaryBoxCert.toCert
  padParams _ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  padCert idx hlt := by simp at hlt

theorem n30_sample_oracle_physical_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (f : D.Face) (k : Fin D.B) :
    physicalFaceWeight pureAreaFaceSpec D f ≤ ((14 * S / 10 : Int) : ℝ) / (S : ℝ) ∧
    boundaryEdgeWeight sampleCijSpecU30 D k (D.boundary.next k) ≤
      ((-(5 * S / 4) : Int) : ℝ) / (S : ℝ) :=
  ⟨(n30_sample_certifiedK2Oracle.faceCert 0 (by decide)).physicalFaceWeight_le D hT.1 f,
   (n30_sample_certifiedK2Oracle.bndCert 0 (by decide)).ordinary_boundary_le D hT.1
     (by norm_num [n30_sample_certifiedK2Oracle, sampleCijSpecU30]) k⟩

end
end DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
