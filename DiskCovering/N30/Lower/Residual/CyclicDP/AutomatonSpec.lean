module

public import DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
public import DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization
import Mathlib.Tactic

@[expose] public section

/-!
Deterministic automaton, split-tree, and triangulation-enumeration completeness bridges
directly from raw `D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D` +
`CoreBlockCover D`) into `FixedSkeletonDP`, `Frontend.SkeletonRealization`,
`Frontend.SkeletonForward`, and `CyclicDP.GlobalOracleRealization`:

1. **Deterministic 6-Move Ring-DP Automaton & 6-State `cutEp` Phase Automaton**:
   - Exact 6-move local-state scanner (`k301LocalAt`) on any cyclic shell fan word with
     positive sum, proving unconditional cyclic 6-move step validity (`k301LocalAt_step`)
     and single-`C6` cap 3-step reachability (`k301ValidCapStep_of_expanded_word`).
   - Exact deterministic 6-state Eq. `(17)` boundary-edge phase trace (`buildE1Moves6`
     and grouped `buildE1StepTrace`) for arbitrary `B0 ≥ 3` and cut position `cutPos < B0`,
     automatically discharging `validE1Step`, `edgeMoves6`, and pointwise footprint
     cancellation.
2. **Deterministic `DPState` Execution & `K301TransitionComplete` Closure**:
   - Proves exact deterministic state-machine execution (`dp_trace_accepts_of_filter`)
     for `initDPState`, `advanceDPState`, and `acceptFinalDPState` across all filters
     (`posLo`/`posHi`, `reqHasZero`, `reqDegS5`, `reqNonportZ`, `reqMaxG2`, `reqNoOrd00`,
     `reqNoOrd000`, `exclWords`, `earFu`/`earFm`, `e1Flag`/`psiMode`, `c2Flag`).
   - Defines `K301TransitionComplete`, constructs concrete `K301CycleWitness D cert`
     directly from `CoreBlockCover D` (`k301_cycle_witness_of_coreBlockCover`, plus
     excised-ear `_e1` and single-cap `_c2` constructors), and invokes
     `Frontend.SkeletonForward.fixed_skeleton_forward_excluded_of_cover`
     (`fixed_skeleton_excluded_of_core_complete`).
3. **Deterministic `PartitionTree` Split Completeness (`k = 3` / `k = 31` Engine `0`/`3`)**:
   - Defines the deterministic top-down router `routePartitionTree`, proves exact
     membership, constraint satisfaction, disjointness/uniqueness (`routePartitionTree_unique`),
     `wordInSet` ancestor extraction on `CAND`/`K5` leaves, automatic non-emptiness from
     `checkAllEmptyLeaves = true` (`routePartitionTree_of_coreBlockCover`), and automatic
     translation from `wordInObligation` into `WordMatchesDPFilter`
     (`wordMatchesDPFilter_of_wordInObligation`).
4. **Direct `PhysLeaf` Triangulation Enumeration & `Cand`/`K5` Leaf Dispatch**:
   - Defines computable physical-edge incidence and `K1` face-matching checks
     (`checkPhysTriEdgeIncidence`, `checkPhysTriMatchesK1Faces`) and `PhysLeafWordComplete`,
     constructs `(wordIdx, vMap, fMap, edgeVerts)` directly from `CoreBlockCover D` and
     central faces (`physLeafTriWitness_of_coreBlockCover`), proves general-rotation
     and zero-rotation `PhysLeaf` exclusions (`phys_leaf_excluded_of_core_complete`,
     `phys_leaf_excluded_of_core_complete_zero_rot`), and delivers unified `CAND`/`K5`/active
     leaf dispatch (`partition_tree_complete_excluded_of_core`).
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount site_decomposition face_count_euler mem_interiorSites_iff)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (BoxTree)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec checkBoundaryTree autoCheckBoundary)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec checkFaceTree autoCheckFace)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites oooBoundaryEdges shellBoundaryEdges
   fanDegree zeroFanCount maxFanDegree isRawOOOEars singleEarCount
   boundaryEdgeFace boundaryEdgeApex boundaryEdgeApex_spec
   seven_le_boundary)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 ownerStep ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext
   sum_ownerNext boundaryEdgeWeight physicalBoundaryWeight physicalFaceWeight
   IsSymmetricFaceSpec GlobalDualWeights dualFaceWeight dualBoundaryWeight
   faceVertexAngle sum_faceVertexAngle_over_faces boundary_owner_angle_sum)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledPolarGap scaledFaceArea scaledSectorArea
   scaledSectorArea_eq_half_cross lemma_B4_ccw_order lemma_B5_area_telescoping
   starAngleLeft starAngleRight)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PsiMode PsiPhase PsiMove edgeMoves6 proxCharge edgeMoves6_invariant
   DPFilterSpec DPState TableTermSpec DPTransEdge FixedSkeletonDPCert
   checkDPSchemaMode validE1Step initDPState advanceDPState acceptFinalDPState
   checkFixedSkeletonDP matchBitsAt matchBitsAt_testBit
   WordPred evalWordPred PartitionTree SkelMeta DomainSpec wordInBaseDomain
   LeafKind LeafObligation wordInObligation validatePartitionTree
   collectObligationsAux nextK5Excl tightenPosBounds tightenPosBounds_sound
   regimeMinG checkAllEmptyLeaves checkEmptyObligation_sound wordInObligation_props
   PhysWordTri PhysLeafCert checkPhysEdgeBalance decodePhysVecs checkPhysWord
   checkPhysLeaf PhysLeafRealization phys_leaf_excluded
   sampleDomain sampleSkels samplePartitionTree)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (interiorNeighborCount extractedShellWord extractedHShell
   extractedShellWord_length extractedShellWord_getD extractedHShell_getD
   extractedShellWord_sum_eq_B_of_clean extractedShellWord_sum_add_ooo_eq_B
   dualCutBoundaryWeight excisedPsiCoeff excisedPsiCoeff_zero_of_edgeMoves6
   oracleBoundVal k3OracleValid_of_oracleBoundVal
   PhysicalFaceBound PhysicalBndBound
   allTableFaceIdxs allTableBndIdxs allTablePiAngleNum
   PhysicalTableTelescoping PhysicalFixedSkeletonRealization
   fixed_skeleton_physical_excluded
   PhysicalSkeletonEmbedding PhysicalCandEdgeMatchShifted
   checkPhysEdgeBalance_exact_cancellation
   physTriFaceWeight physTriBndWeight
   PhysicalPhysLeafRealization phys_leaf_physical_excluded)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData centralPatch_size_eq_shellCount
   centralPatch_size_pos shellRing shellRing_shell shellRing_inj shellRing_surj
   centralFaces ssoFaces outsideFace_injective sooFacesClean
   boundaryEdgeFace_injective_of_clean clean_face_partition
   supIdx owner_supIdx clean_outer_fan_structure
   dihedralShellIdx dihedralShellRing dihedralShellRing_shell
   dihedralShellRing_inj dihedralShellRing_surj
   physicalSkeletonEmbedding_of_patch physicalSkeletonEmbedding_of_cover
   physicalTableTelescoping_fullComplex_of_cover
   physicalTableTelescoping_excisedEar_of_cover
   physicalTableTelescoping_excisedEar_of_edgeMoves6
   physicalFixedSkeletonRealization_of_cover
   fixed_skeleton_forward_excluded_of_cover
   physEdgeSqW physEdgeLenW physTriFaceWeight_eq_physicalFaceWeight
   physTriBndWeight_eq_boundaryEdgeWeight_of_phys
   physicalPhysLeafRealization_of_cover phys_leaf_forward_excluded_of_cover
   k1FullFaces ForwardK1TriangulationMatch k1VertexEquiv
   k1VertexEquiv_bound k1VertexEquiv_shell k1VertexEquiv_deep
   k1FullTriangulation_match_of_cover k1FullTriangulation_covers_all_faces
   checkFacesEdgesInCandidateLeafIso candLeaf_forward_excluded_of_cover
   b15_oooBoundaryEdges_empty b16_singleEar_oooBoundaryEdges_eq
   ownerStep_val ownerStep_add)
open DiskCovering.N30.Lower.Energy.HermitianObstruction
  (TriFace HermitianCert checkHermitianCert checkK1FaceIso)
open DiskCovering.N30.Lower.Energy.SchurRLT
  (SchurRLTCert checkSchurRLTCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization
  (PhysicalK1TriangulationMatch K5LeafPhysicalDischarge
   k5_physical_hermitian_excluded k5_physical_schur_rlt_k1_excluded)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_valid positiveTriangle_vertices)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar (angle_sum_eq_two_pi)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open scoped BigOperators

/-! ### Section 1: Deterministic 6-Move Ring-DP Automaton & 6-State Eq. `(17)` Phase Automaton -/

/-- Local state `(g, tag)` of the 6-move fixed-skeleton ring DP:
- `g = 0`: `tag = 2 * p3 + n3 ∈ {0, 1, 2, 3}` tracking whether the nearest cyclic
  nonzero shell neighbors on the left (`p3`) and right (`n3`) have `g ≥ 2`.
- `g = 1`: `tag ∈ {0, 1, 2, 3}` tracking whether the cyclic predecessor is nonzero
  (`tag ∈ {0, 1}`) or zero (`tag ∈ {2, 3}`) and whether the nearest left nonzero
  has `g ≥ 2` (`tag % 2`).
- `g ≥ 2`: `tag = 0`. -/
abbrev K301LocalState := Nat × Nat

/-- Canonical injective integer encoding of `K301LocalState`. -/
def k301LocalCode (s : K301LocalState) : Nat :=
  if s.1 == 0 then s.2
  else if s.1 == 1 then 4 + s.2
  else 6 + s.1

/-- Valid local states of the 6-move ring DP with fan bound `gMax`. -/
def k301ValidState (gMax : Nat) (s : K301LocalState) : Bool :=
  s.1 ≤ gMax &&
  if s.1 == 0 then s.2 < 4
  else if s.1 == 1 then s.2 < 4
  else s.2 == 0

/-- Exact 6-move transition predicate between consecutive shell local states `(sc, sn)`. -/
def k301ValidStep (sc sn : K301LocalState) : Bool :=
  let gi := sc.1
  let ti := sc.2
  let gn := sn.1
  let tn := sn.2
  if gi == 0 then
    let p3 := (ti / 2) % 2
    let n3 := ti % 2
    (gn == 0 && tn == ti) ||
    (gn == 1 && n3 == 0 && tn == 2 + p3) ||
    (2 ≤ gn && n3 == 1 && tn == 0)
  else
    let p3f := if 2 ≤ gi then 1 else 0
    (gn == 0 && (tn / 2) % 2 == p3f && tn < 4) ||
    (gn == 1 && tn == p3f) ||
    (2 ≤ gn && tn == 0)

/-- Exact 3-step single-`C6` cap transition predicate (`sc → sA → sB → sn`) inserting
two cap-tip vertices with fan degrees `gA, gB ∈ [gLo, gMaxTip]` summing to `capBAdd`. -/
def k301ValidCapStep (gLo gMaxTip : Nat) (sc sn : K301LocalState) (capBAdd : Nat) : Bool :=
  let allTipStates : List K301LocalState :=
    (List.range (gMaxTip + 1)).flatMap fun g =>
      if g < gLo then []
      else if g == 0 || g == 1 then (List.range 4).map fun t => (g, t)
      else [(g, 0)]
  allTipStates.any fun sA =>
    k301ValidStep sc sA &&
    allTipStates.any fun sB =>
      sA.1 + sB.1 == capBAdd && k301ValidStep sA sB && k301ValidStep sB sn

/-- Backward cyclic scan from position `i` for the nearest nonzero entry in `w`. -/
def prevNonZeroAux (w : List Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      let p := (i + w.length - 1) % w.length
      let v := w.getD p 0
      if v == 0 then prevNonZeroAux w p fuel else v

def prevNonZeroVal (w : List Nat) (i : Nat) : Nat :=
  prevNonZeroAux w i w.length

/-- Forward cyclic scan from position `i` for the nearest nonzero entry in `w`. -/
def nextNonZeroAux (w : List Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      let n := (i + 1) % w.length
      let v := w.getD n 0
      if v == 0 then nextNonZeroAux w n fuel else v

def nextNonZeroVal (w : List Nat) (i : Nat) : Nat :=
  nextNonZeroAux w i w.length

/-- Deterministic 6-move local state at position `i` of cyclic word `w`. -/
def k301LocalAt (w : List Nat) (i : Nat) : K301LocalState :=
  let gi := w.getD i 0
  if gi == 0 then
    (0, (if 2 ≤ prevNonZeroVal w i then 2 else 0) + (if 2 ≤ nextNonZeroVal w i then 1 else 0))
  else if gi == 1 then
    let prev := w.getD ((i + w.length - 1) % w.length) 0
    if prev == 0 then
      (1, 2 + (if 2 ≤ prevNonZeroVal w i then 1 else 0))
    else
      (1, if 2 ≤ prev then 1 else 0)
  else
    (gi, 0)

theorem k301LocalAt_fst (w : List Nat) (i : Nat) :
    (k301LocalAt w i).1 = w.getD i 0 := by
  unfold k301LocalAt
  dsimp only
  by_cases h0 : w.getD i 0 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
  · by_cases h1 : w.getD i 0 = 1
    · have h01 : ((1 : Nat) == 0) = false := rfl
      rw [h1]
      simp only [h01, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      split_ifs <;> rfl
    · have hb0 : (w.getD i 0 == 0) = false := beq_false_of_ne h0
      have hb1 : (w.getD i 0 == 1) = false := beq_false_of_ne h1
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]

theorem k301LocalAt_valid {w : List Nat} {gMax i : Nat}
    (hle : w.getD i 0 ≤ gMax) :
    k301ValidState gMax (k301LocalAt w i) = true := by
  unfold k301ValidState k301LocalAt
  dsimp only
  by_cases h0 : w.getD i 0 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Nat.zero_le _, ?_⟩
    split_ifs <;> omega
  · by_cases h1 : w.getD i 0 = 1
    · have h1le : 1 ≤ gMax := h1 ▸ hle
      rw [h1]
      have h01 : ((1 : Nat) == 0) = false := rfl
      simp only [h01, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      by_cases hp0 : (w.getD ((i + w.length - 1) % w.length) 0 == 0) = true
      · simp only [hp0, h01, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨h1le, ?_⟩
        split_ifs <;> omega
      · have hp0f : (w.getD ((i + w.length - 1) % w.length) 0 == 0) = false :=
          Bool.eq_false_iff.mpr hp0
        simp only [hp0f, h01, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨h1le, ?_⟩
        split_ifs <;> omega
    · have hb0 : (w.getD i 0 == 0) = false := beq_false_of_ne h0
      have hb1 : (w.getD i 0 == 1) = false := beq_false_of_ne h1
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, beq_self_eq_true, and_true]
      exact hle

private theorem list_exists_pos_of_sum_pos :
    ∀ (w : List Nat), 0 < w.sum → ∃ j < w.length, w.getD j 0 ≠ 0 := by
  intro w
  induction w with
  | nil => intro h; simp at h
  | cons a rest ih =>
    intro h
    simp only [List.sum_cons] at h
    by_cases ha : a = 0
    · obtain ⟨j, hj, hne⟩ := ih (by omega)
      exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hne⟩
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using ha⟩

private theorem prevStep_nextStep {K i : Nat} (hi : i < K) :
    (((i + 1) % K) + K - 1) % K = i := by
  by_cases hlt : i + 1 < K
  · rw [Nat.mod_eq_of_lt hlt, show i + 1 + K - 1 = i + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i + 1 = K := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem prevNonZeroAux_eq_of_hit (w : List Nat) (hwPos : 0 < w.length) :
    ∀ (d fuel1 fuel2 i : Nat),
      d < fuel1 → d < fuel2 →
      w.getD ((i + (d + 1) * (w.length - 1)) % w.length) 0 ≠ 0 →
      prevNonZeroAux w i fuel1 = prevNonZeroAux w i fuel2 := by
  intro d
  induction d with
  | zero =>
    intro fuel1 fuel2 i h1 h2 hne
    cases fuel1 with | zero => omega | succ f1 =>
    cases fuel2 with | zero => omega | succ f2 =>
    unfold prevNonZeroAux
    have hidx : (i + 1 * (w.length - 1)) % w.length = (i + w.length - 1) % w.length := by
      congr 1; omega
    rw [hidx] at hne
    have hbf : (w.getD ((i + w.length - 1) % w.length) 0 == 0) = false := beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  | succ d' ih =>
    intro fuel1 fuel2 i h1 h2 hne
    cases fuel1 with | zero => omega | succ f1 =>
    cases fuel2 with | zero => omega | succ f2 =>
    unfold prevNonZeroAux
    by_cases hv : (w.getD ((i + w.length - 1) % w.length) 0 == 0) = true
    · simp only [hv, ↓reduceIte]
      apply ih f1 f2 ((i + w.length - 1) % w.length) (by omega) (by omega)
      have hstep : (((i + w.length - 1) % w.length) + (d' + 1) * (w.length - 1)) % w.length =
          (i + (d' + 1 + 1) * (w.length - 1)) % w.length := by
        rw [Nat.mod_add_mod]
        congr 1
        have hmul : (d' + 1 + 1) * (w.length - 1) = (d' + 1) * (w.length - 1) + (w.length - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      rwa [hstep]
    · have hvf : (w.getD ((i + w.length - 1) % w.length) 0 == 0) = false :=
        Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]

private theorem nextNonZeroAux_eq_of_hit (w : List Nat) :
    ∀ (d fuel1 fuel2 i : Nat),
      d < fuel1 → d < fuel2 →
      w.getD ((i + (d + 1)) % w.length) 0 ≠ 0 →
      nextNonZeroAux w i fuel1 = nextNonZeroAux w i fuel2 := by
  intro d
  induction d with
  | zero =>
    intro fuel1 fuel2 i h1 h2 hne
    cases fuel1 with | zero => omega | succ f1 =>
    cases fuel2 with | zero => omega | succ f2 =>
    unfold nextNonZeroAux
    have hbf : (w.getD ((i + 1) % w.length) 0 == 0) = false := beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  | succ d' ih =>
    intro fuel1 fuel2 i h1 h2 hne
    cases fuel1 with | zero => omega | succ f1 =>
    cases fuel2 with | zero => omega | succ f2 =>
    unfold nextNonZeroAux
    by_cases hv : (w.getD ((i + 1) % w.length) 0 == 0) = true
    · simp only [hv, ↓reduceIte]
      apply ih f1 f2 ((i + 1) % w.length) (by omega) (by omega)
      have hstep : (((i + 1) % w.length) + (d' + 1)) % w.length =
          (i + (d' + 1 + 1)) % w.length := by
        rw [Nat.mod_add_mod]; congr 1; omega
      rwa [hstep]
    · have hvf : (w.getD ((i + 1) % w.length) 0 == 0) = false :=
        Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]

private theorem prevNonZeroVal_step_zero {w : List Nat} {i : Nat}
    (hSum : 0 < w.sum) (hi : i < w.length) (hz : w.getD i 0 = 0) :
    prevNonZeroVal w ((i + 1) % w.length) = prevNonZeroVal w i := by
  obtain ⟨j, hj, hjNe⟩ := list_exists_pos_of_sum_pos w hSum
  have hKpos : 0 < w.length := by omega
  have hji : j ≠ i := fun h => hjNe (h ▸ hz)
  let steps := (i + w.length - j) % w.length
  have hstepsPos : 0 < steps := by
    dsimp [steps]
    by_contra h0
    have hmod0 : (i + w.length - j) % w.length = 0 := by omega
    by_cases hij : j ≤ i
    · rw [show i + w.length - j = (i - j) + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
  have hstepsLt : steps < w.length := Nat.mod_lt _ hKpos
  let d := steps - 1
  have hdLt : d < w.length - 1 := by omega
  have hhit : (i + (d + 1) * (w.length - 1)) % w.length = j := by
    have h1 : d + 1 = steps := by omega
    rw [h1]
    have hmul : steps * (w.length - 1) + steps = steps * w.length := by
      cases hw : w.length with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    have hstepVal : steps = if j ≤ i then i - j else i + w.length - j := by
      dsimp [steps]
      split_ifs with hle
      · rw [show i + w.length - j = (i - j) + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    by_cases hle : j ≤ i
    · rw [ite_eq_left hle] at hstepVal
      have heq : i + steps * (w.length - 1) = j + steps * w.length := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    · rw [ite_eq_right hle] at hstepVal
      have hmul1 : (steps - 1) * w.length + w.length = steps * w.length := by
        cases hs : steps with
        | zero => omega
        | succ s' => simp [Nat.succ_mul]
      have heq : i + steps * (w.length - 1) = j + (steps - 1) * w.length := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hlen : w.length = (w.length - 1) + 1 := by omega
  have hzb : (w.getD i 0 == 0) = true := beq_iff_eq.mpr hz
  calc prevNonZeroVal w ((i + 1) % w.length)
      = prevNonZeroAux w ((i + 1) % w.length) w.length := rfl
    _ = prevNonZeroAux w ((i + 1) % w.length) ((w.length - 1) + 1) :=
          congrArg (prevNonZeroAux w _) hlen
    _ = prevNonZeroAux w i (w.length - 1) := by
          conv_lhs => unfold prevNonZeroAux
          dsimp only
          rw [prevStep_nextStep hi]
          simp only [hzb, ↓reduceIte]
    _ = prevNonZeroAux w i w.length :=
          prevNonZeroAux_eq_of_hit w hKpos d (w.length - 1) w.length i hdLt (by omega) (by rwa [hhit])
    _ = prevNonZeroVal w i := rfl

private theorem prevNonZeroVal_step_pos {w : List Nat} {i : Nat}
    (hi : i < w.length) (hne : w.getD i 0 ≠ 0) :
    prevNonZeroVal w ((i + 1) % w.length) = w.getD i 0 := by
  have hlen : w.length = (w.length - 1) + 1 := by omega
  have hbf : (w.getD i 0 == 0) = false := beq_false_of_ne hne
  calc prevNonZeroVal w ((i + 1) % w.length)
      = prevNonZeroAux w ((i + 1) % w.length) w.length := rfl
    _ = prevNonZeroAux w ((i + 1) % w.length) ((w.length - 1) + 1) :=
          congrArg (prevNonZeroAux w _) hlen
    _ = w.getD i 0 := by
          conv_lhs => unfold prevNonZeroAux
          dsimp only
          rw [prevStep_nextStep hi]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem nextNonZeroVal_step {w : List Nat} {i : Nat}
    (hSum : 0 < w.sum) (hi : i < w.length) :
    nextNonZeroVal w i =
      if w.getD ((i + 1) % w.length) 0 == 0 then
        nextNonZeroVal w ((i + 1) % w.length)
      else
        w.getD ((i + 1) % w.length) 0 := by
  obtain ⟨j, hj, hjNe⟩ := list_exists_pos_of_sum_pos w hSum
  have hKpos : 0 < w.length := by omega
  let i' := (i + 1) % w.length
  have hi' : i' < w.length := Nat.mod_lt _ hKpos
  have hlen : w.length = (w.length - 1) + 1 := by omega
  by_cases hz : w.getD i' 0 = 0
  · have hzb : (w.getD ((i + 1) % w.length) 0 == 0) = true := beq_iff_eq.mpr hz
    have hji' : j ≠ i' := fun h => hjNe (h ▸ hz)
    let steps := (j + w.length - i') % w.length
    have hstepsPos : 0 < steps := by
      dsimp [steps]
      by_contra h0
      have hmod0 : (j + w.length - i') % w.length = 0 := by omega
      by_cases hle : i' ≤ j
      · rw [show j + w.length - i' = (j - i') + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod0
        omega
    have hstepsLt : steps < w.length := Nat.mod_lt _ hKpos
    let d := steps - 1
    have hhit : (i' + (d + 1)) % w.length = j := by
      have h1 : d + 1 = steps := by omega
      rw [h1]
      have h2 : (i' + (j + w.length - i') % w.length) % w.length =
          (i' + (j + w.length - i')) % w.length := Nat.add_mod_mod _ _ _
      dsimp only [steps]
      rw [h2, show i' + (j + w.length - i') = j + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simp only [hzb, ↓reduceIte]
    calc nextNonZeroVal w i
        = nextNonZeroAux w i w.length := rfl
      _ = nextNonZeroAux w i ((w.length - 1) + 1) := congrArg (nextNonZeroAux w i) hlen
      _ = nextNonZeroAux w i' (w.length - 1) := by
            conv_lhs => unfold nextNonZeroAux
            dsimp only
            simp only [hzb, ↓reduceIte]; rfl
      _ = nextNonZeroAux w i' w.length :=
            nextNonZeroAux_eq_of_hit w d (w.length - 1) w.length i' (by omega) (by omega) (by rwa [hhit])
      _ = nextNonZeroVal w i' := rfl
  · have hbf : (w.getD ((i + 1) % w.length) 0 == 0) = false := beq_false_of_ne hz
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    calc nextNonZeroVal w i
        = nextNonZeroAux w i w.length := rfl
      _ = nextNonZeroAux w i ((w.length - 1) + 1) := congrArg (nextNonZeroAux w i) hlen
      _ = w.getD ((i + 1) % w.length) 0 := by
            conv_lhs => unfold nextNonZeroAux
            dsimp only
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem k301LocalAt_eq_zero {w : List Nat} {i : Nat} (h0 : w.getD i 0 = 0) :
    k301LocalAt w i =
      (0, (if 2 ≤ prevNonZeroVal w i then 2 else 0) + (if 2 ≤ nextNonZeroVal w i then 1 else 0)) := by
  unfold k301LocalAt; simp only [h0, beq_self_eq_true, ↓reduceIte]

private theorem k301LocalAt_eq_one {w : List Nat} {i : Nat} (h1 : w.getD i 0 = 1) :
    k301LocalAt w i =
      if w.getD ((i + w.length - 1) % w.length) 0 == 0 then
        (1, 2 + (if 2 ≤ prevNonZeroVal w i then 1 else 0))
      else
        (1, if 2 ≤ w.getD ((i + w.length - 1) % w.length) 0 then 1 else 0) := by
  unfold k301LocalAt
  have h01 : ((1 : Nat) == 0) = false := rfl
  dsimp only; rw [h1]; simp only [h01, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem k301LocalAt_eq_ge2 {w : List Nat} {i : Nat} (h2 : 2 ≤ w.getD i 0) :
    k301LocalAt w i = (w.getD i 0, 0) := by
  unfold k301LocalAt
  have hb0 : (w.getD i 0 == 0) = false := beq_false_of_ne (by omega)
  have hb1 : (w.getD i 0 == 1) = false := beq_false_of_ne (by omega)
  dsimp only; simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]

/-- **Unconditional 6-Move Cyclic Step Theorem**:
for ANY cyclic word `w` with positive sum (`0 < w.sum`), every step `i → (i + 1) % w.length`
in `k301LocalAt w` is a legal transition of `k301ValidStep`. -/
theorem k301LocalAt_step {w : List Nat} (hSum : 0 < w.sum) {i : Nat} (hi : i < w.length) :
    k301ValidStep (k301LocalAt w i) (k301LocalAt w ((i + 1) % w.length)) = true := by
  have hprev_i' : ((i + 1) % w.length + w.length - 1) % w.length = i := prevStep_nextStep hi
  have hnext := nextNonZeroVal_step hSum hi
  by_cases hgi0 : w.getD i 0 = 0
  · have hprev_eq := prevNonZeroVal_step_zero hSum hi hgi0
    rw [k301LocalAt_eq_zero hgi0]
    by_cases hgn0 : w.getD ((i + 1) % w.length) 0 = 0
    · have hnext_eq : nextNonZeroVal w i = nextNonZeroVal w ((i + 1) % w.length) := by
        have hzb : (w.getD ((i + 1) % w.length) 0 == 0) = true := beq_iff_eq.mpr hgn0
        rw [hzb, ite_eq_left rfl] at hnext
        exact hnext
      rw [k301LocalAt_eq_zero hgn0, hprev_eq, hnext_eq]
      unfold k301ValidStep
      simp
    · have hnext_eq : nextNonZeroVal w i = w.getD ((i + 1) % w.length) 0 := by
        have hbf : (w.getD ((i + 1) % w.length) 0 == 0) = false := beq_false_of_ne hgn0
        rw [hbf, ite_eq_right (by decide)] at hnext
        exact hnext
      by_cases hgn1 : w.getD ((i + 1) % w.length) 0 = 1
      · rw [k301LocalAt_eq_one hgn1, hprev_i', hgi0, hnext_eq, hgn1, hprev_eq]
        unfold k301ValidStep
        by_cases hp : 2 ≤ prevNonZeroVal w i <;> simp [hp]
      · have hgn2 : 2 ≤ w.getD ((i + 1) % w.length) 0 := by omega
        rw [k301LocalAt_eq_ge2 hgn2, hnext_eq]
        unfold k301ValidStep
        by_cases hp : 2 ≤ prevNonZeroVal w i <;>
          simp only [hp, hgn2, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] <;>
          right <;> exact ⟨⟨trivial, by decide⟩, trivial⟩
  · have hprev_eq := prevNonZeroVal_step_pos hi hgi0
    by_cases hgi1 : w.getD i 0 = 1
    · have hcur : (k301LocalAt w i).1 = 1 := (k301LocalAt_fst w i).trans hgi1
      have hcurEq : k301LocalAt w i = (1, (k301LocalAt w i).2) := Prod.ext hcur rfl
      rw [hcurEq]
      by_cases hgn0 : w.getD ((i + 1) % w.length) 0 = 0
      · rw [k301LocalAt_eq_zero hgn0, hprev_eq, hgi1]
        unfold k301ValidStep
        by_cases hn : 2 ≤ nextNonZeroVal w ((i + 1) % w.length) <;> simp [hn]
      · by_cases hgn1 : w.getD ((i + 1) % w.length) 0 = 1
        · rw [k301LocalAt_eq_one hgn1, hprev_i', hgi1]
          unfold k301ValidStep; simp
        · have hgn2 : 2 ≤ w.getD ((i + 1) % w.length) 0 := by omega
          rw [k301LocalAt_eq_ge2 hgn2]
          unfold k301ValidStep
          simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          right; exact ⟨hgn2, trivial⟩
    · have hgi2 : 2 ≤ w.getD i 0 := by omega
      rw [k301LocalAt_eq_ge2 hgi2]
      have h0i : (w.getD i 0 == 0) = false := beq_false_of_ne hgi0
      by_cases hgn0 : w.getD ((i + 1) % w.length) 0 = 0
      · rw [k301LocalAt_eq_zero hgn0, hprev_eq]
        unfold k301ValidStep
        by_cases hn : 2 ≤ nextNonZeroVal w ((i + 1) % w.length) <;>
          simp only [h0i, hgi2, hn, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;>
          left <;> left <;> decide
      · by_cases hgn1 : w.getD ((i + 1) % w.length) 0 = 1
        · rw [k301LocalAt_eq_one hgn1, hprev_i']
          unfold k301ValidStep
          simp only [h0i, hgi2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          left; right; exact ⟨trivial, trivial⟩
        · have hgn2 : 2 ≤ w.getD ((i + 1) % w.length) 0 := by omega
          rw [k301LocalAt_eq_ge2 hgn2]
          unfold k301ValidStep
          simp only [h0i, hgi2, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          right; exact ⟨hgn2, trivial⟩

/-- Any 3-step chain `s0 → sA → sB → s3` with tip fan degrees in `[gLo, gMaxTip]`
certifies `k301ValidCapStep gLo gMaxTip s0 s3 (sA.1 + sB.1) = true`. -/
theorem k301ValidCapStep_of_chain {gLo gMaxTip : Nat} {sc sA sB sn : K301LocalState}
    (hA_lo : gLo ≤ sA.1) (hA_val : k301ValidState gMaxTip sA = true)
    (hB_lo : gLo ≤ sB.1) (hB_val : k301ValidState gMaxTip sB = true)
    (h1 : k301ValidStep sc sA = true)
    (h2 : k301ValidStep sA sB = true)
    (h3 : k301ValidStep sB sn = true) :
    k301ValidCapStep gLo gMaxTip sc sn (sA.1 + sB.1) = true := by
  have hmem : ∀ s : K301LocalState, gLo ≤ s.1 → k301ValidState gMaxTip s = true →
      s ∈ (List.range (gMaxTip + 1)).flatMap fun g =>
        if g < gLo then []
        else if g == 0 || g == 1 then (List.range 4).map fun t => (g, t)
        else [(g, 0)] := by
    rintro ⟨g, t⟩ hlo hval
    simp only [k301ValidState, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨hle, ht⟩ := hval
    rw [List.mem_flatMap]
    refine ⟨g, List.mem_range.mpr (by omega), ?_⟩
    have hnotLt : ¬ g < gLo := by omega
    simp only [hnotLt, ↓reduceIte]
    by_cases hg0 : g = 0
    · subst hg0
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at ht
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨t, ht, rfl⟩
    · by_cases hg1 : g = 1
      · subst hg1
        have h10 : ((1 : Nat) == 0) = false := rfl
        simp only [h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq] at ht
        simp only [h10, Bool.false_or, beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨t, ht, rfl⟩
      · have hb0 : (g == 0) = false := beq_false_of_ne hg0
        have hb1 : (g == 1) = false := beq_false_of_ne hg1
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at ht
        subst ht
        simp [hb0, hb1]
  unfold k301ValidCapStep
  rw [List.any_eq_true]
  refine ⟨sA, hmem sA hA_lo hA_val, ?_⟩
  simp only [h1, Bool.true_and, List.any_eq_true]
  exact ⟨sB, hmem sB hB_lo hB_val, by simp [h2, h3]⟩

/-! #### Deterministic 6-State Eq. `(17)` Boundary-Edge Phase Automaton -/

/-- Exact Eq. `(17)` proximity phase `prox ∈ {0, 1, 2}` at boundary-edge cursor `e`
for a surviving boundary cycle of length `B0 ≥ 3` with cut edge at `cutPos < B0`. -/
def e1ProxAt (B0 cutPos e : Nat) : Nat :=
  if e % B0 == cutPos then 1
  else if e % B0 == (cutPos + 1) % B0 then 2
  else 0

/-- Exact 6-state Eq. `(17)` phase `(used, prox)` at cursor `e` (`0 ≤ e ≤ B0`). -/
def e1PhaseAt (B0 cutPos e : Nat) : PsiPhase :=
  ⟨decide (cutPos < e), e1ProxAt B0 cutPos e⟩

/-- Exact Eq. `(17)` move taken on boundary edge `e < B0`. -/
def e1MoveAt (B0 cutPos e : Nat) : PsiMove :=
  if e == cutPos then ⟨true, 1, 1, e1PhaseAt B0 cutPos (e + 1)⟩
  else if (e + 1) % B0 == cutPos then ⟨false, 0, -1, e1PhaseAt B0 cutPos (e + 1)⟩
  else if e == (cutPos + 1) % B0 then ⟨false, -1, 0, e1PhaseAt B0 cutPos (e + 1)⟩
  else ⟨false, 0, 0, e1PhaseAt B0 cutPos (e + 1)⟩

/-- Deterministic length-`B0` cyclic `edgeMoves6` sequence for cut position `cutPos < B0`. -/
def buildE1Moves6 (B0 cutPos : Nat) : List PsiMove :=
  (List.range B0).map (e1MoveAt B0 cutPos)

theorem e1ProxAt_lt_three (B0 cutPos e : Nat) : e1ProxAt B0 cutPos e < 3 := by
  unfold e1ProxAt; split_ifs <;> omega

theorem e1ProxAt_mem_012 (B0 cutPos e : Nat) : e1ProxAt B0 cutPos e ∈ [0, 1, 2] := by
  unfold e1ProxAt; split_ifs <;> simp

theorem e1ProxAt_B0 (B0 cutPos : Nat) : e1ProxAt B0 cutPos B0 = e1ProxAt B0 cutPos 0 := by
  unfold e1ProxAt; simp

theorem buildE1Moves6_length (B0 cutPos : Nat) : (buildE1Moves6 B0 cutPos).length = B0 := by
  simp [buildE1Moves6]

theorem e1MoveAt_mem_edgeMoves6 {B0 cutPos e : Nat}
    (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (he : e < B0) :
    e1MoveAt B0 cutPos e ∈ edgeMoves6 (e1PhaseAt B0 cutPos e) := by
  have hModE : e % B0 = e := Nat.mod_eq_of_lt he
  have hCutNeNext : cutPos ≠ (cutPos + 1) % B0 := by
    by_cases hlt : cutPos + 1 < B0
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : cutPos + 1 = B0 := by omega
      rw [this, Nat.mod_self]; omega
  have hNextNeNext2 : (cutPos + 1) % B0 ≠ (cutPos + 2) % B0 := by
    have h1 : ((cutPos + 1) % B0 + 1) % B0 = (cutPos + 2) % B0 := by rw [Nat.mod_add_mod]
    have hm := Nat.mod_lt (cutPos + 1) (show 0 < B0 by omega)
    by_cases hlt : (cutPos + 1) % B0 + 1 < B0
    · rw [← h1, Nat.mod_eq_of_lt hlt]; omega
    · have : (cutPos + 1) % B0 + 1 = B0 := by omega
      rw [← h1, this, Nat.mod_self]; omega
  have hCutNeNext2 : cutPos ≠ (cutPos + 2) % B0 := by
    by_cases hlt : cutPos + 2 < B0
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hsub : (cutPos + 2) % B0 = cutPos + 2 - B0 := by
        rw [← Nat.mod_eq_of_lt (show cutPos + 2 - B0 < B0 by omega),
          ← Nat.add_mod_right (cutPos + 2 - B0) B0,
          show cutPos + 2 - B0 + B0 = cutPos + 2 by omega]
      rw [hsub]; omega
  by_cases h1 : e = cutPos
  · subst e
    have hlt1 : ¬ cutPos < cutPos := Nat.lt_irrefl _
    have hlt2 : cutPos < cutPos + 1 := Nat.lt_succ_self _
    have hp1 : e1ProxAt B0 cutPos cutPos = 1 := by simp [e1ProxAt, hModE]
    have hp2 : e1ProxAt B0 cutPos (cutPos + 1) = 2 := by
      unfold e1ProxAt
      have hne : ((cutPos + 1) % B0 == cutPos) = false := beq_false_of_ne hCutNeNext.symm
      simp [hne]
    unfold e1MoveAt e1PhaseAt
    rw [hp1, hp2]
    simp [edgeMoves6]
  · have hb1 : (e == cutPos) = false := beq_false_of_ne h1
    have husedEq : decide (cutPos < e + 1) = decide (cutPos < e) := by
      by_cases hlt : cutPos < e
      · simp [hlt, show cutPos < e + 1 by omega]
      · simp [hlt, show ¬ cutPos < e + 1 by omega]
    by_cases h2 : (e + 1) % B0 = cutPos
    · have heNeNext : e ≠ (cutPos + 1) % B0 := by
        intro heq
        have hstep : (e + 1) % B0 = (cutPos + 2) % B0 := by
          rw [heq, Nat.mod_add_mod]
        exact hCutNeNext2 (h2.symm.trans hstep)
      have hp1 : e1ProxAt B0 cutPos e = 0 := by
        unfold e1ProxAt
        rw [hModE]
        simp [hb1, beq_false_of_ne heNeNext]
      have hp2 : e1ProxAt B0 cutPos (e + 1) = 1 := by
        unfold e1ProxAt; simp [h2]
      unfold e1MoveAt e1PhaseAt
      rw [husedEq, hp1, hp2]
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true]
      cases decide (cutPos < e) <;> simp [edgeMoves6]
    · have hb2 : ((e + 1) % B0 == cutPos) = false := beq_false_of_ne h2
      by_cases h3 : e = (cutPos + 1) % B0
      · have hp1 : e1ProxAt B0 cutPos e = 2 := by
          unfold e1ProxAt; rw [hModE, hb1]; simp [h3]
        have hneNext : (e + 1) % B0 ≠ (cutPos + 1) % B0 := by
          rw [h3, Nat.mod_add_mod]; exact hNextNeNext2.symm
        have hp2 : e1ProxAt B0 cutPos (e + 1) = 0 := by
          unfold e1ProxAt; simp [hb2, beq_false_of_ne hneNext]
        unfold e1MoveAt e1PhaseAt
        rw [husedEq, hp1, hp2, hb1, hb2]
        simp only [Bool.false_eq_true, ↓reduceIte, h3, beq_self_eq_true]
        cases decide (cutPos < (cutPos + 1) % B0) <;> simp [edgeMoves6]
      · have hb3 : (e == (cutPos + 1) % B0) = false := beq_false_of_ne h3
        have hneNext : (e + 1) % B0 ≠ (cutPos + 1) % B0 := by
          intro heq
          apply h1
          have hp := prevStep_nextStep he
          have hc := prevStep_nextStep hCut
          rw [← hp, heq, hc]
        have hp1 : e1ProxAt B0 cutPos e = 0 := by
          unfold e1ProxAt; rw [hModE, hb1, hb3]; rfl
        have hp2 : e1ProxAt B0 cutPos (e + 1) = 0 := by
          unfold e1ProxAt; simp [hb2, beq_false_of_ne hneNext]
        unfold e1MoveAt e1PhaseAt
        rw [husedEq, hp1, hp2]
        simp only [hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
        cases decide (cutPos < e) <;> simp [edgeMoves6]

theorem buildE1Moves6_valid {B0 cutPos : Nat} (hB3 : 3 ≤ B0) (hCut : cutPos < B0) :
    ∀ (i : Nat) (hi : i < (buildE1Moves6 B0 cutPos).length),
      let cur : PsiPhase :=
        if i = 0 then ⟨false, e1ProxAt B0 cutPos 0⟩
        else (buildE1Moves6 B0 cutPos)[i - 1]!.next
      (buildE1Moves6 B0 cutPos)[i] ∈ edgeMoves6 cur := by
  intro i hi
  have hiB : i < B0 := by simpa [buildE1Moves6_length] using hi
  have hget : (buildE1Moves6 B0 cutPos)[i] = e1MoveAt B0 cutPos i := by
    simp [buildE1Moves6]
  rw [hget]
  by_cases hi0 : i = 0
  · subst hi0
    have hph : (⟨false, e1ProxAt B0 cutPos 0⟩ : PsiPhase) = e1PhaseAt B0 cutPos 0 := by
      simp [e1PhaseAt]
    simp only [↓reduceIte, hph]
    exact e1MoveAt_mem_edgeMoves6 hB3 hCut hiB
  · have hpLt : i - 1 < (buildE1Moves6 B0 cutPos).length := by
      rw [buildE1Moves6_length]; omega
    have hprev : (buildE1Moves6 B0 cutPos)[i - 1]! = e1MoveAt B0 cutPos (i - 1) := by
      rw [getElem!_pos (buildE1Moves6 B0 cutPos) (i - 1) hpLt]; simp [buildE1Moves6]
    have hnextEq : (e1MoveAt B0 cutPos (i - 1)).next = e1PhaseAt B0 cutPos i := by
      unfold e1MoveAt
      have h1 : i - 1 + 1 = i := by omega
      split_ifs <;> simp [h1]
    simp only [hi0, ↓reduceIte, hprev, hnextEq]
    exact e1MoveAt_mem_edgeMoves6 hB3 hCut hiB

theorem buildE1Moves6_end {B0 cutPos : Nat} (hB3 : 3 ≤ B0) (hCut : cutPos < B0) :
    (match (buildE1Moves6 B0 cutPos).getLast? with
      | none => (⟨false, e1ProxAt B0 cutPos 0⟩ : PsiPhase)
      | some m => m.next) = (⟨true, e1ProxAt B0 cutPos 0⟩ : PsiPhase) := by
  have hLen : (buildE1Moves6 B0 cutPos).length = B0 := buildE1Moves6_length B0 cutPos
  have hLastLt : B0 - 1 < (buildE1Moves6 B0 cutPos).length := by omega
  have hLast : (buildE1Moves6 B0 cutPos).getLast? =
      some ((buildE1Moves6 B0 cutPos)[B0 - 1]'hLastLt) := by
    rw [List.getLast?_eq_getElem?, hLen, List.getElem?_eq_getElem hLastLt]
  rw [hLast]
  have hget : (buildE1Moves6 B0 cutPos)[B0 - 1]'hLastLt = e1MoveAt B0 cutPos (B0 - 1) := by
    simp [buildE1Moves6]
  rw [hget]
  dsimp only
  have hnextEq : (e1MoveAt B0 cutPos (B0 - 1)).next = e1PhaseAt B0 cutPos B0 := by
    unfold e1MoveAt
    have h1 : B0 - 1 + 1 = B0 := by omega
    split_ifs <;> simp [h1]
  rw [hnextEq]
  unfold e1PhaseAt
  simp [hCut, e1ProxAt_B0]

/-- Pure transition-level predicate matching `FixedSkeletonDP.validE1Step`. -/
def validE1Transition (e1Flag : Bool) (psiMode : PsiMode)
    (srcUsed : Bool) (srcProx : Nat) (dstUsed : Bool) (dstProx : Nat) (isCut : Bool) : Bool :=
  if !e1Flag then
    !srcUsed && !dstUsed && srcProx == 0 && dstProx == 0 && !isCut
  else match psiMode with
  | .off =>
      srcProx == 0 && dstProx == 0 &&
      ((!srcUsed && !isCut && !dstUsed) ||
       (!srcUsed && isCut && dstUsed) ||
       (srcUsed && !isCut && dstUsed))
  | .cutEp =>
      srcProx < 3 && dstProx < 3 &&
      ((!srcUsed && !isCut && !dstUsed) ||
       (!srcUsed && isCut && dstUsed) ||
       (srcUsed && !isCut && dstUsed))

theorem validE1Step_eq_validE1Transition (e1Flag : Bool) (psiMode : PsiMode) (tr : DPTransEdge) :
    validE1Step e1Flag psiMode tr =
      validE1Transition e1Flag psiMode tr.srcE1Used tr.srcE1Prox tr.dstE1Used tr.dstE1Prox
        tr.isCutStep := rfl

/-- Grouped per-step `e1` phase trace across `K` shell steps. -/
structure E1StepTrace where
  e1Prox0 : Nat
  srcUsed : Nat → Bool
  srcProx : Nat → Nat
  dstUsed : Nat → Bool
  dstProx : Nat → Nat
  isCut : Nat → Bool

/-- Deterministic per-step `e1` phase trace induced by grouping `B0` boundary edges
into `K` shell steps with edge counts `stepEdgeCounts` (summing to `B0`) and cut
position `cutPos < B0`. -/
def buildE1StepTrace (e1Flag : Bool) (psiMode : PsiMode) (B0 cutPos : Nat)
    (stepEdgeCounts : List Nat) : E1StepTrace :=
  if !e1Flag then
    { e1Prox0 := 0
      srcUsed := fun _ => false
      srcProx := fun _ => 0
      dstUsed := fun _ => false
      dstProx := fun _ => 0
      isCut := fun _ => false }
  else
    let pref (t : Nat) : Nat := (stepEdgeCounts.take t).sum
    match psiMode with
    | .off =>
        { e1Prox0 := 0
          srcUsed := fun t => decide (cutPos < pref t)
          srcProx := fun _ => 0
          dstUsed := fun t => decide (cutPos < pref (t + 1))
          dstProx := fun _ => 0
          isCut := fun t => decide (pref t ≤ cutPos ∧ cutPos < pref (t + 1)) }
    | .cutEp =>
        { e1Prox0 := e1ProxAt B0 cutPos 0
          srcUsed := fun t => decide (cutPos < pref t)
          srcProx := fun t => e1ProxAt B0 cutPos (pref t)
          dstUsed := fun t => decide (cutPos < pref (t + 1))
          dstProx := fun t => e1ProxAt B0 cutPos (pref (t + 1))
          isCut := fun t => decide (pref t ≤ cutPos ∧ cutPos < pref (t + 1)) }

private theorem take_sum_mono (L : List Nat) (t : Nat) :
    (L.take t).sum ≤ (L.take (t + 1)).sum := by
  by_cases ht : t < L.length
  · rw [List.take_succ_eq_append_getElem ht, List.sum_append]; simp
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem buildE1StepTrace_spec {e1Flag : Bool} {psiMode : PsiMode} {B0 cutPos K : Nat}
    {stepEdgeCounts : List Nat}
    (hKPos : 0 < K) (hLen : stepEdgeCounts.length = K)
    (hSum : e1Flag = true → stepEdgeCounts.sum = B0)
    (hCut : e1Flag = true → cutPos < B0) :
    let tr := buildE1StepTrace e1Flag psiMode B0 cutPos stepEdgeCounts
    tr.e1Prox0 ∈ (if e1Flag && psiMode == .cutEp then [0, 1, 2] else [0]) ∧
    tr.srcUsed 0 = false ∧
    tr.srcProx 0 = tr.e1Prox0 ∧
    (∀ t, t + 1 < K → tr.dstUsed t = tr.srcUsed (t + 1) ∧ tr.dstProx t = tr.srcProx (t + 1)) ∧
    tr.dstUsed (K - 1) = e1Flag ∧
    tr.dstProx (K - 1) = tr.e1Prox0 ∧
    (∀ t < K, validE1Transition e1Flag psiMode
      (tr.srcUsed t) (tr.srcProx t) (tr.dstUsed t) (tr.dstProx t) (tr.isCut t) = true) := by
  cases e1Flag with
  | false =>
    simp [buildE1StepTrace, validE1Transition]
  | true =>
    have hS : stepEdgeCounts.sum = B0 := hSum rfl
    have hC : cutPos < B0 := hCut rfl
    have hPrefK : (stepEdgeCounts.take (K - 1 + 1)).sum = B0 := by
      rw [show K - 1 + 1 = stepEdgeCounts.length by omega, List.take_length, hS]
    have hStepBool (t : Nat) :
        ((!decide (cutPos < (stepEdgeCounts.take t).sum) &&
          !decide ((stepEdgeCounts.take t).sum ≤ cutPos ∧ cutPos < (stepEdgeCounts.take (t + 1)).sum) &&
          !decide (cutPos < (stepEdgeCounts.take (t + 1)).sum)) ||
         (!decide (cutPos < (stepEdgeCounts.take t).sum) &&
          decide ((stepEdgeCounts.take t).sum ≤ cutPos ∧ cutPos < (stepEdgeCounts.take (t + 1)).sum) &&
          decide (cutPos < (stepEdgeCounts.take (t + 1)).sum)) ||
         (decide (cutPos < (stepEdgeCounts.take t).sum) &&
          !decide ((stepEdgeCounts.take t).sum ≤ cutPos ∧ cutPos < (stepEdgeCounts.take (t + 1)).sum) &&
          decide (cutPos < (stepEdgeCounts.take (t + 1)).sum))) = true := by
      have hm := take_sum_mono stepEdgeCounts t
      by_cases h1 : cutPos < (stepEdgeCounts.take t).sum
      · have h2 : cutPos < (stepEdgeCounts.take (t + 1)).sum := by omega
        simp [h1, h2]
      · by_cases h2 : cutPos < (stepEdgeCounts.take (t + 1)).sum
        · simp [h1, h2, show (stepEdgeCounts.take t).sum ≤ cutPos by omega]
        · simp [h1, h2]
    cases psiMode with
    | off =>
      dsimp only [buildE1StepTrace]
      refine ⟨by simp, by simp, rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, rfl, fun t _ => ?_⟩
      · simp [hPrefK, hC]
      · unfold validE1Transition
        simpa using hStepBool t
    | cutEp =>
      dsimp only [buildE1StepTrace]
      refine ⟨?_, by simp, by simp, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, fun t _ => ?_⟩
      · simpa using e1ProxAt_mem_012 B0 cutPos 0
      · simp [hPrefK, hC]
      · simp [hPrefK, e1ProxAt_B0]
      · unfold validE1Transition
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨e1ProxAt_lt_three _ _ _, e1ProxAt_lt_three _ _ _⟩, hStepBool t⟩

/-! ### Section 2: Deterministic `DPState` Execution & `K301TransitionComplete` Closure -/

/-- Position-level admissibility of fan letter `g` at shell index `t` under `spec`. -/
def k301PosAllowed (spec : DPFilterSpec) (t g : Nat) : Bool :=
  spec.gLo ≤ g && g ≤ spec.gHi &&
  spec.posLo.getD t spec.gLo ≤ g && g ≤ spec.posHi.getD t spec.gHi &&
  !(g == 0 && spec.reqNonportZ == some false && spec.isOrd.getD t false)

/-- Exact semantic conditions under which cyclic word `word` (with optional single-`C6`
cap placement `capOpt = some (capIdx, capAdd)`) satisfies `spec: DPFilterSpec`. -/
structure WordMatchesDPFilter (spec : DPFilterSpec) (word : List Nat)
    (capOpt : Option (Nat × Nat)) : Prop where
  hLen : word.length = spec.K
  hPos : ∀ i < spec.K, k301PosAllowed spec i (word.getD i 0) = true
  hCapAndSum : match capOpt with
    | none => spec.c2Flag = false ∧ word.sum = spec.B0
    | some (capIdx, capAdd) =>
        spec.c2Flag = true ∧ capIdx < spec.K ∧ capAdd ≤ 2 * spec.gMaxTip ∧
          word.sum + capAdd = spec.B0
  hReqHasZero : ∀ want, spec.reqHasZero = some want →
    ((∃ i < spec.K, word.getD i 0 = 0) ↔ want = true)
  hReqDegS5 : ∀ want, spec.reqDegS5 = some want →
    ((∃ i < spec.K, spec.isOrd.getD i false = true ∧ word.getD i 0 = 1) ↔ want = true)
  hReqNonportZ : ∀ want, spec.reqNonportZ = some want →
    ((∃ i < spec.K, spec.isOrd.getD i false = true ∧ word.getD i 0 = 0) ↔ want = true)
  hReqMaxG2 : ∀ want, spec.reqMaxG2 = some want →
    ((∀ i < spec.K, word.getD i 0 ≤ 2) ↔ want = true)
  hReqNoOrd00 : ∀ want, spec.reqNoOrd00 = some want →
    ((¬ ∃ i < spec.K, word.getD i 0 = 0 ∧ spec.isOrd.getD i false = true ∧
        word.getD ((i + 1) % spec.K) 0 = 0 ∧
        spec.isOrd.getD ((i + 1) % spec.K) false = true) ↔ want = true)
  hReqNoOrd000 : ∀ want, spec.reqNoOrd000 = some want →
    ((¬ ∃ i < spec.K, word.getD i 0 = 0 ∧ spec.isOrd.getD i false = true ∧
        word.getD ((i + 1) % spec.K) 0 = 0 ∧
        spec.isOrd.getD ((i + 1) % spec.K) false = true ∧
        word.getD ((i + 2) % spec.K) 0 = 0 ∧
        spec.isOrd.getD ((i + 2) % spec.K) false = true) ↔ want = true)
  hExcl : ∀ w ∈ spec.exclWords, ¬ (spec.K ≤ w.length ∧ w.take spec.K = word)

/-- Expected `earCarryG` carried in `DPState` at shell position `t`:
captures `word[t]` when `t ∈ earFu`, holds `word[t - 1]` across `(t - 1) → t`
when `t - 1 ∈ earFu` (so ear-tip step `t = fm` sees `g[fu]`), and is `0` otherwise. -/
def expectedEarCarryG (spec : DPFilterSpec) (word : List Nat) (t : Nat) : Nat :=
  if spec.earFu.contains t then word.getD t 0
  else if 0 < t && spec.earFu.contains (t - 1) then word.getD (t - 1) 0
  else 0

/-- Deterministic single-step state update mirroring `FixedSkeletonDP.advanceDPState`
(without option pruning) so the entire `K`-step `DPState` list is explicitly constructed. -/
def stepDPStateRaw (spec : DPFilterSpec) (t : Nat) (st : DPState) (tr : DPTransEdge) : DPState :=
  let pNxt := t + 1
  let gn := tr.gNext
  let oi := spec.isOrd.getD pNxt false
  let nCap := st.capUsed || tr.isCapStep
  let nbs := st.bSum + gn + tr.capBAdd
  let trackHz := spec.reqHasZero.isSome
  let trackD5 := spec.reqDegS5.isSome
  let trackNpz := spec.reqNonportZ.isSome
  let trackHg3 := spec.reqMaxG2.isSome
  let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
  let trackEx := !spec.exclWords.isEmpty
  let (nor, nlor, noall, nh00, nh000) :=
    if !trackOrd then (0, 0, false, false, false)
    else if gn == 0 && oi then
      let nor' := min (st.ordRun + 1) 3
      (nor',
       if st.allOrdZero then nor' else st.leadOrdRun,
       st.allOrdZero,
       st.hasOrd00 || (2 ≤ nor'),
       st.hasOrd000 || (3 ≤ nor'))
    else
      (0, st.leadOrdRun, false, st.hasOrd00, st.hasOrd000)
  let nmm := if trackEx then st.exclMask &&& matchBitsAt pNxt gn spec.exclWords else 0
  { localState := tr.dstLocal
    bSum := nbs
    e1Used := tr.dstE1Used
    e1Prox := tr.dstE1Prox
    capUsed := nCap
    earCarryG := if spec.earFu.contains pNxt then gn else if spec.earFu.contains t then st.earCarryG else 0
    hasZero := trackHz && (st.hasZero || gn == 0)
    hasDegS5 := trackD5 && (st.hasDegS5 || (oi && gn == 1))
    hasNonportZ := trackNpz && (st.hasNonportZ || (oi && gn == 0))
    hasGGe3 := trackHg3 && (st.hasGGe3 || 3 ≤ gn)
    ordRun := nor
    leadOrdRun := nlor
    allOrdZero := noall
    hasOrd00 := nh00
    hasOrd000 := nh000
    exclMask := nmm }

/-- Deterministic initial `DPState` mirroring `FixedSkeletonDP.initDPState`. -/
def initDPStateRaw (spec : DPFilterSpec) (s0Local g0 e1Prox0 : Nat) : DPState :=
  let o0 := spec.isOrd.getD 0 false
  let trackHz := spec.reqHasZero.isSome
  let trackD5 := spec.reqDegS5.isSome
  let trackNpz := spec.reqNonportZ.isSome
  let trackHg3 := spec.reqMaxG2.isSome
  let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
  let trackEx := !spec.exclWords.isEmpty
  let ord0 : Nat := if trackOrd && g0 == 0 && o0 then 1 else 0
  let fullMask : Nat := (1 <<< spec.exclWords.length) - 1
  let m0 : Nat := if trackEx then fullMask &&& matchBitsAt 0 g0 spec.exclWords else 0
  { localState := s0Local
    bSum := g0
    e1Used := false
    e1Prox := e1Prox0
    capUsed := false
    earCarryG := if spec.earFu.contains 0 then g0 else 0
    hasZero := trackHz && (g0 == 0)
    hasDegS5 := trackD5 && o0 && (g0 == 1)
    hasNonportZ := trackNpz && o0 && (g0 == 0)
    hasGGe3 := trackHg3 && (3 ≤ g0)
    ordRun := ord0
    leadOrdRun := ord0
    allOrdZero := trackOrd && (g0 == 0 && o0)
    hasOrd00 := false
    hasOrd000 := false
    exclMask := m0 }

/-- Build the explicit length-`K` list of `DPState`s along `cycleSteps`. -/
def buildDPStatesAux (spec : DPFilterSpec) (cycleSteps : List DPTransEdge)
    (t : Nat) (cur : DPState) : Nat → List DPState
  | 0 => [cur]
  | rem + 1 =>
      let tr := cycleSteps.getD t defaultEdge
      cur :: buildDPStatesAux spec cycleSteps (t + 1) (stepDPStateRaw spec t cur tr) rem
where
  defaultEdge : DPTransEdge :=
    { srcLocal := 0, dstLocal := 0, gCur := 0, gNext := 0,
      srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
      isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
      tableTerms := #[] }

def buildDPStates (spec : DPFilterSpec) (s0Local g0 e1Prox0 : Nat)
    (cycleSteps : List DPTransEdge) : List DPState :=
  buildDPStatesAux spec cycleSteps 0 (initDPStateRaw spec s0Local g0 e1Prox0) (spec.K - 1)

theorem buildDPStatesAux_length (spec : DPFilterSpec) (cycleSteps : List DPTransEdge) :
    ∀ (rem t : Nat) (cur : DPState),
      (buildDPStatesAux spec cycleSteps t cur rem).length = rem + 1 := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro t cur
    simp [buildDPStatesAux, ih]

theorem buildDPStates_length (spec : DPFilterSpec) (hK : 0 < spec.K)
    (s0Local g0 e1Prox0 : Nat) (cycleSteps : List DPTransEdge) :
    (buildDPStates spec s0Local g0 e1Prox0 cycleSteps).length = spec.K := by
  unfold buildDPStates
  rw [buildDPStatesAux_length]
  omega

theorem buildDPStatesAux_getElem_zero (spec : DPFilterSpec) (cycleSteps : List DPTransEdge)
    (rem t : Nat) (cur : DPState) :
    (buildDPStatesAux spec cycleSteps t cur rem)[0]'(by rw [buildDPStatesAux_length]; omega) = cur := by
  cases rem <;> rfl

theorem buildDPStatesAux_getElem_succ (spec : DPFilterSpec) (cycleSteps : List DPTransEdge) :
    ∀ (rem t : Nat) (cur : DPState) (k : Nat) (hk : k + 1 < rem + 1),
      (buildDPStatesAux spec cycleSteps t cur rem)[k + 1]'(by rw [buildDPStatesAux_length]; exact hk) =
        stepDPStateRaw spec (t + k)
          ((buildDPStatesAux spec cycleSteps t cur rem)[k]'(by rw [buildDPStatesAux_length]; omega))
          (cycleSteps.getD (t + k) buildDPStatesAux.defaultEdge) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hk; omega
  | succ r ih =>
    intro t cur k hk
    cases k with
    | zero =>
      simp [buildDPStatesAux, buildDPStatesAux_getElem_zero]
    | succ k' =>
      have h := ih (t + 1) (stepDPStateRaw spec t cur (cycleSteps.getD t buildDPStatesAux.defaultEdge))
        k' (by omega)
      have ha : t + 1 + k' = t + (k' + 1) := by omega
      rw [ha] at h
      simpa [buildDPStatesAux] using h

private theorem suffix_sum_bounds {w : List Nat} {lo hi : Nat}
    (hB : ∀ i < w.length, lo ≤ w.getD i 0 ∧ w.getD i 0 ≤ hi) :
    ∀ (m : Nat), m ≤ w.length →
      (w.length - m) * lo ≤ (w.drop m).sum ∧ (w.drop m).sum ≤ (w.length - m) * hi := by
  intro m hm
  suffices h : ∀ (L : List Nat),
      (∀ x ∈ L, lo ≤ x ∧ x ≤ hi) → L.length * lo ≤ L.sum ∧ L.sum ≤ L.length * hi by
    have hL := h (w.drop m) (fun x hx => by
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
      have hlt : m + i < w.length := by simp at hi'; omega
      have hget : (w.drop m)[i]'hi' = w.getD (m + i) 0 := by
        simp [List.getD, List.getElem?_eq_getElem hlt]
      rw [hget]
      exact hB (m + i) hlt)
    simpa [List.length_drop] using hL
  intro L
  induction L with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hL
    have hx := hL x List.mem_cons_self
    have hxs := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

private def capBefore (capOpt : Option (Nat × Nat)) (t : Nat) : Bool :=
  match capOpt with
  | none => false
  | some (capIdx, _) => decide (capIdx < t)

private def capSumBefore (capOpt : Option (Nat × Nat)) (t : Nat) : Nat :=
  match capOpt with
  | none => 0
  | some (capIdx, capAdd) => if capIdx < t then capAdd else 0

/-- Per-step cap-edge match condition for optional single-`C6` cap `capOpt`. -/
def capStepMatch (capOpt : Option (Nat × Nat)) (t : Nat) (tr : DPTransEdge) : Prop :=
  match capOpt with
  | none => tr.isCapStep = false ∧ tr.capBAdd = 0
  | some (capIdx, capAdd) =>
      tr.isCapStep = decide (t = capIdx) ∧
      tr.capBAdd = if t = capIdx then capAdd else 0

private def capTarget (capOpt : Option (Nat × Nat)) : Nat :=
  match capOpt with
  | none => 0
  | some (_, capAdd) => capAdd

private def isOrdZeroAt (spec : DPFilterSpec) (word : List Nat) (i : Nat) : Bool :=
  (word.getD i 0 == 0) && spec.isOrd.getD i false

private theorem isOrdZeroAt_iff (spec : DPFilterSpec) (word : List Nat) (i : Nat) :
    isOrdZeroAt spec word i = true ↔ word.getD i 0 = 0 ∧ spec.isOrd.getD i false = true := by
  simp [isOrdZeroAt]

private theorem bool_beq_of_iff {b w : Bool} {P : Prop}
    (h1 : b = true ↔ P) (h2 : P ↔ w = true) : (b == w) = true := by
  have hiff : b = true ↔ w = true := h1.trans h2
  cases b <;> cases w <;> simp_all

/-- Step-by-step invariant of `buildDPStates` across all `t < spec.K`. -/
private theorem buildDPStates_inv
    (spec : DPFilterSpec) (hKPos : 0 < spec.K)
    (word : List Nat) (hWLen : word.length = spec.K) (capOpt : Option (Nat × Nat))
    (localOf : Nat → Nat) (e1Tr : E1StepTrace)
    (hE1Init : e1Tr.srcUsed 0 = false ∧ e1Tr.srcProx 0 = e1Tr.e1Prox0)
    (hE1Chain : ∀ t, t + 1 < spec.K →
      e1Tr.dstUsed t = e1Tr.srcUsed (t + 1) ∧ e1Tr.dstProx t = e1Tr.srcProx (t + 1))
    (cycleSteps : List DPTransEdge) (hLen : cycleSteps.length = spec.K)
    (hStepField : ∀ (t : Nat) (ht : t < spec.K),
      let tr := cycleSteps[t]'(by omega)
      tr.srcLocal = localOf t ∧
      tr.dstLocal = localOf ((t + 1) % spec.K) ∧
      tr.gCur = word.getD t 0 ∧
      tr.gNext = word.getD ((t + 1) % spec.K) 0 ∧
      tr.srcE1Used = e1Tr.srcUsed t ∧
      tr.srcE1Prox = e1Tr.srcProx t ∧
      tr.dstE1Used = e1Tr.dstUsed t ∧
      tr.dstE1Prox = e1Tr.dstProx t ∧
      tr.isCutStep = e1Tr.isCut t ∧
      capStepMatch capOpt t tr ∧
      (spec.earFm.contains t = true →
        tr.earCarryG = expectedEarCarryG spec word t)) :
    let states := buildDPStates spec (localOf 0) (word.getD 0 0) e1Tr.e1Prox0 cycleSteps
    ∀ (t : Nat) (ht : t < spec.K),
      let st := states[t]'(by rw [buildDPStates_length spec hKPos]; exact ht)
      st.localState = localOf t ∧
      st.bSum = (word.take (t + 1)).sum + capSumBefore capOpt t ∧
      st.e1Used = e1Tr.srcUsed t ∧
      st.e1Prox = e1Tr.srcProx t ∧
      st.capUsed = capBefore capOpt t ∧
      st.earCarryG = expectedEarCarryG spec word t ∧
      (st.hasZero = true ↔ spec.reqHasZero.isSome = true ∧ ∃ i ≤ t, word.getD i 0 = 0) ∧
      (st.hasDegS5 = true ↔ spec.reqDegS5.isSome = true ∧
        ∃ i ≤ t, spec.isOrd.getD i false = true ∧ word.getD i 0 = 1) ∧
      (st.hasNonportZ = true ↔ spec.reqNonportZ.isSome = true ∧
        ∃ i ≤ t, spec.isOrd.getD i false = true ∧ word.getD i 0 = 0) ∧
      (st.hasGGe3 = true ↔ spec.reqMaxG2.isSome = true ∧ ∃ i ≤ t, 3 ≤ word.getD i 0) ∧
      ((spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome) = true →
        (st.allOrdZero = true ↔ ∀ i ≤ t, isOrdZeroAt spec word i = true) ∧
        st.ordRun ≤ 3 ∧
        (1 ≤ st.ordRun ↔ isOrdZeroAt spec word t = true) ∧
        (2 ≤ st.ordRun ↔ 1 ≤ t ∧ isOrdZeroAt spec word (t - 1) = true ∧ isOrdZeroAt spec word t = true) ∧
        (3 ≤ st.ordRun ↔ 2 ≤ t ∧ isOrdZeroAt spec word (t - 2) = true ∧
          isOrdZeroAt spec word (t - 1) = true ∧ isOrdZeroAt spec word t = true) ∧
        st.leadOrdRun ≤ 3 ∧
        (1 ≤ st.leadOrdRun ↔ isOrdZeroAt spec word 0 = true) ∧
        (2 ≤ st.leadOrdRun ↔ 1 ≤ t ∧ isOrdZeroAt spec word 0 = true ∧ isOrdZeroAt spec word 1 = true) ∧
        (3 ≤ st.leadOrdRun ↔ 2 ≤ t ∧ isOrdZeroAt spec word 0 = true ∧
          isOrdZeroAt spec word 1 = true ∧ isOrdZeroAt spec word 2 = true) ∧
        (st.hasOrd00 = true ↔ ∃ i < t, isOrdZeroAt spec word i = true ∧ isOrdZeroAt spec word (i + 1) = true) ∧
        (st.hasOrd000 = true ↔ ∃ i, i + 2 ≤ t ∧ isOrdZeroAt spec word i = true ∧
          isOrdZeroAt spec word (i + 1) = true ∧ isOrdZeroAt spec word (i + 2) = true)) ∧
      (∀ wi, st.exclMask.testBit wi = true →
        ∃ h : wi < spec.exclWords.length,
          ∀ p ≤ t, p < spec.exclWords[wi].length ∧
            spec.exclWords[wi].getD p (word.getD p 0 + 1) = word.getD p 0) := by
  intro states t
  have hStLen : states.length = spec.K := buildDPStates_length spec hKPos _ _ _ _
  induction t with
  | zero =>
    intro _
    have hst0 : states[0]'(by omega) = initDPStateRaw spec (localOf 0) (word.getD 0 0) e1Tr.e1Prox0 := by
      unfold states buildDPStates
      exact buildDPStatesAux_getElem_zero spec cycleSteps (spec.K - 1) 0 _
    rw [hst0]
    unfold initDPStateRaw
    have htake1 : (word.take 1).sum = word.getD 0 0 := by
      have hlt : 0 < word.length := by omega
      rw [List.take_succ_eq_append_getElem hlt]
      simp [List.getD, List.getElem?_eq_getElem hlt]
    have hcap0 : capBefore capOpt 0 = false ∧ capSumBefore capOpt 0 = 0 := by
      cases capOpt with
      | none => exact ⟨rfl, rfl⟩
      | some p => rcases p with ⟨ci, ca⟩; simp [capBefore, capSumBefore]
    refine ⟨rfl, by rw [htake1, hcap0.2, add_zero], hE1Init.1.symm, hE1Init.2.symm,
      hcap0.1.symm, by simp [expectedEarCarryG], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.le_zero, exists_eq_left]
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.le_zero, exists_eq_left]; tauto
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.le_zero, exists_eq_left]; tauto
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.le_zero, exists_eq_left]
    · intro htr
      simp only [htr, Bool.true_and, Nat.le_zero, forall_eq]
      have hz0 : ((word.getD 0 0 == 0) && spec.isOrd.getD 0 false) = isOrdZeroAt spec word 0 := rfl
      rw [hz0]
      cases isOrdZeroAt spec word 0
      · refine ⟨by simp, by decide, by simp, by simp, by simp, by decide, by simp, by simp, by simp,
          by simp, ⟨fun h => Bool.noConfusion h, fun ⟨i, hi, _⟩ => by omega⟩⟩
      · refine ⟨by simp, by decide, by simp, by simp, by simp, by decide, by simp, by simp, by simp,
          by simp, ⟨fun h => Bool.noConfusion h, fun ⟨i, hi, _⟩ => by omega⟩⟩
    · intro wi hbit
      by_cases hte : spec.exclWords.isEmpty = true
      · simp [hte] at hbit
      · have htef : (!spec.exclWords.isEmpty) = true := by simp [Bool.eq_false_iff.mpr hte]
        simp only [htef, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at hbit
        obtain ⟨hwi, hp0, heq0⟩ := (matchBitsAt_testBit 0 (word.getD 0 0) spec.exclWords wi).mp hbit.2
        exact ⟨hwi, fun p hp => by have hpz : p = 0 := (by omega); subst hpz; exact ⟨hp0, heq0⟩⟩
  | succ t' ih =>
    intro ht
    have hPrev := ih (by omega)
    have hStepRec : states[t' + 1]'(by omega) =
        stepDPStateRaw spec t' (states[t']'(by omega)) (cycleSteps[t']'(by omega)) := by
      unfold states buildDPStates
      have h := buildDPStatesAux_getElem_succ spec cycleSteps (spec.K - 1) 0
        (initDPStateRaw spec (localOf 0) (word.getD 0 0) e1Tr.e1Prox0) t' (by omega)
      simp only [Nat.zero_add] at h
      have hget : cycleSteps.getD t' buildDPStatesAux.defaultEdge = cycleSteps[t']'(by omega) := by
        simp [List.getD, List.getElem?_eq_getElem (show t' < cycleSteps.length by omega)]
      rw [hget] at h
      exact h
    rw [hStepRec]
    obtain ⟨_, hF2, _, hF4, _, _, hF7, hF8, _, hF10, _⟩ := hStepField t' (by omega)
    have hmodNext : (t' + 1) % spec.K = t' + 1 := Nat.mod_eq_of_lt ht
    rw [hmodNext] at hF2 hF4
    set st := states[t']'(by omega)
    set tr := cycleSteps[t']'(by omega)
    obtain ⟨_, hpSum, _, _, hpCap, hpEar, hpHz, hpD5, hpNpz, hpG3, hpOrd, hpEx⟩ := hPrev
    obtain ⟨hE1U', hE1P'⟩ := hE1Chain t' ht
    have hcapUpd : (st.capUsed || tr.isCapStep) = capBefore capOpt (t' + 1) ∧
        capSumBefore capOpt t' + tr.capBAdd = capSumBefore capOpt (t' + 1) := by
      rw [hpCap]
      cases capOpt with
      | none =>
        simp only [capStepMatch] at hF10
        simp [capBefore, capSumBefore, hF10.1, hF10.2]
      | some p =>
        rcases p with ⟨ci, ca⟩
        simp only [capStepMatch] at hF10
        simp only [capBefore, capSumBefore, hF10.1, hF10.2]
        constructor
        · by_cases hlt : ci < t'
          · simp [hlt, show ci < t' + 1 by omega]
          · by_cases heq : t' = ci
            · simp [heq]
            · simp [hlt, heq, show ¬ ci < t' + 1 by omega]
        · by_cases hlt : ci < t'
          · simp [hlt, show t' ≠ ci by omega, show ci < t' + 1 by omega]
          · by_cases heq : t' = ci
            · simp [heq]
            · simp [hlt, heq, show ¬ ci < t' + 1 by omega]
    have htakeSucc : (word.take (t' + 2)).sum = (word.take (t' + 1)).sum + word.getD (t' + 1) 0 := by
      have hlt : t' + 1 < word.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.sum_append]
      simp [List.getD, List.getElem?_eq_getElem hlt]
    unfold stepDPStateRaw
    refine ⟨hF2, ?_, hF7.trans hE1U', hF8.trans hE1P', hcapUpd.1,
      by
        rw [hF4, hpEar]
        simp only [expectedEarCarryG, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel]
        cases spec.earFu.contains (t' + 1) <;> cases spec.earFu.contains t' <;> rfl,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hpSum, hF4, htakeSucc]; omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hF4, hpHz]
      constructor
      · rintro ⟨htr, ⟨_, i, hi, hw⟩ | hw⟩
        · exact ⟨htr, i, by omega, hw⟩
        · exact ⟨htr, t' + 1, le_rfl, hw⟩
      · rintro ⟨htr, i, hi, hw⟩
        by_cases heq : i = t' + 1
        · exact ⟨htr, Or.inr (heq ▸ hw)⟩
        · exact ⟨htr, Or.inl ⟨htr, i, by omega, hw⟩⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hF4, hpD5]
      constructor
      · rintro ⟨htr, ⟨_, i, hi, ho, hw⟩ | ⟨ho, hw⟩⟩
        · exact ⟨htr, i, by omega, ho, hw⟩
        · exact ⟨htr, t' + 1, le_rfl, ho, hw⟩
      · rintro ⟨htr, i, hi, ho, hw⟩
        by_cases heq : i = t' + 1
        · exact ⟨htr, Or.inr (heq ▸ ⟨ho, hw⟩)⟩
        · exact ⟨htr, Or.inl ⟨htr, i, by omega, ho, hw⟩⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hF4, hpNpz]
      constructor
      · rintro ⟨htr, ⟨_, i, hi, ho, hw⟩ | ⟨ho, hw⟩⟩
        · exact ⟨htr, i, by omega, ho, hw⟩
        · exact ⟨htr, t' + 1, le_rfl, ho, hw⟩
      · rintro ⟨htr, i, hi, ho, hw⟩
        by_cases heq : i = t' + 1
        · exact ⟨htr, Or.inr (heq ▸ ⟨ho, hw⟩)⟩
        · exact ⟨htr, Or.inl ⟨htr, i, by omega, ho, hw⟩⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hF4, hpG3]
      constructor
      · rintro ⟨htr, ⟨_, i, hi, hw⟩ | hw⟩
        · exact ⟨htr, i, by omega, hw⟩
        · exact ⟨htr, t' + 1, le_rfl, hw⟩
      · rintro ⟨htr, i, hi, hw⟩
        by_cases heq : i = t' + 1
        · exact ⟨htr, Or.inr (heq ▸ hw)⟩
        · exact ⟨htr, Or.inl ⟨htr, i, by omega, hw⟩⟩
    · intro htr
      obtain ⟨hAllP, hOrLe, hOr1, hOr2, hOr3, hLdLe, hLd1, hLd2, hLd3, h00P, h000P⟩ := hpOrd htr
      have hnotF : (!(spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome)) = false := by simp [htr]
      have hzNext : ((tr.gNext == 0) && spec.isOrd.getD (t' + 1) false) = isOrdZeroAt spec word (t' + 1) := by
        rw [hF4]; rfl
      simp only [hnotF, Bool.false_eq_true, ↓reduceIte, hzNext]
      cases hzN : isOrdZeroAt spec word (t' + 1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨fun h => False.elim h, fun h => by have := h (t' + 1) le_rfl; rw [hzN] at this; exact Bool.noConfusion this⟩,
          by omega,
          by simp, by simp, by simp,
          hLdLe, hLd1, ?_, ?_, ?_, ?_⟩
        · rw [hLd2]; constructor
          · rintro ⟨_, h0, h1⟩; exact ⟨by omega, h0, h1⟩
          · rintro ⟨_, h0, h1⟩
            cases t' with
            | zero => rw [hzN] at h1; exact Bool.noConfusion h1
            | succ _ => exact ⟨by omega, h0, h1⟩
        · rw [hLd3]; constructor
          · rintro ⟨_, h0, h1, h2⟩; exact ⟨by omega, h0, h1, h2⟩
          · rintro ⟨_, h0, h1, h2⟩
            match t' with
            | 0 => omega
            | 1 => rw [hzN] at h2; exact Bool.noConfusion h2
            | _ + 2 => exact ⟨by omega, h0, h1, h2⟩
        · rw [h00P]; constructor
          · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            by_cases heq : i = t'
            · rw [heq, hzN] at h2; exact Bool.noConfusion h2
            · exact ⟨i, by omega, h1, h2⟩
        · rw [h000P]; constructor
          · rintro ⟨i, hi, h1, h2, h3⟩; exact ⟨i, by omega, h1, h2, h3⟩
          · rintro ⟨i, hi, h1, h2, h3⟩
            by_cases heq : i + 2 = t' + 1
            · rw [heq, hzN] at h3; exact Bool.noConfusion h3
            · exact ⟨i, by omega, h1, h2, h3⟩
      | true =>
        simp only [↓reduceIte]
        refine ⟨?_, by omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hAllP]; constructor
          · intro h i hi
            by_cases heq : i = t' + 1
            · exact heq ▸ hzN
            · exact h i (by omega)
          · intro h i hi; exact h i (by omega)
        · constructor
          · intro h; exact ⟨by omega, hOr1.mp (by omega), trivial⟩
          · rintro ⟨_, hpt, _⟩; have := hOr1.mpr hpt; omega
        · constructor
          · intro h
            obtain ⟨_, hz1, hz2⟩ := hOr2.mp (by omega)
            exact ⟨by omega, by rw [show t' + 1 - 2 = t' - 1 by omega]; exact hz1, hz2, trivial⟩
          · rintro ⟨_, hz1, hz2, _⟩
            rw [show t' + 1 - 2 = t' - 1 by omega] at hz1
            have h2 := hOr2.mpr ⟨by omega, hz1, hz2⟩
            omega
        · split_ifs <;> omega
        · by_cases hall : st.allOrdZero = true
          · simp only [hall, ↓reduceIte]
            have hall' := hAllP.mp hall
            simp [hall' 0 (Nat.zero_le _)]
          · simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte]; exact hLd1
        · by_cases hall : st.allOrdZero = true
          · simp only [hall, ↓reduceIte]
            have hall' := hAllP.mp hall
            have h1 : 1 ≤ st.ordRun := hOr1.mpr (hall' t' le_rfl)
            have hge2 : 2 ≤ min (st.ordRun + 1) 3 := by omega
            simp only [hge2, true_iff]
            refine ⟨by omega, hall' 0 (Nat.zero_le _), ?_⟩
            cases t' with
            | zero => exact hzN
            | succ _ => exact hall' 1 (by omega)
          · simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte]
            rw [hLd2]
            constructor
            · rintro ⟨_, h0, h1⟩; exact ⟨by omega, h0, h1⟩
            · rintro ⟨_, h0, h1⟩
              cases t' with
              | zero =>
                exfalso; apply hall; exact hAllP.mpr (fun i hi => by have hiz : i = 0 := (by omega); subst hiz; exact h0)
              | succ _ => exact ⟨by omega, h0, h1⟩
        · by_cases hall : st.allOrdZero = true
          · simp only [hall, ↓reduceIte]
            have hall' := hAllP.mp hall
            constructor
            · intro hge3
              obtain ⟨_, _, _⟩ := hOr2.mp (by omega)
              refine ⟨by omega, hall' 0 (Nat.zero_le _), hall' 1 (by omega), ?_⟩
              by_cases h2t : 2 ≤ t'
              · exact hall' 2 h2t
              · have : t' + 1 = 2 := by omega
                rw [← this]; exact hzN
            · rintro ⟨ht2, _, _, _⟩
              have h2 : 2 ≤ st.ordRun := hOr2.mpr ⟨by omega, hall' (t' - 1) (by omega), hall' t' le_rfl⟩
              omega
          · simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte]
            rw [hLd3]
            constructor
            · rintro ⟨_, h0, h1, h2⟩; exact ⟨by omega, h0, h1, h2⟩
            · rintro ⟨ht2, h0, h1, h2⟩
              match t' with
              | 0 => omega
              | 1 =>
                exfalso; apply hall
                exact hAllP.mpr (fun i hi => by
                  have : i = 0 ∨ i = 1 := by omega
                  rcases this with rfl | rfl <;> assumption)
              | _ + 2 => exact ⟨by omega, h0, h1, h2⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq, h00P]
          constructor
          · rintro (⟨i, hi, h1, h2⟩ | hge2)
            · exact ⟨i, by omega, h1, h2⟩
            · exact ⟨t', by omega, hOr1.mp (by omega), hzN⟩
          · rintro ⟨i, hi, h1, h2⟩
            by_cases heq : i = t'
            · right; have := hOr1.mpr (heq ▸ h1); omega
            · left; exact ⟨i, by omega, h1, h2⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq, h000P]
          constructor
          · rintro (⟨i, hi, h1, h2, h3⟩ | hge3)
            · exact ⟨i, by omega, h1, h2, h3⟩
            · obtain ⟨_, hz1, hz2⟩ := hOr2.mp (by omega)
              exact ⟨t' - 1, by omega, hz1,
                by simpa [show t' - 1 + 1 = t' by omega] using hz2,
                by simpa [show t' - 1 + 2 = t' + 1 by omega] using hzN⟩
          · rintro ⟨i, hi, h1, h2, h3⟩
            by_cases heq : i + 2 = t' + 1
            · right
              have hiEq : i = t' - 1 := by omega
              have h2' : 2 ≤ st.ordRun := hOr2.mpr ⟨by omega, hiEq ▸ h1, by simpa [show i + 1 = t' by omega] using h2⟩
              omega
            · left; exact ⟨i, by omega, h1, h2, h3⟩
    · intro wi hbit
      by_cases hte : spec.exclWords.isEmpty = true
      · simp [hte] at hbit
      · have htef : (!spec.exclWords.isEmpty) = true := by simp [Bool.eq_false_iff.mpr hte]
        simp only [htef, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true, hF4] at hbit
        obtain ⟨hwi, hprev⟩ := hpEx wi hbit.1
        obtain ⟨_, hpn, heqn⟩ := (matchBitsAt_testBit (t' + 1) (word.getD (t' + 1) 0) spec.exclWords wi).mp hbit.2
        refine ⟨hwi, fun p hp => ?_⟩
        by_cases heq : p = t' + 1
        · subst heq; exact ⟨hpn, heqn⟩
        · exact hprev p (by omega)

private theorem dp_trace_ordOk
    (spec : DPFilterSpec) (hK3 : 3 ≤ spec.K) (word : List Nat) (st : DPState)
    (hReq00 : ∀ want, spec.reqNoOrd00 = some want →
      ((¬ ∃ i < spec.K, word.getD i 0 = 0 ∧ spec.isOrd.getD i false = true ∧
          word.getD ((i + 1) % spec.K) 0 = 0 ∧ spec.isOrd.getD ((i + 1) % spec.K) false = true) ↔
        want = true))
    (hReq000 : ∀ want, spec.reqNoOrd000 = some want →
      ((¬ ∃ i < spec.K, word.getD i 0 = 0 ∧ spec.isOrd.getD i false = true ∧
          word.getD ((i + 1) % spec.K) 0 = 0 ∧ spec.isOrd.getD ((i + 1) % spec.K) false = true ∧
          word.getD ((i + 2) % spec.K) 0 = 0 ∧ spec.isOrd.getD ((i + 2) % spec.K) false = true) ↔
        want = true))
    (hpOrd : (spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome) = true →
      (st.allOrdZero = true ↔ ∀ i ≤ spec.K - 1, isOrdZeroAt spec word i = true) ∧
      st.ordRun ≤ 3 ∧
      (1 ≤ st.ordRun ↔ isOrdZeroAt spec word (spec.K - 1) = true) ∧
      (2 ≤ st.ordRun ↔ 1 ≤ spec.K - 1 ∧ isOrdZeroAt spec word (spec.K - 1 - 1) = true ∧
        isOrdZeroAt spec word (spec.K - 1) = true) ∧
      (3 ≤ st.ordRun ↔ 2 ≤ spec.K - 1 ∧ isOrdZeroAt spec word (spec.K - 1 - 2) = true ∧
        isOrdZeroAt spec word (spec.K - 1 - 1) = true ∧ isOrdZeroAt spec word (spec.K - 1) = true) ∧
      st.leadOrdRun ≤ 3 ∧
      (1 ≤ st.leadOrdRun ↔ isOrdZeroAt spec word 0 = true) ∧
      (2 ≤ st.leadOrdRun ↔ 1 ≤ spec.K - 1 ∧ isOrdZeroAt spec word 0 = true ∧ isOrdZeroAt spec word 1 = true) ∧
      (3 ≤ st.leadOrdRun ↔ 2 ≤ spec.K - 1 ∧ isOrdZeroAt spec word 0 = true ∧
        isOrdZeroAt spec word 1 = true ∧ isOrdZeroAt spec word 2 = true) ∧
      (st.hasOrd00 = true ↔ ∃ i < spec.K - 1, isOrdZeroAt spec word i = true ∧ isOrdZeroAt spec word (i + 1) = true) ∧
      (st.hasOrd000 = true ↔ ∃ i, i + 2 ≤ spec.K - 1 ∧ isOrdZeroAt spec word i = true ∧
        isOrdZeroAt spec word (i + 1) = true ∧ isOrdZeroAt spec word (i + 2) = true)) :
    (let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
     if !trackOrd then true
     else
       let fh00 := if st.allOrdZero then decide (2 ≤ spec.K) else (st.hasOrd00 || decide (2 ≤ st.ordRun + st.leadOrdRun))
       let fh000 := if st.allOrdZero then decide (3 ≤ spec.K) else (st.hasOrd000 || decide (3 ≤ st.ordRun + st.leadOrdRun))
       (match spec.reqNoOrd00 with | none => true | some want => (!fh00) == want) &&
       (match spec.reqNoOrd000 with | none => true | some want => (!fh000) == want)) = true := by
  dsimp only
  have hWrap : (spec.K - 1 + 1) % spec.K = 0 := by
    rw [show spec.K - 1 + 1 = spec.K by omega, Nat.mod_self]
  by_cases htr : (spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome) = true
  · have hnotF : (!(spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome)) = false := by simp [htr]
    simp only [hnotF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    obtain ⟨hAllP, hOrLe, hOr1, hOr2, hOr3, hLdLe, hLd1, hLd2, hLd3, h00P, h000P⟩ := hpOrd htr
    have hfh00_iff :
        (if st.allOrdZero then decide (2 ≤ spec.K)
          else (st.hasOrd00 || decide (2 ≤ st.ordRun + st.leadOrdRun))) = true ↔
        ∃ i < spec.K, isOrdZeroAt spec word i = true ∧ isOrdZeroAt spec word ((i + 1) % spec.K) = true := by
      by_cases hall : st.allOrdZero = true
      · simp only [hall, ↓reduceIte, decide_eq_true_eq]
        have hall' := hAllP.mp hall
        exact ⟨fun _ => ⟨0, by omega, hall' 0 (by omega),
          by rw [Nat.mod_eq_of_lt (by omega)]; exact hall' 1 (by omega)⟩, fun _ => by omega⟩
      · have hallf := Bool.eq_false_iff.mpr hall
        simp only [hallf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, h00P]
        constructor
        · rintro (⟨i, hi, h1, h2⟩ | hsum)
          · exact ⟨i, by omega, h1, by rw [Nat.mod_eq_of_lt (by omega)]; exact h2⟩
          · have hcases : 2 ≤ st.ordRun ∨ 2 ≤ st.leadOrdRun ∨ (1 ≤ st.ordRun ∧ 1 ≤ st.leadOrdRun) := by omega
            rcases hcases with h1 | h2 | ⟨h1, h2⟩
            · obtain ⟨_, hz1, hz2⟩ := hOr2.mp h1
              refine ⟨spec.K - 2, by omega, by rw [show spec.K - 1 - 1 = spec.K - 2 by omega] at hz1; exact hz1, ?_⟩
              rw [show spec.K - 2 + 1 = spec.K - 1 by omega, Nat.mod_eq_of_lt (by omega)]; exact hz2
            · obtain ⟨_, hz0, hz1⟩ := hLd2.mp h2
              exact ⟨0, by omega, hz0, by rw [Nat.mod_eq_of_lt (by omega)]; exact hz1⟩
            · exact ⟨spec.K - 1, by omega, hOr1.mp h1, by rw [hWrap]; exact hLd1.mp h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          by_cases hlast : i = spec.K - 1
          · right; subst hlast; rw [hWrap] at h2
            have a := hOr1.mpr h1; have b := hLd1.mpr h2; omega
          · left; refine ⟨i, by omega, h1, ?_⟩
            rwa [Nat.mod_eq_of_lt (by omega)] at h2
    have hfh000_iff :
        (if st.allOrdZero then decide (3 ≤ spec.K)
          else (st.hasOrd000 || decide (3 ≤ st.ordRun + st.leadOrdRun))) = true ↔
        ∃ i < spec.K, isOrdZeroAt spec word i = true ∧ isOrdZeroAt spec word ((i + 1) % spec.K) = true ∧
          isOrdZeroAt spec word ((i + 2) % spec.K) = true := by
      by_cases hall : st.allOrdZero = true
      · simp only [hall, ↓reduceIte, decide_eq_true_eq]
        have hall' := hAllP.mp hall
        exact ⟨fun _ => ⟨0, by omega, hall' 0 (by omega),
          by rw [Nat.mod_eq_of_lt (by omega)]; exact hall' 1 (by omega),
          by rw [Nat.mod_eq_of_lt (by omega)]; exact hall' 2 (by omega)⟩, fun _ => hK3⟩
      · have hallf := Bool.eq_false_iff.mpr hall
        simp only [hallf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, h000P]
        constructor
        · rintro (⟨i, hi, h1, h2, h3⟩ | hsum)
          · exact ⟨i, by omega, h1, by rw [Nat.mod_eq_of_lt (by omega)]; exact h2,
              by rw [Nat.mod_eq_of_lt (by omega)]; exact h3⟩
          · have hcases : 3 ≤ st.ordRun ∨ 3 ≤ st.leadOrdRun ∨
                (2 ≤ st.ordRun ∧ 1 ≤ st.leadOrdRun) ∨ (1 ≤ st.ordRun ∧ 2 ≤ st.leadOrdRun) := by omega
            rcases hcases with h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain ⟨_, hz1, hz2, hz3⟩ := hOr3.mp h1
              refine ⟨spec.K - 3, by omega,
                by rw [show spec.K - 1 - 2 = spec.K - 3 by omega] at hz1; exact hz1, ?_, ?_⟩
              · rw [show spec.K - 3 + 1 = spec.K - 2 by omega, Nat.mod_eq_of_lt (by omega)]
                rw [show spec.K - 1 - 1 = spec.K - 2 by omega] at hz2; exact hz2
              · rw [show spec.K - 3 + 2 = spec.K - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                exact hz3
            · obtain ⟨_, hz0, hz1, hz2⟩ := hLd3.mp h2
              exact ⟨0, by omega, hz0, by rw [Nat.mod_eq_of_lt (by omega)]; exact hz1,
                by rw [Nat.mod_eq_of_lt (by omega)]; exact hz2⟩
            · obtain ⟨_, hz1, hz2⟩ := hOr2.mp h1
              refine ⟨spec.K - 2, by omega,
                by rw [show spec.K - 1 - 1 = spec.K - 2 by omega] at hz1; exact hz1, ?_, ?_⟩
              · rw [show spec.K - 2 + 1 = spec.K - 1 by omega, Nat.mod_eq_of_lt (by omega)]; exact hz2
              · rw [show spec.K - 2 + 2 = spec.K by omega, Nat.mod_self]; exact hLd1.mp h2
            · obtain ⟨_, hz0, hz1⟩ := hLd2.mp h2
              refine ⟨spec.K - 1, by omega, hOr1.mp h1, by rw [hWrap]; exact hz0, ?_⟩
              rw [show spec.K - 1 + 2 = 1 + spec.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              exact hz1
        · rintro ⟨i, hi, h1, h2, h3⟩
          by_cases hlast : i = spec.K - 1
          · right; subst hlast
            rw [hWrap] at h2
            rw [show spec.K - 1 + 2 = 1 + spec.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3
            have a := hOr1.mpr h1; have b := hLd2.mpr ⟨by omega, h2, h3⟩; omega
          · by_cases hlast2 : i = spec.K - 2
            · right; subst hlast2
              rw [show spec.K - 2 + 1 = spec.K - 1 by omega, Nat.mod_eq_of_lt (by omega)] at h2
              rw [show spec.K - 2 + 2 = spec.K by omega, Nat.mod_self] at h3
              have a := hOr2.mpr ⟨by omega, by rw [show spec.K - 1 - 1 = spec.K - 2 by omega]; exact h1, h2⟩
              have b := hLd1.mpr h3; omega
            · left
              refine ⟨i, by omega, h1, ?_, ?_⟩
              · rwa [Nat.mod_eq_of_lt (by omega)] at h2
              · rwa [Nat.mod_eq_of_lt (by omega)] at h3
    constructor
    · cases hreq : spec.reqNoOrd00 with
      | none => rfl
      | some want =>
        have hnot : (!(if st.allOrdZero then decide (2 ≤ spec.K) else (st.hasOrd00 || decide (2 ≤ st.ordRun + st.leadOrdRun)))) = true ↔
            ¬ ∃ i < spec.K, word.getD i 0 = 0 ∧ spec.isOrd.getD i false = true ∧
              word.getD ((i + 1) % spec.K) 0 = 0 ∧ spec.isOrd.getD ((i + 1) % spec.K) false = true := by
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hfh00_iff]
          constructor
          · intro h ⟨i, hi, h1, h2, h3, h4⟩
            exact h ⟨i, hi, (isOrdZeroAt_iff spec word i).mpr ⟨h1, h2⟩,
              (isOrdZeroAt_iff spec word ((i + 1) % spec.K)).mpr ⟨h3, h4⟩⟩
          · intro h ⟨i, hi, h1, h2⟩
            have a := (isOrdZeroAt_iff spec word i).mp h1
            have b := (isOrdZeroAt_iff spec word ((i + 1) % spec.K)).mp h2
            exact h ⟨i, hi, a.1, a.2, b.1, b.2⟩
        exact bool_beq_of_iff hnot (hReq00 want hreq)
    · cases hreq : spec.reqNoOrd000 with
      | none => rfl
      | some want =>
        have hnot : (!(if st.allOrdZero then decide (3 ≤ spec.K) else (st.hasOrd000 || decide (3 ≤ st.ordRun + st.leadOrdRun)))) = true ↔
            ¬ ∃ i < spec.K, word.getD i 0 = 0 ∧ spec.isOrd.getD i false = true ∧
              word.getD ((i + 1) % spec.K) 0 = 0 ∧ spec.isOrd.getD ((i + 1) % spec.K) false = true ∧
              word.getD ((i + 2) % spec.K) 0 = 0 ∧ spec.isOrd.getD ((i + 2) % spec.K) false = true := by
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hfh000_iff]
          constructor
          · intro h ⟨i, hi, h1, h2, h3, h4, h5, h6⟩
            exact h ⟨i, hi, (isOrdZeroAt_iff spec word i).mpr ⟨h1, h2⟩,
              (isOrdZeroAt_iff spec word ((i + 1) % spec.K)).mpr ⟨h3, h4⟩,
              (isOrdZeroAt_iff spec word ((i + 2) % spec.K)).mpr ⟨h5, h6⟩⟩
          · intro h ⟨i, hi, h1, h2, h3⟩
            have a := (isOrdZeroAt_iff spec word i).mp h1
            have b := (isOrdZeroAt_iff spec word ((i + 1) % spec.K)).mp h2
            have c := (isOrdZeroAt_iff spec word ((i + 2) % spec.K)).mp h3
            exact h ⟨i, hi, a.1, a.2, b.1, b.2, c.1, c.2⟩
        exact bool_beq_of_iff hnot (hReq000 want hreq)
  · simp [Bool.eq_false_iff.mpr htr]

private theorem dp_trace_accept_final
    (spec : DPFilterSpec) (hK3 : 3 ≤ spec.K)
    (word : List Nat) (capOpt : Option (Nat × Nat))
    (hFilt : WordMatchesDPFilter spec word capOpt)
    (localOf : Nat → Nat) (e1Tr : E1StepTrace)
    (hE1End : e1Tr.dstUsed (spec.K - 1) = spec.e1Flag ∧
      e1Tr.dstProx (spec.K - 1) = e1Tr.e1Prox0)
    (hE1ValidLast : validE1Transition spec.e1Flag spec.psiMode
      (e1Tr.srcUsed (spec.K - 1)) (e1Tr.srcProx (spec.K - 1))
      (e1Tr.dstUsed (spec.K - 1)) (e1Tr.dstProx (spec.K - 1))
      (e1Tr.isCut (spec.K - 1)) = true)
    (st : DPState) (tr : DPTransEdge)
    (hpLoc : st.localState = localOf (spec.K - 1))
    (hpSum : st.bSum = (word.take (spec.K - 1 + 1)).sum + capSumBefore capOpt (spec.K - 1))
    (hpE1U : st.e1Used = e1Tr.srcUsed (spec.K - 1))
    (hpE1P : st.e1Prox = e1Tr.srcProx (spec.K - 1))
    (hpCap : st.capUsed = capBefore capOpt (spec.K - 1))
    (hpEar : st.earCarryG = expectedEarCarryG spec word (spec.K - 1))
    (hpHz : st.hasZero = true ↔ spec.reqHasZero.isSome = true ∧ ∃ i ≤ spec.K - 1, word.getD i 0 = 0)
    (hpD5 : st.hasDegS5 = true ↔ spec.reqDegS5.isSome = true ∧
      ∃ i ≤ spec.K - 1, spec.isOrd.getD i false = true ∧ word.getD i 0 = 1)
    (hpNpz : st.hasNonportZ = true ↔ spec.reqNonportZ.isSome = true ∧
      ∃ i ≤ spec.K - 1, spec.isOrd.getD i false = true ∧ word.getD i 0 = 0)
    (hpG3 : st.hasGGe3 = true ↔ spec.reqMaxG2.isSome = true ∧ ∃ i ≤ spec.K - 1, 3 ≤ word.getD i 0)
    (hpOrd : (spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome) = true →
      (st.allOrdZero = true ↔ ∀ i ≤ spec.K - 1, isOrdZeroAt spec word i = true) ∧
      st.ordRun ≤ 3 ∧
      (1 ≤ st.ordRun ↔ isOrdZeroAt spec word (spec.K - 1) = true) ∧
      (2 ≤ st.ordRun ↔ 1 ≤ spec.K - 1 ∧ isOrdZeroAt spec word (spec.K - 1 - 1) = true ∧
        isOrdZeroAt spec word (spec.K - 1) = true) ∧
      (3 ≤ st.ordRun ↔ 2 ≤ spec.K - 1 ∧ isOrdZeroAt spec word (spec.K - 1 - 2) = true ∧
        isOrdZeroAt spec word (spec.K - 1 - 1) = true ∧ isOrdZeroAt spec word (spec.K - 1) = true) ∧
      st.leadOrdRun ≤ 3 ∧
      (1 ≤ st.leadOrdRun ↔ isOrdZeroAt spec word 0 = true) ∧
      (2 ≤ st.leadOrdRun ↔ 1 ≤ spec.K - 1 ∧ isOrdZeroAt spec word 0 = true ∧ isOrdZeroAt spec word 1 = true) ∧
      (3 ≤ st.leadOrdRun ↔ 2 ≤ spec.K - 1 ∧ isOrdZeroAt spec word 0 = true ∧
        isOrdZeroAt spec word 1 = true ∧ isOrdZeroAt spec word 2 = true) ∧
      (st.hasOrd00 = true ↔ ∃ i < spec.K - 1, isOrdZeroAt spec word i = true ∧ isOrdZeroAt spec word (i + 1) = true) ∧
      (st.hasOrd000 = true ↔ ∃ i, i + 2 ≤ spec.K - 1 ∧ isOrdZeroAt spec word i = true ∧
        isOrdZeroAt spec word (i + 1) = true ∧ isOrdZeroAt spec word (i + 2) = true))
    (hpEx : ∀ wi, st.exclMask.testBit wi = true →
      ∃ h : wi < spec.exclWords.length,
        ∀ p ≤ spec.K - 1, p < spec.exclWords[wi].length ∧
          spec.exclWords[wi].getD p (word.getD p 0 + 1) = word.getD p 0)
    (hF1 : tr.srcLocal = localOf (spec.K - 1))
    (hF2 : tr.dstLocal = localOf ((spec.K - 1 + 1) % spec.K))
    (hF4 : tr.gNext = word.getD ((spec.K - 1 + 1) % spec.K) 0)
    (hF5 : tr.srcE1Used = e1Tr.srcUsed (spec.K - 1))
    (hF6 : tr.srcE1Prox = e1Tr.srcProx (spec.K - 1))
    (hF7 : tr.dstE1Used = e1Tr.dstUsed (spec.K - 1))
    (hF8 : tr.dstE1Prox = e1Tr.dstProx (spec.K - 1))
    (hF9 : tr.isCutStep = e1Tr.isCut (spec.K - 1))
    (hF10 : capStepMatch capOpt (spec.K - 1) tr)
    (hF11 : spec.earFm.contains (spec.K - 1) = true →
      tr.earCarryG = expectedEarCarryG spec word (spec.K - 1)) :
    acceptFinalDPState spec (localOf 0) (word.getD 0 0) e1Tr.e1Prox0 st tr = true := by
  have hLastLt : spec.K - 1 < spec.K := by omega
  have hWrap : (spec.K - 1 + 1) % spec.K = 0 := by
    rw [show spec.K - 1 + 1 = spec.K by omega, Nat.mod_self]
  rw [hWrap] at hF2 hF4
  have he1ok : validE1Step spec.e1Flag spec.psiMode tr = true := by
    rw [validE1Step_eq_validE1Transition, hF5, hF6, hF7, hF8, hF9]
    exact hE1ValidLast
  have htakeAll : (word.take (spec.K - 1 + 1)).sum = word.sum := by
    rw [show spec.K - 1 + 1 = word.length by rw [hFilt.hLen]; omega, List.take_length]
  have hCapFinal :
      (!tr.isCapStep || (spec.c2Flag && !st.capUsed)) = true ∧
      (tr.isCapStep || tr.capBAdd == 0) = true ∧
      (!tr.isCapStep || decide (tr.capBAdd ≤ 2 * spec.gMaxTip)) = true ∧
      (st.capUsed || tr.isCapStep) = spec.c2Flag ∧
      st.bSum + tr.capBAdd = spec.B0 := by
    have hcs := hFilt.hCapAndSum
    cases capOpt with
    | none =>
      simp only [capStepMatch] at hF10
      rw [hpCap, hpSum, htakeAll]
      simp [capBefore, capSumBefore, hF10.1, hF10.2, hcs.1, hcs.2]
    | some p =>
      rcases p with ⟨ci, ca⟩
      simp only [capStepMatch] at hF10
      rw [hpCap, hpSum, htakeAll]
      simp only [capBefore, capSumBefore, hF10.1, hF10.2, hcs.1]
      by_cases hlt : ci < spec.K - 1
      · simp [hlt, show spec.K - 1 ≠ ci by omega, hcs.2.2.2]
      · have heq : spec.K - 1 = ci := by omega
        simp [heq, hcs.2.2.1, hcs.2.2.2]
  have hExclZero : (spec.exclWords.isEmpty || st.exclMask == 0) = true := by
    by_cases he : spec.exclWords.isEmpty = true
    · simp [he]
    · simp only [Bool.or_eq_true, beq_iff_eq]
      right
      apply Nat.eq_of_testBit_eq
      intro wi
      rw [Nat.zero_testBit]
      by_contra hne
      have ht := Bool.eq_true_of_not_eq_false hne
      obtain ⟨hwi, hall⟩ := hpEx wi ht
      apply hFilt.hExcl (spec.exclWords[wi]'hwi) (List.getElem_mem hwi)
      have hlenGe : spec.K ≤ (spec.exclWords[wi]'hwi).length := by
        have h1 := (hall (spec.K - 1) le_rfl).1; omega
      refine ⟨hlenGe, List.ext_getElem (by rw [List.length_take, hFilt.hLen]; omega) fun p hp1 hp2 => ?_⟩
      have hpK : p < spec.K := by rw [hFilt.hLen] at hp2; exact hp2
      have hpLe : p ≤ spec.K - 1 := Nat.le_sub_one_of_lt hpK
      obtain ⟨hpl, hpeq⟩ := hall p hpLe
      have h1 : ((spec.exclWords[wi]'hwi).take spec.K)[p]'hp1 =
          (spec.exclWords[wi]'hwi).getD p (word.getD p 0 + 1) := by
        simp [List.getD, List.getElem?_eq_getElem hpl]
      have h2 : word[p]'hp2 = word.getD p 0 := by
        simp [List.getD, List.getElem?_eq_getElem hp2]
      rw [h1, h2]
      exact hpeq
  have hHzOk : (match spec.reqHasZero with | none => true | some want => st.hasZero == want) = true := by
    cases hreq : spec.reqHasZero with
    | none => rfl
    | some want =>
      have hst : st.hasZero = true ↔ ∃ i < spec.K, word.getD i 0 = 0 := by
        rw [hpHz, hreq]; simp only [Option.isSome_some, true_and]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_of_le_of_lt hi hLastLt, h⟩,
               fun ⟨i, hi, h⟩ => ⟨i, Nat.le_sub_one_of_lt hi, h⟩⟩
      exact bool_beq_of_iff hst (hFilt.hReqHasZero want hreq)
  have hD5Ok : (match spec.reqDegS5 with | none => true | some want => st.hasDegS5 == want) = true := by
    cases hreq : spec.reqDegS5 with
    | none => rfl
    | some want =>
      have hst : st.hasDegS5 = true ↔
          ∃ i < spec.K, spec.isOrd.getD i false = true ∧ word.getD i 0 = 1 := by
        rw [hpD5, hreq]; simp only [Option.isSome_some, true_and]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_of_le_of_lt hi hLastLt, h⟩,
               fun ⟨i, hi, h⟩ => ⟨i, Nat.le_sub_one_of_lt hi, h⟩⟩
      exact bool_beq_of_iff hst (hFilt.hReqDegS5 want hreq)
  have hNpzOk : (match spec.reqNonportZ with | none => true | some want => st.hasNonportZ == want) = true := by
    cases hreq : spec.reqNonportZ with
    | none => rfl
    | some want =>
      have hst : st.hasNonportZ = true ↔
          ∃ i < spec.K, spec.isOrd.getD i false = true ∧ word.getD i 0 = 0 := by
        rw [hpNpz, hreq]; simp only [Option.isSome_some, true_and]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_of_le_of_lt hi hLastLt, h⟩,
               fun ⟨i, hi, h⟩ => ⟨i, Nat.le_sub_one_of_lt hi, h⟩⟩
      exact bool_beq_of_iff hst (hFilt.hReqNonportZ want hreq)
  have hG2Ok : (match spec.reqMaxG2 with | none => true | some want => (!st.hasGGe3) == want) = true := by
    cases hreq : spec.reqMaxG2 with
    | none => rfl
    | some want =>
      have hst : (!st.hasGGe3) = true ↔ ∀ i < spec.K, word.getD i 0 ≤ 2 := by
        rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hpG3, hreq]
        simp only [Option.isSome_some, true_and, not_exists, not_and, not_le]
        exact ⟨fun h i hi => Nat.le_of_lt_succ (h i (Nat.le_sub_one_of_lt hi)),
               fun h i hi => Nat.lt_succ_of_le (h i (Nat.lt_of_le_of_lt hi hLastLt))⟩
      exact bool_beq_of_iff hst (hFilt.hReqMaxG2 want hreq)
  have hOrdOk := dp_trace_ordOk spec hK3 word st hFilt.hReqNoOrd00 hFilt.hReqNoOrd000 hpOrd
  have hDec00 :
      decide (if st.allOrdZero = true then 2 ≤ spec.K
        else (st.hasOrd00 || decide (2 ≤ st.ordRun + st.leadOrdRun)) = true) =
      (if st.allOrdZero then decide (2 ≤ spec.K)
        else (st.hasOrd00 || decide (2 ≤ st.ordRun + st.leadOrdRun))) := by
    cases st.allOrdZero <;> simp
  have hDec000 :
      decide (if st.allOrdZero = true then 3 ≤ spec.K
        else (st.hasOrd000 || decide (3 ≤ st.ordRun + st.leadOrdRun)) = true) =
      (if st.allOrdZero then decide (3 ≤ spec.K)
        else (st.hasOrd000 || decide (3 ≤ st.ordRun + st.leadOrdRun))) := by
    cases st.allOrdZero <;> simp
  have hEarLast : (!spec.earFm.contains (spec.K - 1) || tr.earCarryG == st.earCarryG) = true := by
    by_cases hfm : spec.earFm.contains (spec.K - 1) = true
    · simp [hpEar, hF11 hfm]
    · simp only [Bool.eq_false_iff.mpr hfm, Bool.not_false, Bool.true_or]
  unfold acceptFinalDPState
  simp only [Bool.and_eq_true, beq_iff_eq, hDec00, hDec000]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpLoc.trans hF1.symm, hF2⟩, hF4⟩, hpE1U.trans hF5.symm⟩,
    hpE1P.trans hF6.symm⟩, he1ok⟩, hF7.trans hE1End.1⟩, hF8.trans hE1End.2⟩,
    hCapFinal.1⟩, hCapFinal.2.1⟩, hCapFinal.2.2.1⟩, hCapFinal.2.2.2.1⟩,
    hEarLast⟩, hCapFinal.2.2.2.2⟩, hExclZero⟩, hHzOk⟩, hD5Ok⟩, hNpzOk⟩, hG2Ok⟩, hOrdOk⟩

/-- **Master Deterministic `DPState` Execution Theorem**:
given ANY `spec: DPFilterSpec` (`3 ≤ spec.K`), a word `word` satisfying
`WordMatchesDPFilter spec word capOpt`, any local-state sequence `localOf`,
a valid `E1StepTrace` `e1Tr`, and a length-`K` edge list `cycleSteps` whose fields
match `(localOf, word, e1Tr, capOpt, earCarryG)`, the explicitly constructed state list
`states:= buildDPStates spec (localOf 0) (word.getD 0 0) e1Tr.e1Prox0 cycleSteps`
satisfies `hInit`, `hAdvance`, and `hAccept` of `FixedSkeletonDPRealization`. -/
theorem dp_trace_accepts_of_filter
    (spec : DPFilterSpec) (hK3 : 3 ≤ spec.K)
    (word : List Nat) (capOpt : Option (Nat × Nat))
    (hFilt : WordMatchesDPFilter spec word capOpt)
    (localOf : Nat → Nat) (e1Tr : E1StepTrace)
    (hE1Init : e1Tr.srcUsed 0 = false ∧ e1Tr.srcProx 0 = e1Tr.e1Prox0)
    (hE1Chain : ∀ t, t + 1 < spec.K →
      e1Tr.dstUsed t = e1Tr.srcUsed (t + 1) ∧ e1Tr.dstProx t = e1Tr.srcProx (t + 1))
    (hE1End : e1Tr.dstUsed (spec.K - 1) = spec.e1Flag ∧
      e1Tr.dstProx (spec.K - 1) = e1Tr.e1Prox0)
    (hE1Valid : ∀ t < spec.K,
      validE1Transition spec.e1Flag spec.psiMode
        (e1Tr.srcUsed t) (e1Tr.srcProx t) (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t) = true)
    (cycleSteps : List DPTransEdge) (hLen : cycleSteps.length = spec.K)
    (hStepField : ∀ (t : Nat) (ht : t < spec.K),
      let tr := cycleSteps[t]'(by omega)
      tr.srcLocal = localOf t ∧
      tr.dstLocal = localOf ((t + 1) % spec.K) ∧
      tr.gCur = word.getD t 0 ∧
      tr.gNext = word.getD ((t + 1) % spec.K) 0 ∧
      tr.srcE1Used = e1Tr.srcUsed t ∧
      tr.srcE1Prox = e1Tr.srcProx t ∧
      tr.dstE1Used = e1Tr.dstUsed t ∧
      tr.dstE1Prox = e1Tr.dstProx t ∧
      tr.isCutStep = e1Tr.isCut t ∧
      capStepMatch capOpt t tr ∧
      (spec.earFm.contains t = true →
        tr.earCarryG = expectedEarCarryG spec word t)) :
    let s0Local := localOf 0
    let g0 := word.getD 0 0
    let states := buildDPStates spec s0Local g0 e1Tr.e1Prox0 cycleSteps
    states.length = spec.K ∧
    initDPState spec s0Local g0 e1Tr.e1Prox0 = some (states[0]'(by rw [buildDPStates_length spec (by omega)]; omega)) ∧
    (∀ (t : Nat) (ht : t + 1 < spec.K),
      advanceDPState spec t
        (states[t]'(by rw [buildDPStates_length spec (by omega)]; omega))
        (cycleSteps[t]'(by omega)) =
        some (states[t + 1]'(by rw [buildDPStates_length spec (by omega)]; omega))) ∧
    acceptFinalDPState spec s0Local g0 e1Tr.e1Prox0
      (states[spec.K - 1]'(by rw [buildDPStates_length spec (by omega)]; omega))
      (cycleSteps[spec.K - 1]'(by omega)) = true := by
  intro s0Local g0 states
  have hKPos : 0 < spec.K := by omega
  have hStLen : states.length = spec.K := buildDPStates_length spec hKPos s0Local g0 e1Tr.e1Prox0 cycleSteps
  have hInv := buildDPStates_inv spec hKPos word hFilt.hLen capOpt localOf e1Tr
    hE1Init hE1Chain cycleSteps hLen hStepField
  have hPosSpec (i : Nat) (hi : i < spec.K) :
      spec.gLo ≤ word.getD i 0 ∧ word.getD i 0 ≤ spec.gHi ∧
      spec.posLo.getD i spec.gLo ≤ word.getD i 0 ∧ word.getD i 0 ≤ spec.posHi.getD i spec.gHi ∧
      ¬ (word.getD i 0 = 0 ∧ spec.reqNonportZ = some false ∧ spec.isOrd.getD i false = true) := by
    have hp := hFilt.hPos i hi
    unfold k301PosAllowed at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hp
    refine ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, ?_⟩
    rintro ⟨h1, h2, h3⟩
    rcases hp.2 with (h | h) | h
    · exact h h1
    · exact h h2
    · rw [h3] at h; exact Bool.noConfusion h
  refine ⟨hStLen, ?_, ?_, ?_⟩
  · -- 1. `hInit`
    have hst0 : states[0]'(by omega) = initDPStateRaw spec s0Local g0 e1Tr.e1Prox0 := by
      unfold states buildDPStates
      exact buildDPStatesAux_getElem_zero spec cycleSteps (spec.K - 1) 0 _
    rw [hst0]
    obtain ⟨_, _, hlo0, hhi0, hnpz0⟩ := hPosSpec 0 hKPos
    have hg0LeB0 : g0 ≤ spec.B0 := by
      have h0lt : 0 < word.length := by rw [hFilt.hLen]; omega
      have hleSum : g0 ≤ word.sum := by
        cases hw : word with
        | nil => rw [hw] at h0lt; cases h0lt
        | cons a rest => simp [g0, hw]
      have hcs := hFilt.hCapAndSum
      cases capOpt with
      | none => omega
      | some p => rcases p with ⟨_, _⟩; omega
    have hb1 : (decide (g0 < spec.posLo.getD 0 spec.gLo) ||
        decide (spec.posHi.getD 0 spec.gHi < g0) || decide (spec.B0 < g0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨⟨hlo0, hhi0⟩, hg0LeB0⟩
    have hb2 : ((g0 == 0) && (spec.reqNonportZ == some false) && spec.isOrd.getD 0 false) = false := by
      by_contra hc
      have ht := Bool.eq_true_of_not_eq_false hc
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      exact hnpz0 ⟨ht.1.1, ht.1.2, ht.2⟩
    unfold initDPState initDPStateRaw
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
  · -- 2. `hAdvance`
    intro t ht
    have hStepRec : states[t + 1]'(by omega) =
        stepDPStateRaw spec t (states[t]'(by omega)) (cycleSteps[t]'(by omega)) := by
      unfold states buildDPStates
      have h := buildDPStatesAux_getElem_succ spec cycleSteps (spec.K - 1) 0
        (initDPStateRaw spec s0Local g0 e1Tr.e1Prox0) t (by omega)
      simp only [Nat.zero_add] at h
      have hget : cycleSteps.getD t buildDPStatesAux.defaultEdge = cycleSteps[t]'(by omega) := by
        simp [List.getD, List.getElem?_eq_getElem (show t < cycleSteps.length by omega)]
      rw [hget] at h
      exact h
    rw [hStepRec]
    obtain ⟨hpLoc, hpSum, hpE1U, hpE1P, hpCap, hpEar, _, _, _, _, hpOrd, _⟩ := hInv t (by omega)
    obtain ⟨hF1, _, _, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11⟩ := hStepField t (by omega)
    have hmodNext : (t + 1) % spec.K = t + 1 := Nat.mod_eq_of_lt ht
    rw [hmodNext] at hF4
    set st := states[t]'(by omega)
    set tr := cycleSteps[t]'(by omega)
    have hmatch : (st.localState != tr.srcLocal || st.e1Used != tr.srcE1Used ||
        st.e1Prox != tr.srcE1Prox) = false := by
      simp [hpLoc, hpE1U, hpE1P, hF1, hF5, hF6]
    have he1ok : validE1Step spec.e1Flag spec.psiMode tr = true := by
      rw [validE1Step_eq_validE1Transition, hF5, hF6, hF7, hF8, hF9]
      exact hE1Valid t (by omega)
    have hcapGuards :
        (tr.isCapStep && (!spec.c2Flag || st.capUsed)) = false ∧
        (!tr.isCapStep && tr.capBAdd != 0) = false ∧
        (tr.isCapStep && decide (2 * spec.gMaxTip < tr.capBAdd)) = false := by
      have hcs := hFilt.hCapAndSum
      cases capOpt with
      | none =>
        simp only [capStepMatch] at hF10
        simp [hF10.1, hF10.2]
      | some p =>
        rcases p with ⟨ci, ca⟩
        simp only [capStepMatch] at hF10
        rw [hpCap]
        simp only [capBefore, hF10.1, hF10.2, hcs.1]
        by_cases heq : t = ci
        · subst heq
          simp only [↓reduceIte, decide_true, Bool.true_and, Bool.not_true, Bool.false_or,
            Bool.false_and, decide_eq_false_iff_not, not_lt, true_and]
          exact ⟨by omega, hcs.2.2.1⟩
        · simp [heq]
    have hearGuard : (spec.earFm.contains t && tr.earCarryG != st.earCarryG) = false := by
      by_cases hfm : spec.earFm.contains t = true
      · simp [hpEar, hF11 hfm]
      · simp only [Bool.eq_false_iff.mpr hfm, Bool.false_and]
    obtain ⟨_, _, hloN, hhiN, hnpzN⟩ := hPosSpec (t + 1) ht
    have hposGuard : (decide (tr.gNext < spec.posLo.getD (t + 1) spec.gLo) ||
        decide (spec.posHi.getD (t + 1) spec.gHi < tr.gNext)) = false := by
      rw [hF4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      exact ⟨hloN, hhiN⟩
    have hnpzGuard : ((tr.gNext == 0) && (spec.reqNonportZ == some false) &&
        spec.isOrd.getD (t + 1) false) = false := by
      rw [hF4]
      by_contra hc
      have ht' := Bool.eq_true_of_not_eq_false hc
      simp only [Bool.and_eq_true, beq_iff_eq] at ht'
      exact hnpzN ⟨ht'.1.1, ht'.1.2, ht'.2⟩
    have hSumGuard :
        let nCap := st.capUsed || tr.isCapStep
        let nbs := st.bSum + tr.gNext + tr.capBAdd
        let rem := spec.K - 2 - t
        let capRem := if spec.c2Flag && !nCap then 2 * spec.gMaxTip else 0
        (decide (spec.B0 < nbs + rem * spec.gLo) ||
         decide (nbs + rem * spec.gHi + capRem < spec.B0)) = false := by
      dsimp only
      have htakeSucc : (word.take (t + 2)).sum = (word.take (t + 1)).sum + word.getD (t + 1) 0 := by
        have hlt : t + 1 < word.length := by rw [hFilt.hLen]; omega
        rw [List.take_succ_eq_append_getElem hlt, List.sum_append]
        simp [List.getD, List.getElem?_eq_getElem hlt]
      have hsplitW : (word.take (t + 2)).sum + (word.drop (t + 2)).sum = word.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hdropB := suffix_sum_bounds (lo := spec.gLo) (hi := spec.gHi)
        (fun i hi => ⟨(hPosSpec i (by rw [← hFilt.hLen]; exact hi)).1,
                      (hPosSpec i (by rw [← hFilt.hLen]; exact hi)).2.1⟩)
        (t + 2) (by rw [hFilt.hLen]; omega)
      rw [hFilt.hLen] at hdropB
      have hRemEq : spec.K - (t + 2) = spec.K - 2 - t := by omega
      rw [hRemEq] at hdropB
      have hcs := hFilt.hCapAndSum
      have hcapRel :
          capSumBefore capOpt t + tr.capBAdd ≤ capTarget capOpt ∧
          capTarget capOpt - (capSumBefore capOpt t + tr.capBAdd) ≤
            (if spec.c2Flag && !(st.capUsed || tr.isCapStep) then 2 * spec.gMaxTip else 0) ∧
          spec.B0 = word.sum + capTarget capOpt := by
        cases capOpt with
        | none =>
          simp only [capStepMatch] at hF10
          simp only [capSumBefore, capTarget, hF10.2]
          exact ⟨Nat.zero_le _, Nat.zero_le _, by omega⟩
        | some p =>
          rcases p with ⟨ci, ca⟩
          simp only [capStepMatch] at hF10
          rw [hpCap]
          simp only [capBefore, capSumBefore, capTarget, hF10.1, hF10.2, hcs.1]
          by_cases hlt : ci < t
          · simp [hlt, show t ≠ ci by omega, hcs.2.2.2]
          · by_cases heq : t = ci
            · simp [heq, hcs.2.2.2]
            · simp only [hlt, heq, ↓reduceIte, decide_false, Bool.or_self, Bool.not_false,
                Bool.and_self, add_zero, Nat.sub_zero]
              exact ⟨Nat.zero_le _, hcs.2.2.1, hcs.2.2.2.symm⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      rw [hpSum, hF4]
      omega
    unfold advanceDPState stepDPStateRaw
    dsimp only
    simp only [hmatch, he1ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hcapGuards.1, hcapGuards.2.1, hcapGuards.2.2, hearGuard, hposGuard, hnpzGuard, hSumGuard]
    by_cases htr : (spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome) = true
    · simp only [htr, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
      by_cases hzn : ((tr.gNext == 0) && spec.isOrd.getD (t + 1) false) = true
      · simp only [hzn, ↓reduceIte]
        have hg00 : ((spec.reqNoOrd00 == some true) && decide (2 ≤ min (st.ordRun + 1) 3)) = false := by
          by_contra hc
          have ht' := Bool.eq_true_of_not_eq_false hc
          obtain ⟨hreq, hnor⟩ := Bool.and_eq_true _ _ |>.mp ht'
          rw [beq_iff_eq] at hreq; rw [decide_eq_true_eq] at hnor
          have h1 : 1 ≤ st.ordRun := by omega
          have hz1 := (isOrdZeroAt_iff spec word t).mp ((hpOrd htr).2.2.1.mp h1)
          have hz2 : word.getD (t + 1) 0 = 0 ∧ spec.isOrd.getD (t + 1) false = true := by
            rw [hF4] at hzn; exact (isOrdZeroAt_iff spec word (t + 1)).mp hzn
          have hno := (hFilt.hReqNoOrd00 true hreq).mpr rfl
          exact hno ⟨t, by omega, hz1.1, hz1.2, by rw [hmodNext]; exact hz2.1, by rw [hmodNext]; exact hz2.2⟩
        have hg000 : ((spec.reqNoOrd000 == some true) && decide (3 ≤ min (st.ordRun + 1) 3)) = false := by
          by_contra hc
          have ht' := Bool.eq_true_of_not_eq_false hc
          obtain ⟨hreq, hnor⟩ := Bool.and_eq_true _ _ |>.mp ht'
          rw [beq_iff_eq] at hreq; rw [decide_eq_true_eq] at hnor
          have h2 : 2 ≤ st.ordRun := by omega
          obtain ⟨_, hzp, hzt⟩ := (hpOrd htr).2.2.2.1.mp h2
          have hz0 := (isOrdZeroAt_iff spec word (t - 1)).mp hzp
          have hz1 := (isOrdZeroAt_iff spec word t).mp hzt
          have hz2 : word.getD (t + 1) 0 = 0 ∧ spec.isOrd.getD (t + 1) false = true := by
            rw [hF4] at hzn; exact (isOrdZeroAt_iff spec word (t + 1)).mp hzn
          have hno := (hFilt.hReqNoOrd000 true hreq).mpr rfl
          have hm1 : (t - 1 + 1) % spec.K = t := by
            rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (t - 1 + 2) % spec.K = t + 1 := by
            rw [show t - 1 + 2 = t + 1 by omega, Nat.mod_eq_of_lt ht]
          exact hno ⟨t - 1, by omega, hz0.1, hz0.2,
            by rw [hm1]; exact hz1.1, by rw [hm1]; exact hz1.2,
            by rw [hm2]; exact hz2.1, by rw [hm2]; exact hz2.2⟩
        simp only [hg00, hg000, Bool.false_eq_true, ↓reduceIte]
      · have hznf := Bool.eq_false_iff.mpr hzn
        simp only [hznf, Bool.false_eq_true, ↓reduceIte]
        have h20 : decide (2 ≤ 0) = false := rfl
        have h30 : decide (3 ≤ 0) = false := rfl
        simp only [h20, h30, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · have htrf := Bool.eq_false_iff.mpr htr
      simp only [htrf, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · -- 3. `hAccept`
    have hLastLt : spec.K - 1 < spec.K := by omega
    obtain ⟨hpLoc, hpSum, hpE1U, hpE1P, hpCap, hpEar, hpHz, hpD5, hpNpz, hpG3, hpOrd, hpEx⟩ :=
      hInv (spec.K - 1) hLastLt
    obtain ⟨hF1, hF2, _, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11⟩ := hStepField (spec.K - 1) hLastLt
    exact dp_trace_accept_final spec hK3 word capOpt hFilt localOf e1Tr hE1End
      (hE1Valid (spec.K - 1) hLastLt)
      (states[spec.K - 1]'(by omega)) (cycleSteps[spec.K - 1]'(by omega))
      hpLoc hpSum hpE1U hpE1P hpCap hpEar hpHz hpD5 hpNpz hpG3 hpOrd hpEx
      hF1 hF2 hF4 hF5 hF6 hF7 hF8 hF9 hF10 hF11

/-! #### `K301TransitionComplete` Predicate & Cycle-Witness Construction from `CoreBlockCover D` -/

/-- Exact completeness predicate for a `FixedSkeletonDPCert` under the 6-move ring DP:
`cert.startStates` contains every filter-legal starting local state `(localCode s0, s0.1)`,
and `cert.stepEdges[t]` contains every filter-legal 6-move ordinary transition (and
every 3-step cap transition when `c2Flag = true`) with exact slot terms `termSpec`. -/
structure K301TransitionComplete (cert : FixedSkeletonDPCert)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec) : Prop where
  start_complete :
    ∀ s0 : K301LocalState,
      k301ValidState cert.filter.gHi s0 = true →
      k301PosAllowed cert.filter 0 s0.1 = true →
      (localCode s0, s0.1) ∈ cert.startStates.toList
  ord_step_complete :
    ∀ (t : Nat) (_ht : t < cert.K) (sc sn : K301LocalState)
      (u0 : Bool) (p0 : Nat) (u1 : Bool) (p1 : Nat) (isCut : Bool) (carryG : Nat),
      k301ValidState cert.filter.gHi sc = true →
      k301ValidState cert.filter.gHi sn = true →
      k301ValidStep sc sn = true →
      k301PosAllowed cert.filter t sc.1 = true →
      k301PosAllowed cert.filter ((t + 1) % cert.K) sn.1 = true →
      validE1Transition cert.filter.e1Flag cert.filter.psiMode u0 p0 u1 p1 isCut = true →
      (cert.filter.earFm.contains t = true → carryG ≤ cert.filter.gHi) →
      let cg := if cert.filter.earFm.contains t then carryG else 0
      { srcLocal := localCode sc
        dstLocal := localCode sn
        gCur := sc.1
        gNext := sn.1
        srcE1Used := u0
        srcE1Prox := p0
        dstE1Used := u1
        dstE1Prox := p1
        isCutStep := isCut
        isCapStep := false
        capBAdd := 0
        earCarryG := cg
        tableTerms := termSpec t sc sn u0 p0 u1 p1 isCut false 0 cg } ∈
          (cert.stepEdges.getD t #[]).toList
  cap_step_complete :
    cert.filter.c2Flag = true →
    ∀ (t : Nat) (_ht : t < cert.K) (sc sn : K301LocalState) (capBAdd carryG : Nat),
      k301ValidState cert.filter.gHi sc = true →
      k301ValidState cert.filter.gHi sn = true →
      k301ValidCapStep cert.filter.gLo cert.filter.gMaxTip sc sn capBAdd = true →
      capBAdd ≤ 2 * cert.filter.gMaxTip →
      k301PosAllowed cert.filter t sc.1 = true →
      k301PosAllowed cert.filter ((t + 1) % cert.K) sn.1 = true →
      (cert.filter.earFm.contains t = true → carryG ≤ cert.filter.gHi) →
      let cg := if cert.filter.earFm.contains t then carryG else 0
      { srcLocal := localCode sc
        dstLocal := localCode sn
        gCur := sc.1
        gNext := sn.1
        srcE1Used := false
        srcE1Prox := 0
        dstE1Used := false
        dstE1Prox := 0
        isCutStep := false
        isCapStep := true
        capBAdd := capBAdd
        earCarryG := cg
        tableTerms := termSpec t sc sn false 0 false 0 false true capBAdd cg } ∈
          (cert.stepEdges.getD t #[]).toList

/-- Canonical-encoding specialization of `K301TransitionComplete` using `k301LocalCode`. -/
abbrev K301TransitionCompleteCanonical (cert : FixedSkeletonDPCert)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec) : Prop :=
  K301TransitionComplete cert k301LocalCode termSpec

/-- Carried ear-base fan count attached to step `t` in `buildK301CycleSteps`:
at an ear-tip step `t ∈ earFm`, supplies `(stOf t).1` if `t ∈ earFu`, else
`(stOf (t - 1)).1` if `0 < t` and `t - 1 ∈ earFu` (matching `g[fu]` carried
from `fu = fm - 1`), and `0` otherwise. -/
def stepEarCarryG (spec : DPFilterSpec) (stOf : Nat → K301LocalState) (t : Nat) : Nat :=
  if spec.earFm.contains t then
    if spec.earFu.contains t then (stOf t).1
    else if 0 < t && spec.earFu.contains (t - 1) then (stOf (t - 1)).1
    else 0
  else 0

/-- Deterministic length-`K` edge list constructed from local states `stOf`, `e1Tr`,
optional single-`C6` cap `capOpt`, and `termSpec`. -/
def buildK301CycleSteps (cert : FixedSkeletonDPCert)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (stOf : Nat → K301LocalState) (e1Tr : E1StepTrace)
    (capOpt : Option (Nat × Nat)) : List DPTransEdge :=
  (List.range cert.K).map fun t =>
    let sc := stOf t
    let sn := stOf ((t + 1) % cert.K)
    let cg := stepEarCarryG cert.filter stOf t
    match capOpt with
    | none =>
        { srcLocal := localCode sc
          dstLocal := localCode sn
          gCur := sc.1
          gNext := sn.1
          srcE1Used := e1Tr.srcUsed t
          srcE1Prox := e1Tr.srcProx t
          dstE1Used := e1Tr.dstUsed t
          dstE1Prox := e1Tr.dstProx t
          isCutStep := e1Tr.isCut t
          isCapStep := false
          capBAdd := 0
          earCarryG := cg
          tableTerms := termSpec t sc sn (e1Tr.srcUsed t) (e1Tr.srcProx t)
            (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t) false 0 cg }
    | some (capIdx, capAdd) =>
        let isCap := decide (t = capIdx)
        let bAdd := if t = capIdx then capAdd else 0
        { srcLocal := localCode sc
          dstLocal := localCode sn
          gCur := sc.1
          gNext := sn.1
          srcE1Used := false
          srcE1Prox := 0
          dstE1Used := false
          dstE1Prox := 0
          isCutStep := false
          isCapStep := isCap
          capBAdd := bAdd
          earCarryG := cg
          tableTerms := termSpec t sc sn false 0 false 0 false isCap bAdd cg }

theorem buildK301CycleSteps_length (cert : FixedSkeletonDPCert)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (stOf : Nat → K301LocalState) (e1Tr : E1StepTrace) (capOpt : Option (Nat × Nat)) :
    (buildK301CycleSteps cert localCode termSpec stOf e1Tr capOpt).length = cert.K := by
  simp [buildK301CycleSteps]

/-- Concrete cyclic DP witness bundling `(shift, mirror, s0Local, g0, e1Prox0, cycleSteps, states)`
with proofs of EVERY automaton/state/membership hypothesis required by
`Frontend.SkeletonForward.fixed_skeleton_forward_excluded_of_cover`. -/
structure K301CycleWitness (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert) where
  shift : Nat
  mirror : Bool
  s0Local : Nat
  g0 : Nat
  e1Prox0 : Nat
  hStartMem : (s0Local, g0) ∈ cert.startStates.toList
  hProxMem : e1Prox0 ∈
    (if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0])
  cycleSteps : List DPTransEdge
  hKPos : 0 < cert.K
  hLen : cycleSteps.length = cert.K
  hStepMem : ∀ (t : Nat) (ht : t < cert.K),
    cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList
  states : List DPState
  hStatesLen : states.length = cert.K
  hInit : initDPState cert.filter s0Local g0 e1Prox0 = some (states[0]'(by omega))
  hAdvance : ∀ (t : Nat) (ht : t + 1 < cert.K),
    advanceDPState cert.filter t (states[t]'(by omega)) (cycleSteps[t]'(by omega)) =
      some (states[t + 1]'(by omega))
  hAccept : acceptFinalDPState cert.filter s0Local g0 e1Prox0
    (states[cert.K - 1]'(by omega)) (cycleSteps[cert.K - 1]'(by omega)) = true

/-- Canonical disjoint shell-step face partition directly from `CoreBlockCover D` on a
clean boundary: `Finset.univ = centralFaces D ⊔ ⨆ t: Fin K, coreStepFaces t`. -/
noncomputable def coreStepFaces
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {K : Nat} (hK : shellCount D = K) (hKPos : 0 < K)
    (shift : Nat) (mirror : Bool) (t : Fin K) : Finset D.Face :=
  let P := extractCentralPatchData D hT hCore
  let idx0 : Fin (shellCount D) := (dihedralShellIdx hKPos shift mirror t).cast hK.symm
  let iP : Fin P.size := idx0.cast (centralPatch_size_eq_shellCount P).symm
  insert (P.outsideFace iP) ((shellBoundaryEdges D (P.vertex iP)).image (boundaryEdgeFace D))

/-- Canonical disjoint shell-step boundary-edge partition directly from `CoreBlockCover D`:
`Finset.univ = ∅ ⊔ ⨆ t: Fin K, coreStepBnd t`. -/
noncomputable def coreStepBnd
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {K : Nat} (hK : shellCount D = K) (hKPos : 0 < K)
    (shift : Nat) (mirror : Bool) (t : Fin K) : Finset (Fin D.B) :=
  let P := extractCentralPatchData D hT hCore
  let idx0 : Fin (shellCount D) := (dihedralShellIdx hKPos shift mirror t).cast hK.symm
  shellBoundaryEdges D (shellRing P idx0)

theorem coreStepBnd_partition
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (hKPos : 0 < K)
    (shift : Nat) (mirror : Bool) :
    (Finset.univ : Finset (Fin D.B)) =
      ∅ ∪ Finset.univ.biUnion (coreStepBnd D hT hCore hK hKPos shift mirror) ∧
    (∀ t : Fin K, Disjoint (∅ : Finset (Fin D.B)) (coreStepBnd D hT hCore hK hKPos shift mirror t)) ∧
    (∀ t1 t2 : Fin K, t1 ≠ t2 →
      Disjoint (coreStepBnd D hT hCore hK hKPos shift mirror t1)
        (coreStepBnd D hT hCore hK hKPos shift mirror t2)) := by
  let P := extractCentralPatchData D hT hCore
  let ring0 : Fin K → Fin D.m := fun t => shellRing P (t.cast hK.symm)
  let ring := dihedralShellRing D hKPos ring0 shift mirror
  have hring_inj : Function.Injective ring :=
    dihedralShellRing_inj D hKPos ring0
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (shellRing_inj P h))) shift mirror
  have hring_surj : Finset.univ.image ring = ShellSites D := by
    apply dihedralShellRing_surj D hKPos ring0 _ shift mirror
    rw [← shellRing_surj P]
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, ring0]
    exact ⟨fun ⟨t, h⟩ => ⟨t.cast hK.symm, h⟩, fun ⟨u, h⟩ => ⟨u.cast hK, by simpa using h⟩⟩
  refine ⟨?_, fun _ => Finset.disjoint_empty_left _, ?_⟩
  · ext k
    simp only [Finset.mem_univ, Finset.empty_union, Finset.mem_biUnion, true_and, true_iff]
    have hApexSh : boundaryEdgeApex D k ∈ ShellSites D := by
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_mem_boundary_or_shell D k with hb | hs
      · exfalso
        have hk : k ∈ oooBoundaryEdges D := by
          classical
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩
        rw [hClean] at hk; exact Finset.notMem_empty k hk
      · exact hs
    rw [← hring_surj] at hApexSh
    obtain ⟨t, _, htEq⟩ := Finset.mem_image.mp hApexSh
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ k, htEq.symm⟩⟩
  · intro t1 t2 hne
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : boundaryEdgeApex D k = ring t1 := (Finset.mem_filter.mp hk1).2
    have h2 : boundaryEdgeApex D k = ring t2 := (Finset.mem_filter.mp hk2).2
    exact hne (hring_inj (h1.symm.trans h2))

theorem coreStepFaces_partition
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    {K : Nat} (hK : shellCount D = K) (hKPos : 0 < K)
    (shift : Nat) (mirror : Bool) :
    (Finset.univ : Finset D.Face) =
      centralFaces D ∪ Finset.univ.biUnion (coreStepFaces D hT hCore hK hKPos shift mirror) ∧
    (∀ t : Fin K, Disjoint (centralFaces D) (coreStepFaces D hT hCore hK hKPos shift mirror t)) ∧
    (∀ t1 t2 : Fin K, t1 ≠ t2 →
      Disjoint (coreStepFaces D hT hCore hK hKPos shift mirror t1)
        (coreStepFaces D hT hCore hK hKPos shift mirror t2)) := by
  let P := extractCentralPatchData D hT hCore
  have hpart := clean_face_partition D hT hCore P hClean
  have hBpart := coreStepBnd_partition D hT hCore hClean hK hKPos shift mirror
  let idxP : Fin K → Fin P.size := fun t =>
    ((dihedralShellIdx hKPos shift mirror t).cast hK.symm).cast (centralPatch_size_eq_shellCount P).symm
  have hidxP_inj : Function.Injective idxP := by
    intro a b hab
    have h1 := congrArg Fin.val hab
    have hring_inj := dihedralShellRing_inj D hKPos
      (fun t : Fin K => shellRing P (t.cast hK.symm))
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (shellRing_inj P h))) shift mirror
    apply hring_inj
    dsimp only [dihedralShellRing, shellRing]
    exact congrArg P.vertex hab
  have hidxP_surj : Function.Surjective idxP :=
    ((Fintype.bijective_iff_injective_and_card idxP).mpr
      ⟨hidxP_inj, by simp [centralPatch_size_eq_shellCount P, hK]⟩).2
  have hsubSSO (t : Fin K) : P.outsideFace (idxP t) ∈ ssoFaces P :=
    Finset.mem_image.mpr ⟨idxP t, Finset.mem_univ _, rfl⟩
  have hsubSOO (t : Fin K) :
      (shellBoundaryEdges D (P.vertex (idxP t))).image (boundaryEdgeFace D) ⊆ sooFacesClean D := by
    intro f hf
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · ext f
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    have hfm : f ∈ centralFaces D ∪ ssoFaces P ∪ sooFacesClean D := by
      rw [hpart.2.2.2]; exact Finset.mem_univ f
    simp only [Finset.mem_union] at hfm
    rcases hfm with (hC | hS) | hO
    · exact Or.inl hC
    · right
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨t, rfl⟩ := hidxP_surj i
      exact ⟨t, Finset.mem_insert_self _ _⟩
    · right
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
      have hkU : k ∈ ∅ ∪ Finset.univ.biUnion (coreStepBnd D hT hCore hK hKPos shift mirror) := by
        rw [← hBpart.1]; exact Finset.mem_univ k
      simp only [Finset.empty_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hkU
      obtain ⟨t, hkt⟩ := hkU
      exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hkt, rfl⟩)⟩
  · intro t
    rw [Finset.disjoint_left]
    intro f hfC hfT
    simp only [coreStepFaces, Finset.mem_insert] at hfT
    rcases hfT with rfl | hfSOO
    · exact Finset.disjoint_left.mp hpart.1 hfC (hsubSSO t)
    · exact Finset.disjoint_left.mp hpart.2.1 hfC (hsubSOO t hfSOO)
  · intro t1 t2 hne
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [coreStepFaces, Finset.mem_insert] at hf1 hf2
    rcases hf1 with rfl | hf1 <;> rcases hf2 with hEq | hf2
    · exact hne (hidxP_inj (outsideFace_injective P hEq))
    · exact Finset.disjoint_left.mp hpart.2.2.1 (hsubSSO t1) (hsubSOO t2 hf2)
    · exact Finset.disjoint_left.mp hpart.2.2.1 (hsubSSO t2) (hsubSOO t1 (hEq ▸ hf1))
    · obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hf1
      obtain ⟨k2, hk2, hEq⟩ := Finset.mem_image.mp hf2
      have hkEq : k1 = k2 := boundaryEdgeFace_injective_of_clean D hClean hEq.symm
      subst hkEq
      exact Finset.disjoint_left.mp (hBpart.2.2 t1 t2 hne) hk1 hk2

/-- **Master `k301` Cycle Witness Constructor (Clean Boundary, `e1 = false, c2 = false`)**:
directly from raw `D`, `hT`, `hCore: CoreBlockCover D`, `hClean`, `cert`, and
`hComplete: K301TransitionComplete cert localCode termSpec`, constructs concrete
`K301CycleWitness D cert` with `cycleSteps` and `states` satisfying EVERY automaton,
membership, init, advance, and accept hypothesis of
`Frontend.SkeletonForward.fixed_skeleton_forward_excluded_of_cover`. -/
noncomputable def k301_cycle_witness_of_coreBlockCover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : FixedSkeletonDPCert)
    (hFilterK : cert.filter.K = cert.K)
    (hK : shellCount D = cert.K) (hK3 : 3 ≤ cert.K)
    (hE1False : cert.filter.e1Flag = false)
    (shift : Nat) (mirror : Bool)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301TransitionComplete cert localCode termSpec)
    (hFilt : WordMatchesDPFilter cert.filter
      (extractedShellWord D
        (dihedralShellRing D (by omega)
          (fun t : Fin cert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
          shift mirror)) none) :
    K301CycleWitness D cert := by
  have hKPos : 0 < cert.K := by omega
  let P := extractCentralPatchData D hT hCore
  let ring0 : Fin cert.K → Fin D.m := fun t => shellRing P (t.cast hK.symm)
  let ring := dihedralShellRing D hKPos ring0 shift mirror
  let word := extractedShellWord D ring
  have hring_inj : Function.Injective ring :=
    dihedralShellRing_inj D hKPos ring0
      (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (shellRing_inj P h))) shift mirror
  have hring_surj : Finset.univ.image ring = ShellSites D := by
    apply dihedralShellRing_surj D hKPos ring0 _ shift mirror
    rw [← shellRing_surj P]
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, ring0]
    exact ⟨fun ⟨t, h⟩ => ⟨t.cast hK.symm, h⟩, fun ⟨u, h⟩ => ⟨u.cast hK, by simpa using h⟩⟩
  have hWordLen : word.length = cert.K := extractedShellWord_length D ring
  have hWordSumPos : 0 < word.sum := by
    have hsum : word.sum = D.B := extractedShellWord_sum_eq_B_of_clean D ring hring_inj hring_surj hClean
    have h7 := seven_le_boundary D
    omega
  let stOf : Nat → K301LocalState := fun t => k301LocalAt word t
  let localOf : Nat → Nat := fun t => localCode (stOf t)
  let e1Tr : E1StepTrace := ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
  let cycleSteps := buildK301CycleSteps cert localCode termSpec stOf e1Tr none
  let s0Local := localOf 0
  let g0 := word.getD 0 0
  let states := buildDPStates cert.filter s0Local g0 0 cycleSteps
  have hPosSpec (t : Nat) (ht : t < cert.K) :
      k301PosAllowed cert.filter t (word.getD t 0) = true ∧ word.getD t 0 ≤ cert.filter.gHi := by
    have hp := hFilt.hPos t (by omega)
    have hp' := hp
    unfold k301PosAllowed at hp'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
    exact ⟨hp, hp'.1.1.1.2⟩
  have hStValid (t : Nat) (ht : t < cert.K) : k301ValidState cert.filter.gHi (stOf t) = true :=
    k301LocalAt_valid (hPosSpec t ht).2
  have hStartMem : (s0Local, g0) ∈ cert.startStates.toList := by
    have h1 := hComplete.start_complete (stOf 0) (hStValid 0 hKPos)
      (by rw [k301LocalAt_fst]; exact (hPosSpec 0 hKPos).1)
    simpa [s0Local, localOf, g0, stOf, k301LocalAt_fst] using h1
  have hStepsLen : cycleSteps.length = cert.K :=
    buildK301CycleSteps_length cert localCode termSpec stOf e1Tr none
  have hStepMem : ∀ (t : Nat) (ht : t < cert.K),
      cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList := by
    intro t ht
    have htn : (t + 1) % cert.K < cert.K := Nat.mod_lt _ hKPos
    have hstepV : k301ValidStep (stOf t) (stOf ((t + 1) % cert.K)) = true := by
      dsimp only [stOf]
      rw [← hWordLen]
      exact k301LocalAt_step hWordSumPos (by omega)
    have he1V : validE1Transition cert.filter.e1Flag cert.filter.psiMode false 0 false 0 false = true := by
      simp [validE1Transition, hE1False]
    have hcg : stepEarCarryG cert.filter stOf t ≤ cert.filter.gHi := by
      unfold stepEarCarryG
      split_ifs with _ _ hprev
      · rw [k301LocalAt_fst]; exact (hPosSpec t ht).2
      · have hpos : 0 < t := by
          have := (Bool.and_eq_true _ _).mp hprev
          exact of_decide_eq_true this.1
        rw [k301LocalAt_fst]; exact (hPosSpec (t - 1) (by omega)).2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hmem := hComplete.ord_step_complete t ht (stOf t) (stOf ((t + 1) % cert.K))
      false 0 false 0 false (stepEarCarryG cert.filter stOf t)
      (hStValid t ht) (hStValid _ htn) hstepV
      (by rw [k301LocalAt_fst]; exact (hPosSpec t ht).1)
      (by rw [k301LocalAt_fst]; exact (hPosSpec _ htn).1)
      he1V (fun _ => hcg)
    have hcgEq : (if cert.filter.earFm.contains t then
        stepEarCarryG cert.filter stOf t else 0) =
      stepEarCarryG cert.filter stOf t := by
      unfold stepEarCarryG
      cases cert.filter.earFm.contains t <;> rfl
    have hget : cycleSteps[t]'(by omega) =
        { srcLocal := localCode (stOf t)
          dstLocal := localCode (stOf ((t + 1) % cert.K))
          gCur := (stOf t).1
          gNext := (stOf ((t + 1) % cert.K)).1
          srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0
          isCutStep := false, isCapStep := false, capBAdd := 0
          earCarryG := stepEarCarryG cert.filter stOf t
          tableTerms := termSpec t (stOf t) (stOf ((t + 1) % cert.K)) false 0 false 0 false false 0
            (stepEarCarryG cert.filter stOf t) } := by
      simp [cycleSteps, buildK301CycleSteps, e1Tr]
    rw [hget]
    simpa only [hcgEq] using hmem
  have hDP := dp_trace_accepts_of_filter cert.filter (by omega) word none hFilt localOf e1Tr
    ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) ⟨by simp [e1Tr, hE1False], rfl⟩
    (fun _ _ => by simp [e1Tr, validE1Transition, hE1False])
    cycleSteps (by omega) (fun t ht => by
      have htK : t < cert.K := by omega
      have hget : cycleSteps[t]'(by omega) =
          { srcLocal := localCode (stOf t)
            dstLocal := localCode (stOf ((t + 1) % cert.K))
            gCur := (stOf t).1
            gNext := (stOf ((t + 1) % cert.K)).1
            srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0
            isCutStep := false, isCapStep := false, capBAdd := 0
            earCarryG := stepEarCarryG cert.filter stOf t
            tableTerms := termSpec t (stOf t) (stOf ((t + 1) % cert.K)) false 0 false 0 false false 0
              (stepEarCarryG cert.filter stOf t) } := by
        simp [cycleSteps, buildK301CycleSteps, e1Tr]
      rw [hget]
      refine ⟨rfl, by simp [localOf, hFilterK], k301LocalAt_fst word t,
        by simp [stOf, k301LocalAt_fst, hFilterK], rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
        fun hfm => by
          simp only [stepEarCarryG, expectedEarCarryG, hfm, ↓reduceIte, stOf, k301LocalAt_fst]⟩)
  refine
    { shift := shift
      mirror := mirror
      s0Local := s0Local
      g0 := g0
      e1Prox0 := 0
      hStartMem := hStartMem
      hProxMem := by simp [hE1False]
      cycleSteps := cycleSteps
      hKPos := hKPos
      hLen := hStepsLen
      hStepMem := hStepMem
      states := states
      hStatesLen := hDP.1.trans hFilterK
      hInit := hDP.2.1
      hAdvance := fun t ht => hDP.2.2.1 t (by omega)
      hAccept := by simpa only [hFilterK] using hDP.2.2.2 }

/-- **Excised Single-Ear (`e1 = true`, `psiMode ∈ {.off.cutEp}`) `k301` Cycle Witness Constructor**:
directly from raw `D`, `cert`, `hComplete`, a cut position `cutPos < B0`,
and per-step boundary edge counts `stepEdgeCounts` summing to `B0`, constructs
`K301CycleWitness D cert` matching the valid cyclic `edgeMoves6` trace `buildE1Moves6 B0 cutPos`. -/
noncomputable def k301_cycle_witness_of_coreBlockCover_e1
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert)
    (hFilterK : cert.filter.K = cert.K)
    (hK3 : 3 ≤ cert.K)
    (hE1True : cert.filter.e1Flag = true)
    (shift : Nat) (mirror : Bool)
    (word : List Nat) (hWordLen : word.length = cert.K) (hWordSumPos : 0 < word.sum)
    (B0 cutPos : Nat) (hCut : cutPos < B0)
    (stepEdgeCounts : List Nat) (hSecLen : stepEdgeCounts.length = cert.K)
    (hSecSum : stepEdgeCounts.sum = B0)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301TransitionComplete cert localCode termSpec)
    (hFilt : WordMatchesDPFilter cert.filter word none) :
    K301CycleWitness D cert := by
  have hKPos : 0 < cert.K := by omega
  let stOf : Nat → K301LocalState := fun t => k301LocalAt word t
  let localOf : Nat → Nat := fun t => localCode (stOf t)
  let e1Tr : E1StepTrace := buildE1StepTrace true cert.filter.psiMode B0 cutPos stepEdgeCounts
  have hE1Spec := buildE1StepTrace_spec (e1Flag := true) (psiMode := cert.filter.psiMode)
    hKPos hSecLen (fun _ => hSecSum) (fun _ => hCut)
  let cycleSteps := buildK301CycleSteps cert localCode termSpec stOf e1Tr none
  let s0Local := localOf 0
  let g0 := word.getD 0 0
  let states := buildDPStates cert.filter s0Local g0 e1Tr.e1Prox0 cycleSteps
  have hPosSpec (t : Nat) (ht : t < cert.K) :
      k301PosAllowed cert.filter t (word.getD t 0) = true ∧ word.getD t 0 ≤ cert.filter.gHi := by
    have hp := hFilt.hPos t (by omega)
    have hp' := hp
    unfold k301PosAllowed at hp'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
    exact ⟨hp, hp'.1.1.1.2⟩
  have hStValid (t : Nat) (ht : t < cert.K) : k301ValidState cert.filter.gHi (stOf t) = true :=
    k301LocalAt_valid (hPosSpec t ht).2
  have hStartMem : (s0Local, g0) ∈ cert.startStates.toList := by
    have h1 := hComplete.start_complete (stOf 0) (hStValid 0 hKPos)
      (by rw [k301LocalAt_fst]; exact (hPosSpec 0 hKPos).1)
    simpa [s0Local, localOf, g0, stOf, k301LocalAt_fst] using h1
  have hStepsLen : cycleSteps.length = cert.K :=
    buildK301CycleSteps_length cert localCode termSpec stOf e1Tr none
  have hStepMem : ∀ (t : Nat) (ht : t < cert.K),
      cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList := by
    intro t ht
    have htn : (t + 1) % cert.K < cert.K := Nat.mod_lt _ hKPos
    have hstepV : k301ValidStep (stOf t) (stOf ((t + 1) % cert.K)) = true := by
      dsimp only [stOf]; rw [← hWordLen]; exact k301LocalAt_step hWordSumPos (by omega)
    have he1V : validE1Transition cert.filter.e1Flag cert.filter.psiMode
        (e1Tr.srcUsed t) (e1Tr.srcProx t) (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t) = true := by
      rw [hE1True]; exact hE1Spec.2.2.2.2.2.2 t ht
    have hcg : stepEarCarryG cert.filter stOf t ≤ cert.filter.gHi := by
      unfold stepEarCarryG
      split_ifs with _ _ hprev
      · rw [k301LocalAt_fst]; exact (hPosSpec t ht).2
      · have hpos : 0 < t := by
          have := (Bool.and_eq_true _ _).mp hprev
          exact of_decide_eq_true this.1
        rw [k301LocalAt_fst]; exact (hPosSpec (t - 1) (by omega)).2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hmem := hComplete.ord_step_complete t ht (stOf t) (stOf ((t + 1) % cert.K))
      (e1Tr.srcUsed t) (e1Tr.srcProx t) (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t)
      (stepEarCarryG cert.filter stOf t)
      (hStValid t ht) (hStValid _ htn) hstepV
      (by rw [k301LocalAt_fst]; exact (hPosSpec t ht).1)
      (by rw [k301LocalAt_fst]; exact (hPosSpec _ htn).1)
      he1V (fun _ => hcg)
    have hcgEq : (if cert.filter.earFm.contains t then
        stepEarCarryG cert.filter stOf t else 0) =
      stepEarCarryG cert.filter stOf t := by
      unfold stepEarCarryG
      cases cert.filter.earFm.contains t <;> rfl
    have hget : cycleSteps[t]'(by omega) =
        { srcLocal := localCode (stOf t)
          dstLocal := localCode (stOf ((t + 1) % cert.K))
          gCur := (stOf t).1
          gNext := (stOf ((t + 1) % cert.K)).1
          srcE1Used := e1Tr.srcUsed t, srcE1Prox := e1Tr.srcProx t
          dstE1Used := e1Tr.dstUsed t, dstE1Prox := e1Tr.dstProx t
          isCutStep := e1Tr.isCut t, isCapStep := false, capBAdd := 0
          earCarryG := stepEarCarryG cert.filter stOf t
          tableTerms := termSpec t (stOf t) (stOf ((t + 1) % cert.K))
            (e1Tr.srcUsed t) (e1Tr.srcProx t) (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t)
            false 0 (stepEarCarryG cert.filter stOf t) } := by
      simp [cycleSteps, buildK301CycleSteps]
    rw [hget]
    simpa only [hcgEq] using hmem
  have hDP := dp_trace_accepts_of_filter cert.filter (by omega) word none hFilt localOf e1Tr
    ⟨hE1Spec.2.1, hE1Spec.2.2.1⟩
    (fun t ht => hE1Spec.2.2.2.1 t (by omega))
    ⟨by rw [hFilterK, hE1True]; exact hE1Spec.2.2.2.2.1, by rw [hFilterK]; exact hE1Spec.2.2.2.2.2.1⟩
    (fun t ht => by rw [hE1True]; exact hE1Spec.2.2.2.2.2.2 t (by omega))
    cycleSteps (by omega) (fun t ht => by
      have htK : t < cert.K := by omega
      have hget : cycleSteps[t]'(by omega) =
          { srcLocal := localCode (stOf t)
            dstLocal := localCode (stOf ((t + 1) % cert.K))
            gCur := (stOf t).1
            gNext := (stOf ((t + 1) % cert.K)).1
            srcE1Used := e1Tr.srcUsed t, srcE1Prox := e1Tr.srcProx t
            dstE1Used := e1Tr.dstUsed t, dstE1Prox := e1Tr.dstProx t
            isCutStep := e1Tr.isCut t, isCapStep := false, capBAdd := 0
            earCarryG := stepEarCarryG cert.filter stOf t
            tableTerms := termSpec t (stOf t) (stOf ((t + 1) % cert.K))
              (e1Tr.srcUsed t) (e1Tr.srcProx t) (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t)
              false 0 (stepEarCarryG cert.filter stOf t) } := by
        simp [cycleSteps, buildK301CycleSteps]
      rw [hget]
      refine ⟨rfl, by simp [localOf, hFilterK], k301LocalAt_fst word t,
        by simp [stOf, k301LocalAt_fst, hFilterK], rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
        fun hfm => by
          simp only [stepEarCarryG, expectedEarCarryG, hfm, ↓reduceIte, stOf, k301LocalAt_fst]⟩)
  refine
    { shift := shift
      mirror := mirror
      s0Local := s0Local
      g0 := g0
      e1Prox0 := e1Tr.e1Prox0
      hStartMem := hStartMem
      hProxMem := by rw [hE1True]; exact hE1Spec.1
      cycleSteps := cycleSteps
      hKPos := hKPos
      hLen := hStepsLen
      hStepMem := hStepMem
      states := states
      hStatesLen := hDP.1.trans hFilterK
      hInit := hDP.2.1
      hAdvance := fun t ht => hDP.2.2.1 t (by omega)
      hAccept := by simpa only [hFilterK] using hDP.2.2.2 }

/-- **Single-`C6` Cap (`c2 = true, e1 = false`) `k301` Cycle Witness Constructor**:
given a full `(cert.K + 2)`-vertex shell word `fullWord` obtained by inserting two cap-tip
vertices `mA = capIdx + 1`, `mB = capIdx + 2` after core position `capIdx < cert.K`,
extracts the exact core-position local states directly from `k301LocalAt fullWord` and
proves 3-step `k301ValidCapStep` reachability across `capIdx → mA → mB → capIdx + 1`. -/
noncomputable def k301_cycle_witness_of_coreBlockCover_c2
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert)
    (hFilterK : cert.filter.K = cert.K) (hK3 : 3 ≤ cert.K)
    (hE1False : cert.filter.e1Flag = false)
    (hC2True : cert.filter.c2Flag = true)
    (shift : Nat) (mirror : Bool)
    (fullWord : List Nat) (hFullLen : fullWord.length = cert.K + 2)
    (hFullSumPos : 0 < fullWord.sum)
    (capIdx : Nat) (hCapLt : capIdx < cert.K)
    (hTipA : cert.filter.gLo ≤ fullWord.getD (capIdx + 1) 0 ∧
      fullWord.getD (capIdx + 1) 0 ≤ cert.filter.gMaxTip)
    (hTipB : cert.filter.gLo ≤ fullWord.getD (capIdx + 2) 0 ∧
      fullWord.getD (capIdx + 2) 0 ≤ cert.filter.gMaxTip)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301TransitionComplete cert localCode termSpec)
    (hFilt : WordMatchesDPFilter cert.filter
      ((List.range cert.K).map fun t => fullWord.getD (if t ≤ capIdx then t else t + 2) 0)
      (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))) :
    K301CycleWitness D cert := by
  have hKPos : 0 < cert.K := by omega
  let i2f : Nat → Nat := fun t => if t ≤ capIdx then t else t + 2
  let coreWord : List Nat := (List.range cert.K).map fun t => fullWord.getD (i2f t) 0
  let capAdd : Nat := fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0
  let stOf : Nat → K301LocalState := fun t => k301LocalAt fullWord (i2f t)
  let localOf : Nat → Nat := fun t => localCode (stOf t)
  let e1Tr : E1StepTrace := ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
  let cycleSteps := buildK301CycleSteps cert localCode termSpec stOf e1Tr (some (capIdx, capAdd))
  let s0Local := localOf 0
  let g0 := coreWord.getD 0 0
  let states := buildDPStates cert.filter s0Local g0 0 cycleSteps
  have hCoreGet (t : Nat) (ht : t < cert.K) : coreWord.getD t 0 = fullWord.getD (i2f t) 0 := by
    simp [coreWord, List.getD, ht]
  have hStFst (t : Nat) (ht : t < cert.K) : (stOf t).1 = coreWord.getD t 0 := by
    rw [hCoreGet t ht]; exact k301LocalAt_fst fullWord (i2f t)
  have hPosSpec (t : Nat) (ht : t < cert.K) :
      k301PosAllowed cert.filter t (coreWord.getD t 0) = true ∧
      coreWord.getD t 0 ≤ cert.filter.gHi := by
    have hp := hFilt.hPos t (by omega)
    have hp' := hp
    unfold k301PosAllowed at hp'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
    exact ⟨hp, hp'.1.1.1.2⟩
  have hStValid (t : Nat) (ht : t < cert.K) : k301ValidState cert.filter.gHi (stOf t) = true :=
    k301LocalAt_valid (by rw [← hCoreGet t ht]; exact (hPosSpec t ht).2)
  have hStartMem : (s0Local, g0) ∈ cert.startStates.toList := by
    have h1 := hComplete.start_complete (stOf 0) (hStValid 0 hKPos)
      (by rw [hStFst 0 hKPos]; exact (hPosSpec 0 hKPos).1)
    simpa [s0Local, localOf, g0, hStFst 0 hKPos] using h1
  have hStepsLen : cycleSteps.length = cert.K :=
    buildK301CycleSteps_length cert localCode termSpec stOf e1Tr (some (capIdx, capAdd))
  have hStepMem : ∀ (t : Nat) (ht : t < cert.K),
      cycleSteps[t]'(by omega) ∈ (cert.stepEdges.getD t #[]).toList := by
    intro t ht
    have htn : (t + 1) % cert.K < cert.K := Nat.mod_lt _ hKPos
    have hcg : stepEarCarryG cert.filter stOf t ≤ cert.filter.gHi := by
      unfold stepEarCarryG
      split_ifs with _ _ hprev
      · rw [hStFst t ht]; exact (hPosSpec t ht).2
      · have hpos : 0 < t := by
          have := (Bool.and_eq_true _ _).mp hprev
          exact of_decide_eq_true this.1
        rw [hStFst (t - 1) (by omega)]; exact (hPosSpec (t - 1) (by omega)).2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hcgEq : (if cert.filter.earFm.contains t then
        stepEarCarryG cert.filter stOf t else 0) =
      stepEarCarryG cert.filter stOf t := by
      unfold stepEarCarryG
      cases cert.filter.earFm.contains t <;> rfl
    by_cases hcap : t = capIdx
    · -- Cap step: 3-step chain `i2f capIdx → capIdx+1 → capIdx+2 → i2f ((capIdx+1) % K)`
      have h1 : k301ValidStep (stOf t) (k301LocalAt fullWord (capIdx + 1)) = true := by
        have hstep := k301LocalAt_step hFullSumPos (i := capIdx) (by omega)
        have hm : (capIdx + 1) % fullWord.length = capIdx + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hstep
        simpa [stOf, i2f, hcap] using hstep
      have h2 : k301ValidStep (k301LocalAt fullWord (capIdx + 1))
          (k301LocalAt fullWord (capIdx + 2)) = true := by
        have hstep := k301LocalAt_step hFullSumPos (i := capIdx + 1) (by omega)
        have hm : (capIdx + 1 + 1) % fullWord.length = capIdx + 2 := Nat.mod_eq_of_lt (by omega)
        simpa [hm] using hstep
      have h3 : k301ValidStep (k301LocalAt fullWord (capIdx + 2))
          (stOf ((t + 1) % cert.K)) = true := by
        have hstep := k301LocalAt_step hFullSumPos (i := capIdx + 2) (by omega)
        have hm : (capIdx + 2 + 1) % fullWord.length = i2f ((t + 1) % cert.K) := by
          rw [hcap]
          by_cases hlast : capIdx + 1 < cert.K
          · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]
            simp [i2f, show ¬ (capIdx + 1 ≤ capIdx) by omega]
          · have heq : capIdx + 1 = cert.K := by omega
            rw [heq, Nat.mod_self, show capIdx + 2 + 1 = fullWord.length by omega, Nat.mod_self]
            simp [i2f]
        simpa [stOf, hm] using hstep
      have hCapV : k301ValidCapStep cert.filter.gLo cert.filter.gMaxTip
          (stOf t) (stOf ((t + 1) % cert.K)) capAdd = true := by
        have hsum : (k301LocalAt fullWord (capIdx + 1)).1 +
            (k301LocalAt fullWord (capIdx + 2)).1 = capAdd := by
          rw [k301LocalAt_fst, k301LocalAt_fst]
        rw [← hsum]
        exact k301ValidCapStep_of_chain
          (by rw [k301LocalAt_fst]; exact hTipA.1) (k301LocalAt_valid hTipA.2)
          (by rw [k301LocalAt_fst]; exact hTipB.1) (k301LocalAt_valid hTipB.2) h1 h2 h3
      have hmem := hComplete.cap_step_complete hC2True t ht (stOf t) (stOf ((t + 1) % cert.K))
        capAdd (stepEarCarryG cert.filter stOf t)
        (hStValid t ht) (hStValid _ htn) hCapV (by dsimp [capAdd]; omega)
        (by rw [hStFst t ht]; exact (hPosSpec t ht).1)
        (by rw [hStFst _ htn]; exact (hPosSpec _ htn).1)
        (fun _ => hcg)
      have hget : cycleSteps[t]'(by omega) =
          { srcLocal := localCode (stOf t)
            dstLocal := localCode (stOf ((t + 1) % cert.K))
            gCur := (stOf t).1, gNext := (stOf ((t + 1) % cert.K)).1
            srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0
            isCutStep := false, isCapStep := true, capBAdd := capAdd
            earCarryG := stepEarCarryG cert.filter stOf t
            tableTerms := termSpec t (stOf t) (stOf ((t + 1) % cert.K)) false 0 false 0 false true capAdd
              (stepEarCarryG cert.filter stOf t) } := by
        simp [cycleSteps, buildK301CycleSteps, hcap]
      rw [hget]
      simpa only [hcgEq] using hmem
    · -- Non-cap step: `i2f t` and `i2f ((t + 1) % K)` are adjacent in `fullWord`.
      have hadj : (i2f t + 1) % fullWord.length = i2f ((t + 1) % cert.K) := by
        by_cases hlt : t < capIdx
        · have h1 : t ≤ capIdx := by omega
          have h2 : t + 1 ≤ capIdx := by omega
          have h3 : t + 1 < cert.K := by omega
          rw [Nat.mod_eq_of_lt h3]
          simp [i2f, h1, h2, Nat.mod_eq_of_lt (show t + 1 < fullWord.length by omega)]
        · have hgt : capIdx < t := by omega
          have h1 : ¬ t ≤ capIdx := by omega
          by_cases hlast : t + 1 < cert.K
          · rw [Nat.mod_eq_of_lt hlast]
            simp [i2f, h1, show ¬ t + 1 ≤ capIdx by omega,
              Nat.mod_eq_of_lt (show t + 2 + 1 < fullWord.length by omega)]
          · have heq : t + 1 = cert.K := by omega
            rw [heq, Nat.mod_self]
            simp [i2f, h1, show t + 2 + 1 = fullWord.length by omega, Nat.mod_self]
      have hstepV : k301ValidStep (stOf t) (stOf ((t + 1) % cert.K)) = true := by
        have hstep := k301LocalAt_step hFullSumPos (i := i2f t) (by dsimp [i2f]; split_ifs <;> omega)
        simpa [stOf, hadj] using hstep
      have he1V : validE1Transition cert.filter.e1Flag cert.filter.psiMode false 0 false 0 false = true := by
        simp [validE1Transition, hE1False]
      have hmem := hComplete.ord_step_complete t ht (stOf t) (stOf ((t + 1) % cert.K))
        false 0 false 0 false (stepEarCarryG cert.filter stOf t)
        (hStValid t ht) (hStValid _ htn) hstepV
        (by rw [hStFst t ht]; exact (hPosSpec t ht).1)
        (by rw [hStFst _ htn]; exact (hPosSpec _ htn).1)
        he1V (fun _ => hcg)
      have hget : cycleSteps[t]'(by omega) =
          { srcLocal := localCode (stOf t)
            dstLocal := localCode (stOf ((t + 1) % cert.K))
            gCur := (stOf t).1, gNext := (stOf ((t + 1) % cert.K)).1
            srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0
            isCutStep := false, isCapStep := false, capBAdd := 0
            earCarryG := stepEarCarryG cert.filter stOf t
            tableTerms := termSpec t (stOf t) (stOf ((t + 1) % cert.K)) false 0 false 0 false false 0
              (stepEarCarryG cert.filter stOf t) } := by
        simp [cycleSteps, buildK301CycleSteps, hcap]
      rw [hget]
      simpa only [hcgEq] using hmem
  have hDP := dp_trace_accepts_of_filter cert.filter (by omega) coreWord (some (capIdx, capAdd))
    hFilt localOf e1Tr
    ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) ⟨by simp [e1Tr, hE1False], rfl⟩
    (fun _ _ => by simp [e1Tr, validE1Transition, hE1False])
    cycleSteps (by omega) (fun t ht => by
      have htK : t < cert.K := by omega
      have htn : (t + 1) % cert.K < cert.K := Nat.mod_lt _ hKPos
      have hget : cycleSteps[t]'(by omega) =
          { srcLocal := localCode (stOf t)
            dstLocal := localCode (stOf ((t + 1) % cert.K))
            gCur := (stOf t).1, gNext := (stOf ((t + 1) % cert.K)).1
            srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0
            isCutStep := false, isCapStep := decide (t = capIdx),
            capBAdd := if t = capIdx then capAdd else 0
            earCarryG := stepEarCarryG cert.filter stOf t
            tableTerms := termSpec t (stOf t) (stOf ((t + 1) % cert.K)) false 0 false 0 false
              (decide (t = capIdx)) (if t = capIdx then capAdd else 0)
              (stepEarCarryG cert.filter stOf t) } := by
        simp [cycleSteps, buildK301CycleSteps]
      rw [hget]
      refine ⟨rfl, by simp [localOf, hFilterK], hStFst t htK,
        by rw [hFilterK]; exact hStFst _ htn, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
        fun hfm => by
          simp only [stepEarCarryG, expectedEarCarryG, hfm, ↓reduceIte]
          split_ifs with _ hprev
          · exact hStFst t htK
          · have hpos : 0 < t := by
              have := (Bool.and_eq_true _ _).mp hprev
              exact of_decide_eq_true this.1
            exact hStFst (t - 1) (by omega)
          · rfl⟩)
  refine
    { shift := shift
      mirror := mirror
      s0Local := s0Local
      g0 := g0
      e1Prox0 := 0
      hStartMem := hStartMem
      hProxMem := by simp [hE1False]
      cycleSteps := cycleSteps
      hKPos := hKPos
      hLen := hStepsLen
      hStepMem := hStepMem
      states := states
      hStatesLen := hDP.1.trans hFilterK
      hInit := hDP.2.1
      hAdvance := fun t ht => hDP.2.2.1 t (by omega)
      hAccept := by simpa only [hFilterK] using hDP.2.2.2 }

/-- **Master Fixed-Skeleton Exclusion from `CoreBlockCover D` + `K301TransitionComplete`**:
eliminates ALL abstract `(shift, mirror, s0Local, g0, e1Prox0, cycleSteps, states)`
hypotheses of `Frontend.SkeletonForward.fixed_skeleton_forward_excluded_of_cover`
by constructing `k301_cycle_witness_of_coreBlockCover` and invoking it directly. -/
theorem fixed_skeleton_excluded_of_core_complete
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : FixedSkeletonDPCert)
    (hchk : checkFixedSkeletonDP cert = true)
    (hK : shellCount D = cert.K)
    (hE1False : cert.filter.e1Flag = false)
    (shift : Nat) (mirror : Bool)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301TransitionComplete cert localCode termSpec)
    (hFilt : WordMatchesDPFilter cert.filter
      (extractedShellWord D
        (dihedralShellRing D
          (by
            have hSchema := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1
            unfold checkDPSchemaMode at hSchema
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
            omega)
          (fun t : Fin cert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
          shift mirror)) none)
    (tableProofs : ∀ j < cert.kTables,
      PhysicalTableTelescoping D cert
        (buildK301CycleSteps cert localCode termSpec
          (fun t => k301LocalAt
            (extractedShellWord D
              (dihedralShellRing D
                (by
                  have hSchema := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1
                  unfold checkDPSchemaMode at hSchema
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
                  omega)
                (fun t : Fin cert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
                shift mirror)) t)
          (buildE1StepTrace false cert.filter.psiMode 0 0 []) none) j) :
    False := by
  have hSchema : checkDPSchemaMode cert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ cert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : cert.filter.K = cert.K := hSchema.1.1.1.1.1.1.2
  let w := k301_cycle_witness_of_coreBlockCover D hT hCore hClean cert hFilterK hK hK3
    hE1False shift mirror localCode termSpec hComplete hFilt
  exact fixed_skeleton_forward_excluded_of_cover D hT hCore hchk hK w.hKPos
    w.shift w.mirror w.s0Local w.g0 w.e1Prox0 w.hStartMem w.hProxMem
    w.cycleSteps w.hLen w.hStepMem w.states w.hStatesLen
    w.hInit w.hAdvance w.hAccept tableProofs

/-- **Direct K2-Oracle Fixed-Skeleton Exclusion from `CoreBlockCover D`**:
combines `fixed_skeleton_excluded_of_core_complete` with the canonical
`CoreBlockCover` step partition (`coreStepFaces_partition`, `coreStepBnd_partition`)
and `physicalTableTelescoping_fullComplex_of_cover` directly from per-table
`GlobalDualWeights D` and `PhysicalFaceBound`/`PhysicalBndBound`. -/
theorem fixed_skeleton_excluded_of_core_complete_k2
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : FixedSkeletonDPCert)
    (hchk : checkFixedSkeletonDP cert = true)
    (hK : shellCount D = cert.K)
    (hE1False : cert.filter.e1Flag = false)
    (shift : Nat) (mirror : Bool)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301TransitionComplete cert localCode termSpec)
    (hFilt : WordMatchesDPFilter cert.filter
      (extractedShellWord D
        (dihedralShellRing D
          (by
            have hSchema := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1
            unfold checkDPSchemaMode at hSchema
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
            omega)
          (fun t : Fin cert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
          shift mirror)) none)
    (W : Fin cert.kTables → GlobalDualWeights D)
    (hpsi : ∀ (j : Fin cert.kTables) (k : Fin D.B), (W j).wL k + (W j).wR (ownerPrev D k) ≤ 0)
    (faceSlot : Fin cert.kTables → D.Face → Nat)
    (bndSlot : Fin cert.kTables → Fin D.B → Nat)
    (hFaceBound : ∀ (j : Fin cert.kTables) (f : D.Face),
      PhysicalFaceBound D (cert.faceBounds.getD (faceSlot j f) 0) (dualFaceWeight (W j) f))
    (hBndBound : ∀ (j : Fin cert.kTables) (k : Fin D.B),
      PhysicalBndBound D (cert.bndBounds.getD (bndSlot j k) 0) (dualBoundaryWeight (W j) k))
    (hFaceFixPerm : ∀ j : Fin cert.kTables,
      ((centralFaces D).toList.map (faceSlot j)).Perm
        (cert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).faceIdxs.toList)
    (hBndFixEmpty : ∀ j : Fin cert.kTables,
      (cert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).bndIdxs.toList = [])
    (hStepPerm : ∀ (j : Fin cert.kTables) (t : Fin cert.K),
      let hKPos : 0 < cert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun u : Fin cert.K => shellRing (extractCentralPatchData D hT hCore) (u.cast hK.symm))
        shift mirror
      let word := extractedShellWord D ring
      let sc := k301LocalAt word t.val
      let sn := k301LocalAt word ((t.val + 1) % cert.K)
      let cg := stepEarCarryG cert.filter (k301LocalAt word) t.val
      let ts := (termSpec t.val sc sn false 0 false 0 false false 0 cg).getD j.val ⟨#[], #[], 0⟩
      ((coreStepFaces D hT hCore hK hKPos shift mirror t).toList.map (faceSlot j)).Perm ts.faceIdxs.toList ∧
      ((coreStepBnd D hT hCore hK hKPos shift mirror t).toList.map (bndSlot j)).Perm ts.bndIdxs.toList)
    (hPiMatch : ∀ j : Fin cert.kTables,
      let hKPos : 0 < cert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun u : Fin cert.K => shellRing (extractCentralPatchData D hT hCore) (u.cast hK.symm))
        shift mirror
      let cycleSteps := buildK301CycleSteps cert localCode termSpec
        (fun t => k301LocalAt (extractedShellWord D ring) t)
        (buildE1StepTrace false cert.filter.psiMode 0 0 []) none;
      -(2 * (W j).L + 2 * (∑ v ∈ D.interiorSites, (W j).p v)) ≤
        (allTablePiAngleNum cert cycleSteps j.val : ℝ) / (cert.den : ℝ)) :
    False := by
  have hSchema : checkDPSchemaMode cert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hKPos : 0 < cert.K := by omega
  have hFP := coreStepFaces_partition D hT hCore hClean hK hKPos shift mirror
  have hBP := coreStepBnd_partition D hT hCore hClean hK hKPos shift mirror
  refine fixed_skeleton_excluded_of_core_complete D hT hCore hClean cert hchk hK hE1False
    shift mirror localCode termSpec hComplete hFilt fun j hj => ?_
  let jFin : Fin cert.kTables := ⟨j, hj⟩
  let ring := dihedralShellRing D hKPos
    (fun u : Fin cert.K => shellRing (extractCentralPatchData D hT hCore) (u.cast hK.symm))
    shift mirror
  let cycleSteps := buildK301CycleSteps cert localCode termSpec
    (fun t => k301LocalAt (extractedShellWord D ring) t)
    (buildE1StepTrace false cert.filter.psiMode 0 0 []) none
  have hCLen : cycleSteps.length = cert.K :=
    buildK301CycleSteps_length cert localCode termSpec _ _ none
  exact physicalTableTelescoping_fullComplex_of_cover hCLen (W jFin) (hpsi jFin)
    (faceSlot jFin) (bndSlot jFin)
    (centralFaces D) (coreStepFaces D hT hCore hK hKPos shift mirror)
    hFP.1 hFP.2.1 hFP.2.2 (hFaceFixPerm jFin)
    (fun t => by
      have hget : (cycleSteps[t.val]'(by omega)).tableTerms =
          termSpec t.val (k301LocalAt (extractedShellWord D ring) t.val)
            (k301LocalAt (extractedShellWord D ring) ((t.val + 1) % cert.K))
            false 0 false 0 false false 0
            (stepEarCarryG cert.filter (k301LocalAt (extractedShellWord D ring)) t.val) := by
        simp [cycleSteps, buildK301CycleSteps, buildE1StepTrace]
      rw [hget]; exact (hStepPerm jFin t).1)
    ∅ (coreStepBnd D hT hCore hK hKPos shift mirror)
    hBP.1 hBP.2.1 hBP.2.2 (by rw [hBndFixEmpty jFin]; simp)
    (fun t => by
      have hget : (cycleSteps[t.val]'(by omega)).tableTerms =
          termSpec t.val (k301LocalAt (extractedShellWord D ring) t.val)
            (k301LocalAt (extractedShellWord D ring) ((t.val + 1) % cert.K))
            false 0 false 0 false false 0
            (stepEarCarryG cert.filter (k301LocalAt (extractedShellWord D ring)) t.val) := by
        simp [cycleSteps, buildK301CycleSteps, buildE1StepTrace]
      rw [hget]; exact (hStepPerm jFin t).2)
    (hFaceBound jFin) (hBndBound jFin) (hPiMatch jFin)

/-- **Excised Single-Ear (`e1 = true`) Fixed-Skeleton Exclusion from `CoreBlockCover D`**. -/
theorem fixed_skeleton_excluded_of_core_complete_e1
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (cert : FixedSkeletonDPCert)
    (hchk : checkFixedSkeletonDP cert = true)
    (hK : shellCount D = cert.K)
    (hE1True : cert.filter.e1Flag = true)
    (shift : Nat) (mirror : Bool)
    (word : List Nat) (hWordLen : word.length = cert.K) (hWordSumPos : 0 < word.sum)
    (B0 cutPos : Nat) (hCut : cutPos < B0)
    (stepEdgeCounts : List Nat) (hSecLen : stepEdgeCounts.length = cert.K)
    (hSecSum : stepEdgeCounts.sum = B0)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301TransitionComplete cert localCode termSpec)
    (hFilt : WordMatchesDPFilter cert.filter word none)
    (tableProofs : ∀ j < cert.kTables,
      PhysicalTableTelescoping D cert
        (buildK301CycleSteps cert localCode termSpec (k301LocalAt word)
          (buildE1StepTrace true cert.filter.psiMode B0 cutPos stepEdgeCounts) none) j) :
    False := by
  have hSchema : checkDPSchemaMode cert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ cert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : cert.filter.K = cert.K := hSchema.1.1.1.1.1.1.2
  let w := k301_cycle_witness_of_coreBlockCover_e1 D cert hFilterK hK3
    hE1True shift mirror word hWordLen hWordSumPos B0 cutPos hCut stepEdgeCounts hSecLen hSecSum
    localCode termSpec hComplete hFilt
  exact fixed_skeleton_forward_excluded_of_cover D hT hCore hchk hK w.hKPos
    w.shift w.mirror w.s0Local w.g0 w.e1Prox0 w.hStartMem w.hProxMem
    w.cycleSteps w.hLen w.hStepMem w.states w.hStatesLen
    w.hInit w.hAdvance w.hAccept tableProofs

/-! ### Section 3: Deterministic `PartitionTree` Split Completeness (`k = 3` / `k = 31` Engine `0`/`3`) -/

/-- Deterministic top-down router walking a `PartitionTree` along `evalWordPred`
(all nine predicates including `WordPred.posGe`) and returning the unique reached
`LeafObligation`. -/
def routePartitionTreeAux (sids : List Nat) (constraints : List (WordPred × Bool))
    (k5Excl : List (List Nat)) (hShell : Array Nat) (sid : Nat) (word : List Nat) :
    PartitionTree → LeafObligation
  | .empty => ⟨.empty, sids, constraints, k5Excl⟩
  | .cand => ⟨.cand, sids, constraints, k5Excl⟩
  | .k5 => ⟨.k5, sids, constraints, k5Excl⟩
  | .leaf lid => ⟨.active lid, sids, constraints, k5Excl⟩
  | .split pred childT childF =>
      match pred with
      | .skInSet pset =>
          if pset.contains sid then
            routePartitionTreeAux (sids.filter fun s => pset.contains s)
              constraints k5Excl hShell sid word childT
          else
            routePartitionTreeAux (sids.filter fun s => !pset.contains s)
              constraints k5Excl hShell sid word childF
      | .wordInSet ws =>
          if evalWordPred (.wordInSet ws) hShell sid word then
            routePartitionTreeAux sids (constraints ++ [(.wordInSet ws, true)])
              k5Excl hShell sid word childT
          else
            routePartitionTreeAux sids (constraints ++ [(.wordInSet ws, false)])
              (nextK5Excl childT ws k5Excl) hShell sid word childF
      | _ =>
          if evalWordPred pred hShell sid word then
            routePartitionTreeAux sids (constraints ++ [(pred, true)])
              k5Excl hShell sid word childT
          else
            routePartitionTreeAux sids (constraints ++ [(pred, false)])
              k5Excl hShell sid word childF

/-- Top-level deterministic `PartitionTree` router starting from `(dom.sids, [], [])`. -/
def routePartitionTree (dom : DomainSpec) (sk : SkelMeta) (word : List Nat)
    (tree : PartitionTree) : LeafObligation :=
  routePartitionTreeAux dom.sids [] [] sk.hShell sk.sid word tree

private theorem collectObligationsAux_sub_constraints {dom : DomainSpec} {nLeaves : Nat} :
    ∀ (t : PartitionTree) (sids : List Nat) (cs : List (WordPred × Bool))
      (k5e : List (List Nat)) (out : List LeafObligation),
      collectObligationsAux dom nLeaves sids cs k5e t = some out →
      ∀ ob ∈ out,
        (∀ s ∈ ob.sids, s ∈ sids) ∧
        (∀ c ∈ cs, c ∈ ob.constraints) := by
  intro t
  induction t with
  | empty =>
    intro sids cs k5e out ho ob hob
    simp only [collectObligationsAux, Option.some.injEq] at ho
    subst ho; simp only [List.mem_singleton] at hob; subst hob
    exact ⟨fun _ h => h, fun _ h => h⟩
  | cand | k5 | leaf _ =>
    intro sids cs k5e out ho ob hob
    unfold collectObligationsAux at ho
    split at ho
    · simp only [Option.some.injEq] at ho
      subst ho; simp only [List.mem_singleton] at hob; subst hob
      exact ⟨fun _ h => h, fun _ h => h⟩
    · cases ho
  | split pred cT cF ihT ihF =>
    intro sids cs k5e out ho ob hob
    unfold collectObligationsAux at ho
    split at ho
    · cases ho
    · cases hpred : pred with
      | skInSet pset =>
        simp only [hpred] at ho
        cases hT : collectObligationsAux dom nLeaves (sids.filter fun s => pset.contains s) cs k5e cT with
        | none => rw [hT] at ho; cases ho
        | some oT =>
          cases hF : collectObligationsAux dom nLeaves (sids.filter fun s => !pset.contains s) cs k5e cF with
          | none => rw [hT, hF] at ho; cases ho
          | some oF =>
            rw [hT, hF] at ho; simp only [Option.some.injEq] at ho
            subst ho
            simp only [List.mem_append] at hob
            rcases hob with h1 | h2
            · obtain ⟨hs, hc⟩ := ihT _ cs k5e oT hT ob h1
              exact ⟨fun s h => (List.mem_filter.mp (hs s h)).1, hc⟩
            · obtain ⟨hs, hc⟩ := ihF _ cs k5e oF hF ob h2
              exact ⟨fun s h => (List.mem_filter.mp (hs s h)).1, hc⟩
      | wordInSet ws =>
        simp only [hpred] at ho
        cases hT : collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, true)]) k5e cT with
        | none => rw [hT] at ho; cases ho
        | some oT =>
          cases hF : collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, false)])
              (nextK5Excl cT ws k5e) cF with
          | none => rw [hT, hF] at ho; cases ho
          | some oF =>
            rw [hT, hF] at ho; simp only [Option.some.injEq] at ho; subst ho
            simp only [List.mem_append] at hob
            rcases hob with h1 | h2
            · obtain ⟨hs, hc⟩ := ihT sids _ k5e oT hT ob h1
              exact ⟨hs, fun c h => hc c (List.mem_append_left _ h)⟩
            · obtain ⟨hs, hc⟩ := ihF sids _ _ oF hF ob h2
              exact ⟨hs, fun c h => hc c (List.mem_append_left _ h)⟩
      | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 | posGe _ _ =>
        simp only [hpred] at ho
        cases hT : collectObligationsAux dom nLeaves sids (cs ++ [(pred, true)]) k5e cT with
        | none => simp only [hpred] at hT; simp only [hT] at ho; cases ho
        | some oT =>
          cases hF : collectObligationsAux dom nLeaves sids (cs ++ [(pred, false)]) k5e cF with
          | none => simp only [hpred] at hT hF; simp only [hT, hF] at ho; cases ho
          | some oF =>
            simp only [hpred] at hT hF; simp only [hT, hF, Option.some.injEq] at ho; subst ho
            simp only [List.mem_append] at hob
            rcases hob with h1 | h2
            · obtain ⟨hs, hc⟩ := ihT sids _ k5e oT hT ob h1
              exact ⟨hs, fun c h => hc c (List.mem_append_left _ h)⟩
            · obtain ⟨hs, hc⟩ := ihF sids _ k5e oF hF ob h2
              exact ⟨hs, fun c h => hc c (List.mem_append_left _ h)⟩

private theorem routePartitionTreeAux_complete_unique {dom : DomainSpec} {nLeaves : Nat}
    {sk : SkelMeta} {word : List Nat}
    (hbase : wordInBaseDomain dom sk sk.sid word = true) :
    ∀ (t : PartitionTree) (sids : List Nat) (cs : List (WordPred × Bool))
      (k5e : List (List Nat)) (out : List LeafObligation),
      collectObligationsAux dom nLeaves sids cs k5e t = some out →
      sids.contains sk.sid = true →
      cs.all (fun (p, want) => evalWordPred p sk.hShell sk.sid word == want) = true →
      let ob := routePartitionTreeAux sids cs k5e sk.hShell sk.sid word t
      ob ∈ out ∧
      wordInObligation dom sk sk.sid word ob = true ∧
      (∀ ob' ∈ out, wordInObligation dom sk sk.sid word ob' = true → ob' = ob) ∧
      (∀ lid, ob.kind = .active lid → lid < nLeaves) ∧
      (ob.kind = .cand ∨ ob.kind = .k5 →
        ∃ ws : List (List Nat), (.wordInSet ws, true) ∈ ob.constraints ∧ word ∈ ws) := by
  intro t
  induction t with
  | empty =>
    intro sids cs k5e out ho hs hc
    simp only [collectObligationsAux, Option.some.injEq] at ho
    subst ho
    refine ⟨List.mem_cons_self,
      by unfold wordInObligation routePartitionTreeAux; simp only [hbase, hs, hc, Bool.and_self],
      fun ob' hob' _ => by simpa [routePartitionTreeAux] using hob',
      fun _ h => (by cases h), fun h => (by rcases h with h | h <;> cases h)⟩
  | leaf lid =>
    intro sids cs k5e out ho hs hc
    unfold collectObligationsAux at ho
    split at ho
    · rename_i hlid
      simp only [Option.some.injEq] at ho
      subst ho
      refine ⟨List.mem_cons_self,
        by unfold wordInObligation routePartitionTreeAux; simp only [hbase, hs, hc, Bool.and_self],
        fun ob' hob' _ => by simpa [routePartitionTreeAux] using hob',
        fun lid' h => (by cases h; exact hlid), fun h => (by rcases h with h | h <;> cases h)⟩
    · cases ho
  | cand =>
    intro sids cs k5e out ho hs hc
    unfold collectObligationsAux at ho
    split at ho
    · rename_i hany
      simp only [Option.some.injEq] at ho
      subst ho
      refine ⟨List.mem_cons_self,
        by unfold wordInObligation routePartitionTreeAux; simp only [hbase, hs, hc, Bool.and_self],
        fun ob' hob' _ => by simpa [routePartitionTreeAux] using hob',
        fun _ h => (by cases h), fun _ => ?_⟩
      obtain ⟨⟨p, want⟩, hcmem, hmatch⟩ := List.any_eq_true.mp hany
      cases p with
      | wordInSet ws =>
        cases want with
        | false => simp at hmatch
        | true =>
          have hev := List.all_eq_true.mp hc (.wordInSet ws, true) hcmem
          simp only [evalWordPred, beq_true, List.contains_eq_mem, decide_eq_true_eq] at hev
          exact ⟨ws, hcmem, hev⟩
      | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 | skInSet _ | posGe _ _ =>
        simp at hmatch
    · cases ho
  | k5 =>
    intro sids cs k5e out ho hs hc
    unfold collectObligationsAux at ho
    split at ho
    · rename_i hany
      simp only [Option.some.injEq] at ho
      subst ho
      refine ⟨List.mem_cons_self,
        by unfold wordInObligation routePartitionTreeAux; simp only [hbase, hs, hc, Bool.and_self],
        fun ob' hob' _ => by simpa [routePartitionTreeAux] using hob',
        fun _ h => (by cases h), fun _ => ?_⟩
      obtain ⟨⟨p, want⟩, hcmem, hmatch⟩ := List.any_eq_true.mp hany
      cases p with
      | wordInSet ws =>
        cases want with
        | false => simp at hmatch
        | true =>
          have hev := List.all_eq_true.mp hc (.wordInSet ws, true) hcmem
          simp only [evalWordPred, beq_true, List.contains_eq_mem, decide_eq_true_eq] at hev
          exact ⟨ws, hcmem, hev⟩
      | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 | skInSet _ | posGe _ _ =>
        simp at hmatch
    · cases ho
  | split pred cT cF ihT ihF =>
    intro sids cs k5e out ho hs hc
    unfold collectObligationsAux at ho
    split at ho
    · cases ho
    · cases hpred : pred with
      | skInSet pset =>
        simp only [hpred] at ho
        cases hT : collectObligationsAux dom nLeaves (sids.filter fun s => pset.contains s) cs k5e cT with
        | none => rw [hT] at ho; cases ho
        | some oT =>
          cases hF : collectObligationsAux dom nLeaves (sids.filter fun s => !pset.contains s) cs k5e cF with
          | none => rw [hT, hF] at ho; cases ho
          | some oF =>
            rw [hT, hF] at ho; simp only [Option.some.injEq] at ho
            subst ho
            by_cases hsp : pset.contains sk.sid = true
            · have hsT : (sids.filter fun s => pset.contains s).contains sk.sid = true := by
                rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_filter]
                exact ⟨by simpa [List.contains_eq_mem] using hs, hsp⟩
              obtain ⟨hmem, hwin, huniq, hlid, hws⟩ := ihT _ cs k5e oT hT hsT hc
              have hrt : routePartitionTreeAux sids cs k5e sk.hShell sk.sid word (.split (.skInSet pset) cT cF) =
                  routePartitionTreeAux (sids.filter fun s => pset.contains s) cs k5e sk.hShell sk.sid word cT := by
                simp only [routePartitionTreeAux, hsp, ↓reduceIte]
              rw [hrt]
              refine ⟨List.mem_append_left oF hmem, hwin, ?_, hlid, hws⟩
              intro ob' hob' hwin'
              simp only [List.mem_append] at hob'
              rcases hob' with h1 | h2
              · exact huniq ob' h1 hwin'
              · exfalso
                have hsidIn := (wordInObligation_props hwin').2.2.2.2.2.2.1
                have hfilt := (collectObligationsAux_sub_constraints cF _ cs k5e oF hF ob' h2).1 sk.sid hsidIn
                have hneg := (List.mem_filter.mp hfilt).2
                simp only [hsp, Bool.not_true] at hneg; exact Bool.noConfusion hneg
            · have hspf : pset.contains sk.sid = false := Bool.eq_false_iff.mpr hsp
              have hsF : (sids.filter fun s => !pset.contains s).contains sk.sid = true := by
                rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_filter]
                exact ⟨by simpa [List.contains_eq_mem] using hs, by simp only [hspf, Bool.not_false]⟩
              obtain ⟨hmem, hwin, huniq, hlid, hws⟩ := ihF _ cs k5e oF hF hsF hc
              have hrt : routePartitionTreeAux sids cs k5e sk.hShell sk.sid word (.split (.skInSet pset) cT cF) =
                  routePartitionTreeAux (sids.filter fun s => !pset.contains s) cs k5e sk.hShell sk.sid word cF := by
                simp only [routePartitionTreeAux, hspf, Bool.false_eq_true, ↓reduceIte]
              rw [hrt]
              refine ⟨List.mem_append_right oT hmem, hwin, ?_, hlid, hws⟩
              intro ob' hob' hwin'
              simp only [List.mem_append] at hob'
              rcases hob' with h1 | h2
              · exfalso
                have hsidIn := (wordInObligation_props hwin').2.2.2.2.2.2.1
                have hfilt := (collectObligationsAux_sub_constraints cT _ cs k5e oT hT ob' h1).1 sk.sid hsidIn
                have hpos := (List.mem_filter.mp hfilt).2
                simp only [hspf] at hpos; exact Bool.noConfusion hpos
              · exact huniq ob' h2 hwin'
      | wordInSet ws =>
        simp only [hpred] at ho
        cases hT : collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, true)]) k5e cT with
        | none => rw [hT] at ho; cases ho
        | some oT =>
          cases hF : collectObligationsAux dom nLeaves sids (cs ++ [(.wordInSet ws, false)])
              (nextK5Excl cT ws k5e) cF with
          | none => rw [hT, hF] at ho; cases ho
          | some oF =>
            rw [hT, hF] at ho; simp only [Option.some.injEq] at ho; subst ho
            cases hev : evalWordPred (.wordInSet ws) sk.hShell sk.sid word with
            | true =>
              have hcT : (cs ++ [(WordPred.wordInSet ws, true)]).all
                  (fun (p, want) => evalWordPred p sk.hShell sk.sid word == want) = true := by
                simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hc, hev, beq_self_eq_true]
              obtain ⟨hmem, hwin, huniq, hlid, hws⟩ := ihT sids _ k5e oT hT hs hcT
              have hrt : routePartitionTreeAux sids cs k5e sk.hShell sk.sid word (.split (.wordInSet ws) cT cF) =
                  routePartitionTreeAux sids (cs ++ [(.wordInSet ws, true)]) k5e sk.hShell sk.sid word cT := by
                simp only [routePartitionTreeAux, hev, ↓reduceIte]
              rw [hrt]
              refine ⟨List.mem_append_left oF hmem, hwin, ?_, hlid, hws⟩
              intro ob' hob' hwin'
              simp only [List.mem_append] at hob'
              rcases hob' with h1 | h2
              · exact huniq ob' h1 hwin'
              · exfalso
                have hcmem := (collectObligationsAux_sub_constraints cF sids _ _ oF hF ob' h2).2
                  (.wordInSet ws, false) (by simp)
                have hceval := List.all_eq_true.mp (wordInObligation_props hwin').2.2.2.2.2.2.2 _ hcmem
                simp only [hev] at hceval; exact Bool.noConfusion hceval
            | false =>
              have hcF : (cs ++ [(WordPred.wordInSet ws, false)]).all
                  (fun (p, want) => evalWordPred p sk.hShell sk.sid word == want) = true := by
                simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hc, hev, beq_self_eq_true]
              obtain ⟨hmem, hwin, huniq, hlid, hws⟩ := ihF sids _ _ oF hF hs hcF
              have hrt : routePartitionTreeAux sids cs k5e sk.hShell sk.sid word (.split (.wordInSet ws) cT cF) =
                  routePartitionTreeAux sids (cs ++ [(.wordInSet ws, false)]) (nextK5Excl cT ws k5e)
                    sk.hShell sk.sid word cF := by
                simp only [routePartitionTreeAux, hev, Bool.false_eq_true, ↓reduceIte]
              rw [hrt]
              refine ⟨List.mem_append_right oT hmem, hwin, ?_, hlid, hws⟩
              intro ob' hob' hwin'
              simp only [List.mem_append] at hob'
              rcases hob' with h1 | h2
              · exfalso
                have hcmem := (collectObligationsAux_sub_constraints cT sids _ k5e oT hT ob' h1).2
                  (.wordInSet ws, true) (by simp)
                have hceval := List.all_eq_true.mp (wordInObligation_props hwin').2.2.2.2.2.2.2 _ hcmem
                simp only [hev] at hceval; exact Bool.noConfusion hceval
              · exact huniq ob' h2 hwin'
      | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 | posGe _ _ =>
        simp only [hpred] at ho
        cases hT : collectObligationsAux dom nLeaves sids (cs ++ [(pred, true)]) k5e cT with
        | none => simp only [hpred] at hT; simp only [hT] at ho; cases ho
        | some oT =>
          cases hF : collectObligationsAux dom nLeaves sids (cs ++ [(pred, false)]) k5e cF with
          | none => simp only [hpred] at hT hF; simp only [hT, hF] at ho; cases ho
          | some oF =>
            simp only [hpred] at hT hF; simp only [hT, hF, Option.some.injEq] at ho; subst ho
            cases hev : evalWordPred pred sk.hShell sk.sid word with
            | true =>
              simp only [hpred] at hev
              have hcT : (cs ++ [(pred, true)]).all
                  (fun (p, want) => evalWordPred p sk.hShell sk.sid word == want) = true := by
                simp [List.all_append, hc, hpred, hev]
              simp only [hpred] at hcT
              obtain ⟨hmem, hwin, huniq, hlid, hws⟩ := ihT sids _ k5e oT hT hs hcT
              have hrt : routePartitionTreeAux sids cs k5e sk.hShell sk.sid word (.split pred cT cF) =
                  routePartitionTreeAux sids (cs ++ [(pred, true)]) k5e sk.hShell sk.sid word cT := by
                simp only [hpred] at hev ⊢
                simp [routePartitionTreeAux, hev]
              simp only [hpred] at hrt
              rw [hrt]
              refine ⟨List.mem_append_left oF hmem, hwin, ?_, hlid, hws⟩
              intro ob' hob' hwin'
              simp only [List.mem_append] at hob'
              rcases hob' with h1 | h2
              · exact huniq ob' h1 hwin'
              · exfalso
                have hcmem := (collectObligationsAux_sub_constraints cF sids _ k5e oF hF ob' h2).2
                  (pred, false) (by simp [hpred])
                have hceval := List.all_eq_true.mp (wordInObligation_props hwin').2.2.2.2.2.2.2 _ hcmem
                simp [hpred, hev] at hceval
            | false =>
              simp only [hpred] at hev
              have hcF : (cs ++ [(pred, false)]).all
                  (fun (p, want) => evalWordPred p sk.hShell sk.sid word == want) = true := by
                simp [List.all_append, hc, hpred, hev]
              simp only [hpred] at hcF
              obtain ⟨hmem, hwin, huniq, hlid, hws⟩ := ihF sids _ k5e oF hF hs hcF
              have hrt : routePartitionTreeAux sids cs k5e sk.hShell sk.sid word (.split pred cT cF) =
                  routePartitionTreeAux sids (cs ++ [(pred, false)]) k5e sk.hShell sk.sid word cF := by
                simp only [hpred] at hev ⊢
                simp [routePartitionTreeAux, hev]
              simp only [hpred] at hrt
              rw [hrt]
              refine ⟨List.mem_append_right oT hmem, hwin, ?_, hlid, hws⟩
              intro ob' hob' hwin'
              simp only [List.mem_append] at hob'
              rcases hob' with h1 | h2
              · exfalso
                have hcmem := (collectObligationsAux_sub_constraints cT sids _ k5e oT hT ob' h1).2
                  (pred, true) (by simp [hpred])
                have hceval := List.all_eq_true.mp (wordInObligation_props hwin').2.2.2.2.2.2.2 _ hcmem
                simp [hpred, hev] at hceval
              · exact huniq ob' h2 hwin'

/-- **Master Deterministic `PartitionTree` Split Completeness & Uniqueness Theorem**:
on any validated `PartitionTree`, routing `(sk, word)` via `routePartitionTree` lands on
the UNIQUE leaf obligation `ob ∈ obs` matching `(sk.sid, word)`, with bounded active leaf ID
and explicit `wordInSet` ancestor witness on `CAND`/`K5` leaves. -/
theorem routePartitionTree_complete_unique
    {dom : DomainSpec} {nLeaves : Nat} {tree : PartitionTree} {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    {sk : SkelMeta} {word : List Nat}
    (hbase : wordInBaseDomain dom sk sk.sid word = true) :
    let ob := routePartitionTree dom sk word tree
    ob ∈ obs ∧
    wordInObligation dom sk sk.sid word ob = true ∧
    (∀ ob' ∈ obs, wordInObligation dom sk sk.sid word ob' = true ↔ ob' = ob) ∧
    (∀ lid, ob.kind = .active lid → lid < nLeaves) ∧
    (ob.kind = .cand ∨ ob.kind = .k5 →
      ∃ ws : List (List Nat), (.wordInSet ws, true) ∈ ob.constraints ∧ word ∈ ws) := by
  unfold validatePartitionTree at hVal
  split at hVal
  · cases hVal
  · cases hcol : collectObligationsAux dom nLeaves dom.sids [] [] tree with
    | none => simp [hcol] at hVal
    | some rawObs =>
      simp only [hcol] at hVal
      split at hVal
      · simp only [Option.some.injEq] at hVal
        subst hVal
        have hsidMem : dom.sids.contains sk.sid = true := by
          unfold wordInBaseDomain at hbase
          simp only [Bool.and_eq_true] at hbase
          exact hbase.1.1.1.1.1.1.1
        obtain ⟨hmem, hwin, huniq, hlid, hws⟩ :=
          routePartitionTreeAux_complete_unique hbase tree dom.sids [] [] rawObs hcol hsidMem rfl
        exact ⟨hmem, hwin, fun ob' hob' => ⟨huniq ob' hob', fun heq => heq ▸ hwin⟩, hlid, hws⟩
      · cases hVal

/-- Tagged non-empty leaf outcome produced by deterministically routing raw `D` down
a validated `PartitionTree` whose `EMPTY` leaves are all certified empty. -/
inductive PartitionTreeLeafOutcome (dom : DomainSpec) (nLeaves : Nat)
    (obs : List LeafObligation) (sk : SkelMeta) (word : List Nat) : Type where
  | active (lid : Nat) (ob : LeafObligation)
      (hlid : lid < nLeaves) (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
      (hwin : wordInObligation dom sk sk.sid word ob = true)
  | cand (ob : LeafObligation) (ws : List (List Nat))
      (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
      (hwin : wordInObligation dom sk sk.sid word ob = true)
      (hws : (.wordInSet ws, true) ∈ ob.constraints ∧ word ∈ ws)
  | k5 (ob : LeafObligation) (ws : List (List Nat))
      (hobMem : ob ∈ obs) (hkind : ob.kind = .k5)
      (hwin : wordInObligation dom sk sk.sid word ob = true)
      (hws : (.wordInSet ws, true) ∈ ob.constraints ∧ word ∈ ws)

/-- **Deterministic Routing of Raw `D` (`CoreBlockCover D`) Down `PartitionTree`**:
constructs `emb:= physicalSkeletonEmbedding_of_cover ...`, walks `tree` deterministically,
automatically refutes `.empty` via `checkAllEmptyLeaves = true`, and returns the exact
`PartitionTreeLeafOutcome` (`active lid`, `cand ws`, or `k5 ws`). -/
noncomputable def routePartitionTree_of_coreBlockCover
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat}
    {tree : PartitionTree} {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hN : D.m = dom.nTarget) (hB : D.B = dom.B)
    (hK : shellCount D = dom.K) (hD : deepCount D = dom.d)
    (hGMax : maxFanDegree D ≤ dom.gMax)
    (hRegime : match dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (shift : Nat) (mirror : Bool)
    (sk : SkelMeta) (hskMem : sk ∈ skels.toList) (hSidInDom : sk.sid ∈ dom.sids)
    (hKPos : 0 < dom.K)
    (hHShell : sk.hShell = extractedHShell D
      (dihedralShellRing D hKPos
        (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) shift mirror))
    (hEarSpec : ∀ fm ∈ sk.earTips, fm < dom.K ∧ sk.hShell.getD fm 0 = 2) :
    PartitionTreeLeafOutcome dom nLeaves obs sk
      (extractedShellWord D
        (dihedralShellRing D hKPos
          (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
          shift mirror)) := by
  let emb := physicalSkeletonEmbedding_of_cover D hT hCore hClean hN hB hK hD hGMax
    hRegime shift mirror sk hskMem hSidInDom hKPos hHShell hEarSpec
  have hbase : wordInBaseDomain dom sk sk.sid (extractedShellWord D emb.ring) = true := emb.inBaseDomain
  obtain ⟨hmem, hwin, _, hlid, hws⟩ := routePartitionTree_complete_unique hVal hbase
  let ob := routePartitionTree dom sk (extractedShellWord D emb.ring) tree
  match hkind : ob.kind with
  | .active lid =>
      exact .active lid ob (hlid lid hkind) hmem hkind hwin
  | .empty =>
      exfalso
      have he := List.all_eq_true.mp hEmptyOk ob hmem
      simp only [hkind] at he
      exact checkEmptyObligation_sound he hSkUniq hskMem hwin
  | .cand =>
      have hex := hws (Or.inl hkind)
      exact .cand ob (Classical.choose hex) hmem hkind hwin (Classical.choose_spec hex)
  | .k5 =>
      have hex := hws (Or.inr hkind)
      exact .k5 ob (Classical.choose hex) hmem hkind hwin (Classical.choose_spec hex)

/-- Compatibility certificate showing that a `FixedSkeletonDP` leaf filter `spec`
is satisfied by every word in `PartitionTree` obligation `ob` on skeleton `sk`
(handling `PRED_POS_GE = 9`, `regime`, `earTips`, and all nine `WordPred` splits). -/
structure DPFilterCompatibleWithObligation (dom : DomainSpec) (sk : SkelMeta)
    (ob : LeafObligation) (spec : DPFilterSpec) : Prop where
  hK : spec.K = dom.K
  hB0 : spec.B0 = dom.B
  hC2False : spec.c2Flag = false
  hGLo : spec.gLo ≤ regimeMinG dom.regime
  hGHi : dom.gMax ≤ spec.gHi
  hIsOrd : ∀ i < dom.K, spec.isOrd.getD i false = (sk.hShell.getD i 0 == 3)
  hPosLo : ∀ i < dom.K,
    spec.posLo.getD i spec.gLo ≤ (tightenPosBounds dom sk ob.constraints).1.getD i 0
  hPosHi : ∀ i < dom.K,
    (tightenPosBounds dom sk ob.constraints).2.getD i 0 ≤ spec.posHi.getD i spec.gHi
  hReqHasZero : ∀ want, spec.reqHasZero = some want →
    (.hasZero, want) ∈ ob.constraints ∨
    (want = false ∧ dom.regime = .bh) ∨
    (want = true ∧ dom.regime = .z)
  hReqDegS5 : ∀ want, spec.reqDegS5 = some want → (.degS5, want) ∈ ob.constraints
  hReqNonportZ : ∀ want, spec.reqNonportZ = some want → (.hasNonportZ, want) ∈ ob.constraints
  hReqMaxG2 : ∀ want, spec.reqMaxG2 = some want → (.br1MaxG2, want) ∈ ob.constraints
  hReqNoOrd00 : ∀ want, spec.reqNoOrd00 = some want → (.noOrd00, want) ∈ ob.constraints
  hReqNoOrd000 : ∀ want, spec.reqNoOrd000 = some want → (.noOrd000, want) ∈ ob.constraints
  hExcl : ∀ w ∈ spec.exclWords,
    w.length = dom.K ∧ ∃ ws : List (List Nat), (.wordInSet ws, false) ∈ ob.constraints ∧ w ∈ ws

/-- **Automatic Translation from `PartitionTree` `wordInObligation` into `WordMatchesDPFilter`**:
every word satisfying `wordInObligation dom sk sk.sid word ob = true` on a compatible
leaf filter `spec` unconditionally satisfies `WordMatchesDPFilter spec word none`. -/
theorem wordMatchesDPFilter_of_wordInObligation
    {dom : DomainSpec} {sk : SkelMeta} {ob : LeafObligation} {spec : DPFilterSpec}
    {word : List Nat} (hKPos : 0 < dom.K)
    (hwin : wordInObligation dom sk sk.sid word ob = true)
    (hComp : DPFilterCompatibleWithObligation dom sk ob spec) :
    WordMatchesDPFilter spec word none := by
  obtain ⟨_, hWLen, hWSum, hWMax, _, hReg, _, hCons⟩ := wordInObligation_props hwin
  obtain ⟨_, _, hBox⟩ := tightenPosBounds_sound hwin
  have hElemLe (i : Nat) (hi : i < dom.K) : word.getD i 0 ≤ dom.gMax := by
    have hlt : i < word.length := by omega
    have hmem : word.getD i 0 ∈ word := by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ hmem)
  have hElemGe (i : Nat) (hi : i < dom.K) : regimeMinG dom.regime ≤ word.getD i 0 := by
    cases hr : dom.regime with
    | all | z => exact Nat.zero_le _
    | bh =>
      simp only [hr, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
      have hlt : i < word.length := by omega
      have hmem : word.getD i 0 ∈ word := by
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hne : word.getD i 0 ≠ 0 := fun hz => hReg (hz ▸ hmem)
      simp only [regimeMinG]; omega
  have hEvalCons (p : WordPred) (want : Bool) (hmem : (p, want) ∈ ob.constraints) :
      evalWordPred p sk.hShell sk.sid word = want :=
    beq_iff_eq.mp (List.all_eq_true.mp hCons (p, want) hmem)
  refine
    { hLen := hWLen.trans hComp.hK.symm
      hPos := fun i hi => ?_
      hCapAndSum := ⟨hComp.hC2False, hWSum.trans hComp.hB0.symm⟩
      hReqHasZero := fun want hreq => ?_
      hReqDegS5 := fun want hreq => ?_
      hReqNonportZ := fun want hreq => ?_
      hReqMaxG2 := fun want hreq => ?_
      hReqNoOrd00 := fun want hreq => ?_
      hReqNoOrd000 := fun want hreq => ?_
      hExcl := fun w hw ⟨hlen, htake⟩ => ?_ }
  · have hiD : i < dom.K := hComp.hK ▸ hi
    obtain ⟨hbLo, hbHi⟩ := hBox i hiD
    unfold k301PosAllowed
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨⟨le_trans hComp.hGLo (hElemGe i hiD), le_trans (hElemLe i hiD) hComp.hGHi⟩,
      le_trans (hComp.hPosLo i hiD) hbLo⟩, le_trans hbHi (hComp.hPosHi i hiD)⟩, ?_⟩
    by_cases hreq : spec.reqNonportZ = some false
    · by_cases hord : spec.isOrd.getD i false = true
      · left; left
        have hcm := hComp.hReqNonportZ false hreq
        have hev := hEvalCons .hasNonportZ false hcm
        simp only [evalWordPred, List.any_eq_false, List.mem_range, Bool.and_eq_true,
          beq_iff_eq, not_and] at hev
        have h3 : sk.hShell.getD i 0 = 3 := by
          have := hComp.hIsOrd i hiD; rw [hord] at this; exact beq_iff_eq.mp this.symm
        exact hev i (by omega) h3
      · right; exact Bool.eq_false_iff.mpr hord
    · left; right; exact hreq
  · have hKeq : spec.K = dom.K := hComp.hK
    have hiff0 : (∃ i < spec.K, word.getD i 0 = 0) ↔ word.contains 0 = true := by
      rw [List.contains_eq_mem, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, hz⟩
        have hlt : i < word.length := by omega
        have hmem : word.getD i 0 ∈ word := by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        exact hz ▸ hmem
      · intro hmem
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        refine ⟨i, by omega, ?_⟩
        simp [List.getD, List.getElem?_eq_getElem hi, hget]
    rw [hiff0]
    rcases hComp.hReqHasZero want hreq with hcm | ⟨rfl, hbh⟩ | ⟨rfl, hz⟩
    · have hev := hEvalCons .hasZero want hcm
      simp only [evalWordPred] at hev
      rw [hev]
    · simp only [hbh, Bool.not_eq_true'] at hReg
      rw [hReg]
    · simp only [hz] at hReg
      rw [hReg]
  · have hev := hEvalCons .degS5 want (hComp.hReqDegS5 want hreq)
    simp only [evalWordPred, hWLen] at hev
    rw [← hev, List.any_eq_true]
    constructor
    · rintro ⟨i, hi, ho, hg⟩
      have hiD : i < dom.K := hComp.hK ▸ hi
      refine ⟨i, List.mem_range.mpr hiD, ?_⟩
      have h3 := hComp.hIsOrd i hiD
      rw [ho] at h3
      rw [h3.symm, hg]; rfl
    · rintro ⟨i, hi, hcond⟩
      have hiD := List.mem_range.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      refine ⟨i, hComp.hK.symm ▸ hiD, ?_, hcond.2⟩
      rw [hComp.hIsOrd i hiD, hcond.1]; rfl
  · have hev := hEvalCons .hasNonportZ want (hComp.hReqNonportZ want hreq)
    simp only [evalWordPred, hWLen] at hev
    rw [← hev, List.any_eq_true]
    constructor
    · rintro ⟨i, hi, ho, hg⟩
      have hiD : i < dom.K := hComp.hK ▸ hi
      refine ⟨i, List.mem_range.mpr hiD, ?_⟩
      have h3 := hComp.hIsOrd i hiD
      rw [ho] at h3
      rw [h3.symm, hg]; rfl
    · rintro ⟨i, hi, hcond⟩
      have hiD := List.mem_range.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      refine ⟨i, hComp.hK.symm ▸ hiD, ?_, hcond.2⟩
      rw [hComp.hIsOrd i hiD, hcond.1]; rfl
  · have hKeq : spec.K = dom.K := hComp.hK
    have hev := hEvalCons .br1MaxG2 want (hComp.hReqMaxG2 want hreq)
    simp only [evalWordPred] at hev
    rw [← hev, List.all_eq_true]
    constructor
    · intro h g hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      have hiS : i < spec.K := by omega
      have hle := h i hiS
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hle
      exact decide_eq_true hle
    · intro h i hi
      have hiW : i < word.length := by omega
      have hmem : word.getD i 0 ∈ word := by
        simp only [List.getD, List.getElem?_eq_getElem hiW, Option.getD_some]
        exact List.getElem_mem hiW
      exact of_decide_eq_true (h _ hmem)
  · have hev := hEvalCons .noOrd00 want (hComp.hReqNoOrd00 want hreq)
    have hKne : (dom.K == 0) = false := by cases hk : dom.K with | zero => omega | succ _ => rfl
    simp only [evalWordPred, hWLen, hKne, Bool.false_eq_true, ↓reduceIte] at hev
    rw [← hev, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
    constructor
    · intro hnot ⟨i, hi, hcond⟩
      have hiD := List.mem_range.mp hi
      have hjD : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hget1 : word.getD i 1 = word.getD i 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show i < word.length by omega)]
      have hget2 : word.getD ((i + 1) % dom.K) 1 = word.getD ((i + 1) % dom.K) 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show (i + 1) % dom.K < word.length by omega)]
      rw [hget1, hget2] at hcond
      apply hnot
      refine ⟨i, hComp.hK.symm ▸ hiD, hcond.1.1.1, by rw [hComp.hIsOrd i hiD, hcond.1.2]; rfl,
        by rw [hComp.hK]; exact hcond.1.1.2, by rw [hComp.hK, hComp.hIsOrd _ hjD, hcond.2]; rfl⟩
    · intro hnot ⟨i, hi, hg1, ho1, hg2, ho2⟩
      have hiD : i < dom.K := hComp.hK ▸ hi
      have hjD : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      rw [hComp.hK] at hg2 ho2
      apply hnot
      refine ⟨i, List.mem_range.mpr hiD, ?_⟩
      have hget1 : word.getD i 1 = word.getD i 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show i < word.length by omega)]
      have hget2 : word.getD ((i + 1) % dom.K) 1 = word.getD ((i + 1) % dom.K) 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show (i + 1) % dom.K < word.length by omega)]
      have h3i : (sk.hShell.getD i 0 == 3) = true := by rw [← hComp.hIsOrd i hiD]; exact ho1
      have h3j : (sk.hShell.getD ((i + 1) % dom.K) 0 == 3) = true := by
        rw [← hComp.hIsOrd _ hjD]; exact ho2
      rw [hget1, hget2, hg1, hg2, h3i, h3j]; rfl
  · have hev := hEvalCons .noOrd000 want (hComp.hReqNoOrd000 want hreq)
    have hKne : (dom.K == 0) = false := by cases hk : dom.K with | zero => omega | succ _ => rfl
    simp only [evalWordPred, hWLen, hKne, Bool.false_eq_true, ↓reduceIte] at hev
    rw [← hev, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
    constructor
    · intro hnot ⟨i, hi, hcond⟩
      have hiD := List.mem_range.mp hi
      have hjD : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hkD : (i + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hget1 : word.getD i 1 = word.getD i 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show i < word.length by omega)]
      have hget2 : word.getD ((i + 1) % dom.K) 1 = word.getD ((i + 1) % dom.K) 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show (i + 1) % dom.K < word.length by omega)]
      have hget3 : word.getD ((i + 2) % dom.K) 1 = word.getD ((i + 2) % dom.K) 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show (i + 2) % dom.K < word.length by omega)]
      rw [hget1, hget2, hget3] at hcond
      apply hnot
      refine ⟨i, hComp.hK.symm ▸ hiD, hcond.1.1.1.1.1,
        by rw [hComp.hIsOrd i hiD, hcond.1.1.2]; rfl,
        by rw [hComp.hK]; exact hcond.1.1.1.1.2,
        by rw [hComp.hK, hComp.hIsOrd _ hjD, hcond.1.2]; rfl,
        by rw [hComp.hK]; exact hcond.1.1.1.2,
        by rw [hComp.hK, hComp.hIsOrd _ hkD, hcond.2]; rfl⟩
    · intro hnot ⟨i, hi, hg1, ho1, hg2, ho2, hg3, ho3⟩
      have hiD : i < dom.K := hComp.hK ▸ hi
      have hjD : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hkD : (i + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
      rw [hComp.hK] at hg2 ho2 hg3 ho3
      apply hnot
      refine ⟨i, List.mem_range.mpr hiD, ?_⟩
      have hget1 : word.getD i 1 = word.getD i 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show i < word.length by omega)]
      have hget2 : word.getD ((i + 1) % dom.K) 1 = word.getD ((i + 1) % dom.K) 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show (i + 1) % dom.K < word.length by omega)]
      have hget3 : word.getD ((i + 2) % dom.K) 1 = word.getD ((i + 2) % dom.K) 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show (i + 2) % dom.K < word.length by omega)]
      have h3i : (sk.hShell.getD i 0 == 3) = true := by rw [← hComp.hIsOrd i hiD]; exact ho1
      have h3j : (sk.hShell.getD ((i + 1) % dom.K) 0 == 3) = true := by
        rw [← hComp.hIsOrd _ hjD]; exact ho2
      have h3k : (sk.hShell.getD ((i + 2) % dom.K) 0 == 3) = true := by
        rw [← hComp.hIsOrd _ hkD]; exact ho3
      rw [hget1, hget2, hget3, hg1, hg2, hg3, h3i, h3j, h3k]; rfl
  · obtain ⟨hweq, ws, hcm, hmem⟩ := hComp.hExcl w hw
    have hev := hEvalCons (.wordInSet ws) false hcm
    simp only [evalWordPred, List.contains_eq_mem, decide_eq_false_iff_not] at hev
    have hwe : w = word := by
      rw [← htake, hComp.hK, ← hweq, List.take_length]
    exact hev (hwe ▸ hmem)

/-! ### Section 4: `PhysLeaf` Triangulation Enumeration Completeness & General-Rotation Closure -/

/-- Extract the ordered vertex triple `(a, b, c)` from a 3-corner `PhysWordTri` face array. -/
def physTriFaceTriple (fc : Array (Nat × Nat × Int)) : TriFace :=
  ((fc.getD 0 (0, 0, 0)).1, (fc.getD 1 (0, 0, 0)).1, (fc.getD 2 (0, 0, 0)).1)

/-- Computable unordered-pair equality check on vertex index pairs. -/
def sameUnorderedPair (p q : Nat × Nat) : Bool :=
  (p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1)

theorem sameUnorderedPair_sound {p q : Nat × Nat} (h : sameUnorderedPair p q = true) :
    p = q ∨ p = (q.2, q.1) := by
  unfold sameUnorderedPair at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact Prod.ext h1 h2
  · right; exact Prod.ext h1 h2

/-- Computable unordered-triple equality check across all 6 permutations of a `TriFace`. -/
def sameUnorderedTriple (t1 t2 : TriFace) : Bool :=
  let (a, b, c) := t1
  let (x, y, z) := t2
  (a == x && b == y && c == z) ||
  (a == x && b == z && c == y) ||
  (a == y && b == x && c == z) ||
  (a == y && b == z && c == x) ||
  (a == z && b == x && c == y) ||
  (a == z && b == y && c == x)

theorem sameUnorderedTriple_sound {α : Type*} [DecidableEq α] (g : Nat → α)
    {t1 t2 : TriFace} (h : sameUnorderedTriple t1 t2 = true) :
    ({g t1.1, g t1.2.1, g t1.2.2} : Finset α) = {g t2.1, g t2.2.1, g t2.2.2} := by
  rcases t1 with ⟨a, b, c⟩
  rcases t2 with ⟨x, y, z⟩
  unfold sameUnorderedTriple at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) <;>
    ext u <;> simp <;> tauto

/-- Computable extraction of canonical physical-edge endpoints `(u, v)` for each
`ei < tri.nEdges` from `tri.bndEdges` and `tri.faces` (where corner `(a, e_bc, _)`
is opposite the edge `(b, c)`). -/
def physTriEdgeEndpoints (tri : PhysWordTri) : Array (Nat × Nat) :=
  let init : Array (Nat × Nat) := (List.range tri.nEdges).toArray.map fun _ => (0, 0)
  let ep1 := tri.faces.toList.foldl (fun ep fc =>
    if fc.size == 3 then
      let (a, e0, _) := fc.getD 0 (0, 0, 0)
      let (b, e1, _) := fc.getD 1 (0, 0, 0)
      let (c, e2, _) := fc.getD 2 (0, 0, 0)
      let ep := if e0 < ep.size then ep.set! e0 (b, c) else ep
      let ep := if e1 < ep.size then ep.set! e1 (c, a) else ep
      if e2 < ep.size then ep.set! e2 (a, b) else ep
    else ep) init
  tri.bndEdges.toList.foldl (fun ep (oi, oj, ei) =>
    if ei < ep.size then ep.set! ei (oi, oj) else ep) ep1

/-- Computable incidence check verifying that `physTriEdgeEndpoints tri` assigns consistent
in-range endpoints to every face opposite edge `(b,c), (c,a), (a,b)` and every consecutive
boundary edge `(j, (j + 1) % tri.B, ei)`. -/
def checkPhysTriEdgeIncidence (tri : PhysWordTri) : Bool :=
  let ep := physTriEdgeEndpoints tri
  decide (0 < tri.nVerts) &&
  decide (0 < tri.B) &&
  (ep.size == tri.nEdges) &&
  (tri.bndEdges.size == tri.B) &&
  (List.range tri.nEdges).all (fun ei =>
    let (u, v) := ep.getD ei (0, 0)
    decide (u < tri.nVerts) && decide (v < tri.nVerts)) &&
  tri.faces.toList.all (fun fc =>
    (fc.size == 3) &&
    let (a, e0, _) := fc.getD 0 (0, 0, 0)
    let (b, e1, _) := fc.getD 1 (0, 0, 0)
    let (c, e2, _) := fc.getD 2 (0, 0, 0)
    decide (a < tri.nVerts) && decide (b < tri.nVerts) && decide (c < tri.nVerts) &&
    decide (e0 < tri.nEdges) && decide (e1 < tri.nEdges) && decide (e2 < tri.nEdges) &&
    sameUnorderedPair (ep.getD e0 (0, 0)) (b, c) &&
    sameUnorderedPair (ep.getD e1 (0, 0)) (c, a) &&
    sameUnorderedPair (ep.getD e2 (0, 0)) (a, b)) &&
  (List.range tri.B).all (fun j =>
    let (oi, oj, ei) := tri.bndEdges.getD j (0, 0, 0)
    (oi == j) && (oj == (j + 1) % tri.B) && decide (ei < tri.nEdges) &&
    sameUnorderedPair (ep.getD ei (0, 0)) (j, (j + 1) % tri.B))

/-- Computable check that every `K1` face in `k1Faces` appears (as an unordered vertex triple)
among the faces of `tri: PhysWordTri`. -/
def checkPhysTriMatchesK1Faces (tri : PhysWordTri) (k1Faces : Array TriFace) : Bool :=
  k1Faces.toList.all fun kf =>
    tri.faces.toList.any fun fc =>
      (fc.size == 3) && sameUnorderedTriple (physTriFaceTriple fc) kf

theorem checkPhysTriEdgeIncidence_props {tri : PhysWordTri}
    (h : checkPhysTriEdgeIncidence tri = true) :
    let ep := physTriEdgeEndpoints tri
    0 < tri.nVerts ∧ 0 < tri.B ∧ ep.size = tri.nEdges ∧ tri.bndEdges.size = tri.B ∧
    (∀ ei < tri.nEdges, (ep.getD ei (0, 0)).1 < tri.nVerts ∧ (ep.getD ei (0, 0)).2 < tri.nVerts) ∧
    (∀ fc ∈ tri.faces.toList,
      fc.size = 3 ∧
      let (a, e0, _) := fc.getD 0 (0, 0, 0)
      let (b, e1, _) := fc.getD 1 (0, 0, 0)
      let (c, e2, _) := fc.getD 2 (0, 0, 0)
      a < tri.nVerts ∧ b < tri.nVerts ∧ c < tri.nVerts ∧
      e0 < tri.nEdges ∧ e1 < tri.nEdges ∧ e2 < tri.nEdges ∧
      sameUnorderedPair (ep.getD e0 (0, 0)) (b, c) = true ∧
      sameUnorderedPair (ep.getD e1 (0, 0)) (c, a) = true ∧
      sameUnorderedPair (ep.getD e2 (0, 0)) (a, b) = true) ∧
    (∀ j < tri.B,
      let (oi, oj, ei) := tri.bndEdges.getD j (0, 0, 0)
      oi = j ∧ oj = (j + 1) % tri.B ∧ ei < tri.nEdges ∧
      sameUnorderedPair (ep.getD ei (0, 0)) (j, (j + 1) % tri.B) = true) := by
  unfold checkPhysTriEdgeIncidence at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hNpos, hBpos⟩, hepSz⟩, hBsz⟩, hepLt⟩, hFaces⟩, hBnds⟩
  refine ⟨hNpos, hBpos, hepSz, hBsz, fun ei hei => hepLt ei hei, fun fc hfc => ?_, fun j hj => ?_⟩
  · have hf := hFaces fc hfc
    rcases hf with ⟨hsz, ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, he0⟩, he1⟩, he2⟩, hp0⟩, hp1⟩, hp2⟩⟩
    exact ⟨hsz, ha, hb, hc, he0, he1, he2, hp0, hp1, hp2⟩
  · have hb := hBnds j hj
    rcases hb with ⟨⟨⟨hoi, hoj⟩, hei⟩, hp⟩
    exact ⟨hoi, hoj, hei, hp⟩

theorem checkPhysTriEdgeIncidence_validIdx {tri : PhysWordTri}
    (h : checkPhysTriEdgeIncidence tri = true) :
    (∀ fc ∈ tri.faces.toList, ∀ c ∈ fc.toList, c.2.1 < tri.nEdges) ∧
    (∀ b ∈ tri.bndEdges.toList, b.2.2 < tri.nEdges) := by
  obtain ⟨_, _, _, hBsz, _, hFaces, hBnds⟩ := checkPhysTriEdgeIncidence_props h
  refine ⟨fun fc hfc c hc => ?_, fun b hb => ?_⟩
  · obtain ⟨hsz, _, _, _, he0, he1, he2, _, _, _⟩ := hFaces fc hfc
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    have hidx3 : idx < 3 := by simpa [hsz] using hidx
    have hget : fc.toList[idx]'hidx = fc.getD idx (0, 0, 0) := by
      simp [Array.getD, show idx < fc.size by omega]
    rw [hget]
    have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]; exact he0
    · rw [h1]; exact he1
    · rw [h2]; exact he2
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hjB : j < tri.B := by simpa [hBsz] using hj
    have hget : tri.bndEdges.toList[j]'hj = tri.bndEdges.getD j (0, 0, 0) := by
      simp [Array.getD, show j < tri.bndEdges.size by omega]
    rw [hget]
    exact (hBnds j hjB).2.2.1

/-- **Direct `PhysLeaf` Enumeration Completeness Predicate**:
specifies that `cert.words` contains a triangulation matching `(sid, word, k1Faces)`
with consistent physical-edge endpoint incidence. -/
def PhysLeafWordComplete (cert : PhysLeafCert)
    (sid : Nat) (word : List Nat) (k1Faces : Array TriFace) : Prop :=
  ∃ (wordIdx : Nat) (_hLt : wordIdx < cert.words.size),
    let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    tri.sid = sid ∧
    tri.word = word ∧
    checkPhysTriEdgeIncidence tri = true ∧
    checkPhysTriMatchesK1Faces tri k1Faces = true

/-! #### Cyclic Boundary-Rotation Equiv & General-Rotation `PhysLeaf` Conservation -/

theorem ownerStep_next {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (rot : Nat) (j : Fin D.B) :
    D.boundary.next (ownerStep D rot j) = ownerStep D rot (D.boundary.next j) := by
  unfold ownerStep
  exact (Function.iterate_succ_apply' D.boundary.next rot j).symm.trans
    (Function.iterate_succ_apply D.boundary.next rot j)

theorem ownerStep_prev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (rot : Nat) (j : Fin D.B) :
    ownerPrev D (ownerStep D rot j) = ownerStep D rot (ownerPrev D j) := by
  have h1 : D.boundary.next (ownerStep D rot (ownerPrev D j)) = ownerStep D rot j := by
    rw [ownerStep_next, ownerNext_ownerPrev]
  rw [← h1, ownerPrev_ownerNext]

theorem ownerStep_zero_mod {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {rot : Nat} (h0 : rot % D.B = 0) (j : Fin D.B) :
    ownerStep D rot j = j := by
  apply Fin.ext
  rw [ownerStep_val, Nat.add_mod, h0, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]

/-- Bijection `j ↦ ownerStep D rot j` on boundary indices `Fin D.B`. -/
noncomputable def ownerStepEquiv {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (rot : Nat) :
    Fin D.B ≃ Fin D.B where
  toFun := ownerStep D rot
  invFun := ownerStep D (D.B - rot % D.B)
  left_inv j := by
    apply Fin.ext
    have hBpos : 0 < D.B := D.boundary.count_pos
    have h1 : rot % D.B ≤ rot := Nat.mod_le rot D.B
    have h2 : rot % D.B < D.B := Nat.mod_lt rot hBpos
    have hsub : rot - rot % D.B = D.B * (rot / D.B) := by
      have hdiv := Nat.div_add_mod rot D.B; omega
    rw [ownerStep_val, ownerStep_val, Nat.mod_add_mod,
      show j.val + rot + (D.B - rot % D.B) = j.val + (rot - rot % D.B) + D.B by omega,
      Nat.add_mod_right, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  right_inv j := by
    apply Fin.ext
    have hBpos : 0 < D.B := D.boundary.count_pos
    have h1 : rot % D.B ≤ rot := Nat.mod_le rot D.B
    have h2 : rot % D.B < D.B := Nat.mod_lt rot hBpos
    have hsub : rot - rot % D.B = D.B * (rot / D.B) := by
      have hdiv := Nat.div_add_mod rot D.B; omega
    rw [ownerStep_val, ownerStep_val, Nat.mod_add_mod,
      show j.val + (D.B - rot % D.B) + rot = j.val + (rot - rot % D.B) + D.B by omega,
      Nat.add_mod_right, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-- General-rotation boundary-edge weight for a `7 N - 5` direct-price vector `pvec`:
evaluates `tri.bndEdges[j]` and boundary-slot prices `(j, (j+1)%B)` on physical
boundary edge `k:= ownerStep D rot j`. Agrees identically with `physTriBndWeight`
whenever `rot % D.B = 0`. -/
noncomputable def physTriBndWeightShifted {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (den : Int) (tri : PhysWordTri) (pvec : Array Int) (rot : Nat)
    (sqW lenW : Nat → ℝ) (j : Fin D.B) : ℝ :=
  let N := tri.nVerts
  let Bt := tri.B
  let E := tri.nEdges
  let k := ownerStep D rot j
  let i := D.boundary.owner k
  let jSite := D.boundary.owner (D.boundary.next k)
  let si := scaledNormRadius D i
  let sj := scaledNormRadius D jSite
  let ei := (tri.bndEdges.getD j.val (0, 0, 0)).2.2
  let L := (pvec.getD 0 0 : ℝ) / (den : ℝ)
  let pi := (pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)
  let pj := (pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)
  let lx := (pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)
  let le := (pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)
  let phi1i := (pvec.getD (1 + N + 2 * E + j.val) 0 : ℝ) / (den : ℝ)
  let phi1j := (pvec.getD (1 + N + 2 * E + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)
  let phi2i := (pvec.getD (1 + N + 2 * E + Bt + j.val) 0 : ℝ) / (den : ℝ)
  let phi2j := (pvec.getD (1 + N + 2 * E + Bt + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)
  (L * scaledPolarGap D k - pi * starAngleLeft D k - pj * starAngleRight D k -
    scaledSectorArea D k / upperRadius ^ 2 - (lx * sqW ei + le * lenW ei)) +
  ((phi1i * si + phi2i * si ^ 2) - (phi1j * sj + phi2j * sj ^ 2))

theorem physTriBndWeightShifted_eq_of_zero_rot {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    {rot : Nat} (h0 : rot % D.B = 0) (sqW lenW : Nat → ℝ) (j : Fin D.B) :
    physTriBndWeightShifted D den tri pvec rot sqW lenW j =
      physTriBndWeight D den tri pvec sqW lenW j := by
  unfold physTriBndWeightShifted physTriBndWeight
  rw [ownerStep_zero_mod D h0 j]

private theorem physEdgeSqW_eq_of_unordered_local {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeSqW D edgeVerts ei =
      sqDist (scaledCenter D u) (scaledCenter D v) / (4 * upperRadius ^ 2) := by
  unfold physEdgeSqW
  rcases h with h | h <;> rw [h]
  rw [sqDist_swap]

private theorem physEdgeLenW_eq_of_unordered_local {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeLenW D edgeVerts ei =
      length (vsub (scaledCenter D v) (scaledCenter D u)) / (2 * upperRadius) := by
  unfold physEdgeLenW
  rcases h with h | h <;> rw [h]
  rw [length_vsub_swap]

/-- Exact identification of `physTriBndWeightShifted` with `boundaryEdgeWeight sp D k (next k)`
at `k = ownerStep D rot j` for arbitrary cyclic boundary rotation `rot: Nat`. -/
theorem physTriBndWeightShifted_eq_boundaryEdgeWeight {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (rot : Nat) (edgeVerts : Nat → Fin D.m × Fin D.m) (j : Fin D.B) (sp : BoundarySpec)
    (hB : tri.B = D.B)
    (hEdge : let k := ownerStep D rot j
      edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
        (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
      edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
        (D.boundary.owner (D.boundary.next k), D.boundary.owner k))
    (hL : (sp.L : ℝ) = (pvec.getD 0 0 : ℝ) / (den : ℝ))
    (hpi : (sp.pi : ℝ) = (pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ))
    (hpj : (sp.pj : ℝ) = (pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ))
    (hlx : (sp.lx : ℝ) = (pvec.getD (1 + tri.nVerts + (tri.bndEdges.getD j.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ))
    (hle : (sp.le : ℝ) = (pvec.getD (1 + tri.nVerts + tri.nEdges + (tri.bndEdges.getD j.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ))
    (hp1i : (sp.p1i : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + j.val) 0 : ℝ) / (den : ℝ))
    (hp1j : (sp.p1j : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ))
    (hp2i : (sp.p2i : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + D.B + j.val) 0 : ℝ) / (den : ℝ))
    (hp2j : (sp.p2j : ℝ) = (pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + D.B + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ))
    (hwi : sp.wi = 0) (hwj : sp.wj = 0) :
    physTriBndWeightShifted D den tri pvec rot (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) j =
      boundaryEdgeWeight sp D (ownerStep D rot j) (D.boundary.next (ownerStep D rot j)) := by
  unfold physTriBndWeightShifted boundaryEdgeWeight physicalBoundaryWeight
  dsimp only
  rw [scaledSectorArea_eq_half_cross, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2), hB,
    physEdgeSqW_eq_of_unordered_local D edgeVerts hEdge,
    physEdgeLenW_eq_of_unordered_local D edgeVerts hEdge,
    hL, hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, hwi, hwj]
  simp only [Rat.cast_zero, zero_mul, add_zero]
  rfl

/-- **General-Rotation Direct Physical-Price Leaf Exact Conservation Theorem**:
generalizes `Frontend.SkeletonRealization.physTri_telescoping_conservation` to arbitrary cyclic
boundary rotation `rot: Nat`, requiring only
`∀ j: Fin D.B, (vMap (D.boundary.owner (ownerStep D rot j))).val = j.val`. -/
theorem physTri_telescoping_conservation_shifted {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {den : Int} (hden : den ≠ 0)
    {tri : PhysWordTri} {pvec : Array Int} (rot : Nat)
    (hN : tri.nVerts = D.m) (hB : tri.B = D.B)
    (hBsz : tri.bndEdges.size = D.B)
    (vMap : Fin D.m ≃ Fin tri.nVerts)
    (hVBound : ∀ j : Fin D.B, (vMap (D.boundary.owner (ownerStep D rot j))).val = j.val)
    (fMap : D.Face ≃ Fin tri.faces.size)
    (hbal : checkPhysEdgeBalance tri
      ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
      ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true)
    (hValidIdx : (∀ fc ∈ tri.faces.toList, ∀ c ∈ fc.toList, c.2.1 < tri.nEdges) ∧
      (∀ b ∈ tri.bndEdges.toList, b.2.2 < tri.nEdges))
    (sqW lenW : Nat → ℝ) :
    let lInt := pvec.getD 0 0
    let intPSum := ((List.range (tri.nVerts - tri.B)).map fun k =>
      pvec.getD (1 + tri.B + k) 0).sum
    (∑ f : D.Face, physTriFaceWeight D den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val) sqW lenW f) +
    (∑ j : Fin D.B, physTriBndWeightShifted D den tri pvec rot sqW lenW j) =
      2 * Real.pi * (((lInt + intPSum : Int) : ℝ) / (den : ℝ)) := by
  intro lInt intPSum
  let N := tri.nVerts
  let E := tri.nEdges
  let lxArr : Array Int := (List.range E).toArray.map fun ei => pvec.getD (1 + N + ei) 0
  let leArr : Array Int := (List.range E).toArray.map fun ei => pvec.getD (1 + N + E + ei) 0
  -- 1. Area telescoping
  have hArea : (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) -
      (∑ j : Fin D.B, scaledSectorArea D (ownerStep D rot j) / upperRadius ^ 2) = 0 := by
    have hshift : (∑ j : Fin D.B, scaledSectorArea D (ownerStep D rot j) / upperRadius ^ 2) =
        ∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2 :=
      Equiv.sum_comp (ownerStepEquiv D rot) (fun k => scaledSectorArea D k / upperRadius ^ 2)
    rw [hshift, ← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D, sub_self]
  -- 2. Polar gap sum
  have hPolar : (∑ j : Fin D.B, ((lInt : ℝ) / (den : ℝ)) * scaledPolarGap D (ownerStep D rot j)) =
      2 * Real.pi * ((lInt : ℝ) / (den : ℝ)) := by
    have hshift : (∑ j : Fin D.B, scaledPolarGap D (ownerStep D rot j)) =
        ∑ k : Fin D.B, scaledPolarGap D k :=
      Equiv.sum_comp (ownerStepEquiv D rot) (scaledPolarGap D)
    rw [← Finset.mul_sum, hshift, (lemma_B4_ccw_order D hU).2.2.2]; ring
  -- 3. Interior + boundary-owner angle conservation
  let pv : Fin D.m → ℝ := fun v => (pvec.getD (1 + (vMap v).val) 0 : ℝ) / (den : ℝ)
  have hAng : (∑ f : D.Face, ∑ v : Fin D.m, pv v * faceVertexAngle f v) -
      (∑ j : Fin D.B, (((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D (ownerStep D rot j) +
        ((pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D (ownerStep D rot j))) =
      2 * Real.pi * (∑ v ∈ D.interiorSites, pv v) := by
    rw [Finset.sum_comm]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D.m))
      (fun v => v ∈ D.interiorSites)
      (fun v => ∑ f : D.Face, pv v * faceVertexAngle f v)).symm
    rw [hpart]
    have hfilt1 : Finset.univ.filter (fun v : Fin D.m => v ∈ D.interiorSites) = D.interiorSites := by
      ext v; simp
    have hfilt2 : Finset.univ.filter (fun v : Fin D.m => v ∉ D.interiorSites) =
        Finset.univ.image (fun j => D.boundary.owner (ownerStep D rot j)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interiorSites_iff, not_not,
        Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨k, hk⟩ := (D.boundary.owner_range v).mp hv
        exact ⟨(ownerStepEquiv D rot).symm k, by
          change D.boundary.owner ((ownerStepEquiv D rot) ((ownerStepEquiv D rot).symm k)) = v
          rw [Equiv.apply_symm_apply]; exact hk⟩
      · rintro ⟨j, rfl⟩; exact D.boundary.owner_boundary _
    have hBndInj : Function.Injective (fun j : Fin D.B => D.boundary.owner (ownerStep D rot j)) :=
      fun i j hij => (ownerStepEquiv D rot).injective (D.boundary.owner_injective hij)
    rw [hfilt1, hfilt2, Finset.sum_image (fun i _ j _ hij => hBndInj hij)]
    have hInt : (∑ v ∈ D.interiorSites, ∑ f : D.Face, pv v * faceVertexAngle f v) =
        2 * Real.pi * (∑ v ∈ D.interiorSites, pv v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.mul_sum, sum_faceVertexAngle_over_faces v,
        angle_sum_eq_two_pi D.normalizedCover ((mem_interiorSites_iff D v).mp hv)]
      ring
    have hBnd : (∑ j : Fin D.B, ∑ f : D.Face,
          pv (D.boundary.owner (ownerStep D rot j)) * faceVertexAngle f (D.boundary.owner (ownerStep D rot j))) =
        ∑ j : Fin D.B, (((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D (ownerStep D rot j) +
          ((pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D (ownerStep D rot j)) := by
      have hpvB (j : Fin D.B) :
          pv (D.boundary.owner (ownerStep D rot j)) = (pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ) := by
        dsimp [pv]; rw [hVBound j]
      have h1 : (∑ j : Fin D.B, ∑ f : D.Face,
            pv (D.boundary.owner (ownerStep D rot j)) *
              faceVertexAngle f (D.boundary.owner (ownerStep D rot j))) =
          (∑ j : Fin D.B, ((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D (ownerStep D rot j)) +
          (∑ j : Fin D.B, ((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) *
            starAngleRight D (ownerStep D rot (ownerPrev D j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, sum_faceVertexAngle_over_faces, boundary_owner_angle_sum D hU _,
          ownerStep_prev D rot j, hpvB j, mul_add]
      have h2 : (∑ j : Fin D.B, ((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) *
            starAngleRight D (ownerStep D rot (ownerPrev D j))) =
          ∑ j : Fin D.B, ((pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) *
            starAngleRight D (ownerStep D rot j) := by
        rw [← sum_ownerNext D (fun j => ((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) *
          starAngleRight D (ownerStep D rot (ownerPrev D j)))]
        refine Finset.sum_congr rfl fun j _ => by rw [ownerPrev_ownerNext]
      rw [h1, h2, Finset.sum_add_distrib]
    rw [hInt, hBnd]; ring
  -- 4. Exact interior-vertex price sum = `intPSum / den`
  have hIntPSum : (∑ v ∈ D.interiorSites, pv v) = (intPSum : ℝ) / (den : ℝ) := by
    have himg : D.interiorSites.image (fun v => (vMap v).val) =
        (Finset.range (tri.nVerts - tri.B)).image (fun k => tri.B + k) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hlt : (vMap v).val < tri.nVerts := (vMap v).isLt
        have hge : tri.B ≤ (vMap v).val := by
          by_contra hltB
          have hltDB : (vMap v).val < D.B := by omega
          let j : Fin D.B := ⟨(vMap v).val, hltDB⟩
          have heq : vMap v = vMap (D.boundary.owner (ownerStep D rot j)) := by
            apply Fin.ext; rw [hVBound j]
          have hvEq : v = D.boundary.owner (ownerStep D rot j) := vMap.injective heq
          exact (mem_interiorSites_iff D v).mp hv (hvEq ▸ D.boundary.owner_boundary _)
        exact ⟨(vMap v).val - tri.B, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        let idx : Fin tri.nVerts := ⟨tri.B + k, by omega⟩
        refine ⟨vMap.symm idx, ?_, by simp [idx]⟩
        rw [mem_interiorSites_iff]
        intro hmem
        obtain ⟨kB, hkB⟩ := (D.owner_iff (vMap.symm idx)).mp hmem
        let j : Fin D.B := (ownerStepEquiv D rot).symm kB
        have hkj : ownerStep D rot j = kB := (ownerStepEquiv D rot).apply_symm_apply kB
        have hval := congrArg Fin.val (vMap.apply_symm_apply idx)
        rw [← hkB, ← hkj, hVBound j] at hval
        dsimp [idx] at hval
        omega
    have hsum1 : (∑ v ∈ D.interiorSites, pv v) =
        ∑ u ∈ D.interiorSites.image (fun v => (vMap v).val),
          ((pvec.getD (1 + u) 0 : ℝ) / (den : ℝ)) := by
      symm
      rw [Finset.sum_image (fun a _ b _ hab => vMap.injective (Fin.ext hab))]
    rw [hsum1, himg, Finset.sum_image (fun a _ b _ hab => by omega)]
    have hrangeSum : ∀ m : Nat,
        (∑ k ∈ Finset.range m, ((pvec.getD (1 + (tri.B + k)) 0 : ℝ) / (den : ℝ))) =
        ((((List.range m).map fun k => pvec.getD (1 + tri.B + k) 0).sum : Int) : ℝ) / (den : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, Int.cast_add, add_div, ← ih, Nat.add_assoc]
    exact hrangeSum (tri.nVerts - tri.B)
  -- 5. Radial owner potential telescoping along `j ↦ D.boundary.next j`
  let phi : Fin D.B → ℝ := fun j =>
    ((pvec.getD (1 + N + 2 * E + j.val) 0 : ℝ) / (den : ℝ)) *
      scaledNormRadius D (D.boundary.owner (ownerStep D rot j)) +
    ((pvec.getD (1 + N + 2 * E + tri.B + j.val) 0 : ℝ) / (den : ℝ)) *
      scaledNormRadius D (D.boundary.owner (ownerStep D rot j)) ^ 2
  have hPhi : (∑ j : Fin D.B, (phi j - phi (D.boundary.next j))) = 0 := by
    rw [Finset.sum_sub_distrib, sum_ownerNext D phi, sub_self]
  -- 6. Edge-flux exact cancellation from `checkPhysEdgeBalance_exact_cancellation`
  have hEdgeBal := checkPhysEdgeBalance_exact_cancellation hbal sqW lenW
  have hlxGet {ei : Nat} (hei : ei < E) : lxArr.getD ei 0 = pvec.getD (1 + N + ei) 0 := by
    simp [lxArr, Array.getD, hei]
  have hleGet {ei : Nat} (hei : ei < E) : leArr.getD ei 0 = pvec.getD (1 + N + E + ei) 0 := by
    simp [leArr, Array.getD, hei]
  have hFaceFluxSum :
      (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
        (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) =
      ((tri.faces.toList.map fun fc =>
        (fc.toList.map fun (_, ei, sgn) =>
          ((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
          ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum) / (den : ℝ) := by
    have hreidx :
        (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
          (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
          (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) =
        ∑ i : Fin tri.faces.size, ((tri.faces[i.val]'i.isLt).toList.map fun (_, ei, sgn) =>
          (((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
           ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei) / (den : ℝ)).sum := by
      rw [← Equiv.sum_comp fMap.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.apply_symm_apply]
      have hgetF : tri.faces.getD i.val #[] = tri.faces[i.val]'i.isLt := by
        simp [Array.getD, i.isLt]
      rw [hgetF]
      have hfMem : tri.faces[i.val]'i.isLt ∈ tri.faces.toList := by
        rw [← Array.mem_def]; exact Array.getElem_mem i.isLt
      congr 1
      refine List.map_congr_left fun c hc => ?_
      rcases c with ⟨w, ei, sgn⟩
      have hei := hValidIdx.1 _ hfMem (w, ei, sgn) hc
      rw [hlxGet hei, hleGet hei]
      ring
    rw [hreidx]
    have hlistSum : ∀ (L : List (Array (Nat × Nat × Int))),
        (L.map fun fc =>
          (fc.toList.map fun (_, ei, sgn) =>
            (((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
             ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei) / (den : ℝ)).sum).sum =
        ((L.map fun fc =>
          (fc.toList.map fun (_, ei, sgn) =>
            ((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
            ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei).sum).sum) / (den : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons fc rest ih =>
        have hin : ∀ (C : List (Nat × Nat × Int)),
            (C.map fun (_, ei, sgn) =>
              (((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
               ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei) / (den : ℝ)).sum =
            ((C.map fun (_, ei, sgn) =>
              ((sgn * lxArr.getD ei 0 : Int) : ℝ) * sqW ei +
              ((sgn * leArr.getD ei 0 : Int) : ℝ) * lenW ei).sum) / (den : ℝ) := by
          intro C; induction C with
          | nil => simp
          | cons x xs ihc =>
            rcases x with ⟨w, ei, sgn⟩
            simp only [List.map_cons, List.sum_cons]; rw [ihc]; ring
        simp only [List.map_cons, List.sum_cons]; rw [hin, ih]; ring
    rw [← hlistSum tri.faces.toList, Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList, Fin.cast_mk]
  have hBndFluxSum :
      (∑ j : Fin D.B,
        let ei := (tri.bndEdges.getD j.val (0, 0, 0)).2.2
        ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
        ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) =
      ((tri.bndEdges.toList.map fun (_, _, ei) =>
        (lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei).sum) / (den : ℝ) := by
    have hreidx :
        (∑ j : Fin D.B,
          let ei := (tri.bndEdges.getD j.val (0, 0, 0)).2.2
          ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
          ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) =
        ∑ i : Fin tri.bndEdges.size,
          let ei := (tri.bndEdges[i.val]'i.isLt).2.2
          ((lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei) / (den : ℝ) := by
      rw [← Equiv.sum_comp (finCongr hBsz)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgetB : tri.bndEdges.getD i.val (0, 0, 0) = tri.bndEdges[i.val]'i.isLt := by
        simp [Array.getD, i.isLt]
      have hbMem : tri.bndEdges[i.val]'i.isLt ∈ tri.bndEdges.toList := by
        rw [← Array.mem_def]; exact Array.getElem_mem i.isLt
      have hei := hValidIdx.2 _ hbMem
      simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      rw [hgetB, hlxGet hei, hleGet hei]
      ring
    rw [hreidx]
    have hlistSum : ∀ (L : List (Nat × Nat × Nat)),
        (L.map fun (_, _, ei) =>
          ((lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei) / (den : ℝ)).sum =
        ((L.map fun (_, _, ei) =>
          (lxArr.getD ei 0 : ℝ) * sqW ei + (leArr.getD ei 0 : ℝ) * lenW ei).sum) / (den : ℝ) := by
      intro L; induction L with
      | nil => simp
      | cons b rest ih =>
        rcases b with ⟨oi, oj, ei⟩
        simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
    rw [← hlistSum tri.bndEdges.toList, Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList, Fin.cast_mk]
  have hEdgeZero :
      (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
        (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) -
      (∑ j : Fin D.B,
        let ei := (tri.bndEdges.getD j.val (0, 0, 0)).2.2
        ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
        ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) = 0 := by
    rw [hFaceFluxSum, hBndFluxSum, ← sub_div, hEdgeBal, zero_div]
  have hFaceTotal :
      (∑ f : D.Face, physTriFaceWeight D den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val) sqW lenW f) =
      (∑ f : D.Face, ∑ v : Fin D.m, pv v * faceVertexAngle f v) +
      (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f : D.Face, ((tri.faces.getD (fMap f).val #[]).toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + N + ei) 0 : Int) : ℝ) / (den : ℝ)) * sqW ei +
        (((sgn * pvec.getD (1 + N + E + ei) 0 : Int) : ℝ) / (den : ℝ)) * lenW ei).sum) := by
    unfold physTriFaceWeight
    simp only [Finset.sum_add_distrib, pv, N, E]
  have hBndTotal :
      (∑ j : Fin D.B, physTriBndWeightShifted D den tri pvec rot sqW lenW j) =
      (∑ j : Fin D.B, ((lInt : ℝ) / (den : ℝ)) * scaledPolarGap D (ownerStep D rot j)) -
      (∑ j : Fin D.B, (((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D (ownerStep D rot j) +
        ((pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D (ownerStep D rot j))) -
      (∑ j : Fin D.B, scaledSectorArea D (ownerStep D rot j) / upperRadius ^ 2) -
      (∑ j : Fin D.B,
        let ei := (tri.bndEdges.getD j.val (0, 0, 0)).2.2
        ((pvec.getD (1 + N + ei) 0 : ℝ) / (den : ℝ)) * sqW ei +
        ((pvec.getD (1 + N + E + ei) 0 : ℝ) / (den : ℝ)) * lenW ei) +
      (∑ j : Fin D.B, (phi j - phi (D.boundary.next j))) := by
    unfold physTriBndWeightShifted
    have hpt (j : Fin D.B) :
        (((pvec.getD 0 0 : ℝ) / (den : ℝ)) * scaledPolarGap D (ownerStep D rot j) -
          ((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D (ownerStep D rot j) -
          ((pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D (ownerStep D rot j) -
          scaledSectorArea D (ownerStep D rot j) / upperRadius ^ 2 -
          (((pvec.getD (1 + N + (tri.bndEdges.getD j.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              sqW (tri.bndEdges.getD j.val (0, 0, 0)).2.2 +
            ((pvec.getD (1 + N + E + (tri.bndEdges.getD j.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              lenW (tri.bndEdges.getD j.val (0, 0, 0)).2.2)) +
        ((((pvec.getD (1 + N + 2 * E + j.val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner (ownerStep D rot j)) +
            ((pvec.getD (1 + N + 2 * E + tri.B + j.val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner (ownerStep D rot j)) ^ 2) -
          (((pvec.getD (1 + N + 2 * E + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner (D.boundary.next (ownerStep D rot j))) +
            ((pvec.getD (1 + N + 2 * E + tri.B + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) *
              scaledNormRadius D (D.boundary.owner (D.boundary.next (ownerStep D rot j))) ^ 2)) =
        (((lInt : ℝ) / (den : ℝ)) * scaledPolarGap D (ownerStep D rot j) -
          (((pvec.getD (1 + j.val) 0 : ℝ) / (den : ℝ)) * starAngleLeft D (ownerStep D rot j) +
            ((pvec.getD (1 + (D.boundary.next j).val) 0 : ℝ) / (den : ℝ)) * starAngleRight D (ownerStep D rot j)) -
          scaledSectorArea D (ownerStep D rot j) / upperRadius ^ 2 -
          (((pvec.getD (1 + N + (tri.bndEdges.getD j.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              sqW (tri.bndEdges.getD j.val (0, 0, 0)).2.2 +
            ((pvec.getD (1 + N + E + (tri.bndEdges.getD j.val (0, 0, 0)).2.2) 0 : ℝ) / (den : ℝ)) *
              lenW (tri.bndEdges.getD j.val (0, 0, 0)).2.2)) +
        (phi j - phi (D.boundary.next j)) := by
      dsimp only [lInt, phi, N, E]
      rw [ownerStep_next D rot j]
      ring
    simp only [N, E] at hpt ⊢
    rw [Finset.sum_congr rfl fun j _ => hpt j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have _ := hden
  rw [hIntPSum] at hAng
  rw [hFaceTotal, hBndTotal, Int.cast_add, add_div, mul_add]
  linarith [hArea, hPolar, hAng, hEdgeZero, hPhi]

/-! #### Constructive `(wordIdx, vMap, fMap, edgeVerts)` Builder from `CoreBlockCover D` -/

/-- Concrete triangulation lookup witness on raw `D` for a `PhysLeafCert`:
bundles `(wordIdx, rot, vMap, fMap, edgeVerts)` together with exact vertex-set
and opposite/boundary edge-endpoint identifications for every face and boundary edge. -/
structure PhysLeafTriWitness (D : RadialStrictVoronoiCover 30 radius)
    (cert : PhysLeafCert) where
  wordIdx : Nat
  hWordLt : wordIdx < cert.words.size
  rot : Nat
  hInc : checkPhysTriEdgeIncidence
    (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩) = true
  vMap : Fin D.m ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).nVerts
  hVBoundShifted : ∀ j : Fin D.B,
    (vMap (D.boundary.owner (ownerStep D rot j))).val = j.val
  fMap : D.Face ≃ Fin (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size
  edgeVerts : Nat → Fin D.m × Fin D.m
  hFaceMatch : ∀ df : D.Face,
    let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    let fc := tri.faces.getD (fMap df).val #[]
    let (a, e0, _) := fc.getD 0 (0, 0, 0)
    let (b, e1, _) := fc.getD 1 (0, 0, 0)
    let (c, e2, _) := fc.getD 2 (0, 0, 0)
    ∃ (ha : a < tri.nVerts) (hb : b < tri.nVerts) (hc : c < tri.nVerts),
      df.val = {vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩} ∧
      (edgeVerts e0 = (vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩) ∨
       edgeVerts e0 = (vMap.symm ⟨c, hc⟩, vMap.symm ⟨b, hb⟩)) ∧
      (edgeVerts e1 = (vMap.symm ⟨c, hc⟩, vMap.symm ⟨a, ha⟩) ∨
       edgeVerts e1 = (vMap.symm ⟨a, ha⟩, vMap.symm ⟨c, hc⟩)) ∧
      (edgeVerts e2 = (vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩) ∨
       edgeVerts e2 = (vMap.symm ⟨b, hb⟩, vMap.symm ⟨a, ha⟩))
  hBndMatch : ∀ j : Fin D.B,
    let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
    let k := ownerStep D rot j
    edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
    edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
      (D.boundary.owner (D.boundary.next k), D.boundary.owner k)

private theorem face_eq_of_triIdx_eq {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {tri : PhysWordTri} {vMap : Fin D.m ≃ Fin tri.nVerts}
    {df1 df2 : D.Face} {i1 i2 : Fin tri.faces.size} (heq : i1 = i2)
    {ha1 hb1 hc1 ha2 hb2 hc2}
    (hv1 : df1.val = {vMap.symm ⟨((tri.faces[i1.val]'i1.isLt).getD 0 (0, 0, 0)).1, ha1⟩,
                      vMap.symm ⟨((tri.faces[i1.val]'i1.isLt).getD 1 (0, 0, 0)).1, hb1⟩,
                      vMap.symm ⟨((tri.faces[i1.val]'i1.isLt).getD 2 (0, 0, 0)).1, hc1⟩})
    (hv2 : df2.val = {vMap.symm ⟨((tri.faces[i2.val]'i2.isLt).getD 0 (0, 0, 0)).1, ha2⟩,
                      vMap.symm ⟨((tri.faces[i2.val]'i2.isLt).getD 1 (0, 0, 0)).1, hb2⟩,
                      vMap.symm ⟨((tri.faces[i2.val]'i2.isLt).getD 2 (0, 0, 0)).1, hc2⟩}) :
    df1 = df2 := by
  subst heq
  exact Subtype.ext (hv1.trans hv2.symm)

theorem physLeafTri_face_exists_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (tri : PhysWordTri)
    (hTriN : tri.nVerts = D.m)
    (hInc : checkPhysTriEdgeIncidence tri = true)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (hK1Match : checkPhysTriMatchesK1Faces tri
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))) = true) :
    let P := extractCentralPatchData D hT hCore
    let rot := (supIdx P ⟨P.size - 1, by
      have := centralPatch_size_pos D hT P; omega⟩).val
    let vMap : Fin D.m ≃ Fin tri.nVerts :=
      (k1VertexEquiv D P deepMap rot).symm.trans (finCongr hTriN.symm)
    ∀ df : D.Face,
      ∃ fi : Fin tri.faces.size,
        let fc := tri.faces[fi.val]'fi.isLt
        fc.size = 3 ∧
        let (a, _, _) := fc.getD 0 (0, 0, 0)
        let (b, _, _) := fc.getD 1 (0, 0, 0)
        let (c, _, _) := fc.getD 2 (0, 0, 0)
        ∃ (ha : a < tri.nVerts) (hb : b < tri.nVerts) (hc : c < tri.nVerts),
          df.val = {vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩} := by
  intro P rot vMap df
  let vK1 : Fin D.m ≃ Fin D.m := k1VertexEquiv D P deepMap rot
  have hAllCov := k1FullTriangulation_covers_all_faces D hT hCore P hClean deepMap
    centralTriFaces hCentralCover
  have hIncProps := checkPhysTriEdgeIncidence_props hInc
  have hNpos : 0 < tri.nVerts := hIncProps.1
  have hFacesInc := hIncProps.2.2.2.2.2.1
  have hvMapSymm (x : Fin tri.nVerts) : vMap.symm x = vK1 ⟨x.val, hTriN ▸ x.isLt⟩ := rfl
  obtain ⟨kf, hkfMem, hka, hkb, hkc, hdfVal⟩ := hAllCov df
  have hAny := List.all_eq_true.mp hK1Match kf hkfMem
  obtain ⟨fc, hfcMem, hfcCond⟩ := List.any_eq_true.mp hAny
  obtain ⟨fi, hfiLt, hfiEq⟩ := List.getElem_of_mem hfcMem
  have hfiSz : fi < tri.faces.size := by simpa using hfiLt
  have hfcEq : tri.faces[fi]'hfiSz = fc := by simpa using hfiEq
  obtain ⟨hsz, ha, hb, hc, _, _, _, _, _, _⟩ := hFacesInc fc hfcMem
  simp only [Bool.and_eq_true, beq_iff_eq] at hfcCond
  let gSite : Nat → Fin D.m := fun idx =>
    if h : idx < D.m then vK1 ⟨idx, h⟩ else vK1 ⟨0, hTriN ▸ hNpos⟩
  have hsetEq := sameUnorderedTriple_sound gSite hfcCond.2
  have hkfSet : ({gSite kf.1, gSite kf.2.1, gSite kf.2.2} : Finset (Fin D.m)) =
      {vK1 ⟨kf.1, hka⟩, vK1 ⟨kf.2.1, hkb⟩, vK1 ⟨kf.2.2, hkc⟩} := by
    simp [gSite, hka, hkb, hkc]
  have ha' : (fc.getD 0 (0, 0, 0)).1 < D.m := hTriN ▸ ha
  have hb' : (fc.getD 1 (0, 0, 0)).1 < D.m := hTriN ▸ hb
  have hc' : (fc.getD 2 (0, 0, 0)).1 < D.m := hTriN ▸ hc
  have hfcSet : ({gSite (physTriFaceTriple fc).1, gSite (physTriFaceTriple fc).2.1,
      gSite (physTriFaceTriple fc).2.2} : Finset (Fin D.m)) =
      {vMap.symm ⟨(fc.getD 0 (0, 0, 0)).1, ha⟩,
       vMap.symm ⟨(fc.getD 1 (0, 0, 0)).1, hb⟩,
       vMap.symm ⟨(fc.getD 2 (0, 0, 0)).1, hc⟩} := by
    dsimp only [gSite, physTriFaceTriple]
    simp only [ha', hb', hc', ↓reduceDIte, hvMapSymm]
  refine ⟨⟨fi, hfiSz⟩, ?_⟩
  dsimp only
  rw [hfcEq]
  refine ⟨hsz, ha, hb, hc, ?_⟩
  rw [hdfVal, ← hkfSet, ← hsetEq, hfcSet]

/-- Triangulation witness on a fixed `PhysWordTri` entry `tri`. -/
structure PhysLeafTriWitnessRaw (D : RadialStrictVoronoiCover 30 radius)
    (tri : PhysWordTri) where
  rot : Nat
  hInc : checkPhysTriEdgeIncidence tri = true
  vMap : Fin D.m ≃ Fin tri.nVerts
  hVBoundShifted : ∀ j : Fin D.B,
    (vMap (D.boundary.owner (ownerStep D rot j))).val = j.val
  fMap : D.Face ≃ Fin tri.faces.size
  edgeVerts : Nat → Fin D.m × Fin D.m
  hFaceMatch : ∀ df : D.Face,
    let fc := tri.faces.getD (fMap df).val #[]
    let (a, e0, _) := fc.getD 0 (0, 0, 0)
    let (b, e1, _) := fc.getD 1 (0, 0, 0)
    let (c, e2, _) := fc.getD 2 (0, 0, 0)
    ∃ (ha : a < tri.nVerts) (hb : b < tri.nVerts) (hc : c < tri.nVerts),
      df.val = {vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩} ∧
      (edgeVerts e0 = (vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩) ∨
       edgeVerts e0 = (vMap.symm ⟨c, hc⟩, vMap.symm ⟨b, hb⟩)) ∧
      (edgeVerts e1 = (vMap.symm ⟨c, hc⟩, vMap.symm ⟨a, ha⟩) ∨
       edgeVerts e1 = (vMap.symm ⟨a, ha⟩, vMap.symm ⟨c, hc⟩)) ∧
      (edgeVerts e2 = (vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩) ∨
       edgeVerts e2 = (vMap.symm ⟨b, hb⟩, vMap.symm ⟨a, ha⟩))
  hBndMatch : ∀ j : Fin D.B,
    let k := ownerStep D rot j
    edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
    edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
      (D.boundary.owner (D.boundary.next k), D.boundary.owner k)

private theorem card_face_eq_euler {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Fintype.card D.Face = 2 * D.m - D.B - 2 := by
  have hcardCoe : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
  have heu := face_count_euler D
  omega

/-- Vertex equivalence `Fin D.m ≃ Fin tri.nVerts` induced by `k1VertexEquiv`. -/
noncomputable def physTriVMap
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    {nVerts : Nat} (hTriN : nVerts = D.m) : Fin D.m ≃ Fin nVerts :=
  let P := extractCentralPatchData D hT hCore
  let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
  (k1VertexEquiv D P deepMap rot).symm.trans (finCongr hTriN.symm)

theorem physTriVMap_bound
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    {nVerts : Nat} (hTriN : nVerts = D.m) (j : Fin D.B) :
    let P := extractCentralPatchData D hT hCore
    let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
    (physTriVMap D hT hCore deepMap hTriN (D.boundary.owner (ownerStep D rot j))).val = j.val := by
  intro P rot
  have hjm : j.val < D.m := lt_of_lt_of_le j.isLt (by have := site_decomposition D; omega)
  have hkb : k1VertexEquiv D P deepMap rot ⟨j.val, hjm⟩ =
      D.boundary.owner (ownerStep D rot j) := by
    rw [k1VertexEquiv_bound D P deepMap rot j hjm]
    congr 1; apply Fin.ext; rw [ownerStep_val]
  have h1 : physTriVMap D hT hCore deepMap hTriN (D.boundary.owner (ownerStep D rot j)) =
      ⟨j.val, hTriN.symm ▸ hjm⟩ := by
    rw [← hkb]
    unfold physTriVMap
    dsimp only [P, rot]
    simp [finCongr]
  exact congrArg Fin.val h1

/-- Edge-endpoint lookup `Nat → Fin D.m × Fin D.m` constructed from `physTriEdgeEndpoints`. -/
noncomputable def physTriEdgeVertsOf
    {D : RadialStrictVoronoiCover 30 radius} {tri : PhysWordTri}
    (vMap : Fin D.m ≃ Fin tri.nVerts) (hNpos : 0 < tri.nVerts) (ei : Nat) :
    Fin D.m × Fin D.m :=
  let p := (physTriEdgeEndpoints tri).getD ei (0, 0)
  if h : p.1 < tri.nVerts ∧ p.2 < tri.nVerts then
    (vMap.symm ⟨p.1, h.1⟩, vMap.symm ⟨p.2, h.2⟩)
  else
    (vMap.symm ⟨0, hNpos⟩, vMap.symm ⟨0, hNpos⟩)

private theorem physTriEdgeVertsOf_pair
    {D : RadialStrictVoronoiCover 30 radius} {tri : PhysWordTri}
    (vMap : Fin D.m ≃ Fin tri.nVerts) (hInc : checkPhysTriEdgeIncidence tri = true)
    (ei : Nat) (hei : ei < tri.nEdges) (x y : Nat)
    (hx : x < tri.nVerts) (hy : y < tri.nVerts)
    (hp : sameUnorderedPair ((physTriEdgeEndpoints tri).getD ei (0, 0)) (x, y) = true) :
    physTriEdgeVertsOf vMap (checkPhysTriEdgeIncidence_props hInc).1 ei =
      (vMap.symm ⟨x, hx⟩, vMap.symm ⟨y, hy⟩) ∨
    physTriEdgeVertsOf vMap (checkPhysTriEdgeIncidence_props hInc).1 ei =
      (vMap.symm ⟨y, hy⟩, vMap.symm ⟨x, hx⟩) := by
  have hlt := (checkPhysTriEdgeIncidence_props hInc).2.2.2.2.1 ei hei
  have hev : physTriEdgeVertsOf vMap (checkPhysTriEdgeIncidence_props hInc).1 ei =
      (vMap.symm ⟨((physTriEdgeEndpoints tri).getD ei (0, 0)).1, hlt.1⟩,
       vMap.symm ⟨((physTriEdgeEndpoints tri).getD ei (0, 0)).2, hlt.2⟩) := by
    unfold physTriEdgeVertsOf
    dsimp only
    rw [dite_eq_left hlt]
  rw [hev]
  rcases sameUnorderedPair_sound hp with hEq | hSw
  · left
    exact Prod.ext (congrArg vMap.symm (Fin.ext (congrArg Prod.fst hEq)))
      (congrArg vMap.symm (Fin.ext (congrArg Prod.snd hEq)))
  · right
    exact Prod.ext (congrArg vMap.symm (Fin.ext (congrArg Prod.fst hSw)))
      (congrArg vMap.symm (Fin.ext (congrArg Prod.snd hSw)))

theorem physTri_face_bijective
    (D : RadialStrictVoronoiCover 30 radius)
    {tri : PhysWordTri} (hTriFsz : tri.faces.size = 2 * D.m - D.B - 2)
    (vMap : Fin D.m ≃ Fin tri.nVerts)
    (fRaw : D.Face → Fin tri.faces.size)
    (hfSpec : ∀ df : D.Face,
      let fc := tri.faces[(fRaw df).val]'(fRaw df).isLt
      fc.size = 3 ∧
      let (a, _, _) := fc.getD 0 (0, 0, 0)
      let (b, _, _) := fc.getD 1 (0, 0, 0)
      let (c, _, _) := fc.getD 2 (0, 0, 0)
      ∃ (ha : a < tri.nVerts) (hb : b < tri.nVerts) (hc : c < tri.nVerts),
        df.val = {vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩}) :
    Function.Bijective fRaw := by
  refine (Fintype.bijective_iff_injective_and_card fRaw).mpr ⟨?_, ?_⟩
  · intro df1 df2 heq
    obtain ⟨_, _, _, _, hv1⟩ := hfSpec df1
    obtain ⟨_, _, _, _, hv2⟩ := hfSpec df2
    exact face_eq_of_triIdx_eq heq hv1 hv2
  · rw [Fintype.card_fin, card_face_eq_euler D, hTriFsz]

theorem physTri_faceMatch_of_spec
    {D : RadialStrictVoronoiCover 30 radius} {tri : PhysWordTri}
    (hInc : checkPhysTriEdgeIncidence tri = true)
    (vMap : Fin D.m ≃ Fin tri.nVerts)
    (fRaw : D.Face → Fin tri.faces.size)
    (hfBij : Function.Bijective fRaw)
    (hfSpec : ∀ df : D.Face,
      let fc := tri.faces[(fRaw df).val]'(fRaw df).isLt
      fc.size = 3 ∧
      let (a, _, _) := fc.getD 0 (0, 0, 0)
      let (b, _, _) := fc.getD 1 (0, 0, 0)
      let (c, _, _) := fc.getD 2 (0, 0, 0)
      ∃ (ha : a < tri.nVerts) (hb : b < tri.nVerts) (hc : c < tri.nVerts),
        df.val = {vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩})
    (df : D.Face) :
    let fMap := Equiv.ofBijective fRaw hfBij
    let edgeVerts := physTriEdgeVertsOf vMap (checkPhysTriEdgeIncidence_props hInc).1
    let fc := tri.faces.getD (fMap df).val #[]
    let (a, e0, _) := fc.getD 0 (0, 0, 0)
    let (b, e1, _) := fc.getD 1 (0, 0, 0)
    let (c, e2, _) := fc.getD 2 (0, 0, 0)
    ∃ (ha : a < tri.nVerts) (hb : b < tri.nVerts) (hc : c < tri.nVerts),
      df.val = {vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩} ∧
      (edgeVerts e0 = (vMap.symm ⟨b, hb⟩, vMap.symm ⟨c, hc⟩) ∨
       edgeVerts e0 = (vMap.symm ⟨c, hc⟩, vMap.symm ⟨b, hb⟩)) ∧
      (edgeVerts e1 = (vMap.symm ⟨c, hc⟩, vMap.symm ⟨a, ha⟩) ∨
       edgeVerts e1 = (vMap.symm ⟨a, ha⟩, vMap.symm ⟨c, hc⟩)) ∧
      (edgeVerts e2 = (vMap.symm ⟨a, ha⟩, vMap.symm ⟨b, hb⟩) ∨
       edgeVerts e2 = (vMap.symm ⟨b, hb⟩, vMap.symm ⟨a, ha⟩)) := by
  dsimp only
  have hfVal : (Equiv.ofBijective fRaw hfBij df).val = (fRaw df).val := rfl
  have hgetF : tri.faces.getD (fRaw df).val #[] = tri.faces[(fRaw df).val]'(fRaw df).isLt := by
    simp [Array.getD]
  rw [hfVal, hgetF]
  have hfcMem : tri.faces[(fRaw df).val]'(fRaw df).isLt ∈ tri.faces.toList := by
    rw [← Array.mem_def]; exact Array.getElem_mem (fRaw df).isLt
  obtain ⟨_, ha, hb, hc, he0, he1, he2, hp0, hp1, hp2⟩ :=
    (checkPhysTriEdgeIncidence_props hInc).2.2.2.2.2.1 _ hfcMem
  obtain ⟨_, _, _, _, hval⟩ := hfSpec df
  exact ⟨ha, hb, hc, hval,
    physTriEdgeVertsOf_pair vMap hInc _ he0 _ _ hb hc hp0,
    physTriEdgeVertsOf_pair vMap hInc _ he1 _ _ hc ha hp1,
    physTriEdgeVertsOf_pair vMap hInc _ he2 _ _ ha hb hp2⟩

theorem physTri_bndMatch_of_bound
    {D : RadialStrictVoronoiCover 30 radius} {tri : PhysWordTri}
    (hTriN : tri.nVerts = D.m) (hTriB : tri.B = D.B)
    (hInc : checkPhysTriEdgeIncidence tri = true)
    (rot : Nat) (vMap : Fin D.m ≃ Fin tri.nVerts)
    (hVBound : ∀ j : Fin D.B, (vMap (D.boundary.owner (ownerStep D rot j))).val = j.val)
    (j : Fin D.B) :
    let edgeVerts := physTriEdgeVertsOf vMap (checkPhysTriEdgeIncidence_props hInc).1
    let k := ownerStep D rot j
    edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
    edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
      (D.boundary.owner (D.boundary.next k), D.boundary.owner k) := by
  dsimp only
  have hIncProps := checkPhysTriEdgeIncidence_props hInc
  have hBpos : 0 < tri.B := hIncProps.2.1
  have hjB : j.val < tri.B := hTriB.symm ▸ j.isLt
  obtain ⟨_, _, hei, hp⟩ := hIncProps.2.2.2.2.2.2 j.val hjB
  have hnjLt : (j.val + 1) % tri.B < tri.nVerts := by
    have : (j.val + 1) % tri.B < tri.B := Nat.mod_lt _ hBpos
    have := site_decomposition D; omega
  have hjLt : j.val < tri.nVerts := by
    have := site_decomposition D; omega
  have hpair := physTriEdgeVertsOf_pair vMap hInc _ hei j.val ((j.val + 1) % tri.B) hjLt hnjLt hp
  have hSite1 : vMap.symm ⟨j.val, hjLt⟩ = D.boundary.owner (ownerStep D rot j) := by
    apply vMap.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (hVBound j).symm
  have hNextVal : (D.boundary.next j).val = (j.val + 1) % tri.B := by
    rw [hTriB]; rfl
  have hSite2 : vMap.symm ⟨(j.val + 1) % tri.B, hnjLt⟩ =
      D.boundary.owner (D.boundary.next (ownerStep D rot j)) := by
    rw [ownerStep_next D rot j]
    apply vMap.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by rw [hVBound (D.boundary.next j), hNextVal])
  rwa [hSite1, hSite2] at hpair

/-- Core constructive triangulation witness builder on a fixed `PhysWordTri` entry `tri`. -/
noncomputable def physLeafTriWitnessRaw_of_tri
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (tri : PhysWordTri)
    (hTriN : tri.nVerts = D.m) (hTriB : tri.B = D.B)
    (hTriFsz : tri.faces.size = 2 * D.m - D.B - 2)
    (hInc : checkPhysTriEdgeIncidence tri = true)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (hK1Match : checkPhysTriMatchesK1Faces tri
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))) = true) :
    PhysLeafTriWitnessRaw D tri :=
  let P := extractCentralPatchData D hT hCore
  let rot := (supIdx P ⟨P.size - 1, by
    have := centralPatch_size_pos D hT P; omega⟩).val
  let vMap := physTriVMap D hT hCore deepMap hTriN
  let hFaceExists := physLeafTri_face_exists_of_cover D hT hCore hClean tri hTriN hInc
    deepMap centralTriFaces hCentralCover hK1Match
  let fRaw : D.Face → Fin tri.faces.size := fun df => Classical.choose (hFaceExists df)
  let hfSpec := fun df => Classical.choose_spec (hFaceExists df)
  let hfBij := physTri_face_bijective D hTriFsz vMap fRaw hfSpec
  { rot := rot
    hInc := hInc
    vMap := vMap
    hVBoundShifted := physTriVMap_bound D hT hCore deepMap hTriN
    fMap := Equiv.ofBijective fRaw hfBij
    edgeVerts := physTriEdgeVertsOf vMap (checkPhysTriEdgeIncidence_props hInc).1
    hFaceMatch := physTri_faceMatch_of_spec hInc vMap fRaw hfBij hfSpec
    hBndMatch := physTri_bndMatch_of_bound hTriN hTriB hInc rot vMap
      (physTriVMap_bound D hT hCore deepMap hTriN) }

/-- **Constructive `PhysLeaf` Triangulation Witness Builder from `CoreBlockCover D`**:
directly from raw `D`, `CoreBlockCover D`, `centralTriFaces`, and `PhysLeafWordComplete`,
constructs `(wordIdx, vMap, fMap, edgeVerts)` with proved face-vertex and edge-endpoint
bijections via Euler face count `face_count_euler D` and `k1FullTriangulation_covers_all_faces`. -/
noncomputable def physLeafTriWitness_of_coreBlockCover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : PhysLeafCert) (hchk : checkPhysLeaf cert = true)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (sid : Nat)
    (hComplete : PhysLeafWordComplete cert sid
      (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))) :
    PhysLeafTriWitness D cert :=
  let wordIdx : Nat := Classical.choose hComplete
  let hSpec1 := Classical.choose_spec hComplete
  let hWordLt : wordIdx < cert.words.size := Classical.choose hSpec1
  let hSpec2 := Classical.choose_spec hSpec1
  let tri := cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
  have hTriDims : tri.nVerts = D.m ∧ tri.B = D.B ∧ tri.faces.size = 2 * D.m - D.B - 2 := by
    have hc := hchk
    unfold checkPhysLeaf at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    cases hpv : decodePhysVecs cert with
    | none => simp [hpv] at hc
    | some pvecs =>
      simp only [hpv, Bool.and_eq_true, beq_iff_eq] at hc
      have hw := List.all_eq_true.mp hc.2.2 wordIdx (List.mem_range.mpr hWordLt)
      unfold checkPhysWord at hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTN, hTB⟩, _⟩, _⟩, _⟩, hTFsz⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hw
      refine ⟨hTN.trans hN, hTB.trans hB, ?_⟩
      change (cert.words.getD wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩).faces.size = 2 * D.m - D.B - 2
      rw [hTFsz, hN, hB]
  let raw := physLeafTriWitnessRaw_of_tri D hT hCore hClean tri
    hTriDims.1 hTriDims.2.1 hTriDims.2.2 hSpec2.2.2.1 deepMap centralTriFaces hCentralCover hSpec2.2.2.2
  { wordIdx := wordIdx
    hWordLt := hWordLt
    rot := raw.rot
    hInc := raw.hInc
    vMap := raw.vMap
    hVBoundShifted := raw.hVBoundShifted
    fMap := raw.fMap
    edgeVerts := raw.edgeVerts
    hFaceMatch := raw.hFaceMatch
    hBndMatch := raw.hBndMatch }

/-- **Master General-Rotation `PhysLeaf` Exclusion directly from `CoreBlockCover D` +
`PhysLeafWordComplete`**:
eliminates ALL abstract `(wordIdx, vMap, fMap, edgeVerts)` hypotheses (for arbitrary
boundary rotation `rot`) by constructing `w:= physLeafTriWitness_of_coreBlockCover`
and combining `physTri_telescoping_conservation_shifted` with `FixedSkeletonDP.phys_leaf_excluded`. -/
theorem phys_leaf_excluded_of_core_complete
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : PhysLeafCert) (hchk : checkPhysLeaf cert = true)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (sid : Nat)
    (hComplete : PhysLeafWordComplete cert sid
      (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))))
    (hFaceK2 :
      let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
        deepMap centralTriFaces hCentralCover sid hComplete
      ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
        let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD w.wordIdx #[]
        ∀ f : D.Face,
          ∃ (sp : FaceSpec),
            (sp.ordered = false ∨ IsSymmetricFaceSpec sp) ∧
            ((∃ t : BoxTree 2,
                checkFaceTree sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (w.fMap f).val 0) 0) t = true) ∨
             (∃ depth : Nat,
                autoCheckFace sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (w.fMap f).val 0) 0) depth = true)) ∧
            physTriFaceWeight D cert.den tri pvec (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) f ≤
              physicalFaceWeight sp D f)
    (hBndK2 :
      let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
        deepMap centralTriFaces hCentralCover sid hComplete
      ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
        let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD w.wordIdx #[]
        ∀ j : Fin D.B,
          ∃ (sp : BoundarySpec),
            AtScaleU30 sp ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ) ∧
            ((∃ t : BoxTree 3,
                checkBoundaryTree sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD j.val 0) 0) t = true) ∨
             (∃ depth : Nat,
                autoCheckBoundary sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD j.val 0) 0) depth = true)) ∧
            physTriBndWeightShifted D cert.den tri pvec w.rot
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) j ≤
              boundaryEdgeWeight sp D (ownerStep D w.rot j) (D.boundary.next (ownerStep D w.rot j))) :
    False := by
  let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
    deepMap centralTriFaces hCentralCover sid hComplete
  have hchkSave := hchk
  unfold checkPhysLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hdenPos, _⟩, _⟩, _⟩, _⟩, _⟩, hDec⟩ := hchk
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  have hU : D.rho < upperRadius := hT.1
  refine phys_leaf_excluded hchkSave
    { faceVal := oracleBoundVal cert.faceBounds
      bndVal := oracleBoundVal cert.bndBounds
      oracle := k3OracleValid_of_oracleBoundVal cert.faceBounds cert.bndBounds
      wordIdx := w.wordIdx
      hWordLt := w.hWordLt
      telescoping := fun pvecs hpv => by
        rw [hpv] at hDec
        simp only [Bool.and_eq_true, beq_iff_eq] at hDec
        have hWordOk := List.all_eq_true.mp hDec.2 w.wordIdx (List.mem_range.mpr w.hWordLt)
        set tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        set pvec := pvecs.getD w.wordIdx #[]
        unfold checkPhysWord at hWordOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hWordOk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTriN, hTriB⟩, hTriE⟩, _⟩, _⟩, _⟩, hTriBsz⟩,
          hFaceIdxSz⟩, hBndIdxSz⟩, _⟩, _⟩, ⟨hBal, _⟩⟩ := hWordOk
        have hTriND : tri.nVerts = D.m := hTriN.trans hN
        have hTriBD : tri.B = D.B := hTriB.trans hB
        have hTriBCard : tri.bndEdges.size = D.B := by omega
        have hBal' : checkPhysEdgeBalance tri
            ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
            ((List.range tri.nEdges).toArray.map fun ei =>
              pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true := by
          simpa [hTriN, hTriE] using hBal
        have hCons := physTri_telescoping_conservation_shifted D hU hdenNe w.rot
          hTriND hTriBD hTriBCard w.vMap w.hVBoundShifted w.fMap hBal'
          (checkPhysTriEdgeIncidence_validIdx w.hInc)
          (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts)
        have hFaceLe :
            (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
              (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) f) ≤
            (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
          have h1 : (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
              (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) f) ≤
              ∑ f : D.Face, oracleBoundVal cert.faceBounds
                (tri.faceBoundIdxs.getD (w.fMap f).val 0) := by
            refine Finset.sum_le_sum fun f _ => ?_
            obtain ⟨sp, hord, (⟨t, hc⟩ | ⟨d, hc⟩), hle⟩ := hFaceK2 pvecs hpv f
            · exact (PhysicalFaceBound.ofCheckFaceTree sp t f hord hc hle).le_bound hU
            · exact (PhysicalFaceBound.ofAutoCheckFace sp d f hord hc hle).le_bound hU
          have h2 : (∑ f : D.Face, oracleBoundVal cert.faceBounds
              (tri.faceBoundIdxs.getD (w.fMap f).val 0)) =
              (tri.faceBoundIdxs.toList.map (oracleBoundVal cert.faceBounds)).sum := by
            rw [← Equiv.sum_comp w.fMap.symm]
            simp only [Equiv.apply_symm_apply]
            rw [← Equiv.sum_comp (finCongr hFaceIdxSz)]
            rw [Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk]
            have hlt : i < tri.faceBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hlt]
          linarith
        have hBndLe :
            (∑ j : Fin D.B, physTriBndWeightShifted D cert.den tri pvec w.rot
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) j) ≤
            (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
          have h1 : (∑ j : Fin D.B, physTriBndWeightShifted D cert.den tri pvec w.rot
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) j) ≤
              ∑ j : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD j.val 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            obtain ⟨sp, hQ, hl, (⟨t, hc⟩ | ⟨d, hc⟩), hle⟩ := hBndK2 pvecs hpv j
            · exact (PhysicalBndBound.ofOrdinaryTree sp t (ownerStep D w.rot j) hQ hl hc hle).le_bound hU
            · exact (PhysicalBndBound.ofOrdinaryAuto sp d (ownerStep D w.rot j) hQ hl hc hle).le_bound hU
          have h2 : (∑ j : Fin D.B, oracleBoundVal cert.bndBounds (tri.bndBoundIdxs.getD j.val 0)) =
              (tri.bndBoundIdxs.toList.map (oracleBoundVal cert.bndBounds)).sum := by
            have hBndEq : tri.bndBoundIdxs.size = D.B := hBndIdxSz.trans hB
            rw [← Equiv.sum_comp (finCongr hBndEq)]
            rw [Fin.sum_univ_def]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList,
              finCongr, Equiv.coe_fn_mk]
            have hlt : i < tri.bndBoundIdxs.size := by simpa using hi2
            simp [Array.getD, hlt]
          linarith
        dsimp only at hCons ⊢
        have hIntSumEq :
            ((List.range (tri.nVerts - tri.B)).map fun k => pvec.getD (1 + tri.B + k) 0).sum =
            ((List.range (cert.nTarget - cert.B)).map fun k => pvec.getD (1 + cert.B + k) 0).sum := by
          rw [hTriN, hTriB]
        rw [hIntSumEq] at hCons
        have hNegEq :
            (((-2 * (pvec.getD 0 0 +
              ((List.range (cert.nTarget - cert.B)).map fun k =>
                pvec.getD (1 + cert.B + k) 0).sum) : Int) : ℝ) / (cert.den : ℝ)) * Real.pi =
            -(2 * Real.pi *
              (((pvec.getD 0 0 +
                ((List.range (cert.nTarget - cert.B)).map fun k =>
                  pvec.getD (1 + cert.B + k) 0).sum : Int) : ℝ) / (cert.den : ℝ))) := by
          push_cast; ring
        linarith }

theorem physLeafTriWitness_of_coreBlockCover_rot
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : PhysLeafCert) (hchk : checkPhysLeaf cert = true)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (sid : Nat)
    (hComplete : PhysLeafWordComplete cert sid
      (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))) :
    (physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
      deepMap centralTriFaces hCentralCover sid hComplete).rot =
    (supIdx (extractCentralPatchData D hT hCore)
      ⟨(extractCentralPatchData D hT hCore).size - 1,
        by have := centralPatch_size_pos D hT (extractCentralPatchData D hT hCore); omega⟩).val :=
  rfl

/-- **Zero-Rotation Direct `Frontend.SkeletonForward.phys_leaf_forward_excluded_of_cover` Hook**:
when the canonical boundary rotation vanishes (`rot % D.B = 0`), directly invokes
`phys_leaf_forward_excluded_of_cover` with the constructively built
`(w.wordIdx, w.vMap, w.fMap, w.edgeVerts)`. -/
theorem phys_leaf_excluded_of_core_complete_zero_rot
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : PhysLeafCert) (hchk : checkPhysLeaf cert = true)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (sid : Nat)
    (hComplete : PhysLeafWordComplete cert sid
      (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))
      (k1FullFaces D.B (shellCount D) centralTriFaces
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))))
    (hRotZero :
      (supIdx (extractCentralPatchData D hT hCore)
        ⟨(extractCentralPatchData D hT hCore).size - 1,
          by have := centralPatch_size_pos D hT (extractCentralPatchData D hT hCore); omega⟩).val %
        D.B = 0)
    (hFaceK2 :
      let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
        deepMap centralTriFaces hCentralCover sid hComplete
      ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
        let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD w.wordIdx #[]
        ∀ f : D.Face,
          ∃ (sp : FaceSpec),
            (sp.ordered = false ∨ IsSymmetricFaceSpec sp) ∧
            ((∃ t : BoxTree 2,
                checkFaceTree sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (w.fMap f).val 0) 0) t = true) ∨
             (∃ depth : Nat,
                autoCheckFace sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (w.fMap f).val 0) 0) depth = true)) ∧
            physTriFaceWeight D cert.den tri pvec (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) f ≤
              physicalFaceWeight sp D f)
    (hBndK2 :
      let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
        deepMap centralTriFaces hCentralCover sid hComplete
      ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
        let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        let pvec := pvecs.getD w.wordIdx #[]
        ∀ k : Fin D.B,
          ∃ (sp : BoundarySpec),
            AtScaleU30 sp ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ) ∧
            ((∃ t : BoxTree 3,
                checkBoundaryTree sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) t = true) ∨
             (∃ depth : Nat,
                autoCheckBoundary sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD k.val 0) 0) depth = true)) ∧
            physTriBndWeight D cert.den tri pvec
              (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) k ≤
              boundaryEdgeWeight sp D k (D.boundary.next k)) :
    False := by
  let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
    deepMap centralTriFaces hCentralCover sid hComplete
  have hVBound : ∀ k : Fin D.B, (w.vMap (D.boundary.owner k)).val = k.val := by
    intro k
    have h := w.hVBoundShifted k
    have hrotEq : w.rot % D.B = 0 := by
      rw [physLeafTriWitness_of_coreBlockCover_rot]; exact hRotZero
    rwa [ownerStep_zero_mod D hrotEq k] at h
  exact phys_leaf_forward_excluded_of_cover D hT hchk w.wordIdx w.hWordLt hN hB
    w.vMap hVBound w.fMap w.edgeVerts hFaceK2 hBndK2

/-! ### Section 5: `Cand`/`K5` Leaf Dispatch & Unified End-to-End `PartitionTree` Exclusion -/

/-- Exact bridge from `Frontend.SkeletonForward.ForwardK1TriangulationMatch`
to `CyclicDP.GlobalOracleRealization.PhysicalK1TriangulationMatch` (zero extra hypotheses). -/
def forwardK1Match_to_physicalK1
    {D : RadialStrictVoronoiCover 30 radius} {n B : Nat} {k1Faces : Array TriFace}
    (m : ForwardK1TriangulationMatch D n B k1Faces) :
    PhysicalK1TriangulationMatch D n B k1Faces where
  hB := m.hB
  rot := m.rot
  vK1 := m.vK1
  hBound j hj := m.hBound j hj
  hK1Face := m.hK1Face

private def physicalK1Match_castDims
    {D : RadialStrictVoronoiCover 30 radius}
    {n1 n2 B1 B2 : Nat} {f1 f2 : Array TriFace}
    (hn : n1 = n2) (hB : B1 = B2) (hf : f1 = f2)
    (m : PhysicalK1TriangulationMatch D n1 B1 f1) :
    PhysicalK1TriangulationMatch D n2 B2 f2 := by
  subst hn; subst hB; subst hf; exact m

/-- Completeness predicate for a `PartitionTree` `CAND` leaf word set `ws`:
every word `w ∈ ws` is certified to embed into one of the 21 candidate leaves
via `checkFacesEdgesInCandidateLeafIso`. -/
def CandWordSetComplete (B K : Nat) (centralTriFaces : Array TriFace)
    (ws : List (List Nat)) : Prop :=
  ∀ w ∈ ws, ∃ (k : Fin 21) (shift : Nat) (isoMap isoInv : Array Nat),
    checkFacesEdgesInCandidateLeafIso k
      (k1FullFaces B K centralTriFaces w) shift isoMap isoInv = true

/-- **Deterministic `CAND` Leaf Dispatch Hook from `CoreBlockCover D`**:
discharges any `CAND` leaf reached by `routePartitionTree_of_coreBlockCover`
by invoking `Frontend.SkeletonForward.candLeaf_forward_excluded_of_cover`. -/
theorem candLeaf_dispatch_of_wordInSet
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hm : D.m = 30) (hB : D.B = 16)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    {ws : List (List Nat)}
    (hMem : extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)) ∈ ws)
    (hCandComp : CandWordSetComplete D.B (shellCount D) centralTriFaces ws) :
    False := by
  obtain ⟨k, shift, isoMap, isoInv, hIso⟩ := hCandComp _ hMem
  exact candLeaf_forward_excluded_of_cover D hT hCore hClean hm hB deepMap
    centralTriFaces hCentralCover k shift isoMap isoInv hIso

/-- Completeness predicate for a `PartitionTree` `K5` leaf word set `ws`:
every word `w ∈ ws` has either a checked `HermitianCert` matching `k1FullFaces`
or a checked `SchurRLTCert` matching `k1FullFaces` via `checkK1FaceIso`. -/
def K5WordSetComplete (D : RadialStrictVoronoiCover 30 radius)
    (centralTriFaces : Array TriFace) (ws : List (List Nat)) : Prop :=
  ∀ w ∈ ws,
    (∃ (cert : HermitianCert),
      checkHermitianCert cert = true ∧
      cert.n = D.m ∧ cert.B = D.B ∧
      D.rho ≤ (cert.U : ℝ) ∧
      cert.k1Faces = k1FullFaces D.B (shellCount D) centralTriFaces w) ∨
    (∃ (cert : SchurRLTCert) (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat),
      checkSchurRLTCert cert = true ∧
      cert.n = D.m ∧ cert.B = D.B ∧
      D.rho ≤ (cert.U : ℝ) ∧
      checkK1FaceIso cert.n cert.B (k1FullFaces D.B (shellCount D) centralTriFaces w)
        cert.faces isoShift isoMirror isoMap isoInv = true)

/-- **Deterministic `K5` Leaf Dispatch Hook from `CoreBlockCover D`**:
discharges any `K5` leaf reached by `routePartitionTree_of_coreBlockCover` by
constructing `PhysicalK1TriangulationMatch` via `k1FullTriangulation_match_of_cover` +
`forwardK1Match_to_physicalK1` and invoking `K5LeafPhysicalDischarge.excluded`. -/
theorem k5Leaf_dispatch_of_wordInSet
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentral : ∀ f ∈ centralTriFaces.toList,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ orient (D.center (vK1 ⟨D.B + f.1, ha⟩))
                     (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
                     (D.center (vK1 ⟨D.B + f.2.2, hc⟩)))
    {ws : List (List Nat)}
    (hMem : extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)) ∈ ws)
    (hK5Comp : K5WordSetComplete D centralTriFaces ws) :
    False := by
  let mFwd := k1FullTriangulation_match_of_cover D hT hCore hClean deepMap centralTriFaces hCentral
  let mPhys := forwardK1Match_to_physicalK1 mFwd
  rcases hK5Comp _ hMem with
    ⟨cert, hchk, hcn, hcb, hU, hfaces⟩ |
    ⟨cert, isoShift, isoMirror, isoMap, isoInv, hchk, hcn, hcb, hU, hIso⟩
  · have mCast : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces :=
      physicalK1Match_castDims hcn.symm hcb.symm hfaces.symm mPhys
    exact (K5LeafPhysicalDischarge.ofHermitianK1 cert hchk hU mCast).excluded
  · have mCast : PhysicalK1TriangulationMatch D cert.n cert.B
        (k1FullFaces D.B (shellCount D) centralTriFaces
          (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))) :=
      physicalK1Match_castDims hcn.symm hcb.symm rfl mPhys
    exact (K5LeafPhysicalDischarge.ofSchurRLTK1 cert hchk hU _ isoShift isoMirror isoMap isoInv
      hIso mCast).excluded

/-- Unified active-leaf completeness discharge on `D` for a `PartitionTree` active leaf
`ob` (`ob.kind = .active lid`): either a `k301` `FixedSkeletonDPCert` with
`K301TransitionComplete` and `DPFilterCompatibleWithObligation`, or a `PhysLeafCert`
with `PhysLeafWordComplete`. -/
inductive ActiveLeafCompleteDischarge
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (hKPos : 0 < dom.K)
    (shift : Nat) (mirror : Bool)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩}) : Prop where
  | ofK301DP
      (cert : FixedSkeletonDPCert)
      (hchk : checkFixedSkeletonDP cert = true)
      (hCertK : cert.K = dom.K)
      (hE1False : cert.filter.e1Flag = false)
      (localCode : K301LocalState → Nat)
      (termSpec : Nat → K301LocalState → K301LocalState →
        Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
      (hComplete : K301TransitionComplete cert localCode termSpec)
      (hCompat : DPFilterCompatibleWithObligation dom sk ob cert.filter)
      (tableProofs : ∀ j < cert.kTables,
        PhysicalTableTelescoping D cert
          (buildK301CycleSteps cert localCode termSpec
            (fun t => k301LocalAt
              (extractedShellWord D
                (dihedralShellRing D (hCertK.symm ▸ hKPos)
                  (fun u : Fin cert.K =>
                    shellRing (extractCentralPatchData D hT hCore)
                      (u.cast (hK.trans hCertK.symm).symm))
                  shift mirror)) t)
            (buildE1StepTrace false cert.filter.psiMode 0 0 []) none) j)
  | ofPhysLeaf
      (cert : PhysLeafCert)
      (hchk : checkPhysLeaf cert = true)
      (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
      (hComplete : PhysLeafWordComplete cert sk.sid
        (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))
        (k1FullFaces D.B (shellCount D) centralTriFaces
          (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))))
      (hFaceK2 :
        let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
          deepMap centralTriFaces hCentralCover sk.sid hComplete
        ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
          let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
          let pvec := pvecs.getD w.wordIdx #[]
          ∀ f : D.Face,
            ∃ (sp : FaceSpec),
              (sp.ordered = false ∨ IsSymmetricFaceSpec sp) ∧
              ((∃ t : BoxTree 2,
                  checkFaceTree sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (w.fMap f).val 0) 0) t = true) ∨
               (∃ depth : Nat,
                  autoCheckFace sp (cert.faceBounds.getD (tri.faceBoundIdxs.getD (w.fMap f).val 0) 0) depth = true)) ∧
              physTriFaceWeight D cert.den tri pvec (fun v => (w.vMap v).val) (fun f => (w.fMap f).val)
                (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) f ≤
                physicalFaceWeight sp D f)
      (hBndK2 :
        let w := physLeafTriWitness_of_coreBlockCover D hT hCore hClean cert hchk hN hB
          deepMap centralTriFaces hCentralCover sk.sid hComplete
        ∀ (pvecs : Array (Array Int)), decodePhysVecs cert = some pvecs →
          let tri := cert.words.getD w.wordIdx ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
          let pvec := pvecs.getD w.wordIdx #[]
          ∀ j : Fin D.B,
            ∃ (sp : BoundarySpec),
              AtScaleU30 sp ∧ (4 : ℝ) ≤ (sp.lMaxSq : ℝ) ∧
              ((∃ t : BoxTree 3,
                  checkBoundaryTree sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD j.val 0) 0) t = true) ∨
               (∃ depth : Nat,
                  autoCheckBoundary sp (cert.bndBounds.getD (tri.bndBoundIdxs.getD j.val 0) 0) depth = true)) ∧
              physTriBndWeightShifted D cert.den tri pvec w.rot
                (physEdgeSqW D w.edgeVerts) (physEdgeLenW D w.edgeVerts) j ≤
                boundaryEdgeWeight sp D (ownerStep D w.rot j) (D.boundary.next (ownerStep D w.rot j)))

/-- **Master End-to-End `PartitionTree` Complete Exclusion from `CoreBlockCover D`**:
deterministically routes raw `D` down a validated `PartitionTree` (automatically refuting
`.empty` leaves via `checkAllEmptyLeaves = true`) and closes `.active` (via `k301` DP
or `PhysLeaf`), `.cand` (via `candLeaf_dispatch_of_wordInSet`), and `.k5` (via
`k5Leaf_dispatch_of_wordInSet`), yielding `False`. -/
theorem partition_tree_complete_excluded_of_core
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat}
    {tree : PartitionTree} {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hN : D.m = dom.nTarget) (hB : D.B = dom.B)
    (hK : shellCount D = dom.K) (hD : deepCount D = dom.d)
    (hGMax : maxFanDegree D ≤ dom.gMax)
    (hRegime : match dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D)
    (sk : SkelMeta) (hskMem : sk ∈ skels.toList) (hSidInDom : sk.sid ∈ dom.sids)
    (hKPos : 0 < dom.K)
    (hHShell : sk.hShell = extractedHShell D
      (dihedralShellRing D hKPos
        (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) 0 false))
    (hEarSpec : ∀ fm ∈ sk.earTips, fm < dom.K ∧ sk.hShell.getD fm 0 = 2)
    (deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D})
    (centralTriFaces : Array TriFace)
    (hCentral : ∀ f ∈ centralTriFaces.toList,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
        ∃ df : D.Face,
          vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
          vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
          0 ≤ orient (D.center (vK1 ⟨D.B + f.1, ha⟩))
                     (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
                     (D.center (vK1 ⟨D.B + f.2.2, hc⟩)))
    (hCentralCover : ∀ df ∈ centralFaces D,
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P deepMap rot
      ∃ g ∈ centralTriFaces.toList,
        ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
          df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩})
    (hActive : ∀ (lid : Nat) (ob : LeafObligation),
      ob ∈ obs → ob.kind = .active lid →
      ActiveLeafCompleteDischarge D hT hCore hClean dom sk ob hK hKPos 0 false
        deepMap centralTriFaces hCentralCover)
    (hCand : ∀ (ob : LeafObligation) (ws : List (List Nat)),
      ob ∈ obs → ob.kind = .cand → (.wordInSet ws, true) ∈ ob.constraints →
      D.m = 30 ∧ D.B = 16 ∧ CandWordSetComplete D.B (shellCount D) centralTriFaces ws)
    (hK5 : ∀ (ob : LeafObligation) (ws : List (List Nat)),
      ob ∈ obs → ob.kind = .k5 → (.wordInSet ws, true) ∈ ob.constraints →
      K5WordSetComplete D centralTriFaces ws) :
    False := by
  have hWordEq :
      extractedShellWord D
        (dihedralShellRing D hKPos
          (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) 0 false) =
      extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)) := by
    apply List.ext_getElem
    · simp [extractedShellWord_length, hK]
    · intro i hi1 hi2
      have hiD : i < dom.K := by simpa [extractedShellWord_length] using hi1
      have hiS : i < shellCount D := by omega
      have h1 : (extractedShellWord D
          (dihedralShellRing D hKPos
            (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) 0 false))[i]'hi1 =
          fanDegree D (dihedralShellRing D hKPos
            (fun t => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm)) 0 false ⟨i, hiD⟩) := by
        simp [extractedShellWord]
      have h2 : (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))[i]'hi2 =
          fanDegree D (shellRing (extractCentralPatchData D hT hCore) ⟨i, hiS⟩) := by
        simp [extractedShellWord]
      rw [h1, h2]
      congr 1
      dsimp only [dihedralShellRing, dihedralShellIdx]
      congr 1; apply Fin.ext
      simp [Nat.mod_eq_of_lt hiD]
  match routePartitionTree_of_coreBlockCover hVal hEmptyOk hSkUniq D hT hCore hClean
      hN hB hK hD hGMax hRegime 0 false sk hskMem hSidInDom hKPos hHShell hEarSpec with
  | .active lid ob _ hobMem hkind hwin =>
      cases hActive lid ob hobMem hkind with
      | ofK301DP cert hchk hCertK hE1False localCode termSpec hComplete hCompat tableProofs =>
          have hFilt0 := wordMatchesDPFilter_of_wordInObligation hKPos hwin hCompat
          have hWeq :
              extractedShellWord D
                (dihedralShellRing D (hCertK.symm ▸ hKPos)
                  (fun u : Fin cert.K =>
                    shellRing (extractCentralPatchData D hT hCore)
                      (u.cast (hK.trans hCertK.symm).symm))
                  0 false) =
              extractedShellWord D
                (dihedralShellRing D hKPos
                  (fun t : Fin dom.K =>
                    shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
                  0 false) := by
            apply List.ext_getElem
            · simp [extractedShellWord_length, hCertK]
            · intro i hi1 hi2
              have hiC : i < cert.K := by simpa [extractedShellWord_length] using hi1
              have hiD : i < dom.K := by simpa [extractedShellWord_length] using hi2
              have h1 : (extractedShellWord D
                  (dihedralShellRing D (hCertK.symm ▸ hKPos)
                    (fun u : Fin cert.K =>
                      shellRing (extractCentralPatchData D hT hCore)
                        (u.cast (hK.trans hCertK.symm).symm))
                    0 false))[i]'hi1 =
                  fanDegree D (shellRing (extractCentralPatchData D hT hCore)
                    ((dihedralShellIdx (hCertK.symm ▸ hKPos) 0 false ⟨i, hiC⟩).cast
                      (hK.trans hCertK.symm).symm)) := by
                simp [extractedShellWord, dihedralShellRing]
              have h2 : (extractedShellWord D
                  (dihedralShellRing D hKPos
                    (fun t : Fin dom.K =>
                      shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
                    0 false))[i]'hi2 =
                  fanDegree D (shellRing (extractCentralPatchData D hT hCore)
                    ((dihedralShellIdx hKPos 0 false ⟨i, hiD⟩).cast hK.symm)) := by
                simp [extractedShellWord, dihedralShellRing]
              rw [h1, h2]
              congr 1; congr 1; apply Fin.ext
              simp [dihedralShellIdx, Nat.mod_eq_of_lt hiC, Nat.mod_eq_of_lt hiD]
          have hFilt : WordMatchesDPFilter cert.filter
              (extractedShellWord D
                (dihedralShellRing D (hCertK.symm ▸ hKPos)
                  (fun u : Fin cert.K =>
                    shellRing (extractCentralPatchData D hT hCore)
                      (u.cast (hK.trans hCertK.symm).symm))
                  0 false)) none := by
            rw [hWeq]; exact hFilt0
          exact fixed_skeleton_excluded_of_core_complete D hT hCore hClean cert hchk
            (hK.trans hCertK.symm) hE1False 0 false localCode termSpec hComplete hFilt tableProofs
      | ofPhysLeaf cert hchk hCN hCB hComplete hFaceK2 hBndK2 =>
          exact phys_leaf_excluded_of_core_complete D hT hCore hClean cert hchk hCN hCB
            deepMap centralTriFaces hCentralCover sk.sid hComplete hFaceK2 hBndK2
  | .cand ob ws hobMem hkind _ hws =>
      obtain ⟨hm30, hB16, hCandComp⟩ := hCand ob ws hobMem hkind hws.1
      exact candLeaf_dispatch_of_wordInSet D hT hCore hClean hm30 hB16
        deepMap centralTriFaces hCentralCover (hWordEq ▸ hws.2) hCandComp
  | .k5 ob ws hobMem hkind _ hws =>
      exact k5Leaf_dispatch_of_wordInSet D hT hCore hClean deepMap centralTriFaces hCentral
        (hWordEq ▸ hws.2) (hK5 ob ws hobMem hkind hws.1)

/-! ### Section 6: Pure-Kernel (`decide +kernel`) Automaton & Router Self-Checks -/

def sampleK301Word : List Nat := [0, 1, 2, 0, 0, 1, 3, 1]

def checkSampleK301Steps : Bool :=
  (List.range sampleK301Word.length).all fun i =>
    k301ValidState 4 (k301LocalAt sampleK301Word i) &&
    k301ValidStep (k301LocalAt sampleK301Word i)
      (k301LocalAt sampleK301Word ((i + 1) % sampleK301Word.length))

theorem k301_step_sample_ok : checkSampleK301Steps = true := by
  decide +kernel

def checkSampleE1Moves6 : Bool :=
  let ms := buildE1Moves6 7 3
  (ms.length == 7) &&
  (List.range 7).all (fun i =>
    let cur := if i == 0 then ⟨false, e1ProxAt 7 3 0⟩ else ms[i - 1]!.next
    (edgeMoves6 cur).contains ms[i]!) &&
  (ms[6]!.next == ⟨true, e1ProxAt 7 3 0⟩)

theorem e1_moves6_sample_ok : checkSampleE1Moves6 = true := by
  decide +kernel

def checkSamplePartitionRoute : Bool :=
  let sk := sampleSkels.getD 0 ⟨0, #[], []⟩
  ((routePartitionTree sampleDomain sk [2, 1, 1] samplePartitionTree).kind == .k5) &&
  ((routePartitionTree sampleDomain sk [1, 2, 1] samplePartitionTree).kind == .cand) &&
  ((routePartitionTree sampleDomain sk [1, 1, 2] samplePartitionTree).kind == .active 0)

theorem route_sample_tree_ok : checkSamplePartitionRoute = true := by
  decide +kernel

/-- Minimal exact planar disk triangulation (`N = 4, B = 3, E = 6, F = 3`: one interior
vertex `3` joined to boundary cycle `0 - 1 - 2 - 0`) verifying `checkPhysTriEdgeIncidence`
and `checkPhysTriMatchesK1Faces` in the pure kernel. -/
def samplePhysWord4 : PhysWordTri where
  sid := 0
  word := [3]
  nVerts := 4
  B := 3
  nEdges := 6
  faces := #[
    #[(3, 0, 1), (0, 4, 1), (1, 3, -1)],
    #[(3, 1, 1), (1, 5, 1), (2, 4, -1)],
    #[(3, 2, 1), (2, 3, 1), (0, 5, -1)]
  ]
  bndEdges := #[(0, 1, 0), (1, 2, 1), (2, 0, 2)]
  faceBoundIdxs := #[0, 0, 0]
  bndBoundIdxs := #[0, 0, 0]

def sampleK1Faces4 : Array TriFace :=
  #[(0, 1, 3), (1, 2, 3), (2, 0, 3)]

theorem phys_tri_incidence_sample_ok :
    (checkPhysTriEdgeIncidence samplePhysWord4 &&
     checkPhysTriMatchesK1Faces samplePhysWord4 sampleK1Faces4) = true := by
  decide +kernel

/-- Ear-carry propagation self-check (`fu = 0 → fm = 1 → fv = 2`, `g[fu] = 2`):
verifies `advanceDPState` carries `g[fu] = 2` into `t = fm`, accepts `tr.earCarryG = 2`,
rejects clobbered `tr.earCarryG = 0`, and resets `earCarryG = 0` at `t = fv`. -/
def checkSampleEarCarry : Bool :=
  let spec : DPFilterSpec := {
    K := 4, B0 := 5, gLo := 0, gHi := 2, gMaxTip := 2,
    c2Flag := false, e1Flag := false, psiMode := .off,
    posLo := #[0, 1, 0, 0], posHi := #[2, 2, 2, 2],
    isOrd := #[true, false, true, true],
    earFu := [0], earFm := [1],
    reqHasZero := none, reqDegS5 := none, reqNonportZ := none,
    reqMaxG2 := none, reqNoOrd00 := none, reqNoOrd000 := none,
    exclWords := []
  }
  let mkTr (gc gn ecg : Nat) : DPTransEdge :=
    { srcLocal := 0, dstLocal := 0, gCur := gc, gNext := gn,
      srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
      isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := ecg,
      tableTerms := #[] }
  match initDPState spec 0 2 0 with
  | none => false
  | some st0 =>
      match advanceDPState spec 0 st0 (mkTr 2 1 0) with
      | none => false
      | some st1 =>
          let rejectBad := (advanceDPState spec 1 st1 (mkTr 1 1 0)).isNone
          match advanceDPState spec 1 st1 (mkTr 1 1 2) with
          | none => false
          | some st2 =>
              match advanceDPState spec 2 st2 (mkTr 1 1 0) with
              | none => false
              | some st3 =>
                  (st0.earCarryG == 2) && (st1.earCarryG == 2) && rejectBad &&
                  (st2.earCarryG == 0) && (st3.earCarryG == 0) &&
                  acceptFinalDPState spec 0 2 0 st3 (mkTr 1 2 0)

theorem ear_carry_sample_ok : checkSampleEarCarry = true := by
  decide +kernel

end DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
