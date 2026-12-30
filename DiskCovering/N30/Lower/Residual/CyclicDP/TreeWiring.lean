module

public import DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Companion final-wiring module completing the remaining `CyclicDP` (`k301`) and
`PartitionTree` closure pieces alongside `CyclicDP.LedgerWiring`:

1. **Single-Cap (`c2Flag ≠ 0, e1Flag = 0`) & Excised-Ear (`e1Flag ≠ 0`) Role-Ledger Automation**:
   Provides table-free combinatorial match structures (`Skel301CapMatch`, `Skel301ExcisedMatch`)
   and exact `overrideStepTermSpec` transition-completeness wrappers so
   `cyclicDP_telescoping_auto_singleCap`, `cyclicDP_telescoping_auto_excisedEar`, and
   `cyclicDP_bundle_final_closed` discharge `CyclicDPTableTelescoping` and close `False`
   across all three `k301` modes (`.cleanOrd`, `.singleCap`, `.excisedEar`) with zero manual
   `CoreFullRolePlan301` / `K301FullRoleLedger` / `CleanExcisedRolePlan301` construction
   (supporting both `psiMode ∈ {0, 3}` and `mirror ∈ {false, true}`).
2. **Direct Gauge-Shifted Memoized Online-`VoronoiK2` Sum Verifier for `PhysLeaf`**:
   Shifts every face by `c = min(p0, p1, p2)` and every boundary edge by
   `(L + c, pi - c, pj - c)` with `c = min(pi, pj)`, deduplicating via `K2Map` and checking
   `upperPiRat (-2 * (lInt + intPSum) + fShift - bShift) cert.den + fSum + bSum < 0`
   (zero reliance on `cert.faceBounds` or `cert.bndBounds`!), together with full kernel
   soundness `physLeaf_onlineSum_excluded_of_cover` and `physLeaf_onlineSum_payload_excluded_of_cover`.
3. **`PartitionTree` Final Dispatch (`partitionTree_cell_final_closed`)**:
   Packages `PTFinalActiveWitness` using `cyclicDP_telescoping_auto_cleanOrd` (`CyclicDP`),
   `physLeaf_onlineSum_payload_excluded_of_cover` (`PhysLeaf`), `NativeCandDischarge` (`Cand`),
   and `GlobalOracleK5ShardWitness` (`K5`), plus `partitionTree_skelPartition_cell_final_closed`
   for all `13` skeleton-partitioned `d = 3..5` cells.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec FaceDomain)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (GlobalDualWeights dualFaceWeight ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert FaceVertexAlignment BoundaryWeightAlignment)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites oooBoundaryEdges maxFanDegree zeroFanCount singleEarCount quadCapCount
   attachedLeafCount isRawOOOEars isSingleEar boundaryPrev boundaryEdgeFace
   disjoint_shell_deep seven_le_boundary)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DPTransEdge TableTermSpec FixedSkeletonDPCert PhysWordTri PhysLeafCert
   LeafObligation DomainSpec SkelMeta validatePartitionTree
   decodePhysVecs checkPhysSlotCap checkPhysEdgeBalance noDupWordPairsAux
   upperPiRat upperPiRat_ge wordInObligation checkFixedSkeletonDP checkDPSchemaMode)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (allTableFaceIdxs allTableBndIdxs allTablePiAngleNum physTriFaceWeight oracleBoundVal
   dualCutBoundaryWeight)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing dihedralShellRing physEdgeSqW physEdgeLenW)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (extractCentralTriangulation_of_cover)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox gReqByB extractDomainPoint)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (SkeletonPartitionSpec skeletonPartitionTable)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (K301LocalState k301LocalCode k301LocalAt k301LocalAt_fst k301LocalAt_valid k301LocalAt_step
   k301ValidState k301ValidStep k301ValidCapStep k301PosAllowed WordMatchesDPFilter
   E1StepTrace buildE1StepTrace buildK301CycleSteps buildK301CycleSteps_length
   K301TransitionComplete PhysLeafWordComplete physLeafTriWitnessRaw_of_tri
   checkPhysTriEdgeIncidence_props checkPhysTriEdgeIncidence_validIdx
   physTriBndWeightShifted physTriBndWeightShifted_eq_boundaryEdgeWeight
   physTri_telescoping_conservation_shifted stepEarCarryG)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K2Map K2MapEntrySound k2Map_empty_entrySound k2Map_find?_sound k2Map_insert_entrySound
   FaceKey BndKeyInt sortFace3 faceSpecOfKey bndSpecOfIntKey
   mkUnshiftedFaceSpec mkUnshiftedBndSpec faceKey_unshifted_le
   V301 Skel301 SkelMeta301 mkSkelMeta301 BndTable301 K301FullCert K301FullMother K301FullItem
   decodeK301FullCert RawEdge301 rawEdgeToDPTransEdge allowedG301 psiSeqTrans301
   befEdgeCount aftEdgeCount stepBndEdgeCount skel301WellFormed listNoDupBool_iff
   mkItem301DPCert mkItem301RawCert mkItem301Filter dpFilter_posAllowed_props
   buildItem301RawGraph selectRawTermSpec K301BundleValid K301OnlineTransitionComplete
   stepBndEdgeCounts_sum_eq_word_sum k301_cycle_witness_of_online_complete_e1)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound checkNativePayload toNKFaceSpec toNKBoundarySpec)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePhysLeafBundleFromPayload decodePartitionTreeBundleFromPayload
   checkPartitionTreeBundleFromPayload_sound)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalShellWord canonicalK1Faces
   canonicalDihedralWord canonicalDihedralHShell canonicalDihedralWord_cast
   checkBundleSkelsMeta checkBundleSkelsMeta_sound
   physTriFaceSpec physTriBndSpec physTriBndSpec_atScaleU30 physTriBndSpec_lMaxSq
   dualFaceWeight_le_of_shiftedFaceKey dualBoundaryWeight_le_of_shiftedBndKey
   dualCutBoundaryWeight_le_of_shiftedBndKey
   CyclicDPTableTelescoping fixed_skeleton_excluded_of_cycleWitness
   k301_fullComplex_telescoping_of_gaugeShifted k301_excisedEar_telescoping_of_gaugeShifted)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift compressCapWord canonicalDihedralWord_length canonicalCapWord_sum_pos
   checkSkel301EarTips checkSkel301EarTips_sound
   checkDPFilterCompat checkDPFilterCompat_sound
   checkPhysLeafWordComplete checkPhysLeafWordComplete_sound
   checkNativePTreePayload checkNativePhysLeafPayload
   checkNativeHermitianPayload checkNativeSchurPayload
   findSkelBySid_mem NativeCandDischarge
   excisedEarWord excisedEarWord_length excisedEarWord_sum_eq_B0
   excisedCutPos excisedCutPos_lt_sum
   wordMatchesDPFilter_k301_cleanOrd wordMatchesDPFilter_k301_singleCap
   wordMatchesDPFilter_k301_excisedEar
   k301_excisedPsi_nonpos_of_endpoints
   domainPoint_mem_props regime_match_of_regimeSet)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (K301ItemRawWitnessEx native_checkK301FullFromPayload_raw_sound_ex
   canonicalEdgeFlux301 canonicalEdgeFlux301_swap
   canonicalEdgeFlux301_boundary canonicalEdgeFlux301_cutChord
   oooBoundaryEdges_empty_of_counts_zero singleEar_oooBoundaryEdges_eq_of_cover
   maxFanDegree_le_of_gReqByB canonicalDihedralWord_le_of_gReqByB
   attachedLeafCount_zero_of_domainBox maxFanDegree_le_of_domainBox
   noOrd00_of_zeroFan_le_one
   findSkelIdxByHShellDihedral findSkelIdxByHShellDihedral_sound
   findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree
   GlobalOracleK5ShardWitness globalOracle_k5_shard_final_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
  (SymFaceDesc SymBndDesc mkFaceKeyGauge TermSpecOf
   dddSymDescs ordStepSymDescs capStepSymDescs
   buildItem301RawGraph_termSpec k2BoundaryCert_mirror_swap
   finset_toList_map_perm_of_equiv finset_sum_eq_list_sum_of_equiv
   allTableTermSpec_of_steps buildGlobalDualWeights301Mir
   FaceMatchesSymDesc BndMatchesSymDesc CutMatchesSymDesc
   cleanCycleSymDescs earFu0 Skel301CleanMatch cyclicDP_telescoping_auto_cleanOrd)
open DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
  (extract_cyclicDP_bundle extract_ptree_bundle)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges positiveTriangle_valid positiveTriangle_vertices)
open DiskCovering.Geometry.Basic (vsub length)
open scoped BigOperators Classical

/-! ## Section 1: Exact `termSpec` Overrides, Mirror Bounds & Helpers -/

/-- Exact tuple overriding one `(t, sc, sn, u0, p0, u1, p1, isCut, isCap, capBAdd, cg)` entry
in a `termSpec` callback. -/
abbrev StepTermOverride :=
  K301LocalState × K301LocalState × Bool × Nat × Bool × Nat × Bool × Bool × Nat × Nat ×
    Array TableTermSpec

/-- Override `base` at step `t` whenever `ov t = some entry` and all metadata fields match. -/
def overrideStepTermSpec
    (base : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (ov : Nat → Option StepTermOverride) :
    Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec :=
  fun t sc sn u0 p0 u1 p1 isCut isCap capBAdd cg =>
    match ov t with
    | some (sc', sn', u0', p0', u1', p1', isCut', isCap', capBAdd', cg', ts) =>
      if sc == sc' && sn == sn' && u0 == u0' && p0 == p0' && u1 == u1' && p1 == p1' &&
         isCut == isCut' && isCap == isCap' && capBAdd == capBAdd' && cg == cg'
      then ts
      else base t sc sn u0 p0 u1 p1 isCut isCap capBAdd cg
    | none => base t sc sn u0 p0 u1 p1 isCut isCap capBAdd cg

private theorem overrideStepTermSpec_hit
    (base : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (ov : Nat → Option StepTermOverride)
    {t : Nat} {sc sn : K301LocalState}
    {u0 : Bool} {p0 : Nat} {u1 : Bool} {p1 : Nat} {isCut isCap : Bool} {capBAdd cg : Nat}
    {ts : Array TableTermSpec}
    (hOv : ov t = some (sc, sn, u0, p0, u1, p1, isCut, isCap, capBAdd, cg, ts)) :
    overrideStepTermSpec base ov t sc sn u0 p0 u1 p1 isCut isCap capBAdd cg = ts := by
  simp [overrideStepTermSpec, hOv]

/-- Overriding `termSpec` with verified edges already present in `cert.stepEdges[t]` preserves
`K301OnlineTransitionComplete` identically. -/
theorem K301OnlineTransitionComplete.override
    {cert : FixedSkeletonDPCert} {localCode : K301LocalState → Nat}
    {base : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec}
    (hBase : K301OnlineTransitionComplete cert localCode base)
    (ov : Nat → Option StepTermOverride)
    (hOvMem : ∀ (t : Nat), t < cert.K → ∀ sc sn u0 p0 u1 p1 isCut isCap capBAdd cg ts,
      ov t = some (sc, sn, u0, p0, u1, p1, isCut, isCap, capBAdd, cg, ts) →
      { srcLocal := localCode sc, dstLocal := localCode sn, gCur := sc.1, gNext := sn.1,
        srcE1Used := u0, srcE1Prox := p0, dstE1Used := u1, dstE1Prox := p1,
        isCutStep := isCut, isCapStep := isCap, capBAdd := capBAdd, earCarryG := cg,
        tableTerms := ts } ∈ (cert.stepEdges.getD t #[]).toList) :
    K301OnlineTransitionComplete cert localCode (overrideStepTermSpec base ov) where
  start_complete := hBase.start_complete
  ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hreach hcg := by
    dsimp only [overrideStepTermSpec]
    cases hov : ov t with
    | none => exact hBase.ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hreach hcg
    | some e =>
      rcases e with ⟨sc', sn', u0', p0', u1', p1', isCut', isCap', capBAdd', cg', ts⟩
      by_cases hm : (sc == sc' && sn == sn' && u0 == u0' && p0 == p0' && u1 == u1' && p1 == p1' &&
          isCut == isCut' && false == isCap' && 0 == capBAdd' &&
          (if cert.filter.earFm.contains t then carryG else 0) == cg') = true
      · simp only [hm, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hm
        exact hOvMem t ht sc sn u0 p0 u1 p1 isCut false 0 _ ts hov
      · have hf := Bool.eq_false_iff.mpr hm
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact hBase.ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hreach hcg
  cap_step_complete hc2 t ht sc sn capBAdd carryG hsc hsn hcap hcb hp1 hp2 hcg := by
    dsimp only [overrideStepTermSpec]
    cases hov : ov t with
    | none => exact hBase.cap_step_complete hc2 t ht sc sn capBAdd carryG hsc hsn hcap hcb hp1 hp2 hcg
    | some e =>
      rcases e with ⟨sc', sn', u0', p0', u1', p1', isCut', isCap', capBAdd', cg', ts⟩
      by_cases hm : (sc == sc' && sn == sn' && false == u0' && 0 == p0' && false == u1' && 0 == p1' &&
          false == isCut' && true == isCap' && capBAdd == capBAdd' &&
          (if cert.filter.earFm.contains t then carryG else 0) == cg') = true
      · simp only [hm, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hm
        exact hOvMem t ht sc sn false 0 false 0 false true capBAdd _ ts hov
      · have hf := Bool.eq_false_iff.mpr hm
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact hBase.cap_step_complete hc2 t ht sc sn capBAdd carryG hsc hsn hcap hcb hp1 hp2 hcg

/-- Overriding `termSpec` with verified edges already present in `cert.stepEdges[t]` preserves
`K301TransitionComplete` identically. -/
theorem K301TransitionComplete.override
    {cert : FixedSkeletonDPCert} {localCode : K301LocalState → Nat}
    {base : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec}
    (hBase : K301TransitionComplete cert localCode base)
    (ov : Nat → Option StepTermOverride)
    (hOvMem : ∀ (t : Nat), t < cert.K → ∀ sc sn u0 p0 u1 p1 isCut isCap capBAdd cg ts,
      ov t = some (sc, sn, u0, p0, u1, p1, isCut, isCap, capBAdd, cg, ts) →
      { srcLocal := localCode sc, dstLocal := localCode sn, gCur := sc.1, gNext := sn.1,
        srcE1Used := u0, srcE1Prox := p0, dstE1Used := u1, dstE1Prox := p1,
        isCutStep := isCut, isCapStep := isCap, capBAdd := capBAdd, earCarryG := cg,
        tableTerms := ts } ∈ (cert.stepEdges.getD t #[]).toList) :
    K301TransitionComplete cert localCode (overrideStepTermSpec base ov) where
  start_complete := hBase.start_complete
  ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hval hcg := by
    dsimp only [overrideStepTermSpec]
    cases hov : ov t with
    | none => exact hBase.ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hval hcg
    | some e =>
      rcases e with ⟨sc', sn', u0', p0', u1', p1', isCut', isCap', capBAdd', cg', ts⟩
      by_cases hm : (sc == sc' && sn == sn' && u0 == u0' && p0 == p0' && u1 == u1' && p1 == p1' &&
          isCut == isCut' && false == isCap' && 0 == capBAdd' &&
          (if cert.filter.earFm.contains t then carryG else 0) == cg') = true
      · simp only [hm, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hm
        exact hOvMem t ht sc sn u0 p0 u1 p1 isCut false 0 _ ts hov
      · have hf := Bool.eq_false_iff.mpr hm
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact hBase.ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hval hcg
  cap_step_complete hc2 t ht sc sn capBAdd carryG hsc hsn hcap hcb hp1 hp2 hcg := by
    dsimp only [overrideStepTermSpec]
    cases hov : ov t with
    | none => exact hBase.cap_step_complete hc2 t ht sc sn capBAdd carryG hsc hsn hcap hcb hp1 hp2 hcg
    | some e =>
      rcases e with ⟨sc', sn', u0', p0', u1', p1', isCut', isCap', capBAdd', cg', ts⟩
      by_cases hm : (sc == sc' && sn == sn' && false == u0' && 0 == p0' && false == u1' && 0 == p1' &&
          false == isCut' && true == isCap' && capBAdd == capBAdd' &&
          (if cert.filter.earFm.contains t then carryG else 0) == cg') = true
      · simp only [hm, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hm
        exact hOvMem t ht sc sn false 0 false 0 false true capBAdd _ ts hov
      · have hf := Bool.eq_false_iff.mpr hm
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact hBase.cap_step_complete hc2 t ht sc sn capBAdd carryG hsc hsn hcap hcb hp1 hp2 hcg

private theorem array_getD_eq_getElem_pt {α : Type*} (a : Array α) {i : Nat} (hi : i < a.size)
    (d : α) : a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

private theorem foldl_range_add_eq_sum_pt (n : Nat) (f : Nat → Int) :
    ∀ (a : Int), (List.range n).foldl (fun acc j => acc + f j) a =
      a + ((List.range n).map f).sum := by
  induction n with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
        ih a]
    ring

private theorem sum_interiorSites_eq_deep_add_shell_pt
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : Fin D.m → Int) :
    (∑ v ∈ D.interiorSites, f v) =
      (∑ v ∈ DeepSites D, f v) + (∑ v ∈ ShellSites D, f v) := by
  have hUn : D.interiorSites = ShellSites D ∪ DeepSites D := by
    ext v
    simp only [Finset.mem_union]
    exact ⟨fun hv => by
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D v with hb | hs | hd
      · exact absurd hb ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hv)
      · exact Or.inl hs
      · exact Or.inr hd,
      fun h => h.elim (fun hv => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hv)
                      (fun hv => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv)⟩
  rw [hUn, Finset.sum_union (disjoint_shell_deep D), add_comm]

private theorem buildK301CycleSteps_none_getElem_pt
    (cert : FixedSkeletonDPCert) (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (stOf : Nat → K301LocalState) (e1Tr : E1StepTrace)
    (t : Nat) (ht : t < (buildK301CycleSteps cert localCode termSpec stOf e1Tr none).length) :
    ((buildK301CycleSteps cert localCode termSpec stOf e1Tr none)[t]'ht).tableTerms =
      let sc := stOf t
      let sn := stOf ((t + 1) % cert.K)
      let cg := stepEarCarryG cert.filter stOf t
      termSpec t sc sn (e1Tr.srcUsed t) (e1Tr.srcProx t)
        (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t) false 0 cg := by
  simp [buildK301CycleSteps]

private theorem buildK301CycleSteps_some_getElem_pt
    (cert : FixedSkeletonDPCert) (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (stOf : Nat → K301LocalState) (e1Tr : E1StepTrace) (capIdx capAdd : Nat)
    (t : Nat) (ht : t < (buildK301CycleSteps cert localCode termSpec stOf e1Tr (some (capIdx, capAdd))).length) :
    ((buildK301CycleSteps cert localCode termSpec stOf e1Tr (some (capIdx, capAdd)))[t]'ht).tableTerms =
      let sc := stOf t
      let sn := stOf ((t + 1) % cert.K)
      let cg := stepEarCarryG cert.filter stOf t
      let isCap := decide (t = capIdx)
      let bAdd := if t = capIdx then capAdd else 0
      termSpec t sc sn false 0 false 0 false isCap bAdd cg := by
  simp [buildK301CycleSteps]

private theorem mkRat_cast_real_pt {z den : Int} (hden : 0 < den) :
    ((mkRat z den.toNat : ℚ) : ℝ) = (z : ℝ) / (den : ℝ) := by
  rw [Rat.mkRat_eq_div]
  push_cast
  have hd : (den.toNat : ℝ) = (den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
  rw [hd]

private theorem mkRat_eq_div_of_pos {z den : Int} (hden : 0 < den) :
    (mkRat z den.toNat : ℚ) = (z : ℚ) / (den : ℚ) := by
  rw [Rat.mkRat_eq_div]
  have hd : (den.toNat : ℚ) = (den : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
  rw [hd]

private theorem bndKey_bound_of_role301_mir_pt
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    (tb : BndTable301) (hden : 0 < tb.den) (mirror : Bool)
    (vRole : Fin D.m → V301)
    (lxInt leInt : Fin D.m × Fin D.m → Int)
    (hlxAnti : ∀ e, lxInt e.swap = -lxInt e)
    (hleAnti : ∀ e, leInt e.swap = -leInt e)
    (wLInt wRInt : Fin D.B → Int)
    (k : Fin D.B)
    {bndBounds : Array Int} {bKeys : Array BndKeyInt} {slot : Nat}
    (hSlotLt : slot < bndBounds.size)
    (hBK2 : ∀ idx < bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (bndBounds.getD idx 0))
    (hKeyEq :
      let ui := D.boundary.owner k
      let uj := D.boundary.owner (D.boundary.next k)
      let oa := if mirror then vRole uj else vRole ui
      let ob := if mirror then vRole ui else vRole uj
      let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
      let wA := if mirror then wRInt k else wLInt k
      let wB := if mirror then wLInt k else wRInt k
      bKeys.getD slot default =
        ⟨tb.den, tb.L + c, pi - c, pj - c, lxInt (ui, uj), leInt (ui, uj),
         (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
         (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
         wA, wB, false⟩) :
    let W := buildGlobalDualWeights301Mir D tb mirror vRole lxInt leInt hlxAnti hleAnti wLInt wRInt
    let c := min (tb.pv (vRole (D.boundary.owner k)))
                 (tb.pv (vRole (D.boundary.owner (D.boundary.next k))))
    DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.dualBoundaryWeight W k ≤
      (bndBounds.getD slot 0 : ℝ) / (S : ℝ) + (((-c : Int) : ℝ) / (tb.den : ℝ)) * Real.pi := by
  intro W c
  have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) :=
    mkRat_cast_real_pt hden
  let ui := D.boundary.owner k
  let uj := D.boundary.owner (D.boundary.next k)
  have hCert := hBK2 slot hSlotLt
  dsimp only at hKeyEq
  cases mirror with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hKeyEq
    rw [hKeyEq] at hCert
    let A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
        (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
          (tb.pv (vRole ui)) (tb.pv (vRole uj)) (lxInt (ui, uj)) (leInt (ui, uj))
          ((tb.p1Map.find? (vRole ui)).getD 0) ((tb.p1Map.find? (vRole uj)).getD 0)
          ((tb.p2Map.find? (vRole ui)).getD 0) ((tb.p2Map.find? (vRole uj)).getD 0)
          (wLInt k) (wRInt k) false) :=
      { hL := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat]
        hpi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hpj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj, ownerStep]
        hlx := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj, ownerStep]
        hle := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj, ownerStep]
        hp1i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp1j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj, ownerStep]
        hp2i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp2j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj, ownerStep]
        hwi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat]
        hwj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat] }
    exact dualBoundaryWeight_le_of_shiftedBndKey D hU W k hden A hCert
  | true =>
    simp only [↓reduceIte] at hKeyEq
    rw [hKeyEq] at hCert
    have hSwap := k2BoundaryCert_mirror_swap hCert
    have hMinComm : min (tb.pv (vRole uj)) (tb.pv (vRole ui)) = c := min_comm _ _
    rw [hMinComm] at hSwap
    have hNegRat (z : Int) : -(mkRat z tb.den.toNat : ℚ) = mkRat (-z) tb.den.toNat := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; push_cast; ring
    have hSpEq : DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.mirrorSwapBoundarySpec (bndSpecOfIntKey 218039432 1000000000
        ⟨tb.den, tb.L + c, tb.pv (vRole uj) - c, tb.pv (vRole ui) - c,
         lxInt (ui, uj), leInt (ui, uj),
         (tb.p1Map.find? (vRole uj)).getD 0, (tb.p1Map.find? (vRole ui)).getD 0,
         (tb.p2Map.find? (vRole uj)).getD 0, (tb.p2Map.find? (vRole ui)).getD 0,
         wRInt k, wLInt k, false⟩) =
        bndSpecOfIntKey 218039432 1000000000
        ⟨tb.den, tb.L + c, tb.pv (vRole ui) - c, tb.pv (vRole uj) - c,
         lxInt (ui, uj), leInt (ui, uj),
         -((tb.p1Map.find? (vRole ui)).getD 0), -((tb.p1Map.find? (vRole uj)).getD 0),
         -((tb.p2Map.find? (vRole ui)).getD 0), -((tb.p2Map.find? (vRole uj)).getD 0),
         wLInt k, wRInt k, false⟩ := by
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.mirrorSwapBoundarySpec bndSpecOfIntKey
      simp only [hNegRat]
    rw [hSpEq] at hSwap
    let A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
        (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
          (tb.pv (vRole ui)) (tb.pv (vRole uj)) (lxInt (ui, uj)) (leInt (ui, uj))
          (-((tb.p1Map.find? (vRole ui)).getD 0)) (-((tb.p1Map.find? (vRole uj)).getD 0))
          (-((tb.p2Map.find? (vRole ui)).getD 0)) (-((tb.p2Map.find? (vRole uj)).getD 0))
          (wLInt k) (wRInt k) false) :=
      { hL := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat]
        hpi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hpj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj, ownerStep]
        hlx := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj, ownerStep]
        hle := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj, ownerStep]
        hp1i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp1j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj, ownerStep]
        hp2i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp2j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj, ownerStep]
        hwi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat]
        hwj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat] }
    exact dualBoundaryWeight_le_of_shiftedBndKey D hU W k hden A hSwap

private theorem cutKey_bound_of_role301_mir_pt
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (tb : BndTable301) (hden : 0 < tb.den) (mirror : Bool)
    (vRole : Fin D.m → V301)
    (lxInt leInt : Fin D.m × Fin D.m → Int)
    (hlxAnti : ∀ e, lxInt e.swap = -lxInt e)
    (hleAnti : ∀ e, leInt e.swap = -leInt e)
    (wLInt wRInt : Fin D.B → Int) (wCutLInt wCutRInt : Int)
    {bndBounds : Array Int} {bKeys : Array BndKeyInt} {slot : Nat}
    (hSlotLt : slot < bndBounds.size)
    (hBK2 : ∀ idx < bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (bKeys.getD idx default))
        (bndBounds.getD idx 0))
    (hKeyEq :
      let ui := D.boundary.owner (ownerPrev D kEar)
      let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
      let oa := if mirror then vRole uj else vRole ui
      let ob := if mirror then vRole ui else vRole uj
      let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
      let wA := if mirror then wCutRInt else wCutLInt
      let wB := if mirror then wCutLInt else wCutRInt
      bKeys.getD slot default =
        ⟨tb.den, tb.L + c, pi - c, pj - c, lxInt (ui, uj), leInt (ui, uj),
         (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
         (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
         wA, wB, true⟩) :
    let W := buildGlobalDualWeights301Mir D tb mirror vRole lxInt leInt hlxAnti hleAnti wLInt wRInt
    let c := min (tb.pv (vRole (D.boundary.owner (ownerPrev D kEar))))
                 (tb.pv (vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))
    dualCutBoundaryWeight W (ownerPrev D kEar)
        ((wCutLInt : ℝ) / (tb.den : ℝ)) ((wCutRInt : ℝ) / (tb.den : ℝ)) ≤
      (bndBounds.getD slot 0 : ℝ) / (S : ℝ) + (((-c : Int) : ℝ) / (tb.den : ℝ)) * Real.pi := by
  intro W c
  have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) :=
    mkRat_cast_real_pt hden
  let ui := D.boundary.owner (ownerPrev D kEar)
  let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
  have hCert := hBK2 slot hSlotLt
  dsimp only at hKeyEq
  cases mirror with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hKeyEq
    rw [hKeyEq] at hCert
    let A : BoundaryWeightAlignment D W (ownerPrev D kEar) 2
        ((wCutLInt : ℝ) / (tb.den : ℝ)) ((wCutRInt : ℝ) / (tb.den : ℝ))
        (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
          (tb.pv (vRole ui)) (tb.pv (vRole uj)) (lxInt (ui, uj)) (leInt (ui, uj))
          ((tb.p1Map.find? (vRole ui)).getD 0) ((tb.p1Map.find? (vRole uj)).getD 0)
          ((tb.p2Map.find? (vRole ui)).getD 0) ((tb.p2Map.find? (vRole uj)).getD 0)
          wCutLInt wCutRInt true) :=
      { hL := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat]
        hpi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hpj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj]
        hlx := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj]
        hle := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj]
        hp1i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp1j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj]
        hp2i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp2j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj]
        hwi := by simp [mkUnshiftedBndSpec, hRat]
        hwj := by simp [mkUnshiftedBndSpec, hRat] }
    exact dualCutBoundaryWeight_le_of_shiftedBndKey D hU hEar W _ _ hden A hCert
  | true =>
    simp only [↓reduceIte] at hKeyEq
    rw [hKeyEq] at hCert
    have hSwap := k2BoundaryCert_mirror_swap hCert
    have hMinComm : min (tb.pv (vRole uj)) (tb.pv (vRole ui)) = c := min_comm _ _
    rw [hMinComm] at hSwap
    have hNegRat (z : Int) : -(mkRat z tb.den.toNat : ℚ) = mkRat (-z) tb.den.toNat := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; push_cast; ring
    have hSpEq : DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.mirrorSwapBoundarySpec (bndSpecOfIntKey 218039432 1000000000
        ⟨tb.den, tb.L + c, tb.pv (vRole uj) - c, tb.pv (vRole ui) - c,
         lxInt (ui, uj), leInt (ui, uj),
         (tb.p1Map.find? (vRole uj)).getD 0, (tb.p1Map.find? (vRole ui)).getD 0,
         (tb.p2Map.find? (vRole uj)).getD 0, (tb.p2Map.find? (vRole ui)).getD 0,
         wCutRInt, wCutLInt, true⟩) =
        bndSpecOfIntKey 218039432 1000000000
        ⟨tb.den, tb.L + c, tb.pv (vRole ui) - c, tb.pv (vRole uj) - c,
         lxInt (ui, uj), leInt (ui, uj),
         -((tb.p1Map.find? (vRole ui)).getD 0), -((tb.p1Map.find? (vRole uj)).getD 0),
         -((tb.p2Map.find? (vRole ui)).getD 0), -((tb.p2Map.find? (vRole uj)).getD 0),
         wCutLInt, wCutRInt, true⟩ := by
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.mirrorSwapBoundarySpec bndSpecOfIntKey
      simp only [hNegRat]
    rw [hSpEq] at hSwap
    let A : BoundaryWeightAlignment D W (ownerPrev D kEar) 2
        ((wCutLInt : ℝ) / (tb.den : ℝ)) ((wCutRInt : ℝ) / (tb.den : ℝ))
        (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
          (tb.pv (vRole ui)) (tb.pv (vRole uj)) (lxInt (ui, uj)) (leInt (ui, uj))
          (-((tb.p1Map.find? (vRole ui)).getD 0)) (-((tb.p1Map.find? (vRole uj)).getD 0))
          (-((tb.p2Map.find? (vRole ui)).getD 0)) (-((tb.p2Map.find? (vRole uj)).getD 0))
          wCutLInt wCutRInt true) :=
      { hL := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat]
        hpi := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hpj := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj]
        hlx := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj]
        hle := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui, uj]
        hp1i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp1j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj]
        hp2i := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, ui]
        hp2j := by simp [mkUnshiftedBndSpec, W, buildGlobalDualWeights301Mir, hRat, uj]
        hwi := by simp [mkUnshiftedBndSpec, hRat]
        hwj := by simp [mkUnshiftedBndSpec, hRat] }
    exact dualCutBoundaryWeight_le_of_shiftedBndKey D hU hEar W _ _ hden A hSwap

private theorem option_finset_toList_map_perm_of_equiv {α : Type*}
    (s : Finset α) (idxList : List Nat)
    (e : Option {x // x ∈ s} ≃ Fin idxList.length)
    (cutSlot : Nat) (slot : α → Nat)
    (hCut : cutSlot = idxList[(e none).val]'(e none).isLt)
    (hSlot : ∀ (x : α) (hx : x ∈ s), slot x = idxList[(e (some ⟨x, hx⟩)).val]'(e (some ⟨x, hx⟩)).isLt) :
    (cutSlot :: s.toList.map slot).Perm idxList := by
  let L1 : List (Option {x // x ∈ s}) := none :: s.attach.toList.map some
  have hPermAttach : (s.attach.toList.map Subtype.val).Perm s.toList := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList,
        Finset.attach_val]
    exact Multiset.attach_map_val s.val
  let fOpt : Option {x // x ∈ s} → Nat := fun o => match o with | none => cutSlot | some x => slot x.val
  have hPermL1 : (cutSlot :: s.toList.map slot).Perm (L1.map fOpt) := by
    dsimp only [L1]
    simp only [List.map_cons, List.map_map, fOpt]
    refine List.Perm.cons cutSlot ?_
    change (s.toList.map slot).Perm (s.attach.toList.map (fun x => slot x.val))
    have hEq : (s.attach.toList.map (fun x => slot x.val)) =
        (s.attach.toList.map Subtype.val).map slot := by
      rw [List.map_map]; rfl
    rw [hEq]
    exact (hPermAttach.map slot).symm
  have hMapEq : (L1.map fOpt) =
      (L1.map e).map (fun i : Fin idxList.length => idxList[i.val]'i.isLt) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro o _
    cases o with
    | none => exact hCut
    | some x => exact hSlot x.val x.property
  have hNodupL1 : L1.Nodup := by
    dsimp only [L1]
    refine List.nodup_cons.mpr ⟨by simp, (Finset.nodup_toList _).map (Option.some_injective _)⟩
  have hPermFin : (L1.map e).Perm (List.finRange idxList.length) := by
    refine (List.perm_ext_iff_of_nodup (hNodupL1.map e.injective) (List.nodup_finRange _)).mpr fun i => ?_
    simp only [List.mem_map, List.mem_finRange, iff_true]
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    cases ho : e.symm i with
    | none => exact List.mem_cons_self
    | some x =>
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
  have hFinIdx : ((List.finRange idxList.length).map
      (fun i : Fin idxList.length => idxList[i.val]'i.isLt)) = idxList := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  exact hPermL1.trans (hMapEq ▸ (hPermFin.map _).trans (by rw [hFinIdx]))

private theorem option_finset_sum_eq_list_sum_of_equiv {α : Type*}
    (s : Finset α) (gList : List Int)
    (e : Option {x // x ∈ s} ≃ Fin gList.length)
    (gCut : Int) (g : α → Int)
    (hCut : gCut = gList[(e none).val]'(e none).isLt)
    (hG : ∀ (x : α) (hx : x ∈ s), g x = gList[(e (some ⟨x, hx⟩)).val]'(e (some ⟨x, hx⟩)).isLt) :
    gCut + (∑ x ∈ s, g x) = gList.sum := by
  let fOpt : Option {x // x ∈ s} → Int := fun o => match o with | none => gCut | some x => g x.val
  have h1 : (∑ o : Option {x // x ∈ s}, fOpt o) = gCut + (∑ x ∈ s, g x) := by
    rw [Fintype.sum_option]
    dsimp only [fOpt]
    congr 1
    exact Finset.sum_coe_sort s g
  rw [← h1]
  have h2 : (∑ o : Option {x // x ∈ s}, fOpt o) =
      ∑ i : Fin gList.length, gList[i.val]'i.isLt := by
    refine Fintype.sum_equiv e fOpt (fun i => gList[i.val]'i.isLt) fun o => ?_
    cases o with
    | none => exact hCut
    | some x => exact hG x.val x.property
  rw [h2, Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

private theorem getD_ofFn_mod (K fu0 t : Nat) (ht : t < K) :
    (Array.ofFn fun u : Fin K => (fu0 + u.val) % K).getD t 0 = (fu0 + t) % K := by
  rw [array_getD_eq_getElem_pt _ (by simp; exact ht), Array.getElem_ofFn]

private theorem rawGraph_ord_at_ring (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) (hTbDen : tb.den = cert.den) (hKPos : 0 < sk.K)
    (t : Nat) (ht : t < sk.K) (sc sn : K301LocalState)
    (hscV : k301ValidState (max cert.gmc cert.gmt) sc = true)
    (hsnV : k301ValidState (max cert.gmc cert.gmt) sn = true)
    (hstepV : k301ValidStep sc sn = true)
    (psIn psOr psOut : Bool × Nat) (mBef mAft : List (Bool × Int × Int))
    (hSeq : (psIn, psOr, psOut, mBef, mAft) ∈
      psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode) :
    let meta_ := mkSkelMeta301 sk cert.modeId
    let K := sk.K
    let gLo := if cert.modeId == 2 then 1 else 0
    let allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    let pCur := (earFu0 sk cert.modeId + t) % K
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let res := buildItem301RawGraph cert sk tb
    allow pCur sc.1 = true → allow pNxt sn.1 = true →
    if meta_.earFm.contains pCur then
      skel301WellFormed cert sk = true →
      ∀ rep fu fv, (rep, fu, pCur, fv) ∈ meta_.ears.toList →
        1 ≤ sc.1 → sc.1 ≤ cert.gmt → gLo ≤ sn.1 → sn.1 ≤ cert.gmc →
        ∀ gf, gLo ≤ gf → gf ≤ cert.gmc → allow pPrev gf = true →
          ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
            psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, gf, tm) ∈
            (res.2.1.getD t #[]).toList ∧
            let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
              psIn psOr mBef mAft (some (rep, gf))
            TermSpecOf res.2.2.fList res.2.2.bList tm
              (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
              (-2 * tb.pv (meta_.sv pCur sc.1))
    else
      ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
        psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, 0, tm) ∈
        (res.2.1.getD t #[]).toList ∧
        let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
          psIn psOr mBef mAft none
        TermSpecOf res.2.2.fList res.2.2.bList tm
          (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
          (-2 * tb.pv (meta_.sv pCur sc.1)) := by
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun u : Fin K => (fu0 + u.val) % K
  have hSpec := buildItem301RawGraph_termSpec cert sk tb hm hTbDen hKPos
  have hRing : ring.getD t 0 = (earFu0 sk cert.modeId + t) % K :=
    getD_ofFn_mod K fu0 t ht
  intro _ _ _ _ pCur pPrev pNxt res hallC hallN
  have hRing' : ring.getD t 0 = pCur := hRing
  have hPCur : allow (ring.getD t 0) sc.1 = true := hRing'.symm ▸ hallC
  have hPNxt : allow ((ring.getD t 0 + 1) % K) sn.1 = true := by
    have hEq : (ring.getD t 0 + 1) % K = pNxt := congrArg (fun x => (x + 1) % K) hRing'
    exact hEq.symm ▸ hallN
  have hO := hSpec.2.2.1 t ht sc sn hscV hsnV hstepV hPCur hPNxt psIn psOr psOut mBef mAft hSeq
  have hO' :
      if meta_.earFm.contains (ring.getD t 0) then
        skel301WellFormed cert sk = true →
        ∀ rep fu fv, (rep, fu, ring.getD t 0, fv) ∈ meta_.ears.toList →
          1 ≤ sc.1 → sc.1 ≤ cert.gmt → gLo ≤ sn.1 → sn.1 ≤ cert.gmc →
          ∀ gf, gLo ≤ gf → gf ≤ cert.gmc → allow ((ring.getD t 0 + K - 1) % K) gf = true →
            ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, gf, tm) ∈
              (res.2.1.getD t #[]).toList ∧
              let sd := ordStepSymDescs sk cert.modeId cert.psiMode
                ((ring.getD t 0 + K - 1) % K) (ring.getD t 0) ((ring.getD t 0 + 1) % K)
                sc sn psIn psOr mBef mAft (some (rep, gf))
              TermSpecOf res.2.2.fList res.2.2.bList tm
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv (meta_.sv (ring.getD t 0) sc.1))
      else
        ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
          psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, 0, tm) ∈
          (res.2.1.getD t #[]).toList ∧
          let sd := ordStepSymDescs sk cert.modeId cert.psiMode
            ((ring.getD t 0 + K - 1) % K) (ring.getD t 0) ((ring.getD t 0 + 1) % K)
            sc sn psIn psOr mBef mAft none
          TermSpecOf res.2.2.fList res.2.2.bList tm
            (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
            (-2 * tb.pv (meta_.sv (ring.getD t 0) sc.1)) := hO
  revert hO'
  generalize hG : ring.getD t 0 = x at hRing'
  subst hRing'
  exact id

private theorem rawGraph_cap_at_ring (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) (hTbDen : tb.den = cert.den) (hKPos : 0 < sk.K)
    (hC2Ne : cert.c2Flag ≠ 0)
    (t : Nat) (ht : t < sk.K) (sc sn : K301LocalState)
    (hscV : k301ValidState (max cert.gmc cert.gmt) sc = true)
    (hsnV : k301ValidState (max cert.gmc cert.gmt) sn = true)
    (diag : Nat) (sA sB : K301LocalState)
    (hDiagMem : diag ∈ ([0, 1] : List Nat))
    (hSA : k301ValidState cert.gmt sA = true) (hLoA : (if cert.modeId == 2 then 1 else 0) ≤ sA.1)
    (hSB : k301ValidState cert.gmt sB = true) (hLoB : (if cert.modeId == 2 then 1 else 0) ≤ sB.1)
    (hSt1 : k301ValidStep sc sA = true) (hSt2 : k301ValidStep sA sB = true)
    (hSt3 : k301ValidStep sB sn = true) :
    let meta_ := mkSkelMeta301 sk cert.modeId
    let K := sk.K
    let gLo := if cert.modeId == 2 then 1 else 0
    let allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    let pCur := (earFu0 sk cert.modeId + t) % K
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let res := buildItem301RawGraph cert sk tb
    allow pCur sc.1 = true → allow pNxt sn.1 = true →
    ∃ tot, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
      false, 0, false, 0, false, true, sA.1 + sB.1, 0, tot) ∈ (res.2.1.getD t #[]).toList ∧
      let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA sB sn diag
      TermSpecOf res.2.2.fList res.2.2.bList tot
        (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
        (-2 * tb.pv (meta_.sv pCur sc.1) - 2 * tb.pv (meta_.svCap 1 sA.1 diag) -
         2 * tb.pv (meta_.svCap 2 sB.1 diag)) := by
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun u : Fin K => (fu0 + u.val) % K
  have hSpec := buildItem301RawGraph_termSpec cert sk tb hm hTbDen hKPos
  have hRing : ring.getD t 0 = (earFu0 sk cert.modeId + t) % K :=
    getD_ofFn_mod K fu0 t ht
  intro _ _ _ _ pCur pPrev pNxt res hallC hallN
  have hRing' : ring.getD t 0 = pCur := hRing
  have hPCur : allow (ring.getD t 0) sc.1 = true := hRing'.symm ▸ hallC
  have hPNxt : allow ((ring.getD t 0 + 1) % K) sn.1 = true := by
    have hEq : (ring.getD t 0 + 1) % K = pNxt := congrArg (fun x => (x + 1) % K) hRing'
    exact hEq.symm ▸ hallN
  have hCap := hSpec.2.2.2.2 hC2Ne t ht sc sn hscV hsnV hPCur hPNxt diag sA sB hDiagMem
    hSA hLoA hSB hLoB hSt1 hSt2 hSt3
  have hCap' :
      ∃ tot, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
        false, 0, false, 0, false, true, sA.1 + sB.1, 0, tot) ∈ (res.2.1.getD t #[]).toList ∧
        let sd := capStepSymDescs sk cert.modeId ((ring.getD t 0 + K - 1) % K) (ring.getD t 0)
          ((ring.getD t 0 + 1) % K) sc sA sB sn diag
        TermSpecOf res.2.2.fList res.2.2.bList tot
          (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
          (-2 * tb.pv (meta_.sv (ring.getD t 0) sc.1) - 2 * tb.pv (meta_.svCap 1 sA.1 diag) -
           2 * tb.pv (meta_.svCap 2 sB.1 diag)) := hCap
  revert hCap'
  generalize hG : ring.getD t 0 = x at hRing'
  subst hRing'
  exact id

private theorem earProps_of_wf {cert : K301FullCert} {sk : Skel301}
    (hWfSk : skel301WellFormed cert sk = true) :
    ∀ rep fu fm fv, (rep, fu, fm, fv) ∈ (mkSkelMeta301 sk cert.modeId).ears.toList →
      fm < sk.K ∧ fu = (fm + sk.K - 1) % sk.K ∧ fv = (fm + 1) % sk.K ∧
      ¬ (mkSkelMeta301 sk cert.modeId).earFm.contains fu ∧
      ¬ (mkSkelMeta301 sk cert.modeId).earFm.contains fv := by
  intro rep fu fm fv hmem
  unfold skel301WellFormed at hWfSk
  simp only [Bool.and_eq_true] at hWfSk
  have hAll := Array.all_eq_true.mp hWfSk.2
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  have hiA : idx < (mkSkelMeta301 sk cert.modeId).ears.size := by simpa using hidx
  have hp := hAll idx hiA
  rw [← Array.getElem_toList, hget] at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hp
  exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2,
    fun hc => Bool.noConfusion (hp.1.2.symm.trans hc),
    fun hc => Bool.noConfusion (hp.2.symm.trans hc)⟩

private theorem earFm_contains_zero_false {cert : K301FullCert} {sk : Skel301}
    (hWfSk : skel301WellFormed cert sk = true) (hKPos : 0 < sk.K) :
    (mkSkelMeta301 sk cert.modeId).earFm.contains ((earFu0 sk cert.modeId + 0) % sk.K) = false := by
  set meta_ := mkSkelMeta301 sk cert.modeId
  cases he0 : meta_.ears[0]? with
  | none =>
    have hsz0 : meta_.ears.size = 0 := by
      by_contra hne; have h0 : 0 < meta_.ears.size := by omega
      simp [Array.getElem?_eq_getElem h0] at he0
    have htl : meta_.ears.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
    have hdef : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
      unfold meta_ mkSkelMeta301; simp [Array.toList_map]
    simp [hdef, htl]
  | some e0 =>
    rcases e0 with ⟨rep0, fu0', fm0, fv0⟩
    have hlt : 0 < meta_.ears.size := by
      by_contra hle; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hle)] at he0
    have hmem0 : (rep0, fu0', fm0, fv0) ∈ meta_.ears.toList := by
      rw [Array.getElem?_eq_getElem hlt] at he0
      rw [← Option.some.inj he0]
      exact Array.getElem_mem_toList hlt
    have hfuEq : earFu0 sk cert.modeId = fu0' := by simp [earFu0, meta_, he0]
    have hP := earProps_of_wf hWfSk rep0 fu0' fm0 fv0 hmem0
    have hfuLt : fu0' < sk.K := by rw [hP.2.1]; exact Nat.mod_lt _ hKPos
    have hmod : (earFu0 sk cert.modeId + 0) % sk.K = fu0' := by
      rw [hfuEq, Nat.add_zero, Nat.mod_eq_of_lt hfuLt]
    rw [hmod]
    exact Bool.eq_false_iff.mpr hP.2.2.2.1

private theorem rawEdge_mem_rawCert_stepEdges
    (cert : K301FullCert) (sk : Skel301) (mt : K301FullMother) (it : K301FullItem)
    (fixedTerm : Array Nat × Array Nat × Int)
    (rawSteps : Array (Array RawEdge301)) (faceBounds bndBounds : Array Int)
    {t : Nat} (ht : t < sk.K) {re : RawEdge301}
    (hMem : re ∈ (rawSteps.getD t #[]).toList) :
    rawEdgeToDPTransEdge re ∈
      ((mkItem301RawCert cert sk mt it fixedTerm rawSteps faceBounds bndBounds).stepEdges.getD t #[]).toList := by
  unfold mkItem301RawCert
  dsimp only
  rw [array_getD_eq_getElem_pt _ (by simp; exact ht), Array.getElem_ofFn, Array.toList_append]
  refine List.mem_append_left _ ?_
  rw [Array.toList_map]
  exact List.mem_map.mpr ⟨re, hMem, rfl⟩

/-! ## Section 2: Single-Cap (`c2 = 1`) & Excised-Ear (`e1 = 1`) Role-Ledger Automation -/

/-! ### 2.1 Single-Cap (`c2Flag ≠ 0, e1Flag = 0`) -/

/-- Pure table-free symbolic face and boundary descriptor lists for a single-`C6` cap cycle
word on `sk: Skel301` (`sk.ears = #[]`, `fullWord.length = sk.K + 2`). -/
def capCycleSymDescs (sk : Skel301) (modeId : Nat) (fullWord : List Nat)
    (capIdx diag : Nat) : List SymFaceDesc × List SymBndDesc :=
  let meta_ := mkSkelMeta301 sk modeId
  let K := sk.K
  let i2f (t : Nat) := if t ≤ capIdx then t else t + 2
  let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
  let stepPair (t : Nat) : List SymFaceDesc × List SymBndDesc :=
    let pCur := t % K
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let sc := k301LocalAt fullWord (i2f t)
    let sn := k301LocalAt fullWord (i2f ((t + 1) % K))
    if t == capIdx then
      let sA := k301LocalAt fullWord (capIdx + 1)
      let sB := k301LocalAt fullWord (capIdx + 2)
      capStepSymDescs sk modeId pPrev pCur pNxt sc sA sB sn diag
    else
      ordStepSymDescs sk modeId 0 pPrev pCur pNxt sc sn
        (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) none
  (dddSymDescs meta_ sk ++ (List.range K).flatMap (fun t => (stepPair t).1),
   (List.range K).flatMap (fun t => (stepPair t).2))

/-- **Table-Free Single-Cap Combinatorial Skeleton Match (`Skel301CapMatch`)**:
zero mention of `BndTable301`, `rawCert`, `fList`, `bList`, `faceSlot`, `bndSlot`,
`faceGauge`, `hFacePerm`, `hBndPerm`, or `hPiInt`. -/
structure Skel301CapMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat)
    (hKFull : shellCount D = sk.K + 2) (shift : Nat) (mirror : Bool)
    (capIdx diag : Nat) : Type where
  vRole : Fin D.m → V301
  faceType : D.Face → Nat
  hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  hDeepRole : ∀ dj : Fin sk.d,
    vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default
  hCoreShellRole :
    ∀ t : Fin sk.K,
      let i := if t.val ≤ capIdx then t.val else t.val + 2
      vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hKFull.symm))
        shift mirror ⟨i, by dsimp only [i]; split_ifs <;> omega⟩) =
      (mkSkelMeta301 sk modeId).sv t.val
        ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD i 0)
  hTipARole : ∀ (hCapLt : capIdx < sk.K),
    vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
      (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (s.cast hKFull.symm))
      shift mirror ⟨capIdx + 1, by omega⟩) =
    (mkSkelMeta301 sk modeId).svCap 1
      ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 1) 0) diag
  hTipBRole : ∀ (hCapLt : capIdx < sk.K),
    vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
      (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (s.cast hKFull.symm))
      shift mirror ⟨capIdx + 2, by omega⟩) =
    (mkSkelMeta301 sk modeId).svCap 2
      ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 2) 0) diag
  faceBij :
    D.Face ≃ Fin (capCycleSymDescs sk modeId
      (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).1.length
  bndBij :
    Fin D.B ≃ Fin (capCycleSymDescs sk modeId
      (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).2.length
  hFaceMatch :
    ∀ f : D.Face,
      FaceMatchesSymDesc D vRole faceType odInt (fun _ => 0) (fun _ => 0) none f
        ((capCycleSymDescs sk modeId
          (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).1[(faceBij f).val]'(faceBij f).isLt)
  hBndMatch :
    ∀ k : Fin D.B,
      BndMatchesSymDesc D mirror vRole (fun _ => 0) (fun _ => 0) k
        ((capCycleSymDescs sk modeId
          (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).2[(bndBij k).val]'(bndBij k).isLt)

private theorem cap_i2f_lt {K capIdx t : Nat} (ht : t < K) :
    (if t ≤ capIdx then t else t + 2) < K + 2 := by
  split_ifs <;> omega

private theorem cap_i2f_succ_mod {K capIdx t : Nat} (hCapLt : capIdx < K) (ht : t < K)
    (hne : t ≠ capIdx) :
    (if (t + 1) % K ≤ capIdx then (t + 1) % K else (t + 1) % K + 2) =
      ((if t ≤ capIdx then t else t + 2) + 1) % (K + 2) := by
  by_cases hlt : t < capIdx
  · have h1 : (t + 1) % K = t + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (t + 1) % (K + 2) = t + 1 := Nat.mod_eq_of_lt (by omega)
    have hle1 : t + 1 ≤ capIdx := by omega
    have hle2 : t ≤ capIdx := by omega
    rw [h1]; simp only [hle1, hle2, ↓reduceIte, h2]
  · have hgt : capIdx < t := by omega
    by_cases hlast : t + 1 < K
    · have h1 : (t + 1) % K = t + 1 := Nat.mod_eq_of_lt hlast
      have h2 : (t + 2 + 1) % (K + 2) = t + 3 := Nat.mod_eq_of_lt (by omega)
      have hn1 : ¬(t + 1 ≤ capIdx) := by omega
      have hn2 : ¬(t ≤ capIdx) := by omega
      rw [h1]; simp only [hn1, hn2, ↓reduceIte, h2]
    · have htEq : t + 1 = K := by omega
      have h1 : (t + 1) % K = 0 := by rw [htEq, Nat.mod_self]
      have h2 : (t + 2 + 1) % (K + 2) = 0 := by
        rw [show t + 2 + 1 = K + 2 by omega, Nat.mod_self]
      have hn2 : ¬(t ≤ capIdx) := by omega
      rw [h1]; simp only [Nat.zero_le, hn2, ↓reduceIte, h2]

private theorem cap_after_tipB_eq {K capIdx : Nat} (hCapLt : capIdx < K) :
    (if (capIdx + 1) % K ≤ capIdx then (capIdx + 1) % K else (capIdx + 1) % K + 2) =
      (capIdx + 2 + 1) % (K + 2) := by
  by_cases hlast : capIdx + 1 < K
  · have h1 : (capIdx + 1) % K = capIdx + 1 := Nat.mod_eq_of_lt hlast
    have h2 : (capIdx + 2 + 1) % (K + 2) = capIdx + 3 := Nat.mod_eq_of_lt (by omega)
    have hn1 : ¬(capIdx + 1 ≤ capIdx) := by omega
    rw [h1]; simp only [hn1, ↓reduceIte, h2]
  · have hEq : capIdx + 1 = K := by omega
    have h1 : (capIdx + 1) % K = 0 := by rw [hEq, Nat.mod_self]
    have h2 : (capIdx + 2 + 1) % (K + 2) = 0 := by
      rw [show capIdx + 2 + 1 = K + 2 by omega, Nat.mod_self]
    rw [h1]; simp only [Nat.zero_le, ↓reduceIte, h2]

private theorem fin_sum_cap_split {K capIdx : Nat} (hCapLt : capIdx < K) (f : Fin (K + 2) → Int) :
    (∑ u : Fin (K + 2), f u) =
      (∑ t : Fin K, f ⟨if t.val ≤ capIdx then t.val else t.val + 2, cap_i2f_lt t.isLt⟩) +
      f ⟨capIdx + 1, by omega⟩ + f ⟨capIdx + 2, by omega⟩ := by
  let toFull : Option (Option (Fin K)) → Fin (K + 2)
    | none => ⟨capIdx + 2, by omega⟩
    | some none => ⟨capIdx + 1, by omega⟩
    | some (some t) => ⟨if t.val ≤ capIdx then t.val else t.val + 2, cap_i2f_lt t.isLt⟩
  let fromFull : Fin (K + 2) → Option (Option (Fin K)) := fun u =>
    if h1 : u.val ≤ capIdx then some (some ⟨u.val, by omega⟩)
    else if h2 : u.val = capIdx + 1 then some none
    else if h3 : u.val = capIdx + 2 then none
    else some (some ⟨u.val - 2, by omega⟩)
  let e : Option (Option (Fin K)) ≃ Fin (K + 2) :=
    { toFun := toFull
      invFun := fromFull
      left_inv := fun x => by
        cases x with
        | none => dsimp only [toFull, fromFull]; simp [show ¬(capIdx + 2 ≤ capIdx) by omega]
        | some y =>
          cases y with
          | none => dsimp only [toFull, fromFull]; simp [show ¬(capIdx + 1 ≤ capIdx) by omega]
          | some t =>
            dsimp only [toFull, fromFull]
            by_cases h : t.val ≤ capIdx
            · simp [h]
            · simp only [h, ↓reduceIte, show ¬(t.val + 2 ≤ capIdx) by omega,
                show t.val + 2 ≠ capIdx + 1 by omega, show t.val + 2 ≠ capIdx + 2 by omega, ↓reduceDIte]
              congr 2
      right_inv := fun u => by
        dsimp only [toFull, fromFull]
        by_cases h1 : u.val ≤ capIdx
        · simp [h1]
        · by_cases h2 : u.val = capIdx + 1
          · apply Fin.ext; simp [h2]
          · by_cases h3 : u.val = capIdx + 2
            · apply Fin.ext; simp [h3]
            · apply Fin.ext
              simp only [h1, h2, h3, ↓reduceDIte, show ¬(u.val - 2 ≤ capIdx) by omega, ↓reduceIte]
              omega }
  rw [← Equiv.sum_comp e, Fintype.sum_option, Fintype.sum_option]
  change f ⟨capIdx + 2, _⟩ + (f ⟨capIdx + 1, _⟩ +
      ∑ t : Fin K, f ⟨if t.val ≤ capIdx then t.val else t.val + 2, cap_i2f_lt t.isLt⟩) =
    (∑ t : Fin K, f ⟨if t.val ≤ capIdx then t.val else t.val + 2, cap_i2f_lt t.isLt⟩) +
      f ⟨capIdx + 1, _⟩ + f ⟨capIdx + 2, _⟩
  ring

/-- **Automatic Single-Cap (`c2Flag ≠ 0, e1Flag = 0`) Cycle Witness + Telescoping Closure**:
constructs an exact `overrideStepTermSpec` satisfying `K301TransitionComplete` (so no
ambiguity between `(diag = 0, 1)` or `(sA, sB)` swaps!) and proves `CyclicDPTableTelescoping`
automatically from the table-free `Skel301CapMatch`. -/
theorem cyclicDP_telescoping_auto_singleCap
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {cert : K301FullCert} {skIdx : Nat} {mt : K301FullMother} {it : K301FullItem}
    (hValid : K301BundleValid cert)
    (hC2Ne : cert.c2Flag ≠ 0)
    (hNoEars : (cert.skels.getD skIdx default).ears = #[])
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    {shift : Nat} {mirror : Bool}
    (hKFull : shellCount D = (cert.skels.getD skIdx default).K + 2)
    {capIdx diag : Nat} (hCapLt : capIdx < (cert.skels.getD skIdx default).K)
    (hDiag : diag = 0 ∨ diag = 1)
    (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
      (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD
        (if t ≤ capIdx then t else t + 2) 0 ≤ cert.gmc)
    (hTipALe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 1) 0 ≤ cert.gmt)
    (hTipBLe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 2) 0 ≤ cert.gmt)
    (hRW : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default) mt it)
    (hFilt :
      let sk := cert.skels.getD skIdx default
      let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
      WordMatchesDPFilter (mkItem301Filter cert sk) (compressCapWord sk.K capIdx fullWord)
        (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0)))
    (M : Skel301CapMatch D hT ha0 (cert.skels.getD skIdx default) cert.modeId hKFull shift mirror capIdx diag) :
    let sk := cert.skels.getD skIdx default
    let res := buildItem301RawGraph cert sk hRW.raw.tb
    let rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds
    let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
    ∃ (termSpec : Nat → K301LocalState → K301LocalState →
        Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec),
      K301TransitionComplete rawCert k301LocalCode termSpec ∧
      CyclicDPTableTelescoping rawCert
        (buildK301CycleSteps rawCert k301LocalCode termSpec
          (fun t => k301LocalAt fullWord (if t ≤ capIdx then t else t + 2))
          ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
          (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))) 0 := by
  intro sk res rawCert fullWord
  let meta_ := mkSkelMeta301 sk cert.modeId
  let tb := hRW.raw.tb
  have hE1Zero : cert.e1Flag = 0 := (hValid.hC2Compat hC2Ne).2.1
  have hPsiZeroMode : cert.psiMode = 0 := hValid.hE1ZeroPsi hE1Zero
  have hKPos : 0 < sk.K := Nat.lt_of_le_of_lt (Nat.zero_le _) hCapLt
  have hGLo0 : (if cert.modeId == 2 then 1 else 0) = 0 := by
    rcases hValid.hMode with hm | hm <;> simp [hm]
  have hEarFmNil : meta_.earFm = [] := by
    have h1 : sk.ears = #[] := hNoEars
    dsimp only [meta_, mkSkelMeta301]; simp [h1]
  have hEars0 : (mkSkelMeta301 sk cert.modeId).ears[0]? = none := by
    have h1 : sk.ears = #[] := hNoEars
    unfold mkSkelMeta301; simp [h1]
  have hFu0 : earFu0 sk cert.modeId = 0 := by
    unfold earFu0; rw [hEars0]
  have hRingGet (t : Nat) (ht : t < sk.K) :
      (Array.ofFn fun u : Fin sk.K => ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0) + u.val) % sk.K).getD t 0 = t % sk.K := by
    rw [array_getD_eq_getElem_pt _ (by simp; exact ht), Array.getElem_ofFn]
    dsimp only
    rw [hEars0]
    simp only [Nat.zero_add]
  have hResSz : res.2.1.size = sk.K := (buildItem301RawGraph_termSpec cert sk tb hValid.hMode hRW.hTbDen hKPos).1
  have hFixTS : let ft := rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf res.2.2.fList res.2.2.bList (ft.faceIdxs, ft.bndIdxs, ft.piAngleNum)
        ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) []
        (-2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0) :=
    (buildItem301RawGraph_termSpec cert sk tb hValid.hMode hRW.hTbDen hKPos).2.1
  have hChkRaw : checkFixedSkeletonDP rawCert = true := hRW.raw.hCheckRaw hWfSk
  have hSchDP : checkDPSchemaMode (mkItem301DPCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds) = true := by
    have hChk := hChkRaw
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkFixedSkeletonDP at hChk
    have hSchRaw : checkDPSchemaMode rawCert = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChk).1).1
    have hStepSzEq : (mkItem301DPCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds).stepEdges.size =
        rawCert.stepEdges.size := by
      simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hResSz]
    unfold checkDPSchemaMode at hSchRaw ⊢
    rw [hStepSzEq]; exact hSchRaw
  have hProps := dpFilter_posAllowed_props cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds hSchDP
  have hFullLen : fullWord.length = sk.K + 2 := canonicalDihedralWord_length D hT ha0 hKFull shift mirror
  have hFullSumPos : 0 < fullWord.sum := canonicalCapWord_sum_pos D hT ha0 hClean hKFull shift mirror
  let i2f : Nat → Nat := fun t => if t ≤ capIdx then t else t + 2
  let stOf : Nat → K301LocalState := fun t => k301LocalAt fullWord (i2f t)
  let sA : K301LocalState := k301LocalAt fullWord (capIdx + 1)
  let sB : K301LocalState := k301LocalAt fullWord (capIdx + 2)
  let capAdd : Nat := fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0
  let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
  let stepDescs (t : Nat) : List SymFaceDesc × List SymBndDesc :=
    let pCur := t % sk.K
    let pPrev := (pCur + sk.K - 1) % sk.K
    let pNxt := (pCur + 1) % sk.K
    let sc := stOf t
    let sn := stOf ((t + 1) % sk.K)
    if t == capIdx then capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA sB sn diag
    else ordStepSymDescs sk cert.modeId 0 pPrev pCur pNxt sc sn
      (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) none
  let stepPi (t : Nat) : Int :=
    if t == capIdx then
      -2 * tb.pv (meta_.sv (t % sk.K) (stOf t).1) - 2 * tb.pv (meta_.svCap 1 sA.1 diag) -
        2 * tb.pv (meta_.svCap 2 sB.1 diag)
    else -2 * tb.pv (meta_.sv (t % sk.K) (stOf t).1)
  have hAllowOf : ∀ (u : Nat) (hu : u < sk.K),
      allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt
        (u % sk.K) (stOf u).1 = true ∧
      k301ValidState (max cert.gmc cert.gmt) (stOf u) = true := by
    intro u hu
    have hp := hFilt.hPos u hu
    have hGetC : (compressCapWord sk.K capIdx fullWord).getD u 0 = fullWord.getD (i2f u) 0 :=
      DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.compressCapWord_getD fullWord hu
    rw [hGetC] at hp
    unfold k301PosAllowed at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hpr := hProps.2.2.2.2.2 u hu (fullWord.getD (i2f u) 0) hp.1.1.2 hp.1.2
    have hpr' : allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0)
        cert.gmc cert.gmt (u % sk.K) (fullWord.getD (i2f u) 0) = true ∧
        fullWord.getD (i2f u) 0 ≤ max cert.gmc cert.gmt := by
      have h := hRingGet u hu ▸ hpr
      exact ⟨h.1, by have h2 := h.2; split_ifs at h2 <;> omega⟩
    have hStFst : (stOf u).1 = fullWord.getD (i2f u) 0 := k301LocalAt_fst fullWord (i2f u)
    exact ⟨hStFst ▸ hpr'.1, k301LocalAt_valid hpr'.2⟩
  have hStepEx : ∀ (t : Nat), t < sk.K →
      ∃ (tm : Array Nat × Array Nat × Int),
        rawEdgeToDPTransEdge
          (k301LocalCode (stOf t), k301LocalCode (stOf ((t + 1) % sk.K)),
           (stOf t).1, (stOf ((t + 1) % sk.K)).1,
           false, 0, false, 0, false, decide (t = capIdx),
           if t = capIdx then capAdd else 0, 0, tm) ∈ (rawCert.stepEdges.getD t #[]).toList ∧
        TermSpecOf res.2.2.fList res.2.2.bList tm
          ((stepDescs t).1.map (SymFaceDesc.eval tb))
          ((stepDescs t).2.map (SymBndDesc.eval tb 0)) (stepPi t) := by
    intro t ht
    have htn : (t + 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
    obtain ⟨hallC, hscV⟩ := hAllowOf t ht
    obtain ⟨hallN, hsnV⟩ := hAllowOf _ htn
    rw [← hRingGet t ht] at hallC
    rw [← hRingGet ((t + 1) % sk.K) htn] at hallN
    by_cases hEqCap : t = capIdx
    · subst hEqCap
      have hSA : k301ValidState cert.gmt sA = true :=
        k301LocalAt_valid hTipALe
      have hSB : k301ValidState cert.gmt sB = true :=
        k301LocalAt_valid hTipBLe
      have hSt1 : k301ValidStep (stOf t) sA = true := by
        dsimp only [stOf, sA, i2f]; simp only [le_refl, ↓reduceIte]
        have h1 := k301LocalAt_step hFullSumPos (show t < fullWord.length by rw [hFullLen]; omega)
        rwa [hFullLen, Nat.mod_eq_of_lt (by omega : t + 1 < sk.K + 2)] at h1
      have hSt2 : k301ValidStep sA sB = true := by
        dsimp only [sA, sB]
        have h1 := k301LocalAt_step hFullSumPos (show t + 1 < fullWord.length by rw [hFullLen]; omega)
        rwa [hFullLen, Nat.mod_eq_of_lt (by omega : t + 1 + 1 < sk.K + 2)] at h1
      have hSt3 : k301ValidStep sB (stOf ((t + 1) % sk.K)) = true := by
        dsimp only [sB, stOf, i2f]; rw [cap_after_tipB_eq hCapLt, ← hFullLen]
        exact k301LocalAt_step hFullSumPos (by rw [hFullLen]; omega)
      have hDiagMem : diag ∈ ([0, 1] : List Nat) := by rcases hDiag with rfl | rfl <;> simp
      obtain ⟨tot, htot, htotSp⟩ := rawGraph_cap_at_ring cert sk tb hValid.hMode hRW.hTbDen hKPos
        hC2Ne t ht (stOf t) (stOf ((t + 1) % sk.K)) hscV hsnV diag sA sB hDiagMem
        hSA (by rw [hGLo0]; exact Nat.zero_le _) hSB (by rw [hGLo0]; exact Nat.zero_le _)
        hSt1 hSt2 hSt3
        (by rw [hFu0, Nat.zero_add]; rw [hRingGet t ht] at hallC; exact hallC)
        (by rw [hFu0, Nat.zero_add, Nat.mod_eq_of_lt ht]
            rw [hRingGet ((t + 1) % sk.K) htn, Nat.mod_eq_of_lt htn] at hallN
            exact hallN)
      refine ⟨tot, ?_, ?_⟩
      · have hMem := rawEdge_mem_rawCert_stepEdges cert sk mt it res.1 res.2.1
          hRW.raw.faceBounds hRW.raw.bndBounds ht htot
        simpa [capAdd, sA, sB, k301LocalAt_fst] using hMem
      · rw [hFu0, Nat.zero_add, hE1Zero] at htotSp
        simpa [stepDescs, stepPi] using htotSp
    · have hStepV : k301ValidStep (stOf t) (stOf ((t + 1) % sk.K)) = true := by
        dsimp only [stOf, i2f]
        rw [cap_i2f_succ_mod hCapLt ht hEqCap, ← hFullLen]
        exact k301LocalAt_step hFullSumPos (by rw [hFullLen]; exact cap_i2f_lt ht)
      have hSeqMem : ((false, 0), (false, 0), (false, 0),
          m0 (befEdgeCount (stOf t).1), m0 (aftEdgeCount (stOf ((t + 1) % sk.K)).1)) ∈
          psiSeqTrans301 (befEdgeCount (stOf t).1) (aftEdgeCount (stOf ((t + 1) % sk.K)).1)
            cert.e1Flag cert.psiMode := by
        simp [psiSeqTrans301, hE1Zero, m0]
      have hO := rawGraph_ord_at_ring cert sk tb hValid.hMode hRW.hTbDen hKPos
        t ht (stOf t) (stOf ((t + 1) % sk.K)) hscV hsnV hStepV
        (false, 0) (false, 0) (false, 0) _ _ hSeqMem
        (by rw [hFu0, Nat.zero_add]; rw [hRingGet t ht] at hallC; exact hallC)
        (by rw [hFu0, Nat.zero_add, Nat.mod_eq_of_lt ht]
            rw [hRingGet ((t + 1) % sk.K) htn, Nat.mod_eq_of_lt htn] at hallN
            exact hallN)
      have hNotFm : (mkSkelMeta301 sk cert.modeId).earFm.contains ((earFu0 sk cert.modeId + t) % sk.K) = false := by
        rw [hFu0, Nat.zero_add]; exact by simp [show (mkSkelMeta301 sk cert.modeId).earFm = [] from hEarFmNil]
      simp only [hNotFm, Bool.false_eq_true, ↓reduceIte] at hO
      obtain ⟨tm, htm, htmSp⟩ := hO
      refine ⟨tm, ?_, ?_⟩
      · have hMem := rawEdge_mem_rawCert_stepEdges cert sk mt it res.1 res.2.1
          hRW.raw.faceBounds hRW.raw.bndBounds ht htm
        simpa [hEqCap] using hMem
      · rw [hFu0, Nat.zero_add, hE1Zero, hPsiZeroMode] at htmSp
        simpa [stepDescs, stepPi, hEqCap, m0] using htmSp
  let ov : Nat → Option StepTermOverride := fun t =>
    if ht : t < sk.K then
      let tm := Classical.choose (hStepEx t ht)
      some (stOf t, stOf ((t + 1) % sk.K), false, 0, false, 0, false,
        decide (t = capIdx), if t = capIdx then capAdd else 0, 0, #[⟨tm.1, tm.2.1, tm.2.2⟩])
    else none
  let termSpec := overrideStepTermSpec (selectRawTermSpec rawCert) ov
  have hBaseComp : K301TransitionComplete rawCert k301LocalCode (selectRawTermSpec rawCert) :=
    hRW.raw.hCoreComplete hE1Zero hWfSk
  have hComp : K301TransitionComplete rawCert k301LocalCode termSpec := by
    refine K301TransitionComplete.override hBaseComp ov ?_
    intro t ht sc sn u0 p0 u1 p1 isCut isCap capBAdd cg ts hOv
    dsimp only [ov] at hOv
    have htK : t < sk.K := ht
    rw [dite_eq_left htK] at hOv
    simp only [Option.some.injEq, Prod.mk.injEq] at hOv
    rcases hOv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (Classical.choose_spec (hStepEx t htK)).1
  let e1Tr : E1StepTrace := ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
  let cycleSteps := buildK301CycleSteps rawCert k301LocalCode termSpec stOf e1Tr (some (capIdx, capAdd))
  refine ⟨termSpec, hComp, ?_⟩
  have hStepsLen : cycleSteps.length = sk.K := buildK301CycleSteps_length _ _ _ _ _ _
  have hStepTS : ∀ (t : Nat) (ht : t < cycleSteps.length),
      let ts := (cycleSteps[t]'ht).tableTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf res.2.2.fList res.2.2.bList (ts.faceIdxs, ts.bndIdxs, ts.piAngleNum)
        ((stepDescs t).1.map (SymFaceDesc.eval tb))
        ((stepDescs t).2.map (SymBndDesc.eval tb 0)) (stepPi t) := by
    intro t ht
    have htK : t < sk.K := by omega
    have hGet := buildK301CycleSteps_some_getElem_pt rawCert k301LocalCode termSpec stOf e1Tr capIdx capAdd t ht
    have hCg0 : stepEarCarryG rawCert.filter stOf t = 0 := by
      unfold stepEarCarryG
      have hEf : rawCert.filter.earFm = [] := by
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert,
          mkSkelMeta301, show sk.ears = #[] from hNoEars]
      simp [hEf]
    have hOvT : ov t = some (stOf t, stOf ((t + 1) % sk.K), false, 0, false, 0, false,
        decide (t = capIdx), if t = capIdx then capAdd else 0, 0,
        #[⟨(Classical.choose (hStepEx t htK)).1, (Classical.choose (hStepEx t htK)).2.1,
           (Classical.choose (hStepEx t htK)).2.2⟩]) := by
      dsimp only [ov]; rw [dite_eq_left htK]
    have hHit := overrideStepTermSpec_hit (selectRawTermSpec rawCert) ov hOvT
    have hKRaw : rawCert.K = sk.K := rfl
    rw [hGet]; dsimp only [termSpec]; rw [hKRaw, hCg0, hHit]
    exact (Classical.choose_spec (hStepEx t htK)).2
  set fixedPi0 : Int := -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0
  have hAllTS := allTableTermSpec_of_steps rawCert cycleSteps res.2.2.fList res.2.2.bList
    ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) fixedPi0
    (fun t => (stepDescs t).1.map (SymFaceDesc.eval tb))
    (fun t => (stepDescs t).2.map (SymBndDesc.eval tb 0))
    stepPi hFixTS hStepTS
  dsimp only at hAllTS
  have hAllFEq :
      (dddSymDescs meta_ sk).map (SymFaceDesc.eval tb) ++
        (List.range cycleSteps.length).flatMap (fun t => (stepDescs t).1.map (SymFaceDesc.eval tb)) =
      (capCycleSymDescs sk cert.modeId fullWord capIdx diag).1.map (SymFaceDesc.eval tb) := by
    rw [hStepsLen]; unfold capCycleSymDescs
    simp only [stepDescs, stOf, i2f, sA, sB, m0, meta_, List.map_append, List.map_flatMap]
  have hAllBEq :
      (List.range cycleSteps.length).flatMap (fun t => (stepDescs t).2.map (SymBndDesc.eval tb 0)) =
      (capCycleSymDescs sk cert.modeId fullWord capIdx diag).2.map (SymBndDesc.eval tb 0) := by
    rw [hStepsLen]; unfold capCycleSymDescs
    simp only [stepDescs, stOf, i2f, sA, sB, m0, List.map_flatMap]
  rw [hAllFEq, hAllBEq] at hAllTS
  let flux := canonicalEdgeFlux301 D tb M.vRole M.faceType M.odInt (fun _ => 0) (fun _ => 0) none
  let W := buildGlobalDualWeights301Mir D tb mirror M.vRole
    (fun e => (flux e).1) (fun e => (flux e).2)
    (fun e => (canonicalEdgeFlux301_swap D tb M.vRole M.faceType M.hFaceTypeNe0 M.odInt M.hOdAnti _ _ none e).1)
    (fun e => (canonicalEdgeFlux301_swap D tb M.vRole M.faceType M.hFaceTypeNe0 M.odInt M.hOdAnti _ _ none e).2)
    (fun _ => 0) (fun _ => 0)
  let fIdxL := allTableFaceIdxs rawCert cycleSteps 0
  let bIdxL := allTableBndIdxs rawCert cycleSteps 0
  let faceSlot : D.Face → Nat := fun f => fIdxL.getD (M.faceBij f).val 0
  let bndSlot : Fin D.B → Nat := fun k => bIdxL.getD (M.bndBij k).val 0
  let faceGauge : D.Face → Int := fun f =>
    ((capCycleSymDescs sk cert.modeId fullWord capIdx diag).1[(M.faceBij f).val]'(M.faceBij f).isLt |>.eval tb).2
  let faceShift : D.Face → ℝ := fun f => (faceGauge f : ℝ) / (tb.den : ℝ)
  let bndShift : Fin D.B → ℝ := fun k =>
    ((-(min (tb.pv (M.vRole (D.boundary.owner k)))
            (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k))))) : Int) : ℝ) / (tb.den : ℝ)
  have hFLen : fIdxL.length = (capCycleSymDescs sk cert.modeId fullWord capIdx diag).1.length := by
    simpa [fIdxL] using hAllTS.1
  have hBLen : bIdxL.length = (capCycleSymDescs sk cert.modeId fullWord capIdx diag).2.length := by
    simpa [bIdxL] using hAllTS.2.1
  have hFK2 := hRW.raw.hFaceK2
  have hBK2 : ∀ idx < rawCert.bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (res.2.2.bList.getD idx default))
        (rawCert.bndBounds.getD idx 0) := fun idx hlt => by
    have h := hRW.raw.hBndK2 idx hlt; rw [hValid.hUNum, hValid.hUDen] at h; exact h
  unfold CyclicDPTableTelescoping
  refine k301_fullComplex_telescoping_of_gaugeShifted D hT
    (cert := rawCert) (cycleSteps := cycleSteps) (j := 0) W
    (fun k => by simp [W, buildGlobalDualWeights301Mir])
    faceSlot bndSlot faceShift bndShift ?_ ?_ ?_ ?_ ?_
  · intro f
    obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2, hfl⟩ := M.hFaceMatch f
    obtain ⟨he0, he1, he2⟩ := hfl tb
    have hiLt : (M.faceBij f).val <
        ((capCycleSymDescs sk cert.modeId fullWord capIdx diag).1.map (SymFaceDesc.eval tb)).length := by
      rw [List.length_map]; exact (M.faceBij f).isLt
    obtain ⟨hSlotF, hKeyF⟩ := hAllTS.2.2.1 (M.faceBij f).val hiLt
    have hSlotB : faceSlot f < rawCert.faceBounds.size := by
      rw [show rawCert.faceBounds.size = res.2.2.fList.size from hRW.raw.hFaceSz]; exact hSlotF
    have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) :=
      mkRat_cast_real_pt hRW.hDenPos
    set e0 := if (v1, v2) ∈ directedEdges (positiveTriangle f) then flux (v1, v2) else flux (v2, v1)
    set e1 := if (v2, v0) ∈ directedEdges (positiveTriangle f) then flux (v2, v0) else flux (v0, v2)
    set e2 := if (v0, v1) ∈ directedEdges (positiveTriangle f) then flux (v0, v1) else flux (v1, v0)
    let A : FaceVertexAlignment D W f
        (mkUnshiftedFaceSpec tb.den (tb.pv (M.vRole v0)) e0.1 e0.2
          (tb.pv (M.vRole v1)) e1.1 e1.2 (tb.pv (M.vRole v2)) e2.1 e2.2) :=
      { v0 := v0, v1 := v1, v2 := v2, h01 := h01, h12 := h12, h02 := h02
        hv0 := hv0, hv1 := hv1, hv2 := hv2
        hp0 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301Mir, hRat]
        hp1 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301Mir, hRat]
        hp2 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301Mir, hRat]
        hl0 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e0]; split_ifs <;> rfl
        hl1 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e1]; split_ifs <;> rfl
        hl2 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e2]; split_ifs <;> rfl
        hm0 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e0]; split_ifs <;> rfl
        hm1 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e1]; split_ifs <;> rfl
        hm2 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e2]; split_ifs <;> rfl }
    have hCert := hFK2 (faceSlot f) hSlotB
    simp only [List.getElem_map] at hKeyF
    have hGaugeEq : faceGauge f = min (tb.pv (M.vRole v0)) (min (tb.pv (M.vRole v1)) (tb.pv (M.vRole v2))) := by
      dsimp only [faceGauge, SymFaceDesc.eval, mkFaceKeyGauge]; rw [hr0, hr1, hr2]
    have hKeyRewrite : res.2.2.fList.getD (faceSlot f) default =
        (let c := min (tb.pv (M.vRole v0)) (min (tb.pv (M.vRole v1)) (tb.pv (M.vRole v2)))
         let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
           sortFace3 (tb.pv (M.vRole v0) - c, e0.1, e0.2)
                     (tb.pv (M.vRole v1) - c, e1.1, e1.2)
                     (tb.pv (M.vRole v2) - c, e2.1, e2.2)
         ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩) := by
      rw [hKeyF]; dsimp only [SymFaceDesc.eval, mkFaceKeyGauge]
      rw [hr0, hr1, hr2, ← he0, ← he1, ← he2]
    rw [hKeyRewrite] at hCert
    have hb := dualFaceWeight_le_of_shiftedFaceKey D hT.1 W f hRW.hDenPos A hCert
    unfold oracleBoundVal
    simpa only [faceShift, hGaugeEq, show rawCert.faceBounds = hRW.raw.faceBounds from rfl,
      show tb = hRW.raw.tb from rfl] using hb
  · intro k
    set dB := (capCycleSymDescs sk cert.modeId fullWord capIdx diag).2[(M.bndBij k).val]'(M.bndBij k).isLt
    obtain ⟨hoa, hob, hisCut, _, _, heqLx⟩ := M.hBndMatch k
    have hiLt : (M.bndBij k).val <
        ((capCycleSymDescs sk cert.modeId fullWord capIdx diag).2.map (SymBndDesc.eval tb 0)).length := by
      rw [List.length_map]; exact (M.bndBij k).isLt
    obtain ⟨hSlotB0, hKeyB⟩ := hAllTS.2.2.2.1 (M.bndBij k).val hiLt
    have hSlotB : bndSlot k < rawCert.bndBounds.size := by
      rw [show rawCert.bndBounds.size = res.2.2.bList.size from hRW.raw.hBndSz]; exact hSlotB0
    simp only [List.getElem_map] at hKeyB
    have hFluxB := canonicalEdgeFlux301_boundary D tb M.vRole M.faceType M.odInt (fun _ => 0) (fun _ => 0) none k
    have hKeyEq :
        let ui := D.boundary.owner k; let uj := D.boundary.owner (D.boundary.next k)
        let oa := if mirror then M.vRole uj else M.vRole ui
        let ob := if mirror then M.vRole ui else M.vRole uj
        let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
        res.2.2.bList.getD (bndSlot k) default =
          ⟨tb.den, tb.L + c, pi - c, pj - c, (flux (ui, uj)).1, (flux (ui, uj)).2,
           (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
           (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0, 0, 0, false⟩ := by
      rw [hKeyB]; dsimp only [SymBndDesc.eval]
      have hFluxEq : flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) =
          tb.eLxLe 4 0 dB.oa dB.ob 0 false dB.wi dB.wj := by
        dsimp only [flux]; rw [hFluxB]; exact heqLx tb
      rw [show dB.isCut = false from hisCut, ← hFluxEq,
          show dB.oa = _ from hoa, show dB.ob = _ from hob]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    unfold oracleBoundVal
    exact bndKey_bound_of_role301_mir_pt D hT.1 tb hRW.hDenPos mirror M.vRole
      (fun e => (flux e).1) (fun e => (flux e).2) _ _ (fun _ => 0) (fun _ => 0) k hSlotB hBK2
      (by cases mirror <;> simpa using hKeyEq)
  · let eF : {f : D.Face // f ∈ (Finset.univ : Finset D.Face)} ≃ Fin fIdxL.length :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.faceBij.trans (finCongr hFLen.symm))
    exact finset_toList_map_perm_of_equiv Finset.univ fIdxL eF faceSlot fun f _ => by
      dsimp only [faceSlot, eF]
      have hLt : (M.faceBij f).val < fIdxL.length := by rw [hFLen]; exact (M.faceBij f).isLt
      simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]; rfl
  · let eB : {k : Fin D.B // k ∈ (Finset.univ : Finset (Fin D.B))} ≃ Fin bIdxL.length :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.bndBij.trans (finCongr hBLen.symm))
    exact finset_toList_map_perm_of_equiv Finset.univ bIdxL eB bndSlot fun k _ => by
      dsimp only [bndSlot, eB]
      have hLt : (M.bndBij k).val < bIdxL.length := by rw [hBLen]; exact (M.bndBij k).isLt
      simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]; rfl
  · have hDenPosR : (0 : ℝ) < (tb.den : ℝ) := by exact_mod_cast hRW.hDenPos
    have hRawDen : (rawCert.den : ℝ) = (tb.den : ℝ) := by exact_mod_cast hRW.hTbDen.symm
    suffices hEq : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) =
        ((allTablePiAngleNum rawCert cycleSteps 0 : Int) : ℝ) / (tb.den : ℝ) by
      rw [hEq, ← hRawDen]
    have hDeepSum : (∑ v ∈ DeepSites D, tb.pv (M.vRole v)) =
        ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).sum := by
      have h1 : (∑ v ∈ DeepSites D, tb.pv (M.vRole v)) =
          ∑ v : {v // v ∈ DeepSites D}, tb.pv (M.vRole v.val) := (Finset.sum_attach _ _).symm
      rw [h1, ← Equiv.sum_comp M.deepBij, Fin.sum_univ_def]
      apply congrArg List.sum
      apply List.ext_getElem (by by_cases h : skIdx < cert.skels.size <;> simp [sk, Array.getD, h])
      intro i hi1 hi2
      have hiD : i < sk.d := by simpa using hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact congrArg tb.pv (M.hDeepRole ⟨i, hiD⟩)
    have hShellSum : (∑ v ∈ ShellSites D, tb.pv (M.vRole v)) =
        ((List.range sk.K).map fun t => tb.pv (meta_.sv (t % sk.K) (stOf t).1)).sum +
        tb.pv (meta_.svCap 1 sA.1 diag) + tb.pv (meta_.svCap 2 sB.1 diag) := by
      let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
      let ring0 : Fin (sk.K + 2) → Fin D.m := fun t => shellRing P (t.cast hKFull.symm)
      let ring := dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT) ring0 shift mirror
      have hring_inj : Function.Injective ring :=
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing_inj D _ ring0
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_inj P h)))
          shift mirror
      have hring_surj : Finset.univ.image ring = ShellSites D :=
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing_surj D _ ring0 (by
          rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_surj P]
          ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, ring0]
          exact ⟨fun ⟨t, h⟩ => ⟨t.cast hKFull.symm, h⟩, fun ⟨u, h⟩ => ⟨u.cast hKFull, by simpa using h⟩⟩)
          shift mirror
      rw [← hring_surj, Finset.sum_image (fun a _ b _ h => hring_inj h),
          fin_sum_cap_split hCapLt (fun u => tb.pv (M.vRole (ring u)))]
      have hTipA := congrArg tb.pv (M.hTipARole hCapLt)
      have hTipB := congrArg tb.pv (M.hTipBRole hCapLt)
      rw [hTipA, hTipB, Fin.sum_univ_def]
      have hCoreEq :
          ((List.finRange sk.K).map fun t : Fin sk.K =>
            tb.pv (M.vRole (ring ⟨if t.val ≤ capIdx then t.val else t.val + 2, cap_i2f_lt t.isLt⟩))).sum =
          ((List.range sk.K).map fun t => tb.pv (meta_.sv (t % sk.K) (stOf t).1)).sum := by
        apply congrArg List.sum
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hiK : i < sk.K := by simpa using hi2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
        have hCR := congrArg tb.pv (M.hCoreShellRole ⟨i, hiK⟩)
        rw [Nat.mod_eq_of_lt hiK]
        change tb.pv (M.vRole (ring ⟨i2f i, cap_i2f_lt hiK⟩)) = tb.pv (meta_.sv i (k301LocalAt fullWord (i2f i)).1)
        rw [k301LocalAt_fst]
        exact hCR
      rw [hCoreEq]; simp only [sA, sB, k301LocalAt_fst]; rfl
    have hFaceGaugeSum : (∑ f : D.Face, faceGauge f) =
        (((capCycleSymDescs sk cert.modeId fullWord capIdx diag).1.map (SymFaceDesc.eval tb)).map Prod.snd).sum := by
      let gL := ((capCycleSymDescs sk cert.modeId fullWord capIdx diag).1.map (SymFaceDesc.eval tb)).map Prod.snd
      have hLen : gL.length = (capCycleSymDescs sk cert.modeId fullWord capIdx diag).1.length := by simp [gL]
      let eF : {f : D.Face // f ∈ (Finset.univ : Finset D.Face)} ≃ Fin gL.length :=
        (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.faceBij.trans (finCongr hLen.symm))
      exact finset_sum_eq_list_sum_of_equiv Finset.univ gL eF faceGauge fun f _ => by
        dsimp only [gL, eF, faceGauge]
        simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply, Fin.val_cast, List.getElem_map]
    have hBndGaugeSum :
        (∑ k : Fin D.B, min (tb.pv (M.vRole (D.boundary.owner k)))
                            (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k))))) =
        (((capCycleSymDescs sk cert.modeId fullWord capIdx diag).2.map (SymBndDesc.eval tb 0)).map Prod.snd).sum := by
      let gL := ((capCycleSymDescs sk cert.modeId fullWord capIdx diag).2.map (SymBndDesc.eval tb 0)).map Prod.snd
      have hLen : gL.length = (capCycleSymDescs sk cert.modeId fullWord capIdx diag).2.length := by simp [gL]
      let eB : {k : Fin D.B // k ∈ (Finset.univ : Finset (Fin D.B))} ≃ Fin gL.length :=
        (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.bndBij.trans (finCongr hLen.symm))
      exact finset_sum_eq_list_sum_of_equiv Finset.univ gL eB
        (fun k => min (tb.pv (M.vRole (D.boundary.owner k))) (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k)))))
        fun k _ => by
          set dB := (capCycleSymDescs sk cert.modeId fullWord capIdx diag).2[(M.bndBij k).val]'(M.bndBij k).isLt
          obtain ⟨hoa, hob, _, _, _, _⟩ := M.hBndMatch k
          simp only [gL, eB, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply,
            Fin.val_cast, List.getElem_map, SymBndDesc.eval]
          change _ = min (tb.pv dB.oa) (tb.pv dB.ob)
          rw [show dB.oa = _ from hoa, show dB.ob = _ from hob]
          cases mirror
          · rfl
          · exact min_comm _ _
    have hFixedPi : fixedPi0 =
        -2 * tb.L - 2 * ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).sum := by
      dsimp only [fixedPi0]
      rw [foldl_range_add_eq_sum_pt sk.d (fun dj => 2 * tb.pv (meta_.dv.getD dj default)) 0, zero_add]
      have hMul2 : ∀ L : List Int, (L.map (2 * ·)).sum = 2 * L.sum := fun L => by
        induction L with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
      rw [show ((List.range sk.d).map fun dj => 2 * tb.pv (meta_.dv.getD dj default)) =
          ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).map (2 * ·) by rw [List.map_map]; rfl,
          hMul2]
    have hStepPiSum : ((List.range cycleSteps.length).map stepPi).sum =
        -2 * (((List.range sk.K).map fun t => tb.pv (meta_.sv (t % sk.K) (stOf t).1)).sum +
              tb.pv (meta_.svCap 1 sA.1 diag) + tb.pv (meta_.svCap 2 sB.1 diag)) := by
      rw [hStepsLen]
      set baseF : Nat → Int := fun t => -2 * tb.pv (meta_.sv (t % sk.K) (stOf t).1)
      set extra : Int := -2 * tb.pv (meta_.svCap 1 sA.1 diag) - 2 * tb.pv (meta_.svCap 2 sB.1 diag)
      have hSplit : ∀ L : List Nat, L.Nodup → capIdx ∈ L →
          (L.map fun t => if t == capIdx then baseF t + extra else baseF t).sum =
          (L.map baseF).sum + extra := by
        intro L hnd hmem
        induction L with
        | nil => cases hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases hx : x = capIdx
          · subst hx
            have hRest : xs.map (fun t => if t == x then baseF t + extra else baseF t) = xs.map baseF :=
              List.map_congr_left fun y hy => by
                have hne : (y == x) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hy))
                simp [hne]
            rw [hRest]; simp; ring
          · have hxB : (x == capIdx) = false := beq_false_of_ne hx
            have hmem' : capIdx ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hx)
            rw [hxB, ih hnd.2 hmem']; simp; ring
      have hStepEq : stepPi = fun t => if t == capIdx then baseF t + extra else baseF t := by
        funext t; dsimp only [stepPi, baseF, extra]; split_ifs <;> ring
      rw [hStepEq, hSplit (List.range sk.K) List.nodup_range (List.mem_range.mpr hCapLt)]
      have hMulN2 : ∀ L : List Int, (L.map (-2 * ·)).sum = -2 * L.sum := fun L => by
        induction L with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
      have hEqM : ((List.range sk.K).map baseF) =
          ((List.range sk.K).map fun t => tb.pv (meta_.sv (t % sk.K) (stOf t).1)).map (-2 * ·) := by
        rw [List.map_map]; rfl
      rw [hEqM, hMulN2]; dsimp only [extra]; ring
    have hPiEqInt :
        -(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (M.vRole v))) +
          (∑ f : D.Face, faceGauge f) +
          (∑ k : Fin D.B, -(min (tb.pv (M.vRole (D.boundary.owner k)))
                                (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k)))))) =
        allTablePiAngleNum rawCert cycleSteps 0 := by
      rw [hAllTS.2.2.2.2, hFixedPi, hStepPiSum,
          sum_interiorSites_eq_deep_add_shell_pt D (fun v => tb.pv (M.vRole v)),
          hDeepSum, hShellSum, hFaceGaugeSum, Finset.sum_neg_distrib, hBndGaugeSum]
      ring
    have hLhsR :
        -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
          (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) =
        ((-(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (M.vRole v))) +
          (∑ f : D.Face, faceGauge f) +
          (∑ k : Fin D.B, -(min (tb.pv (M.vRole (D.boundary.owner k)))
                                (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k)))))) : Int) : ℝ) /
          (tb.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights301Mir, faceShift, bndShift]
      simp only [← Finset.sum_div, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      ring
    rw [hLhsR, hPiEqInt]

/-! ### 2.2 Excised-Ear (`e1Flag ≠ 0`) -/

/-- Exact per-step `psiSeqTrans301` move trace matching an excised-ear `E1StepTrace`. -/
structure E1MoveTrace (K e1Flag psiMode : Nat) (word : List Nat) (e1Tr : E1StepTrace) : Type where
  psIn : Nat → Bool × Nat
  psOr : Nat → Bool × Nat
  psOut : Nat → Bool × Nat
  mBef : Nat → List (Bool × Int × Int)
  mAft : Nat → List (Bool × Int × Int)
  hMem : ∀ t < K,
    let sc := k301LocalAt word t
    let sn := k301LocalAt word ((t + 1) % K)
    (psIn t, psOr t, psOut t, mBef t, mAft t) ∈
      psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) e1Flag psiMode
  hIn : ∀ t < K, (psIn t).1 = e1Tr.srcUsed t ∧ (psIn t).2 = e1Tr.srcProx t
  hOut : ∀ t < K, (psOut t).1 = e1Tr.dstUsed t ∧ (psOut t).2 = e1Tr.dstProx t
  hCut : ∀ t < K, (!(psIn t).1 && (psOut t).1) = e1Tr.isCut t

/-- Pure table-free symbolic face and boundary descriptor lists for an excised-ear (`e1 = 1`)
cycle word on `sk: Skel301` under move trace `tr`. -/
def excisedCycleSymDescs (sk : Skel301) (modeId psiMode : Nat) (word : List Nat)
    {e1Flag : Nat} {e1Tr : E1StepTrace} (tr : E1MoveTrace sk.K e1Flag psiMode word e1Tr) :
    List SymFaceDesc × List SymBndDesc :=
  let meta_ := mkSkelMeta301 sk modeId
  let K := sk.K
  let fu0 := earFu0 sk modeId
  let stepPair (t : Nat) : List SymFaceDesc × List SymBndDesc :=
    let pCur := (fu0 + t) % K
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let sc := k301LocalAt word t
    let sn := k301LocalAt word ((t + 1) % K)
    let earOpt :=
      match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
      | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then K - 1 else t - 1) 0)
      | none => none
    ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn
      (tr.psIn t) (tr.psOr t) (tr.mBef t) (tr.mAft t) earOpt
  (dddSymDescs meta_ sk ++ (List.range K).flatMap (fun t => (stepPair t).1),
   (List.range K).flatMap (fun t => (stepPair t).2))

/-- **Table-Free Excised-Ear Combinatorial Skeleton Match (`Skel301ExcisedMatch`)**:
zero mention of `BndTable301`, `rawCert`, `fList`, `bList`, `faceSlot`, `bndSlot`, `cutSlot`,
`faceGauge`, `hFacePerm`, `hBndPerm`, or `hPiInt`! Handles both `psiMode = 0` and
`psiMode = 3` (`cutEp`) and both `mirror = false` and `mirror = true`. -/
structure Skel301ExcisedMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode e1Flag : Nat)
    (hK : shellCount D = sk.K) (skShift : Nat) (mirror : Bool)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (e1Tr : E1StepTrace)
    (tr : E1MoveTrace sk.K e1Flag psiMode word e1Tr) : Type where
  vRole : Fin D.m → V301
  faceType : D.Face → Nat
  hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  wiBnd : Fin D.B → Int
  wjBnd : Fin D.B → Int
  wiCut : Int
  wjCut : Int
  hPsiCancel :
    psiMode = 0 ∨
    (wjBnd (ownerPrev D (ownerPrev D kEar)) + wiCut = 0 ∧
     wiBnd (D.boundary.next kEar) + wjCut = 0 ∧
     ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar →
       wiBnd k + wjBnd (ownerPrev D k) = 0)
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  hDeepRole : ∀ dj : Fin sk.d,
    vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default
  hShellRole :
    ∀ t : Fin sk.K,
      vRole (dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin sk.K => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hK.symm))
        (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror t) =
      (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K) (word.getD t.val 0)
  faceBij :
    {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)} ≃
      Fin (excisedCycleSymDescs sk modeId psiMode word tr).1.length
  bndBij :
    Option {k : Fin D.B // k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)} ≃
      Fin (excisedCycleSymDescs sk modeId psiMode word tr).2.length
  hFaceMatch :
    ∀ f : {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)},
      FaceMatchesSymDesc D vRole faceType odInt wiBnd wjBnd (some (kEar, wiCut, wjCut)) f.val
        ((excisedCycleSymDescs sk modeId psiMode word tr).1[(faceBij f).val]'(faceBij f).isLt)
  hBndMatch :
    ∀ k : {k : Fin D.B // k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)},
      BndMatchesSymDesc D mirror vRole wiBnd wjBnd k.val
        ((excisedCycleSymDescs sk modeId psiMode word tr).2[(bndBij (some k)).val]'(bndBij (some k)).isLt)
  hCutMatch :
    CutMatchesSymDesc D mirror vRole kEar wiCut wjCut
      ((excisedCycleSymDescs sk modeId psiMode word tr).2[(bndBij none).val]'(bndBij none).isLt)

/-- **Automatic Excised-Ear (`e1Flag ≠ 0`) Cycle Witness + Telescoping Closure**:
constructs an exact `overrideStepTermSpec` satisfying `K301OnlineTransitionComplete`
and proves `CyclicDPTableTelescoping` automatically from the table-free `Skel301ExcisedMatch`
(handling both `psiMode ∈ {0, 3}` and `mirror ∈ {false, true}`). -/
theorem cyclicDP_telescoping_auto_excisedEar
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {cert : K301FullCert} {skIdx : Nat} {mt : K301FullMother} {it : K301FullItem}
    (hValid : K301BundleValid cert)
    (hE1Ne : cert.e1Flag ≠ 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    {skShift : Nat} {mirror : Bool}
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    {word : List Nat} (hWLen : word.length = (cert.skels.getD skIdx default).K)
    (hWSumPos : 0 < word.sum)
    {e1Tr : E1StepTrace}
    (hE1TrDef : ∃ (B0 cutPos : Nat) (stepEdgeCounts : List Nat),
      e1Tr = buildE1StepTrace true (mkItem301Filter cert (cert.skels.getD skIdx default)).psiMode
        B0 cutPos stepEdgeCounts)
    (tr : E1MoveTrace (cert.skels.getD skIdx default).K cert.e1Flag cert.psiMode word e1Tr)
    (hRW : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default) mt it)
    (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default)) word none)
    (M : Skel301ExcisedMatch D hT ha0 (cert.skels.getD skIdx default) cert.modeId cert.psiMode
      cert.e1Flag hK skShift mirror kEar hEar word e1Tr tr) :
    let sk := cert.skels.getD skIdx default
    let res := buildItem301RawGraph cert sk hRW.raw.tb
    let rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds
    ∃ (termSpec : Nat → K301LocalState → K301LocalState →
        Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec),
      K301OnlineTransitionComplete rawCert k301LocalCode termSpec ∧
      CyclicDPTableTelescoping rawCert
        (buildK301CycleSteps rawCert k301LocalCode termSpec (k301LocalAt word) e1Tr none) 0 := by
  intro sk res rawCert
  let _ := hE1TrDef
  let meta_ := mkSkelMeta301 sk cert.modeId
  let tb := hRW.raw.tb
  let fu0 := earFu0 sk cert.modeId
  let dpSh := dpShift sk.K fu0 skShift mirror
  have hKPos : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  have hE1Flag1 : cert.e1Flag = 1 := hValid.hE1.resolve_left hE1Ne
  have hE1Bne : (cert.e1Flag != 0) = true := bne_iff_ne.mpr hE1Ne
  have hResSz : res.2.1.size = sk.K := (buildItem301RawGraph_termSpec cert sk tb hValid.hMode hRW.hTbDen hKPos).1
  have hFixTS : let ft := rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf res.2.2.fList res.2.2.bList (ft.faceIdxs, ft.bndIdxs, ft.piAngleNum)
        ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) []
        (-2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0) :=
    (buildItem301RawGraph_termSpec cert sk tb hValid.hMode hRW.hTbDen hKPos).2.1
  have hChkRaw : checkFixedSkeletonDP rawCert = true := hRW.raw.hCheckRaw hWfSk
  have hSchDP : checkDPSchemaMode (mkItem301DPCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds) = true := by
    have hChk := hChkRaw
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkFixedSkeletonDP at hChk
    have hSchRaw : checkDPSchemaMode rawCert = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChk).1).1
    have hStepSzEq : (mkItem301DPCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds).stepEdges.size =
        rawCert.stepEdges.size := by
      simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hResSz]
    unfold checkDPSchemaMode at hSchRaw ⊢
    rw [hStepSzEq]; exact hSchRaw
  have hProps := dpFilter_posAllowed_props cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds hSchDP
  have hRingGet (t : Nat) (ht : t < sk.K) :
      (Array.ofFn fun u : Fin sk.K => ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0) + u.val) % sk.K).getD t 0 = (fu0 + t) % sk.K := by
    rw [array_getD_eq_getElem_pt _ (by simp; exact ht), Array.getElem_ofFn]; rfl
  have hRingProps :
      (∀ u < sk.K, rawCert.filter.earFm.contains u = meta_.earFm.contains ((fu0 + u) % sk.K)) ∧
      (∀ u < sk.K, rawCert.filter.earFu.contains u = meta_.earFu.contains ((fu0 + u) % sk.K)) ∧
      (∀ u < sk.K, (fu0 + (u + 1) % sk.K) % sk.K = ((fu0 + u) % sk.K + 1) % sk.K) ∧
      (∀ u < sk.K, 0 < u → (fu0 + (u - 1)) % sk.K = ((fu0 + u) % sk.K + sk.K - 1) % sk.K) :=
    ⟨fun u hu => (hProps.2.2.2.1 u hu).trans (congrArg meta_.earFm.contains (hRingGet u hu)),
     fun u hu => (hProps.2.2.2.2.1 u hu).trans (congrArg meta_.earFu.contains (hRingGet u hu)),
     fun u hu => (hRingGet ((u + 1) % sk.K) (Nat.mod_lt _ hKPos)).symm.trans
       ((hProps.2.1 u hu).trans (congrArg (fun x => (x + 1) % sk.K) (hRingGet u hu))),
     fun u hu huPos => (hRingGet (u - 1) (by omega)).symm.trans
       ((hProps.2.2.1 u hu huPos).trans (congrArg (fun x => (x + sk.K - 1) % sk.K) (hRingGet u hu)))⟩
  have hEarNot0 : meta_.earFm.contains ((fu0 + 0) % sk.K) = false := earFm_contains_zero_false hWfSk hKPos
  have hAllowOf : ∀ u (hu : u < sk.K), k301PosAllowed rawCert.filter u (word.getD u 0) = true →
      allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt
        ((fu0 + u) % sk.K) (word.getD u 0) = true ∧
      word.getD u 0 ≤ max cert.gmc cert.gmt ∧
      (if meta_.earFm.contains ((fu0 + u) % sk.K) then
        max 1 (if cert.modeId == 2 then 1 else 0) ≤ word.getD u 0 ∧ word.getD u 0 ≤ cert.gmt
       else (if cert.modeId == 2 then 1 else 0) ≤ word.getD u 0 ∧ word.getD u 0 ≤ cert.gmc) := by
    intro u hu hp
    unfold k301PosAllowed at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hpr := hProps.2.2.2.2.2 u hu (word.getD u 0) hp.1.1.2 hp.1.2
    rw [array_getD_eq_getElem_pt _ (by simp; exact hu)] at hpr
    simp only [Array.getElem_ofFn] at hpr
    have hLeMax : word.getD u 0 ≤ max cert.gmc cert.gmt := by
      have h2 := hpr.2; split_ifs at h2 <;> omega
    exact ⟨hpr.1, hLeMax, hpr.2⟩
  let stepDescs (t : Nat) : List SymFaceDesc × List SymBndDesc :=
    let pCur := (fu0 + t) % sk.K
    let pPrev := (pCur + sk.K - 1) % sk.K
    let pNxt := (pCur + 1) % sk.K
    let sc := k301LocalAt word t
    let sn := k301LocalAt word ((t + 1) % sk.K)
    let earOpt :=
      match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
      | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then sk.K - 1 else t - 1) 0)
      | none => none
    ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
      (tr.psIn t) (tr.psOr t) (tr.mBef t) (tr.mAft t) earOpt
  let stepPi (t : Nat) : Int := -2 * tb.pv (meta_.sv ((fu0 + t) % sk.K) (word.getD t 0))
  have hStepEx : ∀ (t : Nat), t < sk.K →
      let sc := k301LocalAt word t
      let sn := k301LocalAt word ((t + 1) % sk.K)
      let cg := stepEarCarryG rawCert.filter (k301LocalAt word) t
      ∃ (tm : Array Nat × Array Nat × Int),
        rawEdgeToDPTransEdge
          (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
           e1Tr.srcUsed t, e1Tr.srcProx t, e1Tr.dstUsed t, e1Tr.dstProx t, e1Tr.isCut t,
           false, 0, cg, tm) ∈ (rawCert.stepEdges.getD t #[]).toList ∧
        TermSpecOf res.2.2.fList res.2.2.bList tm
          ((stepDescs t).1.map (SymFaceDesc.eval tb))
          ((stepDescs t).2.map (SymBndDesc.eval tb cert.e1Flag)) (stepPi t) := by
    intro t ht sc sn cg
    have htn : (t + 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
    obtain ⟨hallC, hleC, hRngC⟩ := hAllowOf t ht (hFilt.hPos t ht)
    obtain ⟨hallN, hleN, hRngN⟩ := hAllowOf _ htn (hFilt.hPos _ htn)
    have hscV : k301ValidState (max cert.gmc cert.gmt) sc = true := k301LocalAt_valid hleC
    have hsnV : k301ValidState (max cert.gmc cert.gmt) sn = true := k301LocalAt_valid hleN
    have hstepV : k301ValidStep sc sn = true := by
      dsimp only [sc, sn]; rw [← hWLen] at ht ⊢; exact k301LocalAt_step hWSumPos ht
    have hO := rawGraph_ord_at_ring cert sk tb hValid.hMode hRW.hTbDen hKPos
      t ht sc sn hscV hsnV hstepV
      (tr.psIn t) (tr.psOr t) (tr.psOut t) (tr.mBef t) (tr.mAft t) (tr.hMem t ht)
      (by rw [show sc.1 = word.getD t 0 from k301LocalAt_fst word t]; exact hallC)
      (by rw [show sn.1 = word.getD ((t + 1) % sk.K) 0 from k301LocalAt_fst word ((t + 1) % sk.K)]
          rw [← hRingProps.2.2.1 t ht]; exact hallN)
    have hInT := tr.hIn t ht
    have hOutT := tr.hOut t ht
    have hCutT := tr.hCut t ht
    dsimp only at hO
    have hfmFilt : rawCert.filter.earFm.contains t = meta_.earFm.contains ((fu0 + t) % sk.K) :=
      hRingProps.1 t ht
    cases hfm : meta_.earFm.contains ((fu0 + t) % sk.K) with
    | false =>
      have hcg0 : cg = 0 := by unfold cg stepEarCarryG; rw [hfmFilt.trans hfm]; rfl
      have hFindNone : meta_.ears.toList.find? (fun (_, _, fm, _) => fm == (fu0 + t) % sk.K) = none := by
        apply List.find?_eq_none.mpr
        rintro ⟨rep, fu, fm, fv⟩ hmem
        simp only [beq_iff_eq]; intro hEq
        have hIn : (fu0 + t) % sk.K ∈ meta_.earFm := by
          have : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
            unfold meta_ mkSkelMeta301; simp [Array.toList_map]
          rw [this, List.mem_map]; exact ⟨(rep, fu, fm, fv), hmem, hEq⟩
        have htr : meta_.earFm.contains ((fu0 + t) % sk.K) = true := List.contains_iff_mem.mpr hIn
        rw [hfm] at htr; exact Bool.noConfusion htr
      have hfm' : (mkSkelMeta301 sk cert.modeId).earFm.contains ((earFu0 sk cert.modeId + t) % sk.K) = false := hfm
      simp only [hfm', Bool.false_eq_true, ↓reduceIte] at hO
      obtain ⟨tm, htm, htmSp⟩ := hO
      refine ⟨tm, ?_, ?_⟩
      · have hMem := rawEdge_mem_rawCert_stepEdges cert sk mt it res.1 res.2.1
          hRW.raw.faceBounds hRW.raw.bndBounds ht htm
        rw [hCutT, hInT.1, hInT.2, hOutT.1, hOutT.2] at hMem
        rw [hcg0]
        exact hMem
      · have hsc1 : sc.1 = word.getD t 0 := k301LocalAt_fst word t
        dsimp only [stepDescs, stepPi]
        rw [hFindNone]
        rw [hsc1] at htmSp
        exact htmSp
    | true =>
      have htPos : 0 < t := by
        by_contra h0; have ht0 : t = 0 := by omega
        subst ht0; rw [hEarNot0] at hfm; exact Bool.noConfusion hfm
      have hfmMem : (fu0 + t) % sk.K ∈ meta_.earFm := List.contains_iff_mem.mp hfm
      have hearFmDef : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
        unfold meta_ mkSkelMeta301; simp [Array.toList_map]
      have hFindSome : ∃ rep fu fv,
          meta_.ears.toList.find? (fun (_, _, fm, _) => fm == (fu0 + t) % sk.K) =
            some (rep, fu, (fu0 + t) % sk.K, fv) ∧
          (rep, fu, (fu0 + t) % sk.K, fv) ∈ meta_.ears.toList := by
        cases hf : meta_.ears.toList.find? (fun (_, _, fm, _) => fm == (fu0 + t) % sk.K) with
        | none =>
          exfalso; rw [hearFmDef, List.mem_map] at hfmMem
          obtain ⟨⟨rep, fu, fm, fv⟩, hmem, hEq⟩ := hfmMem
          have hn := List.find?_eq_none.mp hf _ hmem; simp [hEq] at hn
        | some e =>
          rcases e with ⟨rep, fu, fm, fv⟩
          have hmem := List.mem_of_find?_eq_some hf
          have hEq : fm = (fu0 + t) % sk.K := beq_iff_eq.mp (by simpa using List.find?_some hf)
          subst hEq; exact ⟨rep, fu, fv, rfl, hmem⟩
      obtain ⟨rep, fu, fv, hFindEq, hEarMem⟩ := hFindSome
      have hEP := earProps_of_wf hWfSk rep fu ((fu0 + t) % sk.K) fv hEarMem
      have hPrevRing : (fu0 + (t - 1)) % sk.K = ((fu0 + t) % sk.K + sk.K - 1) % sk.K :=
        hRingProps.2.2.2 t ht htPos
      have hfuPrev : (fu0 + (t - 1)) % sk.K = fu := hPrevRing.trans hEP.2.1.symm
      have hEarFuPrev : rawCert.filter.earFu.contains (t - 1) = true := by
        rw [hRingProps.2.1 (t - 1) (by omega), hfuPrev]
        apply List.contains_iff_mem.mpr
        have : meta_.earFu = meta_.ears.toList.map (fun (_, fu, _, _) => fu) := by
          unfold meta_ mkSkelMeta301; simp [Array.toList_map]
        rw [this, List.mem_map]; exact ⟨(rep, fu, (fu0 + t) % sk.K, fv), hEarMem, rfl⟩
      have hEarFuCur : rawCert.filter.earFu.contains t = false := by
        rw [hRingProps.2.1 t ht]
        by_contra htr
        have hmemFu : (fu0 + t) % sk.K ∈ meta_.earFu :=
          List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false htr)
        have : meta_.earFu = meta_.ears.toList.map (fun (_, fu, _, _) => fu) := by
          unfold meta_ mkSkelMeta301; simp [Array.toList_map]
        rw [this, List.mem_map] at hmemFu
        obtain ⟨⟨r2, fu2, fm2, fv2⟩, hm2, hEq2⟩ := hmemFu
        dsimp only at hEq2
        exact (earProps_of_wf hWfSk r2 fu2 fm2 fv2 hm2).2.2.2.1 (hEq2.symm ▸ hfm)
      have hCgEq : cg = word.getD (t - 1) 0 := by
        dsimp only [cg]; unfold stepEarCarryG
        rw [hfmFilt.trans hfm, hEarFuCur, hEarFuPrev]; simp [htPos, k301LocalAt_fst]
      obtain ⟨hallPrev, _, hRngPrev⟩ :=
        hAllowOf (t - 1) (by omega) (hFilt.hPos (t - 1) (show t - 1 < rawCert.filter.K by change t - 1 < sk.K; omega))
      have hPrevNotFm : meta_.earFm.contains ((fu0 + (t - 1)) % sk.K) = false := by
        rw [hfuPrev]; exact Bool.eq_false_iff.mpr hEP.2.2.2.1
      have hNextNotFm : meta_.earFm.contains ((fu0 + (t + 1) % sk.K) % sk.K) = false := by
        rw [hRingProps.2.2.1 t ht, ← hEP.2.2.1]; exact Bool.eq_false_iff.mpr hEP.2.2.2.2
      simp only [hfm, ↓reduceIte] at hRngC
      simp only [hNextNotFm, Bool.false_eq_true, ↓reduceIte] at hRngN
      simp only [hPrevNotFm, Bool.false_eq_true, ↓reduceIte] at hRngPrev
      have hAllowPrev' : allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0)
          cert.gmc cert.gmt (((fu0 + t) % sk.K + sk.K - 1) % sk.K) (word.getD (t - 1) 0) = true :=
        hPrevRing ▸ hallPrev
      have hfm' : (mkSkelMeta301 sk cert.modeId).earFm.contains ((earFu0 sk cert.modeId + t) % sk.K) = true := hfm
      simp only [hfm', ↓reduceIte] at hO
      obtain ⟨tm, htm, htmSp⟩ := hO hWfSk rep fu fv hEarMem
        (by rw [show sc.1 = word.getD t 0 from k301LocalAt_fst word t]; omega)
        (by rw [show sc.1 = word.getD t 0 from k301LocalAt_fst word t]; exact hRngC.2)
        (by rw [show sn.1 = word.getD ((t + 1) % sk.K) 0 from k301LocalAt_fst word ((t + 1) % sk.K)]; exact hRngN.1)
        (by rw [show sn.1 = word.getD ((t + 1) % sk.K) 0 from k301LocalAt_fst word ((t + 1) % sk.K)]; exact hRngN.2)
        (word.getD (t - 1) 0) hRngPrev.1 hRngPrev.2 hAllowPrev'
      refine ⟨tm, ?_, ?_⟩
      · have hMem := rawEdge_mem_rawCert_stepEdges cert sk mt it res.1 res.2.1
          hRW.raw.faceBounds hRW.raw.bndBounds ht htm
        rw [hCutT, hInT.1, hInT.2, hOutT.1, hOutT.2, ← hCgEq] at hMem
        exact hMem
      · have hTNe0 : (t == 0) = false := beq_false_of_ne (by omega)
        have hsc1 : sc.1 = word.getD t 0 := k301LocalAt_fst word t
        dsimp only [stepDescs, stepPi]
        rw [hFindEq]
        simp only [hTNe0, Bool.false_eq_true, ↓reduceIte]
        rw [hsc1] at htmSp
        exact htmSp
  let ov : Nat → Option StepTermOverride := fun t =>
    if ht : t < sk.K then
      let sc := k301LocalAt word t
      let sn := k301LocalAt word ((t + 1) % sk.K)
      let cg := stepEarCarryG rawCert.filter (k301LocalAt word) t
      let tm := Classical.choose (hStepEx t ht)
      some (sc, sn, e1Tr.srcUsed t, e1Tr.srcProx t, e1Tr.dstUsed t, e1Tr.dstProx t,
        e1Tr.isCut t, false, 0, cg, #[⟨tm.1, tm.2.1, tm.2.2⟩])
    else none
  let termSpec := overrideStepTermSpec (selectRawTermSpec rawCert) ov
  have hBaseComp := hRW.raw.hOnlineComplete hWfSk
  have hComp : K301OnlineTransitionComplete rawCert k301LocalCode termSpec := by
    refine K301OnlineTransitionComplete.override hBaseComp ov ?_
    intro t ht sc sn u0 p0 u1 p1 isCut isCap capBAdd cg ts hOv
    dsimp only [ov] at hOv
    have htK : t < sk.K := ht
    rw [dite_eq_left htK] at hOv
    simp only [Option.some.injEq, Prod.mk.injEq] at hOv
    rcases hOv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (Classical.choose_spec (hStepEx t htK)).1
  let cycleSteps := buildK301CycleSteps rawCert k301LocalCode termSpec (k301LocalAt word) e1Tr none
  refine ⟨termSpec, hComp, ?_⟩
  have hStepsLen : cycleSteps.length = sk.K := buildK301CycleSteps_length _ _ _ _ _ _
  have hStepTS : ∀ (t : Nat) (ht : t < cycleSteps.length),
      let ts := (cycleSteps[t]'ht).tableTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf res.2.2.fList res.2.2.bList (ts.faceIdxs, ts.bndIdxs, ts.piAngleNum)
        ((stepDescs t).1.map (SymFaceDesc.eval tb))
        ((stepDescs t).2.map (SymBndDesc.eval tb cert.e1Flag)) (stepPi t) := by
    intro t ht
    have htK : t < sk.K := by omega
    have hGet := buildK301CycleSteps_none_getElem_pt rawCert k301LocalCode termSpec (k301LocalAt word) e1Tr t ht
    have hOvT : ov t = some (k301LocalAt word t, k301LocalAt word ((t + 1) % sk.K),
        e1Tr.srcUsed t, e1Tr.srcProx t, e1Tr.dstUsed t, e1Tr.dstProx t, e1Tr.isCut t,
        false, 0, stepEarCarryG rawCert.filter (k301LocalAt word) t,
        #[⟨(Classical.choose (hStepEx t htK)).1, (Classical.choose (hStepEx t htK)).2.1,
           (Classical.choose (hStepEx t htK)).2.2⟩]) := by
      dsimp only [ov]; rw [dite_eq_left htK]
    have hHit := overrideStepTermSpec_hit (selectRawTermSpec rawCert) ov hOvT
    have hKRaw : rawCert.K = sk.K := rfl
    rw [hGet]; dsimp only [termSpec]; rw [hKRaw, hHit]
    exact (Classical.choose_spec (hStepEx t htK)).2
  set fixedPi0 : Int := -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0
  have hAllTS := allTableTermSpec_of_steps rawCert cycleSteps res.2.2.fList res.2.2.bList
    ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) fixedPi0
    (fun t => (stepDescs t).1.map (SymFaceDesc.eval tb))
    (fun t => (stepDescs t).2.map (SymBndDesc.eval tb cert.e1Flag))
    stepPi hFixTS hStepTS
  dsimp only at hAllTS
  have hAllFEq :
      (dddSymDescs meta_ sk).map (SymFaceDesc.eval tb) ++
        (List.range cycleSteps.length).flatMap (fun t => (stepDescs t).1.map (SymFaceDesc.eval tb)) =
      (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).1.map (SymFaceDesc.eval tb) := by
    rw [hStepsLen]; unfold excisedCycleSymDescs
    simp only [stepDescs, fu0, earFu0, meta_, List.map_append, List.map_flatMap]
  have hAllBEq :
      (List.range cycleSteps.length).flatMap (fun t => (stepDescs t).2.map (SymBndDesc.eval tb cert.e1Flag)) =
      (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2.map (SymBndDesc.eval tb cert.e1Flag) := by
    rw [hStepsLen]; unfold excisedCycleSymDescs
    simp only [stepDescs, fu0, earFu0, meta_, List.map_flatMap]
  rw [hAllFEq, hAllBEq] at hAllTS
  let flux := canonicalEdgeFlux301 D tb M.vRole M.faceType M.odInt M.wiBnd M.wjBnd (some (kEar, M.wiCut, M.wjCut))
  let psiV : Fin D.m → Int := fun v => (tb.psiMap.find? (M.vRole v)).getD 0
  let wLInt : Fin D.B → Int := fun k => M.wiBnd k * psiV (D.boundary.owner k)
  let wRInt : Fin D.B → Int := fun k => M.wjBnd k * psiV (D.boundary.owner (D.boundary.next k))
  let wCutLInt : Int := M.wiCut * psiV (D.boundary.owner (ownerPrev D kEar))
  let wCutRInt : Int := M.wjCut * psiV (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))
  let W := buildGlobalDualWeights301Mir D tb mirror M.vRole
    (fun e => (flux e).1) (fun e => (flux e).2)
    (fun e => (canonicalEdgeFlux301_swap D tb M.vRole M.faceType M.hFaceTypeNe0 M.odInt M.hOdAnti
      M.wiBnd M.wjBnd (some (kEar, M.wiCut, M.wjCut)) e).1)
    (fun e => (canonicalEdgeFlux301_swap D tb M.vRole M.faceType M.hFaceTypeNe0 M.odInt M.hOdAnti
      M.wiBnd M.wjBnd (some (kEar, M.wiCut, M.wjCut)) e).2)
    wLInt wRInt
  have hDenPosR : (0 : ℝ) < (tb.den : ℝ) := by exact_mod_cast hRW.hDenPos
  have hNextPrev : ∀ k : Fin D.B, D.boundary.next (ownerPrev D k) = k :=
    fun k => DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev D k
  have hPsiNonpos := k301_excisedPsi_nonpos_of_endpoints D kEar W
    ((wCutLInt : ℝ) / (tb.den : ℝ)) ((wCutRInt : ℝ) / (tb.den : ℝ))
    (by
      dsimp only [W, buildGlobalDualWeights301Mir, wRInt, wCutLInt, psiV]
      rw [hNextPrev, ← add_div]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hDenPosR.le
      rcases M.hPsiCancel with hp0 | ⟨hL, _, _⟩
      · rw [hRW.hPsiZero hp0]; simp
      · have hEq : M.wjBnd (ownerPrev D (ownerPrev D kEar)) *
            (tb.psiMap.find? (M.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 +
          M.wiCut * (tb.psiMap.find? (M.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 =
          (M.wjBnd (ownerPrev D (ownerPrev D kEar)) + M.wiCut) *
            (tb.psiMap.find? (M.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 := by ring
        have hEqZ : ((M.wjBnd (ownerPrev D (ownerPrev D kEar)) *
            (tb.psiMap.find? (M.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 +
          M.wiCut * (tb.psiMap.find? (M.vRole (D.boundary.owner (ownerPrev D kEar)))).getD 0 : Int) : ℝ) = 0 := by
          rw [hEq, hL, zero_mul]; simp
        push_cast at hEqZ ⊢; linarith)
    (by
      dsimp only [W, buildGlobalDualWeights301Mir, wLInt, wCutRInt, psiV]
      rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev, ← add_div]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hDenPosR.le
      rcases M.hPsiCancel with hp0 | ⟨_, hR, _⟩
      · rw [hRW.hPsiZero hp0]; simp
      · have hEq : M.wiBnd (D.boundary.next kEar) *
            (tb.psiMap.find? (M.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 +
          M.wjCut * (tb.psiMap.find? (M.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 =
          (M.wiBnd (D.boundary.next kEar) + M.wjCut) *
            (tb.psiMap.find? (M.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 := by ring
        have hEqZ : ((M.wiBnd (D.boundary.next kEar) *
            (tb.psiMap.find? (M.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 +
          M.wjCut * (tb.psiMap.find? (M.vRole (D.boundary.owner (D.boundary.next kEar)))).getD 0 : Int) : ℝ) = 0 := by
          rw [hEq, hR, zero_mul]; simp
        push_cast at hEqZ ⊢; linarith)
    (fun k hk1 hk2 hk3 => by
      dsimp only [W, buildGlobalDualWeights301Mir, wLInt, wRInt, psiV]
      rw [hNextPrev, ← add_div]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hDenPosR.le
      rcases M.hPsiCancel with hp0 | ⟨_, _, hO⟩
      · rw [hRW.hPsiZero hp0]; simp
      · have hEq : M.wiBnd k * (tb.psiMap.find? (M.vRole (D.boundary.owner k))).getD 0 +
          M.wjBnd (ownerPrev D k) * (tb.psiMap.find? (M.vRole (D.boundary.owner k))).getD 0 =
          (M.wiBnd k + M.wjBnd (ownerPrev D k)) *
            (tb.psiMap.find? (M.vRole (D.boundary.owner k))).getD 0 := by ring
        have hEqZ : ((M.wiBnd k * (tb.psiMap.find? (M.vRole (D.boundary.owner k))).getD 0 +
          M.wjBnd (ownerPrev D k) * (tb.psiMap.find? (M.vRole (D.boundary.owner k))).getD 0 : Int) : ℝ) = 0 := by
          rw [hEq, hO k hk1 hk2 hk3, zero_mul]; simp
        push_cast at hEqZ ⊢; linarith)
  let sFaces : Finset D.Face := (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)
  let sBnds : Finset (Fin D.B) := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)
  let fIdxL := allTableFaceIdxs rawCert cycleSteps 0
  let bIdxL := allTableBndIdxs rawCert cycleSteps 0
  let faceSlot : D.Face → Nat := fun f =>
    if hf : f ∈ sFaces then fIdxL.getD (M.faceBij ⟨f, hf⟩).val 0 else 0
  let bndSlot : Fin D.B → Nat := fun k =>
    if hk : k ∈ sBnds then bIdxL.getD (M.bndBij (some ⟨k, hk⟩)).val 0 else 0
  let cutSlot : Nat := bIdxL.getD (M.bndBij none).val 0
  let faceGauge : D.Face → Int := fun f =>
    if hf : f ∈ sFaces then
      ((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).1[(M.faceBij ⟨f, hf⟩).val]'(M.faceBij ⟨f, hf⟩).isLt |>.eval tb).2
    else 0
  let faceShift : D.Face → ℝ := fun f => (faceGauge f : ℝ) / (tb.den : ℝ)
  let bndShift : Fin D.B → ℝ := fun k =>
    ((-(min (tb.pv (M.vRole (D.boundary.owner k)))
            (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k))))) : Int) : ℝ) / (tb.den : ℝ)
  let cutShift : ℝ :=
    ((-(min (tb.pv (M.vRole (D.boundary.owner (ownerPrev D kEar))))
            (tb.pv (M.vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))) : Int) : ℝ) / (tb.den : ℝ)
  have hFLen : fIdxL.length = (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).1.length := by
    simpa [fIdxL] using hAllTS.1
  have hBLen : bIdxL.length = (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2.length := by
    simpa [bIdxL] using hAllTS.2.1
  have hFK2 := hRW.raw.hFaceK2
  have hBK2 : ∀ idx < rawCert.bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (res.2.2.bList.getD idx default))
        (rawCert.bndBounds.getD idx 0) := fun idx hlt => by
    have h := hRW.raw.hBndK2 idx hlt; rw [hValid.hUNum, hValid.hUDen] at h; exact h
  unfold CyclicDPTableTelescoping
  refine k301_excisedEar_telescoping_of_gaugeShifted D hT kEar hEar
    (cert := rawCert) (cycleSteps := cycleSteps) (j := 0) W
    ((wCutLInt : ℝ) / (tb.den : ℝ)) ((wCutRInt : ℝ) / (tb.den : ℝ))
    hPsiNonpos faceSlot bndSlot cutSlot faceShift bndShift cutShift ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2, hfl⟩ := M.hFaceMatch ⟨f, hf⟩
    obtain ⟨he0, he1, he2⟩ := hfl tb
    have hiLt : (M.faceBij ⟨f, hf⟩).val <
        ((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).1.map (SymFaceDesc.eval tb)).length := by
      rw [List.length_map]; exact (M.faceBij ⟨f, hf⟩).isLt
    obtain ⟨hSlotF, hKeyF⟩ := hAllTS.2.2.1 (M.faceBij ⟨f, hf⟩).val hiLt
    have hFS : faceSlot f = fIdxL.getD (M.faceBij ⟨f, hf⟩).val 0 := dite_eq_left hf
    have hSlotB : faceSlot f < rawCert.faceBounds.size := by
      rw [hFS, show rawCert.faceBounds.size = res.2.2.fList.size from hRW.raw.hFaceSz]; exact hSlotF
    have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) :=
      mkRat_cast_real_pt hRW.hDenPos
    set e0 := if (v1, v2) ∈ directedEdges (positiveTriangle f) then flux (v1, v2) else flux (v2, v1)
    set e1 := if (v2, v0) ∈ directedEdges (positiveTriangle f) then flux (v2, v0) else flux (v0, v2)
    set e2 := if (v0, v1) ∈ directedEdges (positiveTriangle f) then flux (v0, v1) else flux (v1, v0)
    let A : FaceVertexAlignment D W f
        (mkUnshiftedFaceSpec tb.den (tb.pv (M.vRole v0)) e0.1 e0.2
          (tb.pv (M.vRole v1)) e1.1 e1.2 (tb.pv (M.vRole v2)) e2.1 e2.2) :=
      { v0 := v0, v1 := v1, v2 := v2, h01 := h01, h12 := h12, h02 := h02
        hv0 := hv0, hv1 := hv1, hv2 := hv2
        hp0 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301Mir, hRat]
        hp1 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301Mir, hRat]
        hp2 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeights301Mir, hRat]
        hl0 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e0]; split_ifs <;> rfl
        hl1 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e1]; split_ifs <;> rfl
        hl2 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e2]; split_ifs <;> rfl
        hm0 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e0]; split_ifs <;> rfl
        hm1 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e1]; split_ifs <;> rfl
        hm2 := by simp only [mkUnshiftedFaceSpec, hRat, W, buildGlobalDualWeights301Mir, e2]; split_ifs <;> rfl }
    have hCert := hFK2 (faceSlot f) hSlotB
    simp only [List.getElem_map] at hKeyF
    have hGaugeEq : faceGauge f = min (tb.pv (M.vRole v0)) (min (tb.pv (M.vRole v1)) (tb.pv (M.vRole v2))) := by
      dsimp only [faceGauge]; rw [dite_eq_left hf]; dsimp only [SymFaceDesc.eval, mkFaceKeyGauge]; rw [hr0, hr1, hr2]
    have hKeyRewrite : res.2.2.fList.getD (faceSlot f) default =
        (let c := min (tb.pv (M.vRole v0)) (min (tb.pv (M.vRole v1)) (tb.pv (M.vRole v2)))
         let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
           sortFace3 (tb.pv (M.vRole v0) - c, e0.1, e0.2)
                     (tb.pv (M.vRole v1) - c, e1.1, e1.2)
                     (tb.pv (M.vRole v2) - c, e2.1, e2.2)
         ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩) := by
      rw [hFS, hKeyF]; dsimp only [SymFaceDesc.eval, mkFaceKeyGauge]
      rw [hr0, hr1, hr2, ← he0, ← he1, ← he2]
    rw [hKeyRewrite] at hCert
    have hb := dualFaceWeight_le_of_shiftedFaceKey D hT.1 W f hRW.hDenPos A hCert
    unfold oracleBoundVal
    simpa only [faceShift, hGaugeEq, show rawCert.faceBounds = hRW.raw.faceBounds from rfl,
      show tb = hRW.raw.tb from rfl] using hb
  · intro k hk
    set dB := (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2[(M.bndBij (some ⟨k, hk⟩)).val]'(M.bndBij (some ⟨k, hk⟩)).isLt
    obtain ⟨hoa, hob, hisCut, hwi, hwj, heqLx⟩ := M.hBndMatch ⟨k, hk⟩
    have hiLt : (M.bndBij (some ⟨k, hk⟩)).val <
        ((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2.map (SymBndDesc.eval tb cert.e1Flag)).length := by
      rw [List.length_map]; exact (M.bndBij (some ⟨k, hk⟩)).isLt
    obtain ⟨hSlotB0, hKeyB⟩ := hAllTS.2.2.2.1 (M.bndBij (some ⟨k, hk⟩)).val hiLt
    have hBS : bndSlot k = bIdxL.getD (M.bndBij (some ⟨k, hk⟩)).val 0 := dite_eq_left hk
    have hSlotB : bndSlot k < rawCert.bndBounds.size := by
      rw [hBS, show rawCert.bndBounds.size = res.2.2.bList.size from hRW.raw.hBndSz]; exact hSlotB0
    simp only [List.getElem_map] at hKeyB
    have hFluxB := canonicalEdgeFlux301_boundary D tb M.vRole M.faceType M.odInt
      M.wiBnd M.wjBnd (some (kEar, M.wiCut, M.wjCut)) k
    have hKeyEq :
        let ui := D.boundary.owner k; let uj := D.boundary.owner (D.boundary.next k)
        let oa := if mirror then M.vRole uj else M.vRole ui
        let ob := if mirror then M.vRole ui else M.vRole uj
        let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
        let wA := if mirror then wRInt k else wLInt k
        let wB := if mirror then wLInt k else wRInt k
        res.2.2.bList.getD (bndSlot k) default =
          ⟨tb.den, tb.L + c, pi - c, pj - c, (flux (ui, uj)).1, (flux (ui, uj)).2,
           (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
           (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0, wA, wB, false⟩ := by
      rw [hBS, hKeyB]; dsimp only [SymBndDesc.eval]
      have hFluxEq : flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) =
          tb.eLxLe 4 0 dB.oa dB.ob 0 false dB.wi dB.wj := by
        dsimp only [flux]; rw [hFluxB]; exact heqLx tb
      rw [show dB.isCut = false from hisCut, ← hFluxEq,
          show dB.oa = _ from hoa, show dB.ob = _ from hob,
          show dB.wi = _ from hwi, show dB.wj = _ from hwj, hE1Bne]
      simp only [↓reduceIte]; cases mirror <;> rfl
    unfold oracleBoundVal
    exact bndKey_bound_of_role301_mir_pt D hT.1 tb hRW.hDenPos mirror M.vRole
      (fun e => (flux e).1) (fun e => (flux e).2) _ _ wLInt wRInt k hSlotB hBK2 hKeyEq
  · set dC := (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2[(M.bndBij none).val]'(M.bndBij none).isLt
    obtain ⟨hoa, hob, hisCut, hwi, hwj, heqLx⟩ := M.hCutMatch
    have hiLt : (M.bndBij none).val <
        ((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2.map (SymBndDesc.eval tb cert.e1Flag)).length := by
      rw [List.length_map]; exact (M.bndBij none).isLt
    obtain ⟨hSlotC0, hKeyC⟩ := hAllTS.2.2.2.1 (M.bndBij none).val hiLt
    have hSlotC : cutSlot < rawCert.bndBounds.size := by
      rw [show rawCert.bndBounds.size = res.2.2.bList.size from hRW.raw.hBndSz]; exact hSlotC0
    simp only [List.getElem_map] at hKeyC
    have hFluxC := canonicalEdgeFlux301_cutChord D tb M.vRole M.faceType M.odInt
      M.wiBnd M.wjBnd kEar M.wiCut M.wjCut
    have hKeyEq :
        let ui := D.boundary.owner (ownerPrev D kEar)
        let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
        let oa := if mirror then M.vRole uj else M.vRole ui
        let ob := if mirror then M.vRole ui else M.vRole uj
        let pi := tb.pv oa; let pj := tb.pv ob; let c := min pi pj
        let wA := if mirror then wCutRInt else wCutLInt
        let wB := if mirror then wCutLInt else wCutRInt
        res.2.2.bList.getD cutSlot default =
          ⟨tb.den, tb.L + c, pi - c, pj - c, (flux (ui, uj)).1, (flux (ui, uj)).2,
           (tb.p1Map.find? oa).getD 0, (tb.p1Map.find? ob).getD 0,
           (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0, wA, wB, true⟩ := by
      rw [hKeyC]; dsimp only [SymBndDesc.eval]
      have hFluxEq : flux (D.boundary.owner (ownerPrev D kEar),
          D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) =
          tb.eLxLe 4 0 dC.oa dC.ob 0 true dC.wi dC.wj := by
        dsimp only [flux]; rw [hFluxC]; exact heqLx tb
      rw [show dC.isCut = true from hisCut, ← hFluxEq,
          show dC.oa = _ from hoa, show dC.ob = _ from hob,
          show dC.wi = _ from hwi, show dC.wj = _ from hwj, hE1Bne]
      simp only [↓reduceIte]; cases mirror <;> rfl
    unfold oracleBoundVal
    exact cutKey_bound_of_role301_mir_pt D hT.1 hEar tb hRW.hDenPos mirror M.vRole
      (fun e => (flux e).1) (fun e => (flux e).2) _ _ wLInt wRInt wCutLInt wCutRInt hSlotC hBK2 hKeyEq
  · let eF : {f : D.Face // f ∈ sFaces} ≃ Fin fIdxL.length := M.faceBij.trans (finCongr hFLen.symm)
    exact finset_toList_map_perm_of_equiv sFaces fIdxL eF faceSlot fun f hf => by
      dsimp only [faceSlot, eF]; rw [dite_eq_left hf]
      have hLt : (M.faceBij ⟨f, hf⟩).val < fIdxL.length := by rw [hFLen]; exact (M.faceBij ⟨f, hf⟩).isLt
      simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]; rfl
  · let eB : Option {k : Fin D.B // k ∈ sBnds} ≃ Fin bIdxL.length := M.bndBij.trans (finCongr hBLen.symm)
    exact option_finset_toList_map_perm_of_equiv sBnds bIdxL eB cutSlot bndSlot
      (by
        dsimp only [cutSlot, eB]
        have hLt : (M.bndBij none).val < bIdxL.length := by rw [hBLen]; exact (M.bndBij none).isLt
        simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]; rfl)
      (fun k hk => by
        dsimp only [bndSlot, eB]; rw [dite_eq_left hk]
        have hLt : (M.bndBij (some ⟨k, hk⟩)).val < bIdxL.length := by
          rw [hBLen]; exact (M.bndBij (some ⟨k, hk⟩)).isLt
        simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]; rfl)
  · have hRawDen : (rawCert.den : ℝ) = (tb.den : ℝ) := by exact_mod_cast hRW.hTbDen.symm
    suffices hEq : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f ∈ sFaces, faceShift f) + (∑ k ∈ sBnds, bndShift k) + cutShift =
        ((allTablePiAngleNum rawCert cycleSteps 0 : Int) : ℝ) / (tb.den : ℝ) by
      rw [hEq, ← hRawDen]
    have hDeepSum : (∑ v ∈ DeepSites D, tb.pv (M.vRole v)) =
        ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).sum := by
      have h1 : (∑ v ∈ DeepSites D, tb.pv (M.vRole v)) =
          ∑ v : {v // v ∈ DeepSites D}, tb.pv (M.vRole v.val) := (Finset.sum_attach _ _).symm
      rw [h1, ← Equiv.sum_comp M.deepBij, Fin.sum_univ_def]
      apply congrArg List.sum
      apply List.ext_getElem (by by_cases h : skIdx < cert.skels.size <;> simp [sk, Array.getD, h])
      intro i hi1 hi2
      have hiD : i < sk.d := by simpa using hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact congrArg tb.pv (M.hDeepRole ⟨i, hiD⟩)
    have hShellSum : (∑ v ∈ ShellSites D, tb.pv (M.vRole v)) =
        ((List.range sk.K).map fun t => tb.pv (meta_.sv ((fu0 + t) % sk.K) (word.getD t 0))).sum := by
      let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
      let ring0 : Fin sk.K → Fin D.m := fun t => shellRing P (t.cast hK.symm)
      let ring := dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT) ring0 dpSh mirror
      have hring_inj : Function.Injective ring :=
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing_inj D _ ring0
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_inj P h)))
          dpSh mirror
      have hring_surj : Finset.univ.image ring = ShellSites D :=
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing_surj D _ ring0 (by
          rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_surj P]
          ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, ring0]
          exact ⟨fun ⟨t, h⟩ => ⟨t.cast hK.symm, h⟩, fun ⟨u, h⟩ => ⟨u.cast hK, by simpa using h⟩⟩)
          dpSh mirror
      rw [← hring_surj, Finset.sum_image (fun a _ b _ h => hring_inj h), Fin.sum_univ_def]
      apply congrArg List.sum
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hiK : i < sk.K := by simpa using hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact congrArg tb.pv (M.hShellRole ⟨i, hiK⟩)
    have hFaceGaugeSum : (∑ f ∈ sFaces, faceGauge f) =
        (((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).1.map
          (SymFaceDesc.eval tb)).map Prod.snd).sum := by
      let gL := ((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).1.map
        (SymFaceDesc.eval tb)).map Prod.snd
      have hLen : gL.length = (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).1.length := by
        simp [gL]
      let eF : {f : D.Face // f ∈ sFaces} ≃ Fin gL.length := M.faceBij.trans (finCongr hLen.symm)
      exact finset_sum_eq_list_sum_of_equiv sFaces gL eF faceGauge fun f hf => by
        dsimp only [gL, eF, faceGauge]; rw [dite_eq_left hf]
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, List.getElem_map]
    have hBndGaugeSum :
        min (tb.pv (M.vRole (D.boundary.owner (ownerPrev D kEar))))
            (tb.pv (M.vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))) +
        (∑ k ∈ sBnds, min (tb.pv (M.vRole (D.boundary.owner k)))
                          (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k))))) =
        (((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2.map
          (SymBndDesc.eval tb cert.e1Flag)).map Prod.snd).sum := by
      let gL := ((excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2.map
        (SymBndDesc.eval tb cert.e1Flag)).map Prod.snd
      have hLen : gL.length = (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2.length := by
        simp [gL]
      let eB : Option {k : Fin D.B // k ∈ sBnds} ≃ Fin gL.length := M.bndBij.trans (finCongr hLen.symm)
      refine option_finset_sum_eq_list_sum_of_equiv sBnds gL eB _ _ ?_ ?_
      · set dC := (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2[(M.bndBij none).val]'(M.bndBij none).isLt
        obtain ⟨hoa, hob, _, _, _, _⟩ := M.hCutMatch
        simp only [gL, eB, Equiv.trans_apply, finCongr_apply, Fin.val_cast, List.getElem_map, SymBndDesc.eval]
        change _ = min (tb.pv dC.oa) (tb.pv dC.ob)
        rw [show dC.oa = _ from hoa, show dC.ob = _ from hob]
        cases mirror
        · rfl
        · exact min_comm _ _
      · intro k hk
        set dB := (excisedCycleSymDescs sk cert.modeId cert.psiMode word tr).2[(M.bndBij (some ⟨k, hk⟩)).val]'(M.bndBij (some ⟨k, hk⟩)).isLt
        obtain ⟨hoa, hob, _, _, _, _⟩ := M.hBndMatch ⟨k, hk⟩
        simp only [gL, eB, Equiv.trans_apply, finCongr_apply, Fin.val_cast, List.getElem_map, SymBndDesc.eval]
        change _ = min (tb.pv dB.oa) (tb.pv dB.ob)
        rw [show dB.oa = _ from hoa, show dB.ob = _ from hob]
        cases mirror
        · rfl
        · exact min_comm _ _
    have hFixedPi : fixedPi0 =
        -2 * tb.L - 2 * ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).sum := by
      dsimp only [fixedPi0]
      rw [foldl_range_add_eq_sum_pt sk.d (fun dj => 2 * tb.pv (meta_.dv.getD dj default)) 0, zero_add]
      have hMul2 : ∀ L : List Int, (L.map (2 * ·)).sum = 2 * L.sum := fun L => by
        induction L with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
      rw [show ((List.range sk.d).map fun dj => 2 * tb.pv (meta_.dv.getD dj default)) =
          ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).map (2 * ·) by rw [List.map_map]; rfl,
          hMul2]
    have hStepPiSum : ((List.range cycleSteps.length).map stepPi).sum =
        -2 * ((List.range sk.K).map fun t => tb.pv (meta_.sv ((fu0 + t) % sk.K) (word.getD t 0))).sum := by
      rw [hStepsLen]
      have hMulN2 : ∀ L : List Int, (L.map (-2 * ·)).sum = -2 * L.sum := fun L => by
        induction L with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
      rw [show ((List.range sk.K).map stepPi) =
          ((List.range sk.K).map fun t => tb.pv (meta_.sv ((fu0 + t) % sk.K) (word.getD t 0))).map (-2 * ·) by
            rw [List.map_map]; rfl,
          hMulN2]
    have hPiEqInt :
        -(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (M.vRole v))) +
          (∑ f ∈ sFaces, faceGauge f) +
          (∑ k ∈ sBnds, -(min (tb.pv (M.vRole (D.boundary.owner k)))
                               (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k)))))) +
          -(min (tb.pv (M.vRole (D.boundary.owner (ownerPrev D kEar))))
                (tb.pv (M.vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))) =
        allTablePiAngleNum rawCert cycleSteps 0 := by
      rw [hAllTS.2.2.2.2, hFixedPi, hStepPiSum,
          sum_interiorSites_eq_deep_add_shell_pt D (fun v => tb.pv (M.vRole v)),
          hDeepSum, hShellSum, hFaceGaugeSum, Finset.sum_neg_distrib, ← hBndGaugeSum]
      ring
    have hLhsR :
        -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
          (∑ f ∈ sFaces, faceShift f) + (∑ k ∈ sBnds, bndShift k) + cutShift =
        ((-(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (M.vRole v))) +
          (∑ f ∈ sFaces, faceGauge f) +
          (∑ k ∈ sBnds, -(min (tb.pv (M.vRole (D.boundary.owner k)))
                               (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k)))))) +
          -(min (tb.pv (M.vRole (D.boundary.owner (ownerPrev D kEar))))
                (tb.pv (M.vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))))) : Int) : ℝ) /
          (tb.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights301Mir, faceShift, bndShift, cutShift]
      simp only [← Finset.sum_div, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      ring
    rw [hLhsR, hPiEqInt]

/-! ### 2.3 Unified `CyclicDP` (`k301`) Bundle Entrypoint (no Manual Role Ledgers) -/

/-- Table-free mode witness covering all three `k301` modes (`.cleanOrd`, `.singleCap`,
`.excisedEar`) with zero manual `CoreFullRolePlan301` / `K301FullRoleLedger` /
`CleanExcisedRolePlan301` construction. -/
inductive CyclicDPAutoMode
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (cert : K301FullCert) (skIdx : Nat) : Type where
  | cleanOrd
      (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
      (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
      (hB : D.B = cert.B)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (skShift : Nat) (mirror : Bool)
      (hHShell : (cert.skels.getD skIdx default).hShell =
        canonicalDihedralHShell D hT ha0 hK skShift mirror)
      (hEarTips : checkSkel301EarTips (cert.skels.getD skIdx default) cert.modeId = true)
      (hGmc : maxFanDegree D ≤ cert.gmc)
      (hGmt : ∀ fm ∈ (mkSkelMeta301 (cert.skels.getD skIdx default) cert.modeId).earFm,
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD fm 0 ≤ cert.gmt)
      (hGBounds : ∀ (idx lo hi : Nat), (idx, lo, hi) ∈ cert.gBounds →
        lo ≤ (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ∧
        (canonicalDihedralWord D hT ha0 hK skShift mirror).getD idx 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        ¬ ∃ i < (cert.skels.getD skIdx default).K,
          (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
          (canonicalDihedralWord D hT ha0 hK skShift mirror).getD
            ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD
            ((i + 1) % (cert.skels.getD skIdx default).K) 0 = 3)
      (match301 : Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
        cert.modeId cert.psiMode hK skShift mirror)
  | singleCap
      (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
      (hC2Ne : cert.c2Flag ≠ 0)
      (hNoEars : (cert.skels.getD skIdx default).ears = #[])
      (hB : D.B = cert.B)
      (hKFull : shellCount D = (cert.skels.getD skIdx default).K + 2)
      (shift : Nat) (mirror : Bool)
      (capIdx diag : Nat) (hCapLt : capIdx < (cert.skels.getD skIdx default).K)
      (hDiag : diag = 0 ∨ diag = 1)
      (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
        (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD
          (if t ≤ capIdx then t else t + 2) 0 ≤ cert.gmc)
      (hTipALe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 1) 0 ≤ cert.gmt)
      (hTipBLe : (canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 2) 0 ≤ cert.gmt)
      (match301 : Skel301CapMatch D hT ha0 (cert.skels.getD skIdx default)
        cert.modeId hKFull shift mirror capIdx diag)
  | excisedEar
      (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
      (hE1Ne : cert.e1Flag ≠ 0)
      (hB : D.B = cert.B)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (skShift : Nat) (mirror : Bool)
      (tCut : Nat) (htCut : tCut < (cert.skels.getD skIdx default).K)
      (rCut : Nat)
      (hrCut : rCut < (excisedEarWord
        (canonicalDihedralWord D hT ha0 hK
          (dpShift (cert.skels.getD skIdx default).K (earFu0 (cert.skels.getD skIdx default) cert.modeId)
            skShift mirror) mirror) tCut).getD tCut 0)
      (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
        (excisedEarWord
          (canonicalDihedralWord D hT ha0 hK
            (dpShift (cert.skels.getD skIdx default).K (earFu0 (cert.skels.getD skIdx default) cert.modeId)
              skShift mirror) mirror) tCut).getD t 0 ≤ cert.gmc)
      (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let meta_ := mkSkelMeta301 sk cert.modeId
        let i := (earFu0 sk cert.modeId + t) % sk.K
        let w := excisedEarWord
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
        meta_.earFm.contains i = true → 1 ≤ w.getD t 0 ∧ w.getD t 0 ≤ cert.gmt)
      (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let i := (earFu0 sk cert.modeId + t) % sk.K
        let w := excisedEarWord
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
        ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
          lo ≤ w.getD t 0 ∧ w.getD t 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        let sk := cert.skels.getD skIdx default
        let w := excisedEarWord
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
        ¬ ∃ t < sk.K,
          w.getD t 0 = 0 ∧ sk.hShell.getD ((earFu0 sk cert.modeId + t) % sk.K) 0 = 3 ∧
          w.getD ((t + 1) % sk.K) 0 = 0 ∧
          sk.hShell.getD ((earFu0 sk cert.modeId + (t + 1) % sk.K) % sk.K) 0 = 3)
      (hExcMatch : ∀ (kEar : Fin D.B) (hEar : isSingleEar D kEar),
        oooBoundaryEdges D = {boundaryPrev D kEar, kEar} →
        let sk := cert.skels.getD skIdx default
        let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift mirror
        let w := excisedEarWord (canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
        let stepEdgeCounts := (List.range sk.K).map fun t =>
          stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % sk.K) 0)
        let e1Tr := buildE1StepTrace true (mkItem301Filter cert sk).psiMode (cert.B - 1)
          (excisedCutPos w tCut rCut) stepEdgeCounts
        Σ (tr : E1MoveTrace sk.K cert.e1Flag cert.psiMode w e1Tr),
          Skel301ExcisedMatch D hT ha0 sk cert.modeId cert.psiMode cert.e1Flag hK skShift mirror
            kEar hEar.1 w e1Tr tr)

/-- **Master Dispatch-Ready `CyclicDP` (`k301`) Bundle Closure (Zero Manual Role Ledgers)**:
closes all three modes (`.cleanOrd`, `.singleCap`, `.excisedEar`) directly from
`CyclicDP/Part00..03`, `VoronoiK2OnlineUbSound`, and the table-free `CyclicDPAutoMode`. -/
theorem cyclicDP_bundle_final_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {payloads : Array Payload}
    (hShard : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true)
    (idx : Nat) (hIdx : idx < payloads.size) {p : Payload} (heq : payloads[idx] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (mode : CyclicDPAutoMode D hT ha0 cert skIdx) :
    False := by
  have hNative : checkNativePayload p = true := extract_cyclicDP_bundle hShard idx hIdx heq
  obtain ⟨data', cert', hDec', hCert', hValid, hRawEx⟩ :=
    native_checkK301FullFromPayload_raw_sound_ex hSound hNative
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  obtain ⟨i, _, _, ⟨rw⟩⟩ := hRawEx hSkLt
  set sk := cert.skels.getD skIdx default
  set mt := cert.mothers.getD cert.items[i].mid default
  set it := cert.items[i]
  set res := buildItem301RawGraph cert sk rw.raw.tb
  set rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 rw.raw.faceBounds rw.raw.bndBounds
  have hChkRaw : checkFixedSkeletonDP rawCert = true := rw.raw.hCheckRaw hWfSk
  have hSchema : checkDPSchemaMode rawCert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChkRaw).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ rawCert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : rawCert.filter.K = rawCert.K := hSchema.1.1.1.1.1.1.2
  have hRawK : rawCert.K = sk.K := rfl
  have hRawFilt : rawCert.filter = mkItem301Filter cert sk := rfl
  cases mode with
  | cleanOrd he1 hq0 hE1Zero hC2Zero hB hK skShift mirror hHShell hEarTips
      hGmc hGmt hGBounds hNoOrd00 match301 =>
    have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
    let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift mirror
    have hFilt := wordMatchesDPFilter_k301_cleanOrd D hT ha0 hClean hValid
      hE1Zero hC2Zero hB hK skShift mirror hHShell
      (checkSkel301EarTips_sound hEarTips) hGmc hGmt hGBounds hNoOrd00
    have hE1False : rawCert.filter.e1Flag = false := by
      simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hE1Zero]
    let w := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover D hT
      (canonicalCoreCover D hT ha0) hClean rawCert hFilterK (hK.trans hRawK.symm) hK3 hE1False
      dpSh mirror k301LocalCode (selectRawTermSpec rawCert)
      (rw.raw.hCoreComplete hE1Zero hWfSk) (by rw [hRawFilt]; exact hFilt)
    have hTel := cyclicDP_telescoping_auto_cleanOrd D hT ha0 hClean hValid hE1Zero hC2Zero hWfSk
      hK rw hFilt match301
    refine fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
    have hj0 : j = 0 := by have hk1 : rawCert.kTables = 1 := rfl; omega
    subst hj0; exact hTel
  | singleCap he1 hq0 hC2Ne hNoEars hB hKFull shift mirror capIdx diag hCapLt hDiag
      hCoreLe hTipALe hTipBLe match301 =>
    have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
    let fullWord := canonicalDihedralWord D hT ha0 hKFull shift mirror
    have hFilt := wordMatchesDPFilter_k301_singleCap D hT ha0 hClean hValid
      hC2Ne hNoEars hB hKFull shift mirror capIdx hCapLt hCoreLe hTipALe hTipBLe
    obtain ⟨termSpec, hComp, hTel⟩ := cyclicDP_telescoping_auto_singleCap D hT ha0 hClean
      hValid hC2Ne hNoEars hWfSk hKFull hCapLt hDiag hCoreLe hTipALe hTipBLe rw hFilt match301
    have hE1Zero : cert.e1Flag = 0 := (hValid.hC2Compat hC2Ne).2.1
    have hE1False : rawCert.filter.e1Flag = false := by
      simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hE1Zero]
    have hC2True : rawCert.filter.c2Flag = true := by
      simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, bne_iff_ne.mpr hC2Ne]
    have hGLo0 : rawCert.filter.gLo = 0 := by
      rcases hValid.hMode with hm | hm <;>
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hm]
    let w := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover_c2 D rawCert hFilterK hK3
      hE1False hC2True shift mirror fullWord
      (canonicalDihedralWord_length D hT ha0 hKFull shift mirror)
      (canonicalCapWord_sum_pos D hT ha0 hClean hKFull shift mirror)
      capIdx hCapLt
      ⟨by rw [hGLo0]; exact Nat.zero_le _, hTipALe⟩
      ⟨by rw [hGLo0]; exact Nat.zero_le _, hTipBLe⟩
      k301LocalCode termSpec hComp (by rw [hRawFilt]; exact hFilt)
    refine fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
    have hj0 : j = 0 := by have hk1 : rawCert.kTables = 1 := rfl; omega
    subst hj0; exact hTel
  | excisedEar he1 hq0 hE1Ne hB hK skShift mirror tCut htCut rCut hrCut
      hCoreLe hTipBounds hGBounds hNoOrd00 hExcMatch =>
    obtain ⟨kEar, hEar, hOOO⟩ := singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0
    let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift mirror
    let word := excisedEarWord (canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
    have hWLen : word.length = sk.K :=
      (excisedEarWord_length _ _).trans (canonicalDihedralWord_length D hT ha0 hK dpSh mirror)
    have hWSum : word.sum = cert.B - 1 := by
      rw [← hB]; exact excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK dpSh mirror htCut
    have h7 := seven_le_boundary D
    have hB03 : 3 ≤ cert.B - 1 := by omega
    have hCutLt : excisedCutPos word tCut rCut < cert.B - 1 := by
      rw [← hWSum]; exact excisedCutPos_lt_sum (by rw [hWLen]; exact htCut) hrCut
    have hFilt := wordMatchesDPFilter_k301_excisedEar hValid hE1Ne
      hWLen hWSum hCoreLe hTipBounds hGBounds hNoOrd00
    obtain ⟨tr, match301⟩ := hExcMatch kEar hEar hOOO
    let stepEdgeCounts := (List.range sk.K).map fun t =>
      stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % sk.K) 0)
    let e1Tr := buildE1StepTrace true (mkItem301Filter cert sk).psiMode (cert.B - 1)
      (excisedCutPos word tCut rCut) stepEdgeCounts
    obtain ⟨termSpec, hComp, hTel⟩ := cyclicDP_telescoping_auto_excisedEar D hT ha0
      hValid hE1Ne hWfSk hK hEar.1 hWLen (by omega)
      ⟨cert.B - 1, excisedCutPos word tCut rCut, stepEdgeCounts, rfl⟩
      tr rw hFilt match301
    have hE1True : rawCert.filter.e1Flag = true := by
      simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, bne_iff_ne.mpr hE1Ne]
    have hSecLen : stepEdgeCounts.length = rawCert.K := by simp [stepEdgeCounts, hRawK]
    have hSecSum : stepEdgeCounts.sum = cert.B - 1 := by
      dsimp only [stepEdgeCounts]
      rw [← hWLen]
      exact (stepBndEdgeCounts_sum_eq_word_sum word (by omega)).trans hWSum
    have hStepCnt : ∀ t < rawCert.K, stepEdgeCounts.getD t 0 =
        stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % rawCert.K) 0) := by
      intro t ht; simp [stepEdgeCounts, List.getD, hRawK ▸ ht, hRawK]
    let w := k301_cycle_witness_of_online_complete_e1 D rawCert hFilterK hK3
      hE1True dpSh mirror word hWLen (by omega) (cert.B - 1) (excisedCutPos word tCut rCut)
      hB03 hCutLt stepEdgeCounts hSecLen hSecSum hStepCnt k301LocalCode termSpec hComp
      (by rw [hRawFilt]; exact hFilt)
    refine fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
    have hj0 : j = 0 := by have hk1 : rawCert.kTables = 1 := rfl; omega
    subst hj0; exact hTel

/-! ## Section 3: Direct Gauge-Shifted Memoized Online-`VoronoiK2` Sum Verifier for `PhysLeaf` -/

/-- Pure `K2Map` memoization cache for gauge-shifted online `VoronoiK2` face and boundary
upper bounds (zero reliance on precomputed `cert.faceBounds` / `cert.bndBounds`). -/
structure PhysLeafK2Memo where
  faceMap : K2Map FaceKey Int
  bndMap : K2Map BndKeyInt Int

/-- Fresh empty `PhysLeafK2Memo` with initial bucket capacities `(faceCap, bndCap)`. -/
def PhysLeafK2Memo.empty (faceCap : Nat := 1024) (bndCap : Nat := 512) : PhysLeafK2Memo :=
  ⟨K2Map.empty faceCap, K2Map.empty bndCap⟩

/-- Semantic soundness invariant for every cached entry in `PhysLeafK2Memo`. -/
def PhysLeafK2MemoSound (memo : PhysLeafK2Memo) : Prop :=
  K2MapEntrySound (fun fk v => K2FaceCert (faceSpecOfKey fk) v) memo.faceMap.buckets ∧
  K2MapEntrySound (fun bk v => K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 bk) v)
    memo.bndMap.buckets

theorem physLeafK2Memo_empty_sound (faceCap bndCap : Nat) :
    PhysLeafK2MemoSound (PhysLeafK2Memo.empty faceCap bndCap) :=
  ⟨k2Map_empty_entrySound _ faceCap, k2Map_empty_entrySound _ bndCap⟩

/-- Canonical gauge-shifted `FaceKey` and shift amount `sh = min(p0, p1, p2)` for face `fc`
of `tri` under price vector `pvec` and denominator `den`. -/
def physFaceKeyOf (den : Int) (tri : PhysWordTri) (pvec : Array Int)
    (fc : Array (Nat × Nat × Int)) : FaceKey × Int :=
  let (a, e0, s0) := fc.getD 0 (0, 0, 0)
  let (b, e1, s1) := fc.getD 1 (0, 0, 0)
  let (c, e2, s2) := fc.getD 2 (0, 0, 0)
  let p0 := pvec.getD (1 + a) 0
  let p1 := pvec.getD (1 + b) 0
  let p2 := pvec.getD (1 + c) 0
  let l0 := s0 * pvec.getD (1 + tri.nVerts + e0) 0
  let l1 := s1 * pvec.getD (1 + tri.nVerts + e1) 0
  let l2 := s2 * pvec.getD (1 + tri.nVerts + e2) 0
  let m0 := s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0
  let m1 := s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0
  let m2 := s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0
  let sh := min p0 (min p1 p2)
  let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
    sortFace3 (p0 - sh, l0, m0) (p1 - sh, l1, m1) (p2 - sh, l2, m2)
  (⟨den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩, sh)

/-- Canonical gauge-shifted `BndKeyInt` and shift amount `sh = min(pi, pj)` for boundary edge `j`
of `tri` under price vector `pvec` and denominator `den`. -/
def physBndKeyOf (den : Int) (tri : PhysWordTri) (pvec : Array Int) (j : Nat) :
    BndKeyInt × Int :=
  let nextJ := (j + 1) % tri.B
  let ei := (tri.bndEdges.getD j (0, 0, 0)).2.2
  let L := pvec.getD 0 0
  let pi := pvec.getD (1 + j) 0
  let pj := pvec.getD (1 + nextJ) 0
  let lx := pvec.getD (1 + tri.nVerts + ei) 0
  let le := pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0
  let p1i := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + j) 0
  let p1j := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + nextJ) 0
  let p2i := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + tri.B + j) 0
  let p2j := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + tri.B + nextJ) 0
  let sh := min pi pj
  (⟨den, L + sh, pi - sh, pj - sh, lx, le, p1i, p1j, p2i, p2j, 0, 0, false⟩, sh)

/-- Memoized online `VoronoiK2` face upper-bound evaluator. -/
def evalPhysFaceMemo (tolFace : Int) (fk : FaceKey) (memo : PhysLeafK2Memo) :
    Option (Int × PhysLeafK2Memo) :=
  match memo.faceMap.find? fk with
  | some v => some (v, memo)
  | none =>
    match NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec (faceSpecOfKey fk)) tolFace with
    | some (v, _) => some (v, { memo with faceMap := memo.faceMap.insert fk v })
    | none => none

/-- Memoized online `VoronoiK2` boundary upper-bound evaluator at `N = 30` scale. -/
def evalPhysBndMemo (tolBnd : Int) (bk : BndKeyInt) (memo : PhysLeafK2Memo) :
    Option (Int × PhysLeafK2Memo) :=
  match memo.bndMap.find? bk with
  | some v => some (v, memo)
  | none =>
    match NativeKernel.VoronoiK2.evalBoundaryUpperOnline
      (toNKBoundarySpec (bndSpecOfIntKey 218039432 1000000000 bk)) tolBnd with
    | some (v, _) => some (v, { memo with bndMap := memo.bndMap.insert bk v })
    | none => none

private theorem evalPhysFaceMemo_sound (hSound : VoronoiK2OnlineUbSound)
    {tolFace : Int} {fk : FaceKey} {memo memo' : PhysLeafK2Memo} {v : Int}
    (hm : PhysLeafK2MemoSound memo)
    (hEval : evalPhysFaceMemo tolFace fk memo = some (v, memo')) :
    K2FaceCert (faceSpecOfKey fk) v ∧ PhysLeafK2MemoSound memo' := by
  unfold evalPhysFaceMemo at hEval
  cases hf : memo.faceMap.find? fk with
  | some v0 =>
    rw [hf] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.1 hf, hm⟩
  | none =>
    rw [hf] at hEval
    cases hEv : NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec (faceSpecOfKey fk)) tolFace with
    | none => rw [hEv] at hEval; cases hEval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [hEv] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hCert : K2FaceCert (faceSpecOfKey fk) v0 :=
        ⟨Or.inl rfl, fun hdom => hSound.face_sound (toNKFaceSpec (faceSpecOfKey fk)) tolFace v0 fb hEv hdom⟩
      exact ⟨hCert, ⟨k2Map_insert_entrySound hm.1 hCert, hm.2⟩⟩

private theorem evalPhysBndMemo_sound (hSound : VoronoiK2OnlineUbSound)
    {tolBnd : Int} {bk : BndKeyInt} {memo memo' : PhysLeafK2Memo} {v : Int}
    (hm : PhysLeafK2MemoSound memo)
    (hEval : evalPhysBndMemo tolBnd bk memo = some (v, memo')) :
    K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 bk) v ∧ PhysLeafK2MemoSound memo' := by
  unfold evalPhysBndMemo at hEval
  cases hf : memo.bndMap.find? bk with
  | some v0 =>
    rw [hf] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.2 hf, hm⟩
  | none =>
    rw [hf] at hEval
    set sp := bndSpecOfIntKey 218039432 1000000000 bk
    cases hEv : NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec sp) tolBnd with
    | none => rw [hEv] at hEval; cases hEval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [hEv] at hEval; simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hQ : DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.AtScaleU30 sp := by
        unfold DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.AtScaleU30 sp bndSpecOfIntKey
        simpa using DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac.symm
      have hCert : K2BoundaryCert sp v0 :=
        ⟨hQ, fun hdom => hSound.bnd_sound (toNKBoundarySpec sp) tolBnd v0 fb hQ hEv hdom⟩
      exact ⟨hCert, ⟨hm.1, k2Map_insert_entrySound hm.2 hCert⟩⟩

/-- Accumulate `(fSum, fShift, memo')` across a list of face indices via `evalPhysFaceMemo`. -/
def evalPhysFacesSumAux (den : Int) (tri : PhysWordTri) (pvec : Array Int) (tolFace : Int) :
    List Nat → Int → Int → PhysLeafK2Memo → Option (Int × Int × PhysLeafK2Memo)
  | [], fSum, fShift, memo => some (fSum, fShift, memo)
  | fi :: rest, fSum, fShift, memo =>
    let (fk, sh) := physFaceKeyOf den tri pvec (tri.faces.getD fi #[])
    match evalPhysFaceMemo tolFace fk memo with
    | some (v, memo1) => evalPhysFacesSumAux den tri pvec tolFace rest (fSum + v) (fShift + sh) memo1
    | none => none

/-- Accumulate `(bSum, bShift, memo')` across a list of boundary indices via `evalPhysBndMemo`. -/
def evalPhysBndsSumAux (den : Int) (tri : PhysWordTri) (pvec : Array Int) (tolBnd : Int) :
    List Nat → Int → Int → PhysLeafK2Memo → Option (Int × Int × PhysLeafK2Memo)
  | [], bSum, bShift, memo => some (bSum, bShift, memo)
  | j :: rest, bSum, bShift, memo =>
    let (bk, sh) := physBndKeyOf den tri pvec j
    match evalPhysBndMemo tolBnd bk memo with
    | some (v, memo1) => evalPhysBndsSumAux den tri pvec tolBnd rest (bSum + v) (bShift + sh) memo1
    | none => none

private theorem evalPhysFacesSumAux_sound_nodup (hSound : VoronoiK2OnlineUbSound)
    {den : Int} {tri : PhysWordTri} {pvec : Array Int} {tolFace : Int} :
    ∀ (L : List Nat), L.Nodup →
      ∀ (fSum0 fShift0 : Int) (memo0 : PhysLeafK2Memo)
      {fSum fShift : Int} {memo' : PhysLeafK2Memo},
      PhysLeafK2MemoSound memo0 →
      evalPhysFacesSumAux den tri pvec tolFace L fSum0 fShift0 memo0 = some (fSum, fShift, memo') →
      PhysLeafK2MemoSound memo' ∧
      fShift = fShift0 + (L.map fun fi => (physFaceKeyOf den tri pvec (tri.faces.getD fi #[])).2).sum ∧
      ∃ (vals : Nat → Int),
        fSum = fSum0 + (L.map vals).sum ∧
        ∀ fi ∈ L, K2FaceCert (faceSpecOfKey (physFaceKeyOf den tri pvec (tri.faces.getD fi #[])).1) (vals fi) := by
  intro L hnd
  induction L with
  | nil =>
    intro fSum0 fShift0 memo0 fSum fShift memo' hm h
    simp only [evalPhysFacesSumAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hm, by simp, fun _ => 0, by simp, fun _ hx => by cases hx⟩
  | cons fi rest ih =>
    rw [List.nodup_cons] at hnd
    intro fSum0 fShift0 memo0 fSum fShift memo' hm h
    simp only [evalPhysFacesSumAux] at h
    cases hEv : evalPhysFaceMemo tolFace (physFaceKeyOf den tri pvec (tri.faces.getD fi #[])).1 memo0 with
    | none => rw [hEv] at h; cases h
    | some p =>
      rcases p with ⟨v0, memo1⟩
      rw [hEv] at h
      obtain ⟨hCert0, hm1⟩ := evalPhysFaceMemo_sound hSound hm hEv
      obtain ⟨hm', hSh, vals, hSum, hCerts⟩ := ih hnd.2 _ _ memo1 hm1 h
      refine ⟨hm', by simp only [List.map_cons, List.sum_cons]; rw [hSh]; ring,
        fun x => if x = fi then v0 else vals x, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have hEq : rest.map (fun x => if x = fi then v0 else vals x) = rest.map vals :=
          List.map_congr_left fun x hx => by
            have hne : x ≠ fi := fun hEq => hnd.1 (hEq ▸ hx)
            simp only [hne, ↓reduceIte]
        rw [hEq, hSum]; ring
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · simp only [↓reduceIte]; exact hCert0
        · have hne : x ≠ fi := fun hEq => hnd.1 (hEq ▸ hmem)
          simp only [hne, ↓reduceIte]; exact hCerts x hmem

private theorem evalPhysBndsSumAux_sound_nodup (hSound : VoronoiK2OnlineUbSound)
    {den : Int} {tri : PhysWordTri} {pvec : Array Int} {tolBnd : Int} :
    ∀ (L : List Nat), L.Nodup →
      ∀ (bSum0 bShift0 : Int) (memo0 : PhysLeafK2Memo)
      {bSum bShift : Int} {memo' : PhysLeafK2Memo},
      PhysLeafK2MemoSound memo0 →
      evalPhysBndsSumAux den tri pvec tolBnd L bSum0 bShift0 memo0 = some (bSum, bShift, memo') →
      PhysLeafK2MemoSound memo' ∧
      bShift = bShift0 + (L.map fun j => (physBndKeyOf den tri pvec j).2).sum ∧
      ∃ (vals : Nat → Int),
        bSum = bSum0 + (L.map vals).sum ∧
        ∀ j ∈ L, K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (physBndKeyOf den tri pvec j).1) (vals j) := by
  intro L hnd
  induction L with
  | nil =>
    intro bSum0 bShift0 memo0 bSum bShift memo' hm h
    simp only [evalPhysBndsSumAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hm, by simp, fun _ => 0, by simp, fun _ hx => by cases hx⟩
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    intro bSum0 bShift0 memo0 bSum bShift memo' hm h
    simp only [evalPhysBndsSumAux] at h
    cases hEv : evalPhysBndMemo tolBnd (physBndKeyOf den tri pvec j).1 memo0 with
    | none => rw [hEv] at h; cases h
    | some p =>
      rcases p with ⟨v0, memo1⟩
      rw [hEv] at h
      obtain ⟨hCert0, hm1⟩ := evalPhysBndMemo_sound hSound hm hEv
      obtain ⟨hm', hSh, vals, hSum, hCerts⟩ := ih hnd.2 _ _ memo1 hm1 h
      refine ⟨hm', by simp only [List.map_cons, List.sum_cons]; rw [hSh]; ring,
        fun x => if x = j then v0 else vals x, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have hEq : rest.map (fun x => if x = j then v0 else vals x) = rest.map vals :=
          List.map_congr_left fun x hx => by
            have hne : x ≠ j := fun hEq => hnd.1 (hEq ▸ hx)
            simp only [hne, ↓reduceIte]
        rw [hEq, hSum]; ring
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · simp only [↓reduceIte]; exact hCert0
        · have hne : x ≠ j := fun hEq => hnd.1 (hEq ▸ hmem)
          simp only [hne, ↓reduceIte]; exact hCerts x hmem

/-- Check one direct physical-price word via memoized gauge-shifted online `VoronoiK2` summation
(no reliance on `cert.faceBounds`, `cert.bndBounds`, `tri.faceBoundIdxs`, or `tri.bndBoundIdxs`). -/
def checkPhysWordOnlineSum (cert : PhysLeafCert) (tri : PhysWordTri) (pvec : Array Int)
    (tolFace tolBnd : Int) (memo : PhysLeafK2Memo) : Option PhysLeafK2Memo :=
  let N := cert.nTarget
  let Bt := cert.B
  let E := 3 * N - Bt - 3
  let expectedLen := 7 * N - 5
  if !(tri.nVerts == N && tri.B == Bt && tri.nEdges == E &&
       tri.word.length == cert.K && tri.word.sum == Bt &&
       tri.faces.size == 2 * N - Bt - 2 && tri.bndEdges.size == Bt &&
       pvec.size == expectedLen && checkPhysSlotCap N pvec.size) then none
  else
    let lInt := pvec.getD 0 0
    let intPSum := ((List.range (N - Bt)).map fun k => pvec.getD (1 + Bt + k) 0).sum
    let lx := (List.range E).toArray.map fun ei => pvec.getD (1 + N + ei) 0
    let le := (List.range E).toArray.map fun ei => pvec.getD (1 + N + E + ei) 0
    if !checkPhysEdgeBalance tri lx le then none
    else
      match evalPhysFacesSumAux cert.den tri pvec tolFace (List.range tri.faces.size) 0 0 memo with
      | none => none
      | some (fSum, fShift, memo1) =>
        match evalPhysBndsSumAux cert.den tri pvec tolBnd (List.range tri.B) 0 0 memo1 with
        | none => none
        | some (bSum, bShift, memo2) =>
          if upperPiRat (-2 * (lInt + intPSum) + fShift - bShift) cert.den + fSum + bSum < 0
          then some memo2
          else none

/-- Thread a shared `PhysLeafK2Memo` across all words of `cert`. -/
def checkPhysLeafOnlineSumWithMemo (cert : PhysLeafCert) (tolFace tolBnd : Int)
    (memo0 : PhysLeafK2Memo) : Option PhysLeafK2Memo :=
  if !(0 < cert.den && 3 ≤ cert.B && 3 ≤ cert.K && 2 ≤ cert.d &&
       cert.B + cert.K + cert.d == cert.nTarget &&
       noDupWordPairsAux [] cert.words.toList) then none
  else
    match decodePhysVecs cert with
    | none => none
    | some pvecs =>
      if pvecs.size != cert.words.size then none
      else
        (List.range cert.words.size).foldl (fun acc wi =>
          match acc with
          | none => none
          | some m =>
            checkPhysWordOnlineSum cert
              (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
              (pvecs.getD wi #[]) tolFace tolBnd m) (some memo0)

/-- Pure-`Bool` gauge-shifted memoized online-`VoronoiK2` verifier for a `PhysLeafCert`
(eliminating `cert.faceBounds` and `cert.bndBounds` completely!). -/
def checkPhysLeafOnlineSum (cert : PhysLeafCert) (tolFace tolBnd : Int) : Bool :=
  (checkPhysLeafOnlineSumWithMemo cert tolFace tolBnd (PhysLeafK2Memo.empty 1024 512)).isSome

/-- Pure-`Bool` gauge-shifted memoized online-`VoronoiK2` verifier on a `CompactStream.Payload`. -/
def checkPhysLeafOnlineSumPayload (p : Payload) (tolFace tolBnd : Int) : Bool :=
  match decodePhysLeafBundleFromPayload p with
  | some cert => checkPhysLeafOnlineSum cert tolFace tolBnd
  | none => false

private theorem foldl_option_memo_extract {α : Type*} (f : PhysLeafK2Memo → α → Option PhysLeafK2Memo) :
    ∀ (L : List α) (m0 mFin : PhysLeafK2Memo),
      L.foldl (fun acc x => match acc with | none => none | some m => f m x) (some m0) = some mFin →
      ∀ x ∈ L, ∃ m1 m2, f m1 x = some m2 ∧
        (∀ P : PhysLeafK2Memo → Prop, (∀ m a m', P m → f m a = some m' → P m') → P m0 → P m1) := by
  intro L
  induction L with
  | nil => intro _ _ _ x hx; cases hx
  | cons a rest ih =>
    intro m0 mFin h x hx
    simp only [List.foldl_cons] at h
    cases ha : f m0 a with
    | none =>
      rw [ha] at h
      have hNone : ∀ (M : List α),
          M.foldl (fun acc y => match acc with | none => none | some m => f m y) none = none := fun M => by
        induction M with | nil => rfl | cons _ rs ihr => simp [List.foldl_cons, ihr]
      rw [hNone] at h; cases h
    | some m1 =>
      rw [ha] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨m0, m1, ha, fun _ _ hp => hp⟩
      · obtain ⟨ma, mb, hfab, hP⟩ := ih m1 mFin h x hmem
        exact ⟨ma, mb, hfab, fun P hStep hp0 => hP P hStep (hStep m0 a m1 hp0 ha)⟩

private theorem triple_distinct_of_face_eq_pt {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {df : D.Face} {v0 v1 v2 : Fin D.m}
    (hEq : df.val = {v0, v1, v2}) : v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 := by
  have ht := positiveTriangle_valid D.normalizedCover df
  have hcard : df.val.card = 3 := by
    rw [← positiveTriangle_vertices df]
    dsimp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have hab := ht.1.1; have hbc := ht.2.1.1; have hca := ht.2.2.1
    simp [Finset.card_insert_of_notMem, hab, hbc, hca.symm]
  rw [hEq] at hcard
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h
    have : ({v0, v0, v2} : Finset (Fin D.m)).card ≤ 2 := by
      rw [Finset.insert_idem]; exact (Finset.card_insert_le v0 {v2}).trans (by simp)
    omega
  · intro h; subst h
    have hset : ({v0, v1, v1} : Finset (Fin D.m)) = {v0, v1} := by ext x; simp
    have : ({v0, v1, v1} : Finset (Fin D.m)).card ≤ 2 := by
      rw [hset]; exact (Finset.card_insert_le v0 {v1}).trans (by simp)
    omega
  · intro h; subst h
    have hset : ({v0, v1, v0} : Finset (Fin D.m)) = {v0, v1} := by ext x; simp; tauto
    have : ({v0, v1, v0} : Finset (Fin D.m)).card ≤ 2 := by
      rw [hset]; exact (Finset.card_insert_le v0 {v1}).trans (by simp)
    omega

private def localFaceFluxPt {m : ℕ} (v0 v1 v2 : Fin m) (u12 u20 u01 : ℝ)
    (e : Fin m × Fin m) : ℝ :=
  if e = (v1, v2) then u12
  else if e = (v2, v1) then -u12
  else if e = (v2, v0) then u20
  else if e = (v0, v2) then -u20
  else if e = (v0, v1) then u01
  else if e = (v1, v0) then -u01
  else 0

private theorem localFaceFluxPt_antisymm {m : ℕ} {v0 v1 v2 : Fin m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (u12 u20 u01 : ℝ) (e : Fin m × Fin m) :
    localFaceFluxPt v0 v1 v2 u12 u20 u01 e.swap = -localFaceFluxPt v0 v1 v2 u12 u20 u01 e := by
  rcases e with ⟨x, y⟩; unfold localFaceFluxPt; dsimp only [Prod.swap]
  by_cases h1 : (y, x) = (v1, v2)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [h12, h12.symm]
  · by_cases h2 : (y, x) = (v2, v1)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [h12, h12.symm]
    · by_cases h3 : (y, x) = (v2, v0)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; simp [h01, h02, h12.symm, h02.symm]
      · by_cases h4 : (y, x) = (v0, v2)
        · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; simp [h01, h02, h12.symm, h02.symm]
        · by_cases h5 : (y, x) = (v0, v1)
          · rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩; simp [h01, h12, h01.symm, h02]
          · by_cases h6 : (y, x) = (v1, v0)
            · rcases Prod.mk.inj h6 with ⟨rfl, rfl⟩; simp [h01, h12, h01.symm, h02]
            · have h1' : (x, y) ≠ (v1, v2) := fun h => h2 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h2' : (x, y) ≠ (v2, v1) := fun h => h1 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h3' : (x, y) ≠ (v2, v0) := fun h => h4 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h4' : (x, y) ≠ (v0, v2) := fun h => h3 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h5' : (x, y) ≠ (v0, v1) := fun h => h6 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              have h6' : (x, y) ≠ (v1, v0) := fun h => h5 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
              simp [h1, h2, h3, h4, h5, h6, h1', h2', h3', h4', h5', h6']

private theorem physEdgeSqW_eq_of_pair_pt {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeSqW D edgeVerts ei =
      sqDist (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D u)
             (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D v) /
      (4 * upperRadius ^ 2) := by
  unfold physEdgeSqW; rcases h with h | h <;> rw [h]
  rw [DiskCovering.Geometry.Radial.sqDist_swap]

private theorem physEdgeLenW_eq_of_pair_pt {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (edgeVerts : Nat → Fin D.m × Fin D.m) {ei : Nat} {u v : Fin D.m}
    (h : edgeVerts ei = (u, v) ∨ edgeVerts ei = (v, u)) :
    physEdgeLenW D edgeVerts ei =
      length (vsub (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D v)
                   (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D u)) /
      (2 * upperRadius) := by
  unfold physEdgeLenW; rcases h with h | h <;> rw [h]
  rw [DiskCovering.Geometry.Basic.length_vsub_swap]

/-- **Gauge-Shifted `PhysLeaf` Face-Weight Bound** (zero reliance on `cert.faceBounds`!):
transfers `K2FaceCert` on the gauge-shifted `physFaceKeyOf` directly onto `physTriFaceWeight`
with exact additive term `(sh / den) * π`. -/
theorem physTriFaceWeight_le_of_shiftedFaceKey
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {den : Int} (hden : 0 < den) {tri : PhysWordTri} {rot : Nat}
    (hInc : DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.checkPhysTriEdgeIncidence tri = true)
    (vMap : Fin D.m ≃ Fin tri.nVerts) (fMap : D.Face ≃ Fin tri.faces.size)
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hFaceMatch : ∀ df : D.Face,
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
         edgeVerts e2 = (vMap.symm ⟨b, hb⟩, vMap.symm ⟨a, ha⟩)))
    (pvec : Array Int) (df : D.Face) {boundRaw : Int}
    (hCert :
      let fc := tri.faces.getD (fMap df).val #[]
      K2FaceCert (faceSpecOfKey (physFaceKeyOf den tri pvec fc).1) boundRaw) :
    let fc := tri.faces.getD (fMap df).val #[]
    physTriFaceWeight D den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val)
      (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) df ≤
      (boundRaw : ℝ) / (S : ℝ) +
        (((physFaceKeyOf den tri pvec fc).2 : Int) : ℝ) / (den : ℝ) * Real.pi := by
  let _ := rot
  intro fc
  have hfcMem : fc ∈ tri.faces.toList := by
    have hlt : (fMap df).val < tri.faces.size := (fMap df).isLt
    have hget : fc = tri.faces[(fMap df).val]'hlt := by dsimp only [fc]; simp [Array.getD, hlt]
    rw [hget]; exact Array.getElem_mem_toList hlt
  have hfcSz : fc.size = 3 := ((checkPhysTriEdgeIncidence_props hInc).2.2.2.2.2.1 fc hfcMem).1
  have hfcList : fc.toList = [fc.getD 0 (0, 0, 0), fc.getD 1 (0, 0, 0), fc.getD 2 (0, 0, 0)] := by
    apply List.ext_getElem (by simp [hfcSz])
    intro i hi1 hi2
    have hi3 : i < 3 := by simpa [hfcSz] using hi1
    have hget : fc.toList[i]'hi1 = fc.getD i (0, 0, 0) := by simp [Array.getD, show i < fc.size by omega]
    rw [hget]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
  rcases h0 : fc.getD 0 (0, 0, 0) with ⟨a, e0, s0⟩
  rcases h1 : fc.getD 1 (0, 0, 0) with ⟨b, e1, s1⟩
  rcases h2 : fc.getD 2 (0, 0, 0) with ⟨c, e2, s2⟩
  have hMatch0 :
      (match fc.getD 0 (0, 0, 0) with
       | (a', e0', _) =>
         match fc.getD 1 (0, 0, 0) with
         | (b', e1', _) =>
           match fc.getD 2 (0, 0, 0) with
           | (c', e2', _) =>
             ∃ (ha : a' < tri.nVerts) (hb : b' < tri.nVerts) (hc : c' < tri.nVerts),
               df.val = {vMap.symm ⟨a', ha⟩, vMap.symm ⟨b', hb⟩, vMap.symm ⟨c', hc⟩} ∧
               (edgeVerts e0' = (vMap.symm ⟨b', hb⟩, vMap.symm ⟨c', hc⟩) ∨
                edgeVerts e0' = (vMap.symm ⟨c', hc⟩, vMap.symm ⟨b', hb⟩)) ∧
               (edgeVerts e1' = (vMap.symm ⟨c', hc⟩, vMap.symm ⟨a', ha⟩) ∨
                edgeVerts e1' = (vMap.symm ⟨a', ha⟩, vMap.symm ⟨c', hc⟩)) ∧
               (edgeVerts e2' = (vMap.symm ⟨a', ha⟩, vMap.symm ⟨b', hb⟩) ∨
                edgeVerts e2' = (vMap.symm ⟨b', hb⟩, vMap.symm ⟨a', ha⟩))) := hFaceMatch df
  rw [h0, h1, h2] at hMatch0
  obtain ⟨ha, hb, hc, hdfVal, he0, he1, he2⟩ := hMatch0
  set v0 := vMap.symm ⟨a, ha⟩; set v1 := vMap.symm ⟨b, hb⟩; set v2 := vMap.symm ⟨c, hc⟩
  obtain ⟨h01, h12, h02⟩ := triple_distinct_of_face_eq_pt hdfVal
  have hv0Mem : v0 ∈ df.val := by rw [hdfVal]; simp
  have hv1Mem : v1 ∈ df.val := by rw [hdfVal]; simp
  have hv2Mem : v2 ∈ df.val := by rw [hdfVal]; simp
  have hv0Idx : (vMap v0).val = a := by simp [v0]
  have hv1Idx : (vMap v1).val = b := by simp [v1]
  have hv2Idx : (vMap v2).val = c := by simp [v2]
  let t := positiveTriangle df
  let p0I := pvec.getD (1 + a) 0; let p1I := pvec.getD (1 + b) 0; let p2I := pvec.getD (1 + c) 0
  let l0I := s0 * pvec.getD (1 + tri.nVerts + e0) 0
  let l1I := s1 * pvec.getD (1 + tri.nVerts + e1) 0
  let l2I := s2 * pvec.getD (1 + tri.nVerts + e2) 0
  let m0I := s0 * pvec.getD (1 + tri.nVerts + tri.nEdges + e0) 0
  let m1I := s1 * pvec.getD (1 + tri.nVerts + tri.nEdges + e1) 0
  let m2I := s2 * pvec.getD (1 + tri.nVerts + tri.nEdges + e2) 0
  let lx0 : ℝ := (l0I : ℝ) / (den : ℝ); let lx1 : ℝ := (l1I : ℝ) / (den : ℝ); let lx2 : ℝ := (l2I : ℝ) / (den : ℝ)
  let le0 : ℝ := (m0I : ℝ) / (den : ℝ); let le1 : ℝ := (m1I : ℝ) / (den : ℝ); let le2 : ℝ := (m2I : ℝ) / (den : ℝ)
  let W : GlobalDualWeights D :=
    { L := 0
      p := fun v => (pvec.getD (1 + (vMap v).val) 0 : ℝ) / (den : ℝ)
      lx := localFaceFluxPt v0 v1 v2
        (if (v1, v2) ∈ directedEdges t then lx0 else -lx0)
        (if (v2, v0) ∈ directedEdges t then lx1 else -lx1)
        (if (v0, v1) ∈ directedEdges t then lx2 else -lx2)
      lx_antisymm := localFaceFluxPt_antisymm h01 h12 h02 _ _ _
      le := localFaceFluxPt v0 v1 v2
        (if (v1, v2) ∈ directedEdges t then le0 else -le0)
        (if (v2, v0) ∈ directedEdges t then le1 else -le1)
        (if (v0, v1) ∈ directedEdges t then le2 else -le2)
      le_antisymm := localFaceFluxPt_antisymm h01 h12 h02 _ _ _
      phi1 := fun _ => 0, phi2 := fun _ => 0, wL := fun _ => 0, wR := fun _ => 0 }
  have hRat (z : Int) : ((mkRat z den.toNat : ℚ) : ℝ) = (z : ℝ) / (den : ℝ) :=
    mkRat_cast_real_pt hden
  let A : FaceVertexAlignment D W df (mkUnshiftedFaceSpec den p0I l0I m0I p1I l1I m1I p2I l2I m2I) :=
    { v0 := v0, v1 := v1, v2 := v2, h01 := h01, h12 := h12, h02 := h02
      hv0 := hv0Mem, hv1 := hv1Mem, hv2 := hv2Mem
      hp0 := by simp [mkUnshiftedFaceSpec, W, hv0Idx, p0I, hRat]
      hp1 := by simp [mkUnshiftedFaceSpec, W, hv1Idx, p1I, hRat]
      hp2 := by simp [mkUnshiftedFaceSpec, W, hv2Idx, p2I, hRat]
      hl0 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, localFaceFluxPt]
        by_cases hd : (v1, v2) ∈ directedEdges t <;> simp [t, hd, h12, h12.symm, lx0, l0I]
      hl1 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, localFaceFluxPt]
        by_cases hd : (v2, v0) ∈ directedEdges t <;> simp [t, hd, h01, h12.symm, h02, h02.symm, lx1, l1I]
      hl2 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, localFaceFluxPt]
        by_cases hd : (v0, v1) ∈ directedEdges t <;> simp [t, hd, h01, h01.symm, h12, h02, lx2, l2I]
      hm0 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, localFaceFluxPt]
        by_cases hd : (v1, v2) ∈ directedEdges t <;> simp [t, hd, h12, h12.symm, le0, m0I]
      hm1 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, localFaceFluxPt]
        by_cases hd : (v2, v0) ∈ directedEdges t <;> simp [t, hd, h01, h12.symm, h02, h02.symm, le1, m1I]
      hm2 := by
        simp only [mkUnshiftedFaceSpec, hRat, W, localFaceFluxPt]
        by_cases hd : (v0, v1) ∈ directedEdges t <;> simp [t, hd, h01, h01.symm, h12, h02, le2, m2I] }
  have hEqW :
      physTriFaceWeight D den tri pvec (fun v => (vMap v).val) (fun f => (fMap f).val)
        (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) df = dualFaceWeight W df := by
    unfold physTriFaceWeight dualFaceWeight
    dsimp only; congr 1
    change (fc.toList.map fun (_, ei, sgn) =>
        (((sgn * pvec.getD (1 + tri.nVerts + ei) 0 : Int) : ℝ) / (den : ℝ)) * physEdgeSqW D edgeVerts ei +
        (((sgn * pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0 : Int) : ℝ) / (den : ℝ)) * physEdgeLenW D edgeVerts ei).sum =
      ∑ e ∈ directedEdges t,
        (W.lx e * (sqDist (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D e.1)
                          (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
         W.le e * (length (vsub (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D e.2)
                                (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D e.1)) / (2 * upperRadius)))
    rw [hfcList, h0, h1, h2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [physEdgeSqW_eq_of_pair_pt D edgeVerts he0, physEdgeLenW_eq_of_pair_pt D edgeVerts he0,
        physEdgeSqW_eq_of_pair_pt D edgeVerts he1, physEdgeLenW_eq_of_pair_pt D edgeVerts he1,
        physEdgeSqW_eq_of_pair_pt D edgeVerts he2, physEdgeLenW_eq_of_pair_pt D edgeVerts he2]
    have ht := positiveTriangle_valid D.normalizedCover df
    have hab := ht.1.1; have hbc := ht.2.1.1; have hca := ht.2.2.1
    have hSumDir : ∀ g : Fin D.m × Fin D.m → ℝ,
        (∑ e ∈ directedEdges t, g e) = g (t.a, t.b) + g (t.b, t.c) + g (t.c, t.a) := fun g => by
      have h1' : (t.a, t.b) ∉ ({(t.b, t.c), (t.c, t.a)} : Finset (Fin D.m × Fin D.m)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hab h.1, fun h => hca h.1.symm⟩
      have h2' : (t.b, t.c) ∉ ({(t.c, t.a)} : Finset (Fin D.m × Fin D.m)) := by
        simp only [Finset.mem_singleton, Prod.mk.injEq]; exact fun h => hbc h.1
      unfold directedEdges
      rw [Finset.sum_insert h1', Finset.sum_insert h2', Finset.sum_singleton]; ring
    rw [hSumDir]
    have hmem (v : Fin D.m) (hv : v ∈ df.val) : v = t.a ∨ v = t.b ∨ v = t.c := by
      rw [← positiveTriangle_vertices df] at hv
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
    have hxEv := by
      have aux : ∀ (f0 f1 f2 : ℝ),
          localFaceFluxPt v0 v1 v2 f0 f1 f2 (v1, v2) = f0 ∧
          localFaceFluxPt v0 v1 v2 f0 f1 f2 (v2, v1) = -f0 ∧
          localFaceFluxPt v0 v1 v2 f0 f1 f2 (v2, v0) = f1 ∧
          localFaceFluxPt v0 v1 v2 f0 f1 f2 (v0, v2) = -f1 ∧
          localFaceFluxPt v0 v1 v2 f0 f1 f2 (v0, v1) = f2 ∧
          localFaceFluxPt v0 v1 v2 f0 f1 f2 (v1, v0) = -f2 := fun f0 f1 f2 => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [localFaceFluxPt, h01, h12, h02, h01.symm, h12.symm, h02.symm]
      exact aux
    have hx := hxEv (if (v1, v2) ∈ directedEdges t then lx0 else -lx0)
                    (if (v2, v0) ∈ directedEdges t then lx1 else -lx1)
                    (if (v0, v1) ∈ directedEdges t then lx2 else -lx2)
    have he := hxEv (if (v1, v2) ∈ directedEdges t then le0 else -le0)
                    (if (v2, v0) ∈ directedEdges t then le1 else -le1)
                    (if (v0, v1) ∈ directedEdges t then le2 else -le2)
    dsimp only [W]
    rcases hmem v0 hv0Mem with h0eq | h0eq | h0eq <;>
      rcases hmem v1 hv1Mem with h1eq | h1eq | h1eq <;>
      rcases hmem v2 hv2Mem with h2eq | h2eq | h2eq
    all_goals simp only [h0eq, h1eq, h2eq] at h01 h12 h02 hx he ⊢
    all_goals try exact absurd rfl h01
    all_goals try exact absurd rfl h12
    all_goals try exact absurd rfl h02
    · rw [hx.2.2.2.2.1, hx.1, hx.2.2.1, he.2.2.2.2.1, he.1, he.2.2.1]
      simp only [hab_in, hbc_in, hca_in, ↓reduceIte]
      dsimp only [lx0, lx1, lx2, le0, le1, le2, l0I, l1I, l2I, m0I, m1I, m2I]; ring
    · rw [hx.2.2.2.1, hx.2.1, hx.2.2.2.2.2, he.2.2.2.1, he.2.1, he.2.2.2.2.2]
      simp only [hba_not, hcb_not, hac_not, ↓reduceIte, neg_neg]
      conv_rhs =>
        rw [DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b),
            DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c),
            DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c)]
      dsimp only [lx0, lx1, lx2, le0, le1, le2, l0I, l1I, l2I, m0I, m1I, m2I]; ring
    · rw [hx.2.2.2.2.2, hx.2.2.2.1, hx.2.1, he.2.2.2.2.2, he.2.2.2.1, he.2.1]
      simp only [hba_not, hcb_not, hac_not, ↓reduceIte, neg_neg]
      conv_rhs =>
        rw [DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b),
            DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c),
            DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c)]
      dsimp only [lx0, lx1, lx2, le0, le1, le2, l0I, l1I, l2I, m0I, m1I, m2I]; ring
    · rw [hx.2.2.1, hx.2.2.2.2.1, hx.1, he.2.2.1, he.2.2.2.2.1, he.1]
      simp only [hab_in, hbc_in, hca_in, ↓reduceIte]
      dsimp only [lx0, lx1, lx2, le0, le1, le2, l0I, l1I, l2I, m0I, m1I, m2I]; ring
    · rw [hx.1, hx.2.2.1, hx.2.2.2.2.1, he.1, he.2.2.1, he.2.2.2.2.1]
      simp only [hab_in, hbc_in, hca_in, ↓reduceIte]
      dsimp only [lx0, lx1, lx2, le0, le1, le2, l0I, l1I, l2I, m0I, m1I, m2I]; ring
    · rw [hx.2.1, hx.2.2.2.2.2, hx.2.2.2.1, he.2.1, he.2.2.2.2.2, he.2.2.2.1]
      simp only [hba_not, hcb_not, hac_not, ↓reduceIte, neg_neg]
      conv_rhs =>
        rw [DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b),
            DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c),
            DiskCovering.Geometry.Radial.sqDist_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.b),
            DiskCovering.Geometry.Basic.length_vsub_swap (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.a) (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D t.c)]
      dsimp only [lx0, lx1, lx2, le0, le1, le2, l0I, l1I, l2I, m0I, m1I, m2I]; ring
  rw [hEqW]
  have hKeyEq : physFaceKeyOf den tri pvec fc =
      (let sh := min p0I (min p1I p2I)
       let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
         sortFace3 (p0I - sh, l0I, m0I) (p1I - sh, l1I, m1I) (p2I - sh, l2I, m2I)
       (⟨den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩, sh)) := by
    unfold physFaceKeyOf; rw [h0, h1, h2]
  dsimp only at hCert ⊢
  rw [hKeyEq] at hCert ⊢
  exact dualFaceWeight_le_of_shiftedFaceKey D hU W df hden A hCert

/-- **Gauge-Shifted `PhysLeaf` Boundary-Weight Bound** (zero reliance on `cert.bndBounds`!):
transfers `K2BoundaryCert` on the gauge-shifted `physBndKeyOf` directly onto
`physTriBndWeightShifted` with exact additive term `(-sh / den) * π`. -/
theorem physTriBndWeightShifted_le_of_shiftedBndKey
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {den : Int} (hden : 0 < den) {tri : PhysWordTri} {rot : Nat}
    (edgeVerts : Nat → Fin D.m × Fin D.m)
    (hTriB : tri.B = D.B) (pvec : Array Int) (j : Fin D.B) {boundRaw : Int}
    (hEdge :
      let k := ownerStep D rot j
      edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
        (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∨
      edgeVerts (tri.bndEdges.getD j.val (0, 0, 0)).2.2 =
        (D.boundary.owner (D.boundary.next k), D.boundary.owner k))
    (hCert : K2BoundaryCert
      (bndSpecOfIntKey 218039432 1000000000 (physBndKeyOf den tri pvec j.val).1) boundRaw) :
    physTriBndWeightShifted D den tri pvec rot
      (physEdgeSqW D edgeVerts) (physEdgeLenW D edgeVerts) j ≤
      (boundRaw : ℝ) / (S : ℝ) +
        (((-(physBndKeyOf den tri pvec j.val).2 : Int) : ℝ) / (den : ℝ)) * Real.pi := by
  have hNextEq : (j.val + 1) % tri.B = (D.boundary.next j).val := by rw [hTriB]; rfl
  set nextJ := (j.val + 1) % tri.B
  set ei := (tri.bndEdges.getD j.val (0, 0, 0)).2.2
  set L := pvec.getD 0 0
  set pi := pvec.getD (1 + j.val) 0
  set pj := pvec.getD (1 + nextJ) 0
  set lx := pvec.getD (1 + tri.nVerts + ei) 0
  set le := pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0
  set p1i := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + j.val) 0
  set p1j := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + nextJ) 0
  set p2i := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + tri.B + j.val) 0
  set p2j := pvec.getD (1 + tri.nVerts + 2 * tri.nEdges + tri.B + nextJ) 0
  set sh := min pi pj
  set sp := mkUnshiftedBndSpec 218039432 1000000000 den L pi pj lx le p1i p1j p2i p2j 0 0 false
  have hRat (z : Int) : ((mkRat z den.toNat : ℚ) : ℝ) = (z : ℝ) / (den : ℝ) :=
    mkRat_cast_real_pt hden
  have hEq := physTriBndWeightShifted_eq_boundaryEdgeWeight D den tri pvec rot edgeVerts j sp hTriB hEdge
    (by simp [sp, mkUnshiftedBndSpec, hRat, L])
    (by simp [sp, mkUnshiftedBndSpec, hRat, pi])
    (by simp [sp, mkUnshiftedBndSpec, hRat, pj, nextJ, hNextEq])
    (by simp [sp, mkUnshiftedBndSpec, hRat, lx, ei])
    (by simp [sp, mkUnshiftedBndSpec, hRat, le, ei])
    (by simp [sp, mkUnshiftedBndSpec, hRat, p1i])
    (by simp [sp, mkUnshiftedBndSpec, hRat, p1j, nextJ, hNextEq])
    (by simp [sp, mkUnshiftedBndSpec, hRat, p2i, hTriB])
    (by simp [sp, mkUnshiftedBndSpec, hRat, p2j, nextJ, hNextEq, hTriB])
    (by simp [sp, mkUnshiftedBndSpec, Rat.mkRat_eq_div])
    (by simp [sp, mkUnshiftedBndSpec, Rat.mkRat_eq_div])
  have hQ : DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.AtScaleU30 sp := by
    unfold DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.AtScaleU30 sp mkUnshiftedBndSpec
    simpa using DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.Q0_eq_u30_frac.symm
  have hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ) := by
    dsimp only [sp, mkUnshiftedBndSpec]
    have h4 : (mkRat 4 1 : ℚ) = 4 := by rw [Rat.mkRat_eq_div]; norm_num
    rw [h4]; norm_num
  have hdom := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ordinary_boundary_domain
    D hU hQ hlmax (ownerStep D rot j)).1
  have hcr := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hU).2.1
    (ownerStep D rot j)
  have hsqPos : 0 < sqDist
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerStep D rot j)))
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D rot j)))) := by
    by_contra! h0
    have hz : sqDist
        (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerStep D rot j)))
        (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D rot j)))) = 0 :=
      le_antisymm h0 (by dsimp [sqDist]; positivity)
    have hpq : DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerStep D rot j)) =
        DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D rot j))) := by
      apply Prod.ext <;> dsimp [sqDist] at hz <;> nlinarith
    have hcr0 : DiskCovering.Geometry.Basic.cross
        (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerStep D rot j)))
        (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (D.boundary.next (ownerStep D rot j)))) = 0 := by
      rw [hpq]; dsimp [DiskCovering.Geometry.Basic.cross]; ring
    linarith
  rw [hEq]
  unfold DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.boundaryEdgeWeight
  rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.physicalBoundaryWeight_eq_boundaryObj hQ
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU (ownerStep D rot j))
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU (D.boundary.next (ownerStep D rot j)))
    hcr.le hsqPos]
  exact DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.bndKey_unshifted_le hden hCert hdom

/-- **Master Gauge-Shifted Online-`VoronoiK2` `PhysLeaf` Exclusion Directly from Raw `D`**:
proves `False` from `VoronoiK2OnlineUbSound` + `checkPhysLeafOnlineSum cert tolFace tolBnd = true`
+ `PhysLeafWordComplete` — **no reliance on `cert.faceBounds`, `cert.bndBounds`,
`tri.faceBoundIdxs`, `tri.bndBoundIdxs`, or `checkPhysLeaf cert = true`!** -/
theorem physLeaf_onlineSum_excluded_of_cover
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : PhysLeafCert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (sid : Nat) (tolFace tolBnd : Int)
    (hComplete : PhysLeafWordComplete cert sid (canonicalShellWord D hT ha0)
      (canonicalK1Faces D hT ha0))
    (hSumOk : checkPhysLeafOnlineSum cert tolFace tolBnd = true) :
    False := by
  let hCore := canonicalCoreCover D hT ha0
  let ext := extractCentralTriangulation_of_cover D hT hCore
  obtain ⟨wi, hWiLt, _, _, hInc, hK1Match⟩ := hComplete
  unfold checkPhysLeafOnlineSum at hSumOk
  obtain ⟨memoFin, hWithMemo⟩ := Option.isSome_iff_exists.mp hSumOk
  unfold checkPhysLeafOnlineSumWithMemo at hWithMemo
  by_cases hHdr : (0 < cert.den && 3 ≤ cert.B && 3 ≤ cert.K && 2 ≤ cert.d &&
      cert.B + cert.K + cert.d == cert.nTarget &&
      noDupWordPairsAux [] cert.words.toList) = true
  · simp only [hHdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWithMemo
    have hdenPos : 0 < cert.den := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hHdr
      exact hHdr.1.1.1.1.1
    cases hpv : decodePhysVecs cert with
    | none => simp [hpv] at hWithMemo
    | some pvecs =>
      simp only [hpv] at hWithMemo
      by_cases hSz : (pvecs.size != cert.words.size) = true
      · simp [hSz] at hWithMemo
      · simp only [hSz, Bool.false_eq_true, ↓reduceIte] at hWithMemo
        set tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
        set pvec := pvecs.getD wi #[]
        obtain ⟨m1, m2, hWordOk, hM1Snd⟩ := foldl_option_memo_extract
          (fun m wi' => checkPhysWordOnlineSum cert
            (cert.words.getD wi' ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
            (pvecs.getD wi' #[]) tolFace tolBnd m)
          (List.range cert.words.size) (PhysLeafK2Memo.empty 1024 512) memoFin hWithMemo
          wi (List.mem_range.mpr hWiLt)
        have hWordProps : ∀ {tri' : PhysWordTri} {pvec' : Array Int} {m0 m' : PhysLeafK2Memo},
            checkPhysWordOnlineSum cert tri' pvec' tolFace tolBnd m0 = some m' →
            tri'.nVerts = cert.nTarget ∧ tri'.B = cert.B ∧
            tri'.nEdges = 3 * cert.nTarget - cert.B - 3 ∧
            tri'.word.length = cert.K ∧ tri'.word.sum = cert.B ∧
            tri'.faces.size = 2 * cert.nTarget - cert.B - 2 ∧ tri'.bndEdges.size = cert.B ∧
            pvec'.size = 7 * cert.nTarget - 5 ∧ checkPhysSlotCap cert.nTarget pvec'.size = true ∧
            checkPhysEdgeBalance tri'
              ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei => pvec'.getD (1 + cert.nTarget + ei) 0)
              ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei =>
                pvec'.getD (1 + cert.nTarget + (3 * cert.nTarget - cert.B - 3) + ei) 0) = true ∧
            ∃ (fSum fShift : Int) (mf1 : PhysLeafK2Memo) (bSum bShift : Int),
              evalPhysFacesSumAux cert.den tri' pvec' tolFace (List.range tri'.faces.size) 0 0 m0 =
                some (fSum, fShift, mf1) ∧
              evalPhysBndsSumAux cert.den tri' pvec' tolBnd (List.range tri'.B) 0 0 mf1 =
                some (bSum, bShift, m') ∧
              upperPiRat (-2 * (pvec'.getD 0 0 +
                ((List.range (cert.nTarget - cert.B)).map fun k => pvec'.getD (1 + cert.B + k) 0).sum) +
                fShift - bShift) cert.den + fSum + bSum < 0 := by
          intro tri' pvec' m0 m' hw
          unfold checkPhysWordOnlineSum at hw
          dsimp only at hw
          cases hC1 : (tri'.nVerts == cert.nTarget && tri'.B == cert.B &&
              tri'.nEdges == 3 * cert.nTarget - cert.B - 3 &&
              tri'.word.length == cert.K && tri'.word.sum == cert.B &&
              tri'.faces.size == 2 * cert.nTarget - cert.B - 2 && tri'.bndEdges.size == cert.B &&
              pvec'.size == 7 * cert.nTarget - 5 && checkPhysSlotCap cert.nTarget pvec'.size) with
          | false => simp only [hC1, Bool.not_false, ↓reduceIte] at hw; cases hw
          | true =>
            simp only [hC1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hC1
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hC1
            cases hC2 : checkPhysEdgeBalance tri'
                ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei => pvec'.getD (1 + cert.nTarget + ei) 0)
                ((List.range (3 * cert.nTarget - cert.B - 3)).toArray.map fun ei =>
                  pvec'.getD (1 + cert.nTarget + (3 * cert.nTarget - cert.B - 3) + ei) 0) with
            | false => simp only [hC2, Bool.not_false, ↓reduceIte] at hw; cases hw
            | true =>
              simp only [hC2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
              cases hf : evalPhysFacesSumAux cert.den tri' pvec' tolFace (List.range tri'.faces.size) 0 0 m0 with
              | none => rw [hf] at hw; cases hw
              | some rf =>
                rcases rf with ⟨fS, fSh, mf1⟩; rw [hf] at hw; dsimp only at hw
                cases hb : evalPhysBndsSumAux cert.den tri' pvec' tolBnd (List.range tri'.B) 0 0 mf1 with
                | none => rw [hb] at hw; cases hw
                | some rb =>
                  rcases rb with ⟨bS, bSh, mf2⟩; rw [hb] at hw
                  dsimp only at hw
                  split_ifs at hw with hNeg
                  simp only [Option.some.injEq] at hw; subst hw
                  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, fS, fSh, mf1, bS, bSh, rfl, hb, hNeg⟩
        have hM1Sound : PhysLeafK2MemoSound m1 := hM1Snd PhysLeafK2MemoSound
          (fun m wi' m' hm hw => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mf1, _, _, hf, hb, _⟩ := hWordProps hw
            exact (evalPhysBndsSumAux_sound_nodup hSound _ List.nodup_range 0 0 mf1
              (evalPhysFacesSumAux_sound_nodup hSound _ List.nodup_range 0 0 m hm hf).1 hb).1)
          (physLeafK2Memo_empty_sound 1024 512)
        obtain ⟨hTriN, hTriB, hTriE, _, _, hTriFsz, hTriBsz, _, _, hBal,
          fSum, fShift, mf1, bSum, bShift, hf, hb, hNeg⟩ := hWordProps hWordOk
        set lInt := pvec.getD 0 0
        set intPSum := ((List.range (cert.nTarget - cert.B)).map fun k => pvec.getD (1 + cert.B + k) 0).sum
        obtain ⟨hmf1, hfShEq, fVals, hfSumEq, hFCerts⟩ :=
          evalPhysFacesSumAux_sound_nodup hSound _ List.nodup_range 0 0 m1 hM1Sound hf
        obtain ⟨_, hbShEq, bVals, hbSumEq, hBCerts⟩ :=
          evalPhysBndsSumAux_sound_nodup hSound _ List.nodup_range 0 0 mf1 hmf1 hb
        rw [zero_add] at hfShEq hfSumEq hbShEq hbSumEq
        have hTriND : tri.nVerts = D.m := hTriN.trans hN
        have hTriBD : tri.B = D.B := hTriB.trans hB
        have hTriFszD : tri.faces.size = 2 * D.m - D.B - 2 := by rw [hTriFsz, hN, hB]
        have hTriBszD : tri.bndEdges.size = D.B := hTriBsz.trans hB
        let raw := physLeafTriWitnessRaw_of_tri D hT hCore hClean tri hTriND hTriBD hTriFszD
          hInc ext.val.1 ext.val.2 ext.property.2.2 hK1Match
        have hBal' : checkPhysEdgeBalance tri
            ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + ei) 0)
            ((List.range tri.nEdges).toArray.map fun ei => pvec.getD (1 + tri.nVerts + tri.nEdges + ei) 0) = true := by
          simpa only [tri, pvec, hTriN, hTriE] using hBal
        have hCons := physTri_telescoping_conservation_shifted D hT.1 (ne_of_gt hdenPos) raw.rot
          hTriND hTriBD hTriBszD raw.vMap raw.hVBoundShifted raw.fMap hBal'
          (checkPhysTriEdgeIncidence_validIdx raw.hInc)
          (physEdgeSqW D raw.edgeVerts) (physEdgeLenW D raw.edgeVerts)
        dsimp only at hCons
        have hIntEq :
            ((List.range (tri.nVerts - tri.B)).map fun k => pvec.getD (1 + tri.B + k) 0).sum = intPSum := by
          rw [hTriN, hTriB]
        rw [hIntEq] at hCons
        have hFaceLe :
            (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
              (fun v => (raw.vMap v).val) (fun f => (raw.fMap f).val)
              (physEdgeSqW D raw.edgeVerts) (physEdgeLenW D raw.edgeVerts) f) ≤
            (fSum : ℝ) / (S : ℝ) + ((fShift : ℝ) / (cert.den : ℝ)) * Real.pi := by
          have h1 :
              (∑ f : D.Face, physTriFaceWeight D cert.den tri pvec
                (fun v => (raw.vMap v).val) (fun f => (raw.fMap f).val)
                (physEdgeSqW D raw.edgeVerts) (physEdgeLenW D raw.edgeVerts) f) ≤
              ∑ f : D.Face, ((fVals (raw.fMap f).val : ℝ) / (S : ℝ) +
                (((physFaceKeyOf cert.den tri pvec (tri.faces.getD (raw.fMap f).val #[])).2 : Int) : ℝ) /
                  (cert.den : ℝ) * Real.pi) :=
            Finset.sum_le_sum fun f _ =>
              physTriFaceWeight_le_of_shiftedFaceKey D hT.1 hdenPos (rot := raw.rot) raw.hInc raw.vMap raw.fMap
                raw.edgeVerts raw.hFaceMatch pvec f
                (hFCerts (raw.fMap f).val (List.mem_range.mpr (raw.fMap f).isLt))
          have h2 : (∑ f : D.Face, (fVals (raw.fMap f).val : ℝ) / (S : ℝ)) = (fSum : ℝ) / (S : ℝ) := by
            rw [← Finset.sum_div]; congr 1
            rw [← Equiv.sum_comp raw.fMap.symm]
            simp only [Equiv.apply_symm_apply]
            rw [Fin.sum_univ_def, hfSumEq]
            have hEqL : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size => fVals x.val) =
                (List.range tri.faces.size).map fVals := by
              apply List.ext_getElem (by simp); intro i hi1 hi2; simp
            have hCast : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size => (fVals x.val : ℝ)).sum =
                (((List.finRange tri.faces.size).map fun x : Fin tri.faces.size => fVals x.val).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            exact hCast.trans (congrArg (Int.cast (R := ℝ)) (congrArg List.sum hEqL))
          have h3 : (∑ f : D.Face,
              (((physFaceKeyOf cert.den tri pvec (tri.faces.getD (raw.fMap f).val #[])).2 : Int) : ℝ) /
                (cert.den : ℝ) * Real.pi) =
              ((fShift : ℝ) / (cert.den : ℝ)) * Real.pi := by
            rw [← Finset.sum_mul, ← Finset.sum_div]; congr 1; congr 1
            rw [← Equiv.sum_comp raw.fMap.symm]
            simp only [Equiv.apply_symm_apply]
            rw [Fin.sum_univ_def, hfShEq]
            have hEqL : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size =>
                (physFaceKeyOf cert.den tri pvec (tri.faces.getD x.val #[])).2) =
                (List.range tri.faces.size).map fun fi =>
                  (physFaceKeyOf cert.den tri pvec (tri.faces.getD fi #[])).2 := by
              apply List.ext_getElem (by simp); intro i hi1 hi2
              simp [show i < tri.faces.size by simpa using hi1]
            have hCast : ((List.finRange tri.faces.size).map fun x : Fin tri.faces.size =>
                (((physFaceKeyOf cert.den tri pvec (tri.faces.getD x.val #[])).2 : Int) : ℝ)).sum =
                (((List.finRange tri.faces.size).map fun x : Fin tri.faces.size =>
                  (physFaceKeyOf cert.den tri pvec (tri.faces.getD x.val #[])).2).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            exact hCast.trans (congrArg (Int.cast (R := ℝ)) (congrArg List.sum hEqL))
          rw [Finset.sum_add_distrib, h2, h3] at h1
          exact h1
        have hBndLe :
            (∑ j : Fin D.B, physTriBndWeightShifted D cert.den tri pvec raw.rot
              (physEdgeSqW D raw.edgeVerts) (physEdgeLenW D raw.edgeVerts) j) ≤
            (bSum : ℝ) / (S : ℝ) + (((-bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi := by
          have h1 :
              (∑ j : Fin D.B, physTriBndWeightShifted D cert.den tri pvec raw.rot
                (physEdgeSqW D raw.edgeVerts) (physEdgeLenW D raw.edgeVerts) j) ≤
              ∑ j : Fin D.B, ((bVals j.val : ℝ) / (S : ℝ) +
                (((-(physBndKeyOf cert.den tri pvec j.val).2 : Int) : ℝ) /
                  (cert.den : ℝ)) * Real.pi) :=
            Finset.sum_le_sum fun j _ =>
              physTriBndWeightShifted_le_of_shiftedBndKey D hT.1 hdenPos raw.edgeVerts hTriBD pvec j
                (raw.hBndMatch j) (hBCerts j.val (List.mem_range.mpr (hTriBD.symm ▸ j.isLt)))
          have h2 : (∑ j : Fin D.B, (bVals j.val : ℝ) / (S : ℝ)) = (bSum : ℝ) / (S : ℝ) := by
            rw [← Finset.sum_div]; congr 1
            rw [← Equiv.sum_comp (finCongr hTriBD) (fun j : Fin D.B => (bVals j.val : ℝ)),
                Fin.sum_univ_def, hbSumEq]
            have hEqL : ((List.finRange tri.B).map fun j : Fin tri.B => bVals j.val) =
                (List.range tri.B).map bVals := by
              apply List.ext_getElem (by simp); intro i hi1 hi2; simp
            have hCast : ((List.finRange tri.B).map fun j : Fin tri.B => (bVals j.val : ℝ)).sum =
                (((List.finRange tri.B).map fun j : Fin tri.B => bVals j.val).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            simpa only [finCongr_apply, Fin.val_cast] using hCast.trans (congrArg (Int.cast (R := ℝ)) (congrArg List.sum hEqL))
          have h3 : (∑ j : Fin D.B,
              (((-(physBndKeyOf cert.den tri pvec j.val).2 : Int) : ℝ) / (cert.den : ℝ)) * Real.pi) =
              (((-bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi := by
            rw [← Finset.sum_mul, ← Finset.sum_div]; congr 1; congr 1
            rw [← Equiv.sum_comp (finCongr hTriBD) (fun j : Fin D.B =>
                  ((-(physBndKeyOf cert.den tri pvec j.val).2 : Int) : ℝ)),
                Fin.sum_univ_def, hbShEq]
            have hNeg : ∀ L : List Int, (L.map (fun z => -z)).sum = -L.sum := fun L => by
              induction L with | nil => simp | cons x xs ih => simp [ih]; ring
            have hEqL : ((List.finRange tri.B).map fun j : Fin tri.B =>
                -(physBndKeyOf cert.den tri pvec j.val).2) =
                ((List.range tri.B).map fun j => (physBndKeyOf cert.den tri pvec j).2).map (fun z => -z) := by
              rw [List.map_map]; apply List.ext_getElem (by simp)
              intro i hi1 hi2; simp
            have hCast : ((List.finRange tri.B).map fun j : Fin tri.B =>
                ((-(physBndKeyOf cert.den tri pvec j.val).2 : Int) : ℝ)).sum =
                (((List.finRange tri.B).map fun j : Fin tri.B =>
                  -(physBndKeyOf cert.den tri pvec j.val).2).sum : ℝ) := by
              rw [Int.cast_list_sum, List.map_map]; rfl
            have hCast' : ((List.finRange tri.B).map fun j : Fin tri.B =>
                ((-(physBndKeyOf cert.den tri pvec ((finCongr hTriBD) j).val).2 : Int) : ℝ)).sum =
                (((List.finRange tri.B).map fun j : Fin tri.B =>
                  -(physBndKeyOf cert.den tri pvec j.val).2).sum : ℝ) := by
              simpa only [finCongr_apply, Fin.val_cast] using hCast
            exact hCast'.trans
              (congrArg (Int.cast (R := ℝ)) ((congrArg List.sum hEqL).trans (hNeg _)))
          rw [Finset.sum_add_distrib, h2, h3] at h1
          exact h1
        have hPiUb := upperPiRat_ge (num := -2 * (lInt + intPSum) + fShift - bShift)
          (den := cert.den) (ne_of_gt hdenPos)
        have hComb :
            0 ≤ ((upperPiRat (-2 * (lInt + intPSum) + fShift - bShift) cert.den + fSum + bSum : Int) : ℝ) /
              (S : ℝ) := by
          have hAlg :
              (((-2 * (lInt + intPSum) + fShift - bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi +
                (fSum : ℝ) / (S : ℝ) + (bSum : ℝ) / (S : ℝ) =
              -(2 * Real.pi * (((lInt + intPSum : Int) : ℝ) / (cert.den : ℝ))) +
                ((fSum : ℝ) / (S : ℝ) + ((fShift : ℝ) / (cert.den : ℝ)) * Real.pi) +
                ((bSum : ℝ) / (S : ℝ) + (((-bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi) := by
            push_cast; ring
          have hPos : 0 ≤ (((-2 * (lInt + intPSum) + fShift - bShift : Int) : ℝ) / (cert.den : ℝ)) * Real.pi +
              (fSum : ℝ) / (S : ℝ) + (bSum : ℝ) / (S : ℝ) := by linarith
          push_cast
          rw [add_div, add_div]
          linarith
        have hNegR :
            ((upperPiRat (-2 * (lInt + intPSum) + fShift - bShift) cert.den + fSum + bSum : Int) : ℝ) /
              (S : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast hNeg) S_pos_real
        linarith
  · simp [hHdr] at hWithMemo

/-- Payload-level wrapper for `physLeaf_onlineSum_excluded_of_cover`. -/
theorem physLeaf_onlineSum_payload_excluded_of_cover
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (p : Payload) {cert : PhysLeafCert}
    (hDec : decodePhysLeafBundleFromPayload p = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (sid : Nat) (tolFace tolBnd : Int)
    (hComplete : PhysLeafWordComplete cert sid (canonicalShellWord D hT ha0)
      (canonicalK1Faces D hT ha0))
    (hSumOk : checkPhysLeafOnlineSumPayload p tolFace tolBnd = true) :
    False := by
  unfold checkPhysLeafOnlineSumPayload at hSumOk
  rw [hDec] at hSumOk
  exact physLeaf_onlineSum_excluded_of_cover hSound D hT ha0 hClean cert hN hB sid tolFace tolBnd
    hComplete hSumOk

/-! ## Section 4: `PartitionTree` Final Dispatch (`partitionTree_cell_final_closed`) -/

/-- **Dispatch-Ready `PartitionTree` Active-Leaf Witness (`PTFinalActiveWitness`)**:
discharges an active leaf using either:
1. a checked `CyclicDP` shard bundle + table-free `Skel301CleanMatch` (discharged via
   `CyclicDP.LedgerWiring.cyclicDP_telescoping_auto_cleanOrd` — no manual role ledgers!), OR
2. a `PhysLeaf` payload verified online via `checkPhysLeafOnlineSumPayload` (discharged via
   `physLeaf_onlineSum_payload_excluded_of_cover` — no reliance on `cert.faceBounds` /
   `cert.bndBounds`!). -/
inductive PTFinalActiveWitness
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool)
    (physLeafPayloads : Array Payload) : Type where
  | ofCyclicDPShard
      (cyclicPayloads : Array Payload)
      (hCyclicShard : cyclicPayloads.all (fun p =>
        match p.decode with
        | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
        | none => false) = true)
      (cIdx : Nat) (hcIdx : cIdx < cyclicPayloads.size) (p : Payload) (heq : cyclicPayloads[cIdx] = p)
      (data : Array Int) (hDec : p.decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
      (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
      (hSkK : (cert.skels.getD skIdx default).K = dom.K)
      (hEarFu0 : earFu0 (cert.skels.getD skIdx default) cert.modeId = 0)
      (hCompat : checkDPFilterCompat dom sk ob
        (mkItem301Filter cert (cert.skels.getD skIdx default)) = true)
      (match301 : Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
        cert.modeId cert.psiMode (hK.trans hSkK.symm) shift mirror)
  | ofPhysLeafOnlineSum
      (j : Nat) (hj : j < physLeafPayloads.size) (p : Payload) (heq : physLeafPayloads[j] = p)
      (cert : PhysLeafCert) (hDec : decodePhysLeafBundleFromPayload p = some cert)
      (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
      (tolFace tolBnd : Int)
      (hComplete : checkPhysLeafWordComplete cert sk.sid
        (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true)
      (hSumOk : checkPhysLeafOnlineSumPayload p tolFace tolBnd = true)

/-- **Master Dispatch-Ready `PartitionTree` Final Dispatch (`partitionTree_cell_final_closed`)**:
closes any `PartitionTree` cell directly from:
- raw `D`, `hT`, `hInBox: extractDomainPoint D ∈ box`,
- `PartitionTree` + `GlobalOracle` shard checks and `VoronoiK2OnlineUbSound`,
- computable `findPTreeSkelCatalogMatch`, and
- `PTFinalActiveWitness` (table-free `Skel301CleanMatch` or online-sum `PhysLeaf`),
  `NativeCandDischarge`, and `GlobalOracleK5ShardWitness`. -/
theorem partitionTree_cell_final_closed
    (hSound : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    {ptreePayloads physLeafPayloads hermArr schurArr cacheArr : Array Payload}
    {chkC : Payload → Bool}
    (hPTShard : (ptreePayloads.all checkNativePTreePayload &&
      physLeafPayloads.all checkNativePhysLeafPayload) = true)
    (hGOShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all checkNativeSchurPayload && cacheArr.all chkC) = true)
    (ptIdx : Nat) (hPtIdx : ptIdx < ptreePayloads.size) {ptPayload : Payload}
    (hPtEq : ptreePayloads[ptIdx] = ptPayload)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b)
    (hMetaOk : checkBundleSkelsMeta b = true)
    (hBoxN : box.m.lo = (b.dom.nTarget : Int) ∧ box.m.hi = (b.dom.nTarget : Int))
    (hBoxB : box.B.lo = (b.dom.B : Int) ∧ box.B.hi = (b.dom.B : Int))
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    (hBoxD : box.d.lo = (b.dom.d : Int) ∧ box.d.hi = (b.dom.d : Int))
    (hBoxGMax : (box.gCore.hi ≤ (b.dom.gMax : Int) ∧ box.gTip.hi ≤ (b.dom.gMax : Int)) ∨
      (D.m = 30 ∧ gReqByB D.B ≤ b.dom.gMax))
    (hBoxRegime : match b.dom.regime with
      | .all => True
      | .bh => box.regime.hasZ = false
      | .z => box.regime.hasBH = false)
    {sid : Nat} {sk : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, sk, shift, mirror))
    (hActive :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (lid : Nat) (ob : LeafObligation),
          lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
          wordInObligation b.dom hSk.sk hSk.sk.sid
            (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
          Nonempty (PTFinalActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror physLeafPayloads))
    (hCand :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .cand →
          (.wordInSet ws, true) ∈ ob.constraints →
          canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          NativeCandDischarge D hT ha0)
    (hK5 :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .k5 →
          (.wordInSet ws, true) ∈ ob.constraints →
          canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr) :
    False := by
  have ha0 : attachedLeafCount D = 0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hN : D.m = b.dom.nTarget := by have := hp.1; omega
  have hB : D.B = b.dom.B := by have := hp.2.1; omega
  have hK : shellCount D = b.dom.K := by have := hp.2.2.1; omega
  have hD : deepCount D = b.dom.d := by have := hp.2.2.2.1; omega
  have hGMax : maxFanDegree D ≤ b.dom.gMax := by
    rcases hBoxGMax with ⟨hc, ht⟩ | ⟨hm30, hg⟩
    · exact maxFanDegree_le_of_domainBox hInBox hc ht
    · exact maxFanDegree_le_of_gReqByB D hT hm30 hg
  have hRegime : match b.dom.regime with
      | .all => True
      | .bh => zeroFanCount D = 0
      | .z => 0 < zeroFanCount D := by
    cases hR : b.dom.regime with
    | all => trivial
    | bh =>
      rw [hR] at hBoxRegime
      exact regime_match_of_regimeSet (rk := .bh) hp.2.2.2.2.2.2.2.2.2.2.2 hBoxRegime
    | z =>
      rw [hR] at hBoxRegime
      exact regime_match_of_regimeSet (rk := .z) hp.2.2.2.2.2.2.2.2.2.2.2 hBoxRegime
  let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
  have hPtNative : checkNativePTreePayload ptPayload = true :=
    extract_ptree_bundle hPTShard ptIdx hPtIdx hPtEq
  have hPtAux : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload ptPayload = true := by
    rwa [← DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkPartitionTreePayload_eq ptPayload]
  obtain ⟨b', obs, hPtDec', hVal, hEmptyOk⟩ :=
    checkPartitionTreeBundleFromPayload_sound ptPayload hPtAux
  rw [hPtDec] at hPtDec'; cases hPtDec'
  obtain ⟨hSkUniq, hEarAll⟩ := checkBundleSkelsMeta_sound hMetaOk
  obtain ⟨hskMem, hSidEq⟩ := findSkelBySid_mem hSk.hFind
  have hSidInDom : hSk.sk.sid ∈ b.dom.sids := hSidEq.symm ▸ hSk.hSidInDom
  have hKPos : 0 < b.dom.K := hK ▸ shellCount_pos_of_residual D hT
  match DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.routePartitionTree_of_coreBlockCover hVal hEmptyOk hSkUniq D hT
      (canonicalCoreCover D hT ha0) hClean hN hB hK hD hGMax hRegime
      hSk.shift hSk.mirror hSk.sk hskMem hSidInDom hKPos hSk.hHShell (hEarAll hSk.sk hskMem) with
  | .active lid ob hlid hobMem hkind hwin =>
    obtain ⟨wAct⟩ := hActive obs hVal lid ob hlid hobMem hkind hwin
    cases wAct with
    | ofCyclicDPShard cyclicPayloads hCyclicShard cIdx hcIdx p heq data hDec cert hCert
        skIdx hSkLt hE1Zero hC2Zero hWfSk hSkK hEarFu0 hCompat match301 =>
      have hNative : checkNativePayload p = true :=
        extract_cyclicDP_bundle hCyclicShard cIdx hcIdx heq
      obtain ⟨data', cert', hDec', hCert', hValid, hRawEx⟩ :=
        native_checkK301FullFromPayload_raw_sound_ex hSound hNative
      rcases Option.some.inj (hDec.symm.trans hDec') with rfl
      rcases Option.some.inj (hCert.symm.trans hCert') with rfl
      obtain ⟨i, _, _, ⟨rw⟩⟩ := hRawEx hSkLt
      set sk3 := cert.skels.getD skIdx default
      set mt := cert.mothers.getD cert.items[i].mid default
      set it := cert.items[i]
      set res := buildItem301RawGraph cert sk3 rw.raw.tb
      set rawCert := mkItem301RawCert cert sk3 mt it res.1 res.2.1 rw.raw.faceBounds rw.raw.bndBounds
      have hChkRaw : checkFixedSkeletonDP rawCert = true := rw.raw.hCheckRaw hWfSk
      have hSchema : checkDPSchemaMode rawCert = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChkRaw).1).1
      unfold checkDPSchemaMode at hSchema
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
      have hK3 : 3 ≤ rawCert.K := hSchema.1.1.1.1.1.1.1.2
      have hFilterK : rawCert.filter.K = rawCert.K := hSchema.1.1.1.1.1.1.2
      have hE1False : rawCert.filter.e1Flag = false := by
        simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hE1Zero]
      have hDpShEq : dpShift sk3.K (earFu0 sk3 cert.modeId) hSk.shift hSk.mirror = hSk.shift % sk3.K := by
        rw [hEarFu0]; unfold dpShift
        have hSkKPos : 0 < sk3.K := hSkK.symm ▸ hKPos
        cases hSk.mirror <;> simp [Nat.mod_eq_of_lt hSkKPos]
      have hDihedralMod :
          canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm) (hSk.shift % sk3.K) hSk.mirror =
            canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm) hSk.shift hSk.mirror := by
        unfold canonicalDihedralWord DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing dihedralShellRing
        refine congrArg (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedShellWord D) (funext fun t => ?_)
        refine congrArg _ (Fin.ext ?_)
        cases hSk.mirror <;>
          simp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, Bool.false_eq_true, ↓reduceIte, Nat.mod_mod, Nat.mod_add_mod]
      have hFiltDom := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.wordMatchesDPFilter_of_wordInObligation hKPos hwin
        (checkDPFilterCompat_sound hCompat)
      have hFiltRaw : WordMatchesDPFilter (mkItem301Filter cert sk3)
          (canonicalDihedralWord D hT ha0 (hK.trans hSkK.symm)
            (dpShift sk3.K (earFu0 sk3 cert.modeId) hSk.shift hSk.mirror) hSk.mirror) none := by
        rw [hDpShEq, hDihedralMod, canonicalDihedralWord_cast D hT ha0 (hK.trans hSkK.symm) hK hSk.shift hSk.mirror]
        exact hFiltDom
      have hRawFilt : rawCert.filter = mkItem301Filter cert sk3 := rfl
      let w := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover D hT
        (canonicalCoreCover D hT ha0) hClean rawCert hFilterK (hK.trans hSkK.symm) hK3 hE1False
        (dpShift sk3.K (earFu0 sk3 cert.modeId) hSk.shift hSk.mirror) hSk.mirror
        k301LocalCode (selectRawTermSpec rawCert) (rw.raw.hCoreComplete hE1Zero hWfSk)
        (by rw [hRawFilt]; exact hFiltRaw)
      have hTel := cyclicDP_telescoping_auto_cleanOrd D hT ha0 hClean hValid hE1Zero hC2Zero hWfSk
        (hK.trans hSkK.symm) rw hFiltRaw match301
      refine fixed_skeleton_excluded_of_cycleWitness hChkRaw w fun j hj => ?_
      have hj0 : j = 0 := by have hk1 : rawCert.kTables = 1 := rfl; omega
      subst hj0; exact hTel
    | ofPhysLeafOnlineSum j hj p heq cert hDec hCN hCB tolFace tolBnd hComplete hSumOk =>
      exact physLeaf_onlineSum_payload_excluded_of_cover hSound D hT ha0 hClean p hDec hCN hCB
        hSk.sk.sid tolFace tolBnd (checkPhysLeafWordComplete_sound hComplete) hSumOk
  | .cand ob ws hobMem hkind _ hws =>
    exact (hCand obs hVal ob ws hobMem hkind hws.1 hws.2).excluded hClean
  | .k5 ob ws hobMem hkind _ hws =>
    exact globalOracle_k5_shard_final_closed D hT ha0 he1 hq0 hGOShard
      (hK5 obs hVal ob ws hobMem hkind hws.1 hws.2)

/-- **13-Cell `ActivePartitionTable.skeletonPartitionTable` Final Dispatch**:
routes any `sid < sp.totalSkels` across all `13` skeleton-partitioned `d = 3..5` cells
directly to its owning bundle `(bundleIdx, ranges)`. -/
theorem partitionTree_skelPartition_cell_final_closed
    {sp : SkeletonPartitionSpec} (hSp : sp ∈ skeletonPartitionTable)
    {sid : Nat} (hSid : sid < sp.totalSkels)
    (hClose : ∀ part ∈ sp.parts, (∃ r ∈ part.2, r.1 ≤ sid ∧ sid ≤ r.2) → False) :
    False :=
  DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.native_partitionTree_skelPartition_closed hSp hSid hClose

end DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
