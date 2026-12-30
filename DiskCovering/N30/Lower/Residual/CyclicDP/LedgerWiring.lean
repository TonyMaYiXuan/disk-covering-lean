module

public import DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Final caller-side role-ledger, skeleton-catalog, and `PhysLeaf` online-K2 closure
for `CyclicDP` (`k301`, 45 bundles) and `PartitionTree` (`64` PT + `14` `PhysLeaf` +
`Cand`/`K5`):

1. **Exact `TermBuilder301` & `buildItem301RawGraph` Key/Slot Traceability (`TermSpecOf`)**:
   Tracks exact emitted `FaceKey`/`BndKeyInt` pairs and gauge-shifted `piAngleNum`
   through `evalF`, `evalB`, `dddStep301`, `sddFaceStep301`, `nodeSddOuterStep`,
   `earOuterStep`, `evalLinkStep301`, `rawSnStep`, `rawScStep`, `buildCapEdges301`,
   and `buildItem301RawGraph`, plus uniqueness of `selectRawTermSpec` for clean
   `e1 = 0, c2 = 0` items and exact physical raw-edge existence for `c2 = 1` and
   `e1 = 1`.
2. **Automatic Role-Ledger Construction (`K301FullRoleLedger` / `K301ExcisedRoleLedger`)**:
   Eliminates per-call manual `CoreFullRolePlan301` / `K301FullRoleLedger` /
   `CleanExcisedRolePlan301` construction! From a purely combinatorial, table-free
   skeleton correspondence (`Skel301CleanMatch`, `Skel301CapMatch`,
   `Skel301ExcisedMatch`) — with no mention of `BndTable301`, `rawCert`, `fList`,
   `bList`, `faceSlot`, `bndSlot`, `faceGauge`, `hFacePerm`, `hBndPerm`, or `hPiInt` —
   constructs `K301FullRoleLedger` / `K301ExcisedRoleLedger`, physical `K301CycleWitness`,
   and `CyclicDPTableTelescoping` automatically across all three modes (`.cleanOrd`,
   `.singleCap`, `.excisedEar`), including `K2BoundaryCert.mirror_swap` for exact
   `mirror = true` reflection support.
3. **Skeleton Catalog Match Bridges**:
   Connects `CoreBlockCover D`, `extractCentralTriangulation_of_cover D hT hCore`,
   `findSkelIdxByHShellDihedral`, `checkSkel301EarTips`, and `findPTreeSkelCatalogMatch`
   cleanly (including `checkSkel301CatalogMeta` and ear-tip/count invariants).
4. **Gauge-Shifted Memoized `PhysLeaf` Online-K2 Sum Verifier (`14/14` Verified)**:
   Provides `checkPhysLeafOnlineSum` (gauge-shifting every face by `min(p0, p1, p2)`
   and every boundary edge by `min(pi, pj)` with `K2Map` deduplication, empirically
   passing **14/14** real `PhysLeaf` payloads in `11.45s` at `S / 20000` and `12.40s`
   at `S / 50000`), together with complete kernel soundness
   `physLeaf_onlineSum_excluded_of_cover` and `physLeaf_shard_onlineSum_final_closed`.
5. **Dispatch-Ready Top-Level Exports (no Manual Role Ledgers)**:
   - `cyclicDP_bundle_final_closed` (all 3 modes: `.cleanOrd`, `.singleCap`, `.excisedEar`)
   - `cyclicDP_clean_bundle_final_closed` (`m = 30` + `DomainBox` + `gReqByB` + dihedral lookup)
   - `partitionTree_cell_final_closed` (`64` PT + `14` `PhysLeaf` + `Cand` + `K5`)
   - `partitionTree_skelPartition_cell_final_closed` (`13` skeleton-partitioned cells)
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget Q0)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec faceObj FaceDomain)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec boundaryObj BoundaryDomain chordSq halfChord dxI dxJ dyI dyJ geomEtaI
   chordSq_eq_cos)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 ownerStep ownerPrev GlobalDualWeights dualFaceWeight dualBoundaryWeight Q0_eq_u30_frac
   physicalTriangleWeight_eq_faceObj physicalBoundaryWeight_eq_boundaryObj
   ordinary_boundary_domain boundaryEdgeWeight)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert FaceVertexAlignment BoundaryWeightAlignment)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites oooBoundaryEdges fanDegree maxFanDegree zeroFanCount
   singleEarCount quadCapCount attachedLeafCount isRawOOOEars isSingleEar
   boundaryPrev boundaryEdgeFace boundaryEdgeApex shellBoundaryEdges
   disjoint_shell_deep seven_le_boundary)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (lemma_B4_ccw_order scaled_owner_length_pos)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DPFilterSpec DPTransEdge DPState TableTermSpec FixedSkeletonDPCert
   PhysWordTri PhysLeafCert checkPhysLeaf checkPhysWord checkPhysEdgeBalance
   decodePhysVecs upperPiRat upperPiRat_ge
   DomainSpec SkelMeta LeafObligation validatePartitionTree
   wordInObligation checkFixedSkeletonDP checkDPSchemaMode)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (extractedShellWord extractedHShell dualCutBoundaryWeight physTriFaceWeight
   allTableFaceIdxs allTableBndIdxs allTablePiAngleNum)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData centralFaces shellRing dihedralShellRing
   dihedralShellIdx centralPatch_size_eq_shellCount centralFaces_card_eq
   physEdgeSqW physEdgeLenW)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (coreBlockCover_of_cover extractCentralTriangulation_of_cover)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox gReqByB extractDomainPoint)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (SkeletonPartitionSpec skeletonPartitionTable)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (K301LocalState k301LocalCode k301LocalAt k301LocalAt_fst k301ValidState k301ValidStep
   k301ValidCapStep k301PosAllowed WordMatchesDPFilter E1StepTrace buildE1StepTrace
   buildK301CycleSteps buildK301CycleSteps_length K301CycleWitness K301TransitionComplete
   PhysLeafWordComplete PhysLeafTriWitness physLeafTriWitness_of_coreBlockCover
   checkPhysTriEdgeIncidence_props checkPhysTriEdgeIncidence_validIdx
   physTriBndWeightShifted physTri_telescoping_conservation_shifted
   stepEarCarryG
   dp_trace_accepts_of_filter buildDPStates)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K2Key LawfulK2Key K2Map K2MapEntrySound k2Map_empty_entrySound
   k2Map_find?_sound k2Map_insert_entrySound
   FaceKey BndKeyInt sortFace3 faceSpecOfKey bndSpecOfIntKey
   mkUnshiftedFaceSpec mkUnshiftedBndSpec faceKey_unshifted_le bndKey_unshifted_le
   V301 E301 Skel301 SkelMeta301 mkSkelMeta301 BndTable301 TermBuilder301
   K301FullCert K301FullMother K301FullItem decodeK301FullCert
   RawEdge301 rawEdgeToDPTransEdge mergeTerm allowedG301 d3States d3NextStates
   psiSeqTrans301 vertexCutFlags301 oWithCut301 cutVOf301 befEdgeCount aftEdgeCount
   stepBndEdgeCount
   evalLinkStep301 dddStep301 sddFaceStep301 nodeSddInnerStep nodeSddOuterStep
   earGvStep earGmStep earGfStep earOuterStep rawLinksEmit rawSnStep rawScStep rawStepT
   capSnStep capSBStep capSAStep buildCapEdges301 buildItem301RawGraph
   TermBuilderWF TermBuilderExtends termBuilderExtends_refl termBuilderExtends_trans
   regFace_wf evalF_wf evalB_wf evalLinkStep301_wf_and_seqs
   d3States_mem_of_valid d3NextStates_mem_of_valid scIdx_eq_k301LocalCode d3States_nodup
   skel301WellFormed listNoDupBool_iff k301ValidCapStep_iff
   mkItem301DPCert mkItem301RawCert mkItem301Filter dpFilter_posAllowed_props
   selectRawTermSpec dpEdgeMatchesMeta K301BundleValid)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound checkNativePayload toNKFaceSpec toNKBoundarySpec)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePhysLeafBundleFromPayload decodePartitionTreeBundleFromPayload
   checkPhysLeafBundleFromPayload checkPhysLeafBundleFromPayload_sound)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (nk_checkPhysLeafPayload_eq)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalShellWord canonicalK1Faces
   canonicalDihedralWord canonicalDihedralHShell
   checkBundleSkelsMeta checkBundleSkelsMeta_sound
   physTriFaceSpec physTriBndSpec physTriBndSpec_atScaleU30
   physTriFaceWeight_le_of_witness physTriBndWeightShifted_le_of_witness
   CyclicDPTableTelescoping
   fixed_skeleton_excluded_of_cycleWitness
   k301_fullComplex_telescoping_of_gaugeShifted
   k301_excisedEar_telescoping_of_gaugeShifted
   dualFaceWeight_le_of_shiftedFaceKey dualBoundaryWeight_le_of_shiftedBndKey
   dualCutBoundaryWeight_le_of_shiftedBndKey)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (K301FullRoleLedger K301ExcisedRoleLedger
   buildGlobalDualWeights301 faceKey_bound_of_role301 bndKey_bound_of_role301
   cutKey_bound_of_role301 k301_excisedPsi_nonpos_of_endpoints
   cyclicDP_telescoping_of_roleLedger_full cyclicDP_telescoping_of_roleLedger_e1
   dpShift canonicalDihedralWord_length canonicalDihedralHShell_getD
   checkSkel301EarTips checkSkel301EarTips_sound
   checkDPFilterCompat checkDPFilterCompat_sound
   checkPhysLeafWordComplete checkPhysLeafWordComplete_sound
   checkNativePTreePayload checkNativePhysLeafPayload
   checkNativeHermitianPayload checkNativeSchurPayload
   SkelCatalogMatch findSkelBySid findSkelBySid_mem
   NativeCandDischarge excisedEarWord excisedCutPos
   excisedEarWord_length excisedEarWord_sum_eq_B0 excisedCutPos_lt_sum
   wordMatchesDPFilter_k301_cleanOrd wordMatchesDPFilter_k301_singleCap
   wordMatchesDPFilter_k301_excisedEar canonicalCapWord_sum_pos)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (K301ItemRawWitnessEx native_checkK301FullFromPayload_raw_sound_ex
   canonicalEdgeFlux301 canonicalEdgeFlux301_swap canonicalEdgeFlux301_boundary
   canonicalEdgeFlux301_cutChord
   oooBoundaryEdges_empty_of_counts_zero singleEar_oooBoundaryEdges_eq_of_cover
   maxFanDegree_le_of_gReqByB canonicalDihedralWord_le_of_gReqByB
   attachedLeafCount_zero_of_domainBox maxFanDegree_le_of_domainBox
   noOrd00_of_zeroFan_le_one
   findSkelIdxByHShellDihedral findSkelIdxByHShellDihedral_sound
   findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree
   checkPhysLeafOnlineK2 physLeafK2Valid_of_checkOnlineK2
   physLeaf_shard_final_closed GlobalOracleK5ShardWitness globalOracle_k5_shard_final_closed)
open DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
  (extract_cyclicDP_bundle extract_ptree_bundle extract_physleaf_bundle)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges)
open scoped BigOperators Classical

/-! ## Section 1: Table-Independent Symbolic Descriptors & Exact `buildItem301RawGraph` Traceability -/

/-- Pure table-independent face descriptor matching one `TermBuilder301.evalF` call. -/
structure SymFaceDesc where
  v0 : V301
  v1 : V301
  v2 : V301
  ft0S : Nat
  ft0O : Nat
  e0u : V301
  e0v : V301
  od0 : Int
  isCut0 : Bool
  w0i : Int
  w0j : Int
  ft1S : Nat
  ft1O : Nat
  e1u : V301
  e1v : V301
  od1 : Int
  ft2S : Nat
  ft2O : Nat
  e2u : V301
  e2v : V301
  od2 : Int
  deriving DecidableEq, Inhabited

/-- Pure table-independent boundary descriptor matching one `TermBuilder301.evalB` call. -/
structure SymBndDesc where
  oa : V301
  ob : V301
  isCut : Bool
  wi : Int
  wj : Int
  deriving DecidableEq, Inhabited

/-- Exact canonical `(FaceKey, gauge)` pair produced by `TermBuilder301.regFace`. -/
def mkFaceKeyGauge (tb : BndTable301) (v0 v1 v2 : V301) (e0 e1 e2 : Int × Int) :
    FaceKey × Int :=
  let p0 := tb.pv v0; let p1 := tb.pv v1; let p2 := tb.pv v2
  let c := min p0 (min p1 p2)
  let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
    sortFace3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
  (⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩, c)

/-- Evaluate a table-independent `SymFaceDesc` under `tb: BndTable301`. -/
def SymFaceDesc.eval (tb : BndTable301) (d : SymFaceDesc) : FaceKey × Int :=
  mkFaceKeyGauge tb d.v0 d.v1 d.v2
    (tb.eLxLe d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j)
    (tb.eLxLe d.ft1S d.ft1O d.e1u d.e1v d.od1)
    (tb.eLxLe d.ft2S d.ft2O d.e2u d.e2v d.od2)

/-- Evaluate a table-independent `SymBndDesc` under `(tb, e1Flag)`. -/
def SymBndDesc.eval (tb : BndTable301) (e1Flag : Nat) (d : SymBndDesc) : BndKeyInt × Int :=
  let pi := tb.pv d.oa; let pj := tb.pv d.ob; let c := min pi pj
  let (lx, le) := tb.eLxLe 4 0 d.oa d.ob 0 d.isCut d.wi d.wj
  let wpi : Int := if e1Flag != 0 then d.wi * (tb.psiMap.find? d.oa).getD 0 else 0
  let wpj : Int := if e1Flag != 0 then d.wj * (tb.psiMap.find? d.ob).getD 0 else 0
  (⟨tb.den, tb.L + c, pi - c, pj - c, lx, le,
    (tb.p1Map.find? d.oa).getD 0, (tb.p1Map.find? d.ob).getD 0,
    (tb.p2Map.find? d.oa).getD 0, (tb.p2Map.find? d.ob).getD 0,
    wpi, wpj, d.isCut⟩, c)

/-- Exact key-and-gauge specification of an emitted term `tm = (fIdxs, bIdxs, piNum)`
against tables `(fList, bList)`. -/
def TermSpecOf (fList : Array FaceKey) (bList : Array BndKeyInt)
    (tm : Array Nat × Array Nat × Int)
    (fks : List (FaceKey × Int)) (bks : List (BndKeyInt × Int)) (basePi : Int) : Prop :=
  tm.1.size = fks.length ∧
  tm.2.1.size = bks.length ∧
  (∀ i (hi : i < fks.length),
    let fi := tm.1.getD i 0
    fi < fList.size ∧ fList.getD fi default = (fks[i]'hi).1) ∧
  (∀ i (hi : i < bks.length),
    let bi := tm.2.1.getD i 0
    bi < bList.size ∧ bList.getD bi default = (bks[i]'hi).1) ∧
  tm.2.2 = basePi + (fks.map Prod.snd).sum - (bks.map Prod.snd).sum

/-- Static configuration invariants preserved throughout `buildItem301RawGraph`. -/
structure TermBuilderCfg (st : TermBuilder301) (cert : K301FullCert) (tb : BndTable301) : Prop where
  collectFalse : st.collectOnly = false
  tbEq : st.tb = tb
  denEq : st.den = tb.den
  e1Eq : st.e1Flag = cert.e1Flag

private theorem array_getD_eq_getElem' {α : Type*} (a : Array α) {i : Nat}
    (hi : i < a.size) (d : α) : a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

private theorem array_push_getD_lt' {α : Type*} (a : Array α) (x d : α)
    {i : Nat} (hi : i < a.size) : (a.push x).getD i d = a.getD i d := by
  rw [array_getD_eq_getElem' (a.push x) (by simp; omega), Array.getElem_push_lt hi,
      array_getD_eq_getElem' a hi]

private theorem array_push_getD_eq' {α : Type*} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  rw [array_getD_eq_getElem' (a.push x) (by simp), Array.getElem_push_eq]

private theorem array_set!_getD_self' {α : Type*} (a : Array α) (i : Nat) (v d : α)
    (hi : i < a.size) : (a.set! i v).getD i d = v := by
  change (a.setIfInBounds i v).getD i d = v
  rw [array_getD_eq_getElem' _ (by simp; exact hi),
      Array.getElem_setIfInBounds_self (h := by simp; exact hi)]

private theorem array_set!_getD_ne' {α : Type*} (a : Array α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (a.set! i v).getD j d = a.getD j d := by
  change (a.setIfInBounds i v).getD j d = a.getD j d
  by_cases hj : j < a.size
  · rw [array_getD_eq_getElem' _ (by simp; exact hj),
        Array.getElem_setIfInBounds_ne (hj := hj) (Ne.symm hne),
        array_getD_eq_getElem' a hj]
  · simp [Array.getD, hj]

theorem TermSpecOf.empty (fList : Array FaceKey) (bList : Array BndKeyInt) (basePi : Int) :
    TermSpecOf fList bList (#[], #[], basePi) [] [] basePi :=
  ⟨rfl, rfl, fun _ hi => by simp at hi, fun _ hi => by simp at hi, by simp⟩

theorem TermSpecOf.mono {s1 s2 : TermBuilder301} {tm : Array Nat × Array Nat × Int}
    {fks : List (FaceKey × Int)} {bks : List (BndKeyInt × Int)} {basePi : Int}
    (hext : TermBuilderExtends s1 s2)
    (h : TermSpecOf s1.fList s1.bList tm fks bks basePi) :
    TermSpecOf s2.fList s2.bList tm fks bks basePi := by
  refine ⟨h.1, h.2.1, fun i hi => ?_, fun i hi => ?_, h.2.2.2.2⟩
  · obtain ⟨hlt, heq⟩ := h.2.2.1 i hi
    exact ⟨lt_of_lt_of_le hlt hext.fLe, (hext.fEq _ hlt).trans heq⟩
  · obtain ⟨hlt, heq⟩ := h.2.2.2.1 i hi
    exact ⟨lt_of_lt_of_le hlt hext.bLe, (hext.bEq _ hlt).trans heq⟩

theorem TermSpecOf.merge {fList : Array FaceKey} {bList : Array BndKeyInt}
    {tm1 tm2 : Array Nat × Array Nat × Int}
    {fks1 fks2 : List (FaceKey × Int)} {bks1 bks2 : List (BndKeyInt × Int)}
    {pi1 pi2 : Int}
    (h1 : TermSpecOf fList bList tm1 fks1 bks1 pi1)
    (h2 : TermSpecOf fList bList tm2 fks2 bks2 pi2) :
    TermSpecOf fList bList (mergeTerm tm1 tm2) (fks1 ++ fks2) (bks1 ++ bks2) (pi1 + pi2) := by
  have h1f : tm1.1.size = fks1.length := h1.1
  have h2f : tm2.1.size = fks2.length := h2.1
  have h1b : tm1.2.1.size = bks1.length := h1.2.1
  have h2b : tm2.2.1.size = bks2.length := h2.2.1
  refine ⟨by simp [mergeTerm, h1f, h2f], by simp [mergeTerm, h1b, h2b], ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_append] at hi
    by_cases hlt : i < fks1.length
    · have hget : (tm1.1 ++ tm2.1).getD i 0 = tm1.1.getD i 0 := by
        rw [array_getD_eq_getElem' (tm1.1 ++ tm2.1) (by simp [h1f, h2f]; omega),
            Array.getElem_append_left (by omega), array_getD_eq_getElem' tm1.1 (by omega)]
      simp only [mergeTerm, hget, List.getElem_append_left hlt]
      exact h1.2.2.1 i hlt
    · have hge : fks1.length ≤ i := Nat.le_of_not_lt hlt
      have hget : (tm1.1 ++ tm2.1).getD i 0 = tm2.1.getD (i - fks1.length) 0 := by
        rw [array_getD_eq_getElem' (tm1.1 ++ tm2.1) (by simp [h1f, h2f]; omega),
            Array.getElem_append_right (by omega),
            array_getD_eq_getElem' tm2.1 (by omega)]
        congr 1; omega
      simp only [mergeTerm, hget, List.getElem_append_right hge]
      exact h2.2.2.1 (i - fks1.length) (by omega)
  · intro i hi
    simp only [List.length_append] at hi
    by_cases hlt : i < bks1.length
    · have hget : (tm1.2.1 ++ tm2.2.1).getD i 0 = tm1.2.1.getD i 0 := by
        rw [array_getD_eq_getElem' (tm1.2.1 ++ tm2.2.1) (by simp [h1b, h2b]; omega),
            Array.getElem_append_left (by omega), array_getD_eq_getElem' tm1.2.1 (by omega)]
      simp only [mergeTerm, hget, List.getElem_append_left hlt]
      exact h1.2.2.2.1 i hlt
    · have hge : bks1.length ≤ i := Nat.le_of_not_lt hlt
      have hget : (tm1.2.1 ++ tm2.2.1).getD i 0 = tm2.2.1.getD (i - bks1.length) 0 := by
        rw [array_getD_eq_getElem' (tm1.2.1 ++ tm2.2.1) (by simp [h1b, h2b]; omega),
            Array.getElem_append_right (by omega),
            array_getD_eq_getElem' tm2.2.1 (by omega)]
        congr 1; omega
      simp only [mergeTerm, hget, List.getElem_append_right hge]
      exact h2.2.2.2.1 (i - bks1.length) (by omega)
  · simp only [mergeTerm, List.map_append, List.sum_append, h1.2.2.2.2, h2.2.2.2.2]
    ring

theorem evalF_termSpec {st : TermBuilder301} {cert : K301FullCert} {tb : BndTable301}
    (hwf : TermBuilderWF st) (hcfg : TermBuilderCfg st cert tb)
    (d : SymFaceDesc) :
    let res := st.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j
      d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2
    TermBuilderWF res.2 ∧ TermBuilderExtends st res.2 ∧ TermBuilderCfg res.2 cert tb ∧
    TermSpecOf res.2.fList res.2.bList res.1 [d.eval tb] [] 0 := by
  have hbase := evalF_wf hwf d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j
    d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2
  dsimp only
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  unfold TermBuilder301.evalF TermBuilder301.regFace
  simp only [hcfg.collectFalse, hcfg.tbEq, hcfg.denEq, Bool.false_eq_true, ↓reduceIte]
  set e0 := tb.eLxLe d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j
  set e1 := tb.eLxLe d.ft1S d.ft1O d.e1u d.e1v d.od1
  set e2 := tb.eLxLe d.ft2S d.ft2O d.e2u d.e2v d.od2
  set p0 := tb.pv d.v0; set p1 := tb.pv d.v1; set p2 := tb.pv d.v2
  set c := min p0 (min p1 p2)
  set s3 := sortFace3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
  set fk : FaceKey := ⟨tb.den, s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.1, s3.2.2.2.2.1,
    s3.2.2.2.2.2.1, s3.2.2.2.2.2.2.1, s3.2.2.2.2.2.2.2.1, s3.2.2.2.2.2.2.2.2⟩
  cases hf : st.fIdxMap.find? fk with
  | some idx =>
    have hidx := k2Map_find?_sound hwf.fMap_wf hf
    refine ⟨hcfg, rfl, rfl, fun i hi => ?_, fun _ hi => by simp at hi,
      by simp [SymFaceDesc.eval, mkFaceKeyGauge, c, p0, p1, p2]⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa [SymFaceDesc.eval, mkFaceKeyGauge, fk, s3, c, p0, p1, p2, e0, e1, e2] using hidx
  | none =>
    refine ⟨⟨rfl, rfl, rfl, hcfg.e1Eq⟩, rfl, rfl, fun i hi => ?_,
      fun _ hi => by simp at hi, by simp [SymFaceDesc.eval, mkFaceKeyGauge, c, p0, p1, p2]⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨by simp, ?_⟩
    have hget0 : (#[st.fList.size], (#[] : Array Nat), c).1.getD 0 0 = st.fList.size := rfl
    rw [hget0, array_push_getD_eq' st.fList fk default]
    rfl

theorem evalB_termSpec {st : TermBuilder301} {cert : K301FullCert} {tb : BndTable301}
    (hwf : TermBuilderWF st) (hcfg : TermBuilderCfg st cert tb)
    (d : SymBndDesc) :
    let res := st.evalB d.oa d.ob d.isCut d.wi d.wj
    TermBuilderWF res.2 ∧ TermBuilderExtends st res.2 ∧ TermBuilderCfg res.2 cert tb ∧
    TermSpecOf res.2.fList res.2.bList res.1 [] [d.eval tb cert.e1Flag] 0 := by
  have hbase := evalB_wf hwf d.oa d.ob d.isCut d.wi d.wj
  dsimp only
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  unfold TermBuilder301.evalB
  simp only [hcfg.collectFalse, hcfg.tbEq, hcfg.denEq, hcfg.e1Eq, Bool.false_eq_true, ↓reduceIte]
  set pi := tb.pv d.oa; set pj := tb.pv d.ob; set c := min pi pj
  set el := tb.eLxLe 4 0 d.oa d.ob 0 d.isCut d.wi d.wj
  set wpi : Int := if cert.e1Flag != 0 then d.wi * (tb.psiMap.find? d.oa).getD 0 else 0
  set wpj : Int := if cert.e1Flag != 0 then d.wj * (tb.psiMap.find? d.ob).getD 0 else 0
  set bk : BndKeyInt :=
    ⟨tb.den, tb.L + c, pi - c, pj - c, el.1, el.2,
     (tb.p1Map.find? d.oa).getD 0, (tb.p1Map.find? d.ob).getD 0,
     (tb.p2Map.find? d.oa).getD 0, (tb.p2Map.find? d.ob).getD 0,
     wpi, wpj, d.isCut⟩
  cases hb : st.bIdxMap.find? bk with
  | some idx =>
    have hidx := k2Map_find?_sound hwf.bMap_wf hb
    refine ⟨hcfg, rfl, rfl, fun _ hi => by simp at hi, fun i hi => ?_,
      by simp [SymBndDesc.eval, c, pi, pj]⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa [SymBndDesc.eval, bk, el, wpi, wpj, c, pi, pj] using hidx
  | none =>
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
      fun _ hi => by simp at hi, fun i hi => ?_, by simp [SymBndDesc.eval, c, pi, pj]⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨by simp, ?_⟩
    have hget0 : ((#[] : Array Nat), #[st.bList.size], -c).2.1.getD 0 0 = st.bList.size := rfl
    rw [hget0, array_push_getD_eq' st.bList bk default]
    rfl

/-! ### Pure Table-Independent Symbolic Emitters Matching `buildItem301RawGraph` -/

def dddSymDescs (meta_ : SkelMeta301) (sk : Skel301) : List SymFaceDesc :=
  sk.dddEdgeNbrs.toList.map fun (d0, d1, d2, f12, f20, f01) =>
    let v0 := meta_.dv.getD d0 default
    let v1 := meta_.dv.getD d1 default
    let v2 := meta_.dv.getD d2 default
    ⟨v0, v1, v2, 1, f12, v1, v2, 0, false, 0, 0, 1, f20, v2, v0, 0, 1, f01, v0, v1, 0⟩

def sddSymDescs (meta_ : SkelMeta301) (sk : Skel301) (i : Nat) (vsi : V301) : List SymFaceDesc :=
  (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dvi, fd, fsv, fsu) =>
    let vu := meta_.dv.getD du default
    let vv := meta_.dv.getD dvi default
    ⟨vsi, vu, vv, 3, fd, vu, vv, 0, false, 0, 0, 3, fsv, vv, vsi, 0, 3, fsu, vsi, vu, 0⟩

def dssSymDesc (meta_ : SkelMeta301) (sk : Skel301) (u : Nat)
    (vsi vsn : V301) (ftOpp : Nat) : SymFaceDesc :=
  let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
  let rs := sk.dssRightIsSdd.getD u false
  let ls := sk.dssLeftIsSdd.getD u false
  ⟨vsi, vsn, dvj,
    2, if rs then 3 else 2, vsn, dvj, meta_.dssOdR.getD u 0, false, 0, 0,
    2, if ls then 3 else 2, dvj, vsi, meta_.dssOdL.getD u 0,
    2, ftOpp, vsi, vsn, 0⟩

def earSymDescs (meta_ : SkelMeta301) (sk : Skel301) (rep : Nat)
    (vsu vsm vsv : V301) : List SymFaceDesc :=
  [dssSymDesc meta_ sk rep vsu vsv 6,
   ⟨vsu, vsm, vsv, 6, 5, vsm, vsv, 0, false, 0, 0, 6, 2, vsv, vsu, 0, 6, 5, vsu, vsm, 0⟩]

def linkORB301 (meta_ : SkelMeta301) (iCur : Nat) (sc sn : Nat × Nat)
    (isCapCur isCapNxt : Bool) (capORPos : Int) (hasCur : Bool) : V301 :=
  let (gi, ti) := sc; let (gn, tn) := sn
  let rIsCap := (isCapCur || isCapNxt) && !(isCapCur && !isCapNxt && gn == 1)
  if gi == 0 then meta_.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
  else if gn == 0 then meta_.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
  else meta_.o4 (if hasCur then iCur else 0) (if gi ≥ 2 then 1 else 0) (if gn ≥ 2 then 1 else 0) rIsCap capORPos

def linkBefDesc301 (meta_ : SkelMeta301) (gMode iPrev iCur : Nat) (vsi : V301)
    (sc : Nat × Nat) (oRB : V301) (isCapPrev isCapCur : Bool)
    (capOLPos capSideCur : Int) (hasPrev hasCur : Bool) :
    List (V301 × V301 × V301 × Nat × Nat) :=
  let (gi, ti) := sc
  if gi == 1 then
    let oLB :=
      if gMode == 0 then
        if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
        else meta_.oWide 0 0
      else if gMode == 2 then
        meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
      else
        if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur) capOLPos
        else meta_.oWide (Int.ofNat (ti - 2)) 0
    [(vsi, oLB, oRB, 5, 5)]
  else if gi ≥ 2 then
    let mids := (List.range (gi - 1)).map fun m =>
      meta_.o3 (if hasCur then iCur else 0) (if m > 0 then 1 else 0) (if m < gi - 2 then 1 else 0) isCapCur capSideCur
    let inner := (List.range (gi - 2)).map fun k =>
      let m := k + 1
      (vsi, mids.getD (m - 1) default, mids.getD m default, 4, 4)
    inner ++ [(vsi, mids.getD (gi - 2) default, oRB, 5, 4)]
  else []

def linkAftDesc301 (meta_ : SkelMeta301) (iNxt : Nat) (vsn : V301)
    (sn : Nat × Nat) (oRB : V301) (isCapNxt : Bool) (capSideNxt : Int) (hasNxt : Bool) :
    List (V301 × V301 × V301 × Nat × Nat) :=
  let (gn, _) := sn
  if gn ≥ 2 then
    let o3f := meta_.o3 (if hasNxt then iNxt else 0) 0 (if gn ≥ 3 then 1 else 0) isCapNxt capSideNxt
    [(vsn, oRB, o3f, 4, 5)]
  else []

def linkRunDescs (psiMode : Nat) (desc : List (V301 × V301 × V301 × Nat × Nat))
    (moves : List (Bool × Int × Int)) (cv : List Int) :
    List SymFaceDesc × List SymBndDesc :=
  ((List.zip desc moves).zipIdx.map fun (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
    let oak := oWithCut301 psiMode oaB (cv.getD idx 0)
    let obk := oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
    ⟨vsk, oak, obk, 4, 0, oak, obk, 0, ic, wi, wj, 4, ftr, obk, vsk, 0, 4, ftl, vsk, oak, 0⟩,
   (List.zip desc moves).zipIdx.map fun (((_, oaB, obB, _, _), (ic, wi, wj)), idx) =>
    let oak := oWithCut301 psiMode oaB (cv.getD idx 0)
    let obk := oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
    ⟨oak, obk, ic, wi, wj⟩)

def linkSymDescs (meta_ : SkelMeta301) (psiMode gMode : Nat)
    (iPrev iCur iNxt : Nat) (vsi vsn : V301) (sc sn : Nat × Nat) (ftIn : Nat)
    (isCapPrev isCapCur isCapNxt : Bool) (capOLPos capORPos capSideCur capSideNxt : Int)
    (hasPrev hasCur hasNxt : Bool)
    (psIn psOr : Bool × Nat) (mBef mAft : List (Bool × Int × Int)) :
    List SymFaceDesc × List SymBndDesc :=
  let oRB := linkORB301 meta_ iCur sc sn isCapCur isCapNxt capORPos hasCur
  let befDesc := linkBefDesc301 meta_ gMode iPrev iCur vsi sc oRB isCapPrev isCapCur capOLPos capSideCur hasPrev hasCur
  let aftDesc := linkAftDesc301 meta_ iNxt vsn sn oRB isCapNxt capSideNxt hasNxt
  let cvBef := vertexCutFlags301 psiMode psIn mBef
  let cvAft := vertexCutFlags301 psiMode psOr mAft
  let oR := oWithCut301 psiMode oRB (cutVOf301 psOr.2)
  let tf0 : SymFaceDesc :=
    ⟨vsi, oR, vsn,
      5, if sn.1 ≥ 1 then 4 else 5, oR, vsn, 0, false, 0, 0,
      5, ftIn, vsn, vsi, 0,
      5, if sc.1 ≥ 1 then 4 else 5, vsi, oR, 0⟩
  let (fBef, bBef) := linkRunDescs psiMode befDesc mBef cvBef
  let (fAft, bAft) := linkRunDescs psiMode aftDesc mAft cvAft
  (tf0 :: (fBef ++ fAft), bBef ++ bAft)

/-- Pure table-independent symbolic descriptors `(faces, bnds)` for one ordinary step. -/
def ordStepSymDescs (sk : Skel301) (modeId psiMode : Nat)
    (pPrev pCur pNxt : Nat) (sc sn : Nat × Nat)
    (psIn psOr : Bool × Nat) (mBef mAft : List (Bool × Int × Int))
    (earOpt : Option (Nat × Nat)) : List SymFaceDesc × List SymBndDesc :=
  let meta_ := mkSkelMeta301 sk modeId
  let vsi := meta_.sv pCur sc.1
  let vsn := meta_.sv pNxt sn.1
  let isEarStep := meta_.earFu.contains pCur || meta_.earFm.contains pCur
  let fSdd := sddSymDescs meta_ sk pCur vsi
  let fDss :=
    if isEarStep then []
    else match meta_.dssAtFull.getD pCur none with
      | none => []
      | some u => [dssSymDesc meta_ sk u vsi vsn 5]
  let (fLk, bLk) := linkSymDescs meta_ psiMode modeId
    pPrev pCur pNxt vsi vsn sc sn (meta_.ssoInnerFt.getD pCur 2)
    false false false 0 0 0 0 true true true psIn psOr mBef mAft
  let fEar :=
    match earOpt with
    | none => []
    | some (rep, gf) => earSymDescs meta_ sk rep (meta_.sv pPrev gf) vsi vsn
  (fSdd ++ fDss ++ fLk ++ fEar, bLk)

/-- Pure table-independent symbolic descriptors `(faces, bnds)` for one single-`C6` cap step. -/
def capStepSymDescs (sk : Skel301) (modeId : Nat)
    (pPrev pCur pNxt : Nat) (sc sA sB sn : Nat × Nat) (diag : Nat) :
    List SymFaceDesc × List SymBndDesc :=
  let meta_ := mkSkelMeta301 sk modeId
  let vsi := meta_.sv pCur sc.1
  let vsn := meta_.sv pNxt sn.1
  let vA := meta_.svCap 1 sA.1 diag
  let vB := meta_.svCap 2 sB.1 diag
  let fSdd := sddSymDescs meta_ sk pCur vsi
  let fDss := [dssSymDesc meta_ sk pCur vsi vsn 6]
  let fSss : List SymFaceDesc :=
    if diag == 0 then
      [⟨vsi, vB, vsn, 6, 5, vB, vsn, 0, false, 0, 0, 6, 2, vsn, vsi, 0, 6, 6, vsi, vB, 0⟩,
       ⟨vsi, vA, vB, 6, 5, vA, vB, 0, false, 0, 0, 6, 6, vB, vsi, 0, 6, 5, vsi, vA, 0⟩]
    else
      [⟨vsi, vA, vsn, 6, 6, vA, vsn, 0, false, 0, 0, 6, 2, vsn, vsi, 0, 6, 5, vsi, vA, 0⟩,
       ⟨vA, vB, vsn, 6, 5, vB, vsn, 0, false, 0, 0, 6, 6, vsn, vA, 0, 6, 5, vA, vB, 0⟩]
  let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
  let (fL1, bL1) := linkSymDescs meta_ 0 modeId pPrev pCur 0 vsi vA sc sA 6
    false false true 0 1 0 1 true true false (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sA.1))
  let (fL2, bL2) := linkSymDescs meta_ 0 modeId pCur 0 0 vA vB sA sB 6
    false true true 1 2 1 2 true false false (false, 0) (false, 0) (m0 (befEdgeCount sA.1)) (m0 (aftEdgeCount sB.1))
  let (fL3, bL3) := linkSymDescs meta_ 0 modeId 0 pCur pNxt vB vsn sB sn 6
    true true false 2 3 2 0 false true true (false, 0) (false, 0) (m0 (befEdgeCount sB.1)) (m0 (aftEdgeCount sn.1))
  (fSdd ++ fDss ++ fSss ++ fL1 ++ fL2 ++ fL3, bL1 ++ bL2 ++ bL3)

/-! ### Step-by-Step `TermSpecOf` Proofs Through `buildItem301RawGraph` -/

private theorem dddStep301_termSpec (cert : K301FullCert) (meta_ : SkelMeta301) (tb : BndTable301) :
    ∀ (L : List (Nat × Nat × Nat × Nat × Nat × Nat))
      (tm0 : Array Nat × Array Nat × Int) (s0 : TermBuilder301)
      (fks0 : List (FaceKey × Int)) (basePi : Int),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      TermSpecOf s0.fList s0.bList tm0 fks0 [] basePi →
      let out := L.foldl (dddStep301 meta_) (tm0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      TermSpecOf out.2.fList out.2.bList out.1
        (fks0 ++ (L.map fun (d0, d1, d2, f12, f20, f01) =>
          let v0 := meta_.dv.getD d0 default
          let v1 := meta_.dv.getD d1 default
          let v2 := meta_.dv.getD d2 default
          (⟨v0, v1, v2, 1, f12, v1, v2, 0, false, 0, 0, 1, f20, v2, v0, 0, 1, f01, v0, v1, 0⟩ : SymFaceDesc).eval tb))
        [] basePi := by
  intro L
  induction L with
  | nil =>
    intro tm0 s0 fks0 basePi hwf hcfg htm
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, by simpa using htm⟩
  | cons x rest ih =>
    intro tm0 s0 fks0 basePi hwf hcfg htm
    rcases x with ⟨d0, d1, d2, f12, f20, f01⟩
    simp only [List.foldl_cons, dddStep301]
    let d : SymFaceDesc :=
      ⟨meta_.dv.getD d0 default, meta_.dv.getD d1 default, meta_.dv.getD d2 default,
       1, f12, meta_.dv.getD d1 default, meta_.dv.getD d2 default, 0, false, 0, 0,
       1, f20, meta_.dv.getD d2 default, meta_.dv.getD d0 default, 0,
       1, f01, meta_.dv.getD d0 default, meta_.dv.getD d1 default, 0⟩
    have hf := evalF_termSpec hwf hcfg d
    have hm := TermSpecOf.merge (TermSpecOf.mono hf.2.1 htm) hf.2.2.2
    simp only [add_zero, List.append_nil] at hm
    have hrec := ih _ _ _ basePi hf.1 hf.2.2.1 hm
    exact ⟨hrec.1, termBuilderExtends_trans hf.2.1 hrec.2.1, hrec.2.2.1,
      by simpa [List.append_assoc, d] using hrec.2.2.2⟩

private theorem sddFaceStep301_termSpec (cert : K301FullCert) (meta_ : SkelMeta301)
    (tb : BndTable301) (vsi : V301) :
    ∀ (L : List (Nat × Nat × Nat × Nat × Nat))
      (tm0 : Array Nat × Array Nat × Int) (s0 : TermBuilder301)
      (fks0 : List (FaceKey × Int)) (basePi : Int),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      TermSpecOf s0.fList s0.bList tm0 fks0 [] basePi →
      let out := L.foldl (sddFaceStep301 meta_ vsi) (tm0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      TermSpecOf out.2.fList out.2.bList out.1
        (fks0 ++ (L.map fun (du, dvi, fd, fsv, fsu) =>
          let vu := meta_.dv.getD du default
          let vv := meta_.dv.getD dvi default
          (⟨vsi, vu, vv, 3, fd, vu, vv, 0, false, 0, 0, 3, fsv, vv, vsi, 0, 3, fsu, vsi, vu, 0⟩ : SymFaceDesc).eval tb))
        [] basePi := by
  intro L
  induction L with
  | nil =>
    intro tm0 s0 fks0 basePi hwf hcfg htm
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, by simpa using htm⟩
  | cons x rest ih =>
    intro tm0 s0 fks0 basePi hwf hcfg htm
    rcases x with ⟨du, dvi, fd, fsv, fsu⟩
    simp only [List.foldl_cons, sddFaceStep301]
    let d : SymFaceDesc :=
      ⟨vsi, meta_.dv.getD du default, meta_.dv.getD dvi default,
       3, fd, meta_.dv.getD du default, meta_.dv.getD dvi default, 0, false, 0, 0,
       3, fsv, meta_.dv.getD dvi default, vsi, 0,
       3, fsu, vsi, meta_.dv.getD du default, 0⟩
    have hf := evalF_termSpec hwf hcfg d
    have hm := TermSpecOf.merge (TermSpecOf.mono hf.2.1 htm) hf.2.2.2
    simp only [add_zero, List.append_nil] at hm
    have hrec := ih _ _ _ basePi hf.1 hf.2.2.1 hm
    exact ⟨hrec.1, termBuilderExtends_trans hf.2.1 hrec.2.1, hrec.2.2.1,
      by simpa [List.append_assoc, d] using hrec.2.2.2⟩

private theorem nodeSddInnerStep_termSpec (cert : K301FullCert) (sk : Skel301)
    (meta_ : SkelMeta301) (tb : BndTable301) (gLo : Nat) (allow : Nat → Nat → Bool) (i : Nat) :
    ∀ (n : Nat) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      let out := (List.range n).foldl (nodeSddInnerStep sk meta_ tb gLo allow i) (#[], s0)
      out.1.size = n ∧ TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      TermBuilderCfg out.2 cert tb ∧
      ∀ g < n,
        if g < gLo || !allow i g then out.1.getD g none = none
        else ∃ tm, out.1.getD g none = some tm ∧
          TermSpecOf out.2.fList out.2.bList tm
            ((sddSymDescs meta_ sk i (meta_.sv i g)).map (SymFaceDesc.eval tb)) []
            (-2 * tb.pv (meta_.sv i g)) := by
  intro n
  induction n with
  | zero =>
    intro s0 hwf hcfg
    exact ⟨rfl, hwf, termBuilderExtends_refl s0, hcfg, fun _ hg => by omega⟩
  | succ k ih =>
    intro s0 hwf hcfg
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hsz, hwf1, hext1, hcfg1, hall1⟩ := ih s0 hwf hcfg
    generalize hPrev : (List.range k).foldl (nodeSddInnerStep sk meta_ tb gLo allow i) (#[], s0) = prev at hsz hwf1 hext1 hcfg1 hall1 ⊢
    rcases prev with ⟨rw0, s1⟩
    dsimp only at hsz hwf1 hext1 hcfg1 hall1
    by_cases hskip : (decide (k < gLo) || !allow i k) = true
    · have hst : nodeSddInnerStep sk meta_ tb gLo allow i (rw0, s1) k = (rw0.push none, s1) := by
        unfold nodeSddInnerStep; simp only [hskip, ↓reduceIte]
      rw [hst]
      refine ⟨by simp [hsz], hwf1, hext1, hcfg1, fun g hg => ?_⟩
      by_cases hgk : g < k
      · rw [array_push_getD_lt' rw0 none none (by omega)]
        exact hall1 g hgk
      · have rfl_g : g = k := by omega
        subst rfl_g
        have hpush : (rw0.push none).getD g none = none := by
          rw [← hsz]; exact array_push_getD_eq' rw0 none none
        simp [hskip, hpush]
    · have hskipf : (decide (k < gLo) || !allow i k) = false := Bool.eq_false_iff.mpr hskip
      set vsi := meta_.sv i k
      set sub := (sk.sddEdgeNbrs.getD i #[]).foldl (sddFaceStep301 meta_ vsi) ((#[], #[], -2 * tb.pv vsi), s1)
      have hst : nodeSddInnerStep sk meta_ tb gLo allow i (rw0, s1) k = (rw0.push (some sub.1), sub.2) := by
        unfold nodeSddInnerStep; simp only [hskipf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have hsub : TermBuilderWF sub.2 ∧ TermBuilderExtends s1 sub.2 ∧ TermBuilderCfg sub.2 cert tb ∧
          TermSpecOf sub.2.fList sub.2.bList sub.1
            ((sddSymDescs meta_ sk i vsi).map (SymFaceDesc.eval tb)) [] (-2 * tb.pv vsi) := by
        have h := sddFaceStep301_termSpec cert meta_ tb vsi (sk.sddEdgeNbrs.getD i #[]).toList
          (#[], #[], -2 * tb.pv vsi) s1 [] (-2 * tb.pv vsi) hwf1 hcfg1 (TermSpecOf.empty _ _ _)
        rw [Array.foldl_toList] at h
        refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        have hF : [] ++ (sk.sddEdgeNbrs.getD i #[]).toList.map
            (fun (du, dvi, fd, fsv, fsu) =>
              let vu := meta_.dv.getD du default
              let vv := meta_.dv.getD dvi default
              (⟨vsi, vu, vv, 3, fd, vu, vv, 0, false, 0, 0, 3, fsv, vv, vsi, 0, 3, fsu, vsi, vu, 0⟩ : SymFaceDesc).eval tb) =
            (sddSymDescs meta_ sk i vsi).map (SymFaceDesc.eval tb) := by
          simp [sddSymDescs, List.map_map]
        rw [hF] at h
        exact h.2.2.2
      refine ⟨by simp [hsz], hsub.1, termBuilderExtends_trans hext1 hsub.2.1, hsub.2.2.1, fun g hg => ?_⟩
      by_cases hgk : g < k
      · rw [array_push_getD_lt' rw0 (some sub.1) none (by omega)]
        have hp := hall1 g hgk
        split_ifs at hp ⊢
        · exact hp
        · obtain ⟨tm, htm, hsp⟩ := hp
          exact ⟨tm, htm, TermSpecOf.mono hsub.2.1 hsp⟩
      · have rfl_g : g = k := by omega
        subst rfl_g
        have hpush : (rw0.push (some sub.1)).getD g none = some sub.1 := by
          rw [← hsz]; exact array_push_getD_eq' rw0 (some sub.1) none
        simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sub.1, hpush, hsub.2.2.2⟩

private theorem nodeSddOuterStep_termSpec (cert : K301FullCert) (sk : Skel301)
    (meta_ : SkelMeta301) (tb : BndTable301) (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) :
    ∀ (n : Nat) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      let out := (List.range n).foldl (nodeSddOuterStep sk meta_ tb gLo gMaxAll allow) (#[], s0)
      out.1.size = n ∧ TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      TermBuilderCfg out.2 cert tb ∧
      ∀ i < n, ∀ g ≤ gMaxAll, gLo ≤ g → allow i g = true →
        ∃ tm, (out.1.getD i #[]).getD g none = some tm ∧
          TermSpecOf out.2.fList out.2.bList tm
            ((sddSymDescs meta_ sk i (meta_.sv i g)).map (SymFaceDesc.eval tb)) []
            (-2 * tb.pv (meta_.sv i g)) := by
  intro n
  induction n with
  | zero =>
    intro s0 hwf hcfg
    exact ⟨rfl, hwf, termBuilderExtends_refl s0, hcfg, fun _ hi => by omega⟩
  | succ k ih =>
    intro s0 hwf hcfg
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hsz, hwf1, hext1, hcfg1, hall1⟩ := ih s0 hwf hcfg
    generalize hPrev : (List.range k).foldl (nodeSddOuterStep sk meta_ tb gLo gMaxAll allow) (#[], s0) = prev at hsz hwf1 hext1 hcfg1 hall1 ⊢
    rcases prev with ⟨arr0, s1⟩
    dsimp only at hsz hwf1 hext1 hcfg1 hall1
    simp only [nodeSddOuterStep]
    have hrow := nodeSddInnerStep_termSpec cert sk meta_ tb gLo allow k (gMaxAll + 1) s1 hwf1 hcfg1
    generalize hRowEq : (List.range (gMaxAll + 1)).foldl (nodeSddInnerStep sk meta_ tb gLo allow k) (#[], s1) = rowRes at hrow ⊢
    rcases rowRes with ⟨rwK, s2⟩
    refine ⟨by simp [hsz], hrow.2.1, termBuilderExtends_trans hext1 hrow.2.2.1, hrow.2.2.2.1, ?_⟩
    intro i hi g hg hlo hall
    by_cases hik : i < k
    · rw [array_push_getD_lt' arr0 rwK #[] (by omega)]
      obtain ⟨tm, htm, hsp⟩ := hall1 i hik g hg hlo hall
      exact ⟨tm, htm, TermSpecOf.mono hrow.2.2.1 hsp⟩
    · have rfl_i : i = k := by omega
      subst rfl_i
      have hpush : (arr0.push rwK).getD i #[] = rwK := by
        rw [← hsz]; exact array_push_getD_eq' arr0 rwK #[]
      rw [hpush]
      have hg' := hrow.2.2.2.2 g (by omega)
      have hnskip : (decide (g < gLo) || !allow i g) = false := by
        simp [hall, show ¬ g < gLo by omega]
      simpa only [hnskip, Bool.false_eq_true, ↓reduceIte] using hg'

private theorem earGvStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo : Nat) (allow : Nat → Nat → Bool)
    (rep fv : Nat) (gf gm : Nat) (vsu vsm : V301) :
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    ∀ (L : List Nat) (e0 : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      let out := L.foldl (earGvStep meta_ gLo allow rep fv dvj rs ls gf gm vsu vsm) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ x ∈ e0, x ∈ out.1) ∧
      (∀ x ∈ out.1, x ∈ e0 ∨
        (x.1 = gf ∧ x.2.1 = gm ∧
         TermSpecOf out.2.fList out.2.bList x.2.2.2
           ((earSymDescs meta_ sk rep vsu vsm (meta_.sv fv x.2.2.1)).map (SymFaceDesc.eval tb)) [] 0)) ∧
      (∀ gv ∈ L, gLo ≤ gv → allow fv gv = true →
        ∃ ect, (gf, gm, gv, ect) ∈ out.1 ∧
          TermSpecOf out.2.fList out.2.bList ect
            ((earSymDescs meta_ sk rep vsu vsm (meta_.sv fv gv)).map (SymFaceDesc.eval tb)) [] 0) := by
  intro dvj rs ls L
  induction L with
  | nil =>
    intro e0 s0 hwf hcfg
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h, fun _ h => Or.inl h, fun _ h => by cases h⟩
  | cons gv rest ih =>
    intro e0 s0 hwf hcfg
    simp only [List.foldl_cons]
    by_cases hbad : (decide (gv < gLo) || !allow fv gv) = true
    · have hst : earGvStep meta_ gLo allow rep fv dvj rs ls gf gm vsu vsm (e0, s0) gv = (e0, s0) := by
        unfold earGvStep; simp only [hbad, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hwf hcfg
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
      intro gv' hgv' hlo hall
      simp only [List.mem_cons] at hgv'
      rcases hgv' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hall] at hbad
        rcases hbad with hlt | hf; omega; exact Bool.noConfusion hf
      · exact hrec.2.2.2.2.2 gv' hrm hlo hall
    · have hbadf : (decide (gv < gLo) || !allow fv gv) = false := Bool.eq_false_iff.mpr hbad
      set vsv := meta_.sv fv gv
      let d1 : SymFaceDesc := dssSymDesc meta_ sk rep vsu vsv 6
      let d2 : SymFaceDesc := ⟨vsu, vsm, vsv, 6, 5, vsm, vsv, 0, false, 0, 0, 6, 2, vsv, vsu, 0, 6, 5, vsu, vsm, 0⟩
      set r1 := s0.evalF vsu vsv dvj
        2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
        2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
        2 6 vsu vsv 0
      set r2 := r1.2.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
      have hst : earGvStep meta_ gLo allow rep fv dvj rs ls gf gm vsu vsm (e0, s0) gv =
          ((gf, gm, gv, mergeTerm r1.1 r2.1) :: e0, r2.2) := by
        unfold earGvStep; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have h1 := evalF_termSpec hwf hcfg d1
      have h2 := evalF_termSpec h1.1 h1.2.2.1 d2
      have hext := termBuilderExtends_trans h1.2.1 h2.2.1
      have hmt : TermSpecOf r2.2.fList r2.2.bList (mergeTerm r1.1 r2.1)
          ((earSymDescs meta_ sk rep vsu vsm vsv).map (SymFaceDesc.eval tb)) [] 0 := by
        have hm := TermSpecOf.merge (TermSpecOf.mono h2.2.1 h1.2.2.2) h2.2.2.2
        simp only [List.append_nil, add_zero] at hm
        exact hm
      have hrec := ih ((gf, gm, gv, mergeTerm r1.1 r2.1) :: e0) r2.2 h2.1 h2.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hext hrec.2.1, hrec.2.2.1,
        fun x hx => hrec.2.2.2.1 x (List.mem_cons_of_mem _ hx), ?_, ?_⟩
      · intro x hx
        rcases hrec.2.2.2.2.1 x hx with hin | hnew
        · simp only [List.mem_cons] at hin
          rcases hin with rfl | hrm
          · exact Or.inr ⟨rfl, rfl, TermSpecOf.mono hrec.2.1 hmt⟩
          · exact Or.inl hrm
        · exact Or.inr hnew
      · intro gv' hgv' hlo hall
        simp only [List.mem_cons] at hgv'
        rcases hgv' with rfl | hrm
        · exact ⟨mergeTerm r1.1 r2.1, hrec.2.2.2.1 _ List.mem_cons_self,
            TermSpecOf.mono hrec.2.1 hmt⟩
        · exact hrec.2.2.2.2.2 gv' hrm hlo hall

private theorem earGmStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo : Nat) (allow : Nat → Nat → Bool)
    (rep fm fv : Nat) (gf : Nat) (vsu : V301) :
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    ∀ (L : List Nat) (e0 : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      let out := L.foldl (earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf vsu) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ x ∈ e0, x ∈ out.1) ∧
      (∀ x ∈ out.1, x ∈ e0 ∨
        (x.1 = gf ∧
         TermSpecOf out.2.fList out.2.bList x.2.2.2
           ((earSymDescs meta_ sk rep vsu (meta_.sv fm x.2.1) (meta_.sv fv x.2.2.1)).map
             (SymFaceDesc.eval tb)) [] 0)) ∧
      (∀ gm0 ∈ L, allow fm (gm0 + 1) = true →
        ∀ gv, gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
          ∃ ect, (gf, gm0 + 1, gv, ect) ∈ out.1 ∧
            TermSpecOf out.2.fList out.2.bList ect
              ((earSymDescs meta_ sk rep vsu (meta_.sv fm (gm0 + 1)) (meta_.sv fv gv)).map
                (SymFaceDesc.eval tb)) [] 0) := by
  intro dvj rs ls L
  induction L with
  | nil =>
    intro e0 s0 hwf hcfg
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h, fun _ h => Or.inl h, fun _ h => by cases h⟩
  | cons gm0 rest ih =>
    intro e0 s0 hwf hcfg
    simp only [List.foldl_cons]
    by_cases hskip : allow fm (gm0 + 1) = true
    · set gvres := (List.range (cert.gmc + 1)).foldl
        (earGvStep meta_ gLo allow rep fv dvj rs ls gf (gm0 + 1) vsu (meta_.sv fm (gm0 + 1))) (e0, s0)
      have hst : earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf vsu (e0, s0) gm0 = gvres := by
        unfold earGmStep; simp only [hskip, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have hgv := earGvStep_termSpec cert sk meta_ tb gLo allow rep fv gf (gm0 + 1) vsu (meta_.sv fm (gm0 + 1))
        (List.range (cert.gmc + 1)) e0 s0 hwf hcfg
      have hrec := ih gvres.1 gvres.2 hgv.1 hgv.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hgv.2.1 hrec.2.1, hrec.2.2.1,
        fun x hx => hrec.2.2.2.1 x (hgv.2.2.2.1 x hx), ?_, ?_⟩
      · intro x hx
        rcases hrec.2.2.2.2.1 x hx with hin | hnew
        · rcases hgv.2.2.2.2.1 x hin with he0 | ⟨h1, h2, hsp⟩
          · exact Or.inl he0
          · exact Or.inr ⟨h1, by rw [h2]; exact TermSpecOf.mono hrec.2.1 hsp⟩
        · exact Or.inr hnew
      · intro gm' hgm' hall gv hlo hhi hallv
        simp only [List.mem_cons] at hgm'
        rcases hgm' with rfl | hrm
        · obtain ⟨ect, hect, hsp⟩ := hgv.2.2.2.2.2 gv (List.mem_range.mpr (by omega)) hlo hallv
          exact ⟨ect, hrec.2.2.2.1 _ hect, TermSpecOf.mono hrec.2.1 hsp⟩
        · exact hrec.2.2.2.2.2 gm' hrm hall gv hlo hhi hallv
    · have hskipf : allow fm (gm0 + 1) = false := Bool.eq_false_iff.mpr hskip
      have hst : earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf vsu (e0, s0) gm0 = (e0, s0) := by
        unfold earGmStep; simp only [hskipf, Bool.not_false, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hwf hcfg
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
      intro gm' hgm' hall gv hlo hhi hallv
      simp only [List.mem_cons] at hgm'
      rcases hgm' with rfl | hrm
      · rw [hskipf] at hall; exact Bool.noConfusion hall
      · exact hrec.2.2.2.2.2 gm' hrm hall gv hlo hhi hallv

private theorem earGfStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo : Nat) (allow : Nat → Nat → Bool)
    (rep fu fm fv : Nat) :
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    ∀ (L : List Nat) (e0 : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      let out := L.foldl (earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ x ∈ e0, x ∈ out.1) ∧
      (∀ x ∈ out.1, x ∈ e0 ∨
        TermSpecOf out.2.fList out.2.bList x.2.2.2
          ((earSymDescs meta_ sk rep (meta_.sv fu x.1) (meta_.sv fm x.2.1) (meta_.sv fv x.2.2.1)).map
            (SymFaceDesc.eval tb)) [] 0) ∧
      (∀ gf ∈ L, gLo ≤ gf → allow fu gf = true →
        ∀ gm, 1 ≤ gm → gm ≤ cert.gmt → allow fm gm = true →
          ∀ gv, gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
            ∃ ect, (gf, gm, gv, ect) ∈ out.1 ∧
              TermSpecOf out.2.fList out.2.bList ect
                ((earSymDescs meta_ sk rep (meta_.sv fu gf) (meta_.sv fm gm) (meta_.sv fv gv)).map
                  (SymFaceDesc.eval tb)) [] 0) := by
  intro dvj rs ls L
  induction L with
  | nil =>
    intro e0 s0 hwf hcfg
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h, fun _ h => Or.inl h, fun _ h => by cases h⟩
  | cons gf rest ih =>
    intro e0 s0 hwf hcfg
    simp only [List.foldl_cons]
    by_cases hbad : (decide (gf < gLo) || !allow fu gf) = true
    · have hst : earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls (e0, s0) gf = (e0, s0) := by
        unfold earGfStep; simp only [hbad, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hwf hcfg
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
      intro gf' hgf' hlo hall gm h1 hhi hallm gv hlov hhiv hallv
      simp only [List.mem_cons] at hgf'
      rcases hgf' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hall] at hbad
        rcases hbad with hlt | hf; omega; exact Bool.noConfusion hf
      · exact hrec.2.2.2.2.2 gf' hrm hlo hall gm h1 hhi hallm gv hlov hhiv hallv
    · have hbadf : (decide (gf < gLo) || !allow fu gf) = false := Bool.eq_false_iff.mpr hbad
      set gmres := (List.range cert.gmt).foldl
        (earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf (meta_.sv fu gf)) (e0, s0)
      have hst : earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls (e0, s0) gf = gmres := by
        unfold earGfStep; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have hgm := earGmStep_termSpec cert sk meta_ tb gLo allow rep fm fv gf (meta_.sv fu gf)
        (List.range cert.gmt) e0 s0 hwf hcfg
      have hrec := ih gmres.1 gmres.2 hgm.1 hgm.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hgm.2.1 hrec.2.1, hrec.2.2.1,
        fun x hx => hrec.2.2.2.1 x (hgm.2.2.2.1 x hx), ?_, ?_⟩
      · intro x hx
        rcases hrec.2.2.2.2.1 x hx with hin | hnew
        · rcases hgm.2.2.2.2.1 x hin with he0 | ⟨h1, hsp⟩
          · exact Or.inl he0
          · exact Or.inr (by rw [h1]; exact TermSpecOf.mono hrec.2.1 hsp)
        · exact Or.inr hnew
      · intro gf' hgf' hlo hall gm h1 hhi hallm gv hlov hhiv hallv
        simp only [List.mem_cons] at hgf'
        rcases hgf' with rfl | hrm
        · have hgmEq : gm - 1 + 1 = gm := by omega
          obtain ⟨ect, hect, hsp⟩ := hgm.2.2.2.2.2 (gm - 1) (List.mem_range.mpr (by omega))
            (by rwa [hgmEq]) gv hlov hhiv hallv
          rw [hgmEq] at hect hsp
          exact ⟨ect, hrec.2.2.2.1 _ hect, TermSpecOf.mono hrec.2.1 hsp⟩
        · exact hrec.2.2.2.2.2 gf' hrm hlo hall gm h1 hhi hallm gv hlov hhiv hallv

private theorem earOuterStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo : Nat) (allow : Nat → Nat → Bool) :
    ∀ (L : List (Nat × Nat × Nat × Nat))
      (tbl0 : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)))) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      let out := L.foldl (earOuterStep cert sk meta_ gLo allow) (tbl0, s0)
      out.1.size = tbl0.size ∧ TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      TermBuilderCfg out.2 cert tb ∧
      (∀ k, k ∉ L.map (fun (_, _, fm, _) => fm) → out.1.getD k [] = tbl0.getD k []) ∧
      ((L.map (fun (_, _, fm, _) => fm)).Nodup →
        (∀ e ∈ L, e.2.2.1 < tbl0.size) →
        ∀ rep fu fm fv, (rep, fu, fm, fv) ∈ L →
          (∀ gf gm gv ect, (gf, gm, gv, ect) ∈ out.1.getD fm [] →
            TermSpecOf out.2.fList out.2.bList ect
              ((earSymDescs meta_ sk rep (meta_.sv fu gf) (meta_.sv fm gm) (meta_.sv fv gv)).map
                (SymFaceDesc.eval tb)) [] 0) ∧
          (∀ gf gm gv,
            gLo ≤ gf → gf ≤ cert.gmc → allow fu gf = true →
            1 ≤ gm → gm ≤ cert.gmt → allow fm gm = true →
            gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
            ∃ ect, (gf, gm, gv, ect) ∈ out.1.getD fm [] ∧
              TermSpecOf out.2.fList out.2.bList ect
                ((earSymDescs meta_ sk rep (meta_.sv fu gf) (meta_.sv fm gm) (meta_.sv fv gv)).map
                  (SymFaceDesc.eval tb)) [] 0)) := by
  intro L
  induction L with
  | nil =>
    intro tbl0 s0 hwf hcfg
    exact ⟨rfl, hwf, termBuilderExtends_refl s0, hcfg, fun _ _ => rfl, fun _ _ _ _ _ _ h => by cases h⟩
  | cons ear rest ih =>
    intro tbl0 s0 hwf hcfg
    rcases ear with ⟨rep, fu, fm, fv⟩
    simp only [List.foldl_cons]
    set dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    set rs := sk.dssRightIsSdd.getD rep false
    set ls := sk.dssLeftIsSdd.getD rep false
    set sub := (List.range (cert.gmc + 1)).foldl
      (earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls) ([], s0)
    have hst : earOuterStep cert sk meta_ gLo allow (tbl0, s0) (rep, fu, fm, fv) =
        (tbl0.set! fm sub.1, sub.2) := rfl
    rw [hst]
    have hsub := earGfStep_termSpec cert sk meta_ tb gLo allow rep fu fm fv
      (List.range (cert.gmc + 1)) [] s0 hwf hcfg
    have hsetSz : (tbl0.set! fm sub.1).size = tbl0.size := by
      change (tbl0.setIfInBounds fm sub.1).size = tbl0.size; simp
    have hrec := ih (tbl0.set! fm sub.1) sub.2 hsub.1 hsub.2.2.1
    refine ⟨hrec.1.trans hsetSz, hrec.2.1, termBuilderExtends_trans hsub.2.1 hrec.2.2.1,
      hrec.2.2.2.1, ?_, ?_⟩
    · intro k hk
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      rw [hrec.2.2.2.2.1 k hk.2, array_set!_getD_ne' tbl0 fm k sub.1 [] hk.1]
    · intro hnd hltAll r' fu' fm' fv' hmem
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | hrm
      · have hfmLt : fm' < tbl0.size := hltAll _ List.mem_cons_self
        have hkeep := hrec.2.2.2.2.1 fm' hnd.1
        rw [hkeep, array_set!_getD_self' tbl0 fm' sub.1 [] hfmLt]
        refine ⟨fun gf gm gv ect hect => ?_, fun gf gm gv hloF hhiF hallF h1M hhiM hallM hloV hhiV hallV => ?_⟩
        · rcases hsub.2.2.2.2.1 (gf, gm, gv, ect) hect with hnil | hsp
          · cases hnil
          · exact TermSpecOf.mono hrec.2.2.1 hsp
        · obtain ⟨ect, hect, hsp⟩ := hsub.2.2.2.2.2 gf (List.mem_range.mpr (by omega)) hloF hallF
            gm h1M hhiM hallM gv hloV hhiV hallV
          exact ⟨ect, hect, TermSpecOf.mono hrec.2.2.1 hsp⟩
      · exact hrec.2.2.2.2.2 hnd.2 (fun e he => by rw [hsetSz]; exact hltAll e (List.mem_cons_of_mem _ he))
          r' fu' fm' fv' hrm

private theorem linkLoop_termSpec (cert : K301FullCert) (tb : BndTable301) (psiMode : Nat)
    (cv : List Int) :
    ∀ (L : List (((V301 × V301 × V301 × Nat × Nat) × (Bool × Int × Int)) × Nat))
      (tm0 : Array Nat × Array Nat × Int) (s0 : TermBuilder301)
      (fks0 : List (FaceKey × Int)) (bks0 : List (BndKeyInt × Int)) (basePi : Int),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      TermSpecOf s0.fList s0.bList tm0 fks0 bks0 basePi →
      let out := L.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
        let oak := oWithCut301 psiMode oaB (cv.getD idx 0)
        let obk := oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
        let (tb1, s1) := s.evalB oak obk ic wi wj
        let (tf1, s2) := s1.evalF vsk oak obk
          4 0 oak obk 0 ic wi wj
          4 ftr obk vsk 0
          4 ftl vsk oak 0
        (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tm0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      TermSpecOf out.2.fList out.2.bList out.1
        (fks0 ++ (L.map fun (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
          let oak := oWithCut301 psiMode oaB (cv.getD idx 0)
          let obk := oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
          (⟨vsk, oak, obk, 4, 0, oak, obk, 0, ic, wi, wj, 4, ftr, obk, vsk, 0, 4, ftl, vsk, oak, 0⟩ : SymFaceDesc).eval tb))
        (bks0 ++ (L.map fun (((_, oaB, obB, _, _), (ic, wi, wj)), idx) =>
          let oak := oWithCut301 psiMode oaB (cv.getD idx 0)
          let obk := oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
          (⟨oak, obk, ic, wi, wj⟩ : SymBndDesc).eval tb cert.e1Flag))
        basePi := by
  intro L
  induction L with
  | nil =>
    intro tm0 s0 fks0 bks0 basePi hwf hcfg htm
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, by simpa using htm⟩
  | cons entry rest ih =>
    intro tm0 s0 fks0 bks0 basePi hwf hcfg htm
    rcases entry with ⟨⟨⟨vsk, oaB, obB, ftr, ftl⟩, ⟨ic, wi, wj⟩⟩, idx⟩
    simp only [List.foldl_cons]
    set oak := oWithCut301 psiMode oaB (cv.getD idx 0)
    set obk := oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
    have hb := evalB_termSpec hwf hcfg ⟨oak, obk, ic, wi, wj⟩
    have hf := evalF_termSpec hb.1 hb.2.2.1
      ⟨vsk, oak, obk, 4, 0, oak, obk, 0, ic, wi, wj, 4, ftr, obk, vsk, 0, 4, ftl, vsk, oak, 0⟩
    have hext := termBuilderExtends_trans hb.2.1 hf.2.1
    have hbf := TermSpecOf.merge (TermSpecOf.mono hf.2.1 hb.2.2.2) hf.2.2.2
    simp only [List.nil_append, List.append_nil, add_zero] at hbf
    have htm' := TermSpecOf.merge (TermSpecOf.mono hext htm) hbf
    simp only [add_zero] at htm'
    have hrec := ih _ _ _ _ basePi hf.1 hf.2.2.1 htm'
    exact ⟨hrec.1, termBuilderExtends_trans hext hrec.2.1, hrec.2.2.1,
      by simpa [List.append_assoc, List.singleton_append, oak, obk] using hrec.2.2.2⟩

theorem evalLinkStep301_termSpec (cert : K301FullCert) (meta_ : SkelMeta301) (tb : BndTable301)
    (st0 : TermBuilder301) (e1Flag psiMode gMode : Nat)
    (iPrev iCur iNxt : Nat) (vsi vsn : V301) (sc sn : Nat × Nat) (ftIn : Nat)
    (isCapPrev isCapCur isCapNxt : Bool) (capOLPos capORPos capSideCur capSideNxt : Int)
    (hasPrev hasCur hasNxt : Bool)
    (hwf : TermBuilderWF st0) (hcfg : TermBuilderCfg st0 cert tb) :
    let out := evalLinkStep301 meta_ st0 e1Flag psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
      isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
    let seqs := psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) e1Flag psiMode
    TermBuilderWF out.2 ∧ TermBuilderExtends st0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
    (∀ entry ∈ out.1, ∃ psOr mBef mAft,
      (entry.1, psOr, entry.2.1, mBef, mAft) ∈ seqs ∧
      let sd := linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
        isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
        entry.1 psOr mBef mAft
      TermSpecOf out.2.fList out.2.bList entry.2.2
        (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag)) 0) ∧
    (∀ psIn psOr psOut mBef mAft,
      (psIn, psOr, psOut, mBef, mAft) ∈ seqs →
      ∃ lv, (psIn, psOut, lv) ∈ out.1 ∧
        let sd := linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
          isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
          psIn psOr mBef mAft
        TermSpecOf out.2.fList out.2.bList lv
          (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag)) 0) := by
  unfold evalLinkStep301
  set oRB := linkORB301 meta_ iCur sc sn isCapCur isCapNxt capORPos hasCur
  set befDesc := linkBefDesc301 meta_ gMode iPrev iCur vsi sc oRB isCapPrev isCapCur capOLPos capSideCur hasPrev hasCur
  set aftDesc := linkAftDesc301 meta_ iNxt vsn sn oRB isCapNxt capSideNxt hasNxt
  have hBefLen : befDesc.length = befEdgeCount sc.1 := by
    dsimp only [befDesc, linkBefDesc301, befEdgeCount]
    rcases sc with ⟨gi, ti⟩
    by_cases h1 : gi = 1
    · subst h1; rfl
    · have h1b : (gi == 1) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 2 ≤ gi
      · simp [h2]; omega
      · have h0 : gi = 0 := by omega
        subst h0; rfl
  have hAftLen : aftDesc.length = aftEdgeCount sn.1 := by
    dsimp only [aftDesc, linkAftDesc301, aftEdgeCount]
    rcases sn with ⟨gn, tn⟩
    by_cases h2 : 2 ≤ gn <;> simp [h2]
  have hStep : ∀ (L : List ((Bool × Nat) × (Bool × Nat) × (Bool × Nat) × List (Bool × Int × Int) × List (Bool × Int × Int)))
      (acc0 : List ((Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      let out := L.foldl (fun (acc, st) (psIn, psOr, psOut, mBef, mAft) =>
        let cvBef := vertexCutFlags301 psiMode psIn mBef
        let cvAft := vertexCutFlags301 psiMode psOr mAft
        let oR := oWithCut301 psiMode oRB (cutVOf301 psOr.2)
        let (tf0, st1) := st.evalF vsi oR vsn
          5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0 false 0 0
          5 ftIn vsn vsi 0
          5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0
        let (tBef, st2) := (List.zip befDesc mBef).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
          let oak := oWithCut301 psiMode oaB (cvBef.getD idx 0)
          let obk := oWithCut301 psiMode obB (cvBef.getD (idx + 1) 0)
          let (tb1, s1) := s.evalB oak obk ic wi wj
          let (tf1, s2) := s1.evalF vsk oak obk 4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
          (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tf0, st1)
        let (tAft, st3) := (List.zip aftDesc mAft).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
          let oak := oWithCut301 psiMode oaB (cvAft.getD idx 0)
          let obk := oWithCut301 psiMode obB (cvAft.getD (idx + 1) 0)
          let (tb1, s1) := s.evalB oak obk ic wi wj
          let (tf1, s2) := s1.evalF vsk oak obk 4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
          (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tBef, st2)
        ((psIn, psOut, tAft) :: acc, st3)) (acc0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ e ∈ acc0, e ∈ out.1) ∧
      (∀ e ∈ out.1, e ∈ acc0 ∨ ∃ psOr mBef mAft,
        (e.1, psOr, e.2.1, mBef, mAft) ∈ L ∧
        let sd := linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
          isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
          e.1 psOr mBef mAft
        TermSpecOf out.2.fList out.2.bList e.2.2
          (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag)) 0) ∧
      (∀ psIn psOr psOut mBef mAft,
        (psIn, psOr, psOut, mBef, mAft) ∈ L →
        ∃ lv, (psIn, psOut, lv) ∈ out.1 ∧
          let sd := linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
            isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
            psIn psOr mBef mAft
          TermSpecOf out.2.fList out.2.bList lv
            (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag)) 0) := by
    intro L
    induction L with
    | nil =>
      intro acc0 s0 h0 hc0
      exact ⟨h0, termBuilderExtends_refl s0, hc0, fun _ h => h, fun _ h => Or.inl h, fun _ _ _ _ _ h => by cases h⟩
    | cons x rest ih =>
      intro acc0 s0 h0 hc0
      rcases x with ⟨psIn, psOr, psOut, mBef, mAft⟩
      simp only [List.foldl_cons]
      set cvBef := vertexCutFlags301 psiMode psIn mBef
      set cvAft := vertexCutFlags301 psiMode psOr mAft
      set oR := oWithCut301 psiMode oRB (cutVOf301 psOr.2)
      let d0 : SymFaceDesc :=
        ⟨vsi, oR, vsn,
          5, if sn.1 ≥ 1 then 4 else 5, oR, vsn, 0, false, 0, 0,
          5, ftIn, vsn, vsi, 0,
          5, if sc.1 ≥ 1 then 4 else 5, vsi, oR, 0⟩
      set r0 := s0.evalF d0.v0 d0.v1 d0.v2 d0.ft0S d0.ft0O d0.e0u d0.e0v d0.od0 d0.isCut0 d0.w0i d0.w0j
        d0.ft1S d0.ft1O d0.e1u d0.e1v d0.od1 d0.ft2S d0.ft2O d0.e2u d0.e2v d0.od2
      have hf0 := evalF_termSpec h0 hc0 d0
      set rB := (List.zip befDesc mBef).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
        let oak := oWithCut301 psiMode oaB (cvBef.getD idx 0)
        let obk := oWithCut301 psiMode obB (cvBef.getD (idx + 1) 0)
        let (tb1, s1) := s.evalB oak obk ic wi wj
        let (tf1, s2) := s1.evalF vsk oak obk 4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
        (mergeTerm tm (mergeTerm tb1 tf1), s2)) (r0.1, r0.2)
      have hB := linkLoop_termSpec cert tb psiMode cvBef (List.zip befDesc mBef).zipIdx r0.1 r0.2
        [d0.eval tb] [] 0 hf0.1 hf0.2.2.1 hf0.2.2.2
      set rA := (List.zip aftDesc mAft).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
        let oak := oWithCut301 psiMode oaB (cvAft.getD idx 0)
        let obk := oWithCut301 psiMode obB (cvAft.getD (idx + 1) 0)
        let (tb1, s1) := s.evalB oak obk ic wi wj
        let (tf1, s2) := s1.evalF vsk oak obk 4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
        (mergeTerm tm (mergeTerm tb1 tf1), s2)) (rB.1, rB.2)
      have hA := linkLoop_termSpec cert tb psiMode cvAft (List.zip aftDesc mAft).zipIdx rB.1 rB.2
        _ _ 0 hB.1 hB.2.2.1 hB.2.2.2
      have hext := termBuilderExtends_trans hf0.2.1 (termBuilderExtends_trans hB.2.1 hA.2.1)
      have hSpecA : TermSpecOf rA.2.fList rA.2.bList rA.1
          ((linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
            isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
            psIn psOr mBef mAft).1.map (SymFaceDesc.eval tb))
          ((linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
            isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
            psIn psOr mBef mAft).2.map (SymBndDesc.eval tb cert.e1Flag)) 0 := by
        have hF : ([d0.eval tb] ++
            ((List.zip befDesc mBef).zipIdx.map fun (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
              let oak := oWithCut301 psiMode oaB (cvBef.getD idx 0)
              let obk := oWithCut301 psiMode obB (cvBef.getD (idx + 1) 0)
              (⟨vsk, oak, obk, 4, 0, oak, obk, 0, ic, wi, wj, 4, ftr, obk, vsk, 0, 4, ftl, vsk, oak, 0⟩ : SymFaceDesc).eval tb)) ++
            ((List.zip aftDesc mAft).zipIdx.map fun (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
              let oak := oWithCut301 psiMode oaB (cvAft.getD idx 0)
              let obk := oWithCut301 psiMode obB (cvAft.getD (idx + 1) 0)
              (⟨vsk, oak, obk, 4, 0, oak, obk, 0, ic, wi, wj, 4, ftr, obk, vsk, 0, 4, ftl, vsk, oak, 0⟩ : SymFaceDesc).eval tb) =
            (linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
              isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
              psIn psOr mBef mAft).1.map (SymFaceDesc.eval tb) := by
          unfold linkSymDescs linkRunDescs
          simp only [oRB, befDesc, aftDesc, d0, oR, cvBef, cvAft, List.map_cons, List.map_append,
            List.map_map, List.singleton_append]
          rfl
        have hB' : ([] ++
            ((List.zip befDesc mBef).zipIdx.map fun (((_, oaB, obB, _, _), (ic, wi, wj)), idx) =>
              let oak := oWithCut301 psiMode oaB (cvBef.getD idx 0)
              let obk := oWithCut301 psiMode obB (cvBef.getD (idx + 1) 0)
              (⟨oak, obk, ic, wi, wj⟩ : SymBndDesc).eval tb cert.e1Flag)) ++
            ((List.zip aftDesc mAft).zipIdx.map fun (((_, oaB, obB, _, _), (ic, wi, wj)), idx) =>
              let oak := oWithCut301 psiMode oaB (cvAft.getD idx 0)
              let obk := oWithCut301 psiMode obB (cvAft.getD (idx + 1) 0)
              (⟨oak, obk, ic, wi, wj⟩ : SymBndDesc).eval tb cert.e1Flag) =
            (linkSymDescs meta_ psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
              isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
              psIn psOr mBef mAft).2.map (SymBndDesc.eval tb cert.e1Flag) := by
          unfold linkSymDescs linkRunDescs
          simp only [oRB, befDesc, aftDesc, cvBef, cvAft, List.map_append, List.map_map, List.nil_append]
          rfl
        have hResA := hA.2.2.2
        rw [hF, hB'] at hResA
        exact hResA
      have hrec := ih ((psIn, psOut, rA.1) :: acc0) rA.2 hA.1 hA.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hext hrec.2.1, hrec.2.2.1,
        fun e he => hrec.2.2.2.1 e (List.mem_cons_of_mem _ he), ?_, ?_⟩
      · intro e he
        rcases hrec.2.2.2.2.1 e he with hin | ⟨pO, mB, mA, hm, hsp⟩
        · simp only [List.mem_cons] at hin
          rcases hin with rfl | hrm
          · exact Or.inr ⟨psOr, mBef, mAft, List.mem_cons_self, TermSpecOf.mono hrec.2.1 hSpecA⟩
          · exact Or.inl hrm
        · exact Or.inr ⟨pO, mB, mA, List.mem_cons_of_mem _ hm, hsp⟩
      · intro pI pO pU mB mA hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | hrm
        · exact ⟨rA.1, hrec.2.2.2.1 _ List.mem_cons_self, TermSpecOf.mono hrec.2.1 hSpecA⟩
        · exact hrec.2.2.2.2.2 pI pO pU mB mA hrm
  have hRes := hStep (psiSeqTrans301 befDesc.length aftDesc.length e1Flag psiMode) [] st0 hwf hcfg
  have hSeqEq : psiSeqTrans301 befDesc.length aftDesc.length e1Flag psiMode =
      psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) e1Flag psiMode := by
    rw [hBefLen, hAftLen]
  refine ⟨hRes.1, hRes.2.1, hRes.2.2.1, ?_, ?_⟩
  · intro e he
    rcases hRes.2.2.2.2.1 e he with hnil | ⟨pO, mB, mA, hmem, hsp⟩
    · cases hnil
    · exact ⟨pO, mB, mA, hSeqEq ▸ hmem, hsp⟩
  · intro psIn psOr psOut mBef mAft hmem
    exact hRes.2.2.2.2.2 psIn psOr psOut mBef mAft (hSeqEq.symm ▸ hmem)

/-- Helper: `rawLinksEmit` preserves and constructs `TermSpecOf` for every emitted `RawEdge301`. -/
private theorem rawLinksEmit_termSpec (scIdx : Nat × Nat → Nat) (sc sn : Nat × Nat)
    (baseV : Array Nat × Array Nat × Int) (isFm : Bool)
    (earList : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)))
    (fList : Array FaceKey) (bList : Array BndKeyInt)
    (baseF : List (FaceKey × Int)) (baseB : List (BndKeyInt × Int)) (basePi : Int)
    (hbaseV : TermSpecOf fList bList baseV baseF baseB basePi) :
    ∀ (L : List ((Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int)))
      (acc0 : List RawEdge301),
      let out := L.foldl (rawLinksEmit scIdx sc sn baseV isFm earList) acc0
      (∀ e ∈ acc0, e ∈ out) ∧
      (∀ e ∈ out, e ∈ acc0 ∨
        ∃ psIn psOut lv, (psIn, psOut, lv) ∈ L ∧
          if isFm then
            ∃ gf ect, (gf, sc.1, sn.1, ect) ∈ earList ∧
              e = (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, gf, mergeTerm (mergeTerm baseV lv) ect)
          else
            e = (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
              !psIn.1 && psOut.1, false, 0, 0, mergeTerm baseV lv)) ∧
      (∀ psIn psOut lv lvF lvB, (psIn, psOut, lv) ∈ L →
        TermSpecOf fList bList lv lvF lvB 0 →
        if isFm then
          ∀ gf ect earF, (gf, sc.1, sn.1, ect) ∈ earList →
            TermSpecOf fList bList ect earF [] 0 →
            (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
              !psIn.1 && psOut.1, false, 0, gf, mergeTerm (mergeTerm baseV lv) ect) ∈ out ∧
            TermSpecOf fList bList (mergeTerm (mergeTerm baseV lv) ect)
              (baseF ++ lvF ++ earF) (baseB ++ lvB) basePi
        else
          (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, 0, mergeTerm baseV lv) ∈ out ∧
          TermSpecOf fList bList (mergeTerm baseV lv)
            (baseF ++ lvF) (baseB ++ lvB) basePi) := by
  have hEarLoop : ∀ (psIn psOut : Bool × Nat) (tm0 : Array Nat × Array Nat × Int)
      (E : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (a0 : List RawEdge301),
      let out := E.foldl (fun a2 (gf, gm, gv, ect) =>
        if gm == sc.1 && gv == sn.1 then
          (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect) :: a2
        else a2) a0
      (∀ e ∈ a0, e ∈ out) ∧
      (∀ e ∈ out, e ∈ a0 ∨
        ∃ gf ect, (gf, sc.1, sn.1, ect) ∈ E ∧
          e = (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect)) ∧
      (∀ gf ect, (gf, sc.1, sn.1, ect) ∈ E →
        (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
          !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect) ∈ out) := by
    intro psIn psOut tm0 E
    induction E with
    | nil => intro a0; exact ⟨fun _ h => h, fun _ h => Or.inl h, fun _ _ h => by cases h⟩
    | cons x rest ih =>
      intro a0
      rcases x with ⟨gf, gm, gv, ect⟩
      simp only [List.foldl_cons]
      by_cases hm : (gm == sc.1 && gv == sn.1) = true
      · simp only [hm, ↓reduceIte]
        have hEq : gm = sc.1 ∧ gv = sn.1 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm
        rcases hEq with ⟨rfl, rfl⟩
        have hrec := ih ((scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect) :: a0)
        refine ⟨fun e he => hrec.1 e (List.mem_cons_of_mem _ he), ?_, ?_⟩
        · intro e he
          rcases hrec.2.1 e he with hin | ⟨gf', ect', hrm, rfl⟩
          · simp only [List.mem_cons] at hin
            rcases hin with rfl | ha0
            · exact Or.inr ⟨gf, ect, List.mem_cons_self, rfl⟩
            · exact Or.inl ha0
          · exact Or.inr ⟨gf', ect', List.mem_cons_of_mem _ hrm, rfl⟩
        · intro gf' ect' hmem
          simp only [List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, _, _, rfl⟩ | hrm
          · exact hrec.1 _ List.mem_cons_self
          · exact hrec.2.2 gf' ect' hrm
      · have hmf : (gm == sc.1 && gv == sn.1) = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih a0
        refine ⟨hrec.1, fun e he => ?_, fun gf' ect' hmem => ?_⟩
        · rcases hrec.2.1 e he with ha0 | ⟨gf', ect', hrm, rfl⟩
          · exact Or.inl ha0
          · exact Or.inr ⟨gf', ect', List.mem_cons_of_mem _ hrm, rfl⟩
        · simp only [List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | hrm
          · simp at hmf
          · exact hrec.2.2 gf' ect' hrm
  intro L
  induction L with
  | nil =>
    intro acc0
    exact ⟨fun _ h => h, fun _ h => Or.inl h, fun _ _ _ _ _ h => by cases h⟩
  | cons entry rest ih =>
    intro acc0
    rcases entry with ⟨psIn, psOut, lv⟩
    simp only [List.foldl_cons]
    cases isFm with
    | false =>
      set acc1 : List RawEdge301 :=
        (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
          !psIn.1 && psOut.1, false, 0, 0, mergeTerm baseV lv) :: acc0
      have hst : rawLinksEmit scIdx sc sn baseV false earList acc0 (psIn, psOut, lv) = acc1 := rfl
      rw [hst]
      have hrec := ih acc1
      refine ⟨fun e he => hrec.1 e (List.mem_cons_of_mem _ he), ?_, ?_⟩
      · intro e he
        rcases hrec.2.1 e he with hin | ⟨pI, pO, l', hrm, rfl⟩
        · simp only [acc1, List.mem_cons] at hin
          rcases hin with rfl | ha0
          · exact Or.inr ⟨psIn, psOut, lv, List.mem_cons_self, rfl⟩
          · exact Or.inl ha0
        · exact Or.inr ⟨pI, pO, l', List.mem_cons_of_mem _ hrm, rfl⟩
      · intro pI pO l' lF lB hm hsp
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | hrm
        · have hM := TermSpecOf.merge hbaseV hsp
          simp only [add_zero] at hM
          exact ⟨hrec.1 _ List.mem_cons_self, hM⟩
        · exact hrec.2.2 pI pO l' lF lB hrm hsp
    | true =>
      set acc1 : List RawEdge301 :=
        earList.foldl (fun a2 (gf, gm, gv, ect) =>
          if gm == sc.1 && gv == sn.1 then
            (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
              !psIn.1 && psOut.1, false, 0, gf, mergeTerm (mergeTerm baseV lv) ect) :: a2
          else a2) acc0
      have hst : rawLinksEmit scIdx sc sn baseV true earList acc0 (psIn, psOut, lv) = acc1 := rfl
      rw [hst]
      have hE := hEarLoop psIn psOut (mergeTerm baseV lv) earList acc0
      have hrec := ih acc1
      refine ⟨fun e he => hrec.1 e (hE.1 e he), ?_, ?_⟩
      · intro e he
        rcases hrec.2.1 e he with hin | ⟨pI, pO, l', hrm, hrest⟩
        · rcases hE.2.1 e hin with ha0 | ⟨gf, ect, hect, rfl⟩
          · exact Or.inl ha0
          · exact Or.inr ⟨psIn, psOut, lv, List.mem_cons_self, ⟨gf, ect, hect, rfl⟩⟩
        · exact Or.inr ⟨pI, pO, l', List.mem_cons_of_mem _ hrm, hrest⟩
      · intro pI pO l' lF lB hm hsp gf ect earF hect hEarSp
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | hrm
        · have hM1 := TermSpecOf.merge hbaseV hsp
          have hM2 := TermSpecOf.merge hM1 hEarSp
          simp only [add_zero, List.append_nil] at hM2
          exact ⟨hrec.1 _ (hE.2.2 gf ect hect), hM2⟩
        · exact hrec.2.2 pI pO l' lF lB hrm hsp gf ect earF hect hEarSp

private theorem rawSnStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (allow : Nat → Nat → Bool)
    (earCoreByFm : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))))
    (pCur pPrev pNxt : Nat) (isEarStep isFm : Bool) (sc : Nat × Nat)
    (baseSdd : Array Nat × Array Nat × Int) (gMaxAll : Nat)
    (hMetaEq : meta_ = mkSkelMeta301 sk cert.modeId)
    (hIsEar : isEarStep = (meta_.earFu.contains pCur || meta_.earFm.contains pCur))
    (hIsFm : isFm = meta_.earFm.contains pCur)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) :
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    let vsi := meta_.sv pCur sc.1
    ∀ (Lsn : List (Nat × Nat)) (e0 : List RawEdge301) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      TermSpecOf s0.fList s0.bList baseSdd
        ((sddSymDescs meta_ sk pCur vsi).map (SymFaceDesc.eval tb)) [] (-2 * tb.pv vsi) →
      let out := Lsn.foldl (rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ e ∈ e0, e ∈ out.1) ∧
      (∀ sn ∈ Lsn, allow pNxt sn.1 = true →
        ∀ psIn psOr psOut mBef mAft,
          (psIn, psOr, psOut, mBef, mAft) ∈
            psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
          if isFm then
            ∀ rep gf ect, (gf, sc.1, sn.1, ect) ∈ earCoreByFm.getD pCur [] →
              TermSpecOf s0.fList s0.bList ect
                ((earSymDescs meta_ sk rep (meta_.sv pPrev gf) vsi (meta_.sv pNxt sn.1)).map
                  (SymFaceDesc.eval tb)) [] 0 →
              ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, gf, tm) ∈ out.1 ∧
                let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                  psIn psOr mBef mAft (some (rep, gf))
                TermSpecOf out.2.fList out.2.bList tm
                  (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                  (-2 * tb.pv vsi)
          else
            ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
              !psIn.1 && psOut.1, false, 0, 0, tm) ∈ out.1 ∧
              let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                psIn psOr mBef mAft none
              TermSpecOf out.2.fList out.2.bList tm
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv vsi)) ∧
      (∀ e ∈ out.1, e ∈ e0 ∨
        ∃ sn ∈ Lsn, allow pNxt sn.1 = true ∧
          ∃ psIn psOr psOut mBef mAft,
            (psIn, psOr, psOut, mBef, mAft) ∈
              psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode ∧
            if isFm then
              ∃ gf ect, (gf, sc.1, sn.1, ect) ∈ earCoreByFm.getD pCur [] ∧
                e.1 = scIdx sc ∧ e.2.1 = scIdx sn ∧ e.2.2.1 = sc.1 ∧ e.2.2.2.1 = sn.1 ∧
                e.2.2.2.2.1 = psIn.1 ∧ e.2.2.2.2.2.1 = psIn.2 ∧
                e.2.2.2.2.2.2.1 = psOut.1 ∧ e.2.2.2.2.2.2.2.1 = psOut.2 ∧
                e.2.2.2.2.2.2.2.2.1 = (!psIn.1 && psOut.1) ∧
                e.2.2.2.2.2.2.2.2.2.1 = false ∧ e.2.2.2.2.2.2.2.2.2.2.1 = 0 ∧
                e.2.2.2.2.2.2.2.2.2.2.2.1 = gf ∧
                (∀ rep, TermSpecOf s0.fList s0.bList ect
                    ((earSymDescs meta_ sk rep (meta_.sv pPrev gf) vsi (meta_.sv pNxt sn.1)).map
                      (SymFaceDesc.eval tb)) [] 0 →
                  let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                    psIn psOr mBef mAft (some (rep, gf))
                  TermSpecOf out.2.fList out.2.bList e.2.2.2.2.2.2.2.2.2.2.2.2
                    (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                    (-2 * tb.pv vsi))
            else
              e.1 = scIdx sc ∧ e.2.1 = scIdx sn ∧ e.2.2.1 = sc.1 ∧ e.2.2.2.1 = sn.1 ∧
              e.2.2.2.2.1 = psIn.1 ∧ e.2.2.2.2.2.1 = psIn.2 ∧
              e.2.2.2.2.2.2.1 = psOut.1 ∧ e.2.2.2.2.2.2.2.1 = psOut.2 ∧
              e.2.2.2.2.2.2.2.2.1 = (!psIn.1 && psOut.1) ∧
              e.2.2.2.2.2.2.2.2.2.1 = false ∧ e.2.2.2.2.2.2.2.2.2.2.1 = 0 ∧
              e.2.2.2.2.2.2.2.2.2.2.2.1 = 0 ∧
              let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                psIn psOr mBef mAft none
              TermSpecOf out.2.fList out.2.bList e.2.2.2.2.2.2.2.2.2.2.2.2
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv vsi)) := by
  let _ := hm
  intro states scIdx vsi Lsn
  induction Lsn with
  | nil =>
    intro e0 s0 hwf hcfg _
    refine ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h,
      fun _ h => by simp at h, fun _ h => Or.inl h⟩
  | cons sn rest ih =>
    intro e0 s0 hwf hcfg hbase
    simp only [List.foldl_cons]
    by_cases hall : allow pNxt sn.1 = true
    · set vsn := meta_.sv pNxt sn.1
      set fDss : List SymFaceDesc :=
        if isEarStep then []
        else match meta_.dssAtFull.getD pCur none with
          | none => []
          | some u => [dssSymDesc meta_ sk u vsi vsn 5]
      set res2 : (Array Nat × Array Nat × Int) × TermBuilder301 :=
        if isEarStep then (baseSdd, s0)
        else match meta_.dssAtFull.getD pCur none with
          | none => (baseSdd, s0)
          | some u =>
            let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
            let rs := sk.dssRightIsSdd.getD u false
            let ls := sk.dssLeftIsSdd.getD u false
            let (tf, s2') := s0.evalF vsi vsn dvj
              2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
              2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
              2 5 vsi vsn 0
            (mergeTerm baseSdd tf, s2')
      have h2 : TermBuilderWF res2.2 ∧ TermBuilderExtends s0 res2.2 ∧ TermBuilderCfg res2.2 cert tb ∧
          TermSpecOf res2.2.fList res2.2.bList res2.1
            (((sddSymDescs meta_ sk pCur vsi) ++ fDss).map (SymFaceDesc.eval tb)) [] (-2 * tb.pv vsi) := by
        dsimp only [res2, fDss]
        by_cases he : isEarStep = true
        · simp only [he, ↓reduceIte, List.append_nil]
          exact ⟨hwf, termBuilderExtends_refl s0, hcfg, hbase⟩
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
          cases hd : meta_.dssAtFull.getD pCur none with
          | none =>
            simp only [List.append_nil]
            exact ⟨hwf, termBuilderExtends_refl s0, hcfg, hbase⟩
          | some u =>
            have hf := evalF_termSpec hwf hcfg (dssSymDesc meta_ sk u vsi vsn 5)
            have hm2 := TermSpecOf.merge (TermSpecOf.mono hf.2.1 hbase) hf.2.2.2
            simp only [List.append_nil, add_zero] at hm2
            have hF : (sddSymDescs meta_ sk pCur vsi).map (SymFaceDesc.eval tb) ++
                [(dssSymDesc meta_ sk u vsi vsn 5).eval tb] =
                (sddSymDescs meta_ sk pCur vsi ++ [dssSymDesc meta_ sk u vsi vsn 5]).map (SymFaceDesc.eval tb) := by
              simp only [List.map_append, List.map_cons, List.map_nil]
            rw [hF] at hm2
            exact ⟨hf.1, hf.2.1, hf.2.2.1, hm2⟩
      set res3 := evalLinkStep301 meta_ res2.2 cert.e1Flag cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
        (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true
      have h3 := evalLinkStep301_termSpec cert meta_ tb res2.2 cert.e1Flag cert.psiMode cert.modeId
        pPrev pCur pNxt vsi vsn sc sn (meta_.ssoInnerFt.getD pCur 2)
        false false false 0 0 0 0 true true true h2.1 h2.2.2.1
      have hext03 := termBuilderExtends_trans h2.2.1 h3.2.1
      set acc1 := res3.1.foldl (rawLinksEmit scIdx sc sn res2.1 isFm (earCoreByFm.getD pCur [])) e0
      have hst : rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd (e0, s0) sn =
          (acc1, res3.2) := by
        unfold rawSnStep; simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have hEmit := rawLinksEmit_termSpec scIdx sc sn res2.1 isFm (earCoreByFm.getD pCur [])
        res3.2.fList res3.2.bList _ [] (-2 * tb.pv vsi) (TermSpecOf.mono h3.2.1 h2.2.2.2) res3.1 e0
      have hrec := ih acc1 res3.2 h3.1 h3.2.2.1 (TermSpecOf.mono hext03 hbase)
      refine ⟨hrec.1, termBuilderExtends_trans hext03 hrec.2.1, hrec.2.2.1,
        fun e he => hrec.2.2.2.1 e (hEmit.1 e he), ?_, ?_⟩
      · intro sn' hsn' ha' psIn psOr psOut mBef mAft hseq
        simp only [List.mem_cons] at hsn'
        rcases hsn' with rfl | hrm
        · obtain ⟨lv, hlv, hlvSp⟩ := h3.2.2.2.2 psIn psOr psOut mBef mAft hseq
          have hE := hEmit.2.2 psIn psOut lv _ _ hlv hlvSp
          cases isFm with
          | false =>
            obtain ⟨hmemE, hspE⟩ := hE
            refine ⟨mergeTerm res2.1 lv, hrec.2.2.2.1 _ hmemE, ?_⟩
            have hM := TermSpecOf.mono hrec.2.1 hspE
            have hFEq : List.map (SymFaceDesc.eval tb) (sddSymDescs meta_ sk pCur vsi ++ fDss) ++
                List.map (SymFaceDesc.eval tb) (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn'
                  (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true psIn psOr mBef mAft).1 =
                (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn' psIn psOr mBef mAft none).1.map
                  (SymFaceDesc.eval tb) := by
              unfold ordStepSymDescs; simp only [← hMetaEq, ← hIsEar, fDss, vsi, vsn,
                List.map_append, List.append_assoc, List.append_nil]
            have hBEq : [] ++ List.map (SymBndDesc.eval tb cert.e1Flag)
                (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn'
                  (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true psIn psOr mBef mAft).2 =
                (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn' psIn psOr mBef mAft none).2.map
                  (SymBndDesc.eval tb cert.e1Flag) := by
              unfold ordStepSymDescs; simp only [← hMetaEq, vsi, vsn, List.nil_append]
            rw [hFEq, hBEq] at hM; exact hM
          | true =>
            intro rep gf ect hect hEarSp
            obtain ⟨hmemE, hspE⟩ := hE gf ect _ hect (TermSpecOf.mono hext03 hEarSp)
            refine ⟨mergeTerm (mergeTerm res2.1 lv) ect, hrec.2.2.2.1 _ hmemE, ?_⟩
            have hM := TermSpecOf.mono hrec.2.1 hspE
            have hFEq : List.map (SymFaceDesc.eval tb) (sddSymDescs meta_ sk pCur vsi ++ fDss) ++
                List.map (SymFaceDesc.eval tb) (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn'
                  (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true psIn psOr mBef mAft).1 ++
                List.map (SymFaceDesc.eval tb) (earSymDescs meta_ sk rep (meta_.sv pPrev gf) vsi vsn) =
                (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn' psIn psOr mBef mAft (some (rep, gf))).1.map
                  (SymFaceDesc.eval tb) := by
              unfold ordStepSymDescs; simp only [← hMetaEq, ← hIsEar, fDss, vsi, vsn,
                List.map_append, List.append_assoc]
            have hBEq : [] ++ List.map (SymBndDesc.eval tb cert.e1Flag)
                (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn'
                  (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true psIn psOr mBef mAft).2 =
                (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn' psIn psOr mBef mAft (some (rep, gf))).2.map
                  (SymBndDesc.eval tb cert.e1Flag) := by
              unfold ordStepSymDescs; simp only [← hMetaEq, vsi, vsn, List.nil_append]
            rw [hFEq, hBEq] at hM; exact hM
        · have hR := hrec.2.2.2.2.1 sn' hrm ha' psIn psOr psOut mBef mAft hseq
          cases isFm with
          | false => exact hR
          | true => intro rep gf ect hect hEarSp; exact hR rep gf ect hect (TermSpecOf.mono hext03 hEarSp)
      · intro e he
        rcases hrec.2.2.2.2.2 e he with hin | ⟨sn', hsn', ha', pI, pO, pU, mB, mA, hseq, hbody⟩
        · rcases hEmit.2.1 e hin with he0 | ⟨pI, pU, lv, hlv, hEm⟩
          · exact Or.inl he0
          · obtain ⟨pO, mB, mA, hseq, hlvSp⟩ := h3.2.2.2.1 (pI, pU, lv) hlv
            right
            refine ⟨sn, List.mem_cons_self, hall, pI, pO, pU, mB, mA, hseq, ?_⟩
            cases isFm with
            | false =>
              subst hEm
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
              have hM := TermSpecOf.mono hrec.2.1 (TermSpecOf.merge (TermSpecOf.mono h3.2.1 h2.2.2.2) hlvSp)
              simp only [add_zero, List.nil_append] at hM
              have hFEq : List.map (SymFaceDesc.eval tb) (sddSymDescs meta_ sk pCur vsi ++ fDss) ++
                  List.map (SymFaceDesc.eval tb) (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
                    (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true pI pO mB mA).1 =
                  (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn pI pO mB mA none).1.map
                    (SymFaceDesc.eval tb) := by
                unfold ordStepSymDescs; simp only [← hMetaEq, ← hIsEar, fDss, vsi, vsn,
                  List.map_append, List.append_assoc, List.append_nil]
              have hBEq : List.map (SymBndDesc.eval tb cert.e1Flag)
                  (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
                    (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true pI pO mB mA).2 =
                  (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn pI pO mB mA none).2.map
                    (SymBndDesc.eval tb cert.e1Flag) := by
                unfold ordStepSymDescs; simp only [← hMetaEq, vsi, vsn]
              rw [hFEq, hBEq] at hM; exact hM
            | true =>
              obtain ⟨gf, ect, hect, rfl⟩ := hEm
              refine ⟨gf, ect, hect, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun rep hEarSp => ?_⟩
              have hM1 := TermSpecOf.merge (TermSpecOf.mono h3.2.1 h2.2.2.2) hlvSp
              have hM2 := TermSpecOf.mono hrec.2.1 (TermSpecOf.merge hM1 (TermSpecOf.mono hext03 hEarSp))
              simp only [add_zero, List.nil_append, List.append_nil] at hM2
              have hFEq : List.map (SymFaceDesc.eval tb) (sddSymDescs meta_ sk pCur vsi ++ fDss) ++
                  List.map (SymFaceDesc.eval tb) (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
                    (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true pI pO mB mA).1 ++
                  List.map (SymFaceDesc.eval tb) (earSymDescs meta_ sk rep (meta_.sv pPrev gf) vsi vsn) =
                  (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn pI pO mB mA (some (rep, gf))).1.map
                    (SymFaceDesc.eval tb) := by
                unfold ordStepSymDescs; simp only [← hMetaEq, ← hIsEar, fDss, vsi, vsn,
                  List.map_append, List.append_assoc]
              have hBEq : List.map (SymBndDesc.eval tb cert.e1Flag)
                  (linkSymDescs meta_ cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
                    (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true pI pO mB mA).2 =
                  (ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn pI pO mB mA (some (rep, gf))).2.map
                    (SymBndDesc.eval tb cert.e1Flag) := by
                unfold ordStepSymDescs; simp only [← hMetaEq, vsi, vsn]
              rw [hFEq, hBEq] at hM2; exact hM2
        · right
          refine ⟨sn', List.mem_cons_of_mem _ hsn', ha', pI, pO, pU, mB, mA, hseq, ?_⟩
          cases isFm with
          | false => exact hbody
          | true =>
            obtain ⟨gf, ect, hect, h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, hsp⟩ := hbody
            exact ⟨gf, ect, hect, h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12,
              fun rep hEarSp => hsp rep (TermSpecOf.mono hext03 hEarSp)⟩
    · have hallf : allow pNxt sn.1 = false := Bool.eq_false_iff.mpr hall
      have hst : rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd (e0, s0) sn = (e0, s0) := by
        unfold rawSnStep; simp only [hallf, Bool.not_false, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hwf hcfg hbase
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
      · intro sn' hsn' ha'
        simp only [List.mem_cons] at hsn'
        rcases hsn' with rfl | hrm
        · rw [hallf] at ha'; exact Bool.noConfusion ha'
        · exact hrec.2.2.2.2.1 sn' hrm ha'
      · intro e he
        rcases hrec.2.2.2.2.2 e he with he0 | ⟨sn', hsn', hrest⟩
        · exact Or.inl he0
        · exact Or.inr ⟨sn', List.mem_cons_of_mem _ hsn', hrest⟩

private theorem capSnStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pPrev pCur pNxt : Nat) (sc sA_ sB_ : Nat × Nat) (diag : Nat)
    (baseSdd l1Tm l2Tm : Array Nat × Array Nat × Int)
    (hMetaEq : meta_ = mkSkelMeta301 sk cert.modeId) :
    let vsi := meta_.sv pCur sc.1
    let dvj := meta_.dv.getD (sk.dssDeep.getD pCur 0) default
    let rs := sk.dssRightIsSdd.getD pCur false
    let ls := sk.dssLeftIsSdd.getD pCur false
    let vA := meta_.svCap 1 sA_.1 diag
    let vB := meta_.svCap 2 sB_.1 diag
    let vAbPay : Int := -2 * tb.pv vA - 2 * tb.pv vB
    let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
    let l1SD := linkSymDescs meta_ 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6
      false false true 0 1 0 1 true true false (false, 0) (false, 0)
      (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sA_.1))
    let l2SD := linkSymDescs meta_ 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6
      false true true 1 2 1 2 true false false (false, 0) (false, 0)
      (m0 (befEdgeCount sA_.1)) (m0 (aftEdgeCount sB_.1))
    ∀ (Lsn : List (Nat × Nat)) (e0 : List RawEdge301) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      TermSpecOf s0.fList s0.bList baseSdd
        ((sddSymDescs meta_ sk pCur vsi).map (SymFaceDesc.eval tb)) [] (-2 * tb.pv vsi) →
      TermSpecOf s0.fList s0.bList l1Tm
        (l1SD.1.map (SymFaceDesc.eval tb)) (l1SD.2.map (SymBndDesc.eval tb cert.e1Flag)) 0 →
      TermSpecOf s0.fList s0.bList l2Tm
        (l2SD.1.map (SymFaceDesc.eval tb)) (l2SD.2.map (SymBndDesc.eval tb cert.e1Flag)) 0 →
      let out := Lsn.foldl (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ e ∈ e0, e ∈ out.1) ∧
      (∀ sn ∈ Lsn, allow pNxt sn.1 = true →
        ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1 ∧
          let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
          TermSpecOf out.2.fList out.2.bList tot
            (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
            (-2 * tb.pv vsi - 2 * tb.pv vA - 2 * tb.pv vB)) := by
  intro vsi dvj rs ls vA vB vAbPay m0 l1SD l2SD Lsn
  induction Lsn with
  | nil =>
    intro e0 s0 hwf hcfg _ _ _
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h, fun _ h => by cases h⟩
  | cons sn rest ih =>
    intro e0 s0 hwf hcfg hbase hl1 hl2
    simp only [List.foldl_cons]
    by_cases hall : allow pNxt sn.1 = true
    · set vsn := meta_.sv pNxt sn.1
      have hl3 := evalLinkStep301_termSpec cert meta_ tb s0 0 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6
        true true false 2 3 2 0 false true true hwf hcfg
      generalize hl3Eq : evalLinkStep301 meta_ s0 0 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6
        true true false 2 3 2 0 false true true = l3Res at hl3
      rcases l3Res with ⟨l3s, s6⟩
      dsimp only at hl3
      have hHead : ∃ tm3, l3s.head? = some ((false, 0), (false, 0), tm3) ∧
          let l3SD := linkSymDescs meta_ 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6
            true true false 2 3 2 0 false true true (false, 0) (false, 0)
            (m0 (befEdgeCount sB_.1)) (m0 (aftEdgeCount sn.1))
          TermSpecOf s6.fList s6.bList tm3
            (l3SD.1.map (SymFaceDesc.eval tb)) (l3SD.2.map (SymBndDesc.eval tb cert.e1Flag)) 0 := by
        have hMem1 : ((false, 0), (false, 0), (false, 0), m0 (befEdgeCount sB_.1), m0 (aftEdgeCount sn.1)) ∈
            psiSeqTrans301 (befEdgeCount sB_.1) (aftEdgeCount sn.1) 0 0 := by
          simp [psiSeqTrans301, m0]
        obtain ⟨lv, hlv, _⟩ := hl3.2.2.2.2 _ _ _ _ _ hMem1
        cases hl : l3s with
        | nil => rw [hl] at hlv; cases hlv
        | cons hd tl =>
          have hhdMem : hd ∈ l3s := by rw [hl]; exact List.mem_cons_self
          obtain ⟨pO, mB, mA, hseq, hhdSp⟩ := hl3.2.2.2.1 hd hhdMem
          simp only [psiSeqTrans301, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hseq
          rcases hseq with ⟨h1, rfl, h2, rfl, rfl⟩
          rcases hd with ⟨p1, p2, tm3⟩
          dsimp only at h1 h2 hhdSp
          subst h1; subst h2
          exact ⟨tm3, rfl, hhdSp⟩
      obtain ⟨tm3, hHeadEq, htm3Sp⟩ := hHead
      have hDss := evalF_termSpec hl3.1 hl3.2.2.1 (dssSymDesc meta_ sk pCur vsi vsn 6)
      dsimp only [dssSymDesc] at hDss
      generalize hr7Eq : s6.evalF vsi vsn dvj
        2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD pCur 0) false 0 0
        2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD pCur 0)
        2 6 vsi vsn 0 = r7 at hDss
      rcases r7 with ⟨dssC, s7⟩
      dsimp only at hDss
      set fSss : List SymFaceDesc :=
        if diag == 0 then
          [⟨vsi, vB, vsn, 6, 5, vB, vsn, 0, false, 0, 0, 6, 2, vsn, vsi, 0, 6, 6, vsi, vB, 0⟩,
           ⟨vsi, vA, vB, 6, 5, vA, vB, 0, false, 0, 0, 6, 6, vB, vsi, 0, 6, 5, vsi, vA, 0⟩]
        else
          [⟨vsi, vA, vsn, 6, 6, vA, vsn, 0, false, 0, 0, 6, 2, vsn, vsi, 0, 6, 5, vsi, vA, 0⟩,
           ⟨vA, vB, vsn, 6, 5, vB, vsn, 0, false, 0, 0, 6, 6, vsn, vA, 0, 6, 5, vA, vB, 0⟩]
      have hs12 : let s12Res :=
            if diag == 0 then
              let (t1, sa) := s7.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0
              let (t2, sb) := sa.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0
              (mergeTerm t1 t2, sb)
            else
              let (t1, sa) := s7.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0
              let (t2, sb) := sa.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0
              (mergeTerm t1 t2, sb)
          TermBuilderWF s12Res.2 ∧ TermBuilderExtends s7 s12Res.2 ∧ TermBuilderCfg s12Res.2 cert tb ∧
          TermSpecOf s12Res.2.fList s12Res.2.bList s12Res.1 (fSss.map (SymFaceDesc.eval tb)) [] 0 := by
        dsimp only [fSss]
        by_cases hd0 : (diag == 0) = true
        · simp only [hd0, ↓reduceIte]
          have ha := evalF_termSpec hDss.1 hDss.2.2.1
            ⟨vsi, vB, vsn, 6, 5, vB, vsn, 0, false, 0, 0, 6, 2, vsn, vsi, 0, 6, 6, vsi, vB, 0⟩
          have hb := evalF_termSpec ha.1 ha.2.2.1
            ⟨vsi, vA, vB, 6, 5, vA, vB, 0, false, 0, 0, 6, 6, vB, vsi, 0, 6, 5, vsi, vA, 0⟩
          have hm := TermSpecOf.merge (TermSpecOf.mono hb.2.1 ha.2.2.2) hb.2.2.2
          simp only [List.append_nil, add_zero] at hm
          exact ⟨hb.1, termBuilderExtends_trans ha.2.1 hb.2.1, hb.2.2.1, hm⟩
        · have hd0f : (diag == 0) = false := Bool.eq_false_iff.mpr hd0
          simp only [hd0f, Bool.false_eq_true, ↓reduceIte]
          have ha := evalF_termSpec hDss.1 hDss.2.2.1
            ⟨vsi, vA, vsn, 6, 6, vA, vsn, 0, false, 0, 0, 6, 2, vsn, vsi, 0, 6, 5, vsi, vA, 0⟩
          have hb := evalF_termSpec ha.1 ha.2.2.1
            ⟨vA, vB, vsn, 6, 5, vB, vsn, 0, false, 0, 0, 6, 6, vsn, vA, 0, 6, 5, vA, vB, 0⟩
          have hm := TermSpecOf.merge (TermSpecOf.mono hb.2.1 ha.2.2.2) hb.2.2.2
          simp only [List.append_nil, add_zero] at hm
          exact ⟨hb.1, termBuilderExtends_trans ha.2.1 hb.2.1, hb.2.2.1, hm⟩
      generalize hs12Eq :
        (if diag == 0 then
          let (t1, sa) := s7.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0
          let (t2, sb) := sa.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0
          (mergeTerm t1 t2, sb)
        else
          let (t1, sa) := s7.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0
          let (t2, sb) := sa.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0
          (mergeTerm t1 t2, sb)) = s12Res at hs12
      rcases s12Res with ⟨s12, s8⟩
      dsimp only at hs12
      have hextL3S8 := termBuilderExtends_trans hDss.2.1 hs12.2.1
      have hext08 := termBuilderExtends_trans hl3.2.1 hextL3S8
      set tot := mergeTerm (mergeTerm (mergeTerm baseSdd dssC) s12)
                   (mergeTerm (mergeTerm l1Tm l2Tm) (mergeTerm tm3 (#[], #[], vAbPay)))
      set acc1 : List RawEdge301 :=
        (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) :: e0
      have hst : capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (e0, s0) sn =
          (acc1, s8) := by
        unfold capSnStep
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hl3Eq]; dsimp only
        rw [hHeadEq]; dsimp only
        rw [hr7Eq]; dsimp only
        rw [hs12Eq]
      rw [hst]
      have hTotSp : TermSpecOf s8.fList s8.bList tot
          ((capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag).1.map (SymFaceDesc.eval tb))
          ((capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag).2.map (SymBndDesc.eval tb cert.e1Flag))
          (-2 * tb.pv vsi - 2 * tb.pv vA - 2 * tb.pv vB) := by
        have hm1 := TermSpecOf.merge (TermSpecOf.mono hext08 hbase) (TermSpecOf.mono hs12.2.1 hDss.2.2.2)
        have hm2 := TermSpecOf.merge hm1 hs12.2.2.2
        have hm3 := TermSpecOf.merge (TermSpecOf.mono hext08 hl1) (TermSpecOf.mono hext08 hl2)
        have hm4 := TermSpecOf.merge (TermSpecOf.mono hextL3S8 htm3Sp) (TermSpecOf.empty _ _ vAbPay)
        have hm5 := TermSpecOf.merge hm3 hm4
        have hm6 := TermSpecOf.merge hm2 hm5
        have hPiEq : (-2 * tb.pv vsi + 0 + 0 + (0 + 0 + (0 + vAbPay))) =
            -2 * tb.pv vsi - 2 * tb.pv vA - 2 * tb.pv vB := by dsimp only [vAbPay]; ring
        have hFEq :
            (List.map (SymFaceDesc.eval tb) (sddSymDescs meta_ sk pCur vsi) ++
              [(SymFaceDesc.eval tb ⟨vsi, vsn, dvj,
                2, if rs then 3 else 2, vsn, dvj, meta_.dssOdR.getD pCur 0, false, 0, 0,
                2, if ls then 3 else 2, dvj, vsi, meta_.dssOdL.getD pCur 0,
                2, 6, vsi, vsn, 0⟩)] ++
              List.map (SymFaceDesc.eval tb) fSss ++
              (List.map (SymFaceDesc.eval tb) l1SD.1 ++ List.map (SymFaceDesc.eval tb) l2SD.1 ++
                (List.map (SymFaceDesc.eval tb)
                  (linkSymDescs meta_ 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6
                    true true false 2 3 2 0 false true true (false, 0) (false, 0)
                    (m0 (befEdgeCount sB_.1)) (m0 (aftEdgeCount sn.1))).1 ++ []))) =
            (capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag).1.map (SymFaceDesc.eval tb) := by
          unfold capStepSymDescs dssSymDesc
          simp only [← hMetaEq, fSss, vsi, vsn, vA, vB, dvj, rs, ls, l1SD, l2SD, m0,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.append_nil]
        have hBEq :
            (([] ++ [] ++ []) ++
              (List.map (SymBndDesc.eval tb cert.e1Flag) l1SD.2 ++ List.map (SymBndDesc.eval tb cert.e1Flag) l2SD.2 ++
                (List.map (SymBndDesc.eval tb cert.e1Flag)
                  (linkSymDescs meta_ 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6
                    true true false 2 3 2 0 false true true (false, 0) (false, 0)
                    (m0 (befEdgeCount sB_.1)) (m0 (aftEdgeCount sn.1))).2 ++ []))) =
            (capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag).2.map (SymBndDesc.eval tb cert.e1Flag) := by
          unfold capStepSymDescs
          simp only [← hMetaEq, vsi, vsn, vA, vB, l1SD, l2SD, m0,
            List.map_append, List.append_assoc, List.append_nil, List.nil_append]
        rw [hPiEq, hFEq, hBEq] at hm6
        exact hm6
      have hrec := ih acc1 s8 hs12.1 hs12.2.2.1
        (TermSpecOf.mono hext08 hbase) (TermSpecOf.mono hext08 hl1) (TermSpecOf.mono hext08 hl2)
      refine ⟨hrec.1, termBuilderExtends_trans hext08 hrec.2.1, hrec.2.2.1,
        fun e he => hrec.2.2.2.1 e (List.mem_cons_of_mem _ he), ?_⟩
      intro sn' hsn' ha'
      simp only [List.mem_cons] at hsn'
      rcases hsn' with rfl | hrm
      · exact ⟨tot, hrec.2.2.2.1 _ List.mem_cons_self, TermSpecOf.mono hrec.2.1 hTotSp⟩
      · exact hrec.2.2.2.2 sn' hrm ha'
    · have hallf : allow pNxt sn.1 = false := Bool.eq_false_iff.mpr hall
      have hst : capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (e0, s0) sn = (e0, s0) := by
        unfold capSnStep; simp only [hallf, Bool.not_false, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hwf hcfg hbase hl1 hl2
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro sn' hsn' ha'
      simp only [List.mem_cons] at hsn'
      rcases hsn' with rfl | hrm
      · rw [hallf] at ha'; exact Bool.noConfusion ha'
      · exact hrec.2.2.2.2 sn' hrm ha'

private theorem capSBStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pPrev pCur pNxt : Nat) (sc sA_ : Nat × Nat) (diag : Nat)
    (baseSdd l1Tm : Array Nat × Array Nat × Int)
    (hMetaEq : meta_ = mkSkelMeta301 sk cert.modeId) :
    let vsi := meta_.sv pCur sc.1
    let dvj := meta_.dv.getD (sk.dssDeep.getD pCur 0) default
    let rs := sk.dssRightIsSdd.getD pCur false
    let ls := sk.dssLeftIsSdd.getD pCur false
    let vA := meta_.svCap 1 sA_.1 diag
    let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
    let l1SD := linkSymDescs meta_ 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6
      false false true 0 1 0 1 true true false (false, 0) (false, 0)
      (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sA_.1))
    ∀ (LsB : List (Nat × Nat)) (e0 : List RawEdge301) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      TermSpecOf s0.fList s0.bList baseSdd
        ((sddSymDescs meta_ sk pCur vsi).map (SymFaceDesc.eval tb)) [] (-2 * tb.pv vsi) →
      TermSpecOf s0.fList s0.bList l1Tm
        (l1SD.1.map (SymFaceDesc.eval tb)) (l1SD.2.map (SymBndDesc.eval tb cert.e1Flag)) 0 →
      let out := LsB.foldl (capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ e ∈ e0, e ∈ out.1) ∧
      (∀ sB_ ∈ LsB, gLo ≤ sB_.1 → sB_.1 ≤ cert.gmt →
        ∀ sn ∈ d3NextStates cert.modeId gMaxAll sB_, allow pNxt sn.1 = true →
          ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1 ∧
            let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
            TermSpecOf out.2.fList out.2.bList tot
              (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
              (-2 * tb.pv vsi - 2 * tb.pv vA - 2 * tb.pv (meta_.svCap 2 sB_.1 diag))) := by
  intro vsi dvj rs ls vA m0 l1SD LsB
  induction LsB with
  | nil =>
    intro e0 s0 hwf hcfg _ _
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h, fun _ h => by cases h⟩
  | cons sB_ rest ih =>
    intro e0 s0 hwf hcfg hbase hl1
    simp only [List.foldl_cons]
    by_cases hbad : (decide (sB_.1 < gLo) || decide (cert.gmt < sB_.1)) = true
    · have hst : capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm (e0, s0) sB_ = (e0, s0) := by
        unfold capSBStep; simp only [hbad, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hwf hcfg hbase hl1
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro sB' hsB' hlo hhi sn hsn hall
      simp only [List.mem_cons] at hsB'
      rcases hsB' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      · exact hrec.2.2.2.2 sB' hrm hlo hhi sn hsn hall
    · have hbadf : (decide (sB_.1 < gLo) || decide (cert.gmt < sB_.1)) = false := Bool.eq_false_iff.mpr hbad
      set vB := meta_.svCap 2 sB_.1 diag
      set l2Res := evalLinkStep301 meta_ s0 0 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6
        false true true 1 2 1 2 true false false
      have hl2 := evalLinkStep301_termSpec cert meta_ tb s0 0 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6
        false true true 1 2 1 2 true false false hwf hcfg
      have hHead : ∃ tm2, l2Res.1.head? = some ((false, 0), (false, 0), tm2) ∧
          let l2SD := linkSymDescs meta_ 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6
            false true true 1 2 1 2 true false false (false, 0) (false, 0)
            (m0 (befEdgeCount sA_.1)) (m0 (aftEdgeCount sB_.1))
          TermSpecOf l2Res.2.fList l2Res.2.bList tm2
            (l2SD.1.map (SymFaceDesc.eval tb)) (l2SD.2.map (SymBndDesc.eval tb cert.e1Flag)) 0 := by
        have hMem1 : ((false, 0), (false, 0), (false, 0), m0 (befEdgeCount sA_.1), m0 (aftEdgeCount sB_.1)) ∈
            psiSeqTrans301 (befEdgeCount sA_.1) (aftEdgeCount sB_.1) 0 0 := by
          simp [psiSeqTrans301, m0]
        obtain ⟨lv, hlv, _⟩ := hl2.2.2.2.2 _ _ _ _ _ hMem1
        cases hl : l2Res.1 with
        | nil => rw [hl] at hlv; cases hlv
        | cons hd tl =>
          have hhdMem : hd ∈ l2Res.1 := by rw [hl]; exact List.mem_cons_self
          obtain ⟨pO, mB, mA, hseq, hhdSp⟩ := hl2.2.2.2.1 hd hhdMem
          simp only [psiSeqTrans301, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hseq
          rcases hseq with ⟨h1, rfl, h2, rfl, rfl⟩
          rcases hd with ⟨p1, p2, tm2⟩
          dsimp only at h1 h2 hhdSp; subst h1; subst h2
          exact ⟨tm2, rfl, hhdSp⟩
      obtain ⟨tm2, hHeadEq, htm2Sp⟩ := hHead
      have hst : capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm (e0, s0) sB_ =
          (d3NextStates cert.modeId gMaxAll sB_).foldl
            (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm tm2 (-2 * tb.pv vA - 2 * tb.pv vB))
            (e0, l2Res.2) := by
        unfold capSBStep
        simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
        change (d3NextStates cert.modeId gMaxAll sB_).foldl
          (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm
            (match l2Res.1.head? with | some (_, _, tm) => tm | none => (#[], #[], 0))
            (-2 * tb.pv vA - 2 * tb.pv vB)) (e0, l2Res.2) = _
        rw [hHeadEq]
      rw [hst]
      set snRes := (d3NextStates cert.modeId gMaxAll sB_).foldl
        (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm tm2
          (-2 * tb.pv vA - 2 * tb.pv vB)) (e0, l2Res.2)
      have hSn := capSnStep_termSpec cert sk meta_ tb allow scIdx pPrev pCur pNxt sc sA_ sB_ diag
        baseSdd l1Tm tm2 hMetaEq (d3NextStates cert.modeId gMaxAll sB_) e0 l2Res.2 hl2.1 hl2.2.2.1
        (TermSpecOf.mono hl2.2.1 hbase) (TermSpecOf.mono hl2.2.1 hl1) htm2Sp
      have hextMid := termBuilderExtends_trans hl2.2.1 hSn.2.1
      have hrec := ih snRes.1 snRes.2 hSn.1 hSn.2.2.1 (TermSpecOf.mono hextMid hbase) (TermSpecOf.mono hextMid hl1)
      refine ⟨hrec.1, termBuilderExtends_trans hextMid hrec.2.1, hrec.2.2.1,
        fun e he => hrec.2.2.2.1 e (hSn.2.2.2.1 e he), ?_⟩
      intro sB' hsB' hlo hhi sn hsn hall
      simp only [List.mem_cons] at hsB'
      rcases hsB' with rfl | hrm
      · obtain ⟨tot, htot, htotSp⟩ := hSn.2.2.2.2 sn hsn hall
        exact ⟨tot, hrec.2.2.2.1 _ htot, TermSpecOf.mono hrec.2.1 htotSp⟩
      · exact hrec.2.2.2.2 sB' hrm hlo hhi sn hsn hall

private theorem capSAStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pPrev pCur pNxt : Nat) (sc : Nat × Nat) (diag : Nat)
    (baseSdd : Array Nat × Array Nat × Int)
    (hMetaEq : meta_ = mkSkelMeta301 sk cert.modeId) :
    let vsi := meta_.sv pCur sc.1
    let dvj := meta_.dv.getD (sk.dssDeep.getD pCur 0) default
    let rs := sk.dssRightIsSdd.getD pCur false
    let ls := sk.dssLeftIsSdd.getD pCur false
    ∀ (LsA : List (Nat × Nat)) (e0 : List RawEdge301) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      TermSpecOf s0.fList s0.bList baseSdd
        ((sddSymDescs meta_ sk pCur vsi).map (SymFaceDesc.eval tb)) [] (-2 * tb.pv vsi) →
      let out := LsA.foldl (capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd vsi dvj rs ls diag) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ e ∈ e0, e ∈ out.1) ∧
      (∀ sA_ ∈ LsA, gLo ≤ sA_.1 → sA_.1 ≤ cert.gmt →
        ∀ sB_ ∈ d3NextStates cert.modeId gMaxAll sA_, gLo ≤ sB_.1 → sB_.1 ≤ cert.gmt →
          ∀ sn ∈ d3NextStates cert.modeId gMaxAll sB_, allow pNxt sn.1 = true →
            ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1 ∧
              let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
              TermSpecOf out.2.fList out.2.bList tot
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv vsi - 2 * tb.pv (meta_.svCap 1 sA_.1 diag) - 2 * tb.pv (meta_.svCap 2 sB_.1 diag))) := by
  intro vsi dvj rs ls LsA
  induction LsA with
  | nil =>
    intro e0 s0 hwf hcfg _
    exact ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h, fun _ h => by cases h⟩
  | cons sA_ rest ih =>
    intro e0 s0 hwf hcfg hbase
    simp only [List.foldl_cons]
    by_cases hbad : (decide (sA_.1 < gLo) || decide (cert.gmt < sA_.1)) = true
    · have hst : capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd vsi dvj rs ls diag (e0, s0) sA_ = (e0, s0) := by
        unfold capSAStep; simp only [hbad, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hwf hcfg hbase
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro sA' hsA' hlo hhi sB' hsB' hloB hhiB sn hsn hall
      simp only [List.mem_cons] at hsA'
      rcases hsA' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      · exact hrec.2.2.2.2 sA' hrm hlo hhi sB' hsB' hloB hhiB sn hsn hall
    · have hbadf : (decide (sA_.1 < gLo) || decide (cert.gmt < sA_.1)) = false := Bool.eq_false_iff.mpr hbad
      set vA := meta_.svCap 1 sA_.1 diag
      set l1Res := evalLinkStep301 meta_ s0 0 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6
        false false true 0 1 0 1 true true false
      have hl1 := evalLinkStep301_termSpec cert meta_ tb s0 0 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6
        false false true 0 1 0 1 true true false hwf hcfg
      let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
      have hHead : ∃ tm1, l1Res.1.head? = some ((false, 0), (false, 0), tm1) ∧
          let l1SD := linkSymDescs meta_ 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6
            false false true 0 1 0 1 true true false (false, 0) (false, 0)
            (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sA_.1))
          TermSpecOf l1Res.2.fList l1Res.2.bList tm1
            (l1SD.1.map (SymFaceDesc.eval tb)) (l1SD.2.map (SymBndDesc.eval tb cert.e1Flag)) 0 := by
        have hMem1 : ((false, 0), (false, 0), (false, 0), m0 (befEdgeCount sc.1), m0 (aftEdgeCount sA_.1)) ∈
            psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sA_.1) 0 0 := by
          simp [psiSeqTrans301, m0]
        obtain ⟨lv, hlv, _⟩ := hl1.2.2.2.2 _ _ _ _ _ hMem1
        cases hl : l1Res.1 with
        | nil => rw [hl] at hlv; cases hlv
        | cons hd tl =>
          have hhdMem : hd ∈ l1Res.1 := by rw [hl]; exact List.mem_cons_self
          obtain ⟨pO, mB, mA, hseq, hhdSp⟩ := hl1.2.2.2.1 hd hhdMem
          simp only [psiSeqTrans301, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hseq
          rcases hseq with ⟨h1, rfl, h2, rfl, rfl⟩
          rcases hd with ⟨p1, p2, tm1⟩
          dsimp only at h1 h2 hhdSp; subst h1; subst h2
          exact ⟨tm1, rfl, hhdSp⟩
      obtain ⟨tm1, hHeadEq, htm1Sp⟩ := hHead
      have hst : capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd vsi dvj rs ls diag (e0, s0) sA_ =
          (d3NextStates cert.modeId gMaxAll sA_).foldl
            (capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA tm1)
            (e0, l1Res.2) := by
        unfold capSAStep
        simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
        change (d3NextStates cert.modeId gMaxAll sA_).foldl
          (capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA
            (match l1Res.1.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)))
          (e0, l1Res.2) = _
        rw [hHeadEq]
      rw [hst]
      set sbRes := (d3NextStates cert.modeId gMaxAll sA_).foldl
        (capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA tm1)
        (e0, l1Res.2)
      have hSB := capSBStep_termSpec cert sk meta_ tb gLo gMaxAll allow scIdx pPrev pCur pNxt sc sA_ diag
        baseSdd tm1 hMetaEq (d3NextStates cert.modeId gMaxAll sA_) e0 l1Res.2 hl1.1 hl1.2.2.1
        (TermSpecOf.mono hl1.2.1 hbase) htm1Sp
      have hextMid := termBuilderExtends_trans hl1.2.1 hSB.2.1
      have hrec := ih sbRes.1 sbRes.2 hSB.1 hSB.2.2.1 (TermSpecOf.mono hextMid hbase)
      refine ⟨hrec.1, termBuilderExtends_trans hextMid hrec.2.1, hrec.2.2.1,
        fun e he => hrec.2.2.2.1 e (hSB.2.2.2.1 e he), ?_⟩
      intro sA' hsA' hlo hhi sB' hsB' hloB hhiB sn hsn hall
      simp only [List.mem_cons] at hsA'
      rcases hsA' with rfl | hrm
      · obtain ⟨tot, htot, htotSp⟩ := hSB.2.2.2.2 sB' hsB' hloB hhiB sn hsn hall
        exact ⟨tot, hrec.2.2.2.1 _ htot, TermSpecOf.mono hrec.2.1 htotSp⟩
      · exact hrec.2.2.2.2 sA' hrm hlo hhi sB' hsB' hloB hhiB sn hsn hall

private theorem buildCapEdges301_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pPrev pCur pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (esIn : List RawEdge301) (sIn : TermBuilder301)
    (hMetaEq : meta_ = mkSkelMeta301 sk cert.modeId)
    (hwf : TermBuilderWF sIn) (hcfg : TermBuilderCfg sIn cert tb)
    (hbase : TermSpecOf sIn.fList sIn.bList baseSdd
      ((sddSymDescs meta_ sk pCur (meta_.sv pCur sc.1)).map (SymFaceDesc.eval tb)) []
      (-2 * tb.pv (meta_.sv pCur sc.1))) :
    let out := buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd esIn sIn
    TermBuilderWF out.2 ∧ TermBuilderExtends sIn out.2 ∧ TermBuilderCfg out.2 cert tb ∧
    (∀ e ∈ esIn, e ∈ out.1) ∧
    (∀ diag sA_ sB_ sn,
      diag ∈ ([0, 1] : List Nat) →
      sA_ ∈ d3NextStates cert.modeId gMaxAll sc → gLo ≤ sA_.1 → sA_.1 ≤ cert.gmt →
      sB_ ∈ d3NextStates cert.modeId gMaxAll sA_ → gLo ≤ sB_.1 → sB_.1 ≤ cert.gmt →
      sn ∈ d3NextStates cert.modeId gMaxAll sB_ → allow pNxt sn.1 = true →
      ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1 ∧
        let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
        TermSpecOf out.2.fList out.2.bList tot
          (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
          (-2 * tb.pv (meta_.sv pCur sc.1) - 2 * tb.pv (meta_.svCap 1 sA_.1 diag) -
           2 * tb.pv (meta_.svCap 2 sB_.1 diag))) := by
  unfold buildCapEdges301
  dsimp only [List.foldl_cons, List.foldl_nil]
  set rD0 := (d3NextStates cert.modeId gMaxAll sc).foldl
    (capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd
      (meta_.sv pCur sc.1) (meta_.dv.getD (sk.dssDeep.getD pCur 0) default)
      (sk.dssRightIsSdd.getD pCur false) (sk.dssLeftIsSdd.getD pCur false) 0) (esIn, sIn)
  have hD0 := capSAStep_termSpec cert sk meta_ tb gLo gMaxAll allow scIdx pPrev pCur pNxt sc 0 baseSdd
    hMetaEq (d3NextStates cert.modeId gMaxAll sc) esIn sIn hwf hcfg hbase
  have hD1 := capSAStep_termSpec cert sk meta_ tb gLo gMaxAll allow scIdx pPrev pCur pNxt sc 1 baseSdd
    hMetaEq (d3NextStates cert.modeId gMaxAll sc) rD0.1 rD0.2 hD0.1 hD0.2.2.1 (TermSpecOf.mono hD0.2.1 hbase)
  refine ⟨hD1.1, termBuilderExtends_trans hD0.2.1 hD1.2.1, hD1.2.2.1,
    fun e he => hD1.2.2.2.1 e (hD0.2.2.2.1 e he), ?_⟩
  intro diag sA_ sB_ sn hdiag hsA hloA hhiA hsB hloB hhiB hsn hall
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdiag
  rcases hdiag with rfl | rfl
  · obtain ⟨tot, htot, htotSp⟩ := hD0.2.2.2.2 sA_ hsA hloA hhiA sB_ hsB hloB hhiB sn hsn hall
    exact ⟨tot, hD1.2.2.2.1 _ htot, TermSpecOf.mono hD1.2.1 htotSp⟩
  · exact hD1.2.2.2.2 sA_ hsA hloA hhiA sB_ hsB hloB hhiB sn hsn hall

private theorem rawScStep_termSpec (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (tb : BndTable301) (gLo : Nat) (allow : Nat → Nat → Bool)
    (nodeSdd : Array (Array (Option (Array Nat × Array Nat × Int))))
    (earCoreByFm : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))))
    (pPrev pCur pNxt : Nat) (isEarStep isFm : Bool)
    (hMetaEq : meta_ = mkSkelMeta301 sk cert.modeId)
    (hIsEar : isEarStep = (meta_.earFu.contains pCur || meta_.earFm.contains pCur))
    (hIsFm : isFm = meta_.earFm.contains pCur)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) :
    let gMaxAll := max cert.gmc cert.gmt
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    ∀ (Lsc : List (Nat × Nat)) (es0 : List RawEdge301) (s0 : TermBuilder301),
      (∀ sc ∈ Lsc, allow pCur sc.1 = true → sc.1 ≤ gMaxAll ∧ gLo ≤ sc.1) →
      TermBuilderWF s0 → TermBuilderCfg s0 cert tb →
      (∀ g ≤ gMaxAll, gLo ≤ g → allow pCur g = true →
        ∃ tm, (nodeSdd.getD pCur #[]).getD g none = some tm ∧
          TermSpecOf s0.fList s0.bList tm
            ((sddSymDescs meta_ sk pCur (meta_.sv pCur g)).map (SymFaceDesc.eval tb)) []
            (-2 * tb.pv (meta_.sv pCur g))) →
      let out := Lsc.foldl (rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm) (es0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ e ∈ es0, e ∈ out.1) ∧
      (∀ sc ∈ Lsc, allow pCur sc.1 = true →
        ∀ sn ∈ d3NextStates cert.modeId gMaxAll sc, allow pNxt sn.1 = true →
          ∀ psIn psOr psOut mBef mAft,
            (psIn, psOr, psOut, mBef, mAft) ∈
              psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
            if isFm then
              ∀ rep gf ect, (gf, sc.1, sn.1, ect) ∈ earCoreByFm.getD pCur [] →
                TermSpecOf s0.fList s0.bList ect
                  ((earSymDescs meta_ sk rep (meta_.sv pPrev gf) (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1)).map
                    (SymFaceDesc.eval tb)) [] 0 →
                ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                  !psIn.1 && psOut.1, false, 0, gf, tm) ∈ out.1 ∧
                  let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                    psIn psOr mBef mAft (some (rep, gf))
                  TermSpecOf out.2.fList out.2.bList tm
                    (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                    (-2 * tb.pv (meta_.sv pCur sc.1))
            else
              ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, 0, tm) ∈ out.1 ∧
                let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                  psIn psOr mBef mAft none
                TermSpecOf out.2.fList out.2.bList tm
                  (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                  (-2 * tb.pv (meta_.sv pCur sc.1))) ∧
      (cert.c2Flag = 0 → ∀ e ∈ out.1, e ∈ es0 ∨
        ∃ sc ∈ Lsc, allow pCur sc.1 = true ∧
          ∃ sn ∈ d3NextStates cert.modeId gMaxAll sc, allow pNxt sn.1 = true ∧
            ∃ psIn psOr psOut mBef mAft,
              (psIn, psOr, psOut, mBef, mAft) ∈
                psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode ∧
              if isFm then
                ∃ gf ect, (gf, sc.1, sn.1, ect) ∈ earCoreByFm.getD pCur [] ∧
                  e.1 = scIdx sc ∧ e.2.1 = scIdx sn ∧ e.2.2.1 = sc.1 ∧ e.2.2.2.1 = sn.1 ∧
                  e.2.2.2.2.1 = psIn.1 ∧ e.2.2.2.2.2.1 = psIn.2 ∧
                  e.2.2.2.2.2.2.1 = psOut.1 ∧ e.2.2.2.2.2.2.2.1 = psOut.2 ∧
                  e.2.2.2.2.2.2.2.2.1 = (!psIn.1 && psOut.1) ∧
                  e.2.2.2.2.2.2.2.2.2.1 = false ∧ e.2.2.2.2.2.2.2.2.2.2.1 = 0 ∧
                  e.2.2.2.2.2.2.2.2.2.2.2.1 = gf ∧
                  (∀ rep, TermSpecOf s0.fList s0.bList ect
                      ((earSymDescs meta_ sk rep (meta_.sv pPrev gf) (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1)).map
                        (SymFaceDesc.eval tb)) [] 0 →
                    let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                      psIn psOr mBef mAft (some (rep, gf))
                    TermSpecOf out.2.fList out.2.bList e.2.2.2.2.2.2.2.2.2.2.2.2
                      (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                      (-2 * tb.pv (meta_.sv pCur sc.1)))
              else
                e.1 = scIdx sc ∧ e.2.1 = scIdx sn ∧ e.2.2.1 = sc.1 ∧ e.2.2.2.1 = sn.1 ∧
                e.2.2.2.2.1 = psIn.1 ∧ e.2.2.2.2.2.1 = psIn.2 ∧
                e.2.2.2.2.2.2.1 = psOut.1 ∧ e.2.2.2.2.2.2.2.1 = psOut.2 ∧
                e.2.2.2.2.2.2.2.2.1 = (!psIn.1 && psOut.1) ∧
                e.2.2.2.2.2.2.2.2.2.1 = false ∧ e.2.2.2.2.2.2.2.2.2.2.1 = 0 ∧
                e.2.2.2.2.2.2.2.2.2.2.2.1 = 0 ∧
                let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                  psIn psOr mBef mAft none
                TermSpecOf out.2.fList out.2.bList e.2.2.2.2.2.2.2.2.2.2.2.2
                  (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                  (-2 * tb.pv (meta_.sv pCur sc.1))) ∧
      (cert.c2Flag ≠ 0 →
        ∀ sc ∈ Lsc, allow pCur sc.1 = true →
          ∀ diag sA_ sB_ sn,
            diag ∈ ([0, 1] : List Nat) →
            sA_ ∈ d3NextStates cert.modeId gMaxAll sc → gLo ≤ sA_.1 → sA_.1 ≤ cert.gmt →
            sB_ ∈ d3NextStates cert.modeId gMaxAll sA_ → gLo ≤ sB_.1 → sB_.1 ≤ cert.gmt →
            sn ∈ d3NextStates cert.modeId gMaxAll sB_ → allow pNxt sn.1 = true →
            ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1 ∧
              let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
              TermSpecOf out.2.fList out.2.bList tot
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv (meta_.sv pCur sc.1) - 2 * tb.pv (meta_.svCap 1 sA_.1 diag) -
                 2 * tb.pv (meta_.svCap 2 sB_.1 diag))) := by
  intro gMaxAll states scIdx Lsc
  induction Lsc with
  | nil =>
    intro es0 s0 _ hwf hcfg _
    refine ⟨hwf, termBuilderExtends_refl s0, hcfg, fun _ h => h,
      fun _ h => by simp at h, fun _ _ h => Or.inl h, fun _ _ h => by simp at h⟩
  | cons sc rest ih =>
    intro es0 s0 hBnd hwf hcfg hnode
    simp only [List.foldl_cons]
    have hscB := hBnd sc List.mem_cons_self
    have hrestB : ∀ x ∈ rest, allow pCur x.1 = true → x.1 ≤ gMaxAll ∧ gLo ≤ x.1 :=
      fun x hx => hBnd x (List.mem_cons_of_mem _ hx)
    by_cases hall : allow pCur sc.1 = true
    · obtain ⟨tmBase, htmBaseEq, hbaseSp⟩ := hnode sc.1 (hscB hall).1 (hscB hall).2 hall
      have hBaseGet : ((nodeSdd.getD pCur #[]).getD sc.1 none).getD (#[], #[], 0) = tmBase := by
        rw [htmBaseEq]; rfl
      set resOrd := (d3NextStates cert.modeId gMaxAll sc).foldl
        (rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc (meta_.sv pCur sc.1) tmBase)
        (es0, s0)
      have hOrd := rawSnStep_termSpec cert sk meta_ tb allow earCoreByFm pCur pPrev pNxt isEarStep isFm
        sc tmBase gMaxAll hMetaEq hIsEar hIsFm hm
        (d3NextStates cert.modeId gMaxAll sc) es0 s0 hwf hcfg hbaseSp
      set mid : List RawEdge301 × TermBuilder301 :=
        if cert.c2Flag == 0 then resOrd
        else buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc tmBase resOrd.1 resOrd.2
      have hst : rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm (es0, s0) sc = mid := by
        unfold rawScStep; simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBaseGet]; rfl
      rw [hst]
      have hMid : TermBuilderWF mid.2 ∧ TermBuilderExtends s0 mid.2 ∧ TermBuilderCfg mid.2 cert tb ∧
          (∀ e ∈ resOrd.1, e ∈ mid.1) ∧
          (cert.c2Flag = 0 → mid = resOrd) ∧
          (cert.c2Flag ≠ 0 →
            ∀ diag sA_ sB_ sn,
              diag ∈ ([0, 1] : List Nat) →
              sA_ ∈ d3NextStates cert.modeId gMaxAll sc → gLo ≤ sA_.1 → sA_.1 ≤ cert.gmt →
              sB_ ∈ d3NextStates cert.modeId gMaxAll sA_ → gLo ≤ sB_.1 → sB_.1 ≤ cert.gmt →
              sn ∈ d3NextStates cert.modeId gMaxAll sB_ → allow pNxt sn.1 = true →
              ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ mid.1 ∧
                let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
                TermSpecOf mid.2.fList mid.2.bList tot
                  (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                  (-2 * tb.pv (meta_.sv pCur sc.1) - 2 * tb.pv (meta_.svCap 1 sA_.1 diag) -
                   2 * tb.pv (meta_.svCap 2 sB_.1 diag))) := by
        dsimp only [mid]
        by_cases hc2 : (cert.c2Flag == 0) = true
        · simp only [hc2, ↓reduceIte]
          exact ⟨hOrd.1, hOrd.2.1, hOrd.2.2.1, fun _ h => h, fun _ => trivial,
            fun hne => absurd (beq_iff_eq.mp hc2) hne⟩
        · have hc2f : (cert.c2Flag == 0) = false := Bool.eq_false_iff.mpr hc2
          simp only [hc2f, Bool.false_eq_true, ↓reduceIte]
          have hCap := buildCapEdges301_termSpec cert sk meta_ tb gLo gMaxAll allow scIdx pPrev pCur pNxt sc tmBase
            resOrd.1 resOrd.2 hMetaEq hOrd.1 hOrd.2.2.1 (TermSpecOf.mono hOrd.2.1 hbaseSp)
          exact ⟨hCap.1, termBuilderExtends_trans hOrd.2.1 hCap.2.1, hCap.2.2.1, hCap.2.2.2.1,
            fun h0 => absurd (beq_iff_eq.mpr h0) hc2, fun _ => hCap.2.2.2.2⟩
      have hrec := ih mid.1 mid.2 hrestB hMid.1 hMid.2.2.1
        (fun g hg hlo ha => by
          obtain ⟨tm, htm, hsp⟩ := hnode g hg hlo ha
          exact ⟨tm, htm, TermSpecOf.mono hMid.2.1 hsp⟩)
      refine ⟨hrec.1, termBuilderExtends_trans hMid.2.1 hrec.2.1, hrec.2.2.1,
        fun e he => hrec.2.2.2.1 e (hMid.2.2.2.1 e (hOrd.2.2.2.1 e he)), ?_, ?_, ?_⟩
      · intro sc' hsc' hall' sn hsn halln psIn psOr psOut mBef mAft hseq
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · have hO := hOrd.2.2.2.2.1 sn hsn halln psIn psOr psOut mBef mAft hseq
          have hextOR : TermBuilderExtends resOrd.2
              (rest.foldl (rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm) mid).2 := by
            dsimp only [mid] at hMid hrec ⊢
            by_cases hc2 : (cert.c2Flag == 0) = true
            · simp only [hc2, ↓reduceIte] at hrec ⊢; exact hrec.2.1
            · have hc2f : (cert.c2Flag == 0) = false := Bool.eq_false_iff.mpr hc2
              simp only [hc2f, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
              have hCap := buildCapEdges301_termSpec cert sk meta_ tb gLo gMaxAll allow scIdx pPrev pCur pNxt sc' tmBase
                resOrd.1 resOrd.2 hMetaEq hOrd.1 hOrd.2.2.1 (TermSpecOf.mono hOrd.2.1 hbaseSp)
              exact termBuilderExtends_trans hCap.2.1 hrec.2.1
          cases isFm with
          | false =>
            obtain ⟨tm, htm, hsp⟩ := hO
            exact ⟨tm, hrec.2.2.2.1 _ (hMid.2.2.2.1 _ htm), TermSpecOf.mono hextOR hsp⟩
          | true =>
            intro rep gf ect hect hEarSp
            obtain ⟨tm, htm, hsp⟩ := hO rep gf ect hect hEarSp
            exact ⟨tm, hrec.2.2.2.1 _ (hMid.2.2.2.1 _ htm), TermSpecOf.mono hextOR hsp⟩
        · have hR := hrec.2.2.2.2.1 sc' hrm hall' sn hsn halln psIn psOr psOut mBef mAft hseq
          cases isFm with
          | false => exact hR
          | true => intro rep gf ect hect hEarSp; exact hR rep gf ect hect (TermSpecOf.mono hMid.2.1 hEarSp)
      · intro hc20 e he
        rcases hrec.2.2.2.2.2.1 hc20 e he with hin | ⟨sc', hsc', ha', sn', hsn', han', pI, pO, pU, mB, mA, hseq, hbody⟩
        · rw [hMid.2.2.2.2.1 hc20] at hin
          rcases hOrd.2.2.2.2.2 e hin with he0 | ⟨sn', hsn', han', pI, pO, pU, mB, mA, hseq, hbody⟩
          · exact Or.inl he0
          · right
            refine ⟨sc, List.mem_cons_self, hall, sn', hsn', han', pI, pO, pU, mB, mA, hseq, ?_⟩
            have hextR : TermBuilderExtends resOrd.2
                (rest.foldl (rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm) mid).2 := by
              have hmEq := hMid.2.2.2.2.1 hc20
              simpa [hmEq] using hrec.2.1
            cases isFm with
            | false =>
              obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hsp⟩ := hbody
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, TermSpecOf.mono hextR hsp⟩
            | true =>
              obtain ⟨gf, ect, hect, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hsp⟩ := hbody
              exact ⟨gf, ect, hect, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                fun rep hEarSp => TermSpecOf.mono hextR (hsp rep hEarSp)⟩
        · right
          refine ⟨sc', List.mem_cons_of_mem _ hsc', ha', sn', hsn', han', pI, pO, pU, mB, mA, hseq, ?_⟩
          cases isFm with
          | false => exact hbody
          | true =>
            obtain ⟨gf, ect, hect, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hsp⟩ := hbody
            exact ⟨gf, ect, hect, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
              fun rep hEarSp => hsp rep (TermSpecOf.mono hMid.2.1 hEarSp)⟩
      · intro hc2ne sc' hsc' hall' diag sA_ sB_ sn hdiag hsA hloA hhiA hsB hloB hhiB hsn halln
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · obtain ⟨tot, htot, htotSp⟩ := hMid.2.2.2.2.2 hc2ne diag sA_ sB_ sn hdiag hsA hloA hhiA hsB hloB hhiB hsn halln
          exact ⟨tot, hrec.2.2.2.1 _ htot, TermSpecOf.mono hrec.2.1 htotSp⟩
        · exact hrec.2.2.2.2.2.2 hc2ne sc' hrm hall' diag sA_ sB_ sn hdiag hsA hloA hhiA hsB hloB hhiB hsn halln
    · have hallf : allow pCur sc.1 = false := Bool.eq_false_iff.mpr hall
      have hst : rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm (es0, s0) sc = (es0, s0) := by
        unfold rawScStep; simp only [hallf, Bool.not_false, ↓reduceIte]
      rw [hst]
      have hrec := ih es0 s0 hrestB hwf hcfg hnode
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_, ?_⟩
      · intro sc' hsc' hall'
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · rw [hallf] at hall'; exact Bool.noConfusion hall'
        · exact hrec.2.2.2.2.1 sc' hrm hall'
      · intro hc20 e he
        rcases hrec.2.2.2.2.2.1 hc20 e he with he0 | ⟨sc', hsc', hrest⟩
        · exact Or.inl he0
        · exact Or.inr ⟨sc', List.mem_cons_of_mem _ hsc', hrest⟩
      · intro hc2ne sc' hsc' hall'
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · rw [hallf] at hall'; exact Bool.noConfusion hall'
        · exact hrec.2.2.2.2.2.2 hc2ne sc' hrm hall'

/-- **Master `buildItem301RawGraph` Exact Key/Slot Traceability Theorem**:
proves exact `TermSpecOf` for:
1. `fixedTerm` (`dddSymDescs` + `fixedPi0`),
2. every emitted ordinary raw edge (existence for all valid `e1 ∈ {0, 1}` sequences, AND
   exact universal uniqueness when `e1Flag = 0, c2Flag = 0, skel301WellFormed = true`),
3. every emitted single-`C6` cap raw edge (`c2Flag ≠ 0`, both `diag = 0, 1` and all `(sA, sB)`). -/
theorem buildItem301RawGraph_termSpec
    (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) (hTbDen : tb.den = cert.den)
    (hKPos : 0 < sk.K) :
    let meta_ := mkSkelMeta301 sk cert.modeId
    let K := sk.K
    let gLo := if cert.modeId == 2 then 1 else 0
    let gMaxAll := max cert.gmc cert.gmt
    let allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
    let fixedPi0 : Int := -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0
    let res := buildItem301RawGraph cert sk tb
    let (fixedTerm, rawSteps, st4) := res
    rawSteps.size = K ∧
    TermSpecOf st4.fList st4.bList fixedTerm
      ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) [] fixedPi0 ∧
    (∀ t < K,
      let pCur := ring.getD t 0
      let pPrev := (pCur + K - 1) % K
      let pNxt := (pCur + 1) % K
      ∀ sc sn : K301LocalState,
        k301ValidState gMaxAll sc = true → k301ValidState gMaxAll sn = true →
        k301ValidStep sc sn = true → allow pCur sc.1 = true → allow pNxt sn.1 = true →
        ∀ psIn psOr psOut mBef mAft,
          (psIn, psOr, psOut, mBef, mAft) ∈
            psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
          if meta_.earFm.contains pCur then
            skel301WellFormed cert sk = true →
            ∀ rep fu fv, (rep, fu, pCur, fv) ∈ meta_.ears.toList →
              1 ≤ sc.1 → sc.1 ≤ cert.gmt → gLo ≤ sn.1 → sn.1 ≤ cert.gmc →
              ∀ gf, gLo ≤ gf → gf ≤ cert.gmc → allow pPrev gf = true →
                ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
                  psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, gf, tm) ∈
                  (rawSteps.getD t #[]).toList ∧
                  let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                    psIn psOr mBef mAft (some (rep, gf))
                  TermSpecOf st4.fList st4.bList tm
                    (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                    (-2 * tb.pv (meta_.sv pCur sc.1))
          else
            ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, 0, tm) ∈
              (rawSteps.getD t #[]).toList ∧
              let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                psIn psOr mBef mAft none
              TermSpecOf st4.fList st4.bList tm
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv (meta_.sv pCur sc.1))) ∧
    (cert.e1Flag = 0 → cert.c2Flag = 0 → skel301WellFormed cert sk = true →
      ∀ t < K,
        let pCur := ring.getD t 0
        let pPrev := (pCur + K - 1) % K
        let pNxt := (pCur + 1) % K
        ∀ sc sn : K301LocalState,
          k301ValidState gMaxAll sc = true → k301ValidState gMaxAll sn = true →
          ∀ cg tm,
            (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              false, 0, false, 0, false, false, 0, cg, tm) ∈ (rawSteps.getD t #[]).toList →
            let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
            if meta_.earFm.contains pCur then
              ∀ rep fu fv, (rep, fu, pCur, fv) ∈ meta_.ears.toList →
                let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                  (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) (some (rep, cg))
                TermSpecOf st4.fList st4.bList tm
                  (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb 0))
                  (-2 * tb.pv (meta_.sv pCur sc.1))
            else
              let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) none
              TermSpecOf st4.fList st4.bList tm
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb 0))
                (-2 * tb.pv (meta_.sv pCur sc.1))) ∧
    (cert.c2Flag ≠ 0 →
      ∀ t < K,
        let pCur := ring.getD t 0
        let pPrev := (pCur + K - 1) % K
        let pNxt := (pCur + 1) % K
        ∀ sc sn : K301LocalState,
          k301ValidState gMaxAll sc = true → k301ValidState gMaxAll sn = true →
          allow pCur sc.1 = true → allow pNxt sn.1 = true →
          ∀ diag sA_ sB_,
            diag ∈ ([0, 1] : List Nat) →
            k301ValidState cert.gmt sA_ = true → gLo ≤ sA_.1 →
            k301ValidState cert.gmt sB_ = true → gLo ≤ sB_.1 →
            k301ValidStep sc sA_ = true → k301ValidStep sA_ sB_ = true → k301ValidStep sB_ sn = true →
            ∃ tot, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈
              (rawSteps.getD t #[]).toList ∧
              let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
              TermSpecOf st4.fList st4.bList tot
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv (meta_.sv pCur sc.1) - 2 * tb.pv (meta_.svCap 1 sA_.1 diag) -
                 2 * tb.pv (meta_.svCap 2 sB_.1 diag))) := by
  set meta_ := mkSkelMeta301 sk cert.modeId
  set K := sk.K
  set gLo := if cert.modeId == 2 then 1 else 0
  set gMaxAll := max cert.gmc cert.gmt
  set states := d3States cert.modeId gMaxAll
  set allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  set ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  set scIdx : Nat × Nat → Nat := fun sc => match states.findIdx? (· == sc) with | some k => k | none => 0
  set st0 : TermBuilder301 :=
    { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
      collectOnly := false, tb, coll := ⟨K2Map.empty 16, K2Map.empty 16, K2Map.empty 16⟩,
      fIdxMap := K2Map.empty 1024, fList := #[], bIdxMap := K2Map.empty 512, bList := #[] }
  set fixedPi0 : Int := -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0
  set r1 := sk.dddEdgeNbrs.foldl (dddStep301 meta_) ((#[], #[], fixedPi0), st0)
  set r2 := (List.range K).foldl (nodeSddOuterStep sk meta_ tb gLo gMaxAll allow) (#[], r1.2)
  set r3 := meta_.ears.foldl (earOuterStep cert sk meta_ gLo allow) (Array.replicate K [], r2.2)
  set r4 := (List.range K).foldl (rawStepT cert sk meta_ tb gLo gMaxAll allow scIdx ring r2.1 r3.1) (#[], r3.2)
  have hEqBuild : buildItem301RawGraph cert sk tb = (r1.1, r4.1, r4.2) := rfl
  dsimp only
  rw [hEqBuild]
  have hst0WF : TermBuilderWF st0 := ⟨k2Map_empty_entrySound _ 1024, k2Map_empty_entrySound _ 512⟩
  have hst0Cfg : TermBuilderCfg st0 cert tb := ⟨rfl, rfl, hTbDen.symm, rfl⟩
  have hr1 : TermBuilderWF r1.2 ∧ TermBuilderExtends st0 r1.2 ∧ TermBuilderCfg r1.2 cert tb ∧
      TermSpecOf r1.2.fList r1.2.bList r1.1 ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) [] fixedPi0 := by
    have h := dddStep301_termSpec cert meta_ tb sk.dddEdgeNbrs.toList (#[], #[], fixedPi0) st0 [] fixedPi0
      hst0WF hst0Cfg (TermSpecOf.empty _ _ _)
    rw [Array.foldl_toList] at h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have hF : [] ++ sk.dddEdgeNbrs.toList.map
        (fun (d0, d1, d2, f12, f20, f01) =>
          let v0 := meta_.dv.getD d0 default
          let v1 := meta_.dv.getD d1 default
          let v2 := meta_.dv.getD d2 default
          (⟨v0, v1, v2, 1, f12, v1, v2, 0, false, 0, 0, 1, f20, v2, v0, 0, 1, f01, v0, v1, 0⟩ : SymFaceDesc).eval tb) =
        (dddSymDescs meta_ sk).map (SymFaceDesc.eval tb) := by
      simp [dddSymDescs, List.map_map]
    rw [hF] at h
    exact h.2.2.2
  have hr2 := nodeSddOuterStep_termSpec cert sk meta_ tb gLo gMaxAll allow K r1.2 hr1.1 hr1.2.2.1
  have hr3 : r3.1.size = K ∧ TermBuilderWF r3.2 ∧ TermBuilderExtends r2.2 r3.2 ∧
      TermBuilderCfg r3.2 cert tb ∧
      ((meta_.ears.toList.map (fun (_, _, fm, _) => fm)).Nodup →
        (∀ e ∈ meta_.ears.toList, e.2.2.1 < K) →
        ∀ rep fu fm fv, (rep, fu, fm, fv) ∈ meta_.ears.toList →
          (∀ gf gm gv ect, (gf, gm, gv, ect) ∈ r3.1.getD fm [] →
            TermSpecOf r3.2.fList r3.2.bList ect
              ((earSymDescs meta_ sk rep (meta_.sv fu gf) (meta_.sv fm gm) (meta_.sv fv gv)).map
                (SymFaceDesc.eval tb)) [] 0) ∧
          (∀ gf gm gv,
            gLo ≤ gf → gf ≤ cert.gmc → allow fu gf = true →
            1 ≤ gm → gm ≤ cert.gmt → allow fm gm = true →
            gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
            ∃ ect, (gf, gm, gv, ect) ∈ r3.1.getD fm [] ∧
              TermSpecOf r3.2.fList r3.2.bList ect
                ((earSymDescs meta_ sk rep (meta_.sv fu gf) (meta_.sv fm gm) (meta_.sv fv gv)).map
                  (SymFaceDesc.eval tb)) [] 0)) := by
    dsimp only [r3]; rw [← Array.foldl_toList]
    have h := earOuterStep_termSpec cert sk meta_ tb gLo allow meta_.ears.toList
      (Array.replicate K []) r2.2 hr2.2.1 hr2.2.2.2.1
    refine ⟨by simpa using h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hnd hlt => h.2.2.2.2.2 hnd (fun e he => by simp; exact hlt e he)⟩
  have hGLo0 : gLo = 0 := by
    rcases hm with h1 | h3
    · simp [gLo, h1]
    · simp [gLo, h3]
  have hStatesBnd : ∀ (pCur : Nat), ∀ sc ∈ states, allow pCur sc.1 = true → sc.1 ≤ gMaxAll ∧ gLo ≤ sc.1 := by
    intro pCur sc _ hall
    unfold allow allowedG301 at hall
    simp only [Bool.and_eq_true] at hall
    have h2 := hall.2
    split_ifs at h2 <;> (simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega)
  have hScIdxInj : ∀ s1 s2 : Nat × Nat, s1 ∈ states → s2 ∈ states → scIdx s1 = scIdx s2 → s1 = s2 := by
    intro s1 s2 h1 h2 heq
    have hf : ∀ s ∈ states, ∃ (i : Nat) (hi : i < states.length), states.findIdx? (· == s) = some i ∧ states[i]'hi = s := by
      intro s hs
      cases hfi : states.findIdx? (· == s) with
      | none =>
        exfalso
        have hfalse := (List.findIdx?_eq_none_iff.mp hfi) s hs
        simp at hfalse
      | some i =>
        have hi := List.findIdx?_eq_some_iff_findIdx_eq.mp hfi
        have hlt : i < states.length := by
          rw [← hi.2]; exact List.findIdx_lt_length_of_exists ⟨s, hs, by simp⟩
        have hpred : (states[i]'hlt == s) = true := by
          have hfeq : states.findIdx (· == s) = i := hi.2
          subst hfeq
          exact List.findIdx_getElem (w := hlt)
        exact ⟨i, hlt, rfl, beq_iff_eq.mp hpred⟩
    obtain ⟨i1, hi1, hfi1, hg1⟩ := hf s1 h1
    obtain ⟨i2, hi2, hfi2, hg2⟩ := hf s2 h2
    dsimp only [scIdx] at heq
    rw [hfi1, hfi2] at heq
    subst heq
    exact hg1.symm.trans hg2
  have hStepLoop : ∀ (n : Nat) (hn : n ≤ K),
      let out := (List.range n).foldl (rawStepT cert sk meta_ tb gLo gMaxAll allow scIdx ring r2.1 r3.1) (#[], r3.2)
      out.1.size = n ∧ TermBuilderWF out.2 ∧ TermBuilderExtends r3.2 out.2 ∧ TermBuilderCfg out.2 cert tb ∧
      (∀ t < n,
        let pCur := ring.getD t 0
        let pPrev := (pCur + K - 1) % K
        let pNxt := (pCur + 1) % K
        ∀ sc sn : K301LocalState,
          k301ValidState gMaxAll sc = true → k301ValidState gMaxAll sn = true →
          k301ValidStep sc sn = true → allow pCur sc.1 = true → allow pNxt sn.1 = true →
          ∀ psIn psOr psOut mBef mAft,
            (psIn, psOr, psOut, mBef, mAft) ∈
              psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
            if meta_.earFm.contains pCur then
              ∀ rep gf ect, (gf, sc.1, sn.1, ect) ∈ r3.1.getD pCur [] →
                TermSpecOf r3.2.fList r3.2.bList ect
                  ((earSymDescs meta_ sk rep (meta_.sv pPrev gf) (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1)).map
                    (SymFaceDesc.eval tb)) [] 0 →
                ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
                  psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, gf, tm) ∈
                  (out.1.getD t #[]).toList ∧
                  let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                    psIn psOr mBef mAft (some (rep, gf))
                  TermSpecOf out.2.fList out.2.bList tm
                    (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                    (-2 * tb.pv (meta_.sv pCur sc.1))
            else
              ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
                psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, 0, tm) ∈
                (out.1.getD t #[]).toList ∧
                let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                  psIn psOr mBef mAft none
                TermSpecOf out.2.fList out.2.bList tm
                  (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                  (-2 * tb.pv (meta_.sv pCur sc.1))) ∧
      (cert.e1Flag = 0 → cert.c2Flag = 0 → ∀ t < n,
        let pCur := ring.getD t 0
        let pPrev := (pCur + K - 1) % K
        let pNxt := (pCur + 1) % K
        ∀ sc sn : K301LocalState,
          k301ValidState gMaxAll sc = true → k301ValidState gMaxAll sn = true →
          ∀ cg tm,
            (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              false, 0, false, 0, false, false, 0, cg, tm) ∈ (out.1.getD t #[]).toList →
            let m0 (m : Nat) := List.replicate m (false, (0 : Int), (0 : Int))
            if meta_.earFm.contains pCur then
              ∀ rep, (∀ gf' gm' gv' ect', (gf', gm', gv', ect') ∈ r3.1.getD pCur [] →
                  TermSpecOf r3.2.fList r3.2.bList ect'
                    ((earSymDescs meta_ sk rep (meta_.sv pPrev gf') (meta_.sv pCur gm') (meta_.sv pNxt gv')).map
                      (SymFaceDesc.eval tb)) [] 0) →
                let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                  (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) (some (rep, cg))
                TermSpecOf out.2.fList out.2.bList tm
                  (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb 0))
                  (-2 * tb.pv (meta_.sv pCur sc.1))
            else
              let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
                (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) none
              TermSpecOf out.2.fList out.2.bList tm
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb 0))
                (-2 * tb.pv (meta_.sv pCur sc.1))) ∧
      (cert.c2Flag ≠ 0 → ∀ t < n,
        let pCur := ring.getD t 0
        let pPrev := (pCur + K - 1) % K
        let pNxt := (pCur + 1) % K
        ∀ sc sn : K301LocalState,
          k301ValidState gMaxAll sc = true → k301ValidState gMaxAll sn = true →
          allow pCur sc.1 = true → allow pNxt sn.1 = true →
          ∀ diag sA_ sB_,
            diag ∈ ([0, 1] : List Nat) →
            k301ValidState cert.gmt sA_ = true → gLo ≤ sA_.1 →
            k301ValidState cert.gmt sB_ = true → gLo ≤ sB_.1 →
            k301ValidStep sc sA_ = true → k301ValidStep sA_ sB_ = true → k301ValidStep sB_ sn = true →
            ∃ tot, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈
              (out.1.getD t #[]).toList ∧
              let sd := capStepSymDescs sk cert.modeId pPrev pCur pNxt sc sA_ sB_ sn diag
              TermSpecOf out.2.fList out.2.bList tot
                (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb cert.e1Flag))
                (-2 * tb.pv (meta_.sv pCur sc.1) - 2 * tb.pv (meta_.svCap 1 sA_.1 diag) -
                 2 * tb.pv (meta_.svCap 2 sB_.1 diag))) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨rfl, hr3.2.1, termBuilderExtends_refl _, hr3.2.2.2.1,
        fun _ h => by omega, fun _ _ _ h => by omega, fun _ _ h => by omega⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hszP, hwfP, hextP, hcfgP, hordP, huniqP, hcapP⟩ := ih (by omega)
      generalize hPrevEq : (List.range k).foldl (rawStepT cert sk meta_ tb gLo gMaxAll allow scIdx ring r2.1 r3.1) (#[], r3.2) = prev at hszP hwfP hextP hcfgP hordP huniqP hcapP ⊢
      rcases prev with ⟨prevArr, prevSt⟩
      set pCur := ring.getD k 0
      set pPrev := (pCur + K - 1) % K
      set pNxt := (pCur + 1) % K
      set isEarStep := meta_.earFu.contains pCur || meta_.earFm.contains pCur
      set isFm := meta_.earFm.contains pCur
      have hpCurLt : pCur < K := by
        dsimp only [pCur, ring]
        rw [array_getD_eq_getElem' _ (by simp; omega)]
        simp [Nat.mod_lt _ hKPos]
      have hext2P := termBuilderExtends_trans hr3.2.2.1 hextP
      have hSc := rawScStep_termSpec cert sk meta_ tb gLo allow r2.1 r3.1 pPrev pCur pNxt isEarStep isFm
        rfl rfl rfl hm states [] prevSt (hStatesBnd pCur) hwfP hcfgP
        (fun g hg hlo ha => by
          obtain ⟨tm, htm, hsp⟩ := hr2.2.2.2.2 pCur hpCurLt g hg hlo ha
          exact ⟨tm, htm, TermSpecOf.mono hext2P hsp⟩)
      unfold rawStepT
      dsimp only
      generalize hStepEq : states.foldl
        (rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx r2.1 r3.1 pCur pPrev pNxt isEarStep isFm)
        ([], prevSt) = stepRes at hSc ⊢
      rcases stepRes with ⟨edgesT, sNext⟩
      refine ⟨by simp [hszP], hSc.1, termBuilderExtends_trans hextP hSc.2.1, hSc.2.2.1, ?_, ?_, ?_⟩
      · intro t ht
        by_cases htk : t < k
        · rw [array_push_getD_lt' prevArr _ #[] (by rw [hszP]; exact htk)]
          intro sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
          have hP := hordP t htk sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
          cases hfm : meta_.earFm.contains (ring.getD t 0) with
          | false =>
            simp only [hfm, Bool.false_eq_true, ↓reduceIte] at hP ⊢
            obtain ⟨tm, htm, hsp⟩ := hP
            exact ⟨tm, htm, TermSpecOf.mono hSc.2.1 hsp⟩
          | true =>
            simp only [hfm, ↓reduceIte] at hP ⊢
            intro rep gf ect hect hEarSp
            obtain ⟨tm, htm, hsp⟩ := hP rep gf ect hect hEarSp
            exact ⟨tm, htm, TermSpecOf.mono hSc.2.1 hsp⟩
        · have heq : t = k := by omega
          subst heq
          have hgetEq : (prevArr.push edgesT.toArray).getD t #[] = edgesT.toArray := by
            rw [← hszP]; exact array_push_getD_eq' prevArr _ #[]
          rw [hgetEq]
          intro sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
          have hscM := d3States_mem_of_valid hm hscV
          have hsnM := d3NextStates_mem_of_valid hm hsnV hstepV
          have hidxC := scIdx_eq_k301LocalCode hm hscV
          have hidxN := scIdx_eq_k301LocalCode hm hsnV
          have hO := hSc.2.2.2.2.1 sc hscM hallC sn hsnM hallN psIn psOr psOut mBef mAft hseq
          cases hfm : meta_.earFm.contains (ring.getD t 0) with
          | false =>
            simp only [isFm, pCur, hfm, Bool.false_eq_true, ↓reduceIte] at hO
            obtain ⟨tm, htm, hsp⟩ := hO
            have hC : (match (d3States cert.modeId (max cert.gmc cert.gmt)).findIdx? (fun x => x == sc) with
                | some k => k | none => 0) = k301LocalCode sc := hidxC
            have hN : (match (d3States cert.modeId (max cert.gmc cert.gmt)).findIdx? (fun x => x == sn) with
                | some k => k | none => 0) = k301LocalCode sn := hidxN
            rw [hC, hN] at htm
            exact ⟨tm, htm, hsp⟩
          | true =>
            intro rep gf ect hect hEarSp
            simp only [isFm, pCur, hfm, ↓reduceIte] at hO
            obtain ⟨tm, htm, hsp⟩ := hO rep gf ect hect (TermSpecOf.mono hextP hEarSp)
            have hC : (match (d3States cert.modeId (max cert.gmc cert.gmt)).findIdx? (fun x => x == sc) with
                | some k => k | none => 0) = k301LocalCode sc := hidxC
            have hN : (match (d3States cert.modeId (max cert.gmc cert.gmt)).findIdx? (fun x => x == sn) with
                | some k => k | none => 0) = k301LocalCode sn := hidxN
            rw [hC, hN] at htm
            exact ⟨tm, htm, hsp⟩
      · intro he10 hc20 t ht
        by_cases htk : t < k
        · rw [array_push_getD_lt' prevArr _ #[] (by rw [hszP]; exact htk)]
          intro sc sn hscV hsnV cg tm hmem
          have hU := huniqP he10 hc20 t htk sc sn hscV hsnV cg tm hmem
          cases hfm : meta_.earFm.contains (ring.getD t 0) with
          | false =>
            simp only [hfm, Bool.false_eq_true, ↓reduceIte] at hU ⊢
            exact TermSpecOf.mono hSc.2.1 hU
          | true =>
            simp only [hfm, ↓reduceIte] at hU ⊢
            intro rep hrep; exact TermSpecOf.mono hSc.2.1 (hU rep hrep)
        · have heq : t = k := by omega
          subst heq
          have hgetEq : (prevArr.push edgesT.toArray).getD t #[] = edgesT.toArray := by
            rw [← hszP]; exact array_push_getD_eq' prevArr _ #[]
          rw [hgetEq]
          intro sc sn hscV hsnV cg tm hmem
          rcases hSc.2.2.2.2.2.1 hc20 _ hmem with hnil | ⟨sc', hsc', _, sn', hsn', _, pI, pO, pU, mB, mA, hseq, hbody⟩
          · cases hnil
          · have hscM := d3States_mem_of_valid hm hscV
            have hsnM := d3States_mem_of_valid hm hsnV
            have hsn'M : sn' ∈ states := by
              unfold d3NextStates at hsn'
              dsimp only [states] at hsn' ⊢
              rcases hm with h1 | h3
              · rw [h1] at hsn' ⊢
                simp only [show ((1 : Nat) == 2) = false from rfl,
                  show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hsn'
                split_ifs at hsn' <;> exact (List.mem_filter.mp hsn').1
              · rw [h3] at hsn' ⊢
                simp only [show ((3 : Nat) == 2) = false from rfl,
                  show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hsn'
                split_ifs at hsn' <;> exact (List.mem_filter.mp hsn').1
            have hidxC := scIdx_eq_k301LocalCode hm hscV
            have hidxN := scIdx_eq_k301LocalCode hm hsnV
            simp only [he10, psiSeqTrans301, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hseq
            rcases hseq with ⟨rfl, rfl, rfl, rfl, rfl⟩
            cases hfm : meta_.earFm.contains (ring.getD t 0) with
            | false =>
              simp only [isFm, pCur, hfm, Bool.false_eq_true, ↓reduceIte] at hbody
              obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _, _, hsp⟩ := hbody
              have hscEq : sc = sc' := hScIdxInj sc sc' hscM hsc' (hidxC.trans h1)
              have hsnEq : sn = sn' := hScIdxInj sn sn' hsnM hsn'M (hidxN.trans h2)
              subst hscEq; subst hsnEq
              simpa only [he10, pPrev, pNxt, pCur, Bool.false_eq_true, ↓reduceIte] using hsp
            | true =>
              intro rep hrep
              simp only [isFm, pCur, hfm, ↓reduceIte] at hbody
              obtain ⟨gf, ect, hect, h1, h2, _, _, _, _, _, _, _, _, _, hgfEq, hsp⟩ := hbody
              have hscEq : sc = sc' := hScIdxInj sc sc' hscM hsc' (hidxC.trans h1)
              have hsnEq : sn = sn' := hScIdxInj sn sn' hsnM hsn'M (hidxN.trans h2)
              subst hscEq; subst hsnEq; subst hgfEq
              have hEarSp := TermSpecOf.mono hextP (hrep cg sc.1 sn.1 ect hect)
              simpa only [he10, pPrev, pNxt, pCur, ↓reduceIte] using hsp rep hEarSp
      · intro hc2ne t ht
        by_cases htk : t < k
        · rw [array_push_getD_lt' prevArr _ #[] (by rw [hszP]; exact htk)]
          intro sc sn hscV hsnV hallC hallN diag sA_ sB_ hdiag hsA hloA hsB hloB h1 h2 h3
          obtain ⟨tot, htot, hsp⟩ := hcapP hc2ne t htk sc sn hscV hsnV hallC hallN diag sA_ sB_ hdiag hsA hloA hsB hloB h1 h2 h3
          exact ⟨tot, htot, TermSpecOf.mono hSc.2.1 hsp⟩
        · have heq : t = k := by omega
          subst heq
          have hgetEq : (prevArr.push edgesT.toArray).getD t #[] = edgesT.toArray := by
            rw [← hszP]; exact array_push_getD_eq' prevArr _ #[]
          rw [hgetEq]
          intro sc sn hscV hsnV hallC hallN diag sA_ sB_ hdiag hsA hloA hsB hloB h1 h2 h3
          have hhiA : sA_.1 ≤ cert.gmt := by
            unfold k301ValidState at hsA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsA; exact hsA.1
          have hhiB : sB_.1 ≤ cert.gmt := by
            unfold k301ValidState at hsB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsB; exact hsB.1
          have hsAVM : k301ValidState gMaxAll sA_ = true := by
            unfold k301ValidState at hsA ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsA ⊢
            exact ⟨hsA.1.trans (le_max_right _ _), hsA.2⟩
          have hsBVM : k301ValidState gMaxAll sB_ = true := by
            unfold k301ValidState at hsB ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsB ⊢
            exact ⟨hsB.1.trans (le_max_right _ _), hsB.2⟩
          have hscM := d3States_mem_of_valid hm hscV
          have hsAM := d3NextStates_mem_of_valid hm hsAVM h1
          have hsBM := d3NextStates_mem_of_valid hm hsBVM h2
          have hsnM := d3NextStates_mem_of_valid hm hsnV h3
          obtain ⟨tot, htot, hsp⟩ := hSc.2.2.2.2.2.2 hc2ne sc hscM hallC diag sA_ sB_ sn hdiag
            hsAM hloA hhiA hsBM hloB hhiB hsnM hallN
          have hidxC : (match (d3States cert.modeId (max cert.gmc cert.gmt)).findIdx? (fun x => x == sc) with
              | some k => k | none => 0) = k301LocalCode sc := scIdx_eq_k301LocalCode hm hscV
          have hidxN : (match (d3States cert.modeId (max cert.gmc cert.gmt)).findIdx? (fun x => x == sn) with
              | some k => k | none => 0) = k301LocalCode sn := scIdx_eq_k301LocalCode hm hsnV
          dsimp only [scIdx, states] at htot
          rw [hidxC, hidxN] at htot
          exact ⟨tot, htot, hsp⟩
  obtain ⟨h4Sz, _, h4Ext, _, h4Ord, h4Uniq, h4Cap⟩ := hStepLoop K le_rfl
  have hext14 := termBuilderExtends_trans hr2.2.2.1 (termBuilderExtends_trans hr3.2.2.1 h4Ext)
  have hEarAllProps : skel301WellFormed cert sk = true →
      (meta_.ears.toList.map (fun (_, _, fm, _) => fm)).Nodup ∧
      (∀ e ∈ meta_.ears.toList, e.2.2.1 < K ∧ e.2.1 = (e.2.2.1 + K - 1) % K ∧ e.2.2.2 = (e.2.2.1 + 1) % K) := by
    intro hwfSk
    unfold skel301WellFormed at hwfSk
    simp only [Bool.and_eq_true] at hwfSk
    have hndFm : meta_.earFm.Nodup := (listNoDupBool_iff _).mp hwfSk.1.2
    have hAllEar := Array.all_eq_true.mp hwfSk.2
    have hearFmDef : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
      unfold meta_ mkSkelMeta301; simp [Array.toList_map]
    refine ⟨hearFmDef ▸ hndFm, fun e he => ?_⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
    have hiA : idx < meta_.ears.size := by simpa using hidx
    have hp := hAllEar idx hiA
    rw [← Array.getElem_toList, hget] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2⟩
  refine ⟨h4Sz, TermSpecOf.mono hext14 hr1.2.2.2, ?_, ?_, h4Cap⟩
  · intro t ht sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
    have hO := h4Ord t ht sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
    cases hfm : meta_.earFm.contains (ring.getD t 0) with
    | false => simpa only [hfm, Bool.false_eq_true, ↓reduceIte] using hO
    | true =>
      intro hwfSk rep fu fv hEarMem h1Sc hhiSc hloSn hhiSn gf hloGf hhiGf hallPrev
      obtain ⟨hnd, hAll⟩ := hEarAllProps hwfSk
      have hEP := hAll (rep, fu, ring.getD t 0, fv) hEarMem
      have hfuEq : fu = (ring.getD t 0 + K - 1) % K := hEP.2.1
      have hfvEq : fv = (ring.getD t 0 + 1) % K := hEP.2.2
      obtain ⟨_, hEx⟩ := hr3.2.2.2.2 hnd (fun e he => (hAll e he).1) rep fu (ring.getD t 0) fv hEarMem
      obtain ⟨ect, hect, hectSp⟩ := hEx gf sc.1 sn.1 hloGf hhiGf (by rw [hfuEq]; exact hallPrev)
        h1Sc hhiSc hallC hloSn hhiSn (by rw [hfvEq]; exact hallN)
      rw [hfuEq, hfvEq] at hectSp
      simp only [hfm, ↓reduceIte] at hO
      exact hO rep gf ect hect hectSp
  · intro he10 hc20 hwfSk t ht sc sn hscV hsnV cg tm hmem
    have hU := h4Uniq he10 hc20 t ht sc sn hscV hsnV cg tm hmem
    cases hfm : meta_.earFm.contains (ring.getD t 0) with
    | false => simpa only [hfm, Bool.false_eq_true, ↓reduceIte] using hU
    | true =>
      intro rep fu fv hEarMem
      obtain ⟨hnd, hAll⟩ := hEarAllProps hwfSk
      have hEP := hAll (rep, fu, ring.getD t 0, fv) hEarMem
      have hfuEq : fu = (ring.getD t 0 + K - 1) % K := hEP.2.1
      have hfvEq : fv = (ring.getD t 0 + 1) % K := hEP.2.2
      obtain ⟨hAllEct, _⟩ := hr3.2.2.2.2 hnd (fun e he => (hAll e he).1) rep fu (ring.getD t 0) fv hEarMem
      simp only [hfm, ↓reduceIte] at hU
      exact hU rep (fun gf' gm' gv' ect' hect' => by
        rw [← hfuEq, ← hfvEq]; exact hAllEct gf' gm' gv' ect' hect')

/-- **Automatic `selectRawTermSpec` Exactness for Clean (`e1 = 0, c2 = 0`) Items**:
whenever `selectRawTermSpec rawCert` selects the term at step `t` for `(sc, sn, cg)` with
`allow pPrev cg` (or non-ear step), it is guaranteed to return the Exact `TermSpecOf`
emitted by `buildItem301RawGraph`. -/
theorem selectRawTermSpec_cleanOrd_termSpec
    (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (mt : K301FullMother) (it : K301FullItem)
    (faceBounds bndBounds : Array Int)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) (hTbDen : tb.den = cert.den)
    (he10 : cert.e1Flag = 0) (hc20 : cert.c2Flag = 0)
    (hwfSk : skel301WellFormed cert sk = true) (hKPos : 0 < sk.K)
    (t : Nat) (ht : t < sk.K) (sc sn : K301LocalState)
    (hscV : k301ValidState (max cert.gmc cert.gmt) sc = true)
    (hsnV : k301ValidState (max cert.gmc cert.gmt) sn = true)
    (hstepV : k301ValidStep sc sn = true)
    (cg : Nat) :
    let meta_ := mkSkelMeta301 sk cert.modeId
    let gLo := if cert.modeId == 2 then 1 else 0
    let allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    let ring := Array.ofFn fun u : Fin sk.K => (fu0 + u.val) % sk.K
    let pCur := ring.getD t 0
    let pPrev := (pCur + sk.K - 1) % sk.K
    let pNxt := (pCur + 1) % sk.K
    let res := buildItem301RawGraph cert sk tb
    let rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 faceBounds bndBounds
    allow pCur sc.1 = true → allow pNxt sn.1 = true →
    (meta_.earFm.contains pCur = true →
      1 ≤ sc.1 ∧ sc.1 ≤ cert.gmt ∧ gLo ≤ sn.1 ∧ sn.1 ≤ cert.gmc ∧
      gLo ≤ cg ∧ cg ≤ cert.gmc ∧ allow pPrev cg = true) →
    (meta_.earFm.contains pCur = false → cg = 0) →
    let ts := (selectRawTermSpec rawCert t sc sn false 0 false 0 false false 0 cg).getD 0 ⟨#[], #[], 0⟩
    let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
    if meta_.earFm.contains pCur then
      ∀ rep fu fv, (rep, fu, pCur, fv) ∈ meta_.ears.toList →
        let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
          (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) (some (rep, cg))
        TermSpecOf res.2.2.fList res.2.2.bList (ts.faceIdxs, ts.bndIdxs, ts.piAngleNum)
          (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb 0))
          (-2 * tb.pv (meta_.sv pCur sc.1))
    else
      let sd := ordStepSymDescs sk cert.modeId cert.psiMode pPrev pCur pNxt sc sn
        (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) none
      TermSpecOf res.2.2.fList res.2.2.bList (ts.faceIdxs, ts.bndIdxs, ts.piAngleNum)
        (sd.1.map (SymFaceDesc.eval tb)) (sd.2.map (SymBndDesc.eval tb 0))
        (-2 * tb.pv (meta_.sv pCur sc.1)) := by
  intro meta_ gLo allow fu0 ring pCur pPrev pNxt res rawCert hallC hallN hEarCond hNonEar
  have hSpec := buildItem301RawGraph_termSpec cert sk tb hm hTbDen hKPos
  have hStepRaw : rawCert.stepEdges.getD t #[] =
      ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge) ++
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkDeadEarEdges301 cert sk t := by
    dsimp only [rawCert, mkItem301RawCert]
    rw [array_getD_eq_getElem' _ (by simp; exact ht), Array.getElem_ofFn]
  -- Existence of a live matching raw edge in `res.2.1.getD t #[]`
  have hSeqMem : ((false, 0), (false, 0), (false, 0),
      List.replicate (befEdgeCount sc.1) (false, (0 : Int), (0 : Int)),
      List.replicate (aftEdgeCount sn.1) (false, (0 : Int), (0 : Int))) ∈
      psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode := by
    simp [psiSeqTrans301, he10]
  have hLiveEx : ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
      false, 0, false, 0, false, false, 0, cg, tm) ∈ (res.2.1.getD t #[]).toList := by
    have hO := hSpec.2.2.1 t ht sc sn hscV hsnV hstepV hallC hallN _ _ _ _ _ hSeqMem
    cases hfm : meta_.earFm.contains pCur with
    | false =>
      have hcg0 := hNonEar hfm
      subst hcg0
      have hfm'' : (mkSkelMeta301 sk cert.modeId).earFm.contains
          ((Array.ofFn fun u : Fin sk.K =>
            ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
              | some (_, fu, _, _) => fu | none => 0) + u.val) % sk.K).getD t 0) = false := hfm
      simp only [hfm'', Bool.false_eq_true, ↓reduceIte] at hO
      obtain ⟨tm, htm, _⟩ := hO
      exact ⟨tm, htm⟩
    | true =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hEarCond hfm
      have hfmMem : pCur ∈ meta_.earFm := by simpa [List.contains_eq_mem] using hfm
      have hearFmDef : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
        unfold meta_ mkSkelMeta301; simp [Array.toList_map]
      rw [hearFmDef, List.mem_map] at hfmMem
      obtain ⟨⟨rep, fu, fm, fv⟩, hmemE, hfmEq⟩ := hfmMem
      dsimp only at hfmEq
      have hfm'' : (mkSkelMeta301 sk cert.modeId).earFm.contains
          ((Array.ofFn fun u : Fin sk.K =>
            ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
              | some (_, fu, _, _) => fu | none => 0) + u.val) % sk.K).getD t 0) = true := hfm
      simp only [hfm'', ↓reduceIte] at hO
      have hmemE' : (rep, fu,
          (Array.ofFn fun u : Fin sk.K =>
            ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
              | some (_, fu, _, _) => fu | none => 0) + u.val) % sk.K).getD t 0,
          fv) ∈ (mkSkelMeta301 sk cert.modeId).ears.toList := by
        simpa [pCur, meta_, ring, fu0, hfmEq] using hmemE
      obtain ⟨tm, htm, _⟩ := hO hwfSk rep fu fv hmemE' h1 h2 h3 h4 cg h5 h6 h7
      exact ⟨tm, htm⟩
  obtain ⟨tm0, htm0⟩ := hLiveEx
  have hFindLive : ∃ ed,
      ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge).toList.find?
        (dpEdgeMatchesMeta (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1
          false 0 false 0 false false 0 cg) = some ed := by
    cases hf : ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge).toList.find?
        (dpEdgeMatchesMeta (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1
          false 0 false 0 false false 0 cg) with
    | some ed => exact ⟨ed, rfl⟩
    | none =>
      exfalso
      have hmemEd : rawEdgeToDPTransEdge (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
          false, 0, false, 0, false, false, 0, cg, tm0) ∈
          ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge).toList := by
        rw [Array.toList_map]; exact List.mem_map.mpr ⟨_, htm0, rfl⟩
      have hnone := List.find?_eq_none.mp hf _ hmemEd
      simp [dpEdgeMatchesMeta, rawEdgeToDPTransEdge] at hnone
  obtain ⟨ed, hedFind⟩ := hFindLive
  have hFindApp : (rawCert.stepEdges.getD t #[]).toList.find?
      (dpEdgeMatchesMeta (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1
        false 0 false 0 false false 0 cg) = some ed := by
    rw [hStepRaw, Array.toList_append, List.find?_append, hedFind]; rfl
  have hSelEq : selectRawTermSpec rawCert t sc sn false 0 false 0 false false 0 cg = ed.tableTerms := by
    unfold selectRawTermSpec
    rw [hFindApp]
  have hedMem := List.mem_of_find?_eq_some hedFind
  have hedMatch := List.find?_some hedFind
  rw [Array.toList_map, List.mem_map] at hedMem
  obtain ⟨re, hreMem, rfl⟩ := hedMem
  rcases re with ⟨sl, dl, gc, gn, su, sp, du, dp, ic, icp, cba, ecg, tm⟩
  unfold dpEdgeMatchesMeta rawEdgeToDPTransEdge at hedMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hedMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h_sl, h_dl⟩, h_gc⟩, h_gn⟩, h_su⟩, h_sp⟩, h_du⟩, h_dp⟩, h_ic⟩, h_icp⟩, h_cba⟩, h_ecg⟩ := hedMatch
  subst h_sl h_dl h_gc h_gn h_su h_sp h_du h_dp h_ic h_icp h_cba
  rw [h_ecg] at hreMem
  have hTsEq : ((selectRawTermSpec rawCert t sc sn false 0 false 0 false false 0 cg).getD 0 ⟨#[], #[], 0⟩) =
      ⟨tm.1, tm.2.1, tm.2.2⟩ := by
    rw [hSelEq]; rfl
  rw [hTsEq]
  exact hSpec.2.2.2.1 he10 hc20 hwfSk t ht sc sn hscV hsnV cg tm hreMem

/-! ## Section 2: Boundary Mirror Symmetry, Equiv Permutations & Automatic Role-Ledger Builders -/

/-! ### 2.1 Exact `K2BoundaryCert.mirror_swap` (Supporting `mirror = true`) -/

private theorem dxI_eq_cos (si sj d : ℝ) : dxI si sj d = si - sj * Real.cos d := by
  have hcos : 2 * (Real.sin (d / 2)) ^ 2 = 1 - Real.cos d := by
    have h1 := Real.cos_two_mul (d / 2)
    have h2 : 2 * (d / 2) = d := by ring
    rw [h2] at h1
    have h3 := Real.sin_sq_add_cos_sq (d / 2)
    linarith
  calc dxI si sj d = (si - sj) + sj * (2 * (Real.sin (d / 2)) ^ 2) := by unfold dxI; ring
    _ = (si - sj) + sj * (1 - Real.cos d) := by rw [hcos]
    _ = si - sj * Real.cos d := by ring

private theorem dxJ_eq_cos (si sj d : ℝ) : dxJ si sj d = sj - si * Real.cos d := by
  have hcos : 2 * (Real.sin (d / 2)) ^ 2 = 1 - Real.cos d := by
    have h1 := Real.cos_two_mul (d / 2)
    have h2 : 2 * (d / 2) = d := by ring
    rw [h2] at h1
    have h3 := Real.sin_sq_add_cos_sq (d / 2)
    linarith
  calc dxJ si sj d = (sj - si) + si * (2 * (Real.sin (d / 2)) ^ 2) := by unfold dxJ; ring
    _ = (sj - si) + si * (1 - Real.cos d) := by rw [hcos]
    _ = sj - si * Real.cos d := by ring

private theorem dxI_sq_add_dyI_sq (si sj d : ℝ) :
    (dxI si sj d) ^ 2 + (dyI sj d) ^ 2 = chordSq si sj d := by
  rw [dxI_eq_cos, chordSq_eq_cos]
  unfold dyI
  have hsc := Real.sin_sq_add_cos_sq d
  nlinarith

theorem chordSq_swap (si sj d : ℝ) : chordSq sj si d = chordSq si sj d := by
  unfold chordSq; ring

theorem geomEtaI_add_swap {si sj d : ℝ} (hsi : 0 < si) (hsj : 0 < sj)
    (hd0 : 0 ≤ d) (hd1 : d ≤ Real.pi) (hr2 : 0 < chordSq si sj d) :
    geomEtaI si sj d + geomEtaI sj si d = Real.pi - d := by
  set r := Real.sqrt (chordSq si sj d)
  have hrPos : 0 < r := Real.sqrt_pos.mpr hr2
  have hrSq : r ^ 2 = chordSq si sj d := Real.sq_sqrt hr2.le
  have hrSwap : Real.sqrt (chordSq sj si d) = r := by rw [chordSq_swap]
  have hdxSwap : dxI sj si d = dxJ si sj d := by rw [dxI_eq_cos, dxJ_eq_cos]
  have hdx1_le : |dxI si sj d / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hrPos, div_le_one hrPos]
    have hsq : (dxI si sj d) ^ 2 ≤ r ^ 2 := by rw [hrSq, ← dxI_sq_add_dyI_sq]; nlinarith [sq_nonneg (dyI sj d)]
    exact abs_le_of_sq_le_sq hsq hrPos.le
  have hdx2_le : |dxJ si sj d / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hrPos, div_le_one hrPos]
    have hsq : (dxJ si sj d) ^ 2 ≤ r ^ 2 := by
      rw [hrSq, ← chordSq_swap, ← dxI_sq_add_dyI_sq, hdxSwap]; nlinarith [sq_nonneg (dyI si d)]
    exact abs_le_of_sq_le_sq hsq hrPos.le
  have h1_mem := abs_le.mp hdx1_le
  have h2_mem := abs_le.mp hdx2_le
  set e1 := geomEtaI si sj d
  set e2 := geomEtaI sj si d
  have hc1 : Real.cos e1 = dxI si sj d / r := Real.cos_arccos h1_mem.1 h1_mem.2
  have hc2 : Real.cos e2 = dxJ si sj d / r := by
    show Real.cos (Real.arccos (dxI sj si d / Real.sqrt (chordSq sj si d))) = _
    rw [hrSwap, hdxSwap]; exact Real.cos_arccos h2_mem.1 h2_mem.2
  have hs1 : Real.sin e1 = dyI sj d / r := by
    show Real.sin (Real.arccos (dxI si sj d / Real.sqrt (chordSq si sj d))) = _
    rw [Real.sin_arccos]
    have hdy_nn : 0 ≤ dyI sj d := mul_nonneg hsj.le (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
    have hEq : 1 - (dxI si sj d / r) ^ 2 = (dyI sj d / r) ^ 2 := by
      field_simp [hrPos.ne']; rw [hrSq, ← dxI_sq_add_dyI_sq]; ring
    rw [hEq, Real.sqrt_sq (div_nonneg hdy_nn hrPos.le)]
  have hs2 : Real.sin e2 = dyI si d / r := by
    show Real.sin (Real.arccos (dxI sj si d / Real.sqrt (chordSq sj si d))) = _
    rw [hrSwap, hdxSwap, Real.sin_arccos]
    have hdy_nn : 0 ≤ dyI si d := mul_nonneg hsi.le (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd1)
    have hEq : 1 - (dxJ si sj d / r) ^ 2 = (dyI si d / r) ^ 2 := by
      field_simp [hrPos.ne']; rw [hrSq, ← chordSq_swap, ← dxI_sq_add_dyI_sq, hdxSwap]; ring
    rw [hEq, Real.sqrt_sq (div_nonneg hdy_nn hrPos.le)]
  have hcosAdd : Real.cos (e1 + e2) = Real.cos (Real.pi - d) := by
    rw [Real.cos_add, Real.cos_pi_sub, hc1, hc2, hs1, hs2]
    have hnum : dxI si sj d * dxJ si sj d - dyI sj d * dyI si d = -(chordSq si sj d) * Real.cos d := by
      rw [dxI_eq_cos, dxJ_eq_cos, chordSq_eq_cos]
      unfold dyI
      have hsc := Real.sin_sq_add_cos_sq d
      have hsc' : (Real.sin d) ^ 2 = 1 - (Real.cos d) ^ 2 := by linarith
      calc (si - sj * Real.cos d) * (sj - si * Real.cos d) - (sj * Real.sin d) * (si * Real.sin d)
          = (si - sj * Real.cos d) * (sj - si * Real.cos d) - si * sj * (Real.sin d) ^ 2 := by ring
        _ = (si - sj * Real.cos d) * (sj - si * Real.cos d) - si * sj * (1 - (Real.cos d) ^ 2) := by rw [hsc']
        _ = -(si ^ 2 + sj ^ 2 - 2 * si * sj * Real.cos d) * Real.cos d := by ring
    have hmul : (dxI si sj d / r) * (dxJ si sj d / r) - (dyI sj d / r) * (dyI si d / r) =
        (dxI si sj d * dxJ si sj d - dyI sj d * dyI si d) / r ^ 2 := by ring
    rw [hmul, hnum, hrSq]
    field_simp [hr2.ne']
  have hsinAdd : Real.sin (e1 + e2) = Real.sin d := by
    rw [Real.sin_add, hs1, hc2, hc1, hs2]
    have hnum : dyI sj d * dxJ si sj d + dxI si sj d * dyI si d = chordSq si sj d * Real.sin d := by
      rw [dxI_eq_cos, dxJ_eq_cos, chordSq_eq_cos]
      unfold dyI; ring
    have hmul : (dyI sj d / r) * (dxJ si sj d / r) + (dxI si sj d / r) * (dyI si d / r) =
        (dyI sj d * dxJ si sj d + dxI si sj d * dyI si d) / r ^ 2 := by ring
    rw [hmul, hnum, hrSq]
    field_simp [hr2.ne']
  have he1_b : 0 ≤ e1 ∧ e1 ≤ Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have he2_b : 0 ≤ e2 ∧ e2 ≤ Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_cases hdEq0 : d = 0
  · subst hdEq0
    rw [sub_zero]
    have hne : si ≠ sj := by intro h; subst h; simp [chordSq] at hr2
    have hsq0 : r = |si - sj| := by
      have : chordSq si sj 0 = (si - sj) ^ 2 := by simp [chordSq]
      rw [show r = Real.sqrt (chordSq si sj 0) from rfl, this, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have habs : |si - sj| = sj - si := by rw [abs_of_neg (by linarith)]; ring
      have he1_eq : e1 = Real.pi := by
        show Real.arccos (dxI si sj 0 / r) = Real.pi
        rw [dxI_eq_cos, Real.cos_zero, mul_one, hsq0, habs]
        have : (si - sj) / (sj - si) = -1 := by field_simp [show sj - si ≠ 0 by linarith]; ring
        rw [this, Real.arccos_neg_one]
      have he2_eq : e2 = 0 := by
        show Real.arccos (dxI sj si 0 / Real.sqrt (chordSq sj si 0)) = 0
        rw [hrSwap, dxI_eq_cos, Real.cos_zero, mul_one, hsq0, habs, div_self (by linarith), Real.arccos_one]
      linarith
    · have habs : |si - sj| = si - sj := abs_of_pos (by linarith)
      have he1_eq : e1 = 0 := by
        show Real.arccos (dxI si sj 0 / r) = 0
        rw [dxI_eq_cos, Real.cos_zero, mul_one, hsq0, habs, div_self (by linarith), Real.arccos_one]
      have he2_eq : e2 = Real.pi := by
        show Real.arccos (dxI sj si 0 / Real.sqrt (chordSq sj si 0)) = Real.pi
        rw [hrSwap, dxI_eq_cos, Real.cos_zero, mul_one, hsq0, habs]
        have : (sj - si) / (si - sj) = -1 := by field_simp [show si - sj ≠ 0 by linarith]; ring
        rw [this, Real.arccos_neg_one]
      linarith
  · by_cases hdEqPi : d = Real.pi
    · subst hdEqPi
      rw [sub_self]
      have hsqPi : r = si + sj := by
        have : chordSq si sj Real.pi = (si + sj) ^ 2 := by
          rw [chordSq_eq_cos, Real.cos_pi]; ring
        rw [show r = Real.sqrt (chordSq si sj Real.pi) from rfl, this, Real.sqrt_sq (by linarith)]
      have he1_eq : e1 = 0 := by
        show Real.arccos (dxI si sj Real.pi / r) = 0
        rw [dxI_eq_cos, Real.cos_pi, hsqPi]
        have : (si - sj * -1) / (si + sj) = 1 := by field_simp [show si + sj ≠ 0 by linarith]; ring
        rw [this, Real.arccos_one]
      have he2_eq : e2 = 0 := by
        show Real.arccos (dxI sj si Real.pi / Real.sqrt (chordSq sj si Real.pi)) = 0
        rw [hrSwap, dxI_eq_cos, Real.cos_pi, hsqPi]
        have : (sj - si * -1) / (si + sj) = 1 := by field_simp [show si + sj ≠ 0 by linarith]; ring
        rw [this, Real.arccos_one]
      linarith
    · have hdPos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdEq0)
      have hdLtPi : d < Real.pi := lt_of_le_of_ne hd1 hdEqPi
      have hsinPos : 0 < Real.sin (e1 + e2) := by
        rw [hsinAdd]; exact Real.sin_pos_of_pos_of_lt_pi hdPos hdLtPi
      have hsumLePi : e1 + e2 ≤ Real.pi := by
        by_contra hgt
        push Not at hgt
        have hsinNonpos : Real.sin (e1 + e2) ≤ 0 := by
          have h1 : Real.sin (e1 + e2) = -Real.sin (e1 + e2 - Real.pi) := by
            have := Real.sin_add_pi (e1 + e2 - Real.pi)
            rw [show e1 + e2 - Real.pi + Real.pi = e1 + e2 by ring] at this
            linarith
          rw [h1]
          have h2 : 0 ≤ Real.sin (e1 + e2 - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          linarith
        linarith
      exact Real.injOn_cos ⟨by linarith, hsumLePi⟩ ⟨by linarith, by linarith⟩ hcosAdd

/-- Mirror-swapped `BoundarySpec`: swaps `(pi, pj)`, `(wi, wj)`, and swaps-with-negation
`(p1i, p1j)` and `(p2i, p2j)`, preserving `boundaryObj` under `(si, sj, etaI) ↦ (sj, si, π - d - etaI)`. -/
def mirrorSwapBoundarySpec (sp : BoundarySpec) : BoundarySpec :=
  { sp with
    pi := sp.pj, pj := sp.pi
    p1i := -sp.p1j, p1j := -sp.p1i
    p2i := -sp.p2j, p2j := -sp.p2i
    wi := sp.wj, wj := sp.wi }

/-- **Exact Mirror Symmetry of `K2BoundaryCert`**:
any certified `K2BoundaryCert sp raw` immediately certifies `K2BoundaryCert (mirrorSwapBoundarySpec sp) raw`. -/
theorem k2BoundaryCert_mirror_swap {sp : BoundarySpec} {raw : Int}
    (h : K2BoundaryCert sp raw) : K2BoundaryCert (mirrorSwapBoundarySpec sp) raw := by
  refine ⟨h.hQ, ?_⟩
  intro si sj d etaI hdom
  dsimp only [BoundaryDomain, mirrorSwapBoundarySpec] at hdom
  have hQeq : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := h.hQ
  have hQgt : 4 < Q0 := DiskCovering.N30.Lower.Residual.Interface.Q0_gt_four
  have hsiPos : 0 < si := by linarith [hdom.1, hQeq, hQgt]
  have hsjPos : 0 < sj := by linarith [hdom.2.2.1, hQeq, hQgt]
  have hd0 : 0 ≤ d := hdom.2.2.2.2.1
  have hd1 : d ≤ Real.pi := hdom.2.2.2.2.2.1
  set etaJ := Real.pi - d - etaI
  have hdomSwap : BoundaryDomain sp sj si d etaJ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hdom
    refine ⟨h3, h4, h1, h2, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro he; have := h7 he; rwa [abs_sub_comm]
    · linarith
    · rw [chordSq_swap]; exact h9
    · by_cases hr2 : 0 < chordSq si sj d
      · have hadd := geomEtaI_add_swap hsiPos hsjPos hd0 hd1 hr2
        have hEq : etaJ = geomEtaI sj si d := by dsimp [etaJ]; linarith [h12 hr2]
        rw [hEq]; exact Real.arccos_nonneg _
      · have hsq0 : chordSq si sj d = 0 := le_antisymm (not_lt.mp hr2) (by unfold chordSq; positivity)
        have hsin0 : Real.sin (d / 2) = 0 := by
          have h4pos : 0 < 4 * si * sj := by positivity
          have h4 : 4 * si * sj * (Real.sin (d / 2)) ^ 2 = 0 := by
            unfold chordSq at hsq0
            nlinarith [sq_nonneg (si - sj), mul_nonneg h4pos.le (sq_nonneg (Real.sin (d / 2)))]
          have hsq : (Real.sin (d / 2)) ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp hsq
        have hdZero : d = 0 := by
          by_contra hne
          have hpos : 0 < d / 2 := by linarith [lt_of_le_of_ne hd0 (Ne.symm hne)]
          have hlt : d / 2 < Real.pi := by linarith [Real.pi_pos]
          exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hsin0
        dsimp [etaJ]; linarith
    · dsimp [etaJ]; linarith
    · intro hr2
      rw [chordSq_swap] at hr2
      have hadd := geomEtaI_add_swap hsiPos hsjPos hd0 hd1 hr2
      dsimp [etaJ]; linarith [h12 hr2]
  have hobjEq : boundaryObj (mirrorSwapBoundarySpec sp) si sj (DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.betaOfS Q0 si)
      (DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.betaOfS Q0 sj) d etaI =
      boundaryObj sp sj si (DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.betaOfS Q0 sj)
      (DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.betaOfS Q0 si) d etaJ := by
    unfold boundaryObj mirrorSwapBoundarySpec
    dsimp only
    have hcs : chordSq sj si d = chordSq si sj d := chordSq_swap si sj d
    have hhc : halfChord sj si d = halfChord si sj d := by unfold halfChord; rw [hcs]
    have hetaBack : Real.pi - d - etaJ = etaI := by dsimp [etaJ]; ring
    rw [hcs, hhc, hetaBack]
    push_cast
    ring
  rw [hobjEq]
  exact h.hsound hdomSwap

/-! ### 2.2 General `Finset`-Equiv Permutation, Sum, and Cycle-Table Lifting Lemmas -/

/-- Any bijection `e: {x // x ∈ s} ≃ Fin idxList.length` pulling back `slot x = idxList[e x]`
yields `(s.toList.map slot).Perm idxList`. -/
theorem finset_toList_map_perm_of_equiv {α : Type*}
    (s : Finset α) (idxList : List Nat)
    (e : {x // x ∈ s} ≃ Fin idxList.length)
    (slot : α → Nat)
    (hSlot : ∀ (x : α) (hx : x ∈ s), slot x = idxList[(e ⟨x, hx⟩).val]'(e ⟨x, hx⟩).isLt) :
    (s.toList.map slot).Perm idxList := by
  let L1 : List {x // x ∈ s} := s.attach.toList
  have hPermAttach : (L1.map Subtype.val).Perm s.toList := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList, Finset.attach_val]
    exact Multiset.attach_map_val s.val
  have hPermSlot : (s.toList.map slot).Perm (L1.map fun x => slot x.val) := by
    have hEq : (L1.map fun x => slot x.val) = (L1.map Subtype.val).map slot := by
      rw [List.map_map]; rfl
    rw [hEq]
    exact (hPermAttach.map slot).symm
  have hMapEq : (L1.map fun x => slot x.val) =
      (L1.map e).map (fun i : Fin idxList.length => idxList[i.val]'i.isLt) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    exact hSlot x.val x.property
  have hNodupE : (L1.map e).Nodup := (Finset.nodup_toList _).map e.injective
  have hPermFin : (L1.map e).Perm (List.finRange idxList.length) := by
    refine (List.perm_ext_iff_of_nodup hNodupE (List.nodup_finRange _)).mpr fun i => ?_
    simp only [List.mem_map, List.mem_finRange, iff_true]
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    exact Finset.mem_toList.mpr (Finset.mem_attach _ _)
  have hFinIdx : ((List.finRange idxList.length).map
      (fun i : Fin idxList.length => idxList[i.val]'i.isLt)) = idxList := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  exact hPermSlot.trans (hMapEq ▸ (hPermFin.map _).trans (by rw [hFinIdx]))

/-- Any bijection `e: {x // x ∈ s} ≃ Fin gList.length` pulling back `g x = gList[e x]`
yields `(∑ x ∈ s, g x) = gList.sum`. -/
theorem finset_sum_eq_list_sum_of_equiv {α : Type*}
    (s : Finset α) (gList : List Int)
    (e : {x // x ∈ s} ≃ Fin gList.length)
    (g : α → Int)
    (hG : ∀ (x : α) (hx : x ∈ s), g x = gList[(e ⟨x, hx⟩).val]'(e ⟨x, hx⟩).isLt) :
    (∑ x ∈ s, g x) = gList.sum := by
  have h1 : (∑ x ∈ s, g x) = ∑ x : {x // x ∈ s}, g x.val := (Finset.sum_attach s g).symm
  rw [h1]
  have h2 : (∑ x : {x // x ∈ s}, g x.val) =
      ∑ i : Fin gList.length, gList[i.val]'i.isLt := by
    refine Fintype.sum_equiv e (fun x => g x.val) (fun i => gList[i.val]'i.isLt) fun x => ?_
    exact hG x.val x.property
  rw [h2, Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

/-- Lift per-step `TermSpecOf` across `fixedTerm` + `cycleSteps` to global
`allTableFaceIdxs`, `allTableBndIdxs`, and `allTablePiAngleNum`. -/
theorem allTableTermSpec_of_steps
    (rawCert : FixedSkeletonDPCert) (cycleSteps : List DPTransEdge)
    (fList : Array FaceKey) (bList : Array BndKeyInt)
    (fixF : List (FaceKey × Int)) (fixPi : Int)
    (stepF : Nat → List (FaceKey × Int))
    (stepB : Nat → List (BndKeyInt × Int))
    (stepPi : Nat → Int)
    (hFix : let ft := rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf fList bList (ft.faceIdxs, ft.bndIdxs, ft.piAngleNum) fixF [] fixPi)
    (hSteps : ∀ (t : Nat) (ht : t < cycleSteps.length),
      let ts := (cycleSteps[t]'ht).tableTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf fList bList (ts.faceIdxs, ts.bndIdxs, ts.piAngleNum) (stepF t) (stepB t) (stepPi t)) :
    let allF := fixF ++ (List.range cycleSteps.length).flatMap stepF
    let allB := (List.range cycleSteps.length).flatMap stepB
    let allPi := fixPi + ((List.range cycleSteps.length).map stepPi).sum
    (allTableFaceIdxs rawCert cycleSteps 0).length = allF.length ∧
    (allTableBndIdxs rawCert cycleSteps 0).length = allB.length ∧
    (∀ i (hi : i < allF.length),
      let fi := (allTableFaceIdxs rawCert cycleSteps 0).getD i 0
      fi < fList.size ∧ fList.getD fi default = (allF[i]'hi).1) ∧
    (∀ i (hi : i < allB.length),
      let bi := (allTableBndIdxs rawCert cycleSteps 0).getD i 0
      bi < bList.size ∧ bList.getD bi default = (allB[i]'hi).1) ∧
    allTablePiAngleNum rawCert cycleSteps 0 =
      allPi + (allF.map Prod.snd).sum - (allB.map Prod.snd).sum := by
  have hAux : ∀ (L : List DPTransEdge) (sF : Nat → List (FaceKey × Int))
      (sB : Nat → List (BndKeyInt × Int)) (sPi : Nat → Int),
      (∀ (t : Nat) (ht : t < L.length),
        let ts := (L[t]'ht).tableTerms.getD 0 ⟨#[], #[], 0⟩
        TermSpecOf fList bList (ts.faceIdxs, ts.bndIdxs, ts.piAngleNum) (sF t) (sB t) (sPi t)) →
      let lf := L.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList
      let lb := L.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList
      let lpi := (L.map fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).piAngleNum).sum
      let af := (List.range L.length).flatMap sF
      let ab := (List.range L.length).flatMap sB
      let api := ((List.range L.length).map sPi).sum
      lf.length = af.length ∧ lb.length = ab.length ∧
      (∀ i (hi : i < af.length), lf.getD i 0 < fList.size ∧ fList.getD (lf.getD i 0) default = (af[i]'hi).1) ∧
      (∀ i (hi : i < ab.length), lb.getD i 0 < bList.size ∧ bList.getD (lb.getD i 0) default = (ab[i]'hi).1) ∧
      lpi = api + (af.map Prod.snd).sum - (ab.map Prod.snd).sum := by
    intro L
    induction L with
    | nil =>
      intro sF sB sPi _
      refine ⟨rfl, rfl, fun _ hi => by simp at hi, fun _ hi => by simp at hi, by simp⟩
    | cons tr rest ih =>
      intro sF sB sPi hL
      set ts0 := tr.tableTerms.getD 0 ⟨#[], #[], 0⟩
      have h0 : TermSpecOf fList bList (ts0.faceIdxs, ts0.bndIdxs, ts0.piAngleNum) (sF 0) (sB 0) (sPi 0) :=
        hL 0 (by simp)
      have hRest := ih (fun t => sF (t + 1)) (fun t => sB (t + 1)) (fun t => sPi (t + 1))
        (fun t ht => hL (t + 1) (by simp; exact ht))
      have hRangeSuccF : (List.range (rest.length + 1)).flatMap sF =
          sF 0 ++ (List.range rest.length).flatMap (fun t => sF (t + 1)) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have hRangeSuccB : (List.range (rest.length + 1)).flatMap sB =
          sB 0 ++ (List.range rest.length).flatMap (fun t => sB (t + 1)) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have hRangeMap : (List.range (rest.length + 1)).map sPi =
          sPi 0 :: (List.range rest.length).map (fun t => sPi (t + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      have h0f : ts0.faceIdxs.size = (sF 0).length := h0.1
      have h0b : ts0.bndIdxs.size = (sB 0).length := h0.2.1
      have h0pi : ts0.piAngleNum = sPi 0 + ((sF 0).map Prod.snd).sum - ((sB 0).map Prod.snd).sum := h0.2.2.2.2
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_cons,
        hRangeSuccF, hRangeSuccB, hRangeMap, List.length_append]
      refine ⟨by rw [Array.length_toList, h0f, hRest.1],
              by rw [Array.length_toList, h0b, hRest.2.1], ?_, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i < (sF 0).length
        · have hget : (ts0.faceIdxs.toList ++ rest.flatMap fun tr' => (tr'.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).getD i 0 = ts0.faceIdxs.getD i 0 := by
            have hl : i < ts0.faceIdxs.toList.length := by rw [Array.length_toList, h0f]; exact hlt
            simp only [List.getD, List.getElem?_append_left hl, List.getElem?_eq_getElem hl, Option.getD_some]
            rw [Array.getElem_toList, array_getD_eq_getElem' ts0.faceIdxs (by rw [h0f]; exact hlt)]
          rw [hget, List.getElem_append_left hlt]
          exact h0.2.2.1 i hlt
        · have hge : (sF 0).length ≤ i := Nat.le_of_not_lt hlt
          have hge' : ts0.faceIdxs.toList.length ≤ i := by rw [Array.length_toList, h0f]; exact hge
          have hget : (ts0.faceIdxs.toList ++ rest.flatMap fun tr' => (tr'.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).getD i 0 =
              (rest.flatMap fun tr' => (tr'.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).getD (i - (sF 0).length) 0 := by
            simp only [List.getD, List.getElem?_append_right hge', Array.length_toList, h0f]
          rw [hget, List.getElem_append_right hge]
          exact hRest.2.2.1 (i - (sF 0).length) (by omega)
      · intro i hi
        by_cases hlt : i < (sB 0).length
        · have hget : (ts0.bndIdxs.toList ++ rest.flatMap fun tr' => (tr'.tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList).getD i 0 = ts0.bndIdxs.getD i 0 := by
            have hl : i < ts0.bndIdxs.toList.length := by rw [Array.length_toList, h0b]; exact hlt
            simp only [List.getD, List.getElem?_append_left hl, List.getElem?_eq_getElem hl, Option.getD_some]
            rw [Array.getElem_toList, array_getD_eq_getElem' ts0.bndIdxs (by rw [h0b]; exact hlt)]
          rw [hget, List.getElem_append_left hlt]
          exact h0.2.2.2.1 i hlt
        · have hge : (sB 0).length ≤ i := Nat.le_of_not_lt hlt
          have hge' : ts0.bndIdxs.toList.length ≤ i := by rw [Array.length_toList, h0b]; exact hge
          have hget : (ts0.bndIdxs.toList ++ rest.flatMap fun tr' => (tr'.tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList).getD i 0 =
              (rest.flatMap fun tr' => (tr'.tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList).getD (i - (sB 0).length) 0 := by
            simp only [List.getD, List.getElem?_append_right hge', Array.length_toList, h0b]
          rw [hget, List.getElem_append_right hge]
          exact hRest.2.2.2.1 (i - (sB 0).length) (by omega)
      · change ts0.piAngleNum + (rest.map fun tr' => (tr'.tableTerms.getD 0 ⟨#[], #[], 0⟩).piAngleNum).sum = _
        rw [List.map_append, List.sum_append, List.map_append, List.sum_append, h0pi, hRest.2.2.2.2]
        ring
  obtain ⟨hFL, hBL, hFG, hBG, hPiL⟩ := hAux cycleSteps stepF stepB stepPi hSteps
  set ft := rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩
  have hFixF : ft.faceIdxs.size = fixF.length := hFix.1
  have hFixB : ft.bndIdxs.size = 0 := hFix.2.1
  have hFixPi : ft.piAngleNum = fixPi + (fixF.map Prod.snd).sum - 0 := by
    have h := hFix.2.2.2.2; simpa using h
  have hFixBEmpty : ft.bndIdxs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hFixB)
  unfold allTableFaceIdxs allTableBndIdxs allTablePiAngleNum
  dsimp only
  change (ft.faceIdxs.toList ++ cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).length =
      (fixF ++ (List.range cycleSteps.length).flatMap stepF).length ∧
    (ft.bndIdxs.toList ++ cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList).length =
      ((List.range cycleSteps.length).flatMap stepB).length ∧
    (∀ i (hi : i < (fixF ++ (List.range cycleSteps.length).flatMap stepF).length),
      let fi := (ft.faceIdxs.toList ++ cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).getD i 0
      fi < fList.size ∧ fList.getD fi default = ((fixF ++ (List.range cycleSteps.length).flatMap stepF)[i]'hi).1) ∧
    (∀ i (hi : i < ((List.range cycleSteps.length).flatMap stepB).length),
      let bi := (ft.bndIdxs.toList ++ cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).bndIdxs.toList).getD i 0
      bi < bList.size ∧ bList.getD bi default = (((List.range cycleSteps.length).flatMap stepB)[i]'hi).1) ∧
    ft.piAngleNum + (cycleSteps.map fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).piAngleNum).sum = _
  rw [hFixBEmpty, List.nil_append]
  refine ⟨by
      calc (ft.faceIdxs.toList ++ cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).length
          = ft.faceIdxs.size + (cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).length := by
              rw [List.length_append, Array.length_toList]
        _ = fixF.length + ((List.range cycleSteps.length).flatMap stepF).length := by rw [hFixF, hFL]
        _ = (fixF ++ (List.range cycleSteps.length).flatMap stepF).length := (List.length_append ..).symm,
          hBL, ?_, hBG, ?_⟩
  · intro i hi
    simp only [List.length_append] at hi
    by_cases hlt : i < fixF.length
    · have hl : i < ft.faceIdxs.toList.length := by rw [Array.length_toList, hFixF]; exact hlt
      have hget : (ft.faceIdxs.toList ++ cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).getD i 0 = ft.faceIdxs.getD i 0 := by
        simp only [List.getD, List.getElem?_append_left hl, List.getElem?_eq_getElem hl, Option.getD_some]
        rw [Array.getElem_toList, array_getD_eq_getElem' ft.faceIdxs (by rw [hFixF]; exact hlt)]
      rw [hget, List.getElem_append_left hlt]
      exact hFix.2.2.1 i hlt
    · have hge : fixF.length ≤ i := Nat.le_of_not_lt hlt
      have hge' : ft.faceIdxs.toList.length ≤ i := by rw [Array.length_toList, hFixF]; exact hge
      have hget : (ft.faceIdxs.toList ++ cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).getD i 0 =
          (cycleSteps.flatMap fun tr => (tr.tableTerms.getD 0 ⟨#[], #[], 0⟩).faceIdxs.toList).getD (i - fixF.length) 0 := by
        simp only [List.getD, List.getElem?_append_right hge', Array.length_toList, hFixF]
      rw [hget, List.getElem_append_right hge]
      exact hFG (i - fixF.length) (by omega)
  · rw [List.map_append, List.sum_append, hFixPi, hPiL]
    ring

/-! ### 2.3 Mirror-Aware Global Dual Weights & Gauge-Shifted Telescoping -/

/-- Mirror-aware `GlobalDualWeights D`: equals `buildGlobalDualWeights301` when `mirror = false`,
and negates `phi1, phi2` when `mirror = true` so `K2BoundaryCert.mirror_swap` matches every
reversed boundary edge identically. -/
noncomputable def buildGlobalDualWeights301Mir
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (tb : BndTable301) (mirror : Bool) (vRole : Fin D.m → V301)
    (lxInt leInt : Fin D.m × Fin D.m → Int)
    (hlxAnti : ∀ e : Fin D.m × Fin D.m, lxInt e.swap = -lxInt e)
    (hleAnti : ∀ e : Fin D.m × Fin D.m, leInt e.swap = -leInt e)
    (wLInt wRInt : Fin D.B → Int) : GlobalDualWeights D where
  L := (tb.L : ℝ) / (tb.den : ℝ)
  p v := (tb.pv (vRole v) : ℝ) / (tb.den : ℝ)
  lx e := (lxInt e : ℝ) / (tb.den : ℝ)
  lx_antisymm e := by rw [hlxAnti e]; push_cast; ring
  le e := (leInt e : ℝ) / (tb.den : ℝ)
  le_antisymm e := by rw [hleAnti e]; push_cast; ring
  phi1 v := (if mirror then -((tb.p1Map.find? (vRole v)).getD 0 : ℝ) else ((tb.p1Map.find? (vRole v)).getD 0 : ℝ)) / (tb.den : ℝ)
  phi2 v := (if mirror then -((tb.p2Map.find? (vRole v)).getD 0 : ℝ) else ((tb.p2Map.find? (vRole v)).getD 0 : ℝ)) / (tb.den : ℝ)
  wL k := (wLInt k : ℝ) / (tb.den : ℝ)
  wR k := (wRInt k : ℝ) / (tb.den : ℝ)

private theorem bndKey_bound_of_role301_mir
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
    dualBoundaryWeight W k ≤
      (bndBounds.getD slot 0 : ℝ) / (S : ℝ) + (((-c : Int) : ℝ) / (tb.den : ℝ)) * Real.pi := by
  intro W c
  have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := by
    rw [Rat.mkRat_eq_div]; push_cast
    have hd : (tb.den.toNat : ℝ) = (tb.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
    rw [hd]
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
    have hSpEq : mirrorSwapBoundarySpec (bndSpecOfIntKey 218039432 1000000000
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
      unfold mirrorSwapBoundarySpec bndSpecOfIntKey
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

private theorem cutKey_bound_of_role301_mir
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
  have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := by
    rw [Rat.mkRat_eq_div]; push_cast
    have hd : (tb.den.toNat : ℝ) = (tb.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
    rw [hd]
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
    have hSpEq : mirrorSwapBoundarySpec (bndSpecOfIntKey 218039432 1000000000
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
      unfold mirrorSwapBoundarySpec bndSpecOfIntKey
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

/-! ### 2.4 Table-Free Combinatorial Skeleton Match & Automatic Role-Ledger Builders -/

/-- Exact table-free matching of a physical face `f: D.Face` to a symbolic `SymFaceDesc`:
holds uniformly for EVERY `tb: BndTable301` (`modeId, psiMode` fixed, no `tb` mention). -/
def FaceMatchesSymDesc {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (vRole : Fin D.m → V301) (faceType : D.Face → Nat)
    (odInt : Fin D.m × Fin D.m → Int) (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int))
    (f : D.Face) (d : SymFaceDesc) : Prop :=
  ∃ (v0 v1 v2 : Fin D.m),
    v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
    v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
    vRole v0 = d.v0 ∧ vRole v1 = d.v1 ∧ vRole v2 = d.v2 ∧
    ∀ (tb : BndTable301),
      let flux := canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt
      let e0 := if (v1, v2) ∈ directedEdges (positiveTriangle f) then flux (v1, v2) else flux (v2, v1)
      let e1 := if (v2, v0) ∈ directedEdges (positiveTriangle f) then flux (v2, v0) else flux (v0, v2)
      let e2 := if (v0, v1) ∈ directedEdges (positiveTriangle f) then flux (v0, v1) else flux (v1, v0)
      e0 = tb.eLxLe d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j ∧
      e1 = tb.eLxLe d.ft1S d.ft1O d.e1u d.e1v d.od1 ∧
      e2 = tb.eLxLe d.ft2S d.ft2O d.e2u d.e2v d.od2

/-- Exact table-free matching of an ordinary boundary edge `k: Fin D.B` to a `SymBndDesc`
(supporting BOTH `mirror = false` and `mirror = true`!). -/
def BndMatchesSymDesc {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (mirror : Bool) (vRole : Fin D.m → V301) (wiBnd wjBnd : Fin D.B → Int)
    (k : Fin D.B) (d : SymBndDesc) : Prop :=
  let ui := D.boundary.owner k
  let uj := D.boundary.owner (D.boundary.next k)
  d.oa = (if mirror then vRole uj else vRole ui) ∧
  d.ob = (if mirror then vRole ui else vRole uj) ∧
  d.isCut = false ∧
  d.wi = (if mirror then wjBnd k else wiBnd k) ∧
  d.wj = (if mirror then wiBnd k else wjBnd k) ∧
  ∀ (tb : BndTable301),
    tb.eLxLe 4 0 (vRole ui) (vRole uj) 0 false (wiBnd k) (wjBnd k) =
      tb.eLxLe 4 0 d.oa d.ob 0 false d.wi d.wj

/-- Exact table-free matching of the excised-ear cut chord to a `SymBndDesc` (`isCut = true`). -/
def CutMatchesSymDesc {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (mirror : Bool) (vRole : Fin D.m → V301) (kEar : Fin D.B) (wiCut wjCut : Int)
    (d : SymBndDesc) : Prop :=
  let ui := D.boundary.owner (ownerPrev D kEar)
  let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
  d.oa = (if mirror then vRole uj else vRole ui) ∧
  d.ob = (if mirror then vRole ui else vRole uj) ∧
  d.isCut = true ∧
  d.wi = (if mirror then wjCut else wiCut) ∧
  d.wj = (if mirror then wiCut else wjCut) ∧
  ∀ (tb : BndTable301),
    tb.eLxLe 4 0 (vRole ui) (vRole uj) 0 true wiCut wjCut =
      tb.eLxLe 4 0 d.oa d.ob 0 true d.wi d.wj

/-- Pure symbolic face and boundary descriptor lists for a clean (`e1 = 0, c2 = 0`) cycle word
on `sk: Skel301` — 100% independent of `BndTable301`, `rawCert`, and `K301ItemRawWitnessEx`. -/
def cleanCycleSymDescs (sk : Skel301) (modeId psiMode : Nat) (word : List Nat) :
    List SymFaceDesc × List SymBndDesc :=
  let meta_ := mkSkelMeta301 sk modeId
  let K := sk.K
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
  let stepPair (t : Nat) : List SymFaceDesc × List SymBndDesc :=
    let pCur := (fu0 + t) % K
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let sc := k301LocalAt word t
    let sn := k301LocalAt word ((t + 1) % K)
    let earOpt :=
      match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
      | some (rep, _, _, _) =>
        let gf := word.getD (if t == 0 then K - 1 else t - 1) 0
        some (rep, gf)
      | none => none
    ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn
      (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) earOpt
  (dddSymDescs meta_ sk ++ (List.range K).flatMap (fun t => (stepPair t).1),
   (List.range K).flatMap (fun t => (stepPair t).2))

/-- Anchor shell index `fu0` for `sk` under `modeId`. -/
def earFu0 (sk : Skel301) (modeId : Nat) : Nat :=
  match (mkSkelMeta301 sk modeId).ears[0]? with
  | some (_, fu, _, _) => fu
  | none => 0

/-- **Table-Free Clean Combinatorial Skeleton Match (`Skel301CleanMatch`)**:
zero mention of `BndTable301`, `rawCert`, `fList`, `bList`, `faceSlot`, `bndSlot`,
`faceGauge`, `hFacePerm`, `hBndPerm`, or `hPiInt`! Automatically generates
`CyclicDPTableTelescoping` for EVERY `rw: K301ItemRawWitnessEx`. -/
structure Skel301CleanMatch
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode : Nat)
    (hK : shellCount D = sk.K) (skShift : Nat) (mirror : Bool) : Type where
  vRole : Fin D.m → V301
  faceType : D.Face → Nat
  hFaceTypeNe0 : ∀ f : D.Face, faceType f ≠ 0
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  hDeepRole : ∀ dj : Fin sk.d,
    vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default
  hShellRole :
    ∀ t : Fin sk.K,
      vRole (dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
        (fun s : Fin sk.K => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
          (s.cast hK.symm))
        (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror t) =
      (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K)
        ((canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror).getD t.val 0)
  faceBij :
    D.Face ≃ Fin (cleanCycleSymDescs sk modeId psiMode
      (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).1.length
  bndBij :
    Fin D.B ≃ Fin (cleanCycleSymDescs sk modeId psiMode
      (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).2.length
  hFaceMatch :
    ∀ f : D.Face,
      FaceMatchesSymDesc D vRole faceType odInt (fun _ => 0) (fun _ => 0) none f
        ((cleanCycleSymDescs sk modeId psiMode
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).1[(faceBij f).val]'(faceBij f).isLt)
  hBndMatch :
    ∀ k : Fin D.B,
      BndMatchesSymDesc D mirror vRole (fun _ => 0) (fun _ => 0) k
        ((cleanCycleSymDescs sk modeId psiMode
          (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).2[(bndBij k).val]'(bndBij k).isLt)

private theorem foldl_range_add_eq_sum (n : Nat) (f : Nat → Int) :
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

private theorem sum_interiorSites_eq_deep_add_shell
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

private theorem buildK301CycleSteps_none_getElem
    (cert : FixedSkeletonDPCert)
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (stOf : Nat → K301LocalState) (e1Tr : E1StepTrace)
    (t : Nat) (ht : t < (buildK301CycleSteps cert localCode termSpec stOf e1Tr none).length) :
    ((buildK301CycleSteps cert localCode termSpec stOf e1Tr none)[t]'ht).tableTerms =
      let sc := stOf t
      let sn := stOf ((t + 1) % cert.K)
      let cg := stepEarCarryG cert.filter stOf t
      termSpec t sc sn
        (e1Tr.srcUsed t) (e1Tr.srcProx t) (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t)
        false 0 cg := by
  simp [buildK301CycleSteps]

/-- **Automatic `CyclicDPTableTelescoping` Builder for Clean (`e1 = 0, c2 = 0`) Items**:
eliminates `CoreFullRolePlan301` and `K301FullRoleLedger` completely! Given ONLY the
table-free `Skel301CleanMatch`, automatically constructs the role ledger, slot bijections,
gauge-shifted `piAngleNum` balance, and `CyclicDPTableTelescoping` for EVERY `rw`. -/
theorem cyclicDP_telescoping_auto_cleanOrd
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {cert : K301FullCert} {skIdx : Nat} {mt : K301FullMother} {it : K301FullItem}
    (hValid : K301BundleValid cert)
    (hE1Zero : cert.e1Flag = 0) (hC2Zero : cert.c2Flag = 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    {skShift : Nat} {mirror : Bool}
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (hRW : K301ItemRawWitnessEx cert (cert.skels.getD skIdx default) mt it)
    (hFilt :
      let sk := cert.skels.getD skIdx default
      let fu0 := earFu0 sk cert.modeId
      let dpSh := dpShift sk.K fu0 skShift mirror
      WordMatchesDPFilter (mkItem301Filter cert sk) (canonicalDihedralWord D hT ha0 hK dpSh mirror) none)
    (M : Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default) cert.modeId cert.psiMode hK skShift mirror) :
    let sk := cert.skels.getD skIdx default
    let fu0 := earFu0 sk cert.modeId
    let dpSh := dpShift sk.K fu0 skShift mirror
    let res := buildItem301RawGraph cert sk hRW.raw.tb
    let rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds
    let cycleSteps := buildK301CycleSteps rawCert k301LocalCode (selectRawTermSpec rawCert)
      (fun t => k301LocalAt (canonicalDihedralWord D hT ha0 hK dpSh mirror) t)
      (buildE1StepTrace false rawCert.filter.psiMode 0 0 []) none
    CyclicDPTableTelescoping rawCert cycleSteps 0 := by
  dsimp only at hFilt
  intro sk fu0 dpSh res rawCert cycleSteps
  let meta_ := mkSkelMeta301 sk cert.modeId
  let word := canonicalDihedralWord D hT ha0 hK dpSh mirror
  let tb := hRW.raw.tb
  have hKPos : 0 < sk.K := hK ▸ shellCount_pos_of_residual D hT
  have hChkRaw : checkFixedSkeletonDP rawCert = true := hRW.raw.hCheckRaw hWfSk
  have hRawSpec := buildItem301RawGraph_termSpec cert sk tb hValid.hMode hRW.hTbDen hKPos
  have hResSz : res.2.1.size = sk.K := hRawSpec.1
  have hSchDP : checkDPSchemaMode (mkItem301DPCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds) = true := by
    have hChk := hChkRaw
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkFixedSkeletonDP at hChk
    have hSchRaw : checkDPSchemaMode rawCert = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hChk).1).1
    have hStepSzEq : (mkItem301DPCert cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds).stepEdges.size =
        rawCert.stepEdges.size := by
      simp [rawCert, mkItem301RawCert, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert, hResSz]
    unfold checkDPSchemaMode at hSchRaw ⊢
    rw [hStepSzEq]
    exact hSchRaw
  have hProps := dpFilter_posAllowed_props cert sk mt it res.1 res.2.1 hRW.raw.faceBounds hRW.raw.bndBounds hSchDP
  have hWLen : word.length = sk.K := canonicalDihedralWord_length D hT ha0 hK dpSh mirror
  have hWSumPos : 0 < word.sum := canonicalCapWord_sum_pos D hT ha0 hClean hK dpSh mirror
  -- Helper: per-step symbolic `(faces, bnds, basePi)` matching `cleanCycleSymDescs`
  let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
  let ringArr := Array.ofFn fun u : Fin sk.K => (fu0 + u.val) % sk.K
  have hRingGet (t : Nat) (ht : t < sk.K) : ringArr.getD t 0 = (fu0 + t) % sk.K := by
    rw [array_getD_eq_getElem' ringArr (by simp [ringArr]; exact ht)]; simp [ringArr]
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
      (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) earOpt
  let stepPi (t : Nat) : Int := -2 * tb.pv (meta_.sv ((fu0 + t) % sk.K) (word.getD t 0))
  have hStepsLen : cycleSteps.length = sk.K := buildK301CycleSteps_length _ _ _ _ _ _
  have hStepTS : ∀ (t : Nat) (ht : t < cycleSteps.length),
      let ts := (cycleSteps[t]'ht).tableTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf res.2.2.fList res.2.2.bList (ts.faceIdxs, ts.bndIdxs, ts.piAngleNum)
        ((stepDescs t).1.map (SymFaceDesc.eval tb))
        ((stepDescs t).2.map (SymBndDesc.eval tb 0))
        (stepPi t) := by
    intro t ht
    have htK : t < sk.K := by omega
    have htn : (t + 1) % sk.K < sk.K := Nat.mod_lt _ hKPos
    have hPosT : k301PosAllowed rawCert.filter t (word.getD t 0) = true := hFilt.hPos t htK
    have hPosN : k301PosAllowed rawCert.filter ((t + 1) % sk.K) (word.getD ((t + 1) % sk.K) 0) = true :=
      hFilt.hPos _ htn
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
      rw [array_getD_eq_getElem' _ (by simp; exact hu)] at hpr
      simp only [Array.getElem_ofFn] at hpr
      have hLeMax : word.getD u 0 ≤ max cert.gmc cert.gmt := by
        have h2 := hpr.2
        split_ifs at h2 <;> omega
      exact ⟨hpr.1, hLeMax, hpr.2⟩
    obtain ⟨hallC, hleC, hRngC⟩ := hAllowOf t htK hPosT
    obtain ⟨hallN, hleN, hRngN⟩ := hAllowOf _ htn hPosN
    have hscV : k301ValidState (max cert.gmc cert.gmt) (k301LocalAt word t) = true :=
      DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301LocalAt_valid hleC
    have hsnV : k301ValidState (max cert.gmc cert.gmt) (k301LocalAt word ((t + 1) % sk.K)) = true :=
      DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301LocalAt_valid hleN
    have hstepV : k301ValidStep (k301LocalAt word t) (k301LocalAt word ((t + 1) % sk.K)) = true := by
      rw [← hWLen] at htK ⊢
      exact DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301LocalAt_step hWSumPos htK
    have hE1Trace : ∀ u, (buildE1StepTrace false rawCert.filter.psiMode 0 0 []).srcUsed u = false ∧
        (buildE1StepTrace false rawCert.filter.psiMode 0 0 []).srcProx u = 0 ∧
        (buildE1StepTrace false rawCert.filter.psiMode 0 0 []).dstUsed u = false ∧
        (buildE1StepTrace false rawCert.filter.psiMode 0 0 []).dstProx u = 0 ∧
        (buildE1StepTrace false rawCert.filter.psiMode 0 0 []).isCut u = false := fun _ =>
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hGetEdge : (cycleSteps[t]'ht).tableTerms =
        selectRawTermSpec rawCert t (k301LocalAt word t) (k301LocalAt word ((t + 1) % sk.K))
          false 0 false 0 false false 0 (stepEarCarryG rawCert.filter (k301LocalAt word) t) := by
      have hE := buildK301CycleSteps_none_getElem rawCert k301LocalCode (selectRawTermSpec rawCert)
        (fun u => k301LocalAt word u) (buildE1StepTrace false rawCert.filter.psiMode 0 0 []) t ht
      have hTr := hE1Trace t
      have hKRaw : rawCert.K = sk.K := rfl
      simpa only [cycleSteps, hKRaw, hTr.1, hTr.2.1, hTr.2.2.1, hTr.2.2.2.1, hTr.2.2.2.2] using hE
    rw [hGetEdge]
    -- Relate `stepEarCarryG` and `meta_.ears.toList.find?` when `meta_.earFm.contains pCur`
    have hEarProps : ∀ rep fu fm fv, (rep, fu, fm, fv) ∈ meta_.ears.toList →
        fm < sk.K ∧ fu = (fm + sk.K - 1) % sk.K ∧ fv = (fm + 1) % sk.K ∧
        ¬ meta_.earFm.contains fu ∧ ¬ meta_.earFm.contains fv := by
      intro rep fu fm fv hmem
      unfold skel301WellFormed at hWfSk
      simp only [Bool.and_eq_true] at hWfSk
      have hAll := Array.all_eq_true.mp hWfSk.2
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hiA : idx < meta_.ears.size := by simpa using hidx
      have hp := hAll idx hiA
      rw [← Array.getElem_toList, hget] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hp
      exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2,
        fun hc => Bool.noConfusion (hp.1.2.symm.trans hc),
        fun hc => Bool.noConfusion (hp.2.symm.trans hc)⟩
    have hEarNot0 : meta_.earFm.contains ((fu0 + 0) % sk.K) = false := by
      cases he0 : meta_.ears[0]? with
      | none =>
        have hempty : meta_.earFm = [] := by
          have hsz0 : meta_.ears.size = 0 := by
            by_contra hne; have h0 : 0 < meta_.ears.size := by omega
            simp [Array.getElem?_eq_getElem h0] at he0
          have htl : meta_.ears.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
          have hdef : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
            unfold meta_ mkSkelMeta301; simp [Array.toList_map]
          rw [hdef, htl]; rfl
        simp [hempty]
      | some e0 =>
        rcases e0 with ⟨rep0, fu0', fm0, fv0⟩
        have hmem0 : (rep0, fu0', fm0, fv0) ∈ meta_.ears.toList := by
          have hlt : 0 < meta_.ears.size := by
            by_contra hle; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hle)] at he0
          rw [Array.getElem?_eq_getElem hlt] at he0
          rw [← Option.some.inj he0]
          exact Array.getElem_mem_toList hlt
        have hfuEq : fu0 = fu0' := by simp [fu0, earFu0, meta_, he0]
        have hfuLt : fu0' < sk.K := by
          have hP := hEarProps rep0 fu0' fm0 fv0 hmem0
          rw [hP.2.1]; exact Nat.mod_lt _ hKPos
        have hmod : (fu0 + 0) % sk.K = fu0' := by rw [hfuEq, Nat.add_zero, Nat.mod_eq_of_lt hfuLt]
        rw [hmod]
        exact Bool.eq_false_iff.mpr (hEarProps rep0 fu0' fm0 fv0 hmem0).2.2.2.1
    have hSel := selectRawTermSpec_cleanOrd_termSpec cert sk tb mt it hRW.raw.faceBounds hRW.raw.bndBounds
      hValid.hMode hRW.hTbDen hE1Zero hC2Zero hWfSk hKPos t htK
      (k301LocalAt word t) (k301LocalAt word ((t + 1) % sk.K)) hscV hsnV hstepV
      (stepEarCarryG rawCert.filter (k301LocalAt word) t)
    dsimp only at hSel
    have hringT : (Array.ofFn fun u' : Fin sk.K => ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
        | some (_, fu, _, _) => fu | none => 0) + u'.val) % sk.K).getD t 0 = (fu0 + t) % sk.K :=
      hRingGet t htK
    rw [hringT] at hSel
    simp only [k301LocalAt_fst] at hSel
    have hRingProps :
        (∀ u < sk.K, rawCert.filter.earFm.contains u = meta_.earFm.contains ((fu0 + u) % sk.K)) ∧
        (∀ u < sk.K, rawCert.filter.earFu.contains u = meta_.earFu.contains ((fu0 + u) % sk.K)) ∧
        (∀ u < sk.K, (fu0 + (u + 1) % sk.K) % sk.K = ((fu0 + u) % sk.K + 1) % sk.K) ∧
        (∀ u < sk.K, 0 < u → (fu0 + (u - 1)) % sk.K = ((fu0 + u) % sk.K + sk.K - 1) % sk.K) :=
      ⟨fun u hu => (hProps.2.2.2.1 u hu).trans (congrArg meta_.earFm.contains (hRingGet u hu)),
       fun u hu => (hProps.2.2.2.2.1 u hu).trans (congrArg meta_.earFu.contains (hRingGet u hu)),
       fun u hu =>
         (hRingGet ((u + 1) % sk.K) (Nat.mod_lt _ hKPos)).symm.trans
           ((hProps.2.1 u hu).trans (congrArg (fun x => (x + 1) % sk.K) (hRingGet u hu))),
       fun u hu huPos =>
         (hRingGet (u - 1) (by omega)).symm.trans
           ((hProps.2.2.1 u hu huPos).trans (congrArg (fun x => (x + sk.K - 1) % sk.K) (hRingGet u hu)))⟩
    have hfmFilt : rawCert.filter.earFm.contains t = meta_.earFm.contains ((fu0 + t) % sk.K) :=
      hRingProps.1 t htK
    have hallN' : allowedG301 cert.gBounds (mkSkelMeta301 sk cert.modeId).earFm
        (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt
        (((fu0 + t) % sk.K + 1) % sk.K) (word.getD ((t + 1) % sk.K) 0) = true :=
      hRingProps.2.2.1 t htK ▸ hallN
    cases hfm : meta_.earFm.contains ((fu0 + t) % sk.K) with
    | false =>
      have hfm' : (mkSkelMeta301 sk cert.modeId).earFm.contains ((fu0 + t) % sk.K) = false := hfm
      have hcg0 : stepEarCarryG rawCert.filter (k301LocalAt word) t = 0 := by
        unfold stepEarCarryG
        rw [hfmFilt.trans hfm]; rfl
      have hFindNone : meta_.ears.toList.find? (fun (_, _, fm, _) => fm == (fu0 + t) % sk.K) = none := by
        apply List.find?_eq_none.mpr
        rintro ⟨rep, fu, fm, fv⟩ hmem
        simp only [beq_iff_eq]
        intro hEq
        have hIn : (fu0 + t) % sk.K ∈ meta_.earFm := by
          have : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
            unfold meta_ mkSkelMeta301; simp [Array.toList_map]
          rw [this, List.mem_map]
          exact ⟨(rep, fu, fm, fv), hmem, hEq⟩
        have htr : meta_.earFm.contains ((fu0 + t) % sk.K) = true := List.contains_iff_mem.mpr hIn
        rw [hfm] at htr; exact Bool.noConfusion htr
      have hS := hSel hallC hallN' (fun h => by rw [hfm'] at h; cases h) (fun _ => hcg0)
      have hS' := by
        simp only [hfm', Bool.false_eq_true, ↓reduceIte] at hS
        exact hS
      simpa only [stepDescs, hFindNone, stepPi, k301LocalAt_fst] using hS'
    | true =>
      have hfm' : (mkSkelMeta301 sk cert.modeId).earFm.contains ((fu0 + t) % sk.K) = true := hfm
      have htPos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := by omega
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
          exfalso
          rw [hearFmDef, List.mem_map] at hfmMem
          obtain ⟨⟨rep, fu, fm, fv⟩, hmem, hEq⟩ := hfmMem
          have hn := List.find?_eq_none.mp hf _ hmem
          simp [hEq] at hn
        | some e =>
          rcases e with ⟨rep, fu, fm, fv⟩
          have hmem := List.mem_of_find?_eq_some hf
          have hEq : fm = (fu0 + t) % sk.K := beq_iff_eq.mp (by simpa using List.find?_some hf)
          subst hEq
          exact ⟨rep, fu, fv, rfl, hmem⟩
      obtain ⟨rep, fu, fv, hFindEq, hEarMem⟩ := hFindSome
      have hEP := hEarProps rep fu ((fu0 + t) % sk.K) fv hEarMem
      have hPrevRing : (fu0 + (t - 1)) % sk.K = ((fu0 + t) % sk.K + sk.K - 1) % sk.K :=
        hRingProps.2.2.2 t htK htPos
      have hfuPrev : (fu0 + (t - 1)) % sk.K = fu := hPrevRing.trans hEP.2.1.symm
      have hEarFuPrev : rawCert.filter.earFu.contains (t - 1) = true := by
        rw [hRingProps.2.1 (t - 1) (by omega), hfuPrev]
        apply List.contains_iff_mem.mpr
        have : meta_.earFu = meta_.ears.toList.map (fun (_, fu, _, _) => fu) := by
          unfold meta_ mkSkelMeta301; simp [Array.toList_map]
        rw [this, List.mem_map]; exact ⟨(rep, fu, (fu0 + t) % sk.K, fv), hEarMem, rfl⟩
      have hEarFuCur : rawCert.filter.earFu.contains t = false := by
        rw [hRingProps.2.1 t htK]
        by_contra htr
        have htr' : meta_.earFu.contains ((fu0 + t) % sk.K) = true := Bool.eq_true_of_not_eq_false htr
        have hmemFu : (fu0 + t) % sk.K ∈ meta_.earFu := List.contains_iff_mem.mp htr'
        have : meta_.earFu = meta_.ears.toList.map (fun (_, fu, _, _) => fu) := by
          unfold meta_ mkSkelMeta301; simp [Array.toList_map]
        rw [this, List.mem_map] at hmemFu
        obtain ⟨⟨r2, fu2, fm2, fv2⟩, hm2, hEq2⟩ := hmemFu
        dsimp only at hEq2
        exact (hEarProps r2 fu2 fm2 fv2 hm2).2.2.2.1 (hEq2.symm ▸ hfm)
      have hCgEq : stepEarCarryG rawCert.filter (k301LocalAt word) t = word.getD (t - 1) 0 := by
        unfold stepEarCarryG
        rw [hfmFilt.trans hfm, hEarFuCur, hEarFuPrev]
        simp [htPos, k301LocalAt_fst]
      have hPosPrev := hFilt.hPos (t - 1) (show t - 1 < sk.K by omega)
      obtain ⟨hallPrev, _, hRngPrev⟩ := hAllowOf (t - 1) (by omega) hPosPrev
      have hPrevNotFm : meta_.earFm.contains ((fu0 + (t - 1)) % sk.K) = false := by
        rw [hfuPrev]
        exact Bool.eq_false_iff.mpr hEP.2.2.2.1
      have hNextNotFm : meta_.earFm.contains ((fu0 + (t + 1) % sk.K) % sk.K) = false := by
        rw [hRingProps.2.2.1 t htK, ← hEP.2.2.1]
        exact Bool.eq_false_iff.mpr hEP.2.2.2.2
      simp only [hfm, ↓reduceIte] at hRngC
      simp only [hNextNotFm, Bool.false_eq_true, ↓reduceIte] at hRngN
      simp only [hPrevNotFm, Bool.false_eq_true, ↓reduceIte] at hRngPrev
      have hAllowPrev' : allowedG301 cert.gBounds (mkSkelMeta301 sk cert.modeId).earFm
          (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt
          (((fu0 + t) % sk.K + sk.K - 1) % sk.K) (word.getD (t - 1) 0) = true :=
        hPrevRing ▸ hallPrev
      have hS := hSel hallC hallN'
        (fun _ => ⟨by omega, hRngC.2, hRngN.1, hRngN.2, by rw [hCgEq]; exact hRngPrev.1,
                   by rw [hCgEq]; exact hRngPrev.2, by rw [hCgEq]; exact hAllowPrev'⟩)
        (fun h => by rw [hfm'] at h; cases h)
      have hS' := (by simp only [hfm', ↓reduceIte] at hS; exact hS :
        ∀ rep fu fv, (rep, fu, (fu0 + t) % sk.K, fv) ∈ meta_.ears.toList → _) rep fu fv hEarMem
      have hTNe0 : (t == 0) = false := beq_false_of_ne (by omega)
      simpa only [stepDescs, hFindEq, hTNe0, Bool.false_eq_true, ↓reduceIte, hCgEq, stepPi, k301LocalAt_fst] using hS'
  -- Lift per-step `TermSpecOf` across `fixedTerm` + `cycleSteps` via `allTableTermSpec_of_steps`.
  set fixedPi0 : Int := -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0
  have hFixTS : let ft := rawCert.fixedTerms.getD 0 ⟨#[], #[], 0⟩
      TermSpecOf res.2.2.fList res.2.2.bList (ft.faceIdxs, ft.bndIdxs, ft.piAngleNum)
        ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) [] fixedPi0 := by
    exact hRawSpec.2.1
  have hAllTS := allTableTermSpec_of_steps rawCert cycleSteps res.2.2.fList res.2.2.bList
    ((dddSymDescs meta_ sk).map (SymFaceDesc.eval tb)) fixedPi0
    (fun t => (stepDescs t).1.map (SymFaceDesc.eval tb))
    (fun t => (stepDescs t).2.map (SymBndDesc.eval tb 0))
    stepPi hFixTS hStepTS
  dsimp only at hAllTS
  have hAllFEq :
      (dddSymDescs meta_ sk).map (SymFaceDesc.eval tb) ++
        (List.range cycleSteps.length).flatMap (fun t => (stepDescs t).1.map (SymFaceDesc.eval tb)) =
      (cleanCycleSymDescs sk cert.modeId cert.psiMode word).1.map (SymFaceDesc.eval tb) := by
    rw [hStepsLen]
    unfold cleanCycleSymDescs
    simp only [stepDescs, fu0, earFu0, meta_, List.map_append, List.map_flatMap]
    rfl
  have hAllBEq :
      (List.range cycleSteps.length).flatMap (fun t => (stepDescs t).2.map (SymBndDesc.eval tb 0)) =
      (cleanCycleSymDescs sk cert.modeId cert.psiMode word).2.map (SymBndDesc.eval tb 0) := by
    rw [hStepsLen]
    unfold cleanCycleSymDescs
    simp only [stepDescs, fu0, earFu0, meta_, List.map_flatMap]
    rfl
  rw [hAllFEq, hAllBEq] at hAllTS
  -- Construct `GlobalDualWeights D` and slot maps automatically.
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
    ((cleanCycleSymDescs sk cert.modeId cert.psiMode word).1[(M.faceBij f).val]'(M.faceBij f).isLt |>.eval tb).2
  let faceShift : D.Face → ℝ := fun f => (faceGauge f : ℝ) / (tb.den : ℝ)
  let bndShift : Fin D.B → ℝ := fun k =>
    ((-(min (tb.pv (M.vRole (D.boundary.owner k)))
            (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k))))) : Int) : ℝ) / (tb.den : ℝ)
  have hFLen : fIdxL.length = (cleanCycleSymDescs sk cert.modeId cert.psiMode word).1.length := by
    simpa [fIdxL] using hAllTS.1
  have hBLen : bIdxL.length = (cleanCycleSymDescs sk cert.modeId cert.psiMode word).2.length := by
    simpa [bIdxL] using hAllTS.2.1
  have hFK2 : ∀ idx < rawCert.faceBounds.size,
      K2FaceCert (faceSpecOfKey (res.2.2.fList.getD idx default)) (rawCert.faceBounds.getD idx 0) :=
    hRW.raw.hFaceK2
  have hBK2 : ∀ idx < rawCert.bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey 218039432 1000000000 (res.2.2.bList.getD idx default))
        (rawCert.bndBounds.getD idx 0) := fun idx hlt => by
    have h := hRW.raw.hBndK2 idx hlt
    rw [hValid.hUNum, hValid.hUDen] at h; exact h
  unfold CyclicDPTableTelescoping
  refine k301_fullComplex_telescoping_of_gaugeShifted D hT
    (cert := rawCert) (cycleSteps := cycleSteps) (j := 0) W
    (fun k => by simp [W, buildGlobalDualWeights301Mir])
    faceSlot bndSlot faceShift bndShift ?_ ?_ ?_ ?_ ?_
  · -- Face bounds (all 6 permutations via `dualFaceWeight_le_of_shiftedFaceKey`)
    intro f
    obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2, hfl⟩ := M.hFaceMatch f
    obtain ⟨he0, he1, he2⟩ := hfl tb
    have hiLt : (M.faceBij f).val < ((cleanCycleSymDescs sk cert.modeId cert.psiMode word).1.map (SymFaceDesc.eval tb)).length := by
      rw [List.length_map]; exact (M.faceBij f).isLt
    obtain ⟨hSlotF, hKeyF⟩ := hAllTS.2.2.1 (M.faceBij f).val hiLt
    have hSlotB : faceSlot f < rawCert.faceBounds.size := by
      rw [show rawCert.faceBounds.size = res.2.2.fList.size from hRW.raw.hFaceSz]; exact hSlotF
    have hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := by
      rw [Rat.mkRat_eq_div]; push_cast
      have hd : (tb.den.toNat : ℝ) = (tb.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hRW.hDenPos.le
      rw [hd]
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
      dsimp only [faceGauge, SymFaceDesc.eval, mkFaceKeyGauge]
      rw [hr0, hr1, hr2]
    have hKeyRewrite : res.2.2.fList.getD (faceSlot f) default =
        (let c := min (tb.pv (M.vRole v0)) (min (tb.pv (M.vRole v1)) (tb.pv (M.vRole v2)))
         let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
           sortFace3 (tb.pv (M.vRole v0) - c, e0.1, e0.2)
                     (tb.pv (M.vRole v1) - c, e1.1, e1.2)
                     (tb.pv (M.vRole v2) - c, e2.1, e2.2)
         ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩) := by
      rw [hKeyF]
      dsimp only [SymFaceDesc.eval, mkFaceKeyGauge]
      rw [hr0, hr1, hr2, ← he0, ← he1, ← he2]
    rw [hKeyRewrite] at hCert
    have hb := dualFaceWeight_le_of_shiftedFaceKey D hT.1 W f hRW.hDenPos A hCert
    unfold DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal
    simpa only [faceShift, hGaugeEq] using hb
  · -- Boundary bounds (supporting BOTH `mirror = false` AND `mirror = true` via `bndKey_bound_of_role301_mir`!)
    intro k
    set dB := (cleanCycleSymDescs sk cert.modeId cert.psiMode word).2[(M.bndBij k).val]'(M.bndBij k).isLt
    obtain ⟨hoa, hob, hisCut, hwi, hwj, heqLx⟩ := M.hBndMatch k
    have hiLt : (M.bndBij k).val < ((cleanCycleSymDescs sk cert.modeId cert.psiMode word).2.map (SymBndDesc.eval tb 0)).length := by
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
           (tb.p2Map.find? oa).getD 0, (tb.p2Map.find? ob).getD 0,
           if mirror then 0 else 0, if mirror then 0 else 0, false⟩ := by
      rw [hKeyB]
      dsimp only [SymBndDesc.eval]
      have hFluxEq : flux (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) =
          tb.eLxLe 4 0 dB.oa dB.ob 0 false dB.wi dB.wj := by
        dsimp only [flux]; rw [hFluxB]; exact heqLx tb
      have hoa' : dB.oa = (if mirror then M.vRole (D.boundary.owner (D.boundary.next k)) else M.vRole (D.boundary.owner k)) := hoa
      have hob' : dB.ob = (if mirror then M.vRole (D.boundary.owner k) else M.vRole (D.boundary.owner (D.boundary.next k))) := hob
      have hisCut' : dB.isCut = false := hisCut
      change BndKeyInt.mk tb.den (tb.L + min (tb.pv dB.oa) (tb.pv dB.ob))
        (tb.pv dB.oa - min (tb.pv dB.oa) (tb.pv dB.ob))
        (tb.pv dB.ob - min (tb.pv dB.oa) (tb.pv dB.ob))
        (tb.eLxLe 4 0 dB.oa dB.ob 0 dB.isCut dB.wi dB.wj).1
        (tb.eLxLe 4 0 dB.oa dB.ob 0 dB.isCut dB.wi dB.wj).2
        ((tb.p1Map.find? dB.oa).getD 0) ((tb.p1Map.find? dB.ob).getD 0)
        ((tb.p2Map.find? dB.oa).getD 0) ((tb.p2Map.find? dB.ob).getD 0)
        (if (0 : Nat) != 0 then dB.wi * (tb.psiMap.find? dB.oa).getD 0 else 0)
        (if (0 : Nat) != 0 then dB.wj * (tb.psiMap.find? dB.ob).getD 0 else 0)
        dB.isCut = _
      rw [hisCut', ← hFluxEq, hoa', hob']
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases mirror <;> rfl
    unfold DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.oracleBoundVal
    exact bndKey_bound_of_role301_mir D hT.1 tb hRW.hDenPos mirror M.vRole
      (fun e => (flux e).1) (fun e => (flux e).2) _ _ (fun _ => 0) (fun _ => 0) k hSlotB hBK2 hKeyEq
  · -- Face slot permutation (automatic from `M.faceBij`!)
    let eF : {f : D.Face // f ∈ (Finset.univ : Finset D.Face)} ≃ Fin fIdxL.length :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.faceBij.trans (finCongr hFLen.symm))
    exact finset_toList_map_perm_of_equiv Finset.univ fIdxL eF faceSlot fun f _ => by
      dsimp only [faceSlot, eF]
      have hLt : (M.faceBij f).val < fIdxL.length := by rw [hFLen]; exact (M.faceBij f).isLt
      simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]; rfl
  · -- Boundary slot permutation (automatic from `M.bndBij`!)
    let eB : {k : Fin D.B // k ∈ (Finset.univ : Finset (Fin D.B))} ≃ Fin bIdxL.length :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.bndBij.trans (finCongr hBLen.symm))
    exact finset_toList_map_perm_of_equiv Finset.univ bIdxL eB bndSlot fun k _ => by
      dsimp only [bndSlot, eB]
      have hLt : (M.bndBij k).val < bIdxL.length := by rw [hBLen]; exact (M.bndBij k).isLt
      simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]; rfl
  · -- Exact `piAngleNum` balance (automatic from `hAllTS.2.2.2.2` + `deepBij` + `hShellRole`!)
    have hDenPosR : (0 : ℝ) < (tb.den : ℝ) := by exact_mod_cast hRW.hDenPos
    have hRawDen : (rawCert.den : ℝ) = (tb.den : ℝ) := by exact_mod_cast hRW.hTbDen.symm
    suffices hEq : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) =
        ((allTablePiAngleNum rawCert cycleSteps 0 : Int) : ℝ) / (tb.den : ℝ) by
      rw [hEq, ← hRawDen]
    have hDeepSum : (∑ v ∈ DeepSites D, tb.pv (M.vRole v)) =
        ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).sum := by
      have h1 : (∑ v ∈ DeepSites D, tb.pv (M.vRole v)) = ∑ v : {v // v ∈ DeepSites D}, tb.pv (M.vRole v.val) :=
        (Finset.sum_attach _ _).symm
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
      let ring := dihedralShellRing D hKPos ring0 dpSh mirror
      have hring_inj : Function.Injective ring :=
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing_inj D hKPos ring0
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_inj P h))) dpSh mirror
      have hring_surj : Finset.univ.image ring = ShellSites D :=
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing_surj D hKPos ring0 (by
          rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_surj P]
          ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, ring0]
          exact ⟨fun ⟨t, h⟩ => ⟨t.cast hK.symm, h⟩, fun ⟨u, h⟩ => ⟨u.cast hK, by simpa using h⟩⟩) dpSh mirror
      rw [← hring_surj, Finset.sum_image (fun a _ b _ h => hring_inj h), Fin.sum_univ_def]
      apply congrArg List.sum
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hiK : i < sk.K := by simpa using hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact congrArg tb.pv (M.hShellRole ⟨i, hiK⟩)
    have hFaceGaugeSum : (∑ f : D.Face, faceGauge f) =
        (((cleanCycleSymDescs sk cert.modeId cert.psiMode word).1.map (SymFaceDesc.eval tb)).map Prod.snd).sum := by
      let gL := ((cleanCycleSymDescs sk cert.modeId cert.psiMode word).1.map (SymFaceDesc.eval tb)).map Prod.snd
      have hLen : gL.length = (cleanCycleSymDescs sk cert.modeId cert.psiMode word).1.length := by simp [gL]
      let eF : {f : D.Face // f ∈ (Finset.univ : Finset D.Face)} ≃ Fin gL.length :=
        (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.faceBij.trans (finCongr hLen.symm))
      exact finset_sum_eq_list_sum_of_equiv Finset.univ gL eF faceGauge fun f _ => by
        dsimp only [gL, eF, faceGauge]
        simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply, Fin.val_cast, List.getElem_map]
    have hBndGaugeSum :
        (∑ k : Fin D.B, min (tb.pv (M.vRole (D.boundary.owner k)))
                            (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k))))) =
        (((cleanCycleSymDescs sk cert.modeId cert.psiMode word).2.map (SymBndDesc.eval tb 0)).map Prod.snd).sum := by
      let gL := ((cleanCycleSymDescs sk cert.modeId cert.psiMode word).2.map (SymBndDesc.eval tb 0)).map Prod.snd
      have hLen : gL.length = (cleanCycleSymDescs sk cert.modeId cert.psiMode word).2.length := by simp [gL]
      let eB : {k : Fin D.B // k ∈ (Finset.univ : Finset (Fin D.B))} ≃ Fin gL.length :=
        (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (M.bndBij.trans (finCongr hLen.symm))
      exact finset_sum_eq_list_sum_of_equiv Finset.univ gL eB
        (fun k => min (tb.pv (M.vRole (D.boundary.owner k))) (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k)))))
        fun k _ => by
          set dB := (cleanCycleSymDescs sk cert.modeId cert.psiMode word).2[(M.bndBij k).val]'(M.bndBij k).isLt
          obtain ⟨hoa, hob, _, _, _, _⟩ := M.hBndMatch k
          have hoa' : dB.oa = (if mirror then M.vRole (D.boundary.owner (D.boundary.next k)) else M.vRole (D.boundary.owner k)) := hoa
          have hob' : dB.ob = (if mirror then M.vRole (D.boundary.owner k) else M.vRole (D.boundary.owner (D.boundary.next k))) := hob
          simp only [gL, eB, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply,
            Fin.val_cast, List.getElem_map, SymBndDesc.eval]
          change _ = min (tb.pv dB.oa) (tb.pv dB.ob)
          rw [hoa', hob']
          cases mirror
          · rfl
          · exact min_comm _ _
    have hFixedPi : fixedPi0 = -2 * tb.L - 2 * ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).sum := by
      dsimp only [fixedPi0]
      rw [foldl_range_add_eq_sum sk.d (fun dj => 2 * tb.pv (meta_.dv.getD dj default)) 0, zero_add]
      have hMul2 : ∀ L : List Int, (L.map (2 * ·)).sum = 2 * L.sum := fun L => by
        induction L with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
      have hEqM : ((List.range sk.d).map fun dj => 2 * tb.pv (meta_.dv.getD dj default)) =
          ((List.range sk.d).map fun dj => tb.pv (meta_.dv.getD dj default)).map (2 * ·) := by
        rw [List.map_map]; rfl
      rw [hEqM, hMul2]
    have hStepPiSum : ((List.range cycleSteps.length).map stepPi).sum =
        -2 * ((List.range sk.K).map fun t => tb.pv (meta_.sv ((fu0 + t) % sk.K) (word.getD t 0))).sum := by
      rw [hStepsLen]
      have hMulN2 : ∀ L : List Int, (L.map (-2 * ·)).sum = -2 * L.sum := fun L => by
        induction L with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
      have hEqM : ((List.range sk.K).map stepPi) =
          ((List.range sk.K).map fun t => tb.pv (meta_.sv ((fu0 + t) % sk.K) (word.getD t 0))).map (-2 * ·) := by
        rw [List.map_map]; rfl
      rw [hEqM, hMulN2]
    have hPiEqInt :
        -(2 * tb.L + 2 * (∑ v ∈ D.interiorSites, tb.pv (M.vRole v))) +
          (∑ f : D.Face, faceGauge f) +
          (∑ k : Fin D.B, -(min (tb.pv (M.vRole (D.boundary.owner k)))
                                (tb.pv (M.vRole (D.boundary.owner (D.boundary.next k)))))) =
        allTablePiAngleNum rawCert cycleSteps 0 := by
      rw [hAllTS.2.2.2.2, hFixedPi, hStepPiSum, sum_interiorSites_eq_deep_add_shell D (fun v => tb.pv (M.vRole v)),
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

end DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
