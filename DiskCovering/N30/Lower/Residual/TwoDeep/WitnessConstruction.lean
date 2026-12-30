module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Geometry.Basic.OrthogonalPhase
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
public import DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
public import DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
public import DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
import Mathlib.Tactic

@[expose] public section

/-!
Caller-side witness closure for ALL `d = 2` residual lower-bound obligations
(`60` two-sector DP bundles across single-bundle, `12`-bundle mirror-only, and
`33`-bundle canonical split partitions, plus the `NonAdjacentTwoDeep` zero-bridge
hook), universally parameterized over `CompactStream.Payload` and
`Bridges.CyclicDPOnline.OnlineK2Oracle`:

1. **Unified Outer-Boundary Regimes (`B ∈ {15, 16, 17, 18}`), `CoreBlockCover`,
   & Fan/Pair Bounds**:
   - Proves `d2OuterBoundaryRegime_of_cleanSingleEarLayout`,
     `d2OuterBoundaryRegime_of_earOwned_partition`, and
     `d2OuterBoundaryRegime_of_B15_18` directly from `D2LayoutExtraction`,
     `OuterShellDecomposition`, and `Frontend.Realization.CleanSingleEarLayout`.
   - Discharges `CoreBlockCover D` unconditionally via
     `OuterShellDecomposition.coreBlockCover_of_cover` (`attachedLeafCount D = 0`).
   - Discharges `hgMaxCore`, `hgMaxTip`, `hMinMaxSite`, and legal `(a0, a1)` pair
     membership directly from `Frontend.Realization.unconditional_maxFanDegree_le_gReqByB`,
     `CoveragePartition.DomainBox`, and `TwoDeepSectorData`.
2. **Unconditional Euclidean Reflection (`reflectCover`) & `mirrorPorts` Invariance**:
   - Constructs the reflected strict cover `reflectCover D: RadialStrictVoronoiCover n R`
     under `(x, y) ↦ (x, -y)`, proving exact preservation of Voronoi adjacency,
     faces, boundary owners (with reversed cyclic order via
     `BoundaryCycle.shared_unit_indices_adjacent` + `lemma_B4_ccw_order`),
     `fanDegree`, `singleEarCount`, `quadCapCount`, `CleanSingleEarLayout`,
     `D2OuterBoundaryRegime`, `attachedLeafCount`, pocket counts, and
     `extractDomainPoint`.
   - Proves `reflectCover_layout_toBucket_eq_mirrorPorts`: reflecting `D` and
     `bridge` maps `L.toBucket` to `L.toBucket.mirrorPorts`, unconditionally
     discharging `gX > gY` mirror exclusions for all `d2Mirror12` and `d2Split33`
     bundles.
3. **Unconditional `D2GeneratedTransitionsContain` Extraction & `K302` Oracle
   Bridge**:
   - Extracts concrete `(steps0, steps1, cutChoice)` directly from raw `D` via
     `TwoDeep.AutomatonSpec.{physGNxt0, physCh0, physGNxt1, physCh1, physSingleEarCutPos}`
     and proves `k302_phys_generatedTransitionsContain` directly via
     `Bridges.SectorDPOnline.k302_generatedTransitionsContain`.
   - Connects `Bridges.SectorDPOnline.checkK302OnlineFromPayload_sound` directly to
     both `TwoDeep.AutomatonSpec` (`D2BundleGeneratorComplete` + `D2OracleMatchesGenerator`)
     and `Bridges.SectorDPOnline.k302_oracleMatchesPhysical_of_alignment` via
     `K302BundleOracleClosure`.
4. **Single-Call Payload-Parameterized Closures (`Single`, `d2Mirror12`, `d2Split33`)**:
   - Proves exact bucket-set equivalence between
     `ActivePartitionTable.enumerateD2Buckets` and
     `TwoDeep.ForwardRealization.enumerateD2Buckets`.
   - Exports `d2_adjacent_bundle_payload_closed`,
     `d2_adjacent_mirror_payload_closed`,
     `d2_adjacent_split_pair_payload_closed`, and
     `d2_adjacent_split33_all_pairs_payload_closed` (plus O(1) shard wrapper).
5. **Non-Adjacent Two-Deep Zero-Bridge Exclusion Hooks**:
   - Exports `nonAdjacentTwoDeep_excluded_via_k4`,
     `nonAdjacentTwoDeep_excluded_via_k4_payload`,
     `nonAdjacentTwoDeep_excluded_via_disjoint_star_row`, and
     `d2_full_dichotomy_excluded` for single-line `hNonAdjD2` wiring in `K4` /
     top-level assembly.
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Basic
  (PreparedCover PreparedRadialCover SiteGeneralPosition FourPointCocircular
   BoundaryCircumcenter PerturbationCurve unitDisk_iff
   sqNorm cross dot length vsub)
open DiskCovering.Geometry.Basic.OrthogonalPhase
  (reflect reflect_norm reflect_distance reflect_cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiCell PrivateWitnesses VoronoiAdjacent unitBoundaryCells voronoiEdges voronoiFaces
   VoronoiFace)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid positiveTriangle_positive
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   site_decomposition shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree shellNeighborDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy
   boundaryPrev boundaryNext_prev boundaryPrev_next seven_le_boundary
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   isOOOBoundaryEdge oooBoundaryEdges shellBoundaryEdges fanDegree
   zeroFanSites zeroFanCount maxFanDegree fanDegree_le_maxFanDegree
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount earOwnedEdges earOwnedEdges_subset_ooo
   pureShellSites deepShellSites singlePocketSites doublePocketEdges
   singlePocketCount doublePocketCount RegimeD2)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerPrev ownerStep GlobalDualWeights dualFaceWeight dualBoundaryWeight)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (gReqByB DomainBox DomainPoint IntInterval maxCoreFanDegree maxTipFanDegree
   extractDomainPoint)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D2BundleSpec d2BundleTable D2SplitPairPartition d2Split33Table
   d2BundleTable_summary_ok d2Mirror12_symCover_all_ok d2Split33_1551_exact_ok
   checkD2SplitPairExact checkD2SplitPairExact_sound selectOwned)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout cleanSingleEarLayout_of_ooo_empty
   unconditional_b15_ooo_empty unconditional_maxFanDegree_le_gReqByB)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2BucketDP D2BundleCert D2BlockKind checkD2Bundle checkD2BucketComplement
   checkD2BundlePartition hasXySplit)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces TwoDeepBridge K4PhysicalRealization
   checkD2FamilyComplement)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (NonAdjacentTwoDeep TwoDeepDecomposition twoDeepDecomposition_of_cover
   TwoDeepSectorData enumerateD2Buckets enumerateD2Buckets_sound
   enumerateD2Buckets_complete bucketFeasibleE eFeasibleOnSector_iff
   D2CutRegion PhysicalD2SectorLayout evalD2StepReal evalD2EndpointFanReal
   D2CutPlacement attachCutAt)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (D2StepGeometry extractStepGeo0 extractStepGeo1 stepGeo_partition_and_centralFaces
   D2OuterBoundaryRegime d2OuterBoundaryRegime_of_B15
   d2OuterBoundaryRegime_of_B16_e0 d2OuterBoundaryRegime_of_B16_e1
   SingleEarCutData extractSingleEarCutData classifyCutRegion
   physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data
   D2PhysicalSectorTrace D2GeneratedTransitionsContain D2OracleMatchesPhysical
   d2_adjacent_excluded_of_generated_complement_bundles)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
  (D2StepChoice D2BundleGeneratorComplete D2OracleMatchesGenerator
   physicalEffFan physGNxt0 physCh0 physGNxt1 physCh1
   extractStepRimData0 extractStepRimData1 physSingleEarCutPos
   singlePocket_effFan_ge_one
   d2GeneratedTransitionsContain_of_complete_of_data
   d2OracleMatchesPhysical_of_certifiedK2_of_data)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (FaceVertexAlignment BoundaryWeightAlignment D2CertifiedK2Oracle)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline (OnlineK2Oracle)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
  (K302FullHdr K302FullCert decodeK302FullCert Sig302
   D2SectorChoiceKind D2SectorStepInput D2SectorChoiceValid
   sectorStepsEars sectorStepsOuter sectorStepsHasH3
   D2CertifiedK2Oracle302 D2PhysicalEarCut302 d2_k2Oracle302_of_cover
   K302VerifiedBundle defaultBucketDP
   checkK302OnlineFromPayload checkK302OnlineFromPayload_sound
   D2CutChoice k302_generatedTransitionsContain
   k302_oracleMatchesPhysical_of_alignment
   d2_adjacent_payload_excluded_of_cover
   d2_adjacent_payload_family_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified K4RawBundle K4PotSlice
   decodeK4RawBundle decodeK4Pot checkK4OnlineBundlePayload
   checkK4OnlineBundleBool checkK4OnlineSliceBool initSliceEnv initSliceEnv_wf
   SliceEnv SliceEnvWF Fc6PortEntry materializeK4SliceCert)
open scoped BigOperators Classical

/-! ## Section 1: Unified `D2OuterBoundaryRegime` (`B ∈ {15..18}`), `CoreBlockCover`, & Fan/Pair Bounds -/

/-- Exact `earOwnedEdges` formula for any single `OOO` ear (`¬ isQuadCap`). -/
theorem earOwnedEdges_of_isSingleEar {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {kEar : Fin D.B} (hk : isSingleEar D kEar) :
    earOwnedEdges D kEar = {boundaryPrev D kEar, kEar} := by
  unfold earOwnedEdges
  have hnf : ¬ isForwardQuadCap D kEar := fun h => hk.2 (Or.inl h)
  have hnb : ¬ isBackwardQuadCap D kEar := fun h => hk.2 (Or.inr h)
  simp [hnf, hnb]

/-- **Unconditional `D2OuterBoundaryRegime D e1Flag` from `CleanSingleEarLayout D`**
for ANY `B` (covering `B = 15, 16, 17, 18, 19` uniformly!). -/
theorem d2OuterBoundaryRegime_of_cleanSingleEarLayout
    (D : RadialStrictVoronoiCover 30 radius)
    (hClean : CleanSingleEarLayout D) (e1Flag : Bool)
    (he1 : singleEarCount D = if e1Flag then 1 else 0) :
    D2OuterBoundaryRegime D e1Flag := by
  cases e1Flag with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at he1
    have hse0 : singleEarIndices D = ∅ := Finset.card_eq_zero.mp he1
    change oooBoundaryEdges D = ∅
    rw [hClean.1, hse0]; simp
  | true =>
    simp only [↓reduceIte] at he1
    obtain ⟨kEar, hkEq⟩ := Finset.card_eq_one.mp he1
    have hkMem : kEar ∈ singleEarIndices D := by rw [hkEq]; simp
    have hkSingle : isSingleEar D kEar := (Finset.mem_filter.mp hkMem).2
    refine ⟨kEar, hkSingle, ?_⟩
    rw [hClean.1, hkEq, Finset.singleton_biUnion, earOwnedEdges_of_isSingleEar D hkSingle]

/-- **Weaker `D2OuterBoundaryRegime D e1Flag` Constructor**: requires only that
all `OOO` boundary edges are owned by `rawOOOEars D` and `quadCapCount D = 0`
(automatically satisfied by `CleanSingleEarLayout D` as well as `OuterShellDecomposition`
excised complexes). -/
theorem d2OuterBoundaryRegime_of_earOwned_partition
    (D : RadialStrictVoronoiCover 30 radius)
    (hAllOOO : oooBoundaryEdges D = (rawOOOEars D).biUnion (earOwnedEdges D))
    (hq0 : quadCapCount D = 0) (e1Flag : Bool)
    (he1 : singleEarCount D = if e1Flag then 1 else 0) :
    D2OuterBoundaryRegime D e1Flag := by
  have hrawEq : rawOOOEars D = singleEarIndices D := by
    ext k
    simp only [rawOOOEars, singleEarIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      isSingleEar]
    refine ⟨fun hraw => ⟨hraw, fun hq => ?_⟩, fun h => h.1⟩
    have hpos : 0 < quadCapCount D :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq⟩⟩
    omega
  cases e1Flag with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at he1
    have hse0 : singleEarIndices D = ∅ := Finset.card_eq_zero.mp he1
    change oooBoundaryEdges D = ∅
    rw [hAllOOO, hrawEq, hse0]; simp
  | true =>
    simp only [↓reduceIte] at he1
    obtain ⟨kEar, hkEq⟩ := Finset.card_eq_one.mp he1
    have hkMem : kEar ∈ singleEarIndices D := by rw [hkEq]; simp
    have hkSingle : isSingleEar D kEar := (Finset.mem_filter.mp hkMem).2
    refine ⟨kEar, hkSingle, ?_⟩
    rw [hAllOOO, hrawEq, hkEq, Finset.singleton_biUnion, earOwnedEdges_of_isSingleEar D hkSingle]

/-- **Unified `D2OuterBoundaryRegime D e1Flag` Constructor for ALL `B ∈ {15, 16, 17, 18}`**:
- `B = 15`: auto-discharged unconditionally (`e1Flag = true` refuted by
  `unconditional_b15_ooo_empty`, `e1Flag = false` discharged by `d2OuterBoundaryRegime_of_B15`),
- `B = 16`: auto-discharged unconditionally by `d2OuterBoundaryRegime_of_B16_e0` / `_e1`,
- `B ∈ {17, 18}`: discharged directly from `CleanSingleEarLayout D`. -/
theorem d2OuterBoundaryRegime_of_B15_18
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hB : D.B ∈ ({15, 16, 17, 18} : Finset ℕ)) (e1Flag : Bool)
    (he1 : singleEarCount D = if e1Flag then 1 else 0)
    (hClean1718 : (D.B = 17 ∨ D.B = 18) → CleanSingleEarLayout D) :
    D2OuterBoundaryRegime D e1Flag := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with h15 | h16 | h17 | h18
  · cases e1Flag with
    | false => exact d2OuterBoundaryRegime_of_B15 D hT h15
    | true =>
      have h0 := (unconditional_b15_ooo_empty D hT h15).2.1
      simp only [↓reduceIte] at he1
      omega
  · cases e1Flag with
    | false => exact d2OuterBoundaryRegime_of_B16_e0 D hT h16 (by simpa using he1)
    | true => exact d2OuterBoundaryRegime_of_B16_e1 D hT h16 (by simpa using he1)
  · exact d2OuterBoundaryRegime_of_cleanSingleEarLayout D (hClean1718 (Or.inl h17)) e1Flag he1
  · exact d2OuterBoundaryRegime_of_cleanSingleEarLayout D (hClean1718 (Or.inr h18)) e1Flag he1

/-- Unconditional `RegimeD2 D` derivation from `D.m = 30` and `deepCount D = 2`. -/
theorem regimeD2_of_m30_d2 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) :
    RegimeD2 D := by
  have hsh7 : 7 ≤ shellCount D := shell_ge_seven D hT.1
  have hsum : D.B + shellCount D + deepCount D = D.m := (site_decomposition D).symm
  exact ⟨hm30, hd2, hsh7, by omega⟩

/-- Every `s ∈ ShellSites D` satisfies `fanDegree D s ≤ gReqByB D.B` unconditionally. -/
theorem fanDegree_le_gReqByB_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {s : Fin D.m} (hs : s ∈ ShellSites D) :
    fanDegree D s ≤ gReqByB D.B :=
  (fanDegree_le_maxFanDegree D hs).trans (unconditional_maxFanDegree_le_gReqByB D hT hm30).1

/-- Every `s ∈ deepShellSites D` satisfies `fanDegree D s ≤ maxCoreFanDegree D`. -/
theorem fanDegree_le_maxCoreFanDegree_of_deepShell {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {s : Fin D.m} (hs : s ∈ deepShellSites D) :
    fanDegree D s ≤ maxCoreFanDegree D := by
  have hmem : s ∈ ShellSites D \ singlePocketSites D := by
    rw [Finset.mem_sdiff]
    refine ⟨(Finset.mem_filter.mp hs).1, fun hsp => ?_⟩
    have hpure : s ∈ pureShellSites D := (Finset.mem_filter.mp hsp).1
    obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hs
    exact (Finset.mem_filter.mp hpure).2 z hz hadj
  exact Finset.le_sup (f := fanDegree D) hmem

/-- Every `s ∈ singlePocketSites D` satisfies `fanDegree D s ≤ maxTipFanDegree D`. -/
theorem fanDegree_le_maxTipFanDegree_of_singlePocket {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {s : Fin D.m} (hs : s ∈ singlePocketSites D) :
    fanDegree D s ≤ maxTipFanDegree D :=
  Finset.le_sup (f := fanDegree D) hs

/-- When `doublePocketCount D = 0` and `hPockets`, every `s ∈ pureShellSites D`
lies in `singlePocketSites D` and therefore satisfies `fanDegree D s ≤ maxTipFanDegree D`. -/
theorem pureShellSites_eq_singlePocketSites_of_c2_zero {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hc2 : doublePocketCount D = 0) :
    pureShellSites D = singlePocketSites D := by
  refine (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_).symm
  change (pureShellSites D).card ≤ singlePocketCount D
  omega

/-- Automatic `hgMaxCore` discharge from `maxCoreFanDegree D + e1 ≤ gMaxCore`. -/
theorem hgMaxCore_of_bound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {e1Flag : Bool} {gMaxCore : Nat}
    (h : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ gMaxCore) :
    ∀ s ∈ deepShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore :=
  fun s hs => by
    have := fanDegree_le_maxCoreFanDegree_of_deepShell D hs
    omega

/-- Automatic `hgMaxTip` discharge from `maxFanDegree D + e1 ≤ gMaxTip` (uniform
across all `c2 ≥ 0`), or from `maxTipFanDegree D + e1 ≤ gMaxTip` when `c2 = 0`. -/
theorem hgMaxTip_of_maxFan_bound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {e1Flag : Bool} {gMaxTip : Nat}
    (h : maxFanDegree D + (if e1Flag then 1 else 0) ≤ gMaxTip) :
    ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip :=
  fun s hs => by
    have := fanDegree_le_maxFanDegree D (Finset.mem_filter.mp hs).1
    omega

theorem hgMaxTip_of_c2_zero_bound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hc2 : doublePocketCount D = 0) {e1Flag : Bool} {gMaxTip : Nat}
    (h : maxTipFanDegree D + (if e1Flag then 1 else 0) ≤ gMaxTip) :
    ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip := by
  intro s hs
  rw [pureShellSites_eq_singlePocketSites_of_c2_zero D hPockets hc2] at hs
  have := fanDegree_le_maxTipFanDegree_of_singlePocket D hs
  omega

/-- Automatic `hgMaxCore` + `hgMaxTip` discharge from `unconditional_maxFanDegree_le_gReqByB`
whenever `gReqByB D.B + e1 ≤ gMaxCore` and `gReqByB D.B + e1 ≤ gMaxTip`. -/
theorem hgMax_of_gReqByB (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {e1Flag : Bool} {gMaxCore gMaxTip : Nat}
    (hCore : gReqByB D.B + (if e1Flag then 1 else 0) ≤ gMaxCore)
    (hTip : gReqByB D.B + (if e1Flag then 1 else 0) ≤ gMaxTip) :
    (∀ s ∈ deepShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore) ∧
    (∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip) := by
  have hm := (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
  exact ⟨fun s hs => by have := fanDegree_le_maxFanDegree D (Finset.mem_filter.mp hs).1; omega,
    hgMaxTip_of_maxFan_bound D (by omega)⟩

/-- `fanDegree D s ≤ physicalEffFan D hT hCore hBnd s` unconditionally. -/
theorem fanDegree_le_physicalEffFan (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (s : Fin D.m) :
    fanDegree D s ≤ physicalEffFan D hT hCore hBnd s := by
  cases e1Flag with
  | false => exact le_rfl
  | true => exact Nat.le_add_right _ _

/-- Automatic `hMinMaxSite` discharge whenever `gMinMax ≤ maxFanDegree D`
(or equivalently `gMinMax ≤ maxCoreFanDegree D ∨ gMinMax ≤ maxTipFanDegree D`). -/
theorem hMinMaxSite_of_maxFanDegree (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {gMinMax : Nat}
    (hGe : 0 < gMinMax → gMinMax ≤ maxFanDegree D) :
    0 < gMinMax → ∃ s ∈ ShellSites D, gMinMax ≤ physicalEffFan D hT hCore hBnd s := by
  intro hPos
  have hsh : (ShellSites D).Nonempty := by
    have h7 : 7 ≤ shellCount D := shell_ge_seven D hT.1
    exact Finset.card_pos.mp (by rw [ShellSites_card]; omega)
  obtain ⟨s, hs, hsMax⟩ := Finset.exists_mem_eq_sup (ShellSites D) hsh (fanDegree D)
  refine ⟨s, hs, ?_⟩
  have h1 : gMinMax ≤ fanDegree D s := by
    have := hGe hPos
    unfold maxFanDegree at this
    omega
  exact h1.trans (fanDegree_le_physicalEffFan D hT hCore hBnd s)

/-- `maxCoreFanDegree D ≤ maxFanDegree D` and `maxTipFanDegree D ≤ maxFanDegree D`. -/
theorem maxCore_and_maxTip_le_maxFanDegree {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) :
    maxCoreFanDegree D ≤ maxFanDegree D ∧ maxTipFanDegree D ≤ maxFanDegree D := by
  refine ⟨Finset.sup_mono Finset.sdiff_subset, Finset.sup_mono ?_⟩
  intro s hs
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1

/-- Automatic `hMinMaxSite` from `gMinMax ≤ maxCoreFanDegree D ∨ gMinMax ≤ maxTipFanDegree D`
(which holds immediately on every `gCore.lo ≥ gMinMax` or `gTip.lo ≥ gMinMax` sub-box!). -/
theorem hMinMaxSite_of_core_or_tip (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {gMinMax : Nat}
    (hGe : 0 < gMinMax → gMinMax ≤ maxCoreFanDegree D ∨ gMinMax ≤ maxTipFanDegree D) :
    0 < gMinMax → ∃ s ∈ ShellSites D, gMinMax ≤ physicalEffFan D hT hCore hBnd s :=
  hMinMaxSite_of_maxFanDegree D hT hCore hBnd fun hPos => by
    have hle := maxCore_and_maxTip_le_maxFanDegree D
    rcases hGe hPos with h | h <;> omega

/-- Exact arithmetic characterization of `(min S.a0 S.a1, max S.a0 S.a1)` on any
`TwoDeepSectorData D bridge`: both coordinates are `≥ 2`, their sum equals
`shellCount D - (pureShellSites D).card`, and `max S.a0 S.a1 + 2 ≤ maxDeepDeg`. -/
theorem sector_pair_bounds {D : RadialStrictVoronoiCover 30 radius}
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) :
    2 ≤ min S.a0 S.a1 ∧ min S.a0 S.a1 ≤ max S.a0 S.a1 ∧
    min S.a0 S.a1 + max S.a0 S.a1 + (pureShellSites D).card = shellCount D ∧
    max S.a0 S.a1 + 2 = max (siteDegree D bridge.d0) (siteDegree D bridge.d1) := by
  have ha0 : 2 ≤ S.a0 := S.a0_ge_two
  have ha1 : 2 ≤ S.a1 := S.a1_ge_two
  have hsum : shellCount D = S.a0 + S.a1 + (pureShellSites D).card :=
    S.shellCount_eq_core_add_pure.symm
  have hd0 : S.a0 = siteDegree D bridge.d0 - 2 := S.a0_eq
  have hd1 : S.a1 = siteDegree D bridge.d1 - 2 := S.a1_eq
  have h40 : 4 ≤ siteDegree D bridge.d0 := by omega
  have h41 : 4 ≤ siteDegree D bridge.d1 := by omega
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Automatic `hPairMem` discharge from a finite list `aPairs` whenever `aPairs`
contains all `(a0, a1)` with `2 ≤ a0 ≤ a1`, `a1 ≤ maxA`, `sumLo ≤ a0 + a1 ≤ sumHi`. -/
theorem hPairMem_of_range_complete {D : RadialStrictVoronoiCover 30 radius}
    {bridge : TwoDeepBridge D} {aPairs : Array (Nat × Nat)}
    {maxA sumLo sumHi : Nat}
    (hMaxDeg : ∀ z ∈ DeepSites D, siteDegree D z ≤ maxA + 2)
    (hSumLo : sumLo + (pureShellSites D).card ≤ shellCount D)
    (hSumHi : shellCount D ≤ sumHi + (pureShellSites D).card)
    (hComplete : ∀ a0 a1 : Nat, 2 ≤ a0 → a0 ≤ a1 → a1 ≤ maxA →
      sumLo ≤ a0 + a1 → a0 + a1 ≤ sumHi → (a0, a1) ∈ aPairs.toList) :
    let S := TwoDeepSectorData.ofBridge D bridge
    (min S.a0 S.a1, max S.a0 S.a1) ∈ aPairs.toList := by
  intro S
  have hb := sector_pair_bounds S
  have hd0 := hMaxDeg bridge.d0 bridge.d0_mem_deep
  have hd1 := hMaxDeg bridge.d1 bridge.d1_mem_deep
  exact hComplete (min S.a0 S.a1) (max S.a0 S.a1) hb.1 hb.2.1 (by omega) (by omega) (by omega)

/-! ## Section 2: Unconditional Euclidean Reflection (`reflectCover`) & `mirrorPorts` Invariance -/

noncomputable section

theorem reflect_involutive (p : Point) : reflect (reflect p) = p := by
  rcases p with ⟨x, y⟩; simp [reflect]

theorem reflect_injective : Function.Injective reflect :=
  Function.LeftInverse.injective reflect_involutive

theorem reflect_inUnitDisk_iff (p : Point) :
    inUnitDisk (reflect p) ↔ inUnitDisk p := by
  rw [unitDisk_iff, unitDisk_iff, reflect_norm]

theorem reflect_orientation (a b c : Point) :
    PerturbationCurve.orientation (reflect a) (reflect b) (reflect c) =
      -PerturbationCurve.orientation a b c := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩; rcases c with ⟨cx, cy⟩
  unfold PerturbationCurve.orientation cross vsub reflect
  ring

theorem reflect_orient (a b c : Point) :
    DiskCovering.Geometry.Rod.orient (reflect a) (reflect b) (reflect c) =
      -DiskCovering.Geometry.Rod.orient a b c := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩; rcases c with ⟨cx, cy⟩
  unfold DiskCovering.Geometry.Rod.orient cross vsub reflect
  ring

theorem reflectPreparedRadialCover_cover {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ) :
    covers C.m (fun i => reflect (C.center i)) ρ :=
  ⟨C.cover.1, fun p hp => by
    obtain ⟨i, hi⟩ := C.cover.2 (reflect p) ((reflect_inUnitDisk_iff p).mpr hp)
    refine ⟨i, ?_⟩
    have hd : sqDist p (reflect (C.center i)) = sqDist (reflect p) (C.center i) := by
      rw [← reflect_distance p (reflect (C.center i)), reflect_involutive]
    rw [hd]; exact hi⟩

theorem reflectPreparedRadialCover_private {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ) :
    PrivateWitnesses (fun i => reflect (C.center i)) ρ := fun i => by
  obtain ⟨p, hp, hi, ho⟩ := C.private_points i
  refine ⟨reflect p, (reflect_inUnitDisk_iff p).mpr hp, ?_, fun j hj => ?_⟩
  · rw [reflect_distance]; exact hi
  · rw [reflect_distance]; exact ho j hj

theorem reflectPreparedRadialCover_norm {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ) :
    ∀ i, inUnitDisk (reflect (C.center i)) :=
  fun i => (reflect_inUnitDisk_iff (C.center i)).mpr (C.normalized i)

theorem reflectPreparedRadialCover_gp {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ) :
    SiteGeneralPosition (fun i => reflect (C.center i)) :=
  { injective := reflect_injective.comp C.general_position.injective
    no_three := fun i j k hij hjk hik => by
      rw [reflect_orientation, neg_ne_zero]
      exact C.general_position.no_three i j k hij hjk hik
    no_four := fun i j k l hij hik hil hjk hjl hkl ⟨q, hab, hac, had⟩ => by
      apply C.general_position.no_four i j k l hij hik hil hjk hjl hkl
      have hd : ∀ x : Point, sqDist (reflect q) x = sqDist q (reflect x) := fun x => by
        rw [← reflect_distance (reflect q) x, reflect_involutive]
      exact ⟨reflect q, by rw [hd, hd]; exact hab, by rw [hd, hd]; exact hac,
        by rw [hd, hd]; exact had⟩
    no_boundary_three := fun i j k hij hjk hik ⟨q, hq, hab, hac⟩ => by
      apply C.general_position.no_boundary_three i j k hij hjk hik
      have hd : ∀ x : Point, sqDist (reflect q) x = sqDist q (reflect x) := fun x => by
        rw [← reflect_distance (reflect q) x, reflect_involutive]
      exact ⟨reflect q, by rw [reflect_norm]; exact hq,
        by rw [hd, hd]; exact hab, by rw [hd, hd]; exact hac⟩ }

theorem reflectPreparedRadialCover_wall {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ) :
    ∀ i, sqNorm (reflect (C.center i)) < 1 - ρ ^ 2 :=
  fun i => by rw [reflect_norm]; exact C.radial_wall i

/-- Reflect a prepared radial cover `C` across the horizontal axis `(x, y) ↦ (x, -y)`. -/
abbrev reflectPreparedRadialCover {n : ℕ} {ρ : ℝ} (C : PreparedRadialCover n ρ) :
    PreparedRadialCover n ρ where
  m := C.m
  positive := C.positive
  within_budget := C.within_budget
  center := fun i => reflect (C.center i)
  cover := reflectPreparedRadialCover_cover C
  private_points := reflectPreparedRadialCover_private C
  normalized := reflectPreparedRadialCover_norm C
  general_position := reflectPreparedRadialCover_gp C
  radial_wall := reflectPreparedRadialCover_wall C

/-- **Euclidean Reflection of `RadialStrictVoronoiCover`**:
reflects all disk centers across the `x`-axis (`(x, y) ↦ (x, -y)`), keeping
`m`, `rho`, Voronoi adjacency, faces, boundary owners, fan degrees, ears,
pockets, and `extractDomainPoint` identical while swapping `pX ↔ pY` (`mirrorPorts`). -/
abbrev reflectCover {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    RadialStrictVoronoiCover n R where
  rho := D.rho
  rho_lt := D.rho_lt
  rho_half := D.rho_half
  prepared := reflectPreparedRadialCover D.prepared

theorem reflectCover_voronoiCell_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (i : Fin D.m) (p : Point) :
    VoronoiCell (reflectCover D).center i (reflect p) ↔ VoronoiCell D.center i p := by
  unfold VoronoiCell
  simp only [reflect_inUnitDisk_iff]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  change sqDist (reflect p) (reflect (D.center i)) ≤ sqDist (reflect p) (reflect (D.center j)) ↔ _
  rw [reflect_distance, reflect_distance]

theorem reflectCover_voronoiAdjacent_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (u v : Fin D.m) :
    VoronoiAdjacent (reflectCover D).center u v ↔ VoronoiAdjacent D.center u v := by
  constructor
  · rintro ⟨hne, p, hu, hv⟩
    refine ⟨hne, reflect p, ?_, ?_⟩
    · exact (reflectCover_voronoiCell_iff D u (reflect p)).mp (by simpa [reflect_involutive] using hu)
    · exact (reflectCover_voronoiCell_iff D v (reflect p)).mp (by simpa [reflect_involutive] using hv)
  · rintro ⟨hne, p, hu, hv⟩
    exact ⟨hne, reflect p, (reflectCover_voronoiCell_iff D u p).mpr hu,
      (reflectCover_voronoiCell_iff D v p).mpr hv⟩

theorem reflectCover_unitBoundaryCells {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    unitBoundaryCells (reflectCover D).center = unitBoundaryCells D.center := by
  apply Finset.ext
  intro (i : Fin D.m)
  change i ∈ unitBoundaryCells (reflectCover D).center ↔ i ∈ unitBoundaryCells D.center
  unfold unitBoundaryCells
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hc⟩
    exact ⟨reflect p, by rw [reflect_norm]; exact hp,
      (reflectCover_voronoiCell_iff D i (reflect p)).mp (by simpa [reflect_involutive] using hc)⟩
  · rintro ⟨p, hp, hc⟩
    exact ⟨reflect p, by rw [reflect_norm]; exact hp,
      (reflectCover_voronoiCell_iff D i p).mpr hc⟩

theorem reflectCover_BoundarySites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    BoundarySites (reflectCover D) = BoundarySites D :=
  reflectCover_unitBoundaryCells D

theorem reflectCover_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (reflectCover D).B = D.B := by
  rw [← BoundarySites_card (reflectCover D), ← BoundarySites_card D, reflectCover_BoundarySites]

theorem reflectCover_interiorSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (reflectCover D).interiorSites = D.interiorSites := by
  unfold RadialStrictVoronoiCover.interiorSites RadialStrictVoronoiCover.boundaryOwners
    PreparedCover.boundaryOwners
  exact congrArg (Finset.univ \ ·) (reflectCover_unitBoundaryCells D)

theorem reflectCover_neighbors {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (u : Fin D.m) :
    neighbors (reflectCover D).center u = neighbors D.center u := by
  apply Finset.ext
  intro (v : Fin D.m)
  change v ∈ neighbors (reflectCover D).center u ↔ v ∈ neighbors D.center u
  rw [mem_neighbors, mem_neighbors]
  exact reflectCover_voronoiAdjacent_iff D u v

theorem reflectCover_siteDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (u : Fin D.m) :
    siteDegree (reflectCover D) u = siteDegree D u := by
  unfold siteDegree; rw [reflectCover_neighbors]

theorem reflectCover_ShellSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    ShellSites (reflectCover D) = ShellSites D := by
  apply Finset.ext
  intro (s : Fin D.m)
  change s ∈ ShellSites (reflectCover D) ↔ s ∈ ShellSites D
  rw [mem_ShellSites_iff, mem_ShellSites_iff, reflectCover_interiorSites, reflectCover_BoundarySites]
  refine and_congr_right fun _ => exists_congr fun (o : Fin D.m) =>
    and_congr_right fun _ => reflectCover_voronoiAdjacent_iff D s o

theorem reflectCover_DeepSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    DeepSites (reflectCover D) = DeepSites D := by
  apply Finset.ext
  intro (s : Fin D.m)
  change s ∈ DeepSites (reflectCover D) ↔ s ∈ DeepSites D
  rw [mem_DeepSites_iff, mem_DeepSites_iff, reflectCover_interiorSites, reflectCover_BoundarySites]
  refine and_congr_right fun _ => forall_congr' fun (o : Fin D.m) =>
    imp_congr_right fun _ => not_congr (reflectCover_voronoiAdjacent_iff D s o)

theorem reflectCover_shellCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    shellCount (reflectCover D) = shellCount D := by
  rw [← ShellSites_card, ← ShellSites_card, reflectCover_ShellSites]

theorem reflectCover_deepCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    deepCount (reflectCover D) = deepCount D := by
  rw [← DeepSites_card, ← DeepSites_card, reflectCover_DeepSites]

theorem reflectCover_deepShellSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    deepShellSites (reflectCover D) = deepShellSites D := by
  apply Finset.ext
  intro (s : Fin D.m)
  change s ∈ deepShellSites (reflectCover D) ↔ s ∈ deepShellSites D
  unfold deepShellSites
  rw [Finset.mem_filter, Finset.mem_filter, reflectCover_ShellSites, reflectCover_DeepSites]
  refine and_congr_right fun _ => exists_congr fun (z : Fin D.m) =>
    and_congr_right fun _ => reflectCover_voronoiAdjacent_iff D s z

theorem reflectCover_pureShellSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    pureShellSites (reflectCover D) = pureShellSites D := by
  apply Finset.ext
  intro (s : Fin D.m)
  change s ∈ pureShellSites (reflectCover D) ↔ s ∈ pureShellSites D
  unfold pureShellSites
  rw [Finset.mem_filter, Finset.mem_filter, reflectCover_ShellSites, reflectCover_DeepSites]
  refine and_congr_right fun _ => forall_congr' fun (z : Fin D.m) =>
    imp_congr_right fun _ => not_congr (reflectCover_voronoiAdjacent_iff D s z)

theorem reflectCover_singlePocketSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    singlePocketSites (reflectCover D) = singlePocketSites D := by
  apply Finset.ext
  intro (s : Fin D.m)
  change s ∈ singlePocketSites (reflectCover D) ↔ s ∈ singlePocketSites D
  unfold singlePocketSites
  rw [Finset.mem_filter, Finset.mem_filter, reflectCover_pureShellSites]
  refine and_congr_right fun _ => forall_congr' fun (w : Fin D.m) =>
    imp_congr_right fun _ => not_congr (reflectCover_voronoiAdjacent_iff D s w)

theorem reflectCover_doublePocketEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    doublePocketEdges (reflectCover D) = doublePocketEdges D := by
  apply Finset.ext
  intro (e : Finset (Fin D.m))
  change e ∈ doublePocketEdges (reflectCover D) ↔ e ∈ doublePocketEdges D
  unfold doublePocketEdges
  rw [Finset.mem_filter, Finset.mem_filter]
  have hve' : e ∈ voronoiEdges (reflectCover D).center ↔ e ∈ voronoiEdges D.center := by
    by_cases hc : e.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
      rw [DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff,
          DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff]
      exact reflectCover_voronoiAdjacent_iff D u v
    · constructor <;> intro h
      · exact (hc (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2).elim
      · exact (hc (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2).elim
  simp only [hve', reflectCover_pureShellSites, reflectCover_neighbors]

theorem reflectCover_singlePocketCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    singlePocketCount (reflectCover D) = singlePocketCount D := by
  unfold singlePocketCount; rw [reflectCover_singlePocketSites]

theorem reflectCover_doublePocketCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    doublePocketCount (reflectCover D) = doublePocketCount D := by
  unfold doublePocketCount; rw [reflectCover_doublePocketEdges]

theorem reflectCover_faces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (reflectCover D).faces = D.faces := by
  apply Finset.ext
  intro (s : Finset (Fin D.m))
  change s ∈ (reflectCover D).faces ↔ s ∈ D.faces
  unfold RadialStrictVoronoiCover.faces PreparedCover.faces voronoiFaces
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨reflect p, fun i hi => ?_⟩
    exact (reflectCover_voronoiCell_iff D i (reflect p)).mp (by simpa [reflect_involutive] using hp i hi)
  · rintro ⟨p, hp⟩
    exact ⟨reflect p, fun i hi => (reflectCover_voronoiCell_iff D i p).mpr (hp i hi)⟩

/-- Exact face equivalence between `D.Face` and `(reflectCover D).Face` preserving
the underlying 3-element vertex set. -/
def reflectFaceEquiv {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    D.Face ≃ (reflectCover D).Face where
  toFun f := ⟨f.val, by change f.val ∈ (reflectCover D).faces; rw [reflectCover_faces]; exact f.property⟩
  invFun f := ⟨f.val, by change f.val ∈ D.faces; rw [← reflectCover_faces D]; exact f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem reflectFaceEquiv_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) : (reflectFaceEquiv D f).val = f.val := rfl

theorem reflectCover_residualTarget (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) : ResidualTarget (reflectCover D) := by
  rcases hT with ⟨hU, hlo, hm, h29, h30⟩
  exact ⟨hU, hlo, hm, fun h => by rw [reflectCover_B]; exact h29 h,
    fun h => by rw [reflectCover_B]; exact h30 h⟩

theorem reflectCover_regimeD2 (D : RadialStrictVoronoiCover 30 radius)
    (hReg : RegimeD2 D) : RegimeD2 (reflectCover D) := by
  rcases hReg with ⟨hm, hd, hsh, hsum⟩
  exact ⟨hm, by rw [reflectCover_deepCount]; exact hd,
    by rw [reflectCover_shellCount]; exact hsh,
    by rw [reflectCover_B, reflectCover_shellCount]; exact hsum⟩

/-- Exact boundary-index bijection `Fin D.B ≃ Fin (reflectCover D).B` matching
equal boundary owner sites: `(reflectCover D).boundary.owner (σ k) = D.boundary.owner k`. -/
def reflectBoundaryEquiv {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Fin D.B ≃ Fin (reflectCover D).B := by
  have hsurj : ∀ k : Fin D.B, ∃ j : Fin (reflectCover D).B,
      (reflectCover D).boundary.owner j = D.boundary.owner k := by
    intro k
    have hmem : D.boundary.owner k ∈ unitBoundaryCells (reflectCover D).center := by
      rw [reflectCover_unitBoundaryCells]
      exact D.boundary.owner_boundary k
    exact ((reflectCover D).boundary.owner_range _).mp hmem
  have hinv : ∀ j : Fin (reflectCover D).B, ∃ k : Fin D.B,
      D.boundary.owner k = (reflectCover D).boundary.owner j := by
    intro j
    have hmem : (reflectCover D).boundary.owner j ∈ unitBoundaryCells D.center := by
      rw [← reflectCover_unitBoundaryCells]
      exact (reflectCover D).boundary.owner_boundary j
    exact (D.boundary.owner_range _).mp hmem
  exact
    { toFun := fun k => (hsurj k).choose
      invFun := fun j => (hinv j).choose
      left_inv := fun k => D.boundary.owner_injective
        ((hinv (hsurj k).choose).choose_spec.trans (hsurj k).choose_spec)
      right_inv := fun j => (reflectCover D).boundary.owner_injective
        ((hsurj (hinv j).choose).choose_spec.trans (hinv j).choose_spec) }

theorem reflectBoundaryEquiv_owner {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    (reflectCover D).boundary.owner (reflectBoundaryEquiv D k) = D.boundary.owner k := by
  unfold reflectBoundaryEquiv
  exact Classical.choose_spec
    (show ∃ j : Fin (reflectCover D).B, (reflectCover D).boundary.owner j = D.boundary.owner k from
      ((reflectCover D).boundary.owner_range _).mp
        (by rw [reflectCover_unitBoundaryCells]; exact D.boundary.owner_boundary k))

/-- **Exact Reversal of Boundary-Cycle Orientation under `reflectCover`**:
`(reflectCover D).boundary.next (σ (D.boundary.next k)) = σ k` for every `k: Fin D.B`,
proved directly from `BoundaryCycle.shared_unit_indices_adjacent`, `lemma_B4_ccw_order`,
and `reflect_cross`. -/
theorem reflectBoundaryEquiv_next_next {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    (reflectCover D).boundary.next (reflectBoundaryEquiv D (D.boundary.next k)) =
      reflectBoundaryEquiv D k := by
  let D' := reflectCover D
  let σ := reflectBoundaryEquiv D
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have hne_own : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
    D.boundary.neighbor_labels_ne (by omega) k
  have hne_idx : σ k ≠ σ (D.boundary.next k) := fun h =>
    hne_own (by rw [← reflectBoundaryEquiv_owner D k, ← reflectBoundaryEquiv_owner D (D.boundary.next k), h])
  have hp_unit : sqNorm (reflect (D.boundary.switch k)) = 1 := by
    rw [reflect_norm]; exact D.boundary.switch_unit k
  have hc1 : VoronoiCell D'.center (D'.boundary.owner (σ k)) (reflect (D.boundary.switch k)) := by
    rw [reflectBoundaryEquiv_owner]
    exact (reflectCover_voronoiCell_iff D _ _).mpr (D.boundary.switch_cells k).1
  have hc2 : VoronoiCell D'.center (D'.boundary.owner (σ (D.boundary.next k)))
      (reflect (D.boundary.switch k)) := by
    rw [reflectBoundaryEquiv_owner]
    exact (reflectCover_voronoiCell_iff D _ _).mpr (D.boundary.switch_cells k).2
  have hadj := D'.boundary.shared_unit_indices_adjacent D'.normalizedCover D'.rho_half
    (σ k) (σ (D.boundary.next k)) hne_idx hp_unit hc1 hc2
  rcases hadj with hfor | hrev
  · exfalso
    have hcrD : 0 < cross (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) :=
      (lemma_B4_ccw_order D hU).2.1 k
    have hcrD' : 0 < cross (scaledCenter D' (D'.boundary.owner (σ k)))
        (scaledCenter D' (D'.boundary.owner (D'.boundary.next (σ k)))) :=
      (lemma_B4_ccw_order D' hU).2.1 (σ k)
    rw [hfor, reflectBoundaryEquiv_owner, reflectBoundaryEquiv_owner] at hcrD'
    have hneg : cross (scaledCenter D' (D.boundary.owner k))
        (scaledCenter D' (D.boundary.owner (D.boundary.next k))) =
        -cross (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
      unfold scaledCenter
      change cross (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • reflect (D.center (D.boundary.owner k)))
        (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • reflect (D.center (D.boundary.owner (D.boundary.next k)))) =
        -cross (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • D.center (D.boundary.owner k))
          (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor D.rho • D.center (D.boundary.owner (D.boundary.next k)))
      dsimp only [reflect, cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    linarith
  · exact hrev

theorem reflectBoundaryEquiv_next {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    (reflectCover D).boundary.next (reflectBoundaryEquiv D k) =
      reflectBoundaryEquiv D (boundaryPrev D k) := by
  have h := reflectBoundaryEquiv_next_next D hU (boundaryPrev D k)
  rwa [boundaryNext_prev D k] at h

theorem reflectBoundaryEquiv_prev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    boundaryPrev (reflectCover D) (reflectBoundaryEquiv D k) =
      reflectBoundaryEquiv D (D.boundary.next k) := by
  apply (reflectCover D).boundary.next_injective
  rw [boundaryNext_prev, reflectBoundaryEquiv_next_next D hU k]

/-- Exact outer-edge bijection `k ↦ σ (D.boundary.next k)` sending every outer
boundary edge `{O_k, O_{k+1}}` of `D` to the same unordered outer boundary edge
of `reflectCover D`, preserving `boundaryEdgeFace` and `boundaryEdgeApex`. -/
def reflectEdgeEquiv {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Fin D.B ≃ Fin (reflectCover D).B :=
  { toFun := fun k => reflectBoundaryEquiv D (D.boundary.next k)
    invFun := fun j => boundaryPrev D ((reflectBoundaryEquiv D).symm j)
    left_inv := fun k => by simp [boundaryPrev_next]
    right_inv := fun j => by simp [boundaryNext_prev] }

theorem reflectCover_boundaryEdgeFace {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    (boundaryEdgeFace (reflectCover D) (reflectEdgeEquiv D k)).val =
      (boundaryEdgeFace D k).val := by
  let D' := reflectCover D
  let j := reflectEdgeEquiv D k
  let f' : D'.Face := reflectFaceEquiv D (boundaryEdgeFace D k)
  have h1 : D'.boundary.owner j ∈ f'.val := by
    have ho : D'.boundary.owner j = D.boundary.owner (D.boundary.next k) :=
      reflectBoundaryEquiv_owner D (D.boundary.next k)
    change D'.boundary.owner j ∈ (boundaryEdgeFace D k).val
    rw [ho]
    exact boundaryEdgeFace_mem_right D k
  have h2 : D'.boundary.owner (D'.boundary.next j) ∈ f'.val := by
    have ho : D'.boundary.owner (D'.boundary.next j) = D.boundary.owner k := by
      change D'.boundary.owner (D'.boundary.next (reflectBoundaryEquiv D (D.boundary.next k))) = _
      rw [reflectBoundaryEquiv_next_next D hU k, reflectBoundaryEquiv_owner]
    change D'.boundary.owner (D'.boundary.next j) ∈ (boundaryEdgeFace D k).val
    rw [ho]
    exact boundaryEdgeFace_mem_left D k
  have heq : f' = boundaryEdgeFace D' j := boundaryEdgeFace_unique D' j h1 h2
  exact (congrArg Subtype.val heq).symm

theorem reflectCover_boundaryEdgeApex {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    boundaryEdgeApex (reflectCover D) (reflectEdgeEquiv D k) = boundaryEdgeApex D k := by
  let D' := reflectCover D
  let j := reflectEdgeEquiv D k
  have hval := reflectCover_boundaryEdgeFace D hU k
  rw [boundaryEdgeFace_val D' j, boundaryEdgeFace_val D k] at hval
  have ho1 : D'.boundary.owner j = D.boundary.owner (D.boundary.next k) :=
    reflectBoundaryEquiv_owner D (D.boundary.next k)
  have ho2 : D'.boundary.owner (D'.boundary.next j) = D.boundary.owner k := by
    change D'.boundary.owner (D'.boundary.next (reflectBoundaryEquiv D (D.boundary.next k))) = _
    rw [reflectBoundaryEquiv_next_next D hU k, reflectBoundaryEquiv_owner]
  rw [ho1, ho2] at hval
  have hspD' := boundaryEdgeApex_spec D' j
  rw [ho1, ho2] at hspD'
  have hmem : (boundaryEdgeApex D' j : Fin D.m) ∈
      ({D.boundary.owner k, D.boundary.owner (D.boundary.next k), boundaryEdgeApex D k} :
        Finset (Fin D.m)) := by
    have hm' : boundaryEdgeApex D' j ∈
        ({D.boundary.owner (D.boundary.next k), D.boundary.owner k, boundaryEdgeApex D' j} :
          Finset (Fin D'.m)) := by simp
    rw [hval] at hm'
    exact hm'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact (hmem.resolve_left hspD'.2.2).resolve_left hspD'.2.1

theorem reflectCover_isOOOBoundaryEdge_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    isOOOBoundaryEdge (reflectCover D) (reflectEdgeEquiv D k) ↔ isOOOBoundaryEdge D k := by
  unfold isOOOBoundaryEdge
  rw [reflectCover_boundaryEdgeApex D hU k, reflectCover_BoundarySites]

theorem reflectCover_fanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (s : Fin D.m) :
    fanDegree (reflectCover D) s = fanDegree D s := by
  unfold fanDegree shellBoundaryEdges
  refine Finset.card_bij (fun j _ => (reflectEdgeEquiv D).symm j) ?_ ?_ ?_
  · intro j hj
    have h : boundaryEdgeApex (reflectCover D) j = s := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq := reflectCover_boundaryEdgeApex D hU ((reflectEdgeEquiv D).symm j)
    rw [Equiv.apply_symm_apply] at hEq
    exact hEq.symm.trans h
  · intro j1 _ j2 _ hEq
    exact (reflectEdgeEquiv D).symm.injective hEq
  · intro k hk
    refine ⟨reflectEdgeEquiv D k, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h : boundaryEdgeApex D k = s := (Finset.mem_filter.mp hk).2
    exact (reflectCover_boundaryEdgeApex D hU k).trans h

theorem reflectCover_attachedLeafCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    attachedLeafCount (reflectCover D) = attachedLeafCount D := by
  unfold attachedLeafCount attachedLeafSites
  have hEq : (ShellSites (reflectCover D)).filter
      (fun s => (neighbors (reflectCover D).center s ∩ (reflectCover D).interiorSites).card ≤ 1 ∧
        1 ≤ fanDegree (reflectCover D) s) =
      (ShellSites D).filter (fun s => (neighbors D.center s ∩ D.interiorSites).card ≤ 1 ∧
        1 ≤ fanDegree D s) := by
    apply Finset.ext
    intro (s : Fin D.m)
    simp only [Finset.mem_filter, reflectCover_ShellSites,
      reflectCover_neighbors, reflectCover_interiorSites, reflectCover_fanDegree D hU]
  rw [hEq]

theorem reflectCover_isRawOOOEars_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    isRawOOOEars (reflectCover D) (reflectBoundaryEquiv D k) ↔ isRawOOOEars D k := by
  let D' := reflectCover D
  let σ := reflectBoundaryEquiv D
  unfold isRawOOOEars
  have h1 : boundaryPrev D' (σ k) = reflectEdgeEquiv D k := reflectBoundaryEquiv_prev D hU k
  have h2 : σ k = reflectEdgeEquiv D (boundaryPrev D k) := by
    change σ k = σ (D.boundary.next (boundaryPrev D k))
    rw [boundaryNext_prev]
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change (boundaryEdgeFace D' (boundaryPrev D' (σ k))).val = (boundaryEdgeFace D' (σ k)).val ↔ _
  rw [h1, h2, reflectCover_boundaryEdgeFace D hU k, reflectCover_boundaryEdgeFace D hU (boundaryPrev D k)]
  exact eq_comm

theorem reflectCover_isForwardQuadCap_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    isForwardQuadCap (reflectCover D) (reflectBoundaryEquiv D k) ↔ isBackwardQuadCap D k := by
  let D' := reflectCover D
  let σ := reflectBoundaryEquiv D
  unfold isForwardQuadCap isBackwardQuadCap
  have hN : D'.boundary.next (σ k) = σ (boundaryPrev D k) := reflectBoundaryEquiv_next D hU k
  have hE1 : σ (boundaryPrev D k) = reflectEdgeEquiv D (boundaryPrev D (boundaryPrev D k)) := by
    change σ (boundaryPrev D k) = σ (D.boundary.next (boundaryPrev D (boundaryPrev D k)))
    rw [boundaryNext_prev]
  have hF : (boundaryEdgeFace D' (D'.boundary.next (σ k))).val =
      (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))).val := by
    rw [hN, hE1]; exact reflectCover_boundaryEdgeFace D hU _
  have hP : boundaryPrev D' (σ k) = σ (D.boundary.next k) := reflectBoundaryEquiv_prev D hU k
  change isRawOOOEars D' (σ k) ∧ D'.boundary.owner (boundaryPrev D' (σ k)) ∈
    (boundaryEdgeFace D' (D'.boundary.next (σ k))).val ↔ _
  rw [reflectCover_isRawOOOEars_iff D hU k, hF, hP, reflectBoundaryEquiv_owner]

theorem reflectCover_isBackwardQuadCap_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    isBackwardQuadCap (reflectCover D) (reflectBoundaryEquiv D k) ↔ isForwardQuadCap D k := by
  let D' := reflectCover D
  let σ := reflectBoundaryEquiv D
  unfold isBackwardQuadCap isForwardQuadCap
  have hP1 : boundaryPrev D' (σ k) = σ (D.boundary.next k) := reflectBoundaryEquiv_prev D hU k
  have hP2 : boundaryPrev D' (boundaryPrev D' (σ k)) = reflectEdgeEquiv D (D.boundary.next k) := by
    rw [hP1]; exact reflectBoundaryEquiv_prev D hU (D.boundary.next k)
  have hF : (boundaryEdgeFace D' (boundaryPrev D' (boundaryPrev D' (σ k)))).val =
      (boundaryEdgeFace D (D.boundary.next k)).val := by
    rw [hP2]; exact reflectCover_boundaryEdgeFace D hU (D.boundary.next k)
  have hN : D'.boundary.next (σ k) = σ (boundaryPrev D k) := reflectBoundaryEquiv_next D hU k
  change isRawOOOEars D' (σ k) ∧ D'.boundary.owner (D'.boundary.next (σ k)) ∈
    (boundaryEdgeFace D' (boundaryPrev D' (boundaryPrev D' (σ k)))).val ↔ _
  rw [reflectCover_isRawOOOEars_iff D hU k, hF, hN, reflectBoundaryEquiv_owner]

theorem reflectCover_isQuadCap_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    isQuadCap (reflectCover D) (reflectBoundaryEquiv D k) ↔ isQuadCap D k := by
  unfold isQuadCap
  rw [reflectCover_isForwardQuadCap_iff D hU k, reflectCover_isBackwardQuadCap_iff D hU k]
  exact or_comm

theorem reflectCover_isSingleEar_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) :
    isSingleEar (reflectCover D) (reflectBoundaryEquiv D k) ↔ isSingleEar D k := by
  unfold isSingleEar
  rw [reflectCover_isRawOOOEars_iff D hU k, reflectCover_isQuadCap_iff D hU k]

theorem reflectCover_singleEarCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    singleEarCount (reflectCover D) = singleEarCount D := by
  unfold singleEarCount singleEarIndices
  refine Finset.card_bij (fun j _ => (reflectBoundaryEquiv D).symm j) ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.mp hj).2
    rwa [← reflectCover_isSingleEar_iff D hU ((reflectBoundaryEquiv D).symm j),
      Equiv.apply_symm_apply]
  · intro j1 _ j2 _ h; exact (reflectBoundaryEquiv D).symm.injective h
  · intro k hk
    refine ⟨reflectBoundaryEquiv D k, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (reflectCover_isSingleEar_iff D hU k).mpr (Finset.mem_filter.mp hk).2

theorem reflectCover_quadCapCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    quadCapCount (reflectCover D) = quadCapCount D := by
  unfold quadCapCount quadCapIndices
  refine Finset.card_bij (fun j _ => (reflectBoundaryEquiv D).symm j) ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.mp hj).2
    rwa [← reflectCover_isQuadCap_iff D hU ((reflectBoundaryEquiv D).symm j),
      Equiv.apply_symm_apply]
  · intro j1 _ j2 _ h; exact (reflectBoundaryEquiv D).symm.injective h
  · intro k hk
    refine ⟨reflectBoundaryEquiv D k, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (reflectCover_isQuadCap_iff D hU k).mpr (Finset.mem_filter.mp hk).2

theorem reflectCover_d2OuterBoundaryRegime {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    D2OuterBoundaryRegime (reflectCover D) e1Flag := by
  let D' := reflectCover D
  cases e1Flag with
  | false =>
    change oooBoundaryEdges D' = ∅
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hk : isOOOBoundaryEdge D ((reflectEdgeEquiv D).symm j) := by
      have h1 : isOOOBoundaryEdge D' j := (Finset.mem_filter.mp hj).2
      rwa [← reflectCover_isOOOBoundaryEdge_iff D hU ((reflectEdgeEquiv D).symm j),
        Equiv.apply_symm_apply]
    have hmem : (reflectEdgeEquiv D).symm j ∈ oooBoundaryEdges D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rw [hBnd] at hmem; cases hmem
  | true =>
    obtain ⟨kEar, hkSingle, hOOO⟩ := hBnd
    refine ⟨reflectBoundaryEquiv D kEar, (reflectCover_isSingleEar_iff D hU kEar).mpr hkSingle, ?_⟩
    ext j
    simp only [oooBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have hP : boundaryPrev D' (reflectBoundaryEquiv D kEar) = reflectEdgeEquiv D kEar :=
      reflectBoundaryEquiv_prev D hU kEar
    have hK : reflectBoundaryEquiv D kEar = reflectEdgeEquiv D (boundaryPrev D kEar) := by
      change reflectBoundaryEquiv D kEar =
        reflectBoundaryEquiv D (D.boundary.next (boundaryPrev D kEar))
      rw [boundaryNext_prev]
    rw [hP, hK]
    constructor
    · intro hJ
      have h1 : (reflectEdgeEquiv D).symm j ∈ oooBoundaryEdges D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [← reflectCover_isOOOBoundaryEdge_iff D hU ((reflectEdgeEquiv D).symm j),
          Equiv.apply_symm_apply]
      rw [hOOO, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with hL | hR
      · right; exact (reflectEdgeEquiv D).symm_apply_eq.mp hL
      · left; exact (reflectEdgeEquiv D).symm_apply_eq.mp hR
    · rintro (rfl | rfl)
      · rw [reflectCover_isOOOBoundaryEdge_iff D hU kEar]
        exact (Finset.mem_filter.mp (by rw [hOOO]; simp : kEar ∈ oooBoundaryEdges D)).2
      · rw [reflectCover_isOOOBoundaryEdge_iff D hU (boundaryPrev D kEar)]
        exact (Finset.mem_filter.mp (by rw [hOOO]; simp : boundaryPrev D kEar ∈ oooBoundaryEdges D)).2

theorem reflectCover_maxCoreFanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    maxCoreFanDegree (reflectCover D) = maxCoreFanDegree D := by
  unfold maxCoreFanDegree
  refine Finset.sup_congr ?_ fun (s : Fin D.m) _ => reflectCover_fanDegree D hU s
  rw [reflectCover_ShellSites, reflectCover_singlePocketSites]

theorem reflectCover_maxTipFanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    maxTipFanDegree (reflectCover D) = maxTipFanDegree D := by
  unfold maxTipFanDegree
  refine Finset.sup_congr ?_ fun (s : Fin D.m) _ => reflectCover_fanDegree D hU s
  exact reflectCover_singlePocketSites D

theorem reflectCover_maxFanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    maxFanDegree (reflectCover D) = maxFanDegree D := by
  unfold maxFanDegree
  refine Finset.sup_congr ?_ fun (s : Fin D.m) _ => reflectCover_fanDegree D hU s
  exact reflectCover_ShellSites D

theorem reflectCover_zeroFanCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    zeroFanCount (reflectCover D) = zeroFanCount D := by
  unfold zeroFanCount zeroFanSites
  have hEq : (ShellSites (reflectCover D)).filter (fun s => fanDegree (reflectCover D) s = 0) =
      (ShellSites D).filter (fun s => fanDegree D s = 0) := by
    apply Finset.ext
    intro (s : Fin D.m)
    rw [Finset.mem_filter, Finset.mem_filter, reflectCover_ShellSites, reflectCover_fanDegree D hU]
  rw [hEq]

/-- **Directed-Edge Orientation Reversal on `reflectCover D`**:
for every face `f: D.Face` and `(u, v) ∈ directedEdges (positiveTriangle f)`,
the reversed edge `(v, u)` lies in `directedEdges (positiveTriangle (reflectFaceEquiv D f))`. -/
theorem reflectCover_directedEdge_swap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {u v : Fin D.m}
    (huv : (u, v) ∈ directedEdges (positiveTriangle f)) :
    (v, u) ∈ directedEdges (positiveTriangle (reflectFaceEquiv D f)) := by
  let D' := reflectCover D
  let f' := reflectFaceEquiv D f
  have hown := directed_edge_owners D.normalizedCover f huv
  let w := hown.choose
  have hws := hown.choose_spec
  have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D'.center)
    (positiveTriangle f') (positiveTriangle_valid D'.normalizedCover f') u v).mpr
    ⟨hws.2.2.2.1, by rw [positiveTriangle_vertices]; exact hws.2.1,
      by rw [positiveTriangle_vertices]; exact hws.2.2.1⟩
  rcases hor with hfor | hrev
  · exfalso
    have hown' := directed_edge_owners D'.normalizedCover f' hfor
    let w' : Fin D.m := hown'.choose
    have hws' := hown'.choose_spec
    have hEqF : f.val = {u, v, w} :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three
        D.normalizedCover f hws.2.2.2.1 hws.2.2.2.2.2.1 hws.2.2.2.2.1 hws.2.1 hws.2.2.1 hws.1
    have hw'In : w' ∈ ({u, v, w} : Finset (Fin D.m)) := hEqF ▸ hws'.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'In
    have hw'Eq : w' = w :=
      (hw'In.resolve_left hws'.2.2.2.2.2.1.symm).resolve_left hws'.2.2.2.2.1.symm
    have horPos' : 0 < DiskCovering.Geometry.Rod.orient (D'.center u) (D'.center v) (D'.center w) :=
      hw'Eq ▸ hws'.2.2.2.2.2.2
    have hneg : DiskCovering.Geometry.Rod.orient (D'.center u) (D'.center v) (D'.center w) =
        -DiskCovering.Geometry.Rod.orient (D.center u) (D.center v) (D.center w) :=
      reflect_orient (D.center u) (D.center v) (D.center w)
    linarith [hws.2.2.2.2.2.2]
  · exact hrev

/-- **Reflected `TwoDeepBridge`**: fixes `(d0, d1)` and swaps `(pX ↔ pY)` and `(fX ↔ fY)`. -/
def reflectBridge {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (bridge : TwoDeepBridge D) : TwoDeepBridge (reflectCover D) where
  d0 := bridge.d0
  d1 := bridge.d1
  d0_ne_d1 := bridge.d0_ne_d1
  deep_eq := (reflectCover_DeepSites D).trans bridge.deep_eq
  deep_adj := (reflectCover_voronoiAdjacent_iff D _ _).mpr bridge.deep_adj
  fX := reflectFaceEquiv D bridge.fY
  fY := reflectFaceEquiv D bridge.fX
  fX_ne_fY := fun h => bridge.fX_ne_fY ((reflectFaceEquiv D).injective h).symm
  dds_eq := by
    ext f
    simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have hiff : f.val ∈ ({bridge.fX.val, bridge.fY.val} : Finset (Finset (Fin D.m))) ↔
        f = reflectFaceEquiv D bridge.fY ∨ f = reflectFaceEquiv D bridge.fX := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inr (Subtype.ext h)
        · exact Or.inl (Subtype.ext h)
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
    rw [reflectCover_DeepSites, ← hiff]
    let f0 : D.Face := (reflectFaceEquiv D).symm f
    have h0 : f0.val = f.val := rfl
    have hmem : f0 ∈ ddsFaces D ↔ f0 = bridge.fX ∨ f0 = bridge.fY := by
      rw [bridge.dds_eq]; simp
    simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [← h0, hmem, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val),
      fun h => h.imp Subtype.ext Subtype.ext⟩
  pX := bridge.pY
  pY := bridge.pX
  pX_shell := by rw [reflectCover_ShellSites]; exact bridge.pY_shell
  pY_shell := by rw [reflectCover_ShellSites]; exact bridge.pX_shell
  pX_ne_pY := bridge.pX_ne_pY.symm
  fX_val := bridge.fY_val
  fY_val := bridge.fX_val
  d0_dir := reflectCover_directedEdge_swap D bridge.fY bridge.d1_dir
  d1_dir := reflectCover_directedEdge_swap D bridge.fX bridge.d0_dir

/-- Characterization of `S.internalCore0` purely in terms of Voronoi neighbors of `d0`. -/
private theorem internalCore0_eq_neighbors_sdiff {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) :
    S.internalCore0 = neighbors D.center bridge.d0 \ {bridge.d1, bridge.pX, bridge.pY} := by
  ext x
  simp only [TwoDeepSectorData.internalCore0, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨i, ⟨hi0, hiLt⟩, rfl⟩
    refine ⟨mem_neighbors.mpr (S.core0_adj_d0 i),
      fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell i) (h ▸ bridge.d1_mem_deep), ?_, ?_⟩
    · rw [← S.core0_start]; exact S.core0_inj.ne (fun h => by have hv : i.val = (0 : Fin (S.a0 + 1)).val := congrArg Fin.val h; change i.val = 0 at hv; omega)
    · rw [← S.core0_end]; exact S.core0_inj.ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
  · rintro ⟨hn, hne1, hneX, hneY⟩
    have hmem := S.core0_covers_d0 x hn
    obtain ⟨i, rfl⟩ := hmem.resolve_left hne1
    refine ⟨i, ⟨?_, ?_⟩, rfl⟩
    · by_contra h0
      have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
      exact hneX (by rw [hi0, S.core0_start])
    · by_contra hge
      have hiEnd : i = ⟨S.a0, Nat.lt_succ_self S.a0⟩ := Fin.ext (by change i.val = S.a0; have := i.isLt; omega)
      exact hneY (by rw [hiEnd, S.core0_end])

/-- Characterization of `S.internalCore1` purely in terms of Voronoi neighbors of `d1`. -/
private theorem internalCore1_eq_neighbors_sdiff {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}
    (S : TwoDeepSectorData D bridge) :
    S.internalCore1 = neighbors D.center bridge.d1 \ {bridge.d0, bridge.pX, bridge.pY} := by
  have h := internalCore0_eq_neighbors_sdiff S.swapBoth
  change S.internalCore1 = neighbors D.center bridge.d1 \ {bridge.d0, bridge.pY, bridge.pX} at h
  rw [h]; congr 1; ext x; simp; tauto

/-- **Exact `mirrorPorts` Bucket Transport Under Euclidean Reflection**:
for ANY `S: TwoDeepSectorData D bridge`, on `D':= reflectCover D` and
`bridge':= reflectBridge bridge`, the physical two-sector bucket `L'.toBucket`
equals `L.toBucket.mirrorPorts`. -/
theorem reflectCover_layout_toBucket_eq_mirrorPorts
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (hCore' : CoreBlockCover (reflectCover D)) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let hReg' := reflectCover_regimeD2 D hReg
    let hPockets' : singlePocketCount D' + 2 * doublePocketCount D' = (pureShellSites D').card := by
      rw [reflectCover_singlePocketCount, reflectCover_doublePocketCount, reflectCover_pureShellSites]
      exact hPockets
    let hBnd' := reflectCover_d2OuterBoundaryRegime D hT.1 hBnd
    let S' := TwoDeepSectorData.ofBridge D' (reflectBridge bridge)
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    let L' := physicalD2SectorLayout_of_data D' hT' hReg' S' hCore' hPockets' hBnd'
    L'.toBucket = L.toBucket.mirrorPorts := by
  intro D' hT' hReg' hPockets' hBnd' S' L L'
  have hCore0Mem : ∀ x : Fin D.m, (∃ i : Fin (S.a0 + 1), S.core0 i = x) ↔
      x ∈ neighbors D.center bridge.d0 ∧ x ≠ bridge.d1 := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨mem_neighbors.mpr (S.core0_adj_d0 i),
        fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell i) (h ▸ bridge.d1_mem_deep)⟩
    · rintro ⟨hn, hne⟩; exact (S.core0_covers_d0 x hn).resolve_left hne
  have ha0 : S'.a0 = S.a0 := by
    rw [S'.a0_eq, S.a0_eq]
    change siteDegree (reflectCover D) bridge.d0 - 2 = siteDegree D bridge.d0 - 2
    rw [reflectCover_siteDegree]
  have ha1 : S'.a1 = S.a1 := by
    rw [S'.a1_eq, S.a1_eq]
    change siteDegree (reflectCover D) bridge.d1 - 2 = siteDegree D bridge.d1 - 2
    rw [reflectCover_siteDegree]
  have hIC0 : S'.internalCore0 = S.internalCore0 := by
    rw [internalCore0_eq_neighbors_sdiff, internalCore0_eq_neighbors_sdiff, reflectCover_neighbors]
    congr 1; ext x; simp [reflectBridge]; tauto
  have hIC1 : S'.internalCore1 = S.internalCore1 := by
    rw [internalCore1_eq_neighbors_sdiff, internalCore1_eq_neighbors_sdiff, reflectCover_neighbors]
    congr 1; ext x; simp [reflectBridge]; tauto
  -- Prove `L'.pockets0 = L.pockets0` and `L'.pockets1 = L.pockets1` via step-edge adjacency.
  have hCore0Mem' : ∀ x : Fin D.m, (∃ i : Fin (S'.a0 + 1), S'.core0 i = x) ↔
      x ∈ neighbors D.center bridge.d0 ∧ x ≠ bridge.d1 := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨by rw [← reflectCover_neighbors D]; exact mem_neighbors.mpr (S'.core0_adj_d0 i),
        fun h => Finset.disjoint_left.mp (disjoint_shell_deep D') (S'.core0_shell i) (h ▸ (reflectBridge bridge).d1_mem_deep)⟩
    · rintro ⟨hn, hne⟩
      have hn' : x ∈ neighbors D'.center bridge.d0 := by rw [reflectCover_neighbors]; exact hn
      exact (S'.core0_covers_d0 x hn').resolve_left hne
  have hStepEdge0_iff : ∀ u v : Fin D.m,
      (∃ r : Fin S'.a0, ({u, v} : Finset (Fin D.m)) = {S'.core0 r.castSucc, S'.core0 r.succ}) ↔
      (∃ r : Fin S.a0, ({u, v} : Finset (Fin D.m)) = {S.core0 r.castSucc, S.core0 r.succ}) := by
    have hchar : ∀ {D0 : RadialStrictVoronoiCover 30 radius} {br0 : TwoDeepBridge D0}
        (S0 : TwoDeepSectorData D0 br0) (u v : Fin D0.m),
        (∃ r : Fin S0.a0, ({u, v} : Finset (Fin D0.m)) = {S0.core0 r.castSucc, S0.core0 r.succ}) ↔
        VoronoiAdjacent D0.center u v ∧
          (∃ i : Fin (S0.a0 + 1), S0.core0 i = u) ∧ (∃ j : Fin (S0.a0 + 1), S0.core0 j = v) := by
      intro D0 br0 S0 u v
      constructor
      · rintro ⟨r, hr⟩
        have hAdj : VoronoiAdjacent D0.center (S0.core0 r.castSucc) (S0.core0 r.succ) :=
          (DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.core0_chordless S0 r.castSucc r.succ).mpr (Or.inl rfl)
        have huIn : u ∈ ({S0.core0 r.castSucc, S0.core0 r.succ} : Finset (Fin D0.m)) := by
          rw [← hr]; simp
        have hvIn : v ∈ ({S0.core0 r.castSucc, S0.core0 r.succ} : Finset (Fin D0.m)) := by
          rw [← hr]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at huIn hvIn
        rcases huIn with rfl | rfl <;> rcases hvIn with rfl | rfl
        · exfalso
          have hcard := congrArg Finset.card hr
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hAdj.1] at hcard
          omega
        · exact ⟨hAdj, ⟨r.castSucc, rfl⟩, ⟨r.succ, rfl⟩⟩
        · exact ⟨hAdj.symm, ⟨r.succ, rfl⟩, ⟨r.castSucc, rfl⟩⟩
        · exfalso
          have hcard := congrArg Finset.card hr
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hAdj.1] at hcard
          omega
      · rintro ⟨hadj, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
        rcases (DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.core0_chordless S0 i j).mp hadj with h1 | h2
        · refine ⟨⟨i.val, by have := j.isLt; omega⟩, ?_⟩
          have hc : (⟨i.val, by have := j.isLt; omega⟩ : Fin S0.a0).castSucc = i := Fin.ext rfl
          have hs : (⟨i.val, by have := j.isLt; omega⟩ : Fin S0.a0).succ = j := Fin.ext (by simp [h1])
          rw [hc, hs]
        · refine ⟨⟨j.val, by have := i.isLt; omega⟩, ?_⟩
          have hc : (⟨j.val, by have := i.isLt; omega⟩ : Fin S0.a0).castSucc = j := Fin.ext rfl
          have hs : (⟨j.val, by have := i.isLt; omega⟩ : Fin S0.a0).succ = i := Fin.ext (by simp [h2])
          rw [hc, hs, Finset.pair_comm]
    intro u v
    rw [hchar S' u v, hchar S u v, reflectCover_voronoiAdjacent_iff, hCore0Mem' u, hCore0Mem u,
      hCore0Mem' v, hCore0Mem v]
  have hStep0_opp : ∀ (r' : Fin S'.a0) (r : Fin S.a0),
      ({S'.core0 r'.castSucc, S'.core0 r'.succ} : Finset (Fin D.m)) =
        {S.core0 r.castSucc, S.core0 r.succ} →
      (extractStepGeo0 S' hCore' hPockets' r').pocketSites =
      (extractStepGeo0 S hCore hPockets r).pocketSites := by
    intro r' r hrPair
    let g' := extractStepGeo0 S' hCore' hPockets' r'
    let g := extractStepGeo0 S hCore hPockets r
    have hDssEq : (S'.dss0 r').val = (S.dss0 r).val := by
      rw [S'.dss0_val r', S.dss0_val r]
      change insert bridge.d0 {S'.core0 r'.castSucc, S'.core0 r'.succ} =
        insert bridge.d0 {S.core0 r.castSucc, S.core0 r.succ}
      rw [hrPair]
    have hOppFace : g'.oppFace.val = g.oppFace.val := by
      have hne_f : reflectFaceEquiv D g.oppFace ≠ S'.dss0 r' := fun h => by
        have hval := congrArg Subtype.val h
        change g.oppFace.val = (S'.dss0 r').val at hval
        rw [hDssEq] at hval
        exact g.oppFace_ne (Subtype.ext hval)
      have huIn : S'.core0 r'.castSucc ∈ (reflectFaceEquiv D g.oppFace).val := by
        change S'.core0 r'.castSucc ∈ g.oppFace.val
        have hm : S'.core0 r'.castSucc ∈ ({S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) := by
          rw [← hrPair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · rw [h1, g.oppFace_val]; simp
        · rw [h2, g.oppFace_val]; simp
      have hvIn : S'.core0 r'.succ ∈ (reflectFaceEquiv D g.oppFace).val := by
        rw [reflectFaceEquiv_val]
        have hm : S'.core0 r'.succ ∈ ({S.core0 r.castSucc, S.core0 r.succ} : Finset (Fin D.m)) := by
          rw [← hrPair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · rw [h1, g.oppFace_val]; simp
        · rw [h2, g.oppFace_val]; simp
      have hpair_le := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two
        D'.normalizedCover (Finset.univ : Finset (Fin D'.m))
        (S'.core0_inj.ne (Fin.castSucc_lt_succ (i := r')).ne)
      let PF := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D'.center
        Finset.univ (S'.core0 r'.castSucc) (S'.core0 r'.succ)
      have hm1 : S'.dss0 r' ∈ PF := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
         by rw [S'.dss0_val]; simp, by rw [S'.dss0_val]; simp⟩
      have hm2 : g'.oppFace ∈ PF := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
         by rw [g'.oppFace_val]; simp, by rw [g'.oppFace_val]; simp⟩
      have hm3 : reflectFaceEquiv D g.oppFace ∈ PF := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩, huIn, hvIn⟩
      have hsub : ({S'.dss0 r', g'.oppFace} : Finset D'.Face) ⊆ PF := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heqPF : PF = {S'.dss0 r', g'.oppFace} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair g'.oppFace_ne.symm]; exact hpair_le)).symm
      rw [heqPF, Finset.mem_insert, Finset.mem_singleton] at hm3
      have hEqF : reflectFaceEquiv D g.oppFace = g'.oppFace := hm3.resolve_left hne_f
      simpa only [reflectFaceEquiv_val] using (congrArg Subtype.val hEqF).symm
    have hApexEq : g'.oppApex = g.oppApex := by
      have hval := hOppFace
      rw [g'.oppFace_val, g.oppFace_val] at hval
      have h1 : g'.oppApex ∈ ({S.core0 r.castSucc, S.core0 r.succ, g.oppApex} : Finset (Fin D.m)) := by
        rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      have hCard3 : g'.oppFace.val.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp g'.oppFace.property).1).2
      have hneU : g'.oppApex ≠ S'.core0 r'.castSucc := fun h => by
        rw [g'.oppFace_val, h] at hCard3
        have hle : ({S'.core0 r'.castSucc, S'.core0 r'.succ, S'.core0 r'.castSucc} : Finset (Fin D.m)).card ≤ 2 := by
          have : ({S'.core0 r'.castSucc, S'.core0 r'.succ, S'.core0 r'.castSucc} : Finset (Fin D.m)) =
              {S'.core0 r'.castSucc, S'.core0 r'.succ} := by ext x; simp; tauto
          rw [this]; exact Finset.card_le_two
        omega
      have hneV : g'.oppApex ≠ S'.core0 r'.succ := fun h => by
        rw [g'.oppFace_val, h] at hCard3
        have hle : ({S'.core0 r'.castSucc, S'.core0 r'.succ, S'.core0 r'.succ} : Finset (Fin D.m)).card ≤ 2 := by
          have : ({S'.core0 r'.castSucc, S'.core0 r'.succ, S'.core0 r'.succ} : Finset (Fin D.m)) =
              {S'.core0 r'.castSucc, S'.core0 r'.succ} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        omega
      have hne1 : g'.oppApex ≠ S.core0 r.castSucc := fun h => by
        have hm : g'.oppApex ∈ ({S'.core0 r'.castSucc, S'.core0 r'.succ} : Finset (Fin D.m)) := by
          rw [hrPair, h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact hneU h'
        · exact hneV h'
      have hne2 : g'.oppApex ≠ S.core0 r.succ := fun h => by
        have hm : g'.oppApex ∈ ({S'.core0 r'.castSucc, S'.core0 r'.succ} : Finset (Fin D.m)) := by
          rw [hrPair, h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact hneU h'
        · exact hneV h'
      exact (h1.resolve_left hne1).resolve_left hne2
    cases hk' : g'.kind <;> cases hk : g.kind
    · rw [(g'.c2_spec hk').2.1, (g.c2_spec hk).2.1]
    · exfalso
      have hB : g'.oppApex ∈ BoundarySites D := by
        rw [← reflectCover_BoundarySites]; exact (g'.c2_spec hk').1
      have hS : g.oppApex ∈ ShellSites D := (Finset.mem_filter.mp (Finset.mem_filter.mp (g.c4_spec hk).1).1).1
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (hApexEq ▸ hS)
    · exfalso
      have hB : g'.oppApex ∈ BoundarySites D := by
        rw [← reflectCover_BoundarySites]; exact (g'.c2_spec hk').1
      obtain ⟨_, _, _, _, _, hps, _⟩ := g.c6_spec _ hk
      have hp : g.oppApex ∈ pureShellSites D := g.pocketSites_sub (by rw [hps]; simp)
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (hApexEq ▸ (Finset.mem_filter.mp hp).1)
    · exfalso
      have hB : g.oppApex ∈ BoundarySites D := (g.c2_spec hk).1
      have hS : g'.oppApex ∈ ShellSites D := by
        rw [← reflectCover_ShellSites]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (g'.c4_spec hk').1).1).1
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (hApexEq.symm ▸ hS)
    · rw [(g'.c4_spec hk').2.1, (g.c4_spec hk).2.1, hApexEq]
    · exfalso
      have h1 : g'.oppApex ∈ singlePocketSites D := by
        rw [← reflectCover_singlePocketSites]; exact (g'.c4_spec hk').1
      obtain ⟨w', hw'P, _, _, hDbl, _⟩ := g.c6_spec _ hk
      have hadj : VoronoiAdjacent D.center g.oppApex w' :=
        (DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center _ _).mp
          (Finset.mem_filter.mp hDbl).1
      exact (Finset.mem_filter.mp h1).2 w' hw'P (hApexEq.symm ▸ hadj)
    · exfalso
      have hB : g.oppApex ∈ BoundarySites D := (g.c2_spec hk).1
      obtain ⟨_, _, _, _, _, hps, _⟩ := g'.c6_spec _ hk'
      have hp : g'.oppApex ∈ pureShellSites D := by
        rw [← reflectCover_pureShellSites]; exact g'.pocketSites_sub (by rw [hps]; simp)
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB (hApexEq.symm ▸ (Finset.mem_filter.mp hp).1)
    · exfalso
      have h1 : g.oppApex ∈ singlePocketSites D := (g.c4_spec hk).1
      obtain ⟨w', hw'P, _, _, hDbl, _⟩ := g'.c6_spec _ hk'
      rw [reflectCover_doublePocketEdges] at hDbl
      rw [reflectCover_pureShellSites] at hw'P
      have hadj : VoronoiAdjacent D.center g'.oppApex w' :=
        (DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center _ _).mp
          (Finset.mem_filter.mp hDbl).1
      exact (Finset.mem_filter.mp h1).2 w' hw'P (hApexEq ▸ hadj)
    · obtain ⟨w1, hw1P, _, hw1ne, hDbl1, hps1, _⟩ := g'.c6_spec _ hk'
      obtain ⟨w2, hw2P, _, hw2ne, hDbl2, hps2, _⟩ := g.c6_spec _ hk
      rw [reflectCover_doublePocketEdges] at hDbl1
      rw [reflectCover_pureShellSites] at hw1P
      rw [hps1, hps2, hApexEq]
      have hwEq : w1 = w2 := by
        have hmem1 := (Finset.mem_filter.mp (hApexEq ▸ hDbl1)).2
        have hmem2 := (Finset.mem_filter.mp hDbl2).2
        obtain ⟨s1, s2, _, _, hne12, hEq1, hN1, hN2⟩ := hmem1
        obtain ⟨t1, t2, _, _, hne34, hEq2, hM1, hM2⟩ := hmem2
        have hgIn1 : g.oppApex ∈ ({s1, s2} : Finset (Fin D.m)) := by rw [← hEq1]; simp
        have hw1In : w1 ∈ ({s1, s2} : Finset (Fin D.m)) := by rw [← hEq1]; simp
        have hgIn2 : g.oppApex ∈ ({t1, t2} : Finset (Fin D.m)) := by rw [← hEq2]; simp
        have hw2In : w2 ∈ ({t1, t2} : Finset (Fin D.m)) := by rw [← hEq2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hgIn1 hw1In hgIn2 hw2In
        have hEqN1 : neighbors D.center g.oppApex ∩ pureShellSites D = {w1} := by
          rcases hgIn1 with rfl | rfl
          · have : w1 = s2 := hw1In.resolve_left (hApexEq ▸ hw1ne).symm
            rw [this, hN1]
          · have : w1 = s1 := hw1In.resolve_right (hApexEq ▸ hw1ne).symm
            rw [this, hN2]
        have hEqN2 : neighbors D.center g.oppApex ∩ pureShellSites D = {w2} := by
          rcases hgIn2 with rfl | rfl
          · have : w2 = t2 := hw2In.resolve_left hw2ne.symm
            rw [this, hM1]
          · have : w2 = t1 := hw2In.resolve_right hw2ne.symm
            rw [this, hM2]
        exact Finset.singleton_injective (hEqN1.symm.trans hEqN2)
      rw [hwEq]
  have hP0 : L'.pockets0 = L.pockets0 := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro x hx
      change x ∈ Finset.univ.biUnion (fun r' : Fin S'.a0 => (extractStepGeo0 S' hCore' hPockets' r').pocketSites) at hx
      obtain ⟨r', _, hxr'⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨r, hrPair⟩ := (hStepEdge0_iff (S'.core0 r'.castSucc) (S'.core0 r'.succ)).mp ⟨r', rfl⟩
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, (hStep0_opp r' r hrPair) ▸ hxr'⟩
    · intro x hx
      change x ∈ Finset.univ.biUnion (fun r : Fin S.a0 => (extractStepGeo0 S hCore hPockets r).pocketSites) at hx
      obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨r', hr'Pair⟩ := (hStepEdge0_iff (S.core0 r.castSucc) (S.core0 r.succ)).mpr ⟨r, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, (hStep0_opp r' r hr'Pair.symm).symm ▸ hxr⟩
  have hP1 : L'.pockets1 = L.pockets1 := by
    ext x
    have hu : L.pockets0 ∪ L.pockets1 = pureShellSites D := L.pockets_union
    have hu' : L'.pockets0 ∪ L'.pockets1 = pureShellSites D := by
      rw [L'.pockets_union, reflectCover_pureShellSites]
    constructor
    · intro hx1
      have hxNot0 : x ∉ L.pockets0 := by
        rw [← hP0]; exact Finset.disjoint_right.mp L'.pockets_disj hx1
      have hxU : x ∈ L.pockets0 ∪ L.pockets1 := by rw [hu, ← hu']; exact Finset.mem_union_right _ hx1
      exact (Finset.mem_union.mp hxU).resolve_left hxNot0
    · intro hx1
      have hxNot0 : x ∉ L'.pockets0 := by
        rw [hP0]; exact Finset.disjoint_right.mp L.pockets_disj hx1
      have hxU : x ∈ L'.pockets0 ∪ L'.pockets1 := by rw [hu', ← hu]; exact Finset.mem_union_right _ hx1
      exact (Finset.mem_union.mp hxU).resolve_left hxNot0
  have hCutSwap :
      (L'.cutRegion = some .portX ↔ L.cutRegion = some .portY) ∧
      (L'.cutRegion = some .portY ↔ L.cutRegion = some .portX) ∧
      (L'.cutRegion = some .sec0 ↔ L.cutRegion = some .sec0) ∧
      (L'.cutRegion = some .sec1 ↔ L.cutRegion = some .sec1) := by
    cases e1Flag with
    | false =>
      have h0 : L.cutRegion = none := rfl
      have h0' : L'.cutRegion = none := rfl
      simp [h0, h0']
    | true =>
      let P := extractCentralPatchData D hT hCore
      let P' := extractCentralPatchData D' hT' hCore'
      let cd := extractSingleEarCutData D hT hCore P hBnd
      let cd' := extractSingleEarCutData D' hT' hCore' P' hBnd'
      have hsCutEq : cd'.sCut = cd.sCut := by
        have hkEar' : cd'.kEar = reflectBoundaryEquiv D cd.kEar := by
          have hS' : isSingleEar D' (reflectBoundaryEquiv D cd.kEar) :=
            (reflectCover_isSingleEar_iff D hT.1 cd.kEar).mpr cd.isSingle
          have h2 : reflectBoundaryEquiv D cd.kEar ∈ oooBoundaryEdges D' :=
            (earOwnedEdges_subset_ooo D' hS'.1)
              (by rw [earOwnedEdges_of_isSingleEar D' hS']; simp)
          have hEqOOO : oooBoundaryEdges D' = {boundaryPrev D' cd'.kEar, cd'.kEar} := cd'.ooo_eq
          have hNotNext : ¬ isRawOOOEars D' (boundaryPrev D' cd'.kEar) := fun hraw => by
            have hnn := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_not_next D' hraw
            rw [boundaryNext_prev] at hnn
            exact hnn cd'.isSingle.1
          rw [hEqOOO, Finset.mem_insert, Finset.mem_singleton] at h2
          exact (h2.resolve_left fun hEq => hNotNext (hEq ▸ hS'.1)).symm
        have hEarVal : cd'.fEar.val = cd.fEar.val := by
          have hKeq : cd'.kEar = reflectEdgeEquiv D (boundaryPrev D cd.kEar) := by
            rw [hkEar']
            change reflectBoundaryEquiv D cd.kEar =
              reflectBoundaryEquiv D (D.boundary.next (boundaryPrev D cd.kEar))
            rw [boundaryNext_prev]
          rw [cd'.fEar_eq, hKeq, reflectCover_boundaryEdgeFace D hT.1 (boundaryPrev D cd.kEar)]
          have hprev : boundaryEdgeFace D (boundaryPrev D cd.kEar) = boundaryEdgeFace D cd.kEar :=
            cd.isSingle.1
          rw [cd.fEar_eq, hprev]
        have hBackVal : cd'.fBack.val = cd.fBack.val := by
          have hoP' : D'.boundary.owner cd'.kPrev = D.boundary.owner cd.kNext := by
            rw [cd'.kPrev_eq, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, hkEar',
              reflectBoundaryEquiv_prev D hT.1 cd.kEar, reflectBoundaryEquiv_owner, cd.kNext_eq]
          have hoN' : D'.boundary.owner cd'.kNext = D.boundary.owner cd.kPrev := by
            rw [cd'.kNext_eq, hkEar', reflectBoundaryEquiv_next D hT.1 cd.kEar,
              reflectBoundaryEquiv_owner, cd.kPrev_eq, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev]
          have hne_f : reflectFaceEquiv D cd.fBack ≠ cd'.fEar := fun h => by
            have hv := congrArg Subtype.val h
            rw [reflectFaceEquiv_val, hEarVal] at hv
            exact cd.fBack_ne_fEar (Subtype.ext hv)
          have hnePN' : D'.boundary.owner cd'.kPrev ≠ D'.boundary.owner cd'.kNext := by
            intro hEq
            have hCard3 : cd'.fBack.val.card = 3 :=
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp cd'.fBack.property).1).2
            rw [cd'.fBack_val, hEq] at hCard3
            have hle : ({D'.boundary.owner cd'.kNext, D'.boundary.owner cd'.kNext, cd'.sCut} :
                Finset (Fin D'.m)).card ≤ 2 := by
              have : ({D'.boundary.owner cd'.kNext, D'.boundary.owner cd'.kNext, cd'.sCut} :
                  Finset (Fin D'.m)) = {D'.boundary.owner cd'.kNext, cd'.sCut} := by ext x; simp
              rw [this]; exact Finset.card_le_two
            omega
          have hpair_le := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two
            D'.normalizedCover (Finset.univ : Finset (Fin D'.m)) hnePN'
          have hfEarVal' : cd'.fEar.val =
              {D'.boundary.owner cd'.kPrev, D'.boundary.owner cd'.kEar, D'.boundary.owner cd'.kNext} := by
            rw [cd'.fEar_eq, cd'.kPrev_eq, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.boundaryPrev_eq_ownerPrev, cd'.kNext_eq]
            exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D' cd'.isSingle.1
          let PF := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D'.center
            Finset.univ (D'.boundary.owner cd'.kPrev) (D'.boundary.owner cd'.kNext)
          have hm1 : cd'.fEar ∈ PF := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
             by rw [hfEarVal']; simp, by rw [hfEarVal']; simp⟩
          have hm2 : cd'.fBack ∈ PF := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
             by rw [cd'.fBack_val]; simp, by rw [cd'.fBack_val]; simp⟩
          have hm3 : reflectFaceEquiv D cd.fBack ∈ PF := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
             by rw [reflectFaceEquiv_val, hoP', cd.fBack_val]; simp,
             by rw [reflectFaceEquiv_val, hoN', cd.fBack_val]; simp⟩
          have hsub : ({cd'.fEar, cd'.fBack} : Finset D'.Face) ⊆ PF := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have heqPF : PF = {cd'.fEar, cd'.fBack} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair cd'.fBack_ne_fEar.symm]; exact hpair_le)).symm
          rw [heqPF, Finset.mem_insert, Finset.mem_singleton] at hm3
          simpa only [reflectFaceEquiv_val] using (congrArg Subtype.val (hm3.resolve_left hne_f)).symm
        have hmem : cd'.sCut ∈ cd.fBack.val := by rw [← hBackVal, cd'.fBack_val]; simp
        rw [cd.fBack_val, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hsS : cd'.sCut ∈ ShellSites D := by rw [← reflectCover_ShellSites]; exact cd'.sCut_shell
        have hne1 : cd'.sCut ≠ D.boundary.owner cd.kPrev := fun h =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D)
            ((mem_BoundarySites_iff D _).mpr ⟨cd.kPrev, rfl⟩) (h ▸ hsS)
        have hne2 : cd'.sCut ≠ D.boundary.owner cd.kNext := fun h =>
          Finset.disjoint_left.mp (disjoint_boundary_shell D)
            ((mem_BoundarySites_iff D _).mpr ⟨cd.kNext, rfl⟩) (h ▸ hsS)
        exact (hmem.resolve_left hne1).resolve_left hne2
      have hcrL : L.cutRegion = some (classifyCutRegion S L.pockets0 cd.sCut) := rfl
      have hcrL' : L'.cutRegion = some (classifyCutRegion S' L'.pockets0 cd'.sCut) := rfl
      rw [hcrL, hcrL', hsCutEq]
      simp only [Option.some.injEq, classifyCutRegion, hIC0, hP0]
      change (let r' := if cd.sCut = bridge.pY then D2CutRegion.portX
              else if cd.sCut = bridge.pX then D2CutRegion.portY
              else if cd.sCut ∈ S.internalCore0 ∪ L.pockets0 then D2CutRegion.sec0
              else D2CutRegion.sec1
              let r := if cd.sCut = bridge.pX then D2CutRegion.portX
              else if cd.sCut = bridge.pY then D2CutRegion.portY
              else if cd.sCut ∈ S.internalCore0 ∪ L.pockets0 then D2CutRegion.sec0
              else D2CutRegion.sec1
              (r' = .portX ↔ r = .portY) ∧ (r' = .portY ↔ r = .portX) ∧
              (r' = .sec0 ↔ r = .sec0) ∧ (r' = .sec1 ↔ r = .sec1))
      by_cases hX : cd.sCut = bridge.pX
      · simp [hX, bridge.pX_ne_pY]
      · by_cases hY : cd.sCut = bridge.pY
        · simp [hY, bridge.pX_ne_pY.symm]
        · by_cases h0 : cd.sCut ∈ S.internalCore0 ∪ L.pockets0 <;> simp [hX, hY, h0]
  have hsumIC0 : (∑ s ∈ S'.internalCore0, fanDegree D' s) = ∑ s ∈ S.internalCore0, fanDegree D s := by
    rw [hIC0]; exact Finset.sum_congr rfl fun s _ => reflectCover_fanDegree D hT.1 s
  have hsumIC1 : (∑ s ∈ S'.internalCore1, fanDegree D' s) = ∑ s ∈ S.internalCore1, fanDegree D s := by
    rw [hIC1]; exact Finset.sum_congr rfl fun s _ => reflectCover_fanDegree D hT.1 s
  have hsumP0 : (∑ s ∈ L'.pockets0, fanDegree D' s) = ∑ s ∈ L.pockets0, fanDegree D s := by
    rw [hP0]; exact Finset.sum_congr rfl fun s _ => reflectCover_fanDegree D hT.1 s
  have hsumP1 : (∑ s ∈ L'.pockets1, fanDegree D' s) = ∑ s ∈ L.pockets1, fanDegree D s := by
    rw [hP1]; exact Finset.sum_congr rfl fun s _ => reflectCover_fanDegree D hT.1 s
  have hL0 : L'.L0 = L.L0 := by
    unfold PhysicalD2SectorLayout.L0
    rw [hsumIC0, hsumP0]
    simp only [hCutSwap.2.2.1]
  have hL1 : L'.L1 = L.L1 := by
    unfold PhysicalD2SectorLayout.L1
    rw [hsumIC1, hsumP1]
    simp only [hCutSwap.2.2.2]
  have hgX : L'.gXEff = L.gYEff := by
    unfold PhysicalD2SectorLayout.gXEff PhysicalD2SectorLayout.gYEff
    change fanDegree D' bridge.pY + (if L'.cutRegion = some .portX then 1 else 0) =
      fanDegree D bridge.pY + (if L.cutRegion = some .portY then 1 else 0)
    rw [reflectCover_fanDegree D hT.1 bridge.pY]
    simp only [hCutSwap.1]
  have hgY : L'.gYEff = L.gXEff := by
    unfold PhysicalD2SectorLayout.gXEff PhysicalD2SectorLayout.gYEff
    change fanDegree D' bridge.pX + (if L'.cutRegion = some .portY then 1 else 0) =
      fanDegree D bridge.pX + (if L.cutRegion = some .portX then 1 else 0)
    rw [reflectCover_fanDegree D hT.1 bridge.pX]
    simp only [hCutSwap.2.1]
  unfold PhysicalD2SectorLayout.toBucket D2Bucket.mirrorPorts
  simp only [ha0, ha1, hL0, hL1, hgX, hgY]

end

/-! ## Section 3: Unconditional `D2GeneratedTransitionsContain` Extraction & `K302` Oracle Bridge -/

/-- Convert `TwoDeep.AutomatonSpec.D2StepChoice` to `Bridges.SectorDPOnline.D2SectorChoiceKind`. -/
def toSectorChoiceKind : D2StepChoice → D2SectorChoiceKind
  | .c2 => .c2
  | .c4 gT => .c4 gT
  | .c6 diag gA gB => .c6 diag gA gB

theorem toSectorChoiceKind_toBlockKind (ch : D2StepChoice) :
    (toSectorChoiceKind ch).toBlockKind = ch.toBlockKind := by
  cases ch <;> rfl

theorem toSectorChoiceKind_earDelta (ch : D2StepChoice) :
    (toSectorChoiceKind ch).earDelta = ch.earDelta := by
  cases ch <;> rfl

theorem toSectorChoiceKind_lDelta (ch : D2StepChoice) :
    (toSectorChoiceKind ch).lDelta = ch.tipFanSum := by
  cases ch <;> rfl

noncomputable section

/-- Concrete `Bridges.SectorDPOnline.D2SectorStepInput` sequence for sector `0`
extracted directly from `D` via `TwoDeep.AutomatonSpec.{physGNxt0, physCh0}`. -/
def physSteps0 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    List D2SectorStepInput :=
  (List.finRange S.a0).map fun r =>
    ⟨physGNxt0 D hT S hCore hBnd r, toSectorChoiceKind (physCh0 D hT S hCore hPockets hBnd r)⟩

/-- Concrete `Bridges.SectorDPOnline.D2SectorStepInput` sequence for sector `1`
extracted directly from `D` via `TwoDeep.AutomatonSpec.{physGNxt1, physCh1}`. -/
def physSteps1 (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    List D2SectorStepInput :=
  (List.finRange S.a1).map fun r =>
    ⟨physGNxt1 D hT S hCore hBnd r, toSectorChoiceKind (physCh1 D hT S hCore hPockets hBnd r)⟩

/-- No-adjacent-zero-fan core-edge condition matching `cert.hd.fc200`. -/
def NoAdjZeroCoreEdge (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) : Prop :=
  (∀ r : Fin S.a0, 0 < r.val → r.val + 1 < S.a0 →
    ¬ (physicalEffFan D hT hCore hBnd (S.core0 r.castSucc) = 0 ∧
       physicalEffFan D hT hCore hBnd (S.core0 r.succ) = 0)) ∧
  (∀ r : Fin S.a1, 0 < r.val → r.val + 1 < S.a1 →
    ¬ (physicalEffFan D hT hCore hBnd (S.core1 r.castSucc) = 0 ∧
       physicalEffFan D hT hCore hBnd (S.core1 r.succ) = 0))

/-- Automatic `NoAdjZeroCoreEdge` whenever `zeroFanCount D ≤ 1` (in particular
always true in the `BH` regime `zeroFanCount D = 0`!). -/
theorem noAdjZeroCoreEdge_of_zeroFanCount_le_one
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (hz : zeroFanCount D ≤ 1) :
    NoAdjZeroCoreEdge D hT S hCore hBnd := by
  have hne : ∀ u v : Fin D.m, u ∈ ShellSites D → v ∈ ShellSites D → u ≠ v →
      ¬ (physicalEffFan D hT hCore hBnd u = 0 ∧ physicalEffFan D hT hCore hBnd v = 0) := by
    intro u v hu hv huv ⟨hfu, hfv⟩
    have h0u : fanDegree D u = 0 := Nat.eq_zero_of_le_zero ((fanDegree_le_physicalEffFan D hT hCore hBnd u).trans hfu.le)
    have h0v : fanDegree D v = 0 := Nat.eq_zero_of_le_zero ((fanDegree_le_physicalEffFan D hT hCore hBnd v).trans hfv.le)
    have hsub : ({u, v} : Finset (Fin D.m)) ⊆ zeroFanSites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu, h0u⟩
      · exact Finset.mem_filter.mpr ⟨hv, h0v⟩
    have h2 : 2 ≤ zeroFanCount D := by
      rw [← Finset.card_pair huv]; exact Finset.card_le_card hsub
    omega
  exact ⟨fun r _ _ => hne _ _ (S.core0_shell r.castSucc) (S.core0_shell r.succ)
      (S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)),
    fun r _ _ => hne _ _ (S.core1_shell r.castSucc) (S.core1_shell r.succ)
      (S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this))⟩

theorem list_finRange_map_sum (n : Nat) (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ r : Fin n, f r := by
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      (((List.finRange n).drop k).map f).sum =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => k ≤ r.val), f r := by
    intro k hk
    induction hrem : n - k generalizing k with
    | zero =>
      have hge : n ≤ k := by omega
      have hdrop : (List.finRange n).drop k = [] := List.drop_eq_nil_of_le (by simp [hge])
      rw [hdrop, List.map_nil, List.sum_nil]
      symm; refine Finset.sum_eq_zero fun r hr => ?_
      have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega
    | succ m ih =>
      have hlt : k < n := by omega
      let r0 : Fin n := ⟨k, hlt⟩
      have hdrop : (List.finRange n).drop k = r0 :: (List.finRange n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp [r0]
      rw [hdrop, List.map_cons, List.sum_cons, ih (k + 1) (by omega) (by omega)]
      have hfilt : Finset.univ.filter (fun r : Fin n => k ≤ r.val) =
          insert r0 (Finset.univ.filter (fun r : Fin n => k + 1 ≤ r.val)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r0]; omega
      have hnotMem : r0 ∉ Finset.univ.filter (fun r : Fin n => k + 1 ≤ r.val) := by simp [r0]
      rw [hfilt, Finset.sum_insert hnotMem]
  simpa using haux 0 (Nat.zero_le n)

theorem sectorStepsOuter_eq_sum (aj : Nat) (f : Fin aj → D2SectorStepInput) :
    sectorStepsOuter aj ((List.finRange aj).map f) 0 =
      ∑ r : Fin aj, ((if r.val < aj - 1 then (f r).gNext else 0) + (f r).kind.lDelta) := by
  have haux : ∀ (k : Nat) (hk : k ≤ aj),
      sectorStepsOuter aj (((List.finRange aj).drop k).map f) k =
        ∑ r ∈ Finset.univ.filter (fun r : Fin aj => k ≤ r.val),
          ((if r.val < aj - 1 then (f r).gNext else 0) + (f r).kind.lDelta) := by
    intro k hk
    induction hrem : aj - k generalizing k with
    | zero =>
      have hge : aj ≤ k := by omega
      have hdrop : (List.finRange aj).drop k = [] :=
        List.drop_eq_nil_of_le (by simp [hge])
      rw [hdrop, List.map_nil, sectorStepsOuter]
      symm; refine Finset.sum_eq_zero fun r hr => ?_
      have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega
    | succ m ih =>
      have hlt : k < aj := by omega
      let r0 : Fin aj := ⟨k, hlt⟩
      have hdrop : (List.finRange aj).drop k = r0 :: (List.finRange aj).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]
        simp [r0]
      rw [hdrop, List.map_cons, sectorStepsOuter, ih (k + 1) (by omega) (by omega)]
      have hfilt : Finset.univ.filter (fun r : Fin aj => k ≤ r.val) =
          insert r0 (Finset.univ.filter (fun r : Fin aj => k + 1 ≤ r.val)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r0]; omega
      have hnotMem : r0 ∉ Finset.univ.filter (fun r : Fin aj => k + 1 ≤ r.val) := by
        simp [r0]
      rw [hfilt, Finset.sum_insert hnotMem]
  have h0 := haux 0 (Nat.zero_le aj)
  simpa using h0

theorem sectorStepsHasH3_eq_true_iff (gmm aj : Nat) (f : Fin aj → D2SectorStepInput) :
    sectorStepsHasH3 gmm aj ((List.finRange aj).map f) 0 = true ↔
      ∃ r : Fin aj,
        (r.val < aj - 1 ∧ gmm ≤ (f r).gNext) ∨
        (match (f r).kind with
         | .c2 => False
         | .c4 gT => gmm ≤ gT
         | .c6 _ gA gB => gmm ≤ gA ∨ gmm ≤ gB) := by
  have haux : ∀ (k : Nat) (hk : k ≤ aj),
      sectorStepsHasH3 gmm aj (((List.finRange aj).drop k).map f) k = true ↔
        ∃ r : Fin aj, k ≤ r.val ∧
          ((r.val < aj - 1 ∧ gmm ≤ (f r).gNext) ∨
           (match (f r).kind with
            | .c2 => False
            | .c4 gT => gmm ≤ gT
            | .c6 _ gA gB => gmm ≤ gA ∨ gmm ≤ gB)) := by
    intro k hk
    induction hrem : aj - k generalizing k with
    | zero =>
      have hge : aj ≤ k := by omega
      have hdrop : (List.finRange aj).drop k = [] := List.drop_eq_nil_of_le (by simp [hge])
      rw [hdrop, List.map_nil, sectorStepsHasH3]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro r hr; have := r.isLt; omega
    | succ m ih =>
      have hlt : k < aj := by omega
      let r0 : Fin aj := ⟨k, hlt⟩
      have hdrop : (List.finRange aj).drop k = r0 :: (List.finRange aj).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp [r0]
      rw [hdrop, List.map_cons, sectorStepsHasH3, Bool.or_eq_true, Bool.or_eq_true,
        ih (k + 1) (by omega) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h0 | ⟨r, hr, hrest⟩)
        · refine ⟨r0, le_rfl, ?_⟩
          rcases h0 with h1 | h2
          · exact Or.inl h1
          · refine Or.inr ?_
            cases hkd : (f r0).kind with
            | c2 => simp [hkd] at h2
            | c4 gT => simpa [hkd] using h2
            | c6 diag gA gB => simpa [hkd] using h2
        · exact ⟨r, by omega, hrest⟩
      · rintro ⟨r, hr, hrest⟩
        by_cases hEq : r.val = k
        · have hr0 : r = r0 := Fin.ext hEq
          subst hr0
          refine Or.inl ?_
          rcases hrest with h1 | h2
          · exact Or.inl h1
          · refine Or.inr ?_
            cases hkd : (f r0).kind with
            | c2 => simp [hkd] at h2
            | c4 gT => simpa [hkd] using h2
            | c6 diag gA gB => simpa [hkd] using h2
        · exact Or.inr ⟨r, by omega, hrest⟩
  have h0 := haux 0 (Nat.zero_le aj)
  simpa using h0

theorem sum_effFan_internalCore0_add_pockets0
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    (∑ s ∈ S.internalCore0, physicalEffFan D hT hCore hBnd s) +
      (∑ s ∈ L.pockets0, physicalEffFan D hT hCore hBnd s) = L.L0 := by
  intro L
  have hdisj : Disjoint S.internalCore0 L.pockets0 :=
    Finset.disjoint_left.mpr fun s hs0 hp0 =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs0))
        (by rw [← L.pockets_union]; exact Finset.mem_union_left _ hp0)
  rw [← Finset.sum_union hdisj]
  unfold PhysicalD2SectorLayout.L0
  rw [← Finset.sum_union hdisj]
  cases e1Flag with
  | false =>
    have hcr : L.cutRegion = none := rfl
    simp [physicalEffFan, hcr]
  | true =>
    let P := extractCentralPatchData D hT hCore
    let cd := extractSingleEarCutData D hT hCore P hBnd
    change (∑ s ∈ S.internalCore0 ∪ L.pockets0,
        (fanDegree D s + if s = cd.sCut then 1 else 0)) =
      (∑ s ∈ S.internalCore0 ∪ L.pockets0, fanDegree D s) +
      if some (classifyCutRegion S L.pockets0 cd.sCut) = some .sec0 then 1 else 0
    rw [Finset.sum_add_distrib]
    congr 1
    have hnotP : ∀ s ∈ S.internalCore0 ∪ L.pockets0, s ≠ bridge.pX ∧ s ≠ bridge.pY := by
      intro s hs
      rcases Finset.mem_union.mp hs with h | h
      · exact ⟨fun hX => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp) (hX ▸ h),
          fun hY => Finset.disjoint_left.mp S.ports_disjoint_internalCore0 (by simp) (hY ▸ h)⟩
      · exact ⟨fun hX => Finset.disjoint_left.mp S.shellSites_eq_union.2
            (show bridge.pX ∈ deepShellSites D by rw [S.deepShellSites_eq_union]; simp)
            (by rw [← L.pockets_union]; exact Finset.mem_union_left _ (hX ▸ h)),
          fun hY => Finset.disjoint_left.mp S.shellSites_eq_union.2
            (show bridge.pY ∈ deepShellSites D by rw [S.deepShellSites_eq_union]; simp)
            (by rw [← L.pockets_union]; exact Finset.mem_union_left _ (hY ▸ h))⟩
    by_cases hmem : cd.sCut ∈ S.internalCore0 ∪ L.pockets0
    · have hnp := hnotP cd.sCut hmem
      have hsec0 : classifyCutRegion S L.pockets0 cd.sCut = .sec0 := by
        unfold classifyCutRegion; simp [hnp.1, hnp.2, hmem]
      simp [Finset.sum_ite_eq', hmem, hsec0]
    · have hnot0 : classifyCutRegion S L.pockets0 cd.sCut ≠ .sec0 := by
        unfold classifyCutRegion
        split_ifs <;> simp_all
      simp [Finset.sum_ite_eq', hmem, hnot0]

theorem sum_effFan_internalCore1_add_pockets1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    (∑ s ∈ S.internalCore1, physicalEffFan D hT hCore hBnd s) +
      (∑ s ∈ L.pockets1, physicalEffFan D hT hCore hBnd s) = L.L1 := by
  intro L
  have hdisj : Disjoint S.internalCore1 L.pockets1 :=
    Finset.disjoint_left.mpr fun s hs1 hp1 =>
      Finset.disjoint_left.mp S.shellSites_eq_union.2
        (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hs1)
        (by rw [← L.pockets_union]; exact Finset.mem_union_right _ hp1)
  rw [← Finset.sum_union hdisj]
  unfold PhysicalD2SectorLayout.L1
  rw [← Finset.sum_union hdisj]
  cases e1Flag with
  | false =>
    have hcr : L.cutRegion = none := rfl
    simp [physicalEffFan, hcr]
  | true =>
    let P := extractCentralPatchData D hT hCore
    let cd := extractSingleEarCutData D hT hCore P hBnd
    change (∑ s ∈ S.internalCore1 ∪ L.pockets1,
        (fanDegree D s + if s = cd.sCut then 1 else 0)) =
      (∑ s ∈ S.internalCore1 ∪ L.pockets1, fanDegree D s) +
      if some (classifyCutRegion S L.pockets0 cd.sCut) = some .sec1 then 1 else 0
    rw [Finset.sum_add_distrib]
    congr 1
    have hdisj01 : Disjoint (S.internalCore0 ∪ L.pockets0) (S.internalCore1 ∪ L.pockets1) := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨S.internalCore0_disjoint_internalCore1, Finset.disjoint_left.mpr fun s hs0 hp1 =>
          Finset.disjoint_left.mp S.shellSites_eq_union.2
            (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs0))
            (by rw [← L.pockets_union]; exact Finset.mem_union_right _ hp1)⟩,
        Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr fun s hp0 hs1 =>
          Finset.disjoint_left.mp S.shellSites_eq_union.2
            (by rw [S.deepShellSites_eq_union]; exact Finset.mem_union_right _ hs1)
            (by rw [← L.pockets_union]; exact Finset.mem_union_left _ hp0),
         L.pockets_disj⟩⟩
    have hnotP : ∀ s ∈ S.internalCore1 ∪ L.pockets1, s ≠ bridge.pX ∧ s ≠ bridge.pY := by
      intro s hs
      rcases Finset.mem_union.mp hs with h | h
      · exact ⟨fun hX => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp) (hX ▸ h),
          fun hY => Finset.disjoint_left.mp S.ports_disjoint_internalCore1 (by simp) (hY ▸ h)⟩
      · exact ⟨fun hX => Finset.disjoint_left.mp S.shellSites_eq_union.2
            (show bridge.pX ∈ deepShellSites D by rw [S.deepShellSites_eq_union]; simp)
            (by rw [← L.pockets_union]; exact Finset.mem_union_right _ (hX ▸ h)),
          fun hY => Finset.disjoint_left.mp S.shellSites_eq_union.2
            (show bridge.pY ∈ deepShellSites D by rw [S.deepShellSites_eq_union]; simp)
            (by rw [← L.pockets_union]; exact Finset.mem_union_right _ (hY ▸ h))⟩
    by_cases hmem : cd.sCut ∈ S.internalCore1 ∪ L.pockets1
    · have hnp := hnotP cd.sCut hmem
      have hnot0 : cd.sCut ∉ S.internalCore0 ∪ L.pockets0 := Finset.disjoint_right.mp hdisj01 hmem
      have hsec1 : classifyCutRegion S L.pockets0 cd.sCut = .sec1 := by
        unfold classifyCutRegion; simp [hnp.1, hnp.2, hnot0]
      simp [Finset.sum_ite_eq', hmem, hsec1]
    · have hshell : cd.sCut ∈ ShellSites D := cd.sCut_shell
      rw [S.shellSites_eq_union.1, ← L.pockets_union] at hshell
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hshell
      have hnot1 : classifyCutRegion S L.pockets0 cd.sCut ≠ .sec1 := by
        unfold classifyCutRegion
        rcases hshell with (((hX | hY) | hIC0) | hIC1) | (hP0 | hP1)
        · split_ifs; simp_all
        · split_ifs <;> simp_all
        · split_ifs <;> simp_all
        · exact (hmem (Finset.mem_union_left _ hIC1)).elim
        · split_ifs <;> simp_all
        · exact (hmem (Finset.mem_union_right _ hP1)).elim
      simp [Finset.sum_ite_eq', hmem, hnot1]

/-- **Unconditional `D2GeneratedTransitionsContain` Constructor from `K302VerifiedBundle`**
directly on raw `D`: extracts `(physSteps0, physSteps1, cutChoice)` from
`TwoDeep.AutomatonSpec` and discharges EVERY hypothesis of
`Bridges.SectorDPOnline.k302_generatedTransitionsContain`. -/
def k302_phys_generatedTransitionsContain
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {cert : K302FullCert} (vb : K302VerifiedBundle cert)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B)
    (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (hBktEq : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).bucket =
      (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket)
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMaxSite : 3 ≤ cert.hd.gmm →
      ∃ s ∈ ShellSites D, cert.hd.gmm ≤ physicalEffFan D hT hCore hBnd s)
    (hNoC200 : cert.hd.fc200 = true → NoAdjZeroCoreEdge D hT S hCore hBnd) :
    D2GeneratedTransitionsContain vb.unifiedCert
      (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP)
      (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd) := by
  let trace := extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd
  let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
  let steps0 := physSteps0 D hT S hCore hPockets hBnd
  let steps1 := physSteps1 D hT S hCore hPockets hBnd
  have hpart := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have hETot : (pureShellSites D).card = cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1 := by
    have hsh := S.shellCount_eq_core_add_pure
    have hregSum := hReg.2.2.2
    omega
  have hEars0 : sectorStepsEars steps0 = L.pockets0.card := by
    unfold sectorStepsEars steps0 physSteps0
    rw [List.map_map, list_finRange_map_sum]
    simp only [Function.comp_apply]
    have hcongr : (∑ r : Fin S.a0, (toSectorChoiceKind (physCh0 D hT S hCore hPockets hBnd r)).earDelta) =
        ∑ r : Fin S.a0, (extractStepGeo0 S hCore hPockets r).pocketSites.card := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [toSectorChoiceKind_earDelta, physCh0, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_earDelta]
    rw [hcongr, ← Finset.card_biUnion hpart.1]; rfl
  have hEars1 : sectorStepsEars steps1 = L.pockets1.card := by
    unfold sectorStepsEars steps1 physSteps1
    rw [List.map_map, list_finRange_map_sum]
    simp only [Function.comp_apply]
    have hcongr : (∑ r : Fin S.a1, (toSectorChoiceKind (physCh1 D hT S hCore hPockets hBnd r)).earDelta) =
        ∑ r : Fin S.a1, (extractStepGeo1 S hCore hPockets r).pocketSites.card := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [toSectorChoiceKind_earDelta, physCh1, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_earDelta]
    rw [hcongr, ← Finset.card_biUnion hpart.2.1]; rfl
  have hEarsSum : sectorStepsEars steps0 + sectorStepsEars steps1 =
      cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1 := by
    rw [hEars0, hEars1, ← Finset.card_union_of_disjoint L.pockets_disj, L.pockets_union, hETot]
  have hOut0 : sectorStepsOuter S.a0 steps0 0 = L.L0 := by
    unfold steps0 physSteps0
    rw [sectorStepsOuter_eq_sum, Finset.sum_add_distrib]
    have h1 : (∑ r : Fin S.a0, if r.val < S.a0 - 1 then physGNxt0 D hT S hCore hBnd r else 0) =
        ∑ s ∈ S.internalCore0, physicalEffFan D hT hCore hBnd s := by
      have hset : S.internalCore0 =
          (Finset.univ.filter fun r : Fin S.a0 => r.val < S.a0 - 1).image (fun r => S.core0 r.succ) := by
        ext x
        simp only [TwoDeepSectorData.internalCore0, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, by congr 1; apply Fin.ext; simp; omega⟩
        · rintro ⟨r, hr, rfl⟩; exact ⟨r.succ, ⟨Nat.zero_lt_succ _, by change r.val + 1 < S.a0; omega⟩, rfl⟩
      rw [hset, Finset.sum_image (fun a _ b _ h => Fin.succ_inj.mp (S.core0_inj h)), Finset.sum_filter]
      rfl
    have h2 : (∑ r : Fin S.a0, (toSectorChoiceKind (physCh0 D hT S hCore hPockets hBnd r)).lDelta) =
        ∑ s ∈ L.pockets0, physicalEffFan D hT hCore hBnd s := by
      have hc : (∑ r : Fin S.a0, (toSectorChoiceKind (physCh0 D hT S hCore hPockets hBnd r)).lDelta) =
          ∑ r : Fin S.a0, ∑ w ∈ (extractStepGeo0 S hCore hPockets r).pocketSites,
            physicalEffFan D hT hCore hBnd w := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [toSectorChoiceKind_lDelta, physCh0, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_tipFanSum]
      rw [hc, ← Finset.sum_biUnion hpart.1]; rfl
    rw [h1, h2]
    exact sum_effFan_internalCore0_add_pockets0 D hT hReg S hCore hPockets hBnd
  have hOut1 : sectorStepsOuter S.a1 steps1 0 = L.L1 := by
    unfold steps1 physSteps1
    rw [sectorStepsOuter_eq_sum, Finset.sum_add_distrib]
    have h1 : (∑ r : Fin S.a1, if r.val < S.a1 - 1 then physGNxt1 D hT S hCore hBnd r else 0) =
        ∑ s ∈ S.internalCore1, physicalEffFan D hT hCore hBnd s := by
      have hset : S.internalCore1 =
          (Finset.univ.filter fun r : Fin S.a1 => r.val < S.a1 - 1).image (fun r => S.core1 r.succ) := by
        ext x
        simp only [TwoDeepSectorData.internalCore1, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, by congr 1; apply Fin.ext; simp; omega⟩
        · rintro ⟨r, hr, rfl⟩; exact ⟨r.succ, ⟨Nat.zero_lt_succ _, by change r.val + 1 < S.a1; omega⟩, rfl⟩
      rw [hset, Finset.sum_image (fun a _ b _ h => Fin.succ_inj.mp (S.core1_inj h)), Finset.sum_filter]
      rfl
    have h2 : (∑ r : Fin S.a1, (toSectorChoiceKind (physCh1 D hT S hCore hPockets hBnd r)).lDelta) =
        ∑ s ∈ L.pockets1, physicalEffFan D hT hCore hBnd s := by
      have hc : (∑ r : Fin S.a1, (toSectorChoiceKind (physCh1 D hT S hCore hPockets hBnd r)).lDelta) =
          ∑ r : Fin S.a1, ∑ w ∈ (extractStepGeo1 S hCore hPockets r).pocketSites,
            physicalEffFan D hT hCore hBnd w := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [toSectorChoiceKind_lDelta, physCh1, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_tipFanSum]
      rw [hc, ← Finset.sum_biUnion hpart.2.1]; rfl
    rw [h1, h2]
    exact sum_effFan_internalCore1_add_pockets1 D hT hReg S hCore hPockets hBnd
  have hEffX : physicalEffFan D hT hCore hBnd bridge.pX = L.gXEff := by
    unfold PhysicalD2SectorLayout.gXEff physicalEffFan
    cases e1Flag with
    | false =>
      have hcr : L.cutRegion = none := rfl
      change fanDegree D bridge.pX = fanDegree D bridge.pX + if L.cutRegion = some .portX then 1 else 0
      rw [hcr]; simp
    | true =>
      let P := extractCentralPatchData D hT hCore
      let cd := extractSingleEarCutData D hT hCore P hBnd
      change fanDegree D bridge.pX + (if bridge.pX = cd.sCut then 1 else 0) =
        fanDegree D bridge.pX + if some (classifyCutRegion S L.pockets0 cd.sCut) = some .portX then 1 else 0
      congr 1; unfold classifyCutRegion
      by_cases h : cd.sCut = bridge.pX
      · simp [h]
      · have hne : bridge.pX ≠ cd.sCut := Ne.symm h
        simp [h, hne]; split_ifs <;> simp
  have hEffY : physicalEffFan D hT hCore hBnd bridge.pY = L.gYEff := by
    unfold PhysicalD2SectorLayout.gYEff physicalEffFan
    cases e1Flag with
    | false =>
      have hcr : L.cutRegion = none := rfl
      change fanDegree D bridge.pY = fanDegree D bridge.pY + if L.cutRegion = some .portY then 1 else 0
      rw [hcr]; simp
    | true =>
      let P := extractCentralPatchData D hT hCore
      let cd := extractSingleEarCutData D hT hCore P hBnd
      change fanDegree D bridge.pY + (if bridge.pY = cd.sCut then 1 else 0) =
        fanDegree D bridge.pY + if some (classifyCutRegion S L.pockets0 cd.sCut) = some .portY then 1 else 0
      congr 1; unfold classifyCutRegion
      by_cases hY : cd.sCut = bridge.pY
      · simp [hY, bridge.pX_ne_pY.symm]
      · have hne : bridge.pY ≠ cd.sCut := Ne.symm hY
        simp [hY, hne]; split_ifs <;> simp
  have hKindRim : ∀ {u v : Fin D.m} {fDss : D.Face} (g : D2StepGeometry D u v fDss)
      (rim : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.D2StepRimData D (extractCentralPatchData D hT hCore) u v fDss g),
      match toSectorChoiceKind (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice rim (physicalEffFan D hT hCore hBnd)) with
      | .c2 => True
      | .c4 gT => cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt
      | .c6 _ gA gB => cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt := by
    intro u v fDss g rim
    unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice
    cases hk : g.kind with
    | c2 => trivial
    | c4 =>
      have h4 := g.c4_spec hk; have hr4 := rim.c4_rim hk
      have hAl4 : cert.hd.ac4 = true := by
        cases h : cert.hd.ac4 with
        | true => rfl
        | false =>
          exfalso; have h0 := hC4 h
          exact (Finset.card_pos.mpr ⟨g.oppApex, h4.1⟩).ne' h0
      exact ⟨hAl4, hr4.1 ▸ singlePocket_effFan_ge_one D hT S hCore hBnd h4.1,
        hgMaxTip rim.tipA (hr4.1 ▸ (Finset.mem_filter.mp h4.1).1)⟩
    | c6 diag =>
      obtain ⟨w', _, _, _, hDbl, _⟩ := g.c6_spec diag hk; have hr6 := rim.c6_rim diag hk
      have hAl6 : cert.hd.ac6 = true := by
        cases h : cert.hd.ac6 with
        | true => rfl
        | false =>
          exfalso; have h0 := hC6 h
          exact (Finset.card_pos.mpr ⟨{g.oppApex, w'}, hDbl⟩).ne' h0
      exact ⟨hAl6, hgMaxTip rim.tipA hr6.1, hgMaxTip rim.tipB hr6.2.1⟩
  have hv0 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1)
      S.a0 trace.layout.L0
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 11 else 1,
        trace.layout.gXEff, 0, 0, 0⟩
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 12 else 1,
        trace.layout.gYEff, 0, 0, 0⟩ steps0 := by
    refine ⟨by simp [steps0, physSteps0], S.a0_ge_two, ?_, ?_, by omega, hOut0⟩
    · intro t ht _
      simp only [steps0, physSteps0, List.getElem_map, List.getElem_finRange]
      exact hgMaxCore (S.core0 (⟨t, ht⟩ : Fin S.a0).succ)
        (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩)
    · intro t ht
      dsimp only
      have hget : steps0[t]'(by simp [steps0, physSteps0]; exact ht) =
          ⟨physGNxt0 D hT S hCore hBnd ⟨t, ht⟩,
           toSectorChoiceKind (physCh0 D hT S hCore hPockets hBnd ⟨t, ht⟩)⟩ := by
        simp [steps0, physSteps0]
      rw [hget]
      have hkr := hKindRim (extractStepGeo0 S hCore hPockets ⟨t, ht⟩)
        (extractStepRimData0 D hT S hCore hPockets hBnd ⟨t, ht⟩)
      cases hk : toSectorChoiceKind (physCh0 D hT S hCore hPockets hBnd ⟨t, ht⟩) with
      | c4 gT => rw [physCh0] at hk; rw [hk] at hkr; exact hkr
      | c6 diag gA gB => rw [physCh0] at hk; rw [hk] at hkr; exact hkr
      | c2 =>
        rintro ⟨hfc, hpx, hnx, hpg, hng⟩
        have ht0 : 0 < t := by
          by_contra h0; have htEq : t = 0 := by omega
          subst htEq; simp only [↓reduceIte] at hpx
          split_ifs at hpx
        have htL : t + 1 < S.a0 := by
          by_contra hge
          have hnot : ¬ (t < S.a0 - 1) := by omega
          simp only [hnot, ↓reduceIte] at hnx
          split_ifs at hnx
        have hlt1 : t < S.a0 - 1 := by omega
        have hne0 : t ≠ 0 := by omega
        simp only [hne0, hlt1, ↓reduceIte] at hpg hng
        have hgetP : (steps0[t - 1]'(by simp [steps0, physSteps0]; omega)).gNext =
            physicalEffFan D hT hCore hBnd (S.core0 (⟨t, ht⟩ : Fin S.a0).castSucc) := by
          simp only [steps0, physSteps0, List.getElem_map, List.getElem_finRange, physGNxt0]
          congr 2; apply Fin.ext; simp; omega
        rw [hgetP] at hpg
        exact (hNoC200 hfc).1 ⟨t, ht⟩ ht0 htL ⟨hpg, hng⟩
  have hv1 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1)
      S.a1 trace.layout.L1
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 12 else 1,
        trace.layout.gYEff, 0, 0, 0⟩
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 11 else 1,
        trace.layout.gXEff, 0, 0, 0⟩ steps1 := by
    refine ⟨by simp [steps1, physSteps1], S.a1_ge_two, ?_, ?_, by omega, hOut1⟩
    · intro t ht _
      simp only [steps1, physSteps1, List.getElem_map, List.getElem_finRange]
      exact hgMaxCore (S.core1 (⟨t, ht⟩ : Fin S.a1).succ)
        (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
    · intro t ht
      dsimp only
      have hget : steps1[t]'(by simp [steps1, physSteps1]; exact ht) =
          ⟨physGNxt1 D hT S hCore hBnd ⟨t, ht⟩,
           toSectorChoiceKind (physCh1 D hT S hCore hPockets hBnd ⟨t, ht⟩)⟩ := by
        simp [steps1, physSteps1]
      rw [hget]
      have hkr := hKindRim (extractStepGeo1 S hCore hPockets ⟨t, ht⟩)
        (extractStepRimData1 D hT S hCore hPockets hBnd ⟨t, ht⟩)
      cases hk : toSectorChoiceKind (physCh1 D hT S hCore hPockets hBnd ⟨t, ht⟩) with
      | c4 gT => rw [physCh1] at hk; rw [hk] at hkr; exact hkr
      | c6 diag gA gB => rw [physCh1] at hk; rw [hk] at hkr; exact hkr
      | c2 =>
        rintro ⟨hfc, hpx, hnx, hpg, hng⟩
        have ht0 : 0 < t := by
          by_contra h0; have htEq : t = 0 := by omega
          subst htEq; simp only [↓reduceIte] at hpx
          split_ifs at hpx
        have htL : t + 1 < S.a1 := by
          by_contra hge
          have hnot : ¬ (t < S.a1 - 1) := by omega
          simp only [hnot, ↓reduceIte] at hnx
          split_ifs at hnx
        have hlt1 : t < S.a1 - 1 := by omega
        have hne0 : t ≠ 0 := by omega
        simp only [hne0, hlt1, ↓reduceIte] at hpg hng
        have hgetP : (steps1[t - 1]'(by simp [steps1, physSteps1]; omega)).gNext =
            physicalEffFan D hT hCore hBnd (S.core1 (⟨t, ht⟩ : Fin S.a1).castSucc) := by
          simp only [steps1, physSteps1, List.getElem_map, List.getElem_finRange, physGNxt1]
          congr 2; apply Fin.ext; simp; omega
        rw [hgetP] at hpg
        exact (hNoC200 hfc).2 ⟨t, ht⟩ ht0 htL ⟨hpg, hng⟩
  have hH3Ok : 3 ≤ cert.hd.gmm →
      (trace.layout.gXEff ≥ cert.hd.gmm || trace.layout.gYEff ≥ cert.hd.gmm) = true ∨
      sectorStepsHasH3 cert.hd.gmm S.a0 steps0 0 = true ∨
      sectorStepsHasH3 cert.hd.gmm S.a1 steps1 0 = true := by
    intro hg3
    obtain ⟨s, hsSh, hsGe⟩ := hMinMaxSite hg3
    rw [S.shellSites_eq_union.1, ← L.pockets_union] at hsSh
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsSh
    rcases hsSh with (((rfl | rfl) | hIC0) | hIC1) | (hP0 | hP1)
    · left; rw [hEffX] at hsGe
      exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hsGe))
    · left; rw [hEffY] at hsGe
      exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hsGe))
    · right; left
      unfold steps0 physSteps0
      rw [sectorStepsHasH3_eq_true_iff]
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hIC0
      obtain ⟨hi0, hiLt⟩ := (Finset.mem_filter.mp hiF).2
      let r : Fin S.a0 := ⟨i.val - 1, by omega⟩
      have hsr : S.core0 r.succ = S.core0 i := by congr 1; apply Fin.ext; simp [r]; omega
      exact ⟨r, Or.inl ⟨by dsimp [r]; omega, by dsimp [physGNxt0]; rwa [hsr]⟩⟩
    · right; right
      unfold steps1 physSteps1
      rw [sectorStepsHasH3_eq_true_iff]
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hIC1
      obtain ⟨hi0, hiLt⟩ := (Finset.mem_filter.mp hiF).2
      let r : Fin S.a1 := ⟨i.val - 1, by omega⟩
      have hsr : S.core1 r.succ = S.core1 i := by congr 1; apply Fin.ext; simp [r]; omega
      exact ⟨r, Or.inl ⟨by dsimp [r]; omega, by dsimp [physGNxt1]; rwa [hsr]⟩⟩
    · right; left
      unfold steps0 physSteps0
      rw [sectorStepsHasH3_eq_true_iff]
      change s ∈ Finset.univ.biUnion (fun r : Fin S.a0 => (extractStepGeo0 S hCore hPockets r).pocketSites) at hP0
      obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP0
      refine ⟨r, Or.inr ?_⟩
      let g := extractStepGeo0 S hCore hPockets r
      let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
      change match toSectorChoiceKind (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice rim (physicalEffFan D hT hCore hBnd)) with
        | .c2 => False | .c4 gT => cert.hd.gmm ≤ gT | .c6 _ gA gB => cert.hd.gmm ≤ gA ∨ cert.hd.gmm ≤ gB
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice
      cases hk : g.kind with
      | c2 => rw [(g.c2_spec hk).2.1] at hsr; cases hsr
      | c4 =>
        have h4 := g.c4_spec hk; have hr4 := rim.c4_rim hk
        rw [h4.2.1, Finset.mem_singleton] at hsr
        simpa [toSectorChoiceKind, hr4.1, hsr] using hsGe
      | c6 diag =>
        have hr6 := rim.c6_rim diag hk
        rw [hr6.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hsr
        rcases hsr with rfl | rfl
        · exact Or.inl hsGe
        · exact Or.inr hsGe
    · right; right
      unfold steps1 physSteps1
      rw [sectorStepsHasH3_eq_true_iff]
      change s ∈ Finset.univ.biUnion (fun r : Fin S.a1 => (extractStepGeo1 S hCore hPockets r).pocketSites) at hP1
      obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP1
      refine ⟨r, Or.inr ?_⟩
      let g := extractStepGeo1 S hCore hPockets r
      let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
      change match toSectorChoiceKind (DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice rim (physicalEffFan D hT hCore hBnd)) with
        | .c2 => False | .c4 gT => cert.hd.gmm ≤ gT | .c6 _ gA gB => cert.hd.gmm ≤ gA ∨ cert.hd.gmm ≤ gB
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice
      cases hk : g.kind with
      | c2 => rw [(g.c2_spec hk).2.1] at hsr; cases hsr
      | c4 =>
        have h4 := g.c4_spec hk; have hr4 := rim.c4_rim hk
        rw [h4.2.1, Finset.mem_singleton] at hsr
        simpa [toSectorChoiceKind, hr4.1, hsr] using hsGe
      | c6 diag =>
        have hr6 := rim.c6_rim diag hk
        rw [hr6.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hsr
        rcases hsr with rfl | rfl
        · exact Or.inl hsGe
        · exact Or.inr hsGe
  have hCutEx : ∃ cutChoice : D2CutChoice,
      match e1Flag, cutChoice with
      | false, .none => True
      | true, .sec0 idx ci =>
          ∃ hidx : idx < S.a0,
            ci < (steps0[idx]'(by rw [hv0.len_eq]; exact hidx)).kind.lDelta +
              (if 0 < idx then (steps0[idx - 1]'(by have := hv0.len_eq; omega)).gNext else 0)
      | true, .sec1 idx ci =>
          ∃ hidx : idx < S.a1,
            ci < (steps1[idx]'(by rw [hv1.len_eq]; exact hidx)).kind.lDelta +
              (if 0 < idx then (steps1[idx - 1]'(by have := hv1.len_eq; omega)).gNext else 0)
      | true, .portX ci => ci < trace.layout.gXEff
      | true, .portY ci => ci < trace.layout.gYEff
      | _, _ => False := by
    cases e1Flag with
    | false => exact ⟨.none, trivial⟩
    | true =>
      let P := extractCentralPatchData D hT hCore
      let cd := extractSingleEarCutData D hT hCore P hBnd
      let aCut := physSingleEarCutPos D hT hCore hBnd
      have hsSh : cd.sCut ∈ ShellSites D := cd.sCut_shell
      rw [S.shellSites_eq_union.1, ← L.pockets_union] at hsSh
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsSh
      rcases hsSh with (((hX | hY) | hIC0) | hIC1) | (hP0 | hP1)
      · exact ⟨.portX aCut.val, by change aCut.val < L.gXEff; rw [← hEffX, ← hX]; exact aCut.isLt⟩
      · exact ⟨.portY aCut.val, by change aCut.val < L.gYEff; rw [← hEffY, ← hY]; exact aCut.isLt⟩
      · obtain ⟨i, hiF, hiEq⟩ := Finset.mem_image.mp hIC0
        obtain ⟨hi0, hiLt⟩ := (Finset.mem_filter.mp hiF).2
        let idx := i.val
        have hidx : idx < S.a0 := hiLt
        refine ⟨.sec0 idx ((steps0[idx]'(by rw [hv0.len_eq]; exact hidx)).kind.lDelta + aCut.val),
          hidx, ?_⟩
        have hpos : 0 < idx := by dsimp [idx]; omega
        simp only [hpos, ↓reduceIte]
        have hprev : (steps0[idx - 1]'(by have := hv0.len_eq; omega)).gNext =
            physicalEffFan D hT hCore hBnd cd.sCut := by
          simp only [steps0, physSteps0, List.getElem_map, List.getElem_finRange, physGNxt0]
          rw [← hiEq]; congr 2; apply Fin.ext; simp [idx]; omega
        rw [hprev]; exact Nat.add_lt_add_left aCut.isLt _
      · obtain ⟨i, hiF, hiEq⟩ := Finset.mem_image.mp hIC1
        obtain ⟨hi0, hiLt⟩ := (Finset.mem_filter.mp hiF).2
        let idx := i.val
        have hidx : idx < S.a1 := hiLt
        refine ⟨.sec1 idx ((steps1[idx]'(by rw [hv1.len_eq]; exact hidx)).kind.lDelta + aCut.val),
          hidx, ?_⟩
        have hpos : 0 < idx := by dsimp [idx]; omega
        simp only [hpos, ↓reduceIte]
        have hprev : (steps1[idx - 1]'(by have := hv1.len_eq; omega)).gNext =
            physicalEffFan D hT hCore hBnd cd.sCut := by
          simp only [steps1, physSteps1, List.getElem_map, List.getElem_finRange, physGNxt1]
          rw [← hiEq]; congr 2; apply Fin.ext; simp [idx]; omega
        rw [hprev]; exact Nat.add_lt_add_left aCut.isLt _
      · change cd.sCut ∈ Finset.univ.biUnion (fun r : Fin S.a0 => (extractStepGeo0 S hCore hPockets r).pocketSites) at hP0
        obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP0
        refine ⟨.sec0 r.val aCut.val, r.isLt, ?_⟩
        have hlD : (steps0[r.val]'(by rw [hv0.len_eq]; exact r.isLt)).kind.lDelta =
            ∑ w ∈ (extractStepGeo0 S hCore hPockets r).pocketSites, physicalEffFan D hT hCore hBnd w := by
          simp only [steps0, physSteps0, List.getElem_map, List.getElem_finRange]
          rw [toSectorChoiceKind_lDelta, physCh0, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_tipFanSum]
          rfl
        have hle := Finset.single_le_sum (f := physicalEffFan D hT hCore hBnd)
          (fun _ _ => Nat.zero_le _) hsr
        have hlt : aCut.val < (steps0[r.val]'(by rw [hv0.len_eq]; exact r.isLt)).kind.lDelta := by
          rw [hlD]; exact Nat.lt_of_lt_of_le aCut.isLt hle
        omega
      · change cd.sCut ∈ Finset.univ.biUnion (fun r : Fin S.a1 => (extractStepGeo1 S hCore hPockets r).pocketSites) at hP1
        obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hP1
        refine ⟨.sec1 r.val aCut.val, r.isLt, ?_⟩
        have hlD : (steps1[r.val]'(by rw [hv1.len_eq]; exact r.isLt)).kind.lDelta =
            ∑ w ∈ (extractStepGeo1 S hCore hPockets r).pocketSites, physicalEffFan D hT hCore hBnd w := by
          simp only [steps1, physSteps1, List.getElem_map, List.getElem_finRange]
          rw [toSectorChoiceKind_lDelta, physCh1, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_tipFanSum]
          rfl
        have hle := Finset.single_le_sum (f := physicalEffFan D hT hCore hBnd)
          (fun _ _ => Nat.zero_le _) hsr
        have hlt : aCut.val < (steps1[r.val]'(by rw [hv1.len_eq]; exact r.isLt)).kind.lDelta := by
          rw [hlD]; exact Nat.lt_of_lt_of_le aCut.isLt hle
        omega
  exact k302_generatedTransitionsContain vb trace hbi hBktEq hE1 hETot steps0 steps1 hv0 hv1
    (fun r => by
      simp only [steps0, physSteps0, List.getElem_map, List.getElem_finRange]
      rw [toSectorChoiceKind_toBlockKind, physCh0, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_toBlockKind]; rfl)
    (fun r => by
      simp only [steps1, physSteps1, List.getElem_map, List.getElem_finRange]
      rw [toSectorChoiceKind_toBlockKind, physCh1, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_toBlockKind]; rfl)
    hEarsSum hH3Ok hCutEx.choose hCutEx.choose_spec

/-- Structured physical alignment witness feeding
`Bridges.SectorDPOnline.k302_oracleMatchesPhysical_of_alignment` (handles BOTH
`gam = 0` and `gam > 0` via `D2CertifiedK2Oracle302`). -/
structure K302PhysicalOracleAlignment
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {e1Flag : Bool}
    {cert : K302FullCert} (vb : K302VerifiedBundle cert)
    (bktDP : D2BucketDP) (trace : D2PhysicalSectorTrace D bridge S e1Flag)
    (auto : D2GeneratedTransitionsContain vb.unifiedCert bktDP trace) where
  W : GlobalDualWeights D
  hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0
  survFaces : Finset D.Face
  faceIdxOf : D.Face → Nat
  hFaceAlign : ∀ f ∈ survFaces, FaceVertexAlignment D W f (vb.oracle.faceSpec (faceIdxOf f))
  ordBnds : Finset (Fin D.B)
  bndOrdIdxOf : Fin D.B → Nat
  hOrdAlign : ∀ k ∈ ordBnds,
    BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (vb.oracle.bndOrdSpec (bndOrdIdxOf k))
  optCut : Option (D2PhysicalEarCut302 D W vb.unifiedCert vb.oracle)
  delaunaySlack : ℝ
  eq78Slack : ℝ
  hDel : 0 ≤ delaunaySlack
  hEq78 : 0 ≤ eq78Slack
  hPart :
    let oc := d2_k2Oracle302_of_cover D hT W vb.oracle survFaces faceIdxOf hFaceAlign
      ordBnds bndOrdIdxOf hOrdAlign optCut
    let sec0Steps := attachCutAt auto.sec0Path (D2CutPlacement.optSec0 auto.cutLoc)
    let sec1Steps := attachCutAt auto.sec1Path (D2CutPlacement.optSec1 auto.cutLoc)
    let fanXCut := D2CutPlacement.optPortX auto.cutLoc
    let fanYCut := D2CutPlacement.optPortY auto.cutLoc
    let fanX := bktDP.fansX.getD auto.jn.fanXIdx ⟨#[], #[], #[], #[]⟩
    let fanY := bktDP.fansY.getD auto.jn.fanYIdx ⟨#[], #[], #[], #[]⟩
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
      delaunaySlack + eq78Slack ≤
    (bktDP.baseFaceIdxs.toList.map oc.faceVal).sum +
      (if bktDP.basePiAngleNum == 0 then 0
       else ((bktDP.basePiAngleNum : ℝ) / (vb.unifiedCert.den : ℝ)) * Real.pi) +
      (bktDP.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) +
      (sec0Steps.map fun s => evalD2StepReal vb.unifiedCert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
      (sec1Steps.map fun s => evalD2StepReal vb.unifiedCert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
      evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanX fanXCut +
      evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanY fanYCut

/-- Convert `K302PhysicalOracleAlignment` directly into `D2OracleMatchesPhysical`. -/
def K302PhysicalOracleAlignment.toOracleMatches
    {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {e1Flag : Bool}
    {cert : K302FullCert} {vb : K302VerifiedBundle cert}
    {bktDP : D2BucketDP} {trace : D2PhysicalSectorTrace D bridge S e1Flag}
    {auto : D2GeneratedTransitionsContain vb.unifiedCert bktDP trace}
    (al : K302PhysicalOracleAlignment D hT vb bktDP trace auto) :
    D2OracleMatchesPhysical D vb.unifiedCert bktDP trace auto :=
  k302_oracleMatchesPhysical_of_alignment D hT vb trace auto al.W al.hpsi
    al.survFaces al.faceIdxOf al.hFaceAlign al.ordBnds al.bndOrdIdxOf al.hOrdAlign
    al.optCut al.delaunaySlack al.eq78Slack al.hDel al.hEq78 al.hPart

/-- Unified oracle-closure contract for a verified `k302` bundle `vb: K302VerifiedBundle cert`:
supports BOTH:
1. `.ofComplete`: pure `D`-independent `TwoDeep.AutomatonSpec.{D2BundleGeneratorComplete, D2OracleMatchesGenerator}`
   (auto-discharging all physical transitions, dual weights, Delaunay & Eq. (7)-(8) cuts!), AND
2. `.ofAlignment`: direct `K302PhysicalOracleAlignment` on `vb.oracle: D2CertifiedK2Oracle302`
   (handling arbitrary `constM ≠ 0` radial-floor shifts while automatically discharging
   `D2GeneratedTransitionsContain` via `k302_phys_generatedTransitionsContain`!). -/
inductive K302BundleOracleClosure
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (cert : K302FullCert) (vb : K302VerifiedBundle cert)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B)
    (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMaxSite : 3 ≤ cert.hd.gmm →
      ∃ s ∈ ShellSites D, cert.hd.gmm ≤ physicalEffFan D hT hCore hBnd s) where
  | ofComplete
      (hGen : D2BundleGeneratorComplete vb.unifiedCert)
      (O : D2CertifiedK2Oracle vb.unifiedCert)
      (hOMatch : D2OracleMatchesGenerator vb.unifiedCert hGen O)
  | ofAlignment
      (hNoC200 : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
        cert.hd.fc200 = true → NoAdjZeroCoreEdge D hT S' hCore hBnd)
      (hAlign : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge')
        (bi : Nat) (hbi : bi < cert.activeBkts.size),
        let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
        trace'.layout.toBucket.isCanonical = true →
        (hBktEq : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).bucket = trace'.layout.toBucket) →
        K302PhysicalOracleAlignment D hT vb (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP) trace'
          (k302_phys_generatedTransitionsContain D hT hReg S' hCore hPockets hBnd vb hbi hN hB hE1
            hBktEq hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite (hNoC200 bridge' S')))

/-- **Direct `hGenOracle` Discharge from `K302BundleOracleClosure`**:
produces `(auto: D2GeneratedTransitionsContain, Nonempty D2OracleMatchesPhysical)` for
every active bucket matching `trace'.layout.toBucket`. -/
theorem k302_genOracle_of_closure
    {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D}
    {hCore : CoreBlockCover D}
    {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card}
    {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag}
    {cert : K302FullCert} {vb : K302VerifiedBundle cert}
    {hN : cert.hd.nTarget = 30} {hB : cert.hd.B = D.B}
    {hE1 : (cert.hd.e1f != 0) = e1Flag}
    {hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmc}
    {hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ cert.hd.gmt}
    {hC4 : cert.hd.ac4 = false → singlePocketCount D = 0}
    {hC6 : cert.hd.ac6 = false → doublePocketCount D = 0}
    {hMinMaxSite : 3 ≤ cert.hd.gmm →
      ∃ s ∈ ShellSites D, cert.hd.gmm ≤ physicalEffFan D hT hCore hBnd s}
    (hCl : K302BundleOracleClosure D hT hReg hCore hPockets hBnd cert vb
      hN hB hE1 hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite)
    (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge')
    (hCan : (extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd).layout.toBucket.isCanonical = true)
    (bi : Nat) (hbi : bi < cert.activeBkts.size)
    (hBktEq : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).bucket =
      (extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd).layout.toBucket) :
    ∃ (auto : D2GeneratedTransitionsContain vb.unifiedCert
        (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP)
        (extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd)),
      Nonempty (D2OracleMatchesPhysical D vb.unifiedCert
        (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP)
        (extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd) auto) := by
  cases hCl with
  | ofComplete hGen O hOMatch =>
    have hbiU : bi < vb.unifiedCert.bucketDPs.size := by rw [vb.bucketDPs_size]; exact hbi
    have hGet : vb.unifiedCert.bucketDPs.getD bi defaultBucketDP = vb.unifiedCert.bucketDPs[bi]'hbiU :=
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.array_getD_eq_getElem _ hbiU defaultBucketDP
    have hB' : vb.unifiedCert.B = D.B := vb.header_B.trans hB
    have hE1' : vb.unifiedCert.e1Flag = e1Flag := vb.header_e1.trans hE1
    have hgC' : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ vb.unifiedCert.gMaxCore := by
      rw [vb.header_gmc]; exact hgMaxCore
    have hgT' : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ vb.unifiedCert.gMaxTip := by
      rw [vb.header_gmt]; exact hgMaxTip
    have hC4' : vb.unifiedCert.allowC4 = false → singlePocketCount D = 0 := by
      rw [vb.header_ac4]; exact hC4
    have hC6' : vb.unifiedCert.allowC6 = false → doublePocketCount D = 0 := by
      rw [vb.header_ac6]; exact hC6
    have hMM' : 3 ≤ vb.unifiedCert.gMinMax →
        ∃ s ∈ ShellSites D, vb.unifiedCert.gMinMax ≤ physicalEffFan D hT hCore hBnd s := by
      rw [vb.header_gmm]; exact hMinMaxSite
    rw [hGet] at hBktEq ⊢
    exact ⟨d2GeneratedTransitionsContain_of_complete_of_data D hT hReg S' hCore hPockets hBnd
        vb.unifiedCert hGen bi hbiU hB' hE1' hBktEq hgC' hgT' hC4' hC6' hMM',
      ⟨d2OracleMatchesPhysical_of_certifiedK2_of_data D hT hReg S' hCore hPockets hBnd
        vb.unifiedCert hGen O hOMatch vb.check_bundle bi hbiU hB' hE1' hBktEq hgC' hgT' hC4' hC6' hMM'⟩⟩
  | ofAlignment hNoC200 hAlign =>
    exact ⟨k302_phys_generatedTransitionsContain D hT hReg S' hCore hPockets hBnd vb hbi hN hB hE1
        hBktEq hgMaxCore hgMaxTip hC4 hC6 hMinMaxSite (hNoC200 bridge' S'),
      ⟨(hAlign bridge' S' bi hbi hCan hBktEq).toOracleMatches⟩⟩

end

/-! ## Section 4: `ActivePartitionTable` Equivalence & Single-Call Payload Closures
(`Single Bundle`, `d2Mirror12`, `d2Split33`) -/

/-- Exact isomorphism between `TwoDeepSectorDP.D2Bucket` and `CoveragePartition.D2Bucket`. -/
def toCovBucket (b : D2Bucket) : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket :=
  ⟨b.a0, b.a1, b.L0, b.L1, b.gX, b.gY⟩

def ofCovBucket (b : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket) : D2Bucket :=
  ⟨b.a0, b.a1, b.L0, b.L1, b.gX, b.gY⟩

theorem ofCovBucket_toCovBucket (b : D2Bucket) : ofCovBucket (toCovBucket b) = b := by
  cases b; rfl

theorem toCovBucket_ofCovBucket (b : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket) :
    toCovBucket (ofCovBucket b) = b := by
  cases b; rfl

theorem toCovBucket_mirrorPorts (b : D2Bucket) :
    toCovBucket b.mirrorPorts = (toCovBucket b).mirror := by
  cases b; rfl

/-- Pure-kernel verification that all `60` entries of `d2BundleTable` and all `13`
entries of `d2Split33Table` have ordered pairs `a0 ≤ a1`. -/
theorem d2BundleTable_pairs_ordered_ok :
    d2BundleTable.all (fun e => e.aPairs.all fun p => decide (p.1 ≤ p.2)) = true ∧
    d2Split33Table.all (fun sp => decide (sp.a0 ≤ sp.a1)) = true := by
  decide +kernel

private theorem sectorEarFeasible_eq_eFeasibleOnSector (e a allowC4 allowC6 : Nat) :
    DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.sectorEarFeasible e a allowC4 allowC6 =
      DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.eFeasibleOnSector e a (allowC4 != 0) (allowC6 != 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [eFeasibleOnSector_iff]
  unfold DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.sectorEarFeasible
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨n6, hn6, hcond, hle⟩
    have h2n6 : 2 * n6 ≤ e := by
      cases hc6 : (allowC6 != 0) <;> rw [hc6] at hn6 <;> simp at hn6 <;> omega
    refine ⟨n6, e - 2 * n6, by omega, hle, ?_, ?_⟩
    · intro hpos
      cases hc6 : (allowC6 != 0)
      · rw [hc6] at hn6; simp at hn6; omega
      · rfl
    · intro hpos
      rcases hcond with h0 | hc4
      · omega
      · exact hc4
  · rintro ⟨n6, n4, hsum, hle, hc6, hc4⟩
    have hn6 : n6 < (if (allowC6 != 0) = true then e / 2 else 0) + 1 := by
      by_cases h0 : n6 = 0
      · omega
      · simp [hc6 (by omega)]; omega
    refine ⟨n6, hn6, ?_, by omega⟩
    by_cases h40 : n4 = 0
    · left; omega
    · right; exact hc4 (by omega)

/-- **Exact Membership Equivalence between `TwoDeep.ForwardRealization.enumerateD2Buckets` and
`ActivePartitionTable.enumerateD2Buckets`** for ordered `aPairs` (`a0 ≤ a1`). -/
theorem mem_activePartition_enumerateD2Buckets_iff
    {aPairs : List (Nat × Nat)} {B gMaxCore gMaxTip gMinMax allowC4 allowC6 e1Flag : Nat}
    {bkts : Array D2Bucket}
    (hPairsOrd : ∀ p ∈ aPairs, p.1 ≤ p.2)
    (hEnum : enumerateD2Buckets aPairs.toArray 30 B gMaxCore gMaxTip gMinMax
      (allowC4 != 0) (allowC6 != 0) e1Flag 1 = some bkts)
    (b : D2Bucket) :
    b ∈ bkts.toList ↔
      toCovBucket b ∈ DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets aPairs B gMaxCore gMaxTip gMinMax
        allowC4 allowC6 e1Flag := by
  have hS := enumerateD2Buckets_sound hEnum
  have hBF_eq : ∀ (a0 a1 L0 L1 gX gY eTot : Nat),
      ((List.range (eTot + 1)).any fun e0 =>
        let e1v := eTot - e0
        DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.sectorEarFeasible e0 a0 allowC4 allowC6 &&
        DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.sectorEarFeasible e1v a1 allowC4 allowC6 &&
        decide (L0 ≤ (a0 - 1) * gMaxCore + e0 * gMaxTip) &&
        decide (L1 ≤ (a1 - 1) * gMaxCore + e1v * gMaxTip) &&
        (decide (gMinMax == 0) || decide (gMinMax ≤ gX) || decide (gMinMax ≤ gY) ||
          (decide (2 ≤ a0) && decide (gMinMax ≤ L0) && decide (gMinMax ≤ gMaxCore)) ||
          (decide (2 ≤ a1) && decide (gMinMax ≤ L1) && decide (gMinMax ≤ gMaxCore)) ||
          (decide (1 ≤ e0) && decide (gMinMax ≤ L0) && decide (gMinMax ≤ gMaxTip)) ||
          (decide (1 ≤ e1v) && decide (gMinMax ≤ L1) && decide (gMinMax ≤ gMaxTip)))) =
      bucketFeasibleE a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax (allowC4 != 0) (allowC6 != 0) := by
    intro a0 a1 L0 L1 gX gY eTot
    unfold bucketFeasibleE
    apply Bool.eq_iff_iff.mpr
    rw [DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.anyIdx_iff, List.any_eq_true]
    simp only [List.mem_range, sectorEarFeasible_eq_eFeasibleOnSector]
    constructor
    · rintro ⟨e0, he0, h⟩
      refine ⟨e0, he0, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le] at h ⊢
      exact ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, h.2⟩
    · rintro ⟨e0, he0, h⟩
      refine ⟨e0, he0, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le] at h ⊢
      exact ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩
  constructor
  · intro hb
    obtain ⟨hpMem, hgX, hgY, hOuter, hCanOfLe, hFeas⟩ := hS.2.2.2.2.2 b hb
    unfold DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets
    rw [List.mem_flatMap]
    refine ⟨(b.a0, b.a1), by simpa using hpMem, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨b.gX, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨b.gY, List.mem_range.mpr (by omega), ?_⟩
    have hnot1 : ¬ (b.gX > b.gY ∧ b.a0 = b.a1) := by
      rintro ⟨hgt, hae⟩
      have hcan := hCanOfLe (by omega)
      unfold D2Bucket.isCanonical at hcan
      simp only [Bool.and_eq_true, hae, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hcan
      omega
    have hnot2 : ¬ (B - e1Flag < b.gX + b.gY) := by omega
    have hnot3 : ¬ (b.a0 = b.a1 ∧ b.gX = b.gY ∧ b.L0 > B - e1Flag - b.gX - b.gY - b.L0) := by
      rintro ⟨hae, hge, hgt⟩
      have hcan := hCanOfLe (by omega)
      unfold D2Bucket.isCanonical at hcan
      simp only [Bool.and_eq_true, hae, hge, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        decide_eq_true_eq] at hcan
      omega
    have hc1 : (decide (b.gX > b.gY) && (b.a0 == b.a1)) = false := by
      cases h : (decide (b.gX > b.gY) && (b.a0 == b.a1))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact (hnot1 h).elim
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, hnot2]
    rw [List.mem_filterMap]
    refine ⟨b.L0, List.mem_range.mpr (by omega), ?_⟩
    have hL1Eq : B - e1Flag - b.gX - b.gY - b.L0 = b.L1 := by omega
    have hc3 : ((b.a0 == b.a1) && (b.gX == b.gY) && decide (b.L0 > B - e1Flag - b.gX - b.gY - b.L0)) = false := by
      cases h : ((b.a0 == b.a1) && (b.gX == b.gY) && decide (b.L0 > B - e1Flag - b.gX - b.gY - b.L0))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact (hnot3 ⟨h.1.1, h.1.2, h.2⟩).elim
    simp only [hL1Eq] at hc3
    simp only [hL1Eq, hc3, Bool.false_eq_true, ↓reduceIte, hBF_eq, hFeas, toCovBucket]
  · intro hmem
    unfold DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨⟨a0, a1⟩, hpMem, hmem⟩ := hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨gX, hgX, hmem⟩ := hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨gY, hgY, hmem⟩ := hmem
    rw [List.mem_range] at hgX hgY
    by_cases hc1 : (decide (gX > gY) && (a0 == a1)) = true
    · simp [hc1] at hmem
    simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hc2 : B - e1Flag < gX + gY
    · simp [hc2] at hmem
    simp only [hc2, ↓reduceIte, List.mem_filterMap, List.mem_range] at hmem
    obtain ⟨L0, hL0, hopt⟩ := hmem
    by_cases hc3 : ((a0 == a1) && (gX == gY) && decide (L0 > B - e1Flag - gX - gY - L0)) = true
    · simp [hc3] at hopt
    simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hopt
    rw [hBF_eq] at hopt
    cases hbf : bucketFeasibleE a0 a1 L0 (B - e1Flag - gX - gY - L0) gX gY (30 - B - 2 - a0 - a1)
        gMaxCore gMaxTip gMinMax (allowC4 != 0) (allowC6 != 0) with
    | false => rw [hbf] at hopt; cases hopt
    | true =>
      rw [hbf] at hopt
      simp only [↓reduceIte, Option.some.injEq] at hopt
      have hbEq : b = ⟨a0, a1, L0, B - e1Flag - gX - gY - L0, gX, gY⟩ := by
        have h1 : ofCovBucket (toCovBucket b) = ofCovBucket ⟨a0, a1, L0, B - e1Flag - gX - gY - L0, gX, gY⟩ :=
          congrArg ofCovBucket hopt.symm
        rwa [ofCovBucket_toCovBucket] at h1
      subst hbEq
      have ha : a0 ≤ a1 := hPairsOrd (a0, a1) hpMem
      have hCan : D2Bucket.isCanonical ⟨a0, a1, L0, B - e1Flag - gX - gY - L0, gX, gY⟩ = true := by
        unfold D2Bucket.isCanonical
        simp only [Bool.and_eq_true, decide_eq_true_eq, ha, true_and]
        constructor
        · by_cases hae : a0 = a1
          · simp only [hae, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
            by_contra hgt; exact hc1 (by simp [hae, show gX > gY by omega])
          · simp [beq_false_of_ne hae]
        · split_ifs with hboth
          · simp only [beq_iff_eq] at hboth
            simp only [decide_eq_true_eq]
            by_contra hgt
            exact hc3 (by
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨hboth, by omega⟩)
          · rfl
      obtain ⟨bkts', hEnum', hMem'⟩ := enumerateD2Buckets_complete
        hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 (by simpa using hpMem) hCan
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hbf
      have hEqB : bkts' = bkts := Option.some.inj (hEnum'.symm.trans hEnum)
      rwa [← hEqB]

theorem physicalEffFan_le_fan_add (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) (s : Fin D.m) :
    physicalEffFan D hT hCore hBnd s ≤ fanDegree D s + (if e1Flag then 1 else 0) := by
  cases e1Flag with
  | false => simp [physicalEffFan]
  | true => simp only [physicalEffFan, ↓reduceIte]; split_ifs <;> omega

private theorem bucket_hMinMax_of_site_w
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {gMaxCore gMaxTip gMinMax : Nat}
    (hgMaxCore : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ gMaxTip)
    (hMinMaxSite : 0 < gMinMax → ∃ s ∈ ShellSites D, gMinMax ≤ physicalEffFan D hT hCore hBnd s) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
    (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
    (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
    (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
    (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip) := by
  intro L
  by_cases h0 : gMinMax = 0
  · exact Or.inl h0
  · obtain ⟨s, hsSh, hsGe⟩ := hMinMaxSite (Nat.pos_of_ne_zero h0)
    have hEffX : physicalEffFan D hT hCore hBnd bridge.pX ≤ L.gXEff := by
      unfold PhysicalD2SectorLayout.gXEff physicalEffFan
      cases e1Flag with
      | false => exact Nat.le_add_right _ _
      | true =>
        change fanDegree D bridge.pX + (if bridge.pX = _ then 1 else 0) ≤
          fanDegree D bridge.pX + (if some (classifyCutRegion S L.pockets0 _) = some .portX then 1 else 0)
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
        change fanDegree D bridge.pY + (if bridge.pY = _ then 1 else 0) ≤
          fanDegree D bridge.pY + (if some (classifyCutRegion S L.pockets0 _) = some .portY then 1 else 0)
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2; unfold classifyCutRegion; simp [h1.symm, bridge.pX_ne_pY.symm]
        · omega
        · exact le_rfl
    have hEffL0 : ∀ u ∈ S.internalCore0 ∪ L.pockets0, physicalEffFan D hT hCore hBnd u ≤ L.L0 := fun u hu => by
      have hSum : (∑ s ∈ S.internalCore0, physicalEffFan D hT hCore hBnd s) +
          (∑ s ∈ L.pockets0, physicalEffFan D hT hCore hBnd s) = L.L0 :=
        sum_effFan_internalCore0_add_pockets0 D hT hReg S hCore hPockets hBnd
      rcases Finset.mem_union.mp hu with h | h
      · have h1 := Finset.single_le_sum (f := physicalEffFan D hT hCore hBnd) (fun _ _ => Nat.zero_le _) h
        omega
      · have h1 := Finset.single_le_sum (f := physicalEffFan D hT hCore hBnd) (fun _ _ => Nat.zero_le _) h
        omega
    have hEffL1 : ∀ u ∈ S.internalCore1 ∪ L.pockets1, physicalEffFan D hT hCore hBnd u ≤ L.L1 := fun u hu => by
      have hSum : (∑ s ∈ S.internalCore1, physicalEffFan D hT hCore hBnd s) +
          (∑ s ∈ L.pockets1, physicalEffFan D hT hCore hBnd s) = L.L1 :=
        sum_effFan_internalCore1_add_pockets1 D hT hReg S hCore hPockets hBnd
      rcases Finset.mem_union.mp hu with h | h
      · have h1 := Finset.single_le_sum (f := physicalEffFan D hT hCore hBnd) (fun _ _ => Nat.zero_le _) h
        omega
      · have h1 := Finset.single_le_sum (f := physicalEffFan D hT hCore hBnd) (fun _ _ => Nat.zero_le _) h
        omega
    rw [S.shellSites_eq_union.1, ← L.pockets_union] at hsSh
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hsSh
    rcases hsSh with (((rfl | rfl) | hIC0) | hIC1) | (hP0 | hP1)
    · exact Or.inr (Or.inl (hsGe.trans hEffX))
    · exact Or.inr (Or.inr (Or.inl (hsGe.trans hEffY)))
    · have hsD : s ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hIC0]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S.a0_ge_two, hsGe.trans (hEffL0 s (Finset.mem_union_left _ hIC0)), hsGe.trans (hgMaxCore s hsD)⟩)))
    · have hsD : s ∈ deepShellSites D := by rw [S.deepShellSites_eq_union]; simp [hIC1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨S.a1_ge_two, hsGe.trans (hEffL1 s (Finset.mem_union_left _ hIC1)), hsGe.trans (hgMaxCore s hsD)⟩))))
    · have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_left _ hP0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_pos.mpr ⟨s, hP0⟩, hsGe.trans (hEffL0 s (Finset.mem_union_right _ hP0)), hsGe.trans (hgMaxTip s hsP)⟩)))))
    · have hsP : s ∈ pureShellSites D := by rw [← L.pockets_union]; exact Finset.mem_union_right _ hP1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Finset.card_pos.mpr ⟨s, hP1⟩, hsGe.trans (hEffL1 s (Finset.mem_union_right _ hP1)), hsGe.trans (hgMaxTip s hsP)⟩)))))

noncomputable section

/-- **Single-Call Adjacent `d = 2` Bundle Closure (`d2_adjacent_bundle_payload_closed`)**:
closes ANY single `CompactStream.Payload` two-sector DP bundle (including all `15`
non-mirror, non-split bundles in `ActivePartitionTable.d2BundleTable` across
`B ∈ {15, 16, 17, 18}`!) directly from:
- `hPayload: checkK302OnlineFromPayload oracle payload = true`,
- `ha0: attachedLeafCount D = 0` (auto-discharging `CoreBlockCover D` via
  `OuterShellDecomposition.coreBlockCover_of_cover`),
- `hClean1718` for `B ∈ {17, 18}` (auto-discharging `D2OuterBoundaryRegime D e1Flag`
  via `d2OuterBoundaryRegime_of_B15_18`),
- fan bounds (`maxCoreFanDegree`, `maxFanDegree`/`maxTipFanDegree`, `hMinMax`)
  and `K302BundleOracleClosure`. -/
theorem d2_adjacent_bundle_payload_closed
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK302OnlineFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB15_18 : D.B ∈ ({15, 16, 17, 18} : Finset ℕ))
    {e1Flag : Bool}
    (he1 : singleEarCount D = if e1Flag then 1 else 0)
    (hClean1718 : (D.B = 17 ∨ D.B = 18) → CleanSingleEarLayout D)
    (hN : cert.hd.nTarget = 30)
    (hB : cert.hd.B = D.B)
    (hE1 : cert.hd.e1f = if e1Flag then 1 else 0)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList)
    (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMax : 0 < cert.hd.gmm →
      cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D)
    (hClosure : ∀ (vb : K302VerifiedBundle cert),
      let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
      let hCore := coreBlockCover_of_cover D hT ha0
      let hBnd := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
      K302BundleOracleClosure D hT hReg hCore hPockets hBnd cert vb hN hB
        (by rw [hE1]; cases e1Flag <;> rfl)
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans
          (hgMaxCore_of_bound D hgMaxCore s hs))
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgMaxTip s hs))
        hC4 hC6
        (fun h3 => hMinMaxSite_of_core_or_tip D hT hCore hBnd hMinMax (by omega)))
    (hExcl : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
      let hCore := coreBlockCover_of_cover D hT ha0
      let hBnd := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
      trace'.layout.toBucket.isCanonical = true →
      trace'.layout.toBucket ∈ cert.exclBkts → False) :
    False := by
  let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
  let hCore := coreBlockCover_of_cover D hT ha0
  let hBnd := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
  have hgC := hgMaxCore_of_bound D hgMaxCore
  have hE1B : (cert.hd.e1f != 0) = e1Flag := by rw [hE1]; cases e1Flag <;> rfl
  have hMM :
      let S := TwoDeepSectorData.ofBridge D bridge
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      cert.hd.gmm = 0 ∨ cert.hd.gmm ≤ L.gXEff ∨ cert.hd.gmm ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ cert.hd.gmm ≤ L.L0 ∧ cert.hd.gmm ≤ cert.hd.gmc) ∨
      (2 ≤ S.a1 ∧ cert.hd.gmm ≤ L.L1 ∧ cert.hd.gmm ≤ cert.hd.gmc) ∨
      (1 ≤ L.pockets0.card ∧ cert.hd.gmm ≤ L.L0 ∧ cert.hd.gmm ≤ cert.hd.gmt) ∨
      (1 ≤ L.pockets1.card ∧ cert.hd.gmm ≤ L.L1 ∧ cert.hd.gmm ≤ cert.hd.gmt) :=
    bucket_hMinMax_of_site_w D hT hReg (TwoDeepSectorData.ofBridge D bridge) hCore hPockets hBnd
      (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgC s hs))
      (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgMaxTip s hs))
      (hMinMaxSite_of_core_or_tip D hT hCore hBnd hMinMax)
  exact d2_adjacent_payload_excluded_of_cover hPayload hDec hCert D hT hReg bridge hCore hPockets
    hBnd hN hB hE1 hPairMem hgC hgMaxTip hC4 hC6 hMM fun vb bridge' S' hCan =>
      ⟨fun bi hbi hBktEq =>
        k302_genOracle_of_closure (hClosure vb) bridge' S' hCan bi hbi hBktEq,
       hExcl bridge' S' hCan⟩

/-- Zero-`exclBkts` specialization of `d2_adjacent_bundle_payload_closed` (for all `15`
complete single bundles with `cert.exclBkts = []`). -/
theorem d2_adjacent_complete_bundle_payload_closed
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK302OnlineFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert)
    (hExclNil : cert.exclBkts = [])
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB15_18 : D.B ∈ ({15, 16, 17, 18} : Finset ℕ))
    {e1Flag : Bool}
    (he1 : singleEarCount D = if e1Flag then 1 else 0)
    (hClean1718 : (D.B = 17 ∨ D.B = 18) → CleanSingleEarLayout D)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B)
    (hE1 : cert.hd.e1f = if e1Flag then 1 else 0)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList)
    (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMax : 0 < cert.hd.gmm →
      cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D)
    (hClosure : ∀ (vb : K302VerifiedBundle cert),
      let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
      let hCore := coreBlockCover_of_cover D hT ha0
      let hBnd := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
      K302BundleOracleClosure D hT hReg hCore hPockets hBnd cert vb hN hB
        (by rw [hE1]; cases e1Flag <;> rfl)
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans
          (hgMaxCore_of_bound D hgMaxCore s hs))
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgMaxTip s hs))
        hC4 hC6
        (fun h3 => hMinMaxSite_of_core_or_tip D hT hCore hBnd hMinMax (by omega))) :
    False :=
  d2_adjacent_bundle_payload_closed hPayload hDec hCert D hT hm30 hd2 bridge ha0 hPockets hB15_18
    he1 hClean1718 hN hB hE1 hPairMem hgMaxCore hgMaxTip hC4 hC6 hMinMax hClosure
    (fun _ _ _ h => by rw [hExclNil] at h; cases h)

/-- Optional Euclidean reflection (`false ↦ D`, `true ↦ reflectCover D`),
reducing definitionally on concrete booleans with zero dependent `if`-splitting. -/
abbrev optReflectCover {n : ℕ} {R : ℝ} (isRefl : Bool) (D : RadialStrictVoronoiCover n R) :
    RadialStrictVoronoiCover n R :=
  match isRefl with
  | false => D
  | true => reflectCover D

theorem optReflectCover_residualTarget (isRefl : Bool) (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) : ResidualTarget (optReflectCover isRefl D) := by
  cases isRefl with | false => exact hT | true => exact reflectCover_residualTarget D hT

theorem optReflectCover_regimeD2 (isRefl : Bool) (D : RadialStrictVoronoiCover 30 radius)
    (hReg : RegimeD2 D) : RegimeD2 (optReflectCover isRefl D) := by
  cases isRefl with | false => exact hReg | true => exact reflectCover_regimeD2 D hReg

theorem optReflectCover_m {n : ℕ} {R : ℝ} (isRefl : Bool) (D : RadialStrictVoronoiCover n R) :
    (optReflectCover isRefl D).m = D.m := by
  cases isRefl <;> rfl

theorem optReflectCover_B {n : ℕ} {R : ℝ} (isRefl : Bool) (D : RadialStrictVoronoiCover n R) :
    (optReflectCover isRefl D).B = D.B := by
  cases isRefl with | false => rfl | true => exact reflectCover_B D

theorem optReflectCover_deepCount {n : ℕ} {R : ℝ} (isRefl : Bool) (D : RadialStrictVoronoiCover n R) :
    deepCount (optReflectCover isRefl D) = deepCount D := by
  cases isRefl with | false => rfl | true => exact reflectCover_deepCount D

theorem optReflectCover_attachedLeafCount {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) :
    attachedLeafCount (optReflectCover isRefl D) = attachedLeafCount D := by
  cases isRefl with | false => rfl | true => exact reflectCover_attachedLeafCount D hU

theorem optReflectCover_singlePocketCount {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R) :
    singlePocketCount (optReflectCover isRefl D) = singlePocketCount D := by
  cases isRefl with | false => rfl | true => exact reflectCover_singlePocketCount D

theorem optReflectCover_doublePocketCount {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R) :
    doublePocketCount (optReflectCover isRefl D) = doublePocketCount D := by
  cases isRefl with | false => rfl | true => exact reflectCover_doublePocketCount D

theorem optReflectCover_pureShellSites_card {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R) :
    (pureShellSites (optReflectCover isRefl D)).card = (pureShellSites D).card := by
  cases isRefl with | false => rfl | true => rw [reflectCover_pureShellSites D]

theorem optReflectCover_pockets {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) :
    singlePocketCount (optReflectCover isRefl D) + 2 * doublePocketCount (optReflectCover isRefl D) =
      (pureShellSites (optReflectCover isRefl D)).card := by
  rw [optReflectCover_singlePocketCount, optReflectCover_doublePocketCount,
    optReflectCover_pureShellSites_card]
  exact hPockets

theorem optReflectCover_d2OuterBoundaryRegime {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    D2OuterBoundaryRegime (optReflectCover isRefl D) e1Flag := by
  cases isRefl with | false => exact hBnd | true => exact reflectCover_d2OuterBoundaryRegime D hU hBnd

theorem optReflectCover_maxCoreFanDegree {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) :
    maxCoreFanDegree (optReflectCover isRefl D) = maxCoreFanDegree D := by
  cases isRefl with | false => rfl | true => exact reflectCover_maxCoreFanDegree D hU

theorem optReflectCover_maxTipFanDegree {n : ℕ} {R : ℝ} (isRefl : Bool)
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) :
    maxTipFanDegree (optReflectCover isRefl D) = maxTipFanDegree D := by
  cases isRefl with | false => rfl | true => exact reflectCover_maxTipFanDegree D hU

/-- Helper: orientation-preserving canonicalization `(bridge', S')` + Euclidean reflection
`optReflectCover` producing a cover `D':= optReflectCover isRefl D` whose physical
two-sector bucket `b*` is BOTH `TwoDeepSectorDP.D2Bucket.isCanonical = true` AND
satisfies `b*.gX ≤ b*.gY` (`CoveragePartition.D2Bucket.isCanonical (toCovBucket b*) = true`). -/
theorem exists_reflected_canonical_gX_le_gY
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :
    ∃ (isRefl : Bool),
      let D' := optReflectCover isRefl D
      let hT' := optReflectCover_residualTarget isRefl D hT
      let hReg' := optReflectCover_regimeD2 isRefl D (regimeD2_of_m30_d2 D hT hm30 hd2)
      let ha0' : attachedLeafCount D' = 0 := (optReflectCover_attachedLeafCount isRefl D hT.1).trans ha0
      let hCore' := coreBlockCover_of_cover D' hT' ha0'
      let hPockets' := optReflectCover_pockets isRefl D hPockets
      let hBnd' := optReflectCover_d2OuterBoundaryRegime isRefl D hT.1 hBnd
      ∃ (bridge' : TwoDeepBridge D') (S' : TwoDeepSectorData D' bridge'),
        let L' := physicalD2SectorLayout_of_data D' hT' hReg' S' hCore' hPockets' hBnd'
        L'.toBucket.isCanonical = true ∧
        L'.toBucket.gX ≤ L'.toBucket.gY ∧
        (L'.toBucket.a0, L'.toBucket.a1) =
          (min (TwoDeepSectorData.ofBridge D bridge).a0 (TwoDeepSectorData.ofBridge D bridge).a1,
           max (TwoDeepSectorData.ofBridge D bridge).a0 (TwoDeepSectorData.ofBridge D bridge).a1) := by
  let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
  let hCore := coreBlockCover_of_cover D hT ha0
  let S0 := TwoDeepSectorData.ofBridge D bridge
  let L0 := physicalD2SectorLayout_of_data D hT hReg S0 hCore hPockets hBnd
  have hFromCan : ∀ (br : TwoDeepBridge D) (S : TwoDeepSectorData D br),
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      L.toBucket.isCanonical = true →
      (L.toBucket.a0, L.toBucket.a1) = (min S0.a0 S0.a1, max S0.a0 S0.a1) →
      ∃ (isRefl : Bool),
        let D' := optReflectCover isRefl D
        let hT' := optReflectCover_residualTarget isRefl D hT
        let hReg' := optReflectCover_regimeD2 isRefl D hReg
        let ha0' : attachedLeafCount D' = 0 := (optReflectCover_attachedLeafCount isRefl D hT.1).trans ha0
        let hCore' := coreBlockCover_of_cover D' hT' ha0'
        let hPockets' := optReflectCover_pockets isRefl D hPockets
        let hBnd' := optReflectCover_d2OuterBoundaryRegime isRefl D hT.1 hBnd
        ∃ (bridge' : TwoDeepBridge D') (S' : TwoDeepSectorData D' bridge'),
          let L' := physicalD2SectorLayout_of_data D' hT' hReg' S' hCore' hPockets' hBnd'
          L'.toBucket.isCanonical = true ∧
          L'.toBucket.gX ≤ L'.toBucket.gY ∧
          (L'.toBucket.a0, L'.toBucket.a1) = (min S0.a0 S0.a1, max S0.a0 S0.a1) := by
    intro br S L hCan hPair
    by_cases hg : L.toBucket.gX ≤ L.toBucket.gY
    · exact ⟨false, br, S, hCan, hg, hPair⟩
    · have haLt : L.toBucket.a0 < L.toBucket.a1 := by
        unfold D2Bucket.isCanonical at hCan
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
        by_contra hge
        have haEq : L.toBucket.a0 = L.toBucket.a1 := by omega
        have h2 := hCan.1.2
        simp only [haEq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
        omega
      refine ⟨true, reflectBridge br, TwoDeepSectorData.ofBridge (reflectCover D) (reflectBridge br), ?_⟩
      dsimp only [optReflectCover]
      have hRefl : (physicalD2SectorLayout_of_data (reflectCover D)
          (reflectCover_residualTarget D hT) (reflectCover_regimeD2 D hReg)
          (TwoDeepSectorData.ofBridge (reflectCover D) (reflectBridge br))
          (coreBlockCover_of_cover (reflectCover D) (reflectCover_residualTarget D hT)
            ((reflectCover_attachedLeafCount D hT.1).trans ha0))
          (optReflectCover_pockets true D hPockets)
          (reflectCover_d2OuterBoundaryRegime D hT.1 hBnd)).toBucket = L.toBucket.mirrorPorts :=
        reflectCover_layout_toBucket_eq_mirrorPorts D hT hReg S hCore hPockets hBnd _
      rw [hRefl]
      refine ⟨?_, by simp [D2Bucket.mirrorPorts]; omega, by simpa [D2Bucket.mirrorPorts] using hPair⟩
      unfold D2Bucket.isCanonical D2Bucket.mirrorPorts
      have hne : (L.toBucket.a0 == L.toBucket.a1) = false := beq_false_of_ne (by omega)
      simp [hne, show L.toBucket.a0 ≤ L.toBucket.a1 by omega]
  rcases DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2Bucket_isCanonical_or_mirrorSwap L0.toBucket with hCan0 | hCanSw
  · have haLe : S0.a0 ≤ S0.a1 := by
      unfold D2Bucket.isCanonical at hCan0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan0
      exact hCan0.1.1
    exact hFromCan bridge S0 hCan0 (by
      change (S0.a0, S0.a1) = (min S0.a0 S0.a1, max S0.a0 S0.a1)
      rw [min_eq_left haLe, max_eq_right haLe])
  · let S1 := S0.swapBoth
    obtain ⟨_, _, hBktSw⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.physicalD2SectorLayout_of_data_swapBoth_toBucket
      D hT hReg S0 hCore hPockets hBnd
    have hCan1 : (physicalD2SectorLayout_of_data D hT hReg S1 hCore hPockets hBnd).toBucket.isCanonical = true := by
      rw [hBktSw]; exact hCanSw
    have haLe : S0.a1 ≤ S0.a0 := by
      unfold D2Bucket.isCanonical at hCan1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan1
      exact hCan1.1.1
    exact hFromCan bridge.swapBoth S1 hCan1 (by
      change (S0.a1, S0.a0) = (min S0.a0 S0.a1, max S0.a0 S0.a1)
      rw [min_eq_right haLe, max_eq_left haLe])

/-- Internal helper: directly refute a cover `D` once a specific canonical `(bridge, S)`
is ALREADY chosen and its bucket `L.toBucket` is NOT in `cert.exclBkts`. -/
private theorem d2_single_verified_bundle_refute_at_data
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK302OnlineFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B)
    (hE1 : cert.hd.e1f = if e1Flag then 1 else 0)
    (hCan : (physicalD2SectorLayout_of_data D hT (regimeD2_of_m30_d2 D hT hm30 hd2)
      S (coreBlockCover_of_cover D hT ha0) hPockets hBnd).toBucket.isCanonical = true)
    (hPairMem : (S.a0, S.a1) ∈ cert.aPairs.toList)
    (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMax : 0 < cert.hd.gmm →
      cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D)
    (hNotExcl :
      (physicalD2SectorLayout_of_data D hT (regimeD2_of_m30_d2 D hT hm30 hd2)
        S (coreBlockCover_of_cover D hT ha0) hPockets hBnd).toBucket ∉ cert.exclBkts)
    (hClosure : ∀ (vb : K302VerifiedBundle cert),
      let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
      let hCore := coreBlockCover_of_cover D hT ha0
      K302BundleOracleClosure D hT hReg hCore hPockets hBnd cert vb hN hB
        (by rw [hE1]; cases e1Flag <;> rfl)
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans
          (hgMaxCore_of_bound D hgMaxCore s hs))
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgMaxTip s hs))
        hC4 hC6
        (fun h3 => hMinMaxSite_of_core_or_tip D hT hCore hBnd hMinMax (by omega))) :
    False := by
  let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
  let hCore := coreBlockCover_of_cover D hT ha0
  let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
  obtain ⟨data', cert', hDec', hCert', ⟨vb⟩⟩ := checkK302OnlineFromPayload_sound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  have hEnum : DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumerateD2Buckets cert.aPairs 30 D.B
      cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 (if e1Flag then 1 else 0) 1 =
      some vb.enumBkts := by
    simpa [hN, hB, hE1, vb.header_zm] using vb.enum_eq
  have hPairsLe : ∀ p ∈ cert.aPairs.toList, p.1 + p.2 ≤ 30 - D.B - 2 :=
    (DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumerateD2Buckets_sound hEnum).2.2.2.2.1
  have hCanEq : L.toBucket.canonicalize = L.toBucket :=
    DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2Bucket_canonicalize_of_isCanonical hCan
  have hPairCan : (L.toBucket.canonicalize.a0, L.toBucket.canonicalize.a1) ∈ cert.aPairs.toList := by
    rw [hCanEq]; exact hPairMem
  have hgC := hgMaxCore_of_bound D hgMaxCore
  have hMM := bucket_hMinMax_of_site_w D hT hReg S hCore hPockets hBnd
    (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgC s hs))
    (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgMaxTip s hs))
    (hMinMaxSite_of_core_or_tip D hT hCore hBnd hMinMax)
  obtain ⟨bkts', hEnum', hbMem⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.dataLayout_bucket_mem_enumerateD2Buckets
    D hT hReg S hCore hPockets hBnd hPairsLe hPairCan hgC hgMaxTip hC4 hC6 hMM
  have hEqBkts : bkts' = vb.enumBkts := Option.some.inj (hEnum'.symm.trans hEnum)
  subst hEqBkts
  rw [hCanEq] at hbMem
  have hCov := List.all_eq_true.mp vb.family_complement L.toBucket hbMem
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_singleton, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_map] at hCov
  rcases hCov with ⟨c, rfl, bktDP, hbktMem, hbktEq⟩ | hEx
  · exact DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.d2_bucket_partition_excluded
      (bundles := [vb.unifiedCert]) (expectedBkts := [L.toBucket])
      (by
        unfold DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2BundlePartition
        simp only [List.all_eq_true, List.any_eq_true, List.mem_singleton, List.contains_eq_mem,
          decide_eq_true_eq, List.mem_map]
        intro b hb; subst hb
        exact ⟨vb.unifiedCert, rfl, ⟨bktDP, hbktMem, hbktEq⟩⟩)
      (by simp [vb.check_bundle])
      (List.mem_singleton_self L.toBucket)
      (fun c' hc' bktDP' hbkt' heq' => by
        simp only [List.mem_singleton] at hc'; subst hc'
        have hex : ∃ i, ∃ (_ : i < vb.unifiedCert.bucketDPs.size),
            vb.unifiedCert.bucketDPs[i] = bktDP' :=
          Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hbkt')
        let bi' := hex.choose
        have hbi' : bi' < vb.unifiedCert.bucketDPs.size := hex.choose_spec.choose
        have hget' : vb.unifiedCert.bucketDPs[bi'] = bktDP' := hex.choose_spec.choose_spec
        have hbiA' : bi' < cert.activeBkts.size := by rw [← vb.bucketDPs_size]; exact hbi'
        have hbDP' : vb.unifiedCert.bucketDPs.getD bi' defaultBucketDP = bktDP' := by
          rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.array_getD_eq_getElem _ hbi' defaultBucketDP, hget']
        let trace := extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd
        have hGO' := k302_genOracle_of_closure (hClosure vb) bridge S hCan bi' hbiA'
          (by rw [hbDP']; exact heq')
        exact DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.d2BucketRealization_of_cover hT vb.check_bundle hbkt'
          (hbDP' ▸ DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2PhysicalBinding_of_generated_cert trace hGO'.choose
            (Classical.choice hGO'.choose_spec)))
  · exact hNotExcl hEx

/-- **O(1) Shard-Level Single-Bundle Closure**: extracts `payloads[idx]` from an
accepted `SectorDP` payload array (`payloads.all (checkK302OnlineFromPayload oracle) = true`)
in O(1) without unfolding payload literals and invokes `d2_adjacent_bundle_payload_closed`. -/
theorem d2_adjacent_shard_bundle_closed
    {oracle : OnlineK2Oracle} {payloads : Array Payload}
    (hShard : payloads.all (checkK302OnlineFromPayload oracle) = true)
    (idx : Nat) (hidx : idx < payloads.size)
    {p : Payload} (heq : payloads[idx] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB15_18 : D.B ∈ ({15, 16, 17, 18} : Finset ℕ))
    {e1Flag : Bool}
    (he1 : singleEarCount D = if e1Flag then 1 else 0)
    (hClean1718 : (D.B = 17 ∨ D.B = 18) → CleanSingleEarLayout D)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B)
    (hE1 : cert.hd.e1f = if e1Flag then 1 else 0)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList)
    (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMax : 0 < cert.hd.gmm →
      cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D)
    (hClosure : ∀ (vb : K302VerifiedBundle cert),
      let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
      let hCore := coreBlockCover_of_cover D hT ha0
      let hBnd := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
      K302BundleOracleClosure D hT hReg hCore hPockets hBnd cert vb hN hB
        (by rw [hE1]; cases e1Flag <;> rfl)
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans
          (hgMaxCore_of_bound D hgMaxCore s hs))
        (fun s hs => (physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgMaxTip s hs))
        hC4 hC6
        (fun h3 => hMinMaxSite_of_core_or_tip D hT hCore hBnd hMinMax (by omega)))
    (hExcl : ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let hReg := regimeD2_of_m30_d2 D hT hm30 hd2
      let hCore := coreBlockCover_of_cover D hT ha0
      let hBnd := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
      trace'.layout.toBucket.isCanonical = true →
      trace'.layout.toBucket ∈ cert.exclBkts → False) :
    False :=
  d2_adjacent_bundle_payload_closed
    (DiskCovering.N30.Lower.Residual.Bridges.ShardExtract.extract_array_all_eq hShard idx hidx heq)
    hDec hCert D hT hm30 hd2 bridge ha0 hPockets hB15_18 he1 hClean1718
    hN hB hE1 hPairMem hgMaxCore hgMaxTip hC4 hC6 hMinMax hClosure hExcl

/-- **Mirror-Only `d2Mirror12` Single-Call Payload Closure (`12` bundles)**:
closes ANY of the `12` mirror-only `d = 2` bundles (`isMirrorOnlyExcl = true`,
whose `cert.exclBkts` contains ONLY `gX > gY` buckets) with **no mirror-exclusion
assumption**! Uses `exists_reflected_canonical_gX_le_gY` (`reflectCover`) to reflect
`D` whenever `gX > gY`, automatically guaranteeing `L'.toBucket ∉ cert.exclBkts`. -/
theorem d2_adjacent_mirror_payload_closed
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK302OnlineFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert)
    (hMirrorOnly : ∀ b ∈ cert.exclBkts, (toCovBucket b).isCanonical = false)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB15_18 : D.B ∈ ({15, 16, 17, 18} : Finset ℕ))
    {e1Flag : Bool}
    (he1 : singleEarCount D = if e1Flag then 1 else 0)
    (hClean1718 : (D.B = 17 ∨ D.B = 18) → CleanSingleEarLayout D)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B)
    (hE1 : cert.hd.e1f = if e1Flag then 1 else 0)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList)
    (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMax : 0 < cert.hd.gmm →
      cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D)
    (hClosure : ∀ (isRefl : Bool),
      let D' := optReflectCover isRefl D
      let hT' := optReflectCover_residualTarget isRefl D hT
      let hm30' : D'.m = 30 := (optReflectCover_m isRefl D).trans hm30
      let hd2' : deepCount D' = 2 := (optReflectCover_deepCount isRefl D).trans hd2
      let ha0' : attachedLeafCount D' = 0 := (optReflectCover_attachedLeafCount isRefl D hT.1).trans ha0
      let hPockets' := optReflectCover_pockets isRefl D hPockets
      let hBnd0 := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
      let hBnd' := optReflectCover_d2OuterBoundaryRegime isRefl D hT.1 hBnd0
      let hB' : cert.hd.B = D'.B := hB.trans (optReflectCover_B isRefl D).symm
      let hgC' : maxCoreFanDegree D' + (if e1Flag then 1 else 0) ≤ cert.hd.gmc := by
        rw [optReflectCover_maxCoreFanDegree isRefl D hT.1]; exact hgMaxCore
      let hgT' : ∀ s ∈ pureShellSites D', fanDegree D' s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt := by
        intro s hs
        cases isRefl with
        | false => exact hgMaxTip s hs
        | true =>
          rw [reflectCover_fanDegree D hT.1]
          exact hgMaxTip s (by rwa [← reflectCover_pureShellSites D])
      let hC4' : cert.hd.ac4 = false → singlePocketCount D' = 0 := by
        rw [optReflectCover_singlePocketCount]; exact hC4
      let hC6' : cert.hd.ac6 = false → doublePocketCount D' = 0 := by
        rw [optReflectCover_doublePocketCount]; exact hC6
      let hMM' : 0 < cert.hd.gmm → cert.hd.gmm ≤ maxCoreFanDegree D' ∨ cert.hd.gmm ≤ maxTipFanDegree D' := by
        rw [optReflectCover_maxCoreFanDegree isRefl D hT.1, optReflectCover_maxTipFanDegree isRefl D hT.1]
        exact hMinMax
      ∀ (vb : K302VerifiedBundle cert),
        let hReg' := regimeD2_of_m30_d2 D' hT' hm30' hd2'
        let hCore' := coreBlockCover_of_cover D' hT' ha0'
        K302BundleOracleClosure D' hT' hReg' hCore' hPockets' hBnd' cert vb hN hB'
          (by rw [hE1]; cases e1Flag <;> rfl)
          (fun s hs => (physicalEffFan_le_fan_add D' hT' hCore' hBnd' s).trans
            (hgMaxCore_of_bound D' hgC' s hs))
          (fun s hs => (physicalEffFan_le_fan_add D' hT' hCore' hBnd' s).trans (hgT' s hs))
          hC4' hC6'
          (fun h3 => hMinMaxSite_of_core_or_tip D' hT' hCore' hBnd' hMM' (by omega))) :
    False := by
  let hBnd0 := d2OuterBoundaryRegime_of_B15_18 D hT hB15_18 e1Flag he1 hClean1718
  obtain ⟨isRefl, bridge', S', hCan', hgXY', hPair'⟩ :=
    exists_reflected_canonical_gX_le_gY D hT hm30 hd2 bridge ha0 hPockets hBnd0
  let D' := optReflectCover isRefl D
  let hT' := optReflectCover_residualTarget isRefl D hT
  let hm30' : D'.m = 30 := (optReflectCover_m isRefl D).trans hm30
  let hd2' : deepCount D' = 2 := (optReflectCover_deepCount isRefl D).trans hd2
  let ha0' : attachedLeafCount D' = 0 := (optReflectCover_attachedLeafCount isRefl D hT.1).trans ha0
  let hPockets' := optReflectCover_pockets isRefl D hPockets
  let hBnd' := optReflectCover_d2OuterBoundaryRegime isRefl D hT.1 hBnd0
  have hNotExcl :
      (physicalD2SectorLayout_of_data D' hT' (regimeD2_of_m30_d2 D' hT' hm30' hd2')
        S' (coreBlockCover_of_cover D' hT' ha0') hPockets' hBnd').toBucket ∉ cert.exclBkts := by
    intro hMem
    have hF := hMirrorOnly _ hMem
    simp only [toCovBucket, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket.isCanonical] at hF
    exact (decide_eq_false_iff_not.mp hF) hgXY'
  exact d2_single_verified_bundle_refute_at_data hPayload hDec hCert D' hT' hm30' hd2' S' ha0'
    hPockets' hBnd' hN (hB.trans (optReflectCover_B isRefl D).symm) hE1 hCan'
    (by dsimp only [PhysicalD2SectorLayout.toBucket] at hPair'; rwa [hPair'])
    (by rw [optReflectCover_maxCoreFanDegree isRefl D hT.1]; exact hgMaxCore)
    (fun s hs => by
      cases isRefl with
      | false => exact hgMaxTip s hs
      | true =>
        rw [reflectCover_fanDegree D hT.1]
        exact hgMaxTip s (by rwa [← reflectCover_pureShellSites D]))
    (by rw [optReflectCover_singlePocketCount]; exact hC4)
    (by rw [optReflectCover_doublePocketCount]; exact hC6)
    (by rw [optReflectCover_maxCoreFanDegree isRefl D hT.1, optReflectCover_maxTipFanDegree isRefl D hT.1]; exact hMinMax)
    hNotExcl (hClosure isRefl)

/-- **Split-Pair `d2Split33` Multi-Bundle Closure (`13` pairs / `33` bundles / `1,551`
canonical buckets)**:
given ANY split-pair specification `sp ∈ ActivePartitionTable.d2Split33Table`
(`B = 17, e1 = 0, gMax = 3, gMinMax = 3, allowC4 = true, allowC6 = false`) and its
`sp.bundleIdxs.length` (`2` or `3`) verified `CompactStream.Payload`s whose decoded
certificates own `selectOwned reqCanon sp.owners p`, closes EVERY competitor `D`
matching `(sp.a0, sp.a1)` via `exists_reflected_canonical_gX_le_gY` +
`ActivePartitionTable.checkD2SplitPairExact_sound` + `ActivePartitionTable.d2Split33_1551_exact_ok`. -/
theorem d2_adjacent_split_pair_payload_closed
    {oracle : OnlineK2Oracle}
    (sp : D2SplitPairPartition)
    (hSpMem : sp ∈ d2Split33Table)
    (payloads : List Payload)
    (hLen : payloads.length = sp.bundleIdxs.length)
    (hPayloads : ∀ p ∈ payloads, checkK302OnlineFromPayload oracle p = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB17 : D.B = 17)
    (he1 : singleEarCount D = 0)
    (hClean17 : CleanSingleEarLayout D)
    (hPairEq :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) = (sp.a0, sp.a1))
    (hgMaxCore : maxCoreFanDegree D ≤ 3)
    (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s ≤ 3)
    (hC6 : doublePocketCount D = 0)
    (hMinMax : 3 ≤ maxCoreFanDegree D ∨ 3 ≤ maxTipFanDegree D)
    (hParts :
      let reqCanon :=
        (DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets [(sp.a0, sp.a1)] 17 3 3 3 1 0 0).filter
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket.isCanonical
      ∀ (p : Nat) (hp : p < sp.bundleIdxs.length),
        ∃ (data : Array Int) (cert : K302FullCert),
          (payloads[p]'(by omega)).decode = some data ∧
          decodeK302FullCert data = some cert ∧
          cert.hd.nTarget = 30 ∧
          cert.hd.B = 17 ∧
          cert.hd.e1f = 0 ∧
          cert.hd.gmc = 3 ∧
          cert.hd.gmt = 3 ∧
          cert.hd.gmm = 3 ∧
          cert.hd.ac4 = true ∧
          cert.hd.ac6 = false ∧
          (sp.a0, sp.a1) ∈ cert.aPairs.toList ∧
          (∀ b ∈ selectOwned reqCanon sp.owners p, ofCovBucket b ∉ cert.exclBkts) ∧
          (∀ (isRefl : Bool),
            let D' := optReflectCover isRefl D
            let hT' := optReflectCover_residualTarget isRefl D hT
            let hm30' : D'.m = 30 := (optReflectCover_m isRefl D).trans hm30
            let hd2' : deepCount D' = 2 := (optReflectCover_deepCount isRefl D).trans hd2
            let ha0' : attachedLeafCount D' = 0 := (optReflectCover_attachedLeafCount isRefl D hT.1).trans ha0
            let hPockets' := optReflectCover_pockets isRefl D hPockets
            let hBnd0 := d2OuterBoundaryRegime_of_cleanSingleEarLayout D hClean17 false he1
            let hBnd' := optReflectCover_d2OuterBoundaryRegime isRefl D hT.1 hBnd0
            ∀ (vb : K302VerifiedBundle cert),
              let hReg' := regimeD2_of_m30_d2 D' hT' hm30' hd2'
              let hCore' := coreBlockCover_of_cover D' hT' ha0'
              ∀ (hN : cert.hd.nTarget = 30) (hB' : cert.hd.B = D'.B)
                (hE1B : (cert.hd.e1f != 0) = false)
                (hgC : ∀ s ∈ deepShellSites D', physicalEffFan D' hT' hCore' hBnd' s ≤ cert.hd.gmc)
                (hgT : ∀ s ∈ pureShellSites D', physicalEffFan D' hT' hCore' hBnd' s ≤ cert.hd.gmt)
                (hC4' : cert.hd.ac4 = false → singlePocketCount D' = 0)
                (hC6' : cert.hd.ac6 = false → doublePocketCount D' = 0)
                (hMM' : 3 ≤ cert.hd.gmm → ∃ s ∈ ShellSites D',
                  cert.hd.gmm ≤ physicalEffFan D' hT' hCore' hBnd' s),
                Nonempty (K302BundleOracleClosure D' hT' hReg' hCore' hPockets' hBnd' cert vb hN hB' hE1B
                  hgC hgT hC4' hC6' hMM'))) :
    False := by
  let hBnd0 := d2OuterBoundaryRegime_of_cleanSingleEarLayout D hClean17 false he1
  obtain ⟨isRefl, bridge', S', hCan', hgXY', hPair'⟩ :=
    exists_reflected_canonical_gX_le_gY D hT hm30 hd2 bridge ha0 hPockets hBnd0
  have hPairSp : (S'.a0, S'.a1) = (sp.a0, sp.a1) := hPair'.trans hPairEq
  have hSpExact : checkD2SplitPairExact sp = true :=
    List.all_eq_true.mp d2Split33_1551_exact_ok.2.2.2 sp hSpMem
  have hSpSum : sp.a0 + sp.a1 ≤ 11 := by
    have : d2Split33Table.all (fun s => decide (s.a0 + s.a1 ≤ 11)) = true := by decide +kernel
    exact decide_eq_true_eq.mp (List.all_eq_true.mp this sp hSpMem)
  have hSpOrd : sp.a0 ≤ sp.a1 := by
    have : d2Split33Table.all (fun s => decide (s.a0 ≤ s.a1)) = true := by decide +kernel
    exact decide_eq_true_eq.mp (List.all_eq_true.mp this sp hSpMem)
  let D' := optReflectCover isRefl D
  let hT' := optReflectCover_residualTarget isRefl D hT
  let hm30' : D'.m = 30 := (optReflectCover_m isRefl D).trans hm30
  let hd2' : deepCount D' = 2 := (optReflectCover_deepCount isRefl D).trans hd2
  let ha0' : attachedLeafCount D' = 0 := (optReflectCover_attachedLeafCount isRefl D hT.1).trans ha0
  let hReg' := regimeD2_of_m30_d2 D' hT' hm30' hd2'
  let hCore' := coreBlockCover_of_cover D' hT' ha0'
  let hPockets' := optReflectCover_pockets isRefl D hPockets
  let hBnd' := optReflectCover_d2OuterBoundaryRegime isRefl D hT.1 hBnd0
  have hB' : D'.B = 17 := (optReflectCover_B isRefl D).trans hB17
  have hgC' : maxCoreFanDegree D' + (if false then 1 else 0) ≤ 3 := by
    rw [optReflectCover_maxCoreFanDegree isRefl D hT.1]; simpa using hgMaxCore
  have hgT' : ∀ s ∈ pureShellSites D', fanDegree D' s + (if false then 1 else 0) ≤ 3 := by
    intro s hs
    cases isRefl with
    | false => simpa using hgMaxTip s hs
    | true =>
      rw [reflectCover_fanDegree D hT.1]
      simpa using hgMaxTip s (by rwa [← reflectCover_pureShellSites D])
  have hC6' : doublePocketCount D' = 0 := (optReflectCover_doublePocketCount isRefl D).trans hC6
  have hMM' : 0 < 3 → 3 ≤ maxCoreFanDegree D' ∨ 3 ≤ maxTipFanDegree D' := fun _ => by
    rw [optReflectCover_maxCoreFanDegree isRefl D hT.1, optReflectCover_maxTipFanDegree isRefl D hT.1]
    exact hMinMax
  let L' := physicalD2SectorLayout_of_data D' hT' hReg' S' hCore' hPockets' hBnd'
  have hCanEq : L'.toBucket.canonicalize = L'.toBucket :=
    DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2Bucket_canonicalize_of_isCanonical hCan'
  have hPairsLe : ∀ p ∈ (#[(sp.a0, sp.a1)] : Array (Nat × Nat)).toList, p.1 + p.2 ≤ 30 - D'.B - 2 := by
    intro p hp
    have hp' : p = (sp.a0, sp.a1) := by simpa using hp
    subst hp'; omega
  have hPairCan : (L'.toBucket.canonicalize.a0, L'.toBucket.canonicalize.a1) ∈
      (#[(sp.a0, sp.a1)] : Array (Nat × Nat)).toList := by
    rw [hCanEq]; change (S'.a0, S'.a1) ∈ [(sp.a0, sp.a1)]; simp [hPairSp]
  have hMMBkt := bucket_hMinMax_of_site_w D' hT' hReg' S' hCore' hPockets' hBnd'
    (fun s hs => (physicalEffFan_le_fan_add D' hT' hCore' hBnd' s).trans
      (hgMaxCore_of_bound D' hgC' s hs))
    (fun s hs => (physicalEffFan_le_fan_add D' hT' hCore' hBnd' s).trans (hgT' s hs))
    (hMinMaxSite_of_core_or_tip D' hT' hCore' hBnd' hMM')
  obtain ⟨bkts', hEnum', hbMem⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.dataLayout_bucket_mem_enumerateD2Buckets
    (allowC4 := true) (allowC6 := false)
    D' hT' hReg' S' hCore' hPockets' hBnd' hPairsLe hPairCan
    (hgMaxCore_of_bound D' hgC') hgT' (fun h => Bool.noConfusion h) (fun _ => hC6') hMMBkt
  rw [hCanEq] at hbMem
  rw [hB'] at hEnum'
  have hbCovMem : toCovBucket L'.toBucket ∈
      DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets [(sp.a0, sp.a1)] 17 3 3 3 1 0 0 :=
    (mem_activePartition_enumerateD2Buckets_iff (aPairs := [(sp.a0, sp.a1)])
      (B := 17) (gMaxCore := 3) (gMaxTip := 3) (gMinMax := 3)
      (allowC4 := 1) (allowC6 := 0) (e1Flag := 0)
      (by intro p hp; simp at hp; subst hp; exact hSpOrd) hEnum' L'.toBucket).mp hbMem
  have hbCanonMem : toCovBucket L'.toBucket ∈
      (DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets [(sp.a0, sp.a1)] 17 3 3 3 1 0 0).filter
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket.isCanonical :=
    List.mem_filter.mpr ⟨hbCovMem, by
      simp only [toCovBucket, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket.isCanonical]
      exact decide_eq_true hgXY'⟩
  obtain ⟨p, hp, hOwned⟩ := checkD2SplitPairExact_sound hSpExact (toCovBucket L'.toBucket) hbCanonMem
  obtain ⟨data, cert, hDec, hCert, hN, hB17c, hE1c, hgmc, hgmt, hgmm, hac4, hac6, hPairC,
      hNotExclOwned, hClosP⟩ := hParts p hp
  have hPayP : checkK302OnlineFromPayload oracle (payloads[p]'(by omega)) = true :=
    hPayloads _ (List.getElem_mem _)
  have hNotExclL' : L'.toBucket ∉ cert.exclBkts := by
    have h1 := hNotExclOwned (toCovBucket L'.toBucket) hOwned
    rwa [ofCovBucket_toCovBucket] at h1
  exact d2_single_verified_bundle_refute_at_data hPayP hDec hCert D' hT' hm30' hd2' S' ha0'
    hPockets' hBnd' hN (hB17c.trans hB'.symm) hE1c hCan'
    (by rw [hPairSp]; exact hPairC)
    (by rw [hgmc]; exact hgC')
    (by rw [hgmt]; exact hgT')
    (fun h => by rw [hac4] at h; cases h)
    (fun _ => hC6')
    (by rw [hgmm]; exact hMM')
    hNotExclL'
    (fun vb => Classical.choice (hClosP isRefl vb hN (hB17c.trans hB'.symm) (by rw [hE1c]; rfl) _ _ _ _ _))

/-- **All-`13`-Pair `d2Split33` Family Closure (`33` bundles / `1,551` canonical buckets)**:
dispatches ANY competitor `D` in `B = 17, e1 = 0, g = 3, c1 ≥ 1, c2 = 0` whose
canonical sector-pair `(min S.a0 S.a1, max S.a0 S.a1)` lies in the `13` legal pairs
directly to its unique split-pair entry `sp ∈ d2Split33Table` and invokes
`d2_adjacent_split_pair_payload_closed`. -/
theorem d2_adjacent_split33_all_pairs_payload_closed
    {oracle : OnlineK2Oracle}
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    (bridge : TwoDeepBridge D)
    (ha0 : attachedLeafCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    (hB17 : D.B = 17)
    (he1 : singleEarCount D = 0)
    (hClean17 : CleanSingleEarLayout D)
    (hPairMem13 :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈
        ([(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)] :
          List (Nat × Nat)))
    (hgMaxCore : maxCoreFanDegree D ≤ 3)
    (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s ≤ 3)
    (hC6 : doublePocketCount D = 0)
    (hMinMax : 3 ≤ maxCoreFanDegree D ∨ 3 ≤ maxTipFanDegree D)
    (hAssign : ∀ sp ∈ d2Split33Table,
      ∃ (payloads : List Payload) (hLen : payloads.length = sp.bundleIdxs.length),
        (∀ p ∈ payloads, checkK302OnlineFromPayload oracle p = true) ∧
        let reqCanon :=
          (DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumerateD2Buckets [(sp.a0, sp.a1)] 17 3 3 3 1 0 0).filter
            DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket.isCanonical
        ∀ (p : Nat) (hp : p < sp.bundleIdxs.length),
          ∃ (data : Array Int) (cert : K302FullCert),
            (payloads[p]'(by omega)).decode = some data ∧
            decodeK302FullCert data = some cert ∧
            cert.hd.nTarget = 30 ∧ cert.hd.B = 17 ∧ cert.hd.e1f = 0 ∧
            cert.hd.gmc = 3 ∧ cert.hd.gmt = 3 ∧ cert.hd.gmm = 3 ∧
            cert.hd.ac4 = true ∧ cert.hd.ac6 = false ∧
            (sp.a0, sp.a1) ∈ cert.aPairs.toList ∧
            (∀ b ∈ selectOwned reqCanon sp.owners p, ofCovBucket b ∉ cert.exclBkts) ∧
            (∀ (isRefl : Bool),
              let D' := optReflectCover isRefl D
              let hT' := optReflectCover_residualTarget isRefl D hT
              let hm30' : D'.m = 30 := (optReflectCover_m isRefl D).trans hm30
              let hd2' : deepCount D' = 2 := (optReflectCover_deepCount isRefl D).trans hd2
              let ha0' : attachedLeafCount D' = 0 := (optReflectCover_attachedLeafCount isRefl D hT.1).trans ha0
              let hPockets' := optReflectCover_pockets isRefl D hPockets
              let hBnd0 := d2OuterBoundaryRegime_of_cleanSingleEarLayout D hClean17 false he1
              let hBnd' := optReflectCover_d2OuterBoundaryRegime isRefl D hT.1 hBnd0
              ∀ (vb : K302VerifiedBundle cert),
                let hReg' := regimeD2_of_m30_d2 D' hT' hm30' hd2'
                let hCore' := coreBlockCover_of_cover D' hT' ha0'
                ∀ (hN : cert.hd.nTarget = 30) (hB' : cert.hd.B = D'.B)
                  (hE1B : (cert.hd.e1f != 0) = false)
                  (hgC : ∀ s ∈ deepShellSites D', physicalEffFan D' hT' hCore' hBnd' s ≤ cert.hd.gmc)
                  (hgT : ∀ s ∈ pureShellSites D', physicalEffFan D' hT' hCore' hBnd' s ≤ cert.hd.gmt)
                  (hC4' : cert.hd.ac4 = false → singlePocketCount D' = 0)
                  (hC6' : cert.hd.ac6 = false → doublePocketCount D' = 0)
                  (hMM' : 3 ≤ cert.hd.gmm → ∃ s ∈ ShellSites D',
                    cert.hd.gmm ≤ physicalEffFan D' hT' hCore' hBnd' s),
                  Nonempty (K302BundleOracleClosure D' hT' hReg' hCore' hPockets' hBnd' cert vb hN hB' hE1B
                    hgC hgT hC4' hC6' hMM'))) :
    False := by
  have hPairCov :
      ([(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)] :
        List (Nat × Nat)).all (fun pr =>
          d2Split33Table.any (fun sp => (sp.a0, sp.a1) == pr)) = true := by
    decide +kernel
  have hEx := List.any_eq_true.mp (List.all_eq_true.mp hPairCov _ hPairMem13)
  obtain ⟨sp, hSpMem, hSpEq⟩ := hEx
  obtain ⟨payloads, hLen, hPayloads, hParts⟩ := hAssign sp hSpMem
  exact d2_adjacent_split_pair_payload_closed sp hSpMem payloads hLen hPayloads
    D hT hm30 hd2 bridge ha0 hPockets hB17 he1 hClean17
    (beq_iff_eq.mp hSpEq).symm hgMaxCore hgMaxTip hC6 hMinMax hParts

/-! ## Section 5: Non-Adjacent Two-Deep Zero-Bridge Exclusion (`K4` & Dispatch Interface) -/

/-- **Crisp Single-Line `NonAdjacentTwoDeep → False` Bridge via `K4` (`hNonAdjD2` Hook)**:
directly connects `TwoDeep.ForwardRealization.NonAdjacentTwoDeep D` (automatically supplying
`dddFaces D = ∅`, `ddsFaces D = ∅`, and `Disjoint (incidentFaces D N.d0) (incidentFaces D N.d1)`)
to `NonAdjacentTwoDeep.k4_zero_bridge_excluded`. -/
theorem nonAdjacentTwoDeep_excluded_via_k4
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (N : NonAdjacentTwoDeep D)
    (hZeroBridge :
      dddFaces D = ∅ → ddsFaces D = ∅ →
      Disjoint (incidentFaces D N.d0) (incidentFaces D N.d1) →
      ∃ (cert : DiskCovering.N30.Lower.Energy.FlowDuality.K4SliceCert),
        DiskCovering.N30.Lower.Energy.FlowDuality.checkK4Slice cert = true ∧
        ∃ (R : DiskCovering.N30.Lower.Residual.FlowDuality.Realization.K4PhysicalRealization D cert),
          ∀ ct, R.coreTuple = some ct → ct ∉ cert.exclCoreTuples) :
    False := by
  obtain ⟨cert, hchk, R, hNotExcl⟩ :=
    hZeroBridge N.ddd_empty N.dds_empty N.stars_disjoint
  exact N.k4_zero_bridge_excluded hT hchk R hNotExcl

/-- **`CompactStream.Payload`-Parameterized `NonAdjacentTwoDeep → False` Hook via
Online `K4` Bundle Payload**:
given ANY verified `K2VerifiedCache` and accepted `(bunPayload, potPayload)` pair
passing `Bridges.FlowDualityOnline.checkK4OnlineBundlePayload`, decodes slice `si`, verifies
`checkK4Slice (materializeK4SliceCert env pi1 entries) = true`, and passes
`dddFaces D = ∅ ∧ ddsFaces D = ∅` straight to the zero-bridge realization constructor. -/
theorem nonAdjacentTwoDeep_excluded_via_k4_payload
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (N : NonAdjacentTwoDeep D)
    {eval : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2EvaluatorSpec} {cache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache}
    (bunPayload potPayload : Payload)
    (hcache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2CacheVerified eval cache)
    (hok : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundlePayload cache bunPayload potPayload = true)
    {rawBun rawPot : Array Int} {bun : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4RawBundle}
    {pots : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4PotSlice}
    (hDecB : bunPayload.decode = some rawBun)
    (hDecP : potPayload.decode = some rawPot)
    (hBun : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle rawBun = some bun)
    (hPots : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot rawPot = some pots)
    (si : Nat) (hsi : si < bun.slices.size)
    (box : DomainBox)
    (hBox : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true)
    (hMem : extractDomainPoint D ∈ box)
    (hReal : ∀ (env : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv) (pi1 : Array Int)
        (entries : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry),
      let cert := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.materializeK4SliceCert env pi1 entries
      let sch := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.onlineAutomatonSchema env entries
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnvWF eval env →
      DiskCovering.N30.Lower.Energy.FlowDuality.checkK4Slice cert = true →
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4OnlineTransitionComplete cert sch env entries →
      DiskCovering.N30.Lower.Residual.FlowDuality.Realization.MatchesK4Family D cert →
      dddFaces D = ∅ → ddsFaces D = ∅ →
      ∃ (R : DiskCovering.N30.Lower.Residual.FlowDuality.Realization.K4PhysicalRealization D cert),
        ∀ ct, R.coreTuple = some ct → ct ∉ cert.exclCoreTuples) :
    False := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundlePayload at hok
  rw [hDecB, hDecP] at hok; dsimp only at hok
  rw [hBun, hPots] at hok; dsimp only at hok
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hSlOk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool cache bun
      (bun.slices.getD si default) (pots.getD si default) = true :=
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx_iff _ _).mp hok.2 si hsi
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool at hSlOk
  cases hinit : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceEnv cache bun
      (bun.slices.getD si default) (pots.getD si default) none with
  | none => rw [hinit] at hSlOk; cases hSlOk
  | some env =>
    rw [hinit] at hSlOk
    have hwf := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceEnv_wf hcache hinit).1
    obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ :=
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_checkK4Slice hwf hSlOk
    have hOnline := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv_complete hwf hSlOk hpi1 hentSpec
    have hBoxCert : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.checkK4SliceMatchesBox
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.materializeK4SliceCert env pi1 entries) box = true := by
      rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox hcache hinit box]
      exact hBox
    have hMatch := (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.matchesK4Family_of_domainBox D hT hchk hBoxCert hMem).1
    obtain ⟨R, hNotExcl⟩ :=
      hReal env pi1 entries hwf hchk hOnline hMatch N.ddd_empty N.dds_empty
    exact N.k4_zero_bridge_excluded hT hchk R hNotExcl

/-- Direct disjoint-star exclusion bridge for `NonAdjacentTwoDeep D` via any certified
`Frontend.IntervalChecks.deepStarRowsU30` row. -/
theorem nonAdjacentTwoDeep_excluded_via_disjoint_star_row
    (D : RadialStrictVoronoiCover 30 radius) (N : NonAdjacentTwoDeep D)
    {B e : ℕ} {duN duD : Int} {exDeg : ℕ}
    (hRow : (B, e, duN, duD, exDeg) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.deepStarRowsU30)
    (hcap : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.totalAreaDeficit D ≤ ((duN : ℝ) / (duD : ℝ)) * D.rho ^ 2)
    (hd0 : exDeg ≤ siteDegree D N.d0) (hd1 : exDeg ≤ siteDegree D N.d1) :
    False :=
  N.disjoint_star_row_excluded hRow hcap hd0 hd1

/-- **Full `d = 2` Dichotomy Closure**: combines `TwoDeep.ForwardRealization.twoDeepDecomposition_of_cover`
with an adjacent `TwoDeepBridge D` refutation and a `NonAdjacentTwoDeep D` refutation. -/
theorem d2_full_dichotomy_excluded
    (D : RadialStrictVoronoiCover 30 radius)
    (hd2 : deepCount D = 2)
    (hAdj : TwoDeepBridge D → False)
    (hNonAdj : NonAdjacentTwoDeep D → False) :
    False := by
  cases twoDeepDecomposition_of_cover D hd2 with
  | adjacent bridge => exact hAdj bridge
  | nonAdjacent sep => exact hNonAdj sep

end

end DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
