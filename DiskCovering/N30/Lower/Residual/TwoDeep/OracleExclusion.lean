module

public import DiskCovering.N30.Lower.Residual.TwoDeep.OracleCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace DiskCovering.N30.Lower.Residual.TwoDeep.OracleExclusion

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation (positiveTriangle directedEdges directed_edge_owners)
open DiskCovering.N30.Lower.Residual.Interface (M0 ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (deepCount mem_interiorSites_iff)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledNormRadius scaledPolarGap)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (GlobalDualWeights dualFaceWeight dualBoundaryWeight ownerPrev ownerStep)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (ShellSites ShellSites_subset_interior shellBoundaryEdges fanDegree singleEarCount quadCapCount attachedLeafCount pureShellSites deepShellSites singlePocketCount doublePocketCount RegimeD2)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (maxCoreFanDegree maxTipFanDegree)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (D2SplitPairPartition d2Split33Table d2Split33_1551_exact_ok checkD2SplitPairExact_sound selectOwned)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition (coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (outsideFace_directedEdges CoreBlockCover extractCentralPatchData supIdx owner_supIdx)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier (blockEarDelta D2Bucket D2BundleCert D2CutOption D2JoinSpec checkD2BundlePartition hasSecTag hasTieC6Ie hasKeepO3Gb IsSubseq)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (TwoDeepBridge)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization (TwoDeepSectorData enumerateD2Buckets PhysicalD2SectorLayout evalD2StepReal evalD2EndpointFanReal D2CutPlacement attachCutAt)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction (D2StepGeometry extractStepGeo0 extractStepGeo1 stepGeo_partition_and_centralFaces D2OuterBoundaryRegime extractSingleEarCutData physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data D2GeneratedTransitionsContain D2OracleMatchesPhysical)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec (D2OuterLabel D2VertLabel D2SoTag D2EdgeLabel D2IeLabel D2SiteSig D2SymFace D2SymBnd D2OutOpt mkOutOpt D2StepState D2EndState D2DagNode D2StepChoice D2SymStepSpec D2DualTable d2XyOn M0Q svOf oBetween o3Label soKey portFanOL portFanOR c2IeKey c4IeKey c6IeKey buildD2SooFan buildD2PortFanSpec buildD2BaseSddFaces buildD2BasePiAngleNum buildD2StepSpec walkNode walkStepSpec walkPrefixL walkPrefixE stepHasH3 stepFirstOut stepRimCoreEntry stepRimEntries stepRimEntries_length stepRimEntries_get0 stepIeLabel physicalEffFan physGNxt0 physCh0 physGNxt1 physCh1 extractStepRimData0 extractStepRimData1 physSingleEarCutPos physSingleEarCutPos_spec buildD2SooFan_spec buildD2SooFan_getElem walkNode_invariants_and_admissible walkNode_prevO_eq d2_rim_cycle_partition d2_rim_outer_labels_exist d2_balanced_dual_weights_exist d2_physical_telescoping_partition_of_data normSq normSq_symm evalD2StepReal_none_eq evalD2StepReal_some_eq evalD2EndpointFanReal_some_eq attachCutAt_map_sum_none attachCutAt_map_sum_some D2RimEntry activeGamEntries centralPatch_vertex_mem_shell cornerBaseLe cornerBaseLx cornerIlam directedEdges_of_pair exists_unique_rimIdx gamEq8CoeffsQ gamFirstSectorRadShiftQ gamFracQ gamPortArcLShiftQ gamPortRadShiftsQ gamSddShiftsQ gamSectorLShiftQ gamSoPortShiftsQ gamSoZeroPortShiftQ ownerStep_inj_lt physStepChoice rimCum_sector_offsets rimOff0 rimOff0_succ rimOff0_zero rimOff1 rimOff1_succ rimOff1_zero rim_boundary_cycle_coords singleEar_outer_fan_structure stepBlkOL)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline (array_getD_eq_getElem OnlineK2Oracle)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline (K302FullCert decodeK302FullCert Sig302 GamMeta302 D2BuilderState D2BuilderStateExt d2BuilderStateExt_refl d2BuilderStateExt_trans D2NdKey2 D2RawTrans D2RawFan TidChecked302 buildSooCost302 JoinAcc302 joinInnerStep302 buildOneBucket302 ceilRatS64_ge mkCheckedBucketDP302 shiftBucketDP shiftSectorTrans shiftEndpointFan shiftCutOption D2CertifiedK2Oracle302 d2_k2Oracle302_of_cover K302VerifiedBundle defaultBucketDP buildOneBucket302_wf_eq)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction (regimeD2_of_m30_d2 hgMaxCore_of_bound hMinMaxSite_of_core_or_tip optReflectCover optReflectCover_residualTarget optReflectCover_m optReflectCover_B optReflectCover_deepCount optReflectCover_attachedLeafCount optReflectCover_singlePocketCount optReflectCover_doublePocketCount optReflectCover_pockets optReflectCover_d2OuterBoundaryRegime optReflectCover_maxCoreFanDegree optReflectCover_maxTipFanDegree reflectCover_fanDegree reflectCover_pureShellSites exists_reflected_canonical_gX_le_gY toCovBucket ofCovBucket ofCovBucket_toCovBucket mem_activePartition_enumerateD2Buckets_iff K302PhysicalOracleAlignment)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring (twoDeepBridge_of_cover d2OuterBoundaryRegime_of_quadCap_zero K302StrongBundle dualTableOf302 mkVirtualBundleGeneratorComplete D2BuilderStateFullWF)
open scoped BigOperators Classical

open DiskCovering.N30.Lower.Residual.TwoDeep.OracleAlignment

open DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment

section Sec4C
variable {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hReg : RegimeD2 D}
  {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {hCore : CoreBlockCover D}
  {hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card}
  {e1Flag : Bool} {hBnd : D2OuterBoundaryRegime D e1Flag}
  {cert : K302FullCert} {sb : K302StrongBundle cert} {vb : K302VerifiedBundle cert}
  {bi : Nat} {hbi : bi < cert.activeBkts.size} {tid : Nat} {htid : tid < sb.tidArr.size}
  {tc : TidChecked302} {htc : sb.tidArr.getD tid none = some tc}
  {hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0} {e0 e1 : D2EndState}

local notation "_denR" => (cert.hd.den : ℝ)
local notation "_own" => D.boundary.owner
local notation "_gn0" => physGNxt0 D hT S hCore hBnd
local notation "_gn1" => physGNxt1 D hT S hCore hBnd
local notation "_ch0" => physCh0 D hT S hCore hPockets hBnd
local notation "_ch1" => physCh1 D hT S hCore hPockets hBnd
local notation "_uc" => vb.unifiedCert
local notation "_bkt" => bktAt cert bi
local notation "_dt" => dTOf sb tc hIlam
local notation "_pat" => patchOf D hT hCore
local notation "_eff" => physicalEffFan D hT hCore hBnd
local notation "_df" => dualFaceWeight
local notation "_db" => dualBoundaryWeight
local notation "_bef" => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace D
local notation "_dcb" => DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.dualCutBoundaryWeight
local notation "_sh" => shellBoundaryEdges D
local notation "_dj" => Finset.disjoint_left.mp
local notation "_ec" => extractSingleEarCutData D hT hCore _pat
local notation "_ac" => physSingleEarCutPos D hT hCore
local notation "_oK" => d2_k2Oracle302_of_cover
local notation "_tr0" => extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd
local notation "_ly0" => physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
local notation "_dp0" => vb.unifiedCert.bucketDPs.getD bi defaultBucketDP

variable {hSV : StrongVerifiedSpec sb vb}

private lemma _eff_cast {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D} {hCore : CoreBlockCover D} {e : Bool} (hB : D2OuterBoundaryRegime D e) (h : e = true) (s : Fin D.m) :
    physicalEffFan D hT hCore (h ▸ hB) s = physicalEffFan D hT hCore hB s := by
  subst h; rfl

private lemma _sum_ite_val {n : Nat} (k : Nat) (hk : k < n) (P : Prop) [Decidable P] (v : ℝ) :
    (∑ r : Fin n, if r.val = k ∧ P then v else 0) = if P then v else 0 := by
  by_cases hP : P
  · simp only [hP, and_true]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)
      (fun r _ hr => ite_eq_right (fun h => absurd (Fin.ext h) hr))
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp [hP]

set_option maxHeartbeats 600000 in
private theorem _bkt_om (hbi : bi < cert.activeBkts.size) (hSV : StrongVerifiedSpec sb vb) (hAux : checkK302AuxGuardsTight cert = true)

    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (hBktEq : (_dp0).bucket = (_tr0).layout.toBucket)
    (hgC : ∀ s ∈ deepShellSites D, _eff s ≤ cert.hd.gmc) (hgT : ∀ s ∈ pureShellSites D, _eff s ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0) (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMM : 3 ≤ cert.hd.gmm → ∃ s ∈ ShellSites D, cert.hd.gmm ≤ _eff s) :
    ∃ auto : D2GeneratedTransitionsContain _uc _dp0 _tr0, Nonempty (D2OracleMatchesPhysical D _uc _dp0 _tr0 auto) := by
  let tr := _tr0; let dp := _dp0; let b := _bkt; let P := _pat; let L := tr.layout; let g0 := extractStepGeo0 S hCore hPockets; let g1 := extractStepGeo1 S hCore hPockets
  have hBL : b = L.toBucket := (vb.bucketDPs_bucket bi hbi).symm.trans hBktEq
  obtain ⟨hEX, hEY, hWL0, hWL1, hE0E, hE1E⟩ := _eff_eq (D := D) (hT := hT) (hReg := hReg) (S := S) (hCore := hCore) (hPockets := hPockets) (hBnd := hBnd)
  have hPX0 : _eff bridge.pX = b.gX := hEX.trans (by rw [hBL]; rfl); have hPY0 : _eff bridge.pY = b.gY := hEY.trans (by rw [hBL]; rfl)
  have hPL0 : walkPrefixL S.a0 _gn0 _ch0 S.a0 = b.L0 := hWL0.trans (by rw [hBL]; rfl); have hPL1 : walkPrefixL S.a1 _gn1 _ch1 S.a1 = b.L1 := hWL1.trans (by rw [hBL]; rfl)
  have ha0E : S.a0 = b.a0 := by rw [hBL]; rfl
  have ha1E : S.a1 = b.a1 := by rw [hBL]; rfl
  have hET : (pureShellSites D).card = cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1 := by have := S.shellCount_eq_core_add_pure; have := hReg.2.2.2; omega
  have hNo := noAdjZeroCoreEdge_of_fc200_guard D hT hReg S hCore hPockets hBnd (sb := sb) hAux hN hB hE1 hgC hgT hC4 hC6
  have hKV : ∀ {u v : Fin D.m} {fD : D.Face} (g : D2StepGeometry D u v fD) (rm : DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.D2StepRimData D P u v fD g), match physStepChoice rm _eff with | .c2 => True | .c4 gT => cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt | .c6 _ gA gB => cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt := fun g rm => by
    unfold physStepChoice; cases hk : g.kind with | c2 => trivial | c4 => have h4 := g.c4_spec hk; have r4 := rm.c4_rim hk; exact ⟨by cases h : cert.hd.ac4 <;> [exact absurd (hC4 h) (Finset.card_pos.mpr ⟨g.oppApex, h4.1⟩).ne'; rfl], r4.1 ▸ DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.singlePocket_effFan_ge_one D hT S hCore hBnd h4.1, hgT rm.tipA (r4.1 ▸ (Finset.mem_filter.mp h4.1).1)⟩ | c6 d => obtain ⟨w', _, _, _, hD, _⟩ := g.c6_spec d hk; have r6 := rm.c6_rim d hk; exact ⟨by cases h : cert.hd.ac6 <;> [exact absurd (hC6 h) (Finset.card_pos.mpr ⟨{g.oppApex, w'}, hD⟩).ne'; rfl], hgT rm.tipA r6.1, hgT rm.tipB r6.2.1⟩
  have hGE0 : _gn0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ = b.gY := by unfold physGNxt0; rw [show (⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ : Fin S.a0).succ = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext (by dsimp; have := S.a0_ge_two; omega), S.core0_end]; exact hPY0
  have hGE1 : _gn1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ = b.gX := by unfold physGNxt1; rw [show (⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ : Fin S.a1).succ = ⟨S.a1, Nat.lt_succ_self S.a1⟩ from Fin.ext (by dsimp; have := S.a1_ge_two; omega), S.core1_end]; exact hPX0
  have hGI0 : ∀ r : Fin S.a0, r.val + 1 < S.a0 → _gn0 r ≤ cert.hd.gmc := fun r _ => by unfold physGNxt0; exact hgC _ (Finset.mem_filter.mpr ⟨S.core0_shell _, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 _).symm⟩)
  have hGI1 : ∀ r : Fin S.a1, r.val + 1 < S.a1 → _gn1 r ≤ cert.hd.gmc := fun r _ => by unfold physGNxt1; exact hgC _ (Finset.mem_filter.mpr ⟨S.core1_shell _, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 _).symm⟩)
  have hPC : L.pockets0.card + L.pockets1.card = (pureShellSites D).card := by rw [← Finset.card_union_of_disjoint L.pockets_disj, L.pockets_union]
  have hW0 : walkPrefixE S.a0 _ch0 S.a0 ≤ cert.hd.K - b.a0 - b.a1 := by have h1 := sb.hd_sum; have h2 := hPC; change (_ly0).pockets0.card + (_ly0).pockets1.card = _ at h2; have h3 := hET; rw [hE0E, ← ha0E, ← ha1E]; omega
  have hW1 : walkPrefixE S.a1 _ch1 S.a1 ≤ cert.hd.K - b.a0 - b.a1 := by have h1 := sb.hd_sum; have h2 := hPC; change (_ly0).pockets0.card + (_ly0).pockets1.card = _ at h2; have h3 := hET; rw [hE1E, ← ha0E, ← ha1E]; omega
  have hw0 := walkNode_invariants_and_admissible _uc bi b false S.a0 _gn0 _ch0 ha0E S.a0_ge_two hGE0 (fun r hr => hSV.unified_gmc_eq ▸ hGI0 r hr) (fun r => by have h := hKV (g0 r) (extractStepRimData0 D hT S hCore hPockets hBnd r); dsimp only [physCh0]; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]; cases hc : physStepChoice (extractStepRimData0 D hT S hCore hPockets hBnd r) _eff with | c2 => trivial | c4 _ => simp only [hc] at h ⊢; exact h | c6 _ _ _ => simp only [hc] at h ⊢; exact h) hPL0 (hSV.unified_K_eq ▸ hW0)
  have hw1 := walkNode_invariants_and_admissible _uc bi b true S.a1 _gn1 _ch1 ha1E S.a1_ge_two hGE1 (fun r hr => hSV.unified_gmc_eq ▸ hGI1 r hr) (fun r => by have h := hKV (g1 r) (extractStepRimData1 D hT S hCore hPockets hBnd r); dsimp only [physCh1]; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]; cases hc : physStepChoice (extractStepRimData1 D hT S hCore hPockets hBnd r) _eff with | c2 => trivial | c4 _ => simp only [hc] at h ⊢; exact h | c6 _ _ _ => simp only [hc] at h ⊢; exact h) hPL1 (hSV.unified_K_eq ▸ hW1)
  obtain ⟨stP, hPW, hSe, hXy, hTi, hK3, hH3, hE1P, hFc, hMF, _, hExF, hbbE⟩ := hSV.bkt_fullWF bi hbi
  obtain ⟨_, _, _, _, tc0, _, hbiM, htc0, hTS⟩ := sb.bkt_spec bi hbi
  have hH3S : ∀ {a : Nat} (cr : Fin (a + 1) → Fin D.m) (fd : Fin a → D.Face) (ic : Finset (Fin D.m)) (gn : Fin a → Nat) (ch : Fin a → D2StepChoice) (ps : Finset (Fin D.m)) (g : ∀ r : Fin a, D2StepGeometry D (cr r.castSucc) (cr r.succ) (fd r)) (rm : ∀ r : Fin a, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.D2StepRimData D P (cr r.castSucc) (cr r.succ) (fd r) (g r)),
      (∀ s ∈ ic, ∃ i : Fin (a + 1), 0 < i.val ∧ i.val < a ∧ cr i = s) → (∀ r : Fin a, r.val + 1 < a → gn r = _eff (cr r.succ)) → (∀ r : Fin a, ch r = physStepChoice (rm r) _eff) → ps = Finset.univ.biUnion (fun r => (g r).pocketSites) →
      3 ≤ cert.hd.gmm → ∀ s, (s ∈ ic ∨ s ∈ ps) → cert.hd.gmm ≤ _eff s → ∃ r : Fin a, stepHasH3 (_uc).gMinMax a gn ch r = true := fun {a} cr fd ic gn ch ps g rm hI hg hch hps hg3 s hM hge => by
    rcases hM with hI' | hP'
    · obtain ⟨i, h0, hl, rfl⟩ := hI s hI'; refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      unfold stepHasH3; rw [hSV.unified_gmm_eq]; have hlt' : (⟨i.val - 1, by omega⟩ : Fin a).val + 1 < a := by dsimp; omega
      rw [decide_eq_true hg3, decide_eq_true hlt', hg _ hlt', show (⟨i.val - 1, by omega⟩ : Fin a).succ = i from Fin.ext (by dsimp; omega), decide_eq_true hge]; rfl
    · rw [hps] at hP'; obtain ⟨rr, _, hsr⟩ := Finset.mem_biUnion.mp hP'; refine ⟨rr, ?_⟩; unfold stepHasH3; rw [hSV.unified_gmm_eq, hch rr]; unfold physStepChoice; cases hk : (g rr).kind with
      | c2 => rw [((g rr).c2_spec hk).2.1] at hsr; cases hsr
      | c4 => rw [((g rr).c4_spec hk).2.1, Finset.mem_singleton] at hsr; rw [((rm rr).c4_rim hk).1]; simp [hg3, hsr ▸ hge]
      | c6 d => rw [((rm rr).c6_rim d hk).2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hsr; rcases hsr with rfl | rfl <;> simp [hge, hg3]
  have hH3D : 3 ≤ cert.hd.gmm → cert.hd.gmm ≤ b.gX ∨ cert.hd.gmm ≤ b.gY ∨ hw0.2.1.choose.h3Cur = true ∨ hw1.2.1.choose.h3Cur = true := fun hg3 => by
    obtain ⟨s, hs, hge⟩ := hMM hg3; rw [S.shellSites_eq_union.1, ← L.pockets_union] at hs; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with (((rfl | rfl) | h) | h) | (h | h)
    · exact Or.inl (hPX0 ▸ hge)
    · exact Or.inr (Or.inl (hPY0 ▸ hge))
    · exact Or.inr (Or.inr (Or.inl (hw0.2.1.choose_spec.2.2.2.2.mpr (hH3S S.core0 _ S.internalCore0 _gn0 _ch0 L.pockets0 g0 (extractStepRimData0 D hT S hCore hPockets hBnd) (fun _ h => by obtain ⟨i, f, rfl⟩ := Finset.mem_image.mp h; exact ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, rfl⟩) (fun _ _ => rfl) (fun _ => rfl) rfl hg3 s (Or.inl h) hge))))
    · exact Or.inr (Or.inr (Or.inr (hw1.2.1.choose_spec.2.2.2.2.mpr (hH3S S.core1 _ S.internalCore1 _gn1 _ch1 L.pockets1 g1 (extractStepRimData1 D hT S hCore hPockets hBnd) (fun _ h => by obtain ⟨i, f, rfl⟩ := Finset.mem_image.mp h; exact ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, rfl⟩) (fun _ _ => rfl) (fun _ => rfl) rfl hg3 s (Or.inl h) hge))))
    · exact Or.inr (Or.inr (Or.inl (hw0.2.1.choose_spec.2.2.2.2.mpr (hH3S S.core0 _ S.internalCore0 _gn0 _ch0 L.pockets0 g0 (extractStepRimData0 D hT S hCore hPockets hBnd) (fun _ h => by obtain ⟨i, f, rfl⟩ := Finset.mem_image.mp h; exact ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, rfl⟩) (fun _ _ => rfl) (fun _ => rfl) rfl hg3 s (Or.inr h) hge))))
    · exact Or.inr (Or.inr (Or.inr (hw1.2.1.choose_spec.2.2.2.2.mpr (hH3S S.core1 _ S.internalCore1 _gn1 _ch1 L.pockets1 g1 (extractStepRimData1 D hT S hCore hPockets hBnd) (fun _ h => by obtain ⟨i, f, rfl⟩ := Finset.mem_image.mp h; exact ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, rfl⟩) (fun _ _ => rfl) (fun _ => rfl) rfl hg3 s (Or.inr h) hge))))
  have hIl : ∀ i < tc0.rtb.ilamA.size, 0 ≤ tc0.rtb.ilamA.getD i 0 := hTS.ilam_nonneg
  have hK' : (_uc).K = cert.hd.nTarget - cert.hd.B - 2 := hSV.unified_K_eq.trans (by have := sb.hd_sum; omega)
  have hExB : ∀ (b0 : D2Bucket) (h0 : S.a0 = b0.a0) (h1 : S.a1 = b0.a1) (hbg : b0 = cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
      (hX0 : _eff bridge.pX = b0.gX) (hY0 : _eff bridge.pY = b0.gY)
      (hL0 : walkPrefixL S.a0 _gn0 _ch0 S.a0 = b0.L0) (hL1 : walkPrefixL S.a1 _gn1 _ch1 S.a1 = b0.L1)
      (hW0' : walkPrefixE S.a0 _ch0 S.a0 ≤ cert.hd.K - b0.a0 - b0.a1) (hW1' : walkPrefixE S.a1 _ch1 S.a1 ≤ cert.hd.K - b0.a0 - b0.a1)
      (hGE0' : _gn0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ = b0.gY) (hGE1' : _gn1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ = b0.gX)
      (hAd0 : ∀ r : Fin S.a0, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.d2StepAdmissible _uc b0 false (walkNode _uc bi b0 false S.a0 _gn0 _ch0 r.val (Nat.le_of_lt r.isLt)) (_gn0 r) (_ch0 r))
      (hAd1 : ∀ r : Fin S.a1, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.d2StepAdmissible _uc b0 true (walkNode _uc bi b0 true S.a1 _gn1 _ch1 r.val (Nat.le_of_lt r.isLt)) (_gn1 r) (_ch1 r))
      (eE0 eE1 : D2EndState)
      (hEnd0 : walkNode _uc bi b0 false S.a0 _gn0 _ch0 S.a0 le_rfl = .endNode eE0 ∧ eE0.eCur = walkPrefixE S.a0 _ch0 S.a0)
      (hEnd1 : walkNode _uc bi b0 true S.a1 _gn1 _ch1 S.a1 le_rfl = .endNode eE1 ∧ eE1.eCur = walkPrefixE S.a1 _ch1 S.a1)
      (hH3D' : 3 ≤ cert.hd.gmm → cert.hd.gmm ≤ b0.gX ∨ cert.hd.gmm ≤ b0.gY ∨ eE0.h3Cur = true ∨ eE1.h3Cur = true)
      (hEF' : D2BuilderStateExt (buildOneBucket302 stP cert sb.gamMeta (sb.bktGams.getD bi []) bi b0).2 sb.stFin),
    let bb := (buildOneBucket302 stP cert sb.gamMeta (sb.bktGams.getD bi []) bi b0).1
    List.Forall₂ (FaceIdxMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl) [bb.fSddX, bb.fSddY] (buildD2BaseSddFaces _uc bi b0) ∧
    ∃ (p0 p1 : List D2RawTrans) (end0 end1 : Nat) (e0 e1 : D2EndState) (jn : D2JoinSpec),
      walkNode _uc bi b0 false S.a0 _gn0 _ch0 S.a0 le_rfl = .endNode e0 ∧ walkNode _uc bi b0 true S.a1 _gn1 _ch1 S.a1 le_rfl = .endNode e1 ∧
      IsSubseq p0 bb.sec0Trans.toList ∧ p0.length = S.a0 ∧ p0.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some end0 ∧
      (∀ r : Fin S.a0, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl (p0.getD r.val default) (walkStepSpec _uc bi b0 false S.a0 _gn0 _ch0 r)) ∧
      IsSubseq p1 bb.sec1Trans.toList ∧ p1.length = S.a1 ∧ p1.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some end1 ∧
      (∀ r : Fin S.a1, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl (p1.getD r.val default) (walkStepSpec _uc bi b0 true S.a1 _gn1 _ch1 r)) ∧
      jn ∈ bb.joins.toList ∧ jn.end0 = end0 ∧ jn.end1 = end1 ∧ jn.fanXIdx < bb.fansX.size ∧ jn.fanYIdx < bb.fansY.size ∧
      FanMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl (bb.fansX.getD jn.fanXIdx default).fs.toList (bb.fansX.getD jn.fanXIdx default).bs.toList (bb.fansX.getD jn.fanXIdx default).cs.toList (buildD2PortFanSpec _uc bi b0 false e1.lastOut e0.firstOut) ∧
      FanMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hIl (bb.fansY.getD jn.fanYIdx default).fs.toList (bb.fansY.getD jn.fanYIdx default).bs.toList (bb.fansY.getD jn.fanYIdx default).cs.toList (buildD2PortFanSpec _uc bi b0 true e0.lastOut e1.firstOut) := fun b0 h0 h1 hbg hX0 hY0 hL0 hL1 hW0' hW1' hGE0' hGE1' hAd0 hAd1 eE0 eE1 hEnd0 hEnd1 hH3D' hEF' => by
    cases b0 with | mk ba0 ba1 bL0 bL1 bgX bgY =>
    dsimp only at h0 h1 hX0 hY0 hL0 hL1 hW0' hW1' hGE0' hGE1' hH3D'; subst h0; subst h1
    let b' : D2Bucket := ⟨S.a0, S.a1, bL0, bL1, bgX, bgY⟩
    have hNoS : ∀ {sj : Bool} {a : Nat} (haE : a = if sj then b'.a1 else b'.a0) (ha2 : 2 ≤ a) (gn : Fin a → Nat) (ch : Fin a → D2StepChoice) (cr : Fin (a + 1) → Fin D.m)
        (hE' : gn ⟨a - 1, by omega⟩ = if sj then b'.gX else b'.gY) (hI' : ∀ r : Fin a, r.val + 1 < a → gn r ≤ cert.hd.gmc)
        (hV' : ∀ r : Fin a, match ch r with | .c2 => True | .c4 gT => cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt | .c6 _ gA gB => cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt)
        (hL' : walkPrefixL a gn ch a = if sj then b'.L1 else b'.L0) (hW' : walkPrefixE a ch a ≤ cert.hd.K - b'.a0 - b'.a1)
        (hG' : ∀ r : Fin a, r.val + 1 < a → gn r = _eff (cr r.succ))
        (hN' : cert.hd.fc200 = true → ∀ r : Fin a, 0 < r.val → r.val + 1 < a → ¬(_eff (cr r.castSucc) = 0 ∧ _eff (cr r.succ) = 0))
        (k : Nat) (hk : k < a),
        let xyOn := d2XyOn cert.hd.flags b'
        let sCur : Sig302 := match walkNode _uc bi b' sj a gn ch k (Nat.le_of_lt hk) with | .root => ⟨if xyOn then (if sj then 12 else 11) else 1, if sj then b'.gY else b'.gX, 0, 0, 0⟩ | .mid st => ⟨0, st.gCur, 0, if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0, 0⟩ | .endNode _ => ⟨0, 0, 0, 0, 0⟩
        let sNxt : Sig302 := if k == a - 1 then ⟨if xyOn then (if sj then 11 else 12) else 1, if sj then b'.gX else b'.gY, 0, 0, 0⟩ else ⟨0, gn ⟨k, hk⟩, 0, if hasSecTag cert.hd.flags then (if sj then 1 else 0) else 0, 0⟩
        ¬(cert.hd.fc200 = true ∧ sCur.xb = 0 ∧ sNxt.xb = 0 ∧ sCur.g = 0 ∧ sNxt.g = 0) := fun {sj a} haE ha2 gn ch cr hE' hI' hV' hL' hW' hG' hN' k hk => by
      dsimp only; intro ⟨hfc, hx1, hx2, hg1, hg2⟩
      have h0 : 0 < k := by by_contra h0; cases k with | zero => dsimp only [walkNode] at hx1; cases hxy : d2XyOn cert.hd.flags b' <;> cases sj <;> simp [hxy] at hx1 | succ k' => exact h0 (Nat.zero_lt_succ k')
      have hl : k + 1 < a := by by_contra hl; rw [show (k == a - 1) = true from beq_iff_eq.mpr (by omega)] at hx2; cases hxy : d2XyOn cert.hd.flags b' <;> cases sj <;> simp [hxy] at hx2
      obtain ⟨st, hst, _, _, hg, _, _⟩ := walkNode_prevO_eq _uc bi b' sj a gn ch haE ha2 hE' (fun r hr => hSV.unified_gmc_eq ▸ hI' r hr) (fun r => by have x := hV' r; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]; exact x) hL' (hSV.unified_K_eq ▸ hW') k h0 hk
      rw [hst] at hg1; rw [show (k == a - 1) = false from beq_eq_false_iff_ne.mpr (by omega)] at hg2; dsimp only [Bool.false_eq_true, ↓reduceIte] at hg1 hg2
      exact hN' hfc ⟨k, hk⟩ h0 hl ⟨by rw [show (⟨k, hk⟩ : Fin a).castSucc = (⟨k - 1, by omega⟩ : Fin a).succ from Fin.ext (by dsimp; have := h0; omega), ← hG' ⟨k - 1, by omega⟩ (by dsimp; have := h0; omega), ← hg]; exact hg1, by rw [← hG' ⟨k, hk⟩ hl]; exact hg2⟩
    exact buildOneBucket302_exact_atoms (sb := sb) hSV.unified_den_eq hSV.unified_eqDen_eq hSV.unified_eq8_eq hSV.unified_gam_eq hSV.unified_flags_eq hSV.unified_e1_eq hSV.unified_gmc_eq hSV.unified_gmt_eq hSV.unified_gmm_eq hSV.unified_ac4_eq hSV.unified_ac6_eq (hSV.unified_K_eq.trans (by have := sb.hd_sum; omega)) hbi hPW hSV.stFin_fullWF hSe hXy hTi hK3 hH3 hE1P hFc hMF sb.maps tc0.rtb hIl ⟨S.a0, S.a1, bL0, bL1, bgX, bgY⟩ hbg _gn0 _ch0 _gn1 _ch1 S.a0_ge_two S.a1_ge_two
      (fun k hk => hAd0 ⟨k, hk⟩) (fun k hk => hAd1 ⟨k, hk⟩)
      (fun k hk _ => hNoS (sj := false) rfl S.a0_ge_two _gn0 _ch0 S.core0 hGE0' hGI0 (fun _ => hKV _ _) hL0 hW0' (fun _ _ => rfl) (fun hfc => (hNo hfc).1) k hk)
      (fun k hk _ => hNoS (sj := true) rfl S.a1_ge_two _gn1 _ch1 S.core1 hGE1' hGI1 (fun _ => hKV _ _) hL1 hW1' (fun _ _ => rfl) (fun hfc => (hNo hfc).2) k hk)
      (fun ee0 ee1 he0 he1 => by have h0E : ee0 = eE0 := D2DagNode.endNode.inj (he0.symm.trans hEnd0.1); have h1E : ee1 = eE1 := D2DagNode.endNode.inj (he1.symm.trans hEnd1.1); have hPC' := hPC; change (_ly0).pockets0.card + (_ly0).pockets1.card = _ at hPC'; exact ⟨by rw [h0E, h1E, hEnd0.2, hEnd1.2, hE0E, hE1E, hPC', hET, ← sb.hd_sum], fun hg3 => by rw [h0E, h1E]; exact hH3D' hg3⟩) hEF'
  have hEx := hExB b ha0E ha1E rfl hPX0 hPY0 hPL0 hPL1 hW0 hW1 hGE0 hGE1 hw0.2.2 hw1.2.2 hw0.2.1.choose hw1.2.1.choose ⟨hw0.2.1.choose_spec.1, hw0.2.1.choose_spec.2.2.2.1⟩ ⟨hw1.2.1.choose_spec.1, hw1.2.1.choose_spec.2.2.2.1⟩ hH3D hExF
  rw [hbbE, ← hSV.builtAll_eq] at hEx; set bb := vb.builtAll.getD bi default; set tid := cert.bktTid.getD bi 0
  obtain ⟨hSddM, p0, p1, _, _, ee0, ee1, jn, hE0, hE1s, hSub0, hLen0, hWk0, hTr0, hSub1, hLen1, hWk1, hTr1, hJnM, hJn0, hJn1, hFXL, hFYL, hFXM, hFYM⟩ := hEx
  have hNE : bb.joins.isEmpty = false := by cases h : bb.joins.isEmpty <;> [rfl; (exfalso; simp [Array.isEmpty_iff.mp h] at hJnM)]
  obtain ⟨tc', htidL, htc', hDPE⟩ := hSV.bkt_dp_eq bi hbi (by dsimp only [bb] at hNE; rwa [hSV.builtAll_eq] at hNE); have htcE : tc' = tc0 := Option.some.inj (htc'.symm.trans htc0); subst tc'
  have hU := hTS.used_spec bi hbiM; dsimp only at hU; rw [← hSV.builtAll_eq] at hU; have hHd := buildOneBucket302_header_fields hSe hXy cert rfl sb.gamMeta (sb.bktGams.getD bi []) bi b; rw [hbbE, ← hSV.builtAll_eq] at hHd
  have hH3J := _b302_h3 (cert := cert) hPW hH3 sb.gamMeta (sb.bktGams.getD bi []) bi b; rw [hbbE, ← hSV.builtAll_eq] at hH3J
  have hCB := fun h1 : e1Flag = true => by have h := buildOneBucket302_cutAligned (hE1P.trans (hE1.symm ▸ h1)) cert sb.gamMeta (sb.bktGams.getD bi []) bi b; rw [hbbE, ← hSV.builtAll_eq] at h; exact h
  have hE0S : walkNode _uc bi b false S.a0 _gn0 _ch0 S.a0 le_rfl = .endNode ee0 := hE0
  have hE1S : walkNode _uc bi b true S.a1 _gn1 _ch1 S.a1 le_rfl = .endNode ee1 := hE1s
  have hXyL : d2XyOn (_uc).flags b = true → 1 ≤ b.L0 ∧ 1 ≤ b.L1 := fun h => by rw [hSV.unified_flags_eq] at h; unfold d2XyOn at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  obtain ⟨ctx⟩ := k302_matchCtx_exists (D := D) (hT := hT) (hReg := hReg) (S := S) (hCore := hCore) (hPockets := hPockets) (hBnd := hBnd) (sb := sb) (vb := vb) (bi := bi) (hbi := hbi) (tid := tid) (htid := hSV.tidArr_eq.symm ▸ htidL) (tc := tc0) (htc := hSV.tidArr_eq ▸ htc') (hIlam := hTS.ilam_nonneg) (e0 := ee0) (e1 := ee1) hSV hN hB hE1 hBL hgC hgT hC4 hC6 hE0S hE1S
  let s0 := k302_secData0 ctx hPX0 hPY0 ⟨ha0E, hGE0, hGI0, fun _ => hKV _ _, hPL0, hW0⟩ hXyL hE0S
  let s1 := k302_secData1 ctx hPX0 hPY0 hPL0 ⟨ha1E, hGE1, hGI1, fun _ => hKV _ _, hPL1, hW1⟩ hXyL hE1S
  let oc := _oK D hT ctx.W vb.oracle ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) none
  obtain ⟨hfV, _, _⟩ := d2_k2Oracle302_empty_vals D hT ctx.W vb.oracle; have ev := _evR (hT := hT) (tid := tid) (tc := tc0) (hIlam := hIl) hSV ctx.W
  have hDP : dp = shiftBucketDP (vb.fOffs.getD tid 0) (vb.boOffs.getD tid 0) (vb.bcOffs.getD tid 0) (mkCheckedBucketDP302 sb.maps tc0.rtb sb.gamMeta sb.bktGams cert.hd.den.toNat (M0Q * M0Q) tc0.fRemap tc0.bOrdRemap tc0.bCutRemap bb) := by dsimp only [dp, tid, bb]; rw [hSV.builtAll_eq]; exact hDPE
  have hT0 : dp.sec0Trans.toList = bb.sec0Trans.toList.map (_mkT vb sb tid tc0) := by rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, Array.toList_map, Function.comp_def, _mkT]
  have hT1 : dp.sec1Trans.toList = bb.sec1Trans.toList.map (_mkT vb sb tid tc0) := by rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, Array.toList_map, Function.comp_def, _mkT]
  have hFX : dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩ = _mkF vb tid tc0 (bb.fansX.getD jn.fanXIdx default) := by rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, hNE, array_getD_eq_getElem _ hFXL, Array.getElem?_eq_getElem hFXL, _mkF]
  have hFY : dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩ = _mkF vb tid tc0 (bb.fansY.getD jn.fanYIdx default) := by rw [hDP]; simp [shiftBucketDP, mkCheckedBucketDP302, hNE, array_getD_eq_getElem _ hFYL, Array.getElem?_eq_getElem hFYL, _mkF]
  have hJV := (buildOneBucket302_wf_eq hPW.wf cert sb.gamMeta (sb.bktGams.getD bi []) bi b (Prod.eta _).symm).2.2.2.2.joins_valid jn (by rw [hbbE, ← hSV.builtAll_eq] at *; exact hJnM); rw [hbbE, ← hSV.builtAll_eq] at hJV
  have cX := fun h1 => (hCB h1).2.2.1 _ (array_getD_eq_getElem _ hFXL default ▸ List.getElem_mem hFXL); have cY := fun h1 => (hCB h1).2.2.2 _ (array_getD_eq_getElem _ hFYL default ▸ List.getElem_mem hFYL)
  have c0 := fun (r : Fin S.a0) h1 => (hCB h1).1 _ (_sub_mem hSub0 _ (List.getElem_mem (n := r.val) (by rw [hLen0]; exact r.isLt))); have c1 := fun (r : Fin S.a1) h1 => (hCB h1).2.1 _ (_sub_mem hSub1 _ (List.getElem_mem (n := r.val) (by rw [hLen1]; exact r.isLt)))
  have t0 : ∀ r : Fin S.a0, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hTS.ilam_nonneg (p0[r.val]'(by rw [hLen0]; exact r.isLt)) (walkStepSpec _uc bi b false S.a0 _gn0 _ch0 r) := fun r => by have h := hTr0 r; rwa [List.getD_eq_getElem _ _ (by rw [hLen0]; exact r.isLt)] at h
  have t1 : ∀ r : Fin S.a1, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hTS.ilam_nonneg (p1[r.val]'(by rw [hLen1]; exact r.isLt)) (walkStepSpec _uc bi b true S.a1 _gn1 _ch1 r) := fun r => by have h := hTr1 r; rwa [List.getD_eq_getElem _ _ (by rw [hLen1]; exact r.isLt)] at h
  let hSC {sj : Bool} (s : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid (hSV.tidArr_eq.symm ▸ htidL) tc0 (hSV.tidArr_eq ▸ htc') hTS.ilam_nonneg ee0 ee1 sj) (rs : List D2RawTrans) (hL : rs.length = s.a) (sc : Fin D.m) (ac : Nat) (rC : Fin s.a) (ci : Nat) : Prop :=
    ∃ hc : ci < (rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs.size, (0 < rC.val ∧ sc = s.core rC.castSucc ∧ ci = (s.ch rC).tipFanSum + ac) ∨ ((s.geo rC).kind = .c4 ∧ sc = (s.rim rC).tipA ∧ ci = ac) ∨ (∃ d, (s.geo rC).kind = .c6 d ∧ sc = (s.rim rC).tipA ∧ ci = ac) ∨ (∃ d, (s.geo rC).kind = .c6 d ∧ sc = (s.rim rC).tipB ∧ ci = _eff (s.rim rC).tipA + ac)
  have hSecC : ∀ {sj : Bool} (s : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid (hSV.tidArr_eq.symm ▸ htidL) tc0 (hSV.tidArr_eq ▸ htc') hTS.ilam_nonneg ee0 ee1 sj) rs hL (hU : (_uc).e1Flag = true) (ht : ∀ r : Fin s.a, TransMatches sb.stFin sb.maps tc0.rtb sb.gamMeta cert.hd.den hTS.ilam_nonneg (rs[r.val]'(by rw [hL]; exact r.isLt)) (walkStepSpec _uc bi b sj s.a s.gNxt s.ch r)) sc ac (_ : ac < _eff sc),
      ((∃ i : Fin (s.a + 1), 0 < i.val ∧ i.val < s.a ∧ s.core i = sc) ∨ ∃ rC : Fin s.a, sc ∈ (s.geo rC).pocketSites) → ∃ rC ci, hSC s rs hL sc ac rC ci := fun {sj} s rs hL hU ht sc ac ha hM => by
    rcases hM with ⟨i, h0, hl, rfl⟩ | ⟨rC, hm⟩
    · let rC : Fin s.a := ⟨i.val, hl⟩; obtain ⟨st, hst, htE, _, hg, _, _⟩ := walkNode_prevO_eq _uc bi b sj s.a s.gNxt s.ch s.haEq s.haGe2 s.hGEnd (fun r hr => hSV.unified_gmc_eq ▸ s.hGInt r hr) (fun r => by have h := s.hChValid r; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]; exact h) s.hWalkL (by rw [hSV.unified_K_eq]; exact s.hWalkE) rC.val h0 rC.isLt
      obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_core _uc bi b sj st (s.gNxt rC) (s.ch rC) hU (htE.symm ▸ h0) (by rw [hg, s.hGNxtDef, show (⟨rC.val - 1, by dsimp [rC]; omega⟩ : Fin s.a).succ = rC.castSucc from Fin.ext (by dsimp [rC]; omega)]; exact ha)
      exact ⟨rC, _, by have h := (list_forall2_getElem (ht rC).2.2.2.1).1; rw [walkStepSpec, hst] at h; rw [← Array.length_toList, h]; exact hcl, Or.inl ⟨h0, rfl, rfl⟩⟩
    · cases hk : (s.geo rC).kind with | c2 => rw [((s.geo rC).c2_spec hk).2.1] at hm; cases hm | c4 =>
        have hs := Finset.mem_singleton.mp (by rwa [((s.geo rC).c4_spec hk).2.1, ← ((s.rim rC).c4_rim hk).1] at hm); obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_c4 _uc bi b sj _ (s.gNxt rC) (_eff (s.rim rC).tipA) hU (hs ▸ ha)
        have hch : s.ch rC = .c4 (_eff (s.rim rC).tipA) := by rw [s.hChDef]; unfold physStepChoice; simp [hk]
        exact ⟨rC, ac, by have h := (list_forall2_getElem (ht rC).2.2.2.1).1; rw [walkStepSpec, hch] at h; rw [← Array.length_toList, h]; exact hcl, Or.inr (Or.inl ⟨hk, hs, rfl⟩)⟩ | c6 d =>
        rw [((s.rim rC).c6_rim d hk).2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hm; have hch : s.ch rC = .c6 d (_eff (s.rim rC).tipA) (_eff (s.rim rC).tipB) := by rw [s.hChDef]; unfold physStepChoice; simp [hk]
        rcases hm with hs | hs
        · obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_c6A _uc bi b sj _ (s.gNxt rC) d (_eff (s.rim rC).tipA) (_eff (s.rim rC).tipB) hU (hs ▸ ha); exact ⟨rC, ac, by have h := (list_forall2_getElem (ht rC).2.2.2.1).1; rw [walkStepSpec, hch] at h; rw [← Array.length_toList, h]; exact hcl, Or.inr (Or.inr (Or.inl ⟨d, hk, hs, rfl⟩))⟩
        · obtain ⟨hcl, _⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.buildD2StepSpec_cutOpt_of_c6B _uc bi b sj _ (s.gNxt rC) d (_eff (s.rim rC).tipA) (_eff (s.rim rC).tipB) hU (hs ▸ ha); exact ⟨rC, _eff (s.rim rC).tipA + ac, by have h := (list_forall2_getElem (ht rC).2.2.2.1).1; rw [walkStepSpec, hch] at h; rw [← Array.length_toList, h]; exact hcl, Or.inr (Or.inr (Or.inr ⟨d, hk, hs, rfl⟩))⟩
  have hCut : ∃ cl : Option D2CutPlacement,
      (match (_uc).e1Flag, cl with
       | false, none => True
       | true, some (.sec0 i c) => ∃ hi : i < (p0.map (_mkT vb sb tid tc0)).length, c ∈ (p0.map (_mkT vb sb tid tc0))[i].cutOpts.toList ∧ c.ordFaceIdx ∈ (p0.map (_mkT vb sb tid tc0))[i].faceIdxs.toList ∧ c.ordBndIdx ∈ (p0.map (_mkT vb sb tid tc0))[i].bndIdxs.toList
       | true, some (.sec1 i c) => ∃ hi : i < (p1.map (_mkT vb sb tid tc0)).length, c ∈ (p1.map (_mkT vb sb tid tc0))[i].cutOpts.toList ∧ c.ordFaceIdx ∈ (p1.map (_mkT vb sb tid tc0))[i].faceIdxs.toList ∧ c.ordBndIdx ∈ (p1.map (_mkT vb sb tid tc0))[i].bndIdxs.toList
       | true, some (.portX c) => c ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ∧ c.ordFaceIdx ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).faceIdxs.toList ∧ c.ordBndIdx ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).bndIdxs.toList
       | true, some (.portY c) => c ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ∧ c.ordFaceIdx ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).faceIdxs.toList ∧ c.ordBndIdx ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).bndIdxs.toList
       | _, _ => False) ∧
      (∀ h1 : e1Flag = true, let cd := _ec (h1 ▸ hBnd); let ac := _ac (h1 ▸ hBnd)
        (cd.sCut = bridge.pX ∧ ∃ hc : ac.val < (bb.fansX.getD jn.fanXIdx default).cs.size, cl = some (.portX (_mkC vb tid tc0 ((bb.fansX.getD jn.fanXIdx default).cs[ac.val]'hc)))) ∨
        (cd.sCut = bridge.pY ∧ ∃ hc : ac.val < (bb.fansY.getD jn.fanYIdx default).cs.size, cl = some (.portY (_mkC vb tid tc0 ((bb.fansY.getD jn.fanYIdx default).cs[ac.val]'hc)))) ∨
        (∃ rC ci, ∃ h : hSC s0 p0 hLen0 cd.sCut ac.val rC ci, cl = some (.sec0 rC.val (_mkC vb tid tc0 ((p0[rC.val]'(by rw [hLen0]; exact rC.isLt)).cs[ci]'h.choose)))) ∨
        (∃ rC ci, ∃ h : hSC s1 p1 hLen1 cd.sCut ac.val rC ci, cl = some (.sec1 rC.val (_mkC vb tid tc0 ((p1[rC.val]'(by rw [hLen1]; exact rC.isLt)).cs[ci]'h.choose))))) := by
    by_cases h1 : e1Flag = true
    · let cd := _ec (h1 ▸ hBnd); let ac := _ac (h1 ▸ hBnd); have hU1 : (_uc).e1Flag = true := by rw [hSV.unified_e1_eq, hE1, h1]
      have hs := cd.sCut_shell; rw [S.shellSites_eq_union.1, ← L.pockets_union] at hs; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with (((hX | hY) | hI) | hI) | (hP | hP)
      · have hc : ac.val < (bb.fansX.getD jn.fanXIdx default).cs.size := by have h := (list_forall2_getElem hFXM.2.2).1; dsimp only [buildD2PortFanSpec] at h; rw [((buildD2SooFan_spec _uc bi b _ _ _ _ _ _ _ _).2.2 hU1).choose] at h; dsimp only at h; rw [Array.length_toList] at h; rw [h, ← hPX0, ← hX]; exact (_eff_cast hBnd h1 cd.sCut) ▸ ac.isLt
        exact ⟨some (.portX (_mkC vb tid tc0 ((bb.fansX.getD jn.fanXIdx default).cs[ac.val]'hc))), by rw [hU1, hFX]; exact _cmf _ (cX h1) hc, fun _ => Or.inl ⟨hX, hc, rfl⟩⟩
      · have hc : ac.val < (bb.fansY.getD jn.fanYIdx default).cs.size := by have h := (list_forall2_getElem hFYM.2.2).1; dsimp only [buildD2PortFanSpec] at h; rw [((buildD2SooFan_spec _uc bi b _ _ _ _ _ _ _ _).2.2 hU1).choose] at h; dsimp only at h; rw [Array.length_toList] at h; rw [h, ← hPY0, ← hY]; exact (_eff_cast hBnd h1 cd.sCut) ▸ ac.isLt
        exact ⟨some (.portY (_mkC vb tid tc0 ((bb.fansY.getD jn.fanYIdx default).cs[ac.val]'hc))), by rw [hU1, hFY]; exact _cmf _ (cY h1) hc, fun _ => Or.inr (Or.inl ⟨hY, hc, rfl⟩)⟩
      · obtain ⟨i, f, hi⟩ := Finset.mem_image.mp hI; obtain ⟨rC, ci, hx⟩ := hSecC s0 p0 hLen0 hU1 t0 _ ac.val ((_eff_cast hBnd h1 cd.sCut) ▸ ac.isLt) (Or.inl ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, hi⟩); exact ⟨some (.sec0 rC.val (_mkC vb tid tc0 ((p0[rC.val]'(by rw [hLen0]; exact rC.isLt)).cs[ci]'hx.choose))), by rw [hU1]; exact ⟨by rw [List.length_map, hLen0]; exact rC.isLt, by rw [List.getElem_map]; exact _cmt _ (c0 rC h1) hx.choose⟩, fun _ => Or.inr (Or.inr (Or.inl ⟨rC, ci, hx, rfl⟩))⟩
      · obtain ⟨i, f, hi⟩ := Finset.mem_image.mp hI; obtain ⟨rC, ci, hx⟩ := hSecC s1 p1 hLen1 hU1 t1 _ ac.val ((_eff_cast hBnd h1 cd.sCut) ▸ ac.isLt) (Or.inl ⟨i, (Finset.mem_filter.mp f).2.1, (Finset.mem_filter.mp f).2.2, hi⟩); exact ⟨some (.sec1 rC.val (_mkC vb tid tc0 ((p1[rC.val]'(by rw [hLen1]; exact rC.isLt)).cs[ci]'hx.choose))), by rw [hU1]; exact ⟨by rw [List.length_map, hLen1]; exact rC.isLt, by rw [List.getElem_map]; exact _cmt _ (c1 rC h1) hx.choose⟩, fun _ => Or.inr (Or.inr (Or.inr ⟨rC, ci, hx, rfl⟩))⟩
      · obtain ⟨rC, _, hsr⟩ := Finset.mem_biUnion.mp hP; obtain ⟨rC', ci, hx⟩ := hSecC s0 p0 hLen0 hU1 t0 _ ac.val ((_eff_cast hBnd h1 cd.sCut) ▸ ac.isLt) (Or.inr ⟨rC, hsr⟩); exact ⟨some (.sec0 rC'.val (_mkC vb tid tc0 ((p0[rC'.val]'(by rw [hLen0]; exact rC'.isLt)).cs[ci]'hx.choose))), by rw [hU1]; exact ⟨by rw [List.length_map, hLen0]; exact rC'.isLt, by rw [List.getElem_map]; exact _cmt _ (c0 rC' h1) hx.choose⟩, fun _ => Or.inr (Or.inr (Or.inl ⟨rC', ci, hx, rfl⟩))⟩
      · obtain ⟨rC, _, hsr⟩ := Finset.mem_biUnion.mp hP; obtain ⟨rC', ci, hx⟩ := hSecC s1 p1 hLen1 hU1 t1 _ ac.val ((_eff_cast hBnd h1 cd.sCut) ▸ ac.isLt) (Or.inr ⟨rC, hsr⟩); exact ⟨some (.sec1 rC'.val (_mkC vb tid tc0 ((p1[rC'.val]'(by rw [hLen1]; exact rC'.isLt)).cs[ci]'hx.choose))), by rw [hU1]; exact ⟨by rw [List.length_map, hLen1]; exact rC'.isLt, by rw [List.getElem_map]; exact _cmt _ (c1 rC' h1) hx.choose⟩, fun _ => Or.inr (Or.inr (Or.inr ⟨rC', ci, hx, rfl⟩))⟩
    · exact ⟨none, by rw [hSV.unified_e1_eq, hE1, Bool.eq_false_iff.mpr h1]; trivial, fun h => absurd h h1⟩
  let cl := hCut.choose
  let auto : D2GeneratedTransitionsContain _uc dp tr := {
    e1_match := hSV.unified_e1_eq.trans hE1, eTot_match := by rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302]; rw [hHd.2.2.1, ← ha0E, ← ha1E]; exact hET
    jn := jn, jn_mem := by rw [hDP]; exact hJnM, sec0Path := p0.map (_mkT vb sb tid tc0), sec1Path := p1.map (_mkT vb sb tid tc0)
    sec0_sub := by rw [hT0]; exact list_isSubseq_map _ hSub0, sec1_sub := by rw [hT1]; exact list_isSubseq_map _ hSub1
    sec0_len := by simp [hLen0], sec1_len := by simp [hLen1]
    sec0_kinds := fun r => by simp only [List.getElem_map, _mkT, shiftSectorTrans]; rw [(t0 r).1]; exact DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_toBlockKind _ _
    sec1_kinds := fun r => by simp only [List.getElem_map, _mkT, shiftSectorTrans]; rw [(t1 r).1]; exact DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_toBlockKind _ _
    sec0_walk := (list_foldl_walk_map D2RawTrans.src D2RawTrans.dst DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.src DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.dst _ (fun _ => rfl) (fun _ => rfl) _ _).trans (hJn0 ▸ hWk0)
    sec1_walk := (list_foldl_walk_map D2RawTrans.src D2RawTrans.dst DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.src DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.D2SectorTrans.dst _ (fun _ => rfl) (fun _ => rfl) _ _).trans (hJn1 ▸ hWk1)
    h3_active := fun hg3 => by
      have h := hH3J jn hJnM; rw [decide_eq_true (hSV.unified_gmm_eq ▸ hg3)] at h; rcases h with h0 | hp | hs0 | hs1
      · cases h0
      · exact Or.inl (by rw [hDP]; exact hp)
      · exact Or.inr (Or.inl (by rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302]; rw [array_getD_eq_getElem _ (by simp only [Array.size_map]; exact hJV.1), Array.getElem_map, ← array_getD_eq_getElem _ hJV.1]; exact hs0))
      · exact Or.inr (Or.inr (by rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302]; rw [array_getD_eq_getElem _ (by simp only [Array.size_map]; exact hJV.2.1), Array.getElem_map, ← array_getD_eq_getElem _ hJV.2.1]; exact hs1))
    cutLoc := cl, cut_valid := hCut.choose_spec.1 }
  have hSdd := k302_base_sdd_le_match ctx bb.fSddX bb.fSddY hSddM hU.1 hU.2.1
  have uX := hU.2.2.2.2.1 _ (array_getD_eq_getElem _ hFXL default ▸ List.getElem_mem hFXL); have uY := hU.2.2.2.2.2 _ (array_getD_eq_getElem _ hFYL default ▸ List.getElem_mem hFYL)
  have pX := k302_port_le_match hAux hE1 ctx false (fun h => by cases h) _ _ _ hFXM cX uX.1 uX.2.1 uX.2.2
  have pY := k302_port_le_match hAux hE1 ctx true (fun _ => by rw [hPX0, hPL0]) _ _ _ hFYM cY uY.1 uY.2.1 uY.2.2
  have S0 := _sec_le hAux hE1 s0 p0 hLen0 t0 c0 (fun r => (hU.2.2.1 _ (_sub_mem hSub0 _ (List.getElem_mem _))).1) (fun r => (hU.2.2.1 _ (_sub_mem hSub0 _ (List.getElem_mem _))).2.1) (fun r => (hU.2.2.1 _ (_sub_mem hSub0 _ (List.getElem_mem _))).2.2)
  have S1 := _sec_le hAux hE1 s1 p1 hLen1 t1 c1 (fun r => (hU.2.2.2.1 _ (_sub_mem hSub1 _ (List.getElem_mem _))).1) (fun r => (hU.2.2.2.1 _ (_sub_mem hSub1 _ (List.getElem_mem _))).2.1) (fun r => (hU.2.2.2.1 _ (_sub_mem hSub1 _ (List.getElem_mem _))).2.2)
  have hPd := k302_paidVerts_sum_eq ctx (fun r => _pv_eq s0 r) (fun r => _pv_eq s1 r)
  have hBF : (dp.baseFaceIdxs.toList.map oc.faceVal).sum = fvOf vb tid tc0 bb.fSddX + fvOf vb tid tc0 bb.fSddY := by rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302, oc, fvOf, fSlotOf]; simp only [Array.toList_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hfV]
  have hBP : (if dp.basePiAngleNum == 0 then (0 : ℝ) else ((dp.basePiAngleNum : ℝ) / ((_uc).den : ℝ)) * Real.pi) = ((buildD2BasePiAngleNum _uc b (dTOf sb tc0 hIl) : ℝ) / _denR) * Real.pi := by
    have hE : dp.basePiAngleNum = buildD2BasePiAngleNum _uc b (dTOf sb tc0 hIl) := by rw [hDP]; dsimp only [shiftBucketDP, mkCheckedBucketDP302, buildD2BasePiAngleNum, dTOf, dualTableOf302]; rw [hHd.2.2.2.2.1, hHd.2.2.2.2.2.1, hHd.2.2.2.2.2.2.1, hHd.2.2.2.2.2.2.2, hSV.unified_flags_eq]
    rw [hE, hSV.unified_den_eq]; by_cases h0 : buildD2BasePiAngleNum _uc b (dTOf sb tc0 hIl) = 0 <;> simp [h0]
  have hB0 : ((activeGamEntries _uc bi).foldl (fun a g => a + (-4) * M0Q ^ 2 * (gamEq8CoeffsQ _uc g).2.1 * gamFracQ _uc g) 0 : ℚ) ≤ (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := by rw [hDP]; dsimp [shiftBucketDP, mkCheckedBucketDP302]; rw [hHd.1, ← gam_base_b0_eq hSV hbi]; exact ceilRatS64_ge _
  have hTl := d2_physical_telescoping_partition_of_data D hT hReg S hCore hPockets ctx.W
  have hCS : (_df ctx.W bridge.fX + _df ctx.W bridge.fY) + (∑ r : Fin S.a0, (_df ctx.W (S.dss0 r) + ∑ f ∈ (g0 r).sssFaces, _df ctx.W f)) + (∑ r : Fin S.a1, (_df ctx.W (S.dss1 r) + ∑ f ∈ (g1 r).sssFaces, _df ctx.W f)) + (∑ f ∈ DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ssoFaces P, _df ctx.W f) + (∑ s ∈ ShellSites D, ∑ k ∈ _sh s, (_df ctx.W (_bef k) + _db ctx.W k)) = (_df ctx.W bridge.fX + _df ctx.W bridge.fY) + (∑ k ∈ _sh bridge.pX, (_df ctx.W (_bef k) + _db ctx.W k)) + (∑ k ∈ _sh bridge.pY, (_df ctx.W (_bef k) + _db ctx.W k)) + (∑ r : Fin S.a0, secPhysAtomsK s0 r) + (∑ r : Fin S.a1, secPhysAtomsK s1 r) := by
    rw [DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.ssoFaces_sum_by_step D hT hReg S hCore hPockets hBnd (_df ctx.W), DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.shellSites_sum_by_step D hT hReg S hCore hPockets (fun s => ∑ k ∈ _sh s, (_df ctx.W (_bef k) + _db ctx.W k))]; simp only [secPhysAtomsK, s0, s1, k302_secData0, k302_secData1, g0, g1, Finset.sum_add_distrib]; ring
  have hG0 : (∑ r : Fin S.a0, secGamShiftK s0 r) = (if b.gX = 0 then (gamSoZeroPortShiftQ _uc bi false : ℝ) * normSq D bridge.pX (_own (ctx.bndNode 0)) else 0) + (if b.gY = 0 then (gamSoZeroPortShiftQ _uc bi true : ℝ) * normSq D (_own (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) + (∑ u ∈ Finset.range b.L0, arcGamTermM0 D ctx.bndNode _uc bi b false u) := by
    unfold secGamShiftK; simp only [s0, k302_secData0, true_and, Finset.sum_add_distrib]
    rw [_sum_ite_val 0 (by have := S.a0_ge_two; omega) (b.gX = 0)]
    have z1 : ∀ v : ℝ, (∑ r : Fin S.a0, if r.val + 1 = S.a0 ∧ b.gY = 0 then v else 0) = if b.gY = 0 then v else 0 := fun v => by
      by_cases hP : b.gY = 0
      · simp only [hP, and_true]
        rw [Finset.sum_eq_single (⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ : Fin S.a0)
          (fun r _ hr => ite_eq_right (fun h => absurd (Fin.ext (by dsimp; omega)) hr))
          (fun h => absurd (Finset.mem_univ _) h)]
        have hS : S.a0 - 1 + 1 = S.a0 := by have := S.a0_ge_two; omega
        simp [hS]
      · simp [hP]
    rw [z1, sum_Ico_telescope_loc S.a0 _ _ rfl (fun k hk => by rw [secStepLEndLoc_succ S.a0 _ _ ⟨k, hk⟩]; unfold secStepLEndLoc; dsimp; split_ifs <;> omega), show secStepLEndLoc S.a0 _gn0 _ch0 S.a0 = b.L0 by unfold secStepLEndLoc; simp [show S.a0 ≠ 0 by have := S.a0_ge_two; omega, hPL0]]
  have hG1 : (∑ r : Fin S.a1, secGamShiftK s1 r) = ∑ u ∈ Finset.range b.L1, arcGamTermM0 D ctx.bndNode _uc bi b true u := by
    unfold secGamShiftK; simp only [s1, k302_secData1, Bool.true_eq_false, false_and, ↓reduceIte, add_zero, zero_add]; rw [sum_Ico_telescope_loc S.a1 _ _ rfl (fun k hk => by rw [secStepLEndLoc_succ S.a1 _ _ ⟨k, hk⟩]; unfold secStepLEndLoc; dsimp; split_ifs <;> omega), show secStepLEndLoc S.a1 _gn1 _ch1 S.a1 = b.L1 by unfold secStepLEndLoc; simp [show S.a1 ≠ 0 by have := S.a1_ge_two; omega, hPL1]]
  have hSl : ∃ (d eq : ℝ), 0 ≤ d ∧ 0 ≤ eq ∧ (∑ f : D.Face, dualFaceWeight ctx.W f) + (∑ k : Fin D.B, dualBoundaryWeight ctx.W k) - 2 * Real.pi * ctx.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, ctx.W.p v) + d + eq ≤ (dp.baseFaceIdxs.toList.map oc.faceVal).sum + (if dp.basePiAngleNum == 0 then 0 else ((dp.basePiAngleNum : ℝ) / ((_uc).den : ℝ)) * Real.pi) + (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) + ((attachCutAt (p0.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec0 cl)).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + ((attachCutAt (p1.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec1 cl)).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX cl) + evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY cl) := by
    by_cases h1 : e1Flag = true
    · let cd := _ec (h1 ▸ hBnd); have hGZ : (_uc).gamEntries.isEmpty = true := by have x := hAux; unfold checkK302AuxGuardsTight at x; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at x; rw [hSV.unified_gam_eq]; exact x.1.1.resolve_left (by intro h0; rw [h0, h1] at hE1; cases hE1)
      have hz := gam_shifts_zero_of_empty_loc _uc bi b hGZ
      have hB0N : (0 : ℝ) ≤ (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := by simpa only [hz.1, List.foldl_nil, Rat.cast_zero] using hB0
      rw [show sddGamShiftLoc D bridge _uc bi = 0 by unfold sddGamShiftLoc; rw [hz.2.1 false, hz.2.1 true]; simp, add_zero] at hSdd
      have gX := fanGamShiftM0_zero_of_empty D ctx.bndNode _uc bi _bkt bridge.pX 0 (_bkt).gX 0 (some false) false hGZ rfl
      have gY := fanGamShiftM0_zero_of_empty D ctx.bndNode _uc bi _bkt bridge.pY ((_bkt).gX + (_bkt).L0) (_bkt).gY 0 (some true) false hGZ rfl
      have eG0' : ∀ r : Fin s0.a, secGamShiftK s0 r = 0 := fun r => by unfold secGamShiftK arcGamTermM0; simp [s0, k302_secData0, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.2.1]
      have eG1' : ∀ r : Fin s1.a, secGamShiftK s1 r = 0 := fun r => by unfold secGamShiftK arcGamTermM0; simp [s1, k302_secData1, hz.2.2.2.2.1, hz.2.2.2.2.2.2.1]
      have hpt := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets; let cw : ℝ := _df ctx.W cd.fBack + _dcb ctx.W cd.kPrev 0 0
      have i0 : ∀ r : Fin S.a0, 0 < r.val → S.core0 r.castSucc ∈ S.internalCore0 := fun r hr => Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, r.isLt⟩, rfl⟩
      have i1 : ∀ r : Fin S.a1, 0 < r.val → S.core1 r.castSucc ∈ S.internalCore1 := fun r hr => Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, r.isLt⟩, rfl⟩
      have dX0 : Disjoint ({bridge.pX} : Finset (Fin D.m)) S.internalCore0 := Finset.disjoint_left.mpr fun _ a c => _dj S.ports_disjoint_internalCore0 (by simp at a; simp [a]) c
      have dY0 : Disjoint ({bridge.pY} : Finset (Fin D.m)) S.internalCore0 := Finset.disjoint_left.mpr fun _ a c => _dj S.ports_disjoint_internalCore0 (by simp at a; simp [a]) c
      have dX1 : Disjoint ({bridge.pX} : Finset (Fin D.m)) S.internalCore1 := Finset.disjoint_left.mpr fun _ a c => _dj S.ports_disjoint_internalCore1 (by simp at a; simp [a]) c
      have dY1 : Disjoint ({bridge.pY} : Finset (Fin D.m)) S.internalCore1 := Finset.disjoint_left.mpr fun _ a c => _dj S.ports_disjoint_internalCore1 (by simp at a; simp [a]) c
      have p01 : ∀ (r : Fin S.a0) (r' : Fin S.a1), Disjoint (g1 r').pocketSites (g0 r).pocketSites := fun r r' => Finset.disjoint_left.mpr fun _ a c => _dj hpt.2.2.1 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, c⟩) (Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, a⟩)
      have mC : ∀ {sj : Bool} (s : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid (hSV.tidArr_eq.symm ▸ htidL) tc0 (hSV.tidArr_eq ▸ htc') hTS.ilam_nonneg ee0 ee1 sj) rs hL rC ci ac,
          hSC s rs hL cd.sCut ac rC ci → (0 < rC.val ∧ cd.sCut = s.core rC.castSucc) ∨ cd.sCut ∈ (s.geo rC).pocketSites := by
        intro sj s rs hL rC ci ac hx
        rcases hx.2 with ⟨a, b, _⟩ | ⟨hk, hs, _⟩ | ⟨d, hk, hs, _⟩ | ⟨d, hk, hs, _⟩
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr (by rw [((s.geo rC).c4_spec hk).2.1, ← ((s.rim rC).c4_rim hk).1, hs]; exact Finset.mem_singleton_self _)
        · exact Or.inr (by rw [((s.rim rC).c6_rim d hk).2.2.2.1, hs]; exact Finset.mem_insert_self _ _)
        · exact Or.inr (by rw [((s.rim rC).c6_rim d hk).2.2.2.1, hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hFn : ∀ {d0 d1 cx cy c0 c1 : ℝ}, 0 ≤ d0 → 0 ≤ d1 → cx + cy + c0 + c1 = cw →
          (∑ k ∈ _sh bridge.pX, (_df ctx.W (_bef k) + _db ctx.W k)) + cx ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX cl) →
          (∑ k ∈ _sh bridge.pY, (_df ctx.W (_bef k) + _db ctx.W k)) + cy ≤ evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY cl) →
          (∑ r : Fin S.a0, secPhysAtomsK s0 r) + c0 + d0 ≤ ((attachCutAt (p0.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec0 cl)).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + (∑ r : Fin S.a0, ((2 * ((walkStepSpec _uc bi b false S.a0 _gn0 _ch0 r).paidVerts.map (dTOf sb tc0 hIl).pInt).sum : Int) : ℝ) / _denR * Real.pi) →
          (∑ r : Fin S.a1, secPhysAtomsK s1 r) + c1 + d1 ≤ ((attachCutAt (p1.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec1 cl)).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + (∑ r : Fin S.a1, ((2 * ((walkStepSpec _uc bi b true S.a1 _gn1 _ch1 r).paidVerts.map (dTOf sb tc0 hIl).pInt).sum : Int) : ℝ) / _denR * Real.pi) →
          ∃ d eq : ℝ, 0 ≤ d ∧ 0 ≤ eq ∧ (∑ f : D.Face, dualFaceWeight ctx.W f) + (∑ k : Fin D.B, dualBoundaryWeight ctx.W k) - 2 * Real.pi * ctx.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, ctx.W.p v) + d + eq ≤ (dp.baseFaceIdxs.toList.map oc.faceVal).sum + (if dp.basePiAngleNum == 0 then 0 else ((dp.basePiAngleNum : ℝ) / ((_uc).den : ℝ)) * Real.pi) + (dp.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) + ((attachCutAt (p0.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec0 cl)).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + ((attachCutAt (p1.map (_mkT vb sb tid tc0)) (D2CutPlacement.optSec1 cl)).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortX cl) + evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) (D2CutPlacement.optPortY cl) := fun {d0 d1 _ _ _ _} hd0 hd1 hcs hx hy h0 h1 => ⟨d0 + d1, 0, add_nonneg hd0 hd1, le_rfl, by rw [hTl.2 cd ctx.hWwL ctx.hWwR, hCS, hBF, hBP]; dsimp [cw] at hcs; linarith only [hSdd, hx, hy, h0, h1, hPd, hB0N, hcs]⟩
      have hNoP : ∀ (p : Fin D.m), (p = bridge.pX ∨ p = bridge.pY) → cd.sCut = p → (∀ r : Fin S.a0, (0 < r.val → S.core0 r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (g0 r).pocketSites) ∧ (∀ r : Fin S.a1, (0 < r.val → S.core1 r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (g1 r).pocketSites) := fun p hp hs =>
        ⟨fun r => ⟨fun hr he => _dj (hp.elim (· ▸ dX0) (· ▸ dY0)) (Finset.mem_singleton_self _) (hs ▸ he ▸ i0 r hr), fun hm => _dj S.shellSites_eq_union.2 (hs ▸ by rw [S.deepShellSites_eq_union]; rcases hp with rfl | rfl <;> simp) (s0.hPocketsSub r hm)⟩,
         fun r => ⟨fun hr he => _dj (hp.elim (· ▸ dX1) (· ▸ dY1)) (Finset.mem_singleton_self _) (hs ▸ he ▸ i1 r hr), fun hm => _dj S.shellSites_eq_union.2 (hs ▸ by rw [S.deepShellSites_eq_union]; rcases hp with rfl | rfl <;> simp) (s1.hPocketsSub r hm)⟩⟩
      rcases hCut.choose_spec.2 h1 with ⟨hsX, hcX, hL⟩ | ⟨hsY, hcY, hL⟩ | ⟨rC, ci, hx, hL⟩ | ⟨rC, ci, hx, hL⟩
      · obtain ⟨_, hP⟩ := pX.2 h1 hsX.symm; have hQ := pY.1 (Or.inr fun _ => hsX ▸ bridge.pX_ne_pY.symm); simp only [↓reduceIte, Bool.false_eq_true] at hP hQ; unfold fanGamShiftM0 at hQ; rw [gY, add_zero] at hQ; obtain ⟨n0, n1⟩ := hNoP _ (Or.inl rfl) hsX
        obtain ⟨d0, hd0, hl0⟩ := S0.1 (Or.inr fun _ => n0); obtain ⟨d1, hd1, hl1⟩ := S1.1 (Or.inr fun _ => n1); simp only [eG0', Finset.sum_const_zero, add_zero] at hl0; simp only [eG1', Finset.sum_const_zero, add_zero] at hl1
        have hCL : cl = some (.portX (_mkC vb tid tc0 ((bb.fansX.getD jn.fanXIdx default).cs[(_ac (h1 ▸ hBnd)).val]'hcX))) := hL
        exact hFn hd0 hd1 (cx := cw) (cy := 0) (c0 := 0) (c1 := 0) (by ring) (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.2 _ (cX h1) hcX]; exact hP) (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.1, add_zero]; exact hQ) (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; rw [add_zero]; exact hl0) (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; rw [add_zero]; exact hl1)
      · obtain ⟨_, hP⟩ := pY.2 h1 hsY.symm; have hQ := pX.1 (Or.inr fun _ => hsY ▸ bridge.pX_ne_pY); simp only [↓reduceIte, Bool.false_eq_true] at hP hQ; unfold fanGamShiftM0 at hQ; rw [gX, add_zero] at hQ; obtain ⟨n0, n1⟩ := hNoP _ (Or.inr rfl) hsY
        obtain ⟨d0, hd0, hl0⟩ := S0.1 (Or.inr fun _ => n0); obtain ⟨d1, hd1, hl1⟩ := S1.1 (Or.inr fun _ => n1); simp only [eG0', Finset.sum_const_zero, add_zero] at hl0; simp only [eG1', Finset.sum_const_zero, add_zero] at hl1
        have hCL : cl = some (.portY (_mkC vb tid tc0 ((bb.fansY.getD jn.fanYIdx default).cs[(_ac (h1 ▸ hBnd)).val]'hcY))) := hL
        exact hFn hd0 hd1 (cx := 0) (cy := cw) (c0 := 0) (c1 := 0) (by ring) (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.1, add_zero]; exact hQ) (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.2 _ (cY h1) hcY]; exact hP) (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; rw [add_zero]; exact hl0) (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; rw [add_zero]; exact hl1)
      · obtain ⟨ho, ho1, nx, ny⟩ := _sec_disj s0 s1 i0 i1 S.internalCore0_disjoint_internalCore1 dX0 dY0 (fun _ _ h => hpt.1 (Finset.mem_univ _) (Finset.mem_univ _) h.symm) p01 S.core0_inj (mC s0 p0 hLen0 rC ci _ hx)
        have hP := pX.1 (Or.inr fun _ => nx); have hQ := pY.1 (Or.inr fun _ => ny); simp only [↓reduceIte, Bool.false_eq_true] at hP hQ; unfold fanGamShiftM0 at hP hQ; rw [gX, add_zero] at hP; rw [gY, add_zero] at hQ; obtain ⟨d0, hd0, hl0⟩ := S0.2 h1 rC ci hx.choose ho hx.2; obtain ⟨d1, hd1, hl1⟩ := S1.1 (Or.inr fun _ => ho1); simp only [eG1', Finset.sum_const_zero, add_zero] at hl1
        have hCL : cl = some (.sec0 rC.val (_mkC vb tid tc0 ((p0[rC.val]'(by rw [hLen0]; exact rC.isLt)).cs[ci]'hx.choose))) := hL
        exact hFn hd0 hd1 (cx := 0) (cy := 0) (c0 := cw) (c1 := 0) (by ring) (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.1, add_zero]; exact hP) (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.1, add_zero]; exact hQ) (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; exact hl0) (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; rw [add_zero]; exact hl1)
      · obtain ⟨ho, ho0, nx, ny⟩ := _sec_disj s1 s0 i1 i0 S.internalCore0_disjoint_internalCore1.symm dX1 dY1 (fun _ _ h => hpt.2.1 (Finset.mem_univ _) (Finset.mem_univ _) h.symm) (fun r r' => (p01 r' r).symm) S.core1_inj (mC s1 p1 hLen1 rC ci _ hx)
        have hP := pX.1 (Or.inr fun _ => nx); have hQ := pY.1 (Or.inr fun _ => ny); simp only [↓reduceIte, Bool.false_eq_true] at hP hQ; unfold fanGamShiftM0 at hP hQ; rw [gX, add_zero] at hP; rw [gY, add_zero] at hQ; obtain ⟨d1, hd1, hl1⟩ := S1.2 h1 rC ci hx.choose ho hx.2; obtain ⟨d0, hd0, hl0⟩ := S0.1 (Or.inr fun _ => ho0); simp only [eG0', Finset.sum_const_zero, add_zero] at hl0
        have hCL : cl = some (.sec1 rC.val (_mkC vb tid tc0 ((p1[rC.val]'(by rw [hLen1]; exact rC.isLt)).cs[ci]'hx.choose))) := hL
        exact hFn hd0 hd1 (cx := 0) (cy := 0) (c0 := 0) (c1 := cw) (by ring) (by rw [hCL, hFX]; dsimp [D2CutPlacement.optPortX]; rw [ev.2.2.1, add_zero]; exact hP) (by rw [hCL, hFY]; dsimp [D2CutPlacement.optPortY]; rw [ev.2.2.1, add_zero]; exact hQ) (by rw [hCL]; dsimp [D2CutPlacement.optSec0]; rw [add_zero]; exact hl0) (by rw [hCL]; dsimp [D2CutPlacement.optSec1]; exact hl1)
    · have h1 := Bool.eq_false_iff.mpr h1
      obtain ⟨d0, hd0, hl0⟩ := S0.1 (Or.inl h1); obtain ⟨d1, hd1, hl1⟩ := S1.1 (Or.inl h1)
      have he0 : cert.hd.e1f = 0 := by have hb : (cert.hd.e1f != 0) = false := hE1.trans h1; cases h : cert.hd.e1f with | zero => rfl | succ _ => rw [h] at hb; cases hb
      have hBT : b.gX + b.L0 + b.gY + b.L1 = D.B := by
        have h := L.outer_sum_eq_B0
        have hb1 : b.gX = L.gXEff := congrArg D2Bucket.gX hBL
        have hb2 : b.gY = L.gYEff := congrArg D2Bucket.gY hBL
        have hb3 : b.L0 = L.L0 := congrArg D2Bucket.L0 hBL
        have hb4 : b.L1 = L.L1 := congrArg D2Bucket.L1 hBL
        change _ = D.B - (if e1Flag = true then 1 else 0) at h
        simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at h; omega
      have hGN := d2_total_gam_slack_nonneg_M0 D hT bridge ctx.bndNode hSV hAux bi hbi hB he0 hBT (fun u t => by rw [ctx.hBndClean h1, ctx.hBndClean h1]; unfold DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep; rw [← Function.iterate_add_apply, Nat.add_comm]) (fun u => by have hp := ctx.hBndPer u; rwa [show D.B - (if e1Flag = true then 1 else 0) = D.B by simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]] at hp)
      have hC0 : cl = none := by
        have hF : (_uc).e1Flag = false := by rw [hSV.unified_e1_eq, hE1, h1]
        have hz := hCut.choose_spec.1
        cases hc : hCut.choose with
        | none => exact hc
        | some v =>
          rw [hc] at hz
          have hP' : ∀ (ef : Bool), ef = false →
              (match ef, some v with
               | false, none => True
               | true, some (.sec0 i c) => ∃ hi : i < (p0.map (_mkT vb sb tid tc0)).length, c ∈ (p0.map (_mkT vb sb tid tc0))[i].cutOpts.toList ∧ c.ordFaceIdx ∈ (p0.map (_mkT vb sb tid tc0))[i].faceIdxs.toList ∧ c.ordBndIdx ∈ (p0.map (_mkT vb sb tid tc0))[i].bndIdxs.toList
               | true, some (.sec1 i c) => ∃ hi : i < (p1.map (_mkT vb sb tid tc0)).length, c ∈ (p1.map (_mkT vb sb tid tc0))[i].cutOpts.toList ∧ c.ordFaceIdx ∈ (p1.map (_mkT vb sb tid tc0))[i].faceIdxs.toList ∧ c.ordBndIdx ∈ (p1.map (_mkT vb sb tid tc0))[i].bndIdxs.toList
               | true, some (.portX c) => c ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ∧ c.ordFaceIdx ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).faceIdxs.toList ∧ c.ordBndIdx ∈ (dp.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩).bndIdxs.toList
               | true, some (.portY c) => c ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ∧ c.ordFaceIdx ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).faceIdxs.toList ∧ c.ordBndIdx ∈ (dp.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩).bndIdxs.toList
               | _, _ => False) → False := fun ef hef hm => by subst hef; cases v <;> exact hm
          exact False.elim (hP' (_uc).e1Flag hF hz)
      have px := pX.1 (Or.inl h1); have py := pY.1 (Or.inl h1); simp only [↓reduceIte, Bool.false_eq_true] at px py
      have hE_sdd : sddGamShiftLoc D bridge _uc bi =
          ((gamSddShiftsQ _uc bi false).1 : ℝ) * normSq D bridge.d0 bridge.d1 +
          ((gamSddShiftsQ _uc bi false).2.1 : ℝ) * normSq D bridge.d1 bridge.pX +
          ((gamSddShiftsQ _uc bi false).2.2 : ℝ) * normSq D bridge.pX bridge.d0 +
          ((gamSddShiftsQ _uc bi true).1 : ℝ) * normSq D bridge.d1 bridge.d0 +
          ((gamSddShiftsQ _uc bi true).2.1 : ℝ) * normSq D bridge.d0 bridge.pY +
          ((gamSddShiftsQ _uc bi true).2.2 : ℝ) * normSq D bridge.pY bridge.d1 := by unfold sddGamShiftLoc; ring
      have hE_x : fanGamShiftM0 D ctx.bndNode _uc bi b bridge.pX 0 b.gX 0 (some false) false =
          ∑ a ∈ Finset.range b.gX,
            (((gamSoPortShiftsQ _uc bi false b.gX a).1 : ℝ) * normSq D (_own (ctx.bndNode (0 + a + 1))) bridge.pX +
             ((gamSoPortShiftsQ _uc bi false b.gX a).2 : ℝ) * normSq D bridge.pX (_own (ctx.bndNode (0 + a))) +
             ((gamPortArcLShiftQ _uc bi false a : ℝ) * scaledPolarGap D (ctx.bndNode (0 + a))) +
             ((gamPortRadShiftsQ _uc bi b false b.gX a).1 : ℝ) * (scaledNormRadius D (_own (ctx.bndNode (0 + a))) - M0) -
             ((gamPortRadShiftsQ _uc bi b false b.gX a).2 : ℝ) * (scaledNormRadius D (_own (ctx.bndNode (0 + a + 1))) - M0)) := by
        unfold fanGamShiftM0; exact Finset.sum_congr rfl fun a _ => by dsimp only
      have hE_y : fanGamShiftM0 D ctx.bndNode _uc bi b bridge.pY (b.gX + b.L0) b.gY 0 (some true) false =
          ∑ a ∈ Finset.range b.gY,
            (((gamSoPortShiftsQ _uc bi true b.gY a).1 : ℝ) * normSq D (_own (ctx.bndNode (b.gX + b.L0 + a + 1))) bridge.pY +
             ((gamSoPortShiftsQ _uc bi true b.gY a).2 : ℝ) * normSq D bridge.pY (_own (ctx.bndNode (b.gX + b.L0 + a))) +
             ((gamPortArcLShiftQ _uc bi true a : ℝ) * scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + a))) +
             ((gamPortRadShiftsQ _uc bi b true b.gY a).1 : ℝ) * (scaledNormRadius D (_own (ctx.bndNode (b.gX + b.L0 + a))) - M0) -
             ((gamPortRadShiftsQ _uc bi b true b.gY a).2 : ℝ) * (scaledNormRadius D (_own (ctx.bndNode (b.gX + b.L0 + a + 1))) - M0)) := by
        unfold fanGamShiftM0; exact Finset.sum_congr rfl fun a _ => by dsimp only
      have hE_a0 : (∑ u ∈ Finset.range b.L0, arcGamTermM0 D ctx.bndNode _uc bi b false u) =
          ∑ u ∈ Finset.range b.L0,
            ((gamSectorLShiftQ _uc bi false : ℝ) * scaledPolarGap D (ctx.bndNode (b.gX + u)) +
             (if u = 0 ∧ b.gX = 0 then (gamFirstSectorRadShiftQ _uc bi : ℝ) * (scaledNormRadius D (_own (ctx.bndNode b.gX)) - M0) else 0)) := by
        exact Finset.sum_congr rfl fun u _ => by unfold arcGamTermM0; simp only [Bool.false_eq_true, ↓reduceIte]
      have hE_a1 : (∑ u ∈ Finset.range b.L1, arcGamTermM0 D ctx.bndNode _uc bi b true u) =
          ∑ u ∈ Finset.range b.L1,
            ((gamSectorLShiftQ _uc bi true : ℝ) * scaledPolarGap D (ctx.bndNode (b.gX + b.L0 + b.gY + u)) +
             (if u = 0 ∧ b.gY = 0 then (gamFirstSectorRadShiftQ _uc bi : ℝ) * (scaledNormRadius D (_own (ctx.bndNode (b.gX + b.L0 + b.gY))) - M0) else 0)) := by
        exact Finset.sum_congr rfl fun u _ => by unfold arcGamTermM0; simp only [↓reduceIte]
      exact ⟨d0 + d1, _, add_nonneg hd0 hd1, hGN, by
        rw [hTl.1 (show D2OuterBoundaryRegime D false from h1 ▸ hBnd), hCS, hBF, hBP, show cl = none from hC0, hFX, hFY]
        dsimp [D2CutPlacement.optSec0, D2CutPlacement.optSec1, D2CutPlacement.optPortX, D2CutPlacement.optPortY]
        rw [ev.2.2.1, ev.2.2.1]
        have h0' := hl0; have h1' := hl1
        rw [show (∑ r : Fin s0.a, secGamShiftK s0 r) = (if b.gX = 0 then (gamSoZeroPortShiftQ _uc bi false : ℝ) * normSq D bridge.pX (_own (ctx.bndNode 0)) else 0) + (if b.gY = 0 then (gamSoZeroPortShiftQ _uc bi true : ℝ) * normSq D (_own (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) + (∑ u ∈ Finset.range b.L0, arcGamTermM0 D ctx.bndNode _uc bi b false u) from hG0, hE_a0] at h0'
        rw [show (∑ r : Fin s1.a, secGamShiftK s1 r) = ∑ u ∈ Finset.range b.L1, arcGamTermM0 D ctx.bndNode _uc bi b true u from hG1, hE_a1] at h1'
        rw [hE_sdd] at hSdd; rw [hE_x] at px; rw [hE_y] at py
        dsimp only [b] at px py h0' h1' ⊢
        have hPd' := hPd; rw [show (-2 : ℝ) * Real.pi * ctx.W.L = -(2 * Real.pi * ctx.W.L) by ring] at hPd'
        have hSum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hSdd px) py) h0') h1') (add_le_add hPd'.le hB0)
        dsimp only [b, bktAt] at hSum ⊢
        have hRAlg : ∀ (sf fx fy e0 e1 pv0 pv1 piB b0 : ℝ),
            sf + fx + fy + (e0 + pv0) + (e1 + pv1) + (piB - pv0 - pv1 + b0) =
            sf + piB + b0 + e0 + e1 + fx + fy := fun _ _ _ _ _ _ _ _ _ => by ring
        have hLAlg : ∀ (fxy px0 py0 s0s s1s L0 Lp sdd gx0 gy0 z0 z1 a0 a1 b0 : ℝ),
            fxy + px0 + py0 + s0s + s1s - L0 - Lp + (d0 + d1) + (sdd + gx0 + gy0 + z0 + z1 + a0 + a1 + b0) =
            (fxy + sdd) + (px0 + gx0) + (py0 + gy0) + (s0s + d0 + (z0 + z1 + a0)) + (s1s + d1 + a1) + ((-L0 - Lp) + b0) :=
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
        refine le_trans (le_of_eq ?_) (le_trans hSum (le_of_eq ?_))
        · exact hLAlg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        · dsimp only [s0, s1, k302_secData0, k302_secData1, b, bktAt, oc]
          exact hRAlg _ _ _ _ _ _ _ _ _⟩
  exact ⟨auto, ⟨{ W := ctx.W, hpsi := fun k => by rw [ctx.hWwL k, ctx.hWwR (ownerPrev D k)]; norm_num, oracleCert := oc, delaunaySlack := hSl.choose, eq78Slack := hSl.choose_spec.choose, delaunaySlack_nonneg := hSl.choose_spec.choose_spec.1, eq78Slack_nonneg := hSl.choose_spec.choose_spec.2.1, partition_atom_le := hSl.choose_spec.choose_spec.2.2 }⟩⟩

end Sec4C

/-- Split-33 pair certificate assignment predicate (`13` pairs / `33` bundles). -/
abbrev D2Split33PairOk (oracle : OnlineK2Oracle) (sp : D2SplitPairPartition) (payloads : List Payload) : Prop :=
  payloads.length = sp.bundleIdxs.length ∧ (∀ p ∈ payloads, checkK302PayloadFullTight oracle p = true) ∧
  let reqCanon := DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumCanonByL sp.a0 sp.a1
  ∀ (p : Nat), p < sp.bundleIdxs.length → ∃ (pl : Payload) (data : Array Int) (cert : K302FullCert),
    payloads[p]? = some pl ∧ pl.decode = some data ∧ decodeK302FullCert data = some cert ∧
    cert.hd.nTarget = 30 ∧ cert.hd.B = 17 ∧ cert.hd.e1f = 0 ∧ cert.hd.gmc = 3 ∧ cert.hd.gmt = 3 ∧ cert.hd.gmm = 3 ∧ cert.hd.ac4 = true ∧ cert.hd.ac6 = false ∧
    (sp.a0, sp.a1) ∈ cert.aPairs.toList ∧ (∀ b ∈ selectOwned reqCanon sp.owners p, ofCovBucket b ∉ cert.exclBkts)

/-- Exact shard-cover witness matching all `60/60` accepted `SectorDP` bundles. -/
inductive D2TightCertCover (oracle : OnlineK2Oracle) (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) (ha0 : attachedLeafCount D = 0) (hq0 : quadCapCount D = 0)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (e1Flag : Bool) (he1 : singleEarCount D = if e1Flag then 1 else 0) where
  | single (payload : Payload) (data : Array Int) (cert : K302FullCert) (hPay : checkK302PayloadFullTight oracle payload = true) (hDec : payload.decode = some data) (hCert : decodeK302FullCert data = some cert) (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : cert.hd.e1f = if e1Flag then 1 else 0) (hPairMem : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b'; (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList) (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt) (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0) (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0) (hMinMax : 0 < cert.hd.gmm → cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D) (hExclNil : cert.exclBkts = [])
  | mirror (payload : Payload) (data : Array Int) (cert : K302FullCert) (hPay : checkK302PayloadFullTight oracle payload = true) (hDec : payload.decode = some data) (hCert : decodeK302FullCert data = some cert) (hMirrorOnly : ∀ b ∈ cert.exclBkts, (toCovBucket b).isCanonical = false) (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : cert.hd.e1f = if e1Flag then 1 else 0) (hPairMem : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b'; (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList) (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt) (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0) (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0) (hMinMax : 0 < cert.hd.gmm → cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D)
  | split33 (hB17 : D.B = 17) (hE1F : e1Flag = false) (hPairMem13 : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b'; (min S.a0 S.a1, max S.a0 S.a1) ∈ ([(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)] : List (Nat × Nat))) (hgMaxCore : maxCoreFanDegree D ≤ 3) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s ≤ 3) (hC6 : doublePocketCount D = 0) (hMinMax : 3 ≤ maxCoreFanDegree D ∨ 3 ≤ maxTipFanDegree D) (hAssign : ∀ sp ∈ d2Split33Table, ∃ payloads, D2Split33PairOk oracle sp payloads)

private theorem _bkt_mm (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {gC gT gM : Nat} (hgC : ∀ s ∈ deepShellSites D, physicalEffFan D hT hCore hBnd s ≤ gC) (hgT : ∀ s ∈ pureShellSites D, physicalEffFan D hT hCore hBnd s ≤ gT) (hMM : 0 < gM → ∃ s ∈ ShellSites D, gM ≤ physicalEffFan D hT hCore hBnd s) :
    let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
    gM = 0 ∨ gM ≤ L.gXEff ∨ gM ≤ L.gYEff ∨ (2 ≤ S.a0 ∧ gM ≤ L.L0 ∧ gM ≤ gC) ∨ (2 ≤ S.a1 ∧ gM ≤ L.L1 ∧ gM ≤ gC) ∨ (1 ≤ L.pockets0.card ∧ gM ≤ L.L0 ∧ gM ≤ gT) ∨ (1 ≤ L.pockets1.card ∧ gM ≤ L.L1 ∧ gM ≤ gT) := by
  intro L; by_cases h0 : gM = 0; · exact Or.inl h0
  obtain ⟨s, hs, hg⟩ := hMM (Nat.pos_of_ne_zero h0); let ef := physicalEffFan D hT hCore hBnd
  have hS0 := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sum_effFan_internalCore0_add_pockets0 D hT hReg S hCore hPockets hBnd; have hS1 := DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sum_effFan_internalCore1_add_pockets1 D hT hReg S hCore hPockets hBnd
  rw [S.shellSites_eq_union.1, ← L.pockets_union] at hs; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with (((rfl | rfl) | h) | h) | (h | h)
  · exact Or.inr (Or.inl (hg.trans (by unfold PhysicalD2SectorLayout.gXEff physicalEffFan; cases e1Flag with | false => exact Nat.le_add_right _ _ | true => have hce : ∀ sC : Fin D.m, (if bridge.pX = sC then 1 else 0) ≤ if some (DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.classifyCutRegion S L.pockets0 sC) = some .portX then 1 else 0 := fun sC => by { dsimp only [DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.classifyCutRegion]; by_cases h1 : sC = bridge.pX <;> by_cases h2 : sC = bridge.pY <;> by_cases h3 : sC ∈ S.internalCore0 ∪ L.pockets0 <;> simp [h1, h2, h3, Ne.symm, bridge.pX_ne_pY, bridge.pX_ne_pY.symm] }; exact Nat.add_le_add_left (hce _) _)))
  · exact Or.inr (Or.inr (Or.inl (hg.trans (by unfold PhysicalD2SectorLayout.gYEff physicalEffFan; cases e1Flag with | false => exact Nat.le_add_right _ _ | true => have hce : ∀ sC : Fin D.m, (if bridge.pY = sC then 1 else 0) ≤ if some (DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.classifyCutRegion S L.pockets0 sC) = some .portY then 1 else 0 := fun sC => by { dsimp only [DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.classifyCutRegion]; by_cases h1 : sC = bridge.pX <;> by_cases h2 : sC = bridge.pY <;> by_cases h3 : sC ∈ S.internalCore0 ∪ L.pockets0 <;> simp [h1, h2, h3, Ne.symm, bridge.pX_ne_pY.symm] }; exact Nat.add_le_add_left (hce _) _))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S.a0_ge_two, hg.trans ((Finset.single_le_sum (f := ef) (fun _ _ => Nat.zero_le _) h).trans (by rw [← hS0]; exact Nat.le_add_right _ _)), hg.trans (hgC s (by rw [S.deepShellSites_eq_union]; simp [h]))⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨S.a1_ge_two, hg.trans ((Finset.single_le_sum (f := ef) (fun _ _ => Nat.zero_le _) h).trans (by rw [← hS1]; exact Nat.le_add_right _ _)), hg.trans (hgC s (by rw [S.deepShellSites_eq_union]; simp [h]))⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.card_pos.mpr ⟨s, h⟩, hg.trans ((Finset.single_le_sum (f := ef) (fun _ _ => Nat.zero_le _) h).trans (by rw [← hS0]; exact Nat.le_add_left _ _)), hg.trans (hgT s (by rw [← L.pockets_union]; exact Finset.mem_union_left _ h))⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Finset.card_pos.mpr ⟨s, h⟩, hg.trans ((Finset.single_le_sum (f := ef) (fun _ _ => Nat.zero_le _) h).trans (by rw [← hS1]; exact Nat.le_add_left _ _)), hg.trans (hgT s (by rw [← L.pockets_union]; exact Finset.mem_union_right _ h))⟩)))))

private theorem _refute_one {oracle : OnlineK2Oracle} {payload : Payload} (hPay : checkK302PayloadFullTight oracle payload = true) {data : Array Int} (hDec : payload.decode = some data) {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge)
    (ha0 : attachedLeafCount D = 0) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : cert.hd.e1f = if e1Flag then 1 else 0)
    (hCan : (physicalD2SectorLayout_of_data D hT (regimeD2_of_m30_d2 D hT hm30 hd2) S (coreBlockCover_of_cover D hT ha0) hPockets hBnd).toBucket.isCanonical = true)
    (hPM : (S.a0, S.a1) ∈ cert.aPairs.toList) (hgC0 : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc) (hgT0 : ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0) (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0) (hMM0 : 0 < cert.hd.gmm → cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D)
    (hNE : (physicalD2SectorLayout_of_data D hT (regimeD2_of_m30_d2 D hT hm30 hd2) S (coreBlockCover_of_cover D hT ha0) hPockets hBnd).toBucket ∉ cert.exclBkts) : False := by
  let hReg := regimeD2_of_m30_d2 D hT hm30 hd2; let hCore := coreBlockCover_of_cover D hT ha0; let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
  obtain ⟨_, _, hD', hC', hRun, hAux⟩ := checkK302PayloadFullTight_sound hPay; rcases Option.some.inj (hDec.symm.trans hD') with rfl; rcases Option.some.inj (hCert.symm.trans hC') with rfl
  obtain ⟨sb, vb, hSV⟩ := k302_verifiedBundle_of_payload hRun hDec hCert
  have hEn : enumerateD2Buckets cert.aPairs 30 D.B cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 (if e1Flag then 1 else 0) 1 = some vb.enumBkts := by simpa [hN, hB, hE1, vb.header_zm] using vb.enum_eq
  have hCE := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2Bucket_canonicalize_of_isCanonical hCan; have hgC := hgMaxCore_of_bound D hgC0; have hE1B : (cert.hd.e1f != 0) = e1Flag := by rw [hE1]; cases e1Flag <;> rfl
  have hgCE := fun s hs => (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgC s hs); have hgTE := fun s hs => (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.physicalEffFan_le_fan_add D hT hCore hBnd s).trans (hgT0 s hs)
  obtain ⟨bs, hE', hm⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.dataLayout_bucket_mem_enumerateD2Buckets D hT hReg S hCore hPockets hBnd (DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumerateD2Buckets_sound hEn).2.2.2.2.1 (by dsimp only [L] at hCE ⊢; rw [hCE]; exact hPM) hgC hgT0 hC4 hC6 (_bkt_mm D hT hReg S hCore hPockets hBnd hgCE hgTE (hMinMaxSite_of_core_or_tip D hT hCore hBnd hMM0))
  have := Option.some.inj (hE'.symm.trans hEn); subst this; rw [hCE] at hm
  have hCv := List.all_eq_true.mp vb.family_complement L.toBucket hm; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_singleton, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hCv
  rcases hCv with ⟨_, rfl, dp, hM, hEq⟩ | hEx
  · exact DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.d2_bucket_partition_excluded (bundles := [vb.unifiedCert]) (expectedBkts := [L.toBucket])
      (by unfold checkD2BundlePartition; simp only [List.all_eq_true, List.any_eq_true, List.mem_singleton, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]; intro _ hb; subst hb; exact ⟨vb.unifiedCert, rfl, ⟨dp, hM, hEq⟩⟩)
      (by simp [vb.check_bundle]) (List.mem_singleton_self L.toBucket) (fun _ hc dp' hM' hEq' => by
        simp only [List.mem_singleton] at hc; subst hc
        have hmem := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hM')
        have hD : vb.unifiedCert.bucketDPs.getD hmem.choose defaultBucketDP = dp' := by rw [array_getD_eq_getElem _ hmem.choose_spec.choose, hmem.choose_spec.choose_spec]
        have hEx := _bkt_om (hReg := hReg) (hbi := by rw [← vb.bucketDPs_size]; exact hmem.choose_spec.choose) hSV hAux hN hB hE1B (by rw [hD]; exact hEq') hgCE hgTE hC4 hC6 (fun h3 => hMinMaxSite_of_core_or_tip D hT hCore hBnd hMM0 (by omega))
        exact DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.d2BucketRealization_of_cover hT vb.check_bundle hM' (hD ▸ DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2PhysicalBinding_of_generated_cert (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd) hEx.choose (Classical.choice hEx.choose_spec)))
  · exact hNE hEx

/-- Final closed `d2Mirror12` mirror-only bundle exclusion theorem (`0` open closure hypotheses). -/
theorem d2_mirror_pair_final_closed {oracle : OnlineK2Oracle} {payload : Payload} (hPay : checkK302PayloadFullTight oracle payload = true) {data : Array Int} (hDec : payload.decode = some data) {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert) (hMirrorOnly : ∀ b ∈ cert.exclBkts, (toCovBucket b).isCanonical = false)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) (bridge : TwoDeepBridge D) (ha0 : attachedLeafCount D = 0) (hq0 : quadCapCount D = 0) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (he1 : singleEarCount D = if e1Flag then 1 else 0)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : cert.hd.e1f = if e1Flag then 1 else 0) (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt) (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0) (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0) (hMinMax : 0 < cert.hd.gmm → cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D) (hPairMem : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b'; (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList) : False := by
  let hBnd0 := d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 e1Flag he1; obtain ⟨isR, _, S', hC', hXY, hPr⟩ := exists_reflected_canonical_gX_le_gY D hT hm30 hd2 bridge ha0 hPockets hBnd0
  exact _refute_one hPay hDec hCert (optReflectCover isR D) (optReflectCover_residualTarget isR D hT) ((optReflectCover_m isR D).trans hm30) ((optReflectCover_deepCount isR D).trans hd2) S' ((optReflectCover_attachedLeafCount isR D hT.1).trans ha0) (optReflectCover_pockets isR D hPockets) (optReflectCover_d2OuterBoundaryRegime isR D hT.1 hBnd0) hN (hB.trans (optReflectCover_B isR D).symm) hE1 hC' (by dsimp [PhysicalD2SectorLayout.toBucket] at hPr; rw [hPr]; exact hPairMem bridge) (by rw [optReflectCover_maxCoreFanDegree isR D hT.1]; exact hgMaxCore) (fun s hs => by cases isR <;> [exact hgMaxTip s hs; (rw [reflectCover_fanDegree D hT.1]; exact hgMaxTip s (by rwa [← reflectCover_pureShellSites D]))]) (by rw [optReflectCover_singlePocketCount]; exact hC4) (by rw [optReflectCover_doublePocketCount]; exact hC6) (by rw [optReflectCover_maxCoreFanDegree isR D hT.1, optReflectCover_maxTipFanDegree isR D hT.1]; exact hMinMax) (fun hM => by have hF := hMirrorOnly _ hM; simp only [toCovBucket, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.D2Bucket.isCanonical] at hF; exact (decide_eq_false_iff_not.mp hF) hXY)

/-- Final closed single-bundle `d = 2` exclusion theorem (`0` open closure hypotheses). -/
theorem d2_bundle_final_closed {oracle : OnlineK2Oracle} {payload : Payload} (hPay : checkK302PayloadFullTight oracle payload = true) {data : Array Int} (hDec : payload.decode = some data) {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert) (hExclNil : cert.exclBkts = [])
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) (bridge : TwoDeepBridge D) (ha0 : attachedLeafCount D = 0) (hq0 : quadCapCount D = 0) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (he1 : singleEarCount D = if e1Flag then 1 else 0)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : cert.hd.e1f = if e1Flag then 1 else 0) (hPairMem : ∀ b' : TwoDeepBridge D, let S := TwoDeepSectorData.ofBridge D b'; (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList) (hgMaxCore : maxCoreFanDegree D + (if e1Flag then 1 else 0) ≤ cert.hd.gmc) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt) (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0) (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0) (hMinMax : 0 < cert.hd.gmm → cert.hd.gmm ≤ maxCoreFanDegree D ∨ cert.hd.gmm ≤ maxTipFanDegree D) : False :=
  d2_mirror_pair_final_closed hPay hDec hCert (by simp [hExclNil]) D hT hm30 hd2 bridge ha0 hq0 hPockets he1 hN hB hE1 hgMaxCore hgMaxTip hC4 hC6 hMinMax hPairMem

/-- Final closed `d2Split33` single split-pair exclusion theorem (`0` open closure hypotheses). -/
theorem d2_split_pair_final_closed {oracle : OnlineK2Oracle} (sp : D2SplitPairPartition) (hSpMem : sp ∈ d2Split33Table) (payloads : List Payload) (hOk : D2Split33PairOk oracle sp payloads)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) (bridge : TwoDeepBridge D) (ha0 : attachedLeafCount D = 0) (hq0 : quadCapCount D = 0) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (hB17 : D.B = 17) (he1 : singleEarCount D = 0)
    (hPairEq : let S := TwoDeepSectorData.ofBridge D bridge; (min S.a0 S.a1, max S.a0 S.a1) = (sp.a0, sp.a1)) (hgMaxCore : maxCoreFanDegree D ≤ 3) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s ≤ 3) (hC6 : doublePocketCount D = 0) (hMinMax : 3 ≤ maxCoreFanDegree D ∨ 3 ≤ maxTipFanDegree D) : False := by
  obtain ⟨_, hPays, hParts⟩ := hOk; let hBnd0 := d2OuterBoundaryRegime_of_quadCap_zero D hT hq0 false he1
  obtain ⟨isR, _, S', hC', hXY, hPr⟩ := exists_reflected_canonical_gX_le_gY D hT hm30 hd2 bridge ha0 hPockets hBnd0
  have hSp := hPr.trans hPairEq; have hSum : sp.a0 + sp.a1 ≤ 11 := decide_eq_true_eq.mp (List.all_eq_true.mp (by decide +kernel : d2Split33Table.all (fun s => decide (s.a0 + s.a1 ≤ 11)) = true) sp hSpMem)
  have hOrd : sp.a0 ≤ sp.a1 := decide_eq_true_eq.mp (List.all_eq_true.mp (by decide +kernel : d2Split33Table.all (fun s => decide (s.a0 ≤ s.a1)) = true) sp hSpMem)
  let D' := optReflectCover isR D; let hT' := optReflectCover_residualTarget isR D hT; have hm' := (optReflectCover_m isR D).trans hm30; have hd' := (optReflectCover_deepCount isR D).trans hd2; have ha' := (optReflectCover_attachedLeafCount isR D hT.1).trans ha0
  let hRg := regimeD2_of_m30_d2 D' hT' hm' hd'; let hCr := coreBlockCover_of_cover D' hT' ha'; let hPk := optReflectCover_pockets isR D hPockets; let hBn := optReflectCover_d2OuterBoundaryRegime isR D hT.1 hBnd0; have hB' : D'.B = 17 := (optReflectCover_B isR D).trans hB17
  have gC' : maxCoreFanDegree D' + (if false then 1 else 0) ≤ 3 := by rw [optReflectCover_maxCoreFanDegree isR D hT.1]; simpa using hgMaxCore
  have gT' : ∀ s ∈ pureShellSites D', fanDegree D' s + (if false then 1 else 0) ≤ 3 := fun s hs => by cases isR <;> [simpa using hgMaxTip s hs; (rw [reflectCover_fanDegree D hT.1]; simpa using hgMaxTip s (by rwa [← reflectCover_pureShellSites D]))]
  have c6' : doublePocketCount D' = 0 := (optReflectCover_doublePocketCount isR D).trans hC6; have mM' : 0 < 3 → 3 ≤ maxCoreFanDegree D' ∨ 3 ≤ maxTipFanDegree D' := fun _ => by rw [optReflectCover_maxCoreFanDegree isR D hT.1, optReflectCover_maxTipFanDegree isR D hT.1]; exact hMinMax
  let L' := physicalD2SectorLayout_of_data D' hT' hRg S' hCr hPk hBn; have hCE := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.d2Bucket_canonicalize_of_isCanonical hC'
  obtain ⟨bs, hE', hm⟩ := DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.dataLayout_bucket_mem_enumerateD2Buckets (aPairs := #[(sp.a0, sp.a1)]) (allowC4 := true) (allowC6 := false) D' hT' hRg S' hCr hPk hBn (fun p hp => by rcases List.mem_singleton.mp hp with rfl; rw [hB']; exact hSum) (by dsimp only [L'] at hCE ⊢; rw [hCE]; dsimp only [PhysicalD2SectorLayout.toBucket] at hSp ⊢; simp [hSp]) (hgMaxCore_of_bound D' gC') gT' (fun h => Bool.noConfusion h) (fun _ => c6') (_bkt_mm D' hT' hRg S' hCr hPk hBn (fun s hs => (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.physicalEffFan_le_fan_add D' hT' hCr hBn s).trans (hgMaxCore_of_bound D' gC' s hs)) (fun s hs => (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.physicalEffFan_le_fan_add D' hT' hCr hBn s).trans (gT' s hs)) (hMinMaxSite_of_core_or_tip D' hT' hCr hBn mM'))
  rw [hCE] at hm; rw [hB'] at hE'
  obtain ⟨p, hp, hOw⟩ := DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.checkD2SplitPairExact_sound_byL (List.all_eq_true.mp d2Split33_1551_exact_ok.2.2.2 sp hSpMem) (toCovBucket L'.toBucket) ((DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable.enumCanonByL_perm sp.a0 sp.a1).mem_iff.mpr (List.mem_filter.mpr ⟨(mem_activePartition_enumerateD2Buckets_iff (aPairs := [(sp.a0, sp.a1)]) (B := 17) (gMaxCore := 3) (gMaxTip := 3) (gMinMax := 3) (allowC4 := 1) (allowC6 := 0) (e1Flag := 0) (by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hOrd) hE' L'.toBucket).mp hm, decide_eq_true hXY⟩))
  obtain ⟨pl, data, cert, hPl, hDec, hCert, hN, hB17c, hE1c, hgmc, hgmt, hgmm, hac4, _, hPC, hNE⟩ := hParts p hp
  exact _refute_one (hPays pl (List.mem_of_getElem? hPl)) hDec hCert D' hT' hm' hd' S' ha' hPk hBn hN (hB17c.trans hB'.symm) hE1c hC' (by dsimp only [PhysicalD2SectorLayout.toBucket] at hSp; rw [hSp]; exact hPC) (by rw [hgmc]; exact gC') (by rw [hgmt]; exact gT') (fun h => by rw [hac4] at h; cases h) (fun _ => c6') (by rw [hgmm]; exact mM') (by have h := hNE _ hOw; rwa [ofCovBucket_toCovBucket] at h)

/-- Final closed all-13-pair `d2Split33` exclusion theorem (`33` bundles / `1,551` canonical buckets). -/
theorem d2_split33_all_pairs_final_closed {oracle : OnlineK2Oracle} (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) (bridge : TwoDeepBridge D) (ha0 : attachedLeafCount D = 0) (hq0 : quadCapCount D = 0) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (hB17 : D.B = 17) (he1 : singleEarCount D = 0) (hPairMem13 : let S := TwoDeepSectorData.ofBridge D bridge; (min S.a0 S.a1, max S.a0 S.a1) ∈ ([(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)] : List (Nat × Nat))) (hgMaxCore : maxCoreFanDegree D ≤ 3) (hgMaxTip : ∀ s ∈ pureShellSites D, fanDegree D s ≤ 3) (hC6 : doublePocketCount D = 0) (hMinMax : 3 ≤ maxCoreFanDegree D ∨ 3 ≤ maxTipFanDegree D) (hAssign : ∀ sp ∈ d2Split33Table, ∃ payloads, D2Split33PairOk oracle sp payloads) : False := by
  obtain ⟨sp, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp (by decide +kernel : ([(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)] : List (Nat × Nat)).all (fun pr => d2Split33Table.any (fun sp => (sp.a0, sp.a1) == pr)) = true) _ hPairMem13)
  obtain ⟨payloads, hOk⟩ := hAssign sp hm; exact d2_split_pair_final_closed sp hm payloads hOk D hT hm30 hd2 bridge ha0 hq0 hPockets hB17 he1 (beq_iff_eq.mp he).symm hgMaxCore hgMaxTip hC6 hMinMax

/-- Final unconditional `d = 2` dichotomy exclusion (`0` open closure hypotheses). -/
theorem d2_full_dichotomy_final_closed {oracle : OnlineK2Oracle} (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2) (ha0 : attachedLeafCount D = 0) (hq0 : quadCapCount D = 0) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) (e1Flag : Bool) (he1 : singleEarCount D = if e1Flag then 1 else 0) (hCov : D2TightCertCover oracle D hT hm30 hd2 ha0 hq0 hPockets e1Flag he1) : False := by
  let b := twoDeepBridge_of_cover D hT hm30 hd2
  cases hCov with
  | single p d c hP hD hC hN hB hE hPM gC gT c4 c6 mM hX => exact d2_bundle_final_closed hP hD hC hX D hT hm30 hd2 b ha0 hq0 hPockets he1 hN hB hE hPM gC gT c4 c6 mM
  | mirror p d c hP hD hC hM hN hB hE hPM gC gT c4 c6 mM => exact d2_mirror_pair_final_closed hP hD hC hM D hT hm30 hd2 b ha0 hq0 hPockets he1 hN hB hE gC gT c4 c6 mM hPM
  | split33 h17 hEF hP13 gC gT c6 mM hA => subst hEF; exact d2_split33_all_pairs_final_closed D hT hm30 hd2 b ha0 hq0 hPockets h17 he1 (hP13 b) gC gT c6 mM hA

end DiskCovering.N30.Lower.Residual.TwoDeep.OracleExclusion

end
