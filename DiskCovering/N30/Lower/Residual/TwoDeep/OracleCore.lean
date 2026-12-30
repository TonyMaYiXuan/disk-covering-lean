module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
public import DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
public import DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
public import DiskCovering.N30.Lower.Residual.TwoDeep.WitnessWiring
public import DiskCovering.N30.Lower.Residual.TwoDeep.OracleAlignment
public import DiskCovering.N30.Lower.Residual.TwoDeep.TightAlignment
public import DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Complete `d = 2` online-K2 oracle alignment and final dispatch-ready residual exclusion theorems. -/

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

/-! ## Section 4C: Complete `K302PhysicalOracleAlignment` Closure (`gam = 0` & `gam > 0`, `e1 = 0` & `e1 = 1`) -/

lemma array_getD_natAbs_le_foldl (a : Array Int) (init i : Nat) :
    (a.getD i 0).natAbs ≤ a.foldl (fun m x => max m x.natAbs) init := by
  have hL : ∀ (xs : List Int) (m : Nat), m ≤ xs.foldl (fun acc x => max acc x.natAbs) m ∧
      ∀ x ∈ xs, x.natAbs ≤ xs.foldl (fun acc y => max acc y.natAbs) m := by
    intro xs; induction xs with
    | nil => intro m; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x r ih =>
      intro m; dsimp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max m x.natAbs)
      exact ⟨(le_max_left _ _).trans h1, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hr
        · exact (le_max_right _ _).trans h1
        · exact h2 y hr⟩
  rw [← Array.foldl_toList]
  by_cases hi : i < a.size
  · rw [array_getD_eq_getElem a hi]
    exact (hL a.toList init).2 _ (Array.getElem_mem_toList hi)
  · simp [Array.getD, hi]

lemma list_forall2_getElem {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) :
    xs.length = ys.length ∧ ∀ k (hk : k < xs.length), R (xs[k]'hk) (ys[k]'(by have := h.length_eq; omega)) := by
  induction h with
  | nil => exact ⟨rfl, fun _ hk => by simp at hk⟩
  | cons hr _ ih =>
    refine ⟨by simp [ih.1], fun k hk => ?_⟩
    cases k with
    | zero => exact hr
    | succ k' => exact ih.2 k' (by simp at hk; omega)

lemma list_isSubseq_map {α β : Type _} {xs ys : List α} (f : α → β) (h : IsSubseq xs ys) :
    IsSubseq (xs.map f) (ys.map f) := by
  induction h with
  | nil _ => exact .nil _
  | skip _ ih => exact .skip ih
  | cons _ ih => exact .cons ih

lemma list_foldl_walk_map {α β : Type _} (src dst : α → Nat) (src' dst' : β → Nat)
    (f : α → β) (hS : ∀ x, src' (f x) = src x) (hD : ∀ x, dst' (f x) = dst x) (xs : List α) (cur : Option Nat) :
    (xs.map f).foldl (fun c t => if c == some (src' t) then some (dst' t) else none) cur =
      xs.foldl (fun c t => if c == some (src t) then some (dst t) else none) cur := by
  induction xs generalizing cur with
  | nil => rfl
  | cons x r ih => simp only [List.map_cons, List.foldl_cons, hS, hD]; exact ih _

lemma d2_k2Oracle302_empty_vals
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : D2BundleCert} (W : GlobalDualWeights D) (O : D2CertifiedK2Oracle302 cert) :
    let oc := d2_k2Oracle302_of_cover D hT W O ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) none
    (∀ idx, oc.faceVal idx = (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)) ∧
    (∀ idx, oc.bndOrdVal idx = (cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ)) ∧
    (∀ idx, oc.bndCutVal idx = (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)) := by
  refine ⟨fun idx => ?_, fun idx => ?_, fun _ => rfl⟩ <;>
    simp [d2_k2Oracle302_of_cover, DiskCovering.N30.Lower.Residual.FlowDuality.Realization.finsetSupOr]

lemma finRotate_iter_val_loc {k : ℕ} (t : ℕ) (x : Fin k) :
    ((finRotate k)^[t] x).val = (x.val + t) % k := by
  induction t generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 t]

lemma finset_triple_perm_loc {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} ∧ ({a, b, c} : Finset α) = {a, c, b} ∧
    ({a, b, c} : Finset α) = {b, c, a} ∧ ({a, b, c} : Finset α) = {c, a, b} ∧
    ({a, b, c} : Finset α) = {c, b, a} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

lemma list_map_sum_eq_finset_range_loc {α : Type*} (xs : List α) {n : Nat}
    (hlen : xs.length = n) (f : α → ℝ) :
    (xs.map f).sum = ∑ t ∈ Finset.range n, if h : t < n then f (xs[t]'(hlen.symm ▸ h)) else 0 := by
  induction xs generalizing n with
  | nil => subst hlen; simp
  | cons x r ih =>
    have hn : n = r.length + 1 := hlen.symm; subst hn
    rw [List.map_cons, List.sum_cons, ih rfl, Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_comm]; congr 1
    exact Finset.sum_congr rfl fun t ht => by
      have ht' : t < r.length := Finset.mem_range.mp ht
      simp only [ht', Nat.succ_lt_succ ht', ↓reduceDIte, List.getElem_cons_succ]

lemma list_map_sum_eq_fin_sum_loc {α : Type*} (xs : List α) (n : Nat)
    (hlen : xs.length = n) (f : α → ℝ) :
    (xs.map f).sum = ∑ r : Fin n, f (xs[r.val]'(hlen.symm ▸ r.isLt)) := by
  rw [list_map_sum_eq_finset_range_loc xs hlen f, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ => by simp [r.isLt]

lemma cornerBaseLx_ek_pos_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, some ek, 1, none, 0, g⟩ = (T.lxInt ek : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLx]; push_cast; ring
lemma cornerBaseLx_ek_neg_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, some ek, -1, none, 0, g⟩ = -((T.lxInt ek : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLx]; push_cast; ring
lemma cornerBaseLx_ie_pos_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, none, 0, some ie, 1, g⟩ = (T.ilxInt ie : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLx]; push_cast; ring
lemma cornerBaseLx_ie_neg_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLx den T ⟨v, none, 0, some ie, -1, g⟩ = -((T.ilxInt ie : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLx]; push_cast; ring
lemma cornerBaseLe_ek_pos_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, some ek, 1, none, 0, g⟩ = (T.leInt ek : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLe]; push_cast; ring
lemma cornerBaseLe_ek_neg_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ek : D2EdgeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, some ek, -1, none, 0, g⟩ = -((T.leInt ek : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLe]; push_cast; ring
lemma cornerBaseLe_ie_pos_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, none, 0, some ie, 1, g⟩ = (T.ileInt ie : ℝ) / (den : ℝ) := by
  dsimp only [cornerBaseLe]; push_cast; ring
lemma cornerBaseLe_ie_neg_loc (den : Int) (T : D2DualTable) (v : D2VertLabel) (ie : D2IeLabel) (g : ℚ) :
    cornerBaseLe den T ⟨v, none, 0, some ie, -1, g⟩ = -((T.ileInt ie : ℝ) / (den : ℝ)) := by
  dsimp only [cornerBaseLe]; push_cast; ring

lemma stepRimCoreEntry_oR_eq_blkOL (cert : D2BundleCert) (b : D2Bucket) (sj : Bool)
    (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice)
    (ePrev eNext : D2EndState) (r : Fin a)
    (ha2 : 2 ≤ a) (hFirst : eNext.firstOut = stepFirstOut a gNxt ch ⟨0, by omega⟩)
    (hXyL : d2XyOn cert.flags b = true → 1 ≤ b.L0 ∧ 1 ≤ b.L1) :
    (stepRimCoreEntry cert b sj a gNxt ch ePrev eNext r).oR =
      stepBlkOL cert b sj a gNxt ch r := by
  unfold stepRimCoreEntry stepBlkOL
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceDIte]
    by_cases hgP : 1 ≤ if sj then b.gY else b.gX
    · simp only [hgP, ↓reduceIte, hFirst]
      have h0 : r = ⟨0, by omega⟩ := Fin.ext hr0
      have hne : ((0 : Nat) + 1 == a) = false := beq_false_of_ne (by omega)
      have hL0eq : walkPrefixL a gNxt ch 0 = 0 := by simp [walkPrefixL]
      rw [h0]; simp only [hL0eq, hne, Bool.false_eq_true, ↓reduceIte]
      unfold DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.stepFirstOut oBetween portFanOR
      cases hch : ch ⟨0, by omega⟩ <;> cases hxy : d2XyOn cert.flags b <;> cases sj <;>
        simp only [Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
          beq_self_eq_true, ↓reduceIte, mkOutOpt] at hgP ⊢
      · have hx : 0 < b.gX := hgP; split_ifs <;> simp_all
      · have hy : 0 < b.gY := hgP; split_ifs <;> simp_all
      · have h1 := (hXyL hxy).1; split_ifs <;> simp_all
      · have h2 := (hXyL hxy).2; simp [beq_false_of_ne (show 0 ≠ b.L1 by omega), beq_false_of_ne (show b.gY ≠ 0 by omega), show b.gY ≠ 0 by omega]
      · have hx : 0 < b.gX := hgP; split_ifs <;> simp_all
      · have hy : 0 < b.gY := hgP; split_ifs <;> simp_all
      · have h1 := (hXyL hxy).1; split_ifs <;> simp_all
      · have h2 := (hXyL hxy).2; simp [beq_false_of_ne (show 0 ≠ b.L1 by omega), beq_false_of_ne (show b.gY ≠ 0 by omega), show b.gY ≠ 0 by omega]
      · have hx : 0 < b.gX := hgP; split_ifs <;> simp_all
      · have hy : 0 < b.gY := hgP; split_ifs <;> simp_all
      · have h1 := (hXyL hxy).1; split_ifs <;> simp_all
      · have h2 := (hXyL hxy).2; simp [beq_false_of_ne (show 0 ≠ b.L1 by omega), beq_false_of_ne (show b.gY ≠ 0 by omega), show b.gY ≠ 0 by omega]
    · simp only [hgP, ↓reduceIte]
  · simp only [hr0, ↓reduceDIte]

lemma soKey_right_tag_loc (sv : D2VertLabel) (o : D2OuterLabel) (g : Nat) :
    soKey sv o (if g == 0 then .soL else .soR) g = soKey sv o .soR g := by
  unfold soKey; cases g <;> simp

lemma fanGamShiftM0_zero_of_empty (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B)
    (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (s : Fin D.m) (cum0 g : Nat) (gLc : ℚ)
    (endRole : Option Bool) (firstRad : Bool) (hempty : cert.gamEntries.isEmpty = true) (hgLc : gLc = 0) :
    (∑ a_i ∈ Finset.range g,
      let kA := bndNode (cum0 + a_i); let kB := bndNode (cum0 + a_i + 1)
      let (gl1, gl2) := match endRole with | none => (0, 0) | some isY => gamSoPortShiftsQ cert bi isY g a_i
      let (gLb, gf1i, gf1j) := match endRole with
        | none => (gLc, if a_i == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
        | some isY => let (ri, rj) := gamPortRadShiftsQ cert bi b isY g a_i; (gamPortArcLShiftQ cert bi isY a_i, ri, rj)
      (gl1 : ℝ) * normSq D (D.boundary.owner kB) s + (gl2 : ℝ) * normSq D s (D.boundary.owner kA) +
      (gLb : ℝ) * scaledPolarGap D kA + (gf1i : ℝ) * (scaledNormRadius D (D.boundary.owner kA) - M0) -
      (gf1j : ℝ) * (scaledNormRadius D (D.boundary.owner kB) - M0)) = 0 := by
  have hz := gam_shifts_zero_of_empty_loc cert bi b hempty
  refine Finset.sum_eq_zero fun _ _ => ?_
  cases endRole with
  | none => simp [hz.2.2.2.2.2.2.1, hgLc]
  | some isY => simp [hz.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1]

noncomputable def fanGamShiftM0 (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B)
    (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (s : Fin D.m) (cum0 g : Nat) (gLc : ℚ)
    (endRole : Option Bool) (firstRad : Bool) : ℝ :=
  ∑ a_i ∈ Finset.range g,
    let kA := bndNode (cum0 + a_i); let kB := bndNode (cum0 + a_i + 1)
    let (gl1, gl2) := match endRole with | none => (0, 0) | some isY => gamSoPortShiftsQ cert bi isY g a_i
    let (gLb, gf1i, gf1j) := match endRole with
      | none => (gLc, if a_i == 0 && firstRad then gamFirstSectorRadShiftQ cert bi else 0, 0)
      | some isY => let (ri, rj) := gamPortRadShiftsQ cert bi b isY g a_i; (gamPortArcLShiftQ cert bi isY a_i, ri, rj)
    (gl1 : ℝ) * normSq D (D.boundary.owner kB) s + (gl2 : ℝ) * normSq D s (D.boundary.owner kA) +
    (gLb : ℝ) * scaledPolarGap D kA + (gf1i : ℝ) * (scaledNormRadius D (D.boundary.owner kA) - M0) -
    (gf1j : ℝ) * (scaledNormRadius D (D.boundary.owner kB) - M0)

noncomputable def arcGamTermM0 (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B)
    (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (u : Nat) : ℝ :=
  let secBase := if sj then b.gX + b.L0 + b.gY else b.gX
  let gPort := if sj then b.gY else b.gX
  (gamSectorLShiftQ cert bi sj : ℝ) * scaledPolarGap D (bndNode (secBase + u)) +
  (if u = 0 ∧ gPort = 0 then (gamFirstSectorRadShiftQ cert bi : ℝ) * (scaledNormRadius D (D.boundary.owner (bndNode secBase)) - M0) else 0)

lemma fanGamShiftM0_sector_eq_Ico (D : RadialStrictVoronoiCover 30 radius) (bndNode : ℕ → Fin D.B)
    (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (s : Fin D.m) (off g : Nat) (firstRad : Bool)
    (hBound : off + g ≤ if sj then b.L1 else b.L0)
    (hFR : g ≠ 0 → (firstRad = true ↔ ((if sj then b.gY else b.gX) = 0 ∧ 1 ≤ (if sj then b.L1 else b.L0) ∧ off = 0))) :
    let secBase := if sj then b.gX + b.L0 + b.gY else b.gX
    fanGamShiftM0 D bndNode cert bi b s (secBase + off) g (gamSectorLShiftQ cert bi sj) none firstRad =
      ∑ u ∈ Finset.Ico off (off + g), arcGamTermM0 D bndNode cert bi b sj u := by
  intro secBase; unfold fanGamShiftM0 arcGamTermM0
  rw [show Finset.Ico off (off + g) = (Finset.range g).image (fun a_i => off + a_i) by
    ext u; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨u - off, by omega, by omega⟩, fun ⟨a, ha, hEq⟩ => ⟨by omega, by omega⟩⟩,
    Finset.sum_image (fun _ _ _ _ h => by omega)]
  refine Finset.sum_congr rfl fun a_i ha => ?_
  have haLt : a_i < g := Finset.mem_range.mp ha; have hgNe : g ≠ 0 := by omega
  have h1L : 1 ≤ if sj then b.L1 else b.L0 := by omega
  have hCond : ((a_i == 0 && firstRad) = true) ↔ (off + a_i = 0 ∧ (if sj then b.gY else b.gX) = 0) := by
    simp only [Bool.and_eq_true, beq_iff_eq, hFR hgNe]
    exact ⟨fun ⟨rfl, hg0, _, ho0⟩ => ⟨by omega, hg0⟩, fun ⟨h0, hg0⟩ => ⟨by omega, hg0, h1L, by omega⟩⟩
  dsimp only [secBase]; simp only [Rat.cast_zero, zero_mul, zero_add, sub_zero]
  by_cases hc : off + a_i = 0 ∧ (if sj then b.gY else b.gX) = 0
  · rw [Nat.add_assoc]; simp only [hCond.mpr hc, ↓reduceIte, hc, and_self, Nat.add_zero]
  · have hcf : (a_i == 0 && firstRad) = false := Bool.eq_false_iff.mpr fun h => hc (hCond.mp h)
    rw [Nat.add_assoc]; simp only [hcf, Bool.false_eq_true, ↓reduceIte, hc, Rat.cast_zero, zero_mul, add_zero]

lemma sum_Ico_telescope_loc (a : Nat) (f : Nat → Nat) (g : Nat → ℝ) (hf0 : f 0 = 0)
    (hmono : ∀ k < a, f k ≤ f (k + 1)) :
    (∑ r : Fin a, ∑ u ∈ Finset.Ico (f r.val) (f (r.val + 1)), g u) = ∑ u ∈ Finset.range (f a), g u := by
  induction a with
  | zero => simp [hf0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun k hk => hmono k (Nat.lt_succ_of_lt hk))]
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g (Nat.zero_le _) (hmono n (Nat.lt_succ_self n))]

def secStepLEndLoc (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if hk : k < a then walkPrefixL a gNxt ch k - gNxt ⟨k - 1, by omega⟩
  else walkPrefixL a gNxt ch a

lemma walkPrefixL_succ_loc (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) :
    walkPrefixL a gNxt ch (r.val + 1) =
      walkPrefixL a gNxt ch r.val + ((if r.val + 1 < a then gNxt r else 0) + (ch r).tipFanSum) := by
  unfold walkPrefixL; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, add_zero]; congr 1
  exact Finset.sum_congr rfl fun j hj => by
    have hne : j.val ≠ r.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [show j.val < r.val + 1 ↔ j.val < r.val by omega]

lemma secStepLEndLoc_succ (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) (r : Fin a) :
    secStepLEndLoc a gNxt ch (r.val + 1) = walkPrefixL a gNxt ch r.val + (ch r).tipFanSum := by
  unfold secStepLEndLoc; simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hsucc := walkPrefixL_succ_loc a gNxt ch r
  by_cases hlt : r.val + 1 < a
  · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hsucc ⊢
    have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin a) = r := Fin.ext (by simp)
    change walkPrefixL a gNxt ch (r.val + 1) - gNxt ⟨r.val + 1 - 1, by omega⟩ = _
    rw [hidx, hsucc]; omega
  · have heq : r.val + 1 = a := by omega
    have hWL : walkPrefixL a gNxt ch (r.val + 1) = walkPrefixL a gNxt ch a := congrArg (walkPrefixL a gNxt ch) heq
    simp only [hlt, ↓reduceDIte, ↓reduceIte] at hsucc ⊢
    rw [← hWL, hsucc]; omega

abbrev bktAt (cert : K302FullCert) (bi : Nat) : D2Bucket := cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
noncomputable abbrev patchOf (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hCore : CoreBlockCover D) := extractCentralPatchData D hT hCore
noncomputable abbrev dTOf {cert : K302FullCert} (sb : K302StrongBundle cert) (tc : TidChecked302) (hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0) := dualTableOf302 sb.maps tc.rtb sb.stFin hIlam
abbrev fSlotOf {cert : K302FullCert} (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (fi : Nat) := vb.fOffs.getD tid 0 + (tc.fRemap.find? fi).getD 0
abbrev boSlotOf {cert : K302FullCert} (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (bId : Nat) := vb.boOffs.getD tid 0 + (tc.bOrdRemap.find? bId).getD 0
abbrev bcSlotOf {cert : K302FullCert} (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (bId : Nat) := vb.bcOffs.getD tid 0 + (tc.bCutRemap.find? bId).getD 0
noncomputable abbrev fvOf {cert : K302FullCert} (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (fi : Nat) : ℝ := (vb.unifiedCert.faceBounds.getD (fSlotOf vb tid tc fi) 0 : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ)
noncomputable abbrev bovOf {cert : K302FullCert} (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (bId : Nat) : ℝ := (vb.unifiedCert.bndOrdBounds.getD (boSlotOf vb tid tc bId) 0 : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ)
noncomputable abbrev bcvOf {cert : K302FullCert} (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (bId : Nat) : ℝ := (vb.unifiedCert.bndCutBounds.getD (bcSlotOf vb tid tc bId) 0 : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ)
noncomputable abbrev allEntOf (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {cert : K302FullCert} (vb : K302VerifiedBundle cert) (bi : Nat) (e0 e1 : D2EndState) :=
  ((List.finRange S.a0).flatMap (stepRimEntries vb.unifiedCert (bktAt cert bi) false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0)) ++
  ((List.finRange S.a1).flatMap (stepRimEntries vb.unifiedCert (bktAt cert bi) true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1))
noncomputable def sddGamShiftLoc (D : RadialStrictVoronoiCover 30 radius) (bridge : TwoDeepBridge D) (cert : D2BundleCert) (bi : Nat) : ℝ :=
  let (gx0, gx1, gx2) := gamSddShiftsQ cert bi false
  let (gy0, gy1, gy2) := gamSddShiftsQ cert bi true
  (gx0 : ℝ) * normSq D bridge.d0 bridge.d1 + (gx1 : ℝ) * normSq D bridge.d1 bridge.pX +
  (gx2 : ℝ) * normSq D bridge.pX bridge.d0 + (gy0 : ℝ) * normSq D bridge.d1 bridge.d0 +
  (gy1 : ℝ) * normSq D bridge.d0 bridge.pY + (gy2 : ℝ) * normSq D bridge.pY bridge.d1

noncomputable abbrev r0Start (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D) (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) :=
  (extractStepRimData0 D hT S hCore hPockets hBnd ⟨0, by have := S.a0_ge_two; omega⟩).iStart

/-- Unified dual-weight + `M0`-exact oracle-bound context for bucket `bi` and `tid`. -/
structure K302MatchCtx (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {cert : K302FullCert}
    (sb : K302StrongBundle cert) (vb : K302VerifiedBundle cert) (hSV : StrongVerifiedSpec sb vb)
    (bi : Nat) (hbi : bi < cert.activeBkts.size) (tid : Nat) (htid : tid < sb.tidArr.size)
    (tc : TidChecked302) (htc : sb.tidArr.getD tid none = some tc)
    (hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0) (e0 e1 : D2EndState) where
  hB0Ge6 : 6 ≤ D.B - if e1Flag then 1 else 0
  hB0 : 0 < D.B - if e1Flag then 1 else 0
  hTotRim : (∑ j ∈ Finset.range (patchOf D hT hCore).size, physicalEffFan D hT hCore hBnd ((patchOf D hT hCore).vertex ((finRotate (patchOf D hT hCore).size)^[j] (r0Start D hT S hCore hPockets hBnd)))) = D.B - if e1Flag then 1 else 0
  bndNode : ℕ → Fin D.B
  hBndPer : ∀ u, bndNode (u + (D.B - if e1Flag then 1 else 0)) = bndNode u
  hBndMod : ∀ u, bndNode (u % (D.B - if e1Flag then 1 else 0)) = bndNode u
  hBndInj : Function.Injective (fun u : Fin (D.B - if e1Flag then 1 else 0) => bndNode u.val)
  hBndClean : e1Flag = false → ∀ u, bndNode u = ownerStep D u (supIdx (patchOf D hT hCore) ((finRotate (patchOf D hT hCore).size).symm (r0Start D hT S hCore hPockets hBnd)))
  hSupCur : ∀ k < (patchOf D hT hCore).size, supIdx (patchOf D hT hCore) ((finRotate (patchOf D hT hCore).size)^[k] (r0Start D hT S hCore hPockets hBnd)) =
    bndNode (∑ j ∈ Finset.range (k + 1), physicalEffFan D hT hCore hBnd ((patchOf D hT hCore).vertex ((finRotate (patchOf D hT hCore).size)^[j] (r0Start D hT S hCore hPockets hBnd))))
  hRimArc :
    let P := patchOf D hT hCore; let iX := r0Start D hT S hCore hPockets hBnd
    let rimIdx (j : ℕ) := (finRotate P.size)^[j] iX
    let rimG (j : ℕ) := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j))
    let rimCum (k : ℕ) := ∑ j ∈ Finset.range k, rimG j
    ∀ k < P.size, ∀ t < rimG k,
      (e1Flag = false → ownerStep D t (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧ D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)) ∧
      (∀ hBndT : e1Flag = true,
        let cd := extractSingleEarCutData D hT hCore P (hBndT ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hBndT ▸ hBnd)
        (P.vertex (rimIdx k) ≠ cd.sCut → ownerStep D t (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧ D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1)) ∧
        (P.vertex (rimIdx k) = cd.sCut →
          (t = aCut.val → cd.kPrev = bndNode (rimCum k + t) ∧ ownerStep D 2 cd.kPrev = bndNode (rimCum k + t + 1) ∧ cd.kNext = bndNode (rimCum k + t + 1)) ∧
          (t ≠ aCut.val → ownerStep D (if t < aCut.val then t else t + 1) (supIdx P ((finRotate P.size).symm (rimIdx k))) = bndNode (rimCum k + t) ∧ D.boundary.next (bndNode (rimCum k + t)) = bndNode (rimCum k + t + 1))))
  hLen : (allEntOf D hT S hCore hPockets hBnd vb bi e0 e1).length = (patchOf D hT hCore).size
  hSigG : ∀ (j : Nat) (hj : j < (patchOf D hT hCore).size), ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[j]'(hLen.symm ▸ hj)).sig.g =
    physicalEffFan D hT hCore hBnd ((patchOf D hT hCore).vertex ((finRotate (patchOf D hT hCore).size)^[j] (r0Start D hT S hCore hPockets hBnd)))
  hGet0 : ∀ (r : Fin S.a0) (d : Nat) (hd : d < (stepRimEntries vb.unifiedCert (bktAt cert bi) false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0 r).length),
    ∃ hlt : rimOff0 S hCore hPockets r.val + d < (patchOf D hT hCore).size,
      (allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[rimOff0 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) =
        (stepRimEntries vb.unifiedCert (bktAt cert bi) false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0 r)[d]'hd
  hGet1 : ∀ (r : Fin S.a1) (d : Nat) (hd : d < (stepRimEntries vb.unifiedCert (bktAt cert bi) true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1 r).length),
    ∃ hlt : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d < (patchOf D hT hCore).size,
      (allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets r.val + d]'(hLen.symm ▸ hlt) =
        (stepRimEntries vb.unifiedCert (bktAt cert bi) true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1 r)[d]'hd
  outerLbl : Fin (D.B - if e1Flag then 1 else 0) → D2OuterLabel
  hOutL : let P := patchOf D hT hCore; let B0 := D.B - if e1Flag then 1 else 0
    ∀ (k : Nat) (hk : k < P.size), outerLbl ⟨(∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] (r0Start D hT S hCore hPockets hBnd)))) % B0, Nat.mod_lt _ hB0⟩ = ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[k]'(hLen.symm ▸ hk)).oL
  hOutR : let P := patchOf D hT hCore; let B0 := D.B - if e1Flag then 1 else 0
    ∀ (k : Nat) (hk : k < P.size), outerLbl ⟨((∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] (r0Start D hT S hCore hPockets hBnd)))) + physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[k] (r0Start D hT S hCore hPockets hBnd)))) % B0, Nat.mod_lt _ hB0⟩ = ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[k]'(hLen.symm ▸ hk)).oR
  hOutIn : let P := patchOf D hT hCore; let B0 := D.B - if e1Flag then 1 else 0
    ∀ (k : Nat) (hk : k < P.size), ∀ t, 1 ≤ t → t < physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[k] (r0Start D hT S hCore hPockets hBnd))) →
      outerLbl ⟨((∑ j ∈ Finset.range k, physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] (r0Start D hT S hCore hPockets hBnd)))) + t) % B0, Nat.mod_lt _ hB0⟩ = ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[k]'(hLen.symm ▸ hk)).oIn (t - 1)
  W : GlobalDualWeights D
  hWL : W.L = ((dTOf sb tc hIlam).LInt : ℝ) / (cert.hd.den : ℝ)
  hWwL : ∀ k : Fin D.B, W.wL k = 0
  hWwR : ∀ k : Fin D.B, W.wR k = 0
  hWpD0 : W.p bridge.d0 = ((dTOf sb tc hIlam).pInt (.deep ((bktAt cert bi).a0 + 2)) : ℝ) / (cert.hd.den : ℝ)
  hWpD1 : W.p bridge.d1 = ((dTOf sb tc hIlam).pInt (.deep ((bktAt cert bi).a1 + 2)) : ℝ) / (cert.hd.den : ℝ)
  hWpRim : ∀ (j : Nat) (hj : j < (patchOf D hT hCore).size), W.p ((patchOf D hT hCore).vertex ((finRotate (patchOf D hT hCore).size)^[j] (r0Start D hT S hCore hPockets hBnd))) =
    ((dTOf sb tc hIlam).pInt (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags (bktAt cert bi)) ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[j]'(hLen.symm ▸ hj)).sig) : ℝ) / (cert.hd.den : ℝ)
  hWpOut : ∀ u : Fin (D.B - if e1Flag then 1 else 0),
    W.p (D.boundary.owner (bndNode u.val)) = ((dTOf sb tc hIlam).pInt (.outer (outerLbl u)) : ℝ) / (cert.hd.den : ℝ) ∧
    W.phi1 (D.boundary.owner (bndNode u.val)) = ((dTOf sb tc hIlam).f1Int (outerLbl u) : ℝ) / (cert.hd.den : ℝ) ∧
    W.phi2 (D.boundary.owner (bndNode u.val)) = ((dTOf sb tc hIlam).f2Int (outerLbl u) : ℝ) / (cert.hd.den : ℝ)
  hWDD : W.lx (bridge.d0, bridge.d1) = 0 ∧ W.le (bridge.d0, bridge.d1) = 0
  hWSD : let b := bktAt cert bi; let T := dTOf sb tc hIlam
    (W.lx (bridge.pX, bridge.d0) = (T.lxInt (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.hd.den : ℝ) ∧ W.le (bridge.pX, bridge.d0) = (T.leInt (.sd .sdR (b.a0 + 2)) : ℝ) / (cert.hd.den : ℝ)) ∧
    (W.lx (bridge.pY, bridge.d0) = (T.lxInt (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.hd.den : ℝ) ∧ W.le (bridge.pY, bridge.d0) = (T.leInt (.sd .sdL (b.a0 + 2)) : ℝ) / (cert.hd.den : ℝ)) ∧
    (∀ u ∈ S.internalCore0, W.lx (u, bridge.d0) = (T.lxInt (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.hd.den : ℝ) ∧ W.le (u, bridge.d0) = (T.leInt (.sd .sd0 (b.a0 + 2)) : ℝ) / (cert.hd.den : ℝ)) ∧
    (W.lx (bridge.pY, bridge.d1) = (T.lxInt (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.hd.den : ℝ) ∧ W.le (bridge.pY, bridge.d1) = (T.leInt (.sd .sdR (b.a1 + 2)) : ℝ) / (cert.hd.den : ℝ)) ∧
    (W.lx (bridge.pX, bridge.d1) = (T.lxInt (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.hd.den : ℝ) ∧ W.le (bridge.pX, bridge.d1) = (T.leInt (.sd .sdL (b.a1 + 2)) : ℝ) / (cert.hd.den : ℝ)) ∧
    (∀ u ∈ S.internalCore1, W.lx (u, bridge.d1) = (T.lxInt (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.hd.den : ℝ) ∧ W.le (u, bridge.d1) = (T.leInt (.sd .sd0 (b.a1 + 2)) : ℝ) / (cert.hd.den : ℝ))
  hWSO : let P := patchOf D hT hCore; let b := bktAt cert bi; let T := dTOf sb tc hIlam; let B0 := D.B - if e1Flag then 1 else 0
    let rimIdx (j : ℕ) := (finRotate P.size)^[j] (r0Start D hT S hCore hPockets hBnd)
    let rimG (j : ℕ) := physicalEffFan D hT hCore hBnd (P.vertex (rimIdx j))
    let rimCum (k : ℕ) := ∑ j ∈ Finset.range k, rimG j
    ∀ (j : Nat) (hj : j < P.size) (t : Nat) (_ht : t ≤ rimG j),
      let sv := svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[j]'(hLen.symm ▸ hj)).sig
      let u : Fin B0 := ⟨(rimCum j + t) % B0, Nat.mod_lt _ hB0⟩
      let ek := soKey sv (outerLbl u) (if t == 0 then .soL else if t == rimG j then .soR else .soIn) (rimG j)
      W.lx (P.vertex (rimIdx j), D.boundary.owner (bndNode u.val)) = (T.lxInt ek : ℝ) / (cert.hd.den : ℝ) ∧ W.le (P.vertex (rimIdx j), D.boundary.owner (bndNode u.val)) = (T.leInt ek : ℝ) / (cert.hd.den : ℝ)
  hWOO : let P := patchOf D hT hCore; let T := dTOf sb tc hIlam; let B0 := D.B - if e1Flag then 1 else 0
    ∀ u : Fin B0, let uN : Fin B0 := ⟨(u.val + 1) % B0, Nat.mod_lt _ hB0⟩
      let isCut := match he1' : e1Flag with | false => false | true => decide (bndNode u.val = (extractSingleEarCutData D hT hCore P (he1' ▸ hBnd)).kPrev)
      let ek := if isCut then .ooCut (outerLbl u) (outerLbl uN) else .oo (outerLbl u) (outerLbl uN)
      W.lx (D.boundary.owner (bndNode u.val), D.boundary.owner (bndNode uN.val)) = (T.lxInt ek : ℝ) / (cert.hd.den : ℝ) ∧ W.le (D.boundary.owner (bndNode u.val), D.boundary.owner (bndNode uN.val)) = (T.leInt ek : ℝ) / (cert.hd.den : ℝ)
  hWIE0 : let b := bktAt cert bi; let T := dTOf sb tc hIlam; let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags b
    ∀ (r : Fin S.a0) (u v : Fin D.m) (lbl : D2IeLabel),
      let sv1 := svOf secTag xyOn (stepRimCoreEntry vb.unifiedCert b false S.a0 (physGNxt0 D hT S hCore hBnd) (physCh0 D hT S hCore hPockets hBnd) e1 e0 r).sig
      let sv2 := svOf secTag xyOn (if r.val + 1 == S.a0 then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ else ⟨0, physGNxt0 D hT S hCore hBnd r, false, 0, 0⟩)
      let rim := extractStepRimData0 D hT S hCore hPockets hBnd r
      stepIeLabel D.m vb.unifiedCert b false sv1 sv2 (physCh0 D hT S hCore hPockets hBnd r) (S.core0 r.castSucc) (S.core0 r.succ) rim.tipA rim.tipB u v = some lbl →
      W.lx (u, v) = (T.ilxInt lbl : ℝ) / (cert.hd.den : ℝ) ∧ W.le (u, v) = (T.ileInt lbl : ℝ) / (cert.hd.den : ℝ)
  hWIE1 : let b := bktAt cert bi; let T := dTOf sb tc hIlam; let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags b
    ∀ (r : Fin S.a1) (u v : Fin D.m) (lbl : D2IeLabel),
      let sv1 := svOf secTag xyOn (stepRimCoreEntry vb.unifiedCert b true S.a1 (physGNxt1 D hT S hCore hBnd) (physCh1 D hT S hCore hPockets hBnd) e0 e1 r).sig
      let sv2 := svOf secTag xyOn (if r.val + 1 == S.a1 then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ else ⟨0, physGNxt1 D hT S hCore hBnd r, false, if secTag then 1 else 0, 0⟩)
      let rim := extractStepRimData1 D hT S hCore hPockets hBnd r
      stepIeLabel D.m vb.unifiedCert b true sv1 sv2 (physCh1 D hT S hCore hPockets hBnd r) (S.core1 r.castSucc) (S.core1 r.succ) rim.tipA rim.tipB u v = some lbl →
      W.lx (u, v) = (T.ilxInt lbl : ℝ) / (cert.hd.den : ℝ) ∧ W.le (u, v) = (T.ileInt lbl : ℝ) / (cert.hd.den : ℝ)
  hWpIntSum : let b := bktAt cert bi; let T := dTOf sb tc hIlam
    (∑ v ∈ D.interiorSites, W.p v) = ((T.pInt (.deep (b.a0 + 2)) : ℝ) + (T.pInt (.deep (b.a1 + 2)) : ℝ) +
      ∑ j : Fin (patchOf D hT hCore).size, (T.pInt (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[j.val]'(hLen.symm ▸ j.isLt)).sig) : ℝ)) / (cert.hd.den : ℝ)

structure K302SecData (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {bridge : TwoDeepBridge D} (S : TwoDeepSectorData D bridge) (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag) {cert : K302FullCert}
    (sb : K302StrongBundle cert) (vb : K302VerifiedBundle cert) (hSV : StrongVerifiedSpec sb vb)
    (bi : Nat) (hbi : bi < cert.activeBkts.size) (tid : Nat) (htid : tid < sb.tidArr.size)
    (tc : TidChecked302) (htc : sb.tidArr.getD tid none = some tc)
    (hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0) (e0 e1 : D2EndState) (sj : Bool) where
  ctx : K302MatchCtx D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1
  a : Nat
  haGe2 : 2 ≤ a
  haEq : a = if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0
  dSite : Fin D.m
  hWpD : ctx.W.p dSite = ((dTOf sb tc hIlam).pInt (.deep ((if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0) + 2)) : ℝ) / (cert.hd.den : ℝ)
  core : Fin (a + 1) → Fin D.m
  dss : Fin a → D.Face
  hCoreDeep : ∀ j, core j ∈ deepShellSites D
  hCoreStart : core 0 = if sj then bridge.pY else bridge.pX
  hCoreEnd : core ⟨a, Nat.lt_succ_self a⟩ = if sj then bridge.pX else bridge.pY
  hDssVal : ∀ r, (dss r).val = {dSite, core r.castSucc, core r.succ}
  hDssEdge : ∀ r, (core r.castSucc, core r.succ) ∈ directedEdges (positiveTriangle (dss r))
  geo : ∀ r : Fin a, D2StepGeometry D (core r.castSucc) (core r.succ) (dss r)
  rim : ∀ r : Fin a, DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.D2StepRimData D (patchOf D hT hCore) (core r.castSucc) (core r.succ) (dss r) (geo r)
  hPocketsSub : ∀ r, (geo r).pocketSites ⊆ pureShellSites D
  gNxt : Fin a → Nat
  ch : Fin a → D2StepChoice
  hGNxtDef : ∀ r, gNxt r = physicalEffFan D hT hCore hBnd (core r.succ)
  hChDef : ∀ r, ch r = physStepChoice (rim r) (physicalEffFan D hT hCore hBnd)
  ePrev : D2EndState
  eNext : D2EndState
  heNext : walkNode vb.unifiedCert bi (bktAt cert bi) sj a gNxt ch a le_rfl = .endNode eNext
  hGEnd : gNxt ⟨a - 1, by omega⟩ = if sj then (bktAt cert bi).gX else (bktAt cert bi).gY
  hGInt : ∀ r : Fin a, r.val + 1 < a → gNxt r ≤ cert.hd.gmc
  hChValid : ∀ r : Fin a, match ch r with
    | .c2 => True
    | .c4 gT => cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt
    | .c6 _ gA gB => cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt
  hWalkL : walkPrefixL a gNxt ch a = if sj then (bktAt cert bi).L1 else (bktAt cert bi).L0
  hWalkE : walkPrefixE a ch a ≤ cert.hd.K - (bktAt cert bi).a0 - (bktAt cert bi).a1
  baseOff : Nat
  stepOff : Nat → Nat
  hStepOff0 : stepOff 0 = 0
  hStepOffSucc : ∀ r : Fin a, stepOff (r.val + 1) = stepOff r.val + 1 + blockEarDelta (geo r).kind
  hStepOffLt : ∀ r : Fin a, baseOff + stepOff r.val < (patchOf D hT hCore).size
  hRimStart : ∀ r : Fin a, (rim r).iStart = (finRotate (patchOf D hT hCore).size)^[baseOff + stepOff r.val] (r0Start D hT S hCore hPockets hBnd)
  hGet : ∀ (r : Fin a) (d : Nat) (hd : d < (stepRimEntries vb.unifiedCert (bktAt cert bi) sj a gNxt ch ePrev eNext r).length),
    ∃ hlt : baseOff + stepOff r.val + d < (patchOf D hT hCore).size,
      (allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[baseOff + stepOff r.val + d]'(ctx.hLen.symm ▸ hlt) =
        (stepRimEntries vb.unifiedCert (bktAt cert bi) sj a gNxt ch ePrev eNext r)[d]'hd
  hEndSig : ∀ hlt : (baseOff + stepOff a) % (patchOf D hT hCore).size < (patchOf D hT hCore).size,
    ((allEntOf D hT S hCore hPockets hBnd vb bi e0 e1)[(baseOff + stepOff a) % (patchOf D hT hCore).size]'(ctx.hLen.symm ▸ hlt)).sig =
      if sj then ⟨if d2XyOn cert.hd.flags (bktAt cert bi) then 11 else 1, (bktAt cert bi).gX, false, 0, 0⟩
      else ⟨if d2XyOn cert.hd.flags (bktAt cert bi) then 12 else 1, (bktAt cert bi).gY, false, 0, 0⟩
  hEndVert : (patchOf D hT hCore).vertex ((finRotate (patchOf D hT hCore).size)^[(baseOff + stepOff a) % (patchOf D hT hCore).size] (r0Start D hT S hCore hPockets hBnd)) = core ⟨a, Nat.lt_succ_self a⟩
  hWSDStart : ctx.W.lx (core 0, dSite) = ((dTOf sb tc hIlam).lxInt (.sd .sdR ((if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0) + 2)) : ℝ) / (cert.hd.den : ℝ) ∧
    ctx.W.le (core 0, dSite) = ((dTOf sb tc hIlam).leInt (.sd .sdR ((if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0) + 2)) : ℝ) / (cert.hd.den : ℝ)
  hWSDEnd : ctx.W.lx (core ⟨a, Nat.lt_succ_self a⟩, dSite) = ((dTOf sb tc hIlam).lxInt (.sd .sdL ((if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0) + 2)) : ℝ) / (cert.hd.den : ℝ) ∧
    ctx.W.le (core ⟨a, Nat.lt_succ_self a⟩, dSite) = ((dTOf sb tc hIlam).leInt (.sd .sdL ((if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0) + 2)) : ℝ) / (cert.hd.den : ℝ)
  hWSDInt : ∀ j : Fin (a + 1), 0 < j.val → j.val < a →
    ctx.W.lx (core j, dSite) = ((dTOf sb tc hIlam).lxInt (.sd .sd0 ((if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0) + 2)) : ℝ) / (cert.hd.den : ℝ) ∧
    ctx.W.le (core j, dSite) = ((dTOf sb tc hIlam).leInt (.sd .sd0 ((if sj then (bktAt cert bi).a1 else (bktAt cert bi).a0) + 2)) : ℝ) / (cert.hd.den : ℝ)
  hWIE : let b := bktAt cert bi; let T := dTOf sb tc hIlam; let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags b
    ∀ (r : Fin a) (u v : Fin D.m) (lbl : D2IeLabel),
      let sv1 := svOf secTag xyOn (stepRimCoreEntry vb.unifiedCert b sj a gNxt ch ePrev eNext r).sig
      let sv2 := svOf secTag xyOn (if r.val + 1 == a then (if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩) else ⟨0, gNxt r, false, if secTag then (if sj then 1 else 0) else 0, 0⟩)
      stepIeLabel D.m vb.unifiedCert b sj sv1 sv2 (ch r) (core r.castSucc) (core r.succ) (rim r).tipA (rim r).tipB u v = some lbl →
      ctx.W.lx (u, v) = (T.ilxInt lbl : ℝ) / (cert.hd.den : ℝ) ∧ ctx.W.le (u, v) = (T.ileInt lbl : ℝ) / (cert.hd.den : ℝ)
  hCum : let P := patchOf D hT hCore; let b := bktAt cert bi; let secBase := if sj then b.gX + b.L0 + b.gY else b.gX
    ∀ r : Fin a,
      (∑ j ∈ Finset.range (baseOff + stepOff r.val + 1), physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] (r0Start D hT S hCore hPockets hBnd)))) = secBase + walkPrefixL a gNxt ch r.val ∧
      (0 < r.val → (∑ j ∈ Finset.range (baseOff + stepOff r.val), physicalEffFan D hT hCore hBnd (P.vertex ((finRotate P.size)^[j] (r0Start D hT S hCore hPockets hBnd)))) = secBase + (walkPrefixL a gNxt ch r.val - physicalEffFan D hT hCore hBnd (core r.castSucc)))
  hGL : ∀ r : Fin a,
    let P := patchOf D hT hCore; let b := bktAt cert bi; let dlt := blockEarDelta (geo r).kind
    let gl1 : ℚ := if !sj && (r.val == 0) && b.gX == 0 then gamSoZeroPortShiftQ vb.unifiedCert bi false else 0
    let gl2 : ℚ := if !sj && (r.val + 1 == a) && b.gY == 0 then gamSoZeroPortShiftQ vb.unifiedCert bi true else 0
    (gl1 : ℝ) * normSq D (core r.castSucc) (P.support (rim r).iStart) = (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ vb.unifiedCert bi false : ℝ) * normSq D bridge.pX (D.boundary.owner (ctx.bndNode 0)) else 0) ∧
    (gl2 : ℝ) * normSq D (P.support ((finRotate P.size)^[dlt] (rim r).iStart)) (core r.succ) = (if sj = false ∧ r.val + 1 = a ∧ b.gY = 0 then (gamSoZeroPortShiftQ vb.unifiedCert bi true : ℝ) * normSq D (D.boundary.owner (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0)
  hXyL : d2XyOn vb.unifiedCert.flags (bktAt cert bi) = true → 1 ≤ (bktAt cert bi).L0 ∧ 1 ≤ (bktAt cert bi).L1

lemma k302_blk_oR_eq_oBetween (gc : D2BundleCert) (b : D2Bucket) (sj : Bool) {a : Nat}
    {gNxt : Fin a → Nat} {ch : Fin a → D2StepChoice} {eP eN : D2EndState} {r : Fin a}
    (ha2 : 2 ≤ a) (hFirst : eN.firstOut = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.stepFirstOut a gNxt ch ⟨0, by omega⟩)
    (hXyL : d2XyOn gc.flags b = true → 1 ≤ b.L0 ∧ 1 ≤ b.L1) :
    let secTag := hasSecTag gc.flags; let xyOn := d2XyOn gc.flags b; let sjt := if secTag then (if sj then 1 else 0) else 0
    let sEnd : D2SiteSig := if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sCur := (stepRimCoreEntry gc b sj a gNxt ch eP eN r).sig
    let sNxt : D2SiteSig := if r.val + 1 == a then sEnd else ⟨0, gNxt r, false, sjt, 0⟩
    let lCur := walkPrefixL a gNxt ch r.val
    (stepRimCoreEntry gc b sj a gNxt ch eP eN r).oR =
      match ch r with
      | .c2 => oBetween secTag xyOn b sj sCur sNxt lCur
      | .c4 gT => oBetween secTag xyOn b sj sCur ⟨0, gT, true, sjt, 0⟩ lCur
      | .c6 _ gA _ => oBetween secTag xyOn b sj sCur ⟨0, gA, true, sjt, if secTag then 1 else 0⟩ lCur := by
  rw [stepRimCoreEntry_oR_eq_blkOL gc b sj a gNxt ch eP eN r ha2 hFirst hXyL]
  unfold stepBlkOL; by_cases hr0 : r.val = 0 <;> simp only [hr0, ↓reduceDIte] <;>
    (cases ch r <;> unfold stepRimCoreEntry <;> simp [hr0])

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
local notation "_ae" => allEntOf D hT S hCore hPockets hBnd vb bi e0 e1
local notation "_fm" => FaceIdxMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam
local notation "_bm" => BndIdxMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam
local notation "_cm" => CutOptMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam
local notation "_fanm" => FanMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam
local notation "_uc" => vb.unifiedCert
local notation "_bkt" => bktAt cert bi
local notation "_dt" => dTOf sb tc hIlam
local notation "_pat" => patchOf D hT hCore
local notation "_r0s" => r0Start D hT S hCore hPockets hBnd
local notation "_eff" => physicalEffFan D hT hCore hBnd
local notation "_df" => dualFaceWeight
local notation "_db" => dualBoundaryWeight
local notation "_bef" => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace D
local notation "_dcb" => DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.dualCutBoundaryWeight
local notation "_sh" => shellBoundaryEdges D
local notation "_sr" => stepRimCoreEntry
local notation "_bso" => buildD2SooFan
local notation "_oB" => oBetween
local notation "_dcn" => DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.delaunay_cut_nonneg
local notation "_p3" => @finset_triple_perm_loc (Fin D.m) _

theorem k302_matchCtx_exists (hSV : StrongVerifiedSpec sb vb)
    (hN : cert.hd.nTarget = 30) (hB : cert.hd.B = D.B) (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (hBktEq : _bkt = (extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd).layout.toBucket)
    (hgMaxCore : ∀ s ∈ deepShellSites D, _eff s ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D, _eff s ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0) (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (he0 : walkNode _uc bi (_bkt) false S.a0 (_gn0) (_ch0) S.a0 le_rfl = .endNode e0)
    (he1St : walkNode _uc bi (_bkt) true S.a1 (_gn1) (_ch1) S.a1 le_rfl = .endNode e1) :
    Nonempty (K302MatchCtx D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1) := by
  let b := _bkt; let T := _dt
  let M : Nat := tc.rtb.pA.foldl (fun a x => max a x.natAbs) (tc.rtb.ilamA.foldl (fun a x => max a x.natAbs) 0)
  have h7 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hSumN : cert.hd.B + cert.hd.K + 2 = 30 := by rw [← hN]; exact sb.hd_sum
  obtain ⟨vCert, vGen, _, hvB, hvK, hvDen, _, hvGmc, hvGmt, hvGmm, hvAc4, hvAc6, hvE1, hvFl, _, h0, hvBkt0, hvT0⟩ :=
    mkVirtualBundleGeneratorComplete cert.hd.B cert.hd.K cert.hd.den cert.hd.eqDen
      cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 e1Flag cert.hd.flags b T
      hSumN sb.hd_den_pos sb.hd_eqDen_pos sb.hd_flags_valid
      (lt_of_le_of_lt sb.hd_gmc_bounds.2 (by rw [hB]; cases e1Flag <;> simp <;> omega))
      (lt_of_le_of_lt sb.hd_gmt_bounds.2 (by rw [hB]; cases e1Flag <;> simp <;> omega))
      (fun v => by rw [Int.abs_eq_natAbs])
      ⟨M, fun v => array_getD_natAbs_le_foldl _ _ _, fun e => (array_getD_natAbs_le_foldl tc.rtb.ilamA 0 _).trans
        (Array.foldl_induction (motive := fun _ acc => _ ≤ acc) le_rfl (fun _ acc hacc => hacc.trans (le_max_left _ _)))⟩
  have hCgr := d2_dual_weights_congr_gam vCert _uc (hvB.trans hSV.unified_B_eq.symm) (hvK.trans hSV.unified_K_eq.symm)
    (hvGmc.trans hSV.unified_gmc_eq.symm) (hvGmt.trans hSV.unified_gmt_eq.symm) (hvGmm.trans hSV.unified_gmm_eq.symm)
    (hvAc4.trans hSV.unified_ac4_eq.symm) (hvAc6.trans hSV.unified_ac6_eq.symm)
    (hvE1.trans (hE1.symm.trans hSV.unified_e1_eq.symm)) (hvFl.trans hSV.unified_flags_eq.symm)
  have he0V : walkNode vCert 0 (vCert.bucketDPs[0]'h0).bucket false S.a0 (_gn0) (_ch0) S.a0 le_rfl = .endNode e0 := by
    rw [hvBkt0, hCgr.2.1 0 bi b false S.a0 _ _ S.a0 le_rfl]; exact he0
  have he1V : walkNode vCert 0 (vCert.bucketDPs[0]'h0).bucket true S.a1 (_gn1) (_ch1) S.a1 le_rfl = .endNode e1 := by
    rw [hvBkt0, hCgr.2.1 0 bi b true S.a1 _ _ S.a1 le_rfl]; exact he1St
  have hSR0 : stepRimEntries vCert b false S.a0 (_gn0) (_ch0) e1 e0 =
      stepRimEntries _uc b false S.a0 (_gn0) (_ch0) e1 e0 := funext fun r => hCgr.2.2.1 b false S.a0 _ _ e1 e0 r
  have hSR1 : stepRimEntries vCert b true S.a1 (_gn1) (_ch1) e0 e1 =
      stepRimEntries _uc b true S.a1 (_gn1) (_ch1) e0 e1 := funext fun r => hCgr.2.2.1 b true S.a1 _ _ e0 e1 r
  obtain ⟨hB0Ge6, hTotRim, bndNode, hBndPer, hBndInjRaw, hBndClean, _, hSupCur, hRimArc⟩ := rim_boundary_cycle_coords D hT hReg S hCore hPockets hBnd
  obtain ⟨hB0, hLen, hSigG, hGet0, hGet1, outerLbl, hOutL, hOutR, hOutIn⟩ :=
    d2_rim_outer_labels_exist D hT hReg S hCore hPockets hBnd vCert vGen 0 h0 (hvB.trans hB) hvE1 (hvBkt0.trans hBktEq)
      (hvGmc.symm ▸ hgMaxCore) (hvGmt.symm ▸ hgMaxTip) (hvAc4.symm ▸ hC4) (hvAc6.symm ▸ hC6) e0 e1 he0V he1V
  let B0 := D.B - if e1Flag then 1 else 0
  have hBndInj : Function.Injective (fun u : Fin B0 => bndNode u.val) := fun _ _ h => hBndInjRaw _ _ h
  have hBndMod : ∀ u, bndNode (u % B0) = bndNode u := fun u => by
    have hiter : ∀ q, bndNode (u % B0 + B0 * q) = bndNode (u % B0) := fun q => by induction q with | zero => simp | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hBndPer, ih]
    rw [← hiter (u / B0), show u % B0 + B0 * (u / B0) = u by have := Nat.div_add_mod u B0; omega]
  obtain ⟨_, W, hWL, hWwL, hWwR, hWpD0, hWpD1, hWpRim, hWpOut, hWDD, hWSD, hWSO, hWOO, hWIE0, hWIE1, hWpIntSum⟩ :=
    d2_balanced_dual_weights_exist D hT hReg S hCore hPockets hBnd vCert vGen 0 h0 (hvB.trans hB) hvE1 (hvBkt0.trans hBktEq)
      (hvGmc.symm ▸ hgMaxCore) (hvGmt.symm ▸ hgMaxTip) (hvAc4.symm ▸ hC4) (hvAc6.symm ▸ hC6) e0 e1 he0V he1V (hB0 := hB0) bndNode hBndInj outerLbl
  have hFlEq : vCert.flags = (_uc).flags := hvFl.trans hSV.unified_flags_eq.symm
  have hIeEq : stepIeLabel D.m vCert = stepIeLabel D.m _uc := by unfold stepIeLabel; simp only [hFlEq]
  constructor
  exact {
    hB0Ge6 := hB0Ge6, hB0 := hB0, hTotRim := hTotRim, bndNode := bndNode, hBndPer := hBndPer,
    hBndMod := hBndMod, hBndInj := hBndInj, hBndClean := hBndClean, hSupCur := hSupCur,
    hRimArc := fun k hk t ht => ⟨fun hF => by have h := hRimArc k hk t ht; subst hF; exact h,
      fun hT1 => by have h := hRimArc k hk t ht; subst hT1; exact h⟩,
    hLen := by simpa only [hvBkt0, hSR0, hSR1] using hLen, hSigG := by simpa only [hvBkt0, hSR0, hSR1] using hSigG,
    hGet0 := by simpa only [hvBkt0, hSR0, hSR1] using hGet0, hGet1 := by simpa only [hvBkt0, hSR0, hSR1] using hGet1,
    outerLbl := outerLbl, hOutL := by simpa only [hvBkt0, hSR0, hSR1] using hOutL, hOutR := by simpa only [hvBkt0, hSR0, hSR1] using hOutR,
    hOutIn := by simpa only [hvBkt0, hSR0, hSR1] using hOutIn, W := W,
    hWL := by simpa only [hvDen, hvT0] using hWL, hWwL := hWwL, hWwR := hWwR,
    hWpD0 := by simpa only [hvDen, hvBkt0, hvT0] using hWpD0, hWpD1 := by simpa only [hvDen, hvBkt0, hvT0] using hWpD1,
    hWpRim := by simpa only [hvDen, hvBkt0, hvT0, hvFl, hSR0, hSR1] using hWpRim,
    hWpOut := by simpa only [hvDen, hvT0] using hWpOut, hWDD := hWDD,
    hWSD := by simpa only [hvDen, hvBkt0, hvT0] using hWSD, hWSO := by simpa only [hvDen, hvBkt0, hvT0, hvFl, hSR0, hSR1] using hWSO,
    hWOO := fun u => by have h := hWOO u; simp only [hvDen, hvT0] at h ⊢; exact h,
    hWIE0 := fun r u v lbl h => by
      have heq : (_sr vCert b false S.a0 (_gn0) (_ch0) e1 e0 r).sig =
        (_sr _uc b false S.a0 (_gn0) (_ch0) e1 e0 r).sig := by unfold stepRimCoreEntry; split_ifs <;> simp [hFlEq]
      simpa only [hvDen, hvT0] using hWIE0 r u v lbl (by rw [hvBkt0, hvFl, hIeEq, heq]; simpa only [hSV.unified_flags_eq, Bool.false_eq_true, ↓reduceIte, ite_self] using h),
    hWIE1 := fun r u v lbl h => by
      have heq : (_sr vCert b true S.a1 (_gn1) (_ch1) e0 e1 r).sig =
        (_sr _uc b true S.a1 (_gn1) (_ch1) e0 e1 r).sig := by unfold stepRimCoreEntry; split_ifs <;> simp [hFlEq]
      simpa only [hvDen, hvT0] using hWIE1 r u v lbl (by rw [hvBkt0, hvFl, hIeEq, heq]; simpa only [hSV.unified_flags_eq, ↓reduceIte] using h),
    hWpIntSum := by simpa only [hvDen, hvBkt0, hvT0, hvFl, hSR0, hSR1] using hWpIntSum }

variable {hSV : StrongVerifiedSpec sb vb}
local notation "_mc" => K302MatchCtx D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1

lemma k302_sooFan_slot_weights
    (ctx : _mc)
    (k : Nat) (hk : k < (_pat).size) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat)
    (hEntry : let ent := (_ae)[k]'(ctx.hLen.symm ▸ hk)
      sig = ent.sig ∧ (1 ≤ sig.g → oL = ent.oL ∧ oR = ent.oR) ∧
      (∀ pos, pos + 1 < sig.g → o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g pos sig.isTip gbp gbn sig.sjt sig.pt = ent.oIn pos))
    (t : Nat) (ht : t < _eff ((_pat).vertex ((finRotate (_pat).size)^[k] (_r0s)))) :
    let P := _pat; let b := _bkt; let T := _dt; let B0 := D.B - if e1Flag then 1 else 0
    let s := P.vertex ((finRotate P.size)^[k] (_r0s))
    let cum0 := ∑ j ∈ Finset.range k, _eff (P.vertex ((finRotate P.size)^[j] (_r0s)))
    let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags b; let keepO3Gb := hasKeepO3Gb cert.hd.flags
    let oa := if t == 0 then oL else o3Label secTag keepO3Gb sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt
    let ob := if t + 1 == sig.g then oR else o3Label secTag keepO3Gb sig.g t sig.isTip gbp gbn sig.sjt sig.pt
    let uA : Fin B0 := ⟨(cum0 + t) % B0, Nat.mod_lt _ ctx.hB0⟩; let uB : Fin B0 := ⟨(cum0 + (t + 1)) % B0, Nat.mod_lt _ ctx.hB0⟩
    let kA := ctx.bndNode (cum0 + t); let kB := ctx.bndNode (cum0 + t + 1)
    uB = ⟨(uA.val + 1) % B0, Nat.mod_lt _ ctx.hB0⟩ ∧ ctx.bndNode uA.val = kA ∧ ctx.bndNode uB.val = kB ∧ ctx.outerLbl uA = oa ∧ ctx.outerLbl uB = ob ∧
    ctx.W.p s = (T.pInt (svOf secTag xyOn sig) : ℝ) / _denR ∧
    (ctx.W.p (_own kA) = (T.pInt (.outer oa) : ℝ) / _denR ∧ ctx.W.phi1 (_own kA) = (T.f1Int oa : ℝ) / _denR ∧ ctx.W.phi2 (_own kA) = (T.f2Int oa : ℝ) / _denR) ∧
    (ctx.W.p (_own kB) = (T.pInt (.outer ob) : ℝ) / _denR ∧ ctx.W.phi1 (_own kB) = (T.f1Int ob : ℝ) / _denR ∧ ctx.W.phi2 (_own kB) = (T.f2Int ob : ℝ) / _denR) ∧
    ctx.W.lx (s, _own kA) = (T.lxInt (soKey (svOf secTag xyOn sig) oa (if t == 0 then .soL else .soIn) sig.g) : ℝ) / _denR ∧
    ctx.W.le (s, _own kA) = (T.leInt (soKey (svOf secTag xyOn sig) oa (if t == 0 then .soL else .soIn) sig.g) : ℝ) / _denR ∧
    ctx.W.lx (_own kB, s) = -((T.lxInt (soKey (svOf secTag xyOn sig) ob (if t + 1 == sig.g then .soR else .soIn) sig.g) : ℝ) / _denR) ∧
    ctx.W.le (_own kB, s) = -((T.leInt (soKey (svOf secTag xyOn sig) ob (if t + 1 == sig.g then .soR else .soIn) sig.g) : ℝ) / _denR) := by
  intro P b T B0 s cum0 secTag xyOn keepO3Gb oa ob uA uB kA kB
  let g := _eff s
  have htg : t < g := ht
  have hgEq : sig.g = g := hEntry.1 ▸ ctx.hSigG k hk
  have huBN : uB = ⟨(uA.val + 1) % B0, Nat.mod_lt _ ctx.hB0⟩ := Fin.ext (by dsimp [uA, uB]; rw [Nat.mod_add_mod, Nat.add_assoc])
  have hkAEq : ctx.bndNode uA.val = kA := ctx.hBndMod (cum0 + t)
  have hkBEq : ctx.bndNode uB.val = kB := by dsimp only [uB, kB]; rw [ctx.hBndMod (cum0 + (t + 1)), ← Nat.add_assoc]
  have hOA : ctx.outerLbl uA = oa := by
    by_cases h0 : t = 0
    · rw [show uA = ⟨cum0 % B0, Nat.mod_lt _ ctx.hB0⟩ from Fin.ext (by simp [uA, h0]), ctx.hOutL k hk]; dsimp only [oa]; simp only [h0, beq_self_eq_true, ↓reduceIte]; exact (hEntry.2.1 (by omega)).1.symm
    · rw [ctx.hOutIn k hk t (by omega) htg]; dsimp only [oa]; simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; exact (hEntry.2.2 (t - 1) (by omega)).symm
  have hOB : ctx.outerLbl uB = ob := by
    by_cases hg : t + 1 = g
    · rw [show uB = ⟨(cum0 + g) % B0, Nat.mod_lt _ ctx.hB0⟩ from Fin.ext (by simp [uB, hg]), ctx.hOutR k hk]; dsimp only [ob]; simp only [hgEq, hg, beq_self_eq_true, ↓reduceIte]; exact (hEntry.2.1 (by omega)).2.symm
    · rw [ctx.hOutIn k hk (t + 1) (by omega) (show t + 1 < g by omega)]; dsimp only [ob]; simp only [hgEq, beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rw [← hgEq]; exact (hEntry.2.2 t (by omega)).symm
  have hWpS : ctx.W.p s = (T.pInt (svOf secTag xyOn sig) : ℝ) / _denR := by have h := ctx.hWpRim k hk; rwa [← hEntry.1] at h
  have hWpA := ctx.hWpOut uA; rw [hkAEq, hOA] at hWpA
  have hWpB := ctx.hWpOut uB; rw [hkBEq, hOB] at hWpB
  have hWSOA := ctx.hWSO k hk t (Nat.le_of_lt htg); have hWSOB := ctx.hWSO k hk (t + 1) (Nat.succ_le_of_lt htg)
  have htagA : (if t == 0 then D2SoTag.soL else if t == g then .soR else .soIn) = (if t == 0 then .soL else .soIn) := by
    by_cases h0 : t = 0
    · simp [h0]
    · simp [beq_false_of_ne h0, beq_false_of_ne (by omega : t ≠ g)]
  have htagB : (if t + 1 == 0 then D2SoTag.soL else if t + 1 == g then .soR else .soIn) = (if t + 1 == g then .soR else .soIn) := by simp
  refine ⟨huBN, hkAEq, hkBEq, hOA, hOB, hWpS, hWpA, hWpB, ?_, ?_, ?_, ?_⟩
  · have h := hWSOA.1; change ctx.W.lx (s, _own (ctx.bndNode uA.val)) = (T.lxInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uA) (if t == 0 then .soL else if t == g then .soR else .soIn) g) : ℝ) / _denR at h; rwa [hkAEq, hOA, ← hEntry.1, htagA, ← hgEq] at h
  · have h := hWSOA.2; change ctx.W.le (s, _own (ctx.bndNode uA.val)) = (T.leInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uA) (if t == 0 then .soL else if t == g then .soR else .soIn) g) : ℝ) / _denR at h; rwa [hkAEq, hOA, ← hEntry.1, htagA, ← hgEq] at h
  · rw [show (_own kB, s) = (s, _own kB).swap from rfl, ctx.W.lx_antisymm]; have h := hWSOB.1; change ctx.W.lx (s, _own (ctx.bndNode uB.val)) = (T.lxInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uB) (if t + 1 == 0 then .soL else if t + 1 == g then .soR else .soIn) g) : ℝ) / _denR at h; rw [hkBEq, hOB, ← hEntry.1, htagB, ← hgEq] at h; exact congrArg Neg.neg h
  · rw [show (_own kB, s) = (s, _own kB).swap from rfl, ctx.W.le_antisymm]; have h := hWSOB.2; change ctx.W.le (s, _own (ctx.bndNode uB.val)) = (T.leInt (soKey (svOf secTag xyOn _) (ctx.outerLbl uB) (if t + 1 == 0 then .soL else if t + 1 == g then .soR else .soIn) g) : ℝ) / _denR at h; rw [hkBEq, hOB, ← hEntry.1, htagB, ← hgEq] at h; exact congrArg Neg.neg h

theorem k302_sooFan_ord_le_match
    (ctx : _mc)
    (k : Nat) (hk : k < (_pat).size) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool)
    (fs bs : List Nat)
    (hFM : List.Forall₂ (_fm) fs (_bso _uc bi (_bkt) sig oL oR gbp gbn gLc endRole firstRad).faces)
    (hBM : List.Forall₂ (_bm) bs (_bso _uc bi (_bkt) sig oL oR gbp gbn gLc endRole firstRad).bnds)
    (hFU : ∀ fi ∈ fs, tc.usedF.find? fi = some ()) (hBU : ∀ bId ∈ bs, tc.usedB.find? bId = some ())
    (hEntry : let ent := (_ae)[k]'(ctx.hLen.symm ▸ hk)
      sig = ent.sig ∧ (1 ≤ sig.g → oL = ent.oL ∧ oR = ent.oR) ∧
      (∀ pos, pos + 1 < sig.g → o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g pos sig.isTip gbp gbn sig.sjt sig.pt = ent.oIn pos))
    (t : Nat) (ht : t < _eff ((_pat).vertex ((finRotate (_pat).size)^[k] (_r0s))))
    (hkNext : D.boundary.next (ctx.bndNode ((∑ j ∈ Finset.range k, _eff ((_pat).vertex ((finRotate (_pat).size)^[j] (_r0s)))) + t)) = ctx.bndNode ((∑ j ∈ Finset.range k, _eff ((_pat).vertex ((finRotate (_pat).size)^[j] (_r0s)))) + t + 1))
    (hApex : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ctx.bndNode ((∑ j ∈ Finset.range k, _eff ((_pat).vertex ((finRotate (_pat).size)^[j] (_r0s)))) + t)) = (_pat).vertex ((finRotate (_pat).size)^[k] (_r0s)))
    (hNotCut : ∀ hT1 : e1Flag = true, ctx.bndNode ((∑ j ∈ Finset.range k, _eff ((_pat).vertex ((finRotate (_pat).size)^[j] (_r0s)))) + t) ≠ (extractSingleEarCutData D hT hCore (_pat) (hT1 ▸ hBnd)).kPrev) :
    let P := _pat; let b := _bkt
    let s := P.vertex ((finRotate P.size)^[k] (_r0s)); let g := _eff s
    let cum0 := ∑ j ∈ Finset.range k, _eff (P.vertex ((finRotate P.size)^[j] (_r0s)))
    let kA := ctx.bndNode (cum0 + t); let kB := ctx.bndNode (cum0 + t + 1)
    let (gl1, gl2) := match endRole with | none => (0, 0) | some isY => gamSoPortShiftsQ _uc bi isY g t
    let (gLb, gf1i, gf1j) := match endRole with
      | none => (gLc, if t == 0 && firstRad then gamFirstSectorRadShiftQ _uc bi else 0, 0)
      | some isY => let (ri, rj) := gamPortRadShiftsQ _uc bi b isY g t; (gamPortArcLShiftQ _uc bi isY t, ri, rj)
    ∃ (hfLt : t < fs.length) (hbLt : t < bs.length),
      _df ctx.W (_bef kA) + _db ctx.W kA +
      ((gl1 : ℝ) * normSq D (_own kB) s + (gl2 : ℝ) * normSq D s (_own kA) + (gLb : ℝ) * scaledPolarGap D kA +
       (gf1i : ℝ) * (scaledNormRadius D (_own kA) - M0) - (gf1j : ℝ) * (scaledNormRadius D (_own kB) - M0)) ≤
      fvOf vb tid tc (fs[t]'hfLt) + bovOf vb tid tc (bs[t]'hbLt) := by
  intro P b s g cum0 kA kB
  have hFl := hSV.unified_flags_eq; have hgEq : sig.g = g := hEntry.1 ▸ ctx.hSigG k hk
  obtain ⟨⟨hfSLt, hfSEq⟩, ⟨hbSLt, hbSEq⟩, _⟩ := buildD2SooFan_getElem _uc bi b sig oL oR gbp gbn gLc endRole firstRad (by rw [hgEq]; exact ht)
  obtain ⟨hfLen, hfGet⟩ := list_forall2_getElem hFM; obtain ⟨hbLen, hbGet⟩ := list_forall2_getElem hBM
  have hfLt : t < fs.length := hfLen.symm ▸ hfSLt; have hbLt : t < bs.length := hbLen.symm ▸ hbSLt
  refine ⟨hfLt, hbLt, ?_⟩
  have hFMat := hfGet t hfLt; rw [hfSEq] at hFMat; have hBMat := hbGet t hbLt; rw [hbSEq] at hBMat
  obtain ⟨huBN, hkAEq, hkBEq, hOA, hOB, hWpS, hWpA, hWpB, hLxA, hLeA, hLxB, hLeB⟩ := k302_sooFan_slot_weights ctx k hk sig oL oR gbp gbn hEntry t ht
  have hfDirAll := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D kA
  rw [show D.boundary.next kA = kB from hkNext, show DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D kA = s from hApex] at hfDirAll
  have hfDir : (s, _own kA) ∈ directedEdges (positiveTriangle (_bef kA)) := by rw [hfDirAll]; simp
  have hfVal : (_bef kA).val = {s, _own kA, _own kB} := by
    have h1 := (directed_edge_owners D.normalizedCover (_bef kA) hfDir).choose_spec.2.1
    have h2 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D kA
    have h3 : _own kB ∈ (_bef kA).val := by dsimp only [kB]; rw [← hkNext]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D kA
    have h7 : 7 ≤ D.boundary.count := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
    have hneAB : _own kA ≠ _own kB := by dsimp only [kB]; rw [← hkNext]; exact D.boundary.neighbor_labels_ne (by omega) kA
    have hsI : s ∈ D.interiorSites := ShellSites_subset_interior D (centralPatch_vertex_mem_shell P _)
    have hneSA : s ≠ _own kA := fun h => (mem_interiorSites_iff D s).mp hsI (h ▸ D.boundary.owner_boundary kA)
    have hneSB : s ≠ _own kB := fun h => (mem_interiorSites_iff D s).mp hsI (h ▸ D.boundary.owner_boundary kB)
    exact (Finset.eq_of_subset_of_card_le (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.face_val_card_three D, Finset.card_insert_of_notMem (by simp [hneSA, hneSB]), Finset.card_pair hneAB])).symm
  have hWOO := ctx.hWOO ⟨(cum0 + t) % (D.B - if e1Flag then 1 else 0), Nat.mod_lt _ ctx.hB0⟩
  rw [← huBN] at hWOO; dsimp only at hWOO; rw [hkAEq, hkBEq, hOA, hOB] at hWOO
  have hWOO' : ctx.W.lx (_own kA, _own kB) =
        ((_dt).lxInt (.oo (if t == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt)
          (if t + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g t sig.isTip gbp gbn sig.sjt sig.pt)) : ℝ) / _denR ∧
      ctx.W.le (_own kA, _own kB) =
        ((_dt).leInt (.oo (if t == 0 then oL else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g (t - 1) sig.isTip gbp gbn sig.sjt sig.pt)
          (if t + 1 == sig.g then oR else o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g t sig.isTip gbp gbn sig.sjt sig.pt)) : ℝ) / _denR := by
    by_cases hE1T : e1Flag = true
    · have hNC := hNotCut hE1T
      subst hE1T
      simp only at hWOO ⊢
      refine ⟨?_, ?_⟩
      · rw [hWOO.1]; simp only [decide_eq_true_eq, beq_iff_eq]; exact congrArg (fun x => ((_dt).lxInt x : ℝ) / _denR) (ite_eq_right hNC)
      · rw [hWOO.2]; simp only [decide_eq_true_eq, beq_iff_eq]; exact congrArg (fun x => ((_dt).leInt x : ℝ) / _denR) (ite_eq_right hNC)
    · have hE1F : e1Flag = false := Bool.eq_false_iff.mpr hE1T
      subst hE1F
      simp only [Bool.false_eq_true, ↓reduceIte] at hWOO ⊢
      exact ⟨hWOO.1.trans (by simp only [beq_iff_eq]), hWOO.2.trans (by simp only [beq_iff_eq])⟩
  have hF := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W _ hfVal hfDir (fs[t]'hfLt) _ hFMat (hFU _ (List.getElem_mem hfLt))
    (by dsimp only [D2SymFace.c0] at *; simpa only [hFl] using hWpS) (by dsimp only [D2SymFace.c1] at *; simpa only [hFl] using hWpA.1) (by dsimp only [D2SymFace.c2] at *; simpa only [hFl] using hWpB.1)
    (by rw [hWOO'.1, cornerBaseLx_ek_pos_loc]; simp only [hFl, beq_iff_eq])
    (by rw [hLxB, cornerBaseLx_ek_neg_loc]; simp only [hFl, beq_iff_eq]; rfl)
    (by rw [hLxA, cornerBaseLx_ek_pos_loc]; simp only [hFl, beq_iff_eq]; rfl)
    (by rw [hWOO'.2, cornerBaseLe_ek_pos_loc]; simp only [hFl, beq_iff_eq])
    (by rw [hLeB, cornerBaseLe_ek_neg_loc]; simp only [hFl, beq_iff_eq]; rfl)
    (by rw [hLeA, cornerBaseLe_ek_pos_loc]; simp only [hFl, beq_iff_eq]; rfl)
  have hBndLe := symBndOrd_dual_le_of_match hT hSV htid htc hIlam ctx.W kA (ctx.hWwL kA) (ctx.hWwR kA)
    (bs[t]'hbLt) _ rfl hBMat (hBU _ (List.getElem_mem hbLt)) ctx.hWL
    (by simpa only [hFl] using hWpA.1) (by rw [hkNext]; simpa only [hFl] using hWpB.1)
    (by rw [hkNext]; simpa only [hFl] using hWOO'.1) (by rw [hkNext]; simpa only [hFl] using hWOO'.2)
    (by simpa only [hFl] using hWpA.2.1) (by rw [hkNext]; simpa only [hFl] using hWpB.2.1)
    (by simpa only [hFl] using hWpA.2.2) (by rw [hkNext]; simpa only [hFl] using hWpB.2.2)
  dsimp only [cornerIlam, fSlotOf, boSlotOf] at hF hBndLe ⊢
  rw [hkNext] at hBndLe
  cases endRole <;> simp only [Rat.cast_zero, zero_mul, sub_zero, hgEq] at hF hBndLe ⊢ <;> linarith

theorem k302_sooFan_dual_le_match
    (hAux : checkK302AuxGuardsTight cert = true) (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (ctx : _mc)
    (k : Nat) (hk : k < (_pat).size) (sig : D2SiteSig) (oL oR : D2OuterLabel) (gbp gbn : Nat) (gLc : ℚ) (endRole : Option Bool) (firstRad : Bool)
    (hgLc0 : e1Flag = true → gLc = 0) (fs bs : List Nat) (cs : List D2CutOption)
    (hFM : _fanm fs bs cs (_bso _uc bi (_bkt) sig oL oR gbp gbn gLc endRole firstRad))
    (hCutAl : e1Flag = true → CutIdxAligned 0 fs bs cs)
    (hFU : ∀ fi ∈ fs, tc.usedF.find? fi = some ()) (hBU : ∀ bId ∈ bs, tc.usedB.find? bId = some ())
    (hCU : ∀ c ∈ cs, tc.usedF.find? c.cutFaceIdx = some () ∧ tc.usedB.find? c.cutBndIdx = some ())
    (hEntry : let ent := (_ae)[k]'(ctx.hLen.symm ▸ hk)
      sig = ent.sig ∧ (1 ≤ sig.g → oL = ent.oL ∧ oR = ent.oR) ∧
      (∀ pos, pos + 1 < sig.g → o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sig.g pos sig.isTip gbp gbn sig.sjt sig.pt = ent.oIn pos)) :
    let P := _pat; let b := _bkt
    let s := P.vertex ((finRotate P.size)^[k] (_r0s)); let g := _eff s
    let cum0 := ∑ j ∈ Finset.range k, _eff (P.vertex ((finRotate P.size)^[j] (_r0s)))
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, s ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut) →
      (∑ kE ∈ _sh s, (_df ctx.W (_bef kE) + _db ctx.W kE)) +
      fanGamShiftM0 D ctx.bndNode _uc bi b s cum0 g gLc endRole firstRad ≤ (fs.map (fvOf vb tid tc)).sum + (bs.map (bovOf vb tid tc)).sum) ∧
    (∀ hT1 : e1Flag = true, let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      s = cd.sCut → ∃ hc : aCut.val < cs.length, let c := cs[aCut.val]'hc
        (∑ kE ∈ _sh s, (_df ctx.W (_bef kE) + _db ctx.W kE)) +
        (_df ctx.W cd.fBack + _dcb ctx.W cd.kPrev 0 0) ≤
          (fs.map (fvOf vb tid tc)).sum - fvOf vb tid tc c.ordFaceIdx + fvOf vb tid tc c.cutFaceIdx +
          ((bs.map (bovOf vb tid tc)).sum - bovOf vb tid tc c.ordBndIdx + bcvOf vb tid tc c.cutBndIdx)) := by
  intro P b s g cum0
  let B0 := D.B - if e1Flag then 1 else 0; let iX := _r0s
  have hFl := hSV.unified_flags_eq; have hgEq : sig.g = g := hEntry.1 ▸ ctx.hSigG k hk
  have hspLen := buildD2SooFan_spec _uc bi b sig oL oR gbp gbn gLc endRole firstRad
  have hfLen : fs.length = g := (list_forall2_getElem hFM.1).1.trans (hspLen.1.trans hgEq)
  have hbLen : bs.length = g := (list_forall2_getElem hFM.2.1).1.trans (hspLen.2.1.trans hgEq)
  have hMapF := list_map_sum_eq_fin_sum_loc fs g hfLen (fvOf vb tid tc)
  have hMapB := list_map_sum_eq_fin_sum_loc bs g hbLen (bovOf vb tid tc)
  have hRimLe : g ≤ D.B := by
    have hle : g ≤ B0 := (Finset.single_le_sum (f := fun j => _eff (P.vertex ((finRotate P.size)^[j] iX))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)).trans_eq ctx.hTotRim
    have hB0Def : B0 = D.B - if e1Flag then 1 else 0 := rfl; rw [hB0Def] at hle; cases e1Flag <;> simp at hle <;> omega
  constructor
  · intro hOrd
    let a := supIdx P ((finRotate P.size).symm ((finRotate P.size)^[k] iX))
    have hSh : (∑ kE ∈ _sh s, (_df ctx.W (_bef kE) + _db ctx.W kE)) =
        ∑ t : Fin g, (_df ctx.W (_bef (ctx.bndNode (cum0 + t.val))) + _db ctx.W (ctx.bndNode (cum0 + t.val))) := by
      have hImg : _sh s = Finset.univ.image (fun t : Fin g => ownerStep D t.val a) := by
        cases e1Flag with
        | false => exact (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.clean_outer_fan_structure D hT hCore P hBnd ((finRotate P.size)^[k] iX)).2.2.1
        | true => exact ((singleEar_outer_fan_structure D P (extractSingleEarCutData D hT hCore P hBnd) ((finRotate P.size)^[k] iX)).2.1 ((hOrd.resolve_left (by simp)) rfl)).2.2
      rw [hImg, Finset.sum_image (fun _ _ _ _ h => Fin.ext (ownerStep_inj_lt D a (by omega) (by omega) h))]
      refine Finset.sum_congr rfl fun t _ => ?_
      have ha' := ctx.hRimArc k hk t.val t.isLt
      cases e1Flag with | false => rw [(ha'.1 rfl).1] | true => rw [((ha'.2 rfl).1 ((hOrd.resolve_left (by simp)) rfl)).1]
    have hGamR : fanGamShiftM0 D ctx.bndNode _uc bi b s cum0 g gLc endRole firstRad = _ := (Fin.sum_univ_eq_sum_range _ g).symm
    rw [hSh, hGamR, hMapF, hMapB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have ha' := ctx.hRimArc k hk t.val t.isLt
    cases e1Flag with
    | false =>
      have hAp := (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.clean_outer_fan_structure D hT hCore P hBnd ((finRotate P.size)^[k] iX)).2.1 t.val t.isLt; rw [(ha'.1 rfl).1] at hAp
      exact (k302_sooFan_ord_le_match ctx k hk sig oL oR gbp gbn gLc endRole firstRad fs bs hFM.1 hFM.2.1 hFU hBU hEntry t.val t.isLt (ha'.1 rfl).2 hAp (fun h => by cases h)).2.2
    | true =>
      have hne := (hOrd.resolve_left (by simp)) rfl
      have hSF := ((singleEar_outer_fan_structure D P (extractSingleEarCutData D hT hCore P hBnd) ((finRotate P.size)^[k] iX)).2.1 hne).2.1 t.val t.isLt
      rw [((ha'.2 rfl).1 hne).1] at hSF
      exact (k302_sooFan_ord_le_match ctx k hk sig oL oR gbp gbn gLc endRole firstRad fs bs hFM.1 hFM.2.1 hFU hBU hEntry t.val t.isLt ((ha'.2 rfl).1 hne).2 hSF.2 (fun _ hEq => by have hO := hSF.1; rw [(extractSingleEarCutData D hT hCore P hBnd).ordBnd_eq, hEq] at hO; exact (Finset.mem_erase.mp hO).1 rfl)).2.2
  · intro hT1 cd aCut hsCut; subst hT1
    have hE1C : (_uc).e1Flag = true := hSV.unified_e1_eq.trans hE1
    have hGamE : (_uc).gamEntries.isEmpty = true := by
      have hAuxS := hAux; unfold checkK302AuxGuardsTight at hAuxS; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hAuxS
      rw [hSV.unified_gam_eq]; exact hAuxS.1.1.resolve_left (by cases hc : cert.hd.e1f <;> simp_all)
    have hz := gam_shifts_zero_of_empty_loc _uc bi b hGamE
    have haLt : aCut.val < g := by
      have h := aCut.isLt; dsimp only [g]; rwa [hsCut]
    obtain ⟨hcLen, hcGet⟩ := list_forall2_getElem hFM.2.2
    have hcLt : aCut.val < cs.length := by rw [hcLen, (hspLen.2.2 hE1C).1, hgEq]; exact haLt
    refine ⟨hcLt, ?_⟩
    have hCMat := hcGet aCut.val hcLt; rw [((buildD2SooFan_getElem _uc bi b sig oL oR gbp gbn gLc endRole firstRad (by rw [hgEq]; exact haLt)).2.2 hE1C).2] at hCMat
    have hArcC := (((ctx.hRimArc k hk aCut.val haLt).2 rfl).2 hsCut).1 rfl
    obtain ⟨huBN, hkAEq, hkBEq, hOA, hOB, hWpS, hWpA, hWpB, hLxA, hLeA, hLxB, hLeB⟩ := k302_sooFan_slot_weights ctx k hk sig oL oR gbp gbn hEntry aCut.val haLt
    have hkAEq' : ctx.bndNode (cum0 + aCut.val) = cd.kPrev := hArcC.1.symm
    have hkBEq' : ctx.bndNode (cum0 + aCut.val + 1) = ownerStep D 2 cd.kPrev := hArcC.2.1.symm
    have hkNextEq : cd.kNext = ownerStep D 2 cd.kPrev := hArcC.2.2.trans hArcC.2.1.symm
    have hWOO := ctx.hWOO ⟨(cum0 + aCut.val) % (D.B - if true then 1 else 0), Nat.mod_lt _ ctx.hB0⟩
    rw [← huBN] at hWOO; dsimp only at hWOO; rw [hkAEq, hkBEq, hkAEq', hkBEq', hOA, hOB] at hWOO
    have hWOO' := hWOO
    have hCutT : decide (cd.kPrev = cd.kPrev) = true := decide_eq_true rfl
    rw [hCutT] at hWOO'; simp only [↓reduceIte] at hWOO'
    rw [hkAEq'] at hWpA hLxA hLeA; rw [hkBEq'] at hWpB hLxB hLeB
    have hCutMem := hCU _ (List.getElem_mem hcLt)
    have hFCut := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W cd.fBack (v0 := s) (v1 := _own cd.kPrev) (v2 := _own (ownerStep D 2 cd.kPrev))
      (by rw [show s = cd.sCut from hsCut, ← hkNextEq, cd.fBack_val]; exact (_p3 (_own cd.kPrev) (_own cd.kNext) cd.sCut).2.2.2.1)
      (by rw [show s = cd.sCut from hsCut, cd.fBack_dir]; simp) _ _ hCMat.2.2.1 hCutMem.1
      (by simpa only [hFl] using hWpS) (by simpa only [hFl] using hWpA.1) (by simpa only [hFl] using hWpB.1)
      (by rw [hWOO'.1, cornerBaseLx_ek_pos_loc]; simp only [hFl]) (by rw [hLxB, cornerBaseLx_ek_neg_loc]; simp only [hFl, hgEq]; rfl) (by rw [hLxA, cornerBaseLx_ek_pos_loc]; simp only [hFl, hgEq]; rfl)
      (by rw [hWOO'.2, cornerBaseLe_ek_pos_loc]; simp only [hFl]) (by rw [hLeB, cornerBaseLe_ek_neg_loc]; simp only [hFl, hgEq]; rfl) (by rw [hLeA, cornerBaseLe_ek_pos_loc]; simp only [hFl, hgEq]; rfl)
    have hBCut := symBndCut_dual_le_of_match hT cd hSV htid htc hIlam ctx.W _ _ rfl
      (by cases endRole <;> simp [hgLc0 rfl, hz.2.2.2.2.2.1]) (by cases endRole <;> simp [hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1]) (by cases endRole <;> simp [hz.2.2.2.2.2.2.2.1])
      hCMat.2.2.2 hCutMem.2 ctx.hWL (by simpa only [hFl] using hWpA.1) (by simpa only [hFl] using hWpB.1) (by simpa only [hFl] using hWOO'.1) (by simpa only [hFl] using hWOO'.2)
      (by simpa only [hFl] using hWpA.2.1) (by simpa only [hFl] using hWpB.2.1) (by simpa only [hFl] using hWpA.2.2) (by simpa only [hFl] using hWpB.2.2)
    have hCutSlot : _df ctx.W cd.fBack + _dcb ctx.W cd.kPrev 0 0 ≤ fvOf vb tid tc (cs[aCut.val]'hcLt).cutFaceIdx + bcvOf vb tid tc (cs[aCut.val]'hcLt).cutBndIdx := by
      dsimp only [cornerIlam] at hFCut; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hFCut
      cases endRole with | none => dsimp only at hFCut; linarith | some isY => simp only [hz.2.2.1, Rat.cast_zero, zero_mul, add_zero] at hFCut; linarith
    obtain ⟨_, _, hCGet⟩ := hCutAl rfl; let a := supIdx P ((finRotate P.size).symm ((finRotate P.size)^[k] iX))
    obtain ⟨aCut', hkPrev', _, hOrdAll', hShEq'⟩ := (singleEar_outer_fan_structure D P cd ((finRotate P.size)^[k] iX)).2.2 hsCut
    have haCutEq : aCut'.val = aCut.val := by
      have hsp := physSingleEarCutPos_spec D hT hCore hBnd
      have hiEq := P.vertex.injective ((exists_unique_rimIdx P cd.sCut_shell).choose_spec.1.trans hsCut.symm)
      have hTot := ctx.hTotRim; simp only [↓reduceIte] at hTot
      have hgLe : g ≤ D.B - 1 := (Finset.single_le_sum (f := fun j => physicalEffFan D hT hCore hBnd ((patchOf D hT hCore).vertex ((finRotate (patchOf D hT hCore).size)^[j] (r0Start D hT S hCore hPockets hBnd)))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)).trans_eq hTot
      have hlt' : aCut'.val < D.B := by have := aCut'.isLt; change aCut'.val < g at this; omega
      exact ownerStep_inj_lt D a hlt' (by omega) (hkPrev'.trans (by simpa only [a, hiEq] using hsp.1.symm))
    have hgLeB : g ≤ D.B - 1 := by
      have hTot := ctx.hTotRim; simp only [↓reduceIte] at hTot
      exact (Finset.single_le_sum (f := fun j => physicalEffFan D hT hCore hBnd ((patchOf D hT hCore).vertex ((finRotate (patchOf D hT hCore).size)^[j] (r0Start D hT S hCore hPockets hBnd)))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)).trans_eq hTot
    have hB1 : 6 ≤ D.B - 1 := by have h6 := ctx.hB0Ge6; simpa only [↓reduceIte] using h6
    have haCut'Lt : aCut'.val < g := aCut'.isLt
    let aC : Fin g := ⟨aCut.val, haLt⟩
    have hInj : Function.Injective (fun t : Fin g => ownerStep D (if t.val < aCut'.val then t.val else t.val + 1) a) := fun t1 t2 h => by
      have ht1 := t1.isLt; have ht2 := t2.isLt
      have h1 := ownerStep_inj_lt D a (m1 := if t1.val < aCut'.val then t1.val else t1.val + 1) (m2 := if t2.val < aCut'.val then t2.val else t2.val + 1) (by by_cases c : t1.val < aCut'.val; simp only [c, ↓reduceIte]; omega; simp only [c, ↓reduceIte]; omega) (by by_cases c : t2.val < aCut'.val; simp only [c, ↓reduceIte]; omega; simp only [c, ↓reduceIte]; omega) h
      exact Fin.ext (by by_cases c1 : t1.val < aCut'.val <;> by_cases c2 : t2.val < aCut'.val <;> simp [c1, c2] at h1 <;> omega)
    have hShSum : (∑ kE ∈ _sh s, (_df ctx.W (_bef kE) + _db ctx.W kE)) =
        ∑ t ∈ (Finset.univ : Finset (Fin g)).erase aC, (_df ctx.W (_bef (ctx.bndNode (cum0 + t.val))) + _db ctx.W (ctx.bndNode (cum0 + t.val))) := by
      rw [show _sh s = (Finset.univ.erase aC).image (fun t : Fin g => ownerStep D (if t.val < aCut'.val then t.val else t.val + 1) a) by
        rw [hShEq']; ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨t, ht, hx⟩ => ⟨⟨t.val, t.isLt⟩, fun h => ht (Fin.ext (by have hv := congrArg Fin.val h; dsimp [aC] at hv; rw [← haCutEq] at hv; exact hv)), hx⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t.val, t.isLt⟩, fun h => ht (Fin.ext (by have hv := congrArg Fin.val h; dsimp [aC]; rw [← haCutEq]; exact hv)), hx⟩⟩,
        Finset.sum_image (fun _ _ _ _ h => hInj h)]
      exact Finset.sum_congr rfl fun t ht => by rw [haCutEq, ((((ctx.hRimArc k hk t.val t.isLt).2 rfl).2 hsCut).2 (fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h))).1]
    have hErF := Finset.add_sum_erase (Finset.univ : Finset (Fin g)) (fun t : Fin g => fvOf vb tid tc (fs[t.val]'(hfLen.symm ▸ t.isLt))) (Finset.mem_univ aC)
    have hErB := Finset.add_sum_erase (Finset.univ : Finset (Fin g)) (fun t : Fin g => bovOf vb tid tc (bs[t.val]'(hbLen.symm ▸ t.isLt))) (Finset.mem_univ aC)
    have hRemLe : (∑ t ∈ (Finset.univ : Finset (Fin g)).erase aC, (_df ctx.W (_bef (ctx.bndNode (cum0 + t.val))) + _db ctx.W (ctx.bndNode (cum0 + t.val)))) ≤
        (∑ t ∈ (Finset.univ : Finset (Fin g)).erase aC, fvOf vb tid tc (fs[t.val]'(hfLen.symm ▸ t.isLt))) + (∑ t ∈ (Finset.univ : Finset (Fin g)).erase aC, bovOf vb tid tc (bs[t.val]'(hbLen.symm ▸ t.isLt))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht => ?_
      have hne : t.val ≠ aCut.val := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      have hArc := (((ctx.hRimArc k hk t.val t.isLt).2 rfl).2 hsCut).2 hne
      have hSF := hOrdAll' ⟨t.val, t.isLt⟩ (fun h => hne ((congrArg Fin.val h).trans haCutEq)); dsimp only at hSF; rw [haCutEq, hArc.1] at hSF
      have hle := (k302_sooFan_ord_le_match ctx k hk sig oL oR gbp gbn gLc endRole firstRad fs bs hFM.1 hFM.2.1 hFU hBU hEntry t.val t.isLt hArc.2 hSF.2 (fun _ hEq => by have hO := hSF.1; rw [cd.ordBnd_eq, hEq] at hO; exact (Finset.mem_erase.mp hO).1 rfl)).2.2
      cases endRole with
      | none => simp only [hgLc0 rfl, hz.2.2.2.2.2.2.1, ite_self, Rat.cast_zero, zero_mul, add_zero, sub_zero] at hle; exact hle
      | some isY => have hpr : gamPortRadShiftsQ vb.unifiedCert bi (_bkt) isY g t.val = (0, 0) := hz.2.2.2.2.2.2.2.1 isY g t.val; dsimp only at hle; rw [hz.2.2.1, hz.2.2.2.2.2.1, hpr] at hle; simp only [Rat.cast_zero, zero_mul, add_zero, sub_zero] at hle; exact hle
    have hAl := hCGet aCut.val hcLt
    dsimp only at hAl ⊢
    rw [hShSum, hMapF, hMapB, ← hErF, ← hErB]; rw [show (cs[aCut.val]'hcLt).ordFaceIdx = fs[aCut.val]'(hfLen.symm ▸ haLt) by simpa only [Nat.zero_add] using hAl.1,
        show (cs[aCut.val]'hcLt).ordBndIdx = bs[aCut.val]'(hbLen.symm ▸ haLt) by simpa only [Nat.zero_add] using hAl.2]; linarith

theorem k302_base_sdd_le_match
    (ctx : _mc)
    (fXIdx fYIdx : Nat) (hSdd : List.Forall₂ (_fm) [fXIdx, fYIdx] (buildD2BaseSddFaces _uc bi (_bkt)))
    (hUX : tc.usedF.find? fXIdx = some ()) (hUY : tc.usedF.find? fYIdx = some ()) :
    _df ctx.W bridge.fX + _df ctx.W bridge.fY + sddGamShiftLoc D bridge _uc bi ≤ fvOf vb tid tc fXIdx + fvOf vb tid tc fYIdx := by
  have hFl := hSV.unified_flags_eq; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd
  have ha0 := S.a0_ge_two; have ha1 := S.a1_ge_two
  have h0P : 1 ≤ rimOff0 S hCore hPockets S.a0 := by
    unfold rimOff0
    have h := Finset.single_le_sum (f := fun j : Fin S.a0 => if j.val < S.a0 then 1 + blockEarDelta (extractStepGeo0 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a0))
    simp only [show (0 : Nat) < S.a0 by omega, ↓reduceIte] at h; omega
  have h1P : 1 ≤ rimOff1 S hCore hPockets S.a1 := by
    unfold rimOff1
    have h := Finset.single_le_sum (f := fun j : Fin S.a1 => if j.val < S.a1 then 1 + blockEarDelta (extractStepGeo1 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a1))
    simp only [show (0 : Nat) < S.a1 by omega, ↓reduceIte] at h; omega
  let b := _bkt; let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags b
  let sfX : D2SymFace := ⟨⟨svOf secTag xyOn ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩, none, 0, none, 0, (gamSddShiftsQ _uc bi false).1⟩, ⟨.deep (b.a0 + 2), some (.sd .sdL (b.a1 + 2)), -1, none, 0, (gamSddShiftsQ _uc bi false).2.1⟩, ⟨.deep (b.a1 + 2), some (.sd .sdR (b.a0 + 2)), 1, none, 0, (gamSddShiftsQ _uc bi false).2.2⟩⟩
  let sfY : D2SymFace := ⟨⟨svOf secTag xyOn ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩, none, 0, none, 0, (gamSddShiftsQ _uc bi true).1⟩, ⟨.deep (b.a1 + 2), some (.sd .sdL (b.a0 + 2)), -1, none, 0, (gamSddShiftsQ _uc bi true).2.1⟩, ⟨.deep (b.a0 + 2), some (.sd .sdR (b.a1 + 2)), 1, none, 0, (gamSddShiftsQ _uc bi true).2.2⟩⟩
  have hSdd' : _fm fXIdx sfX ∧
      _fm fYIdx sfY := by
    dsimp only [buildD2BaseSddFaces] at hSdd
    rw [hFl, List.forall₂_cons, List.forall₂_cons] at hSdd
    exact ⟨hSdd.1, hSdd.2.1⟩
  have hfXVal : bridge.fX.val = {bridge.pX, bridge.d0, bridge.d1} := bridge.fX_val.trans (_p3 bridge.d0 bridge.d1 bridge.pX).2.2.2.1
  have hfXDir : (bridge.pX, bridge.d0) ∈ directedEdges (positiveTriangle bridge.fX) := by
    rw [directedEdges_of_pair D bridge.fX_val bridge.d0_dir]; simp
  have hfYVal : bridge.fY.val = {bridge.pY, bridge.d1, bridge.d0} := by rw [bridge.fY_val]; ext z; simp; tauto
  have hfYDir : (bridge.pY, bridge.d1) ∈ directedEdges (positiveTriangle bridge.fY) := by
    have hYv : bridge.fY.val = {bridge.d1, bridge.d0, bridge.pY} := by rw [bridge.fY_val]; ext z; simp; tauto
    rw [directedEdges_of_pair D hYv bridge.d1_dir]; simp
  have hFX := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W bridge.fX hfXVal hfXDir fXIdx sfX hSdd'.1 hUX
    (by have hL : 0 < (stepRimEntries _uc b false S.a0 (_gn0) (_ch0) e1 e0 ⟨0, by omega⟩).length := by rw [stepRimEntries_length]; omega
        obtain ⟨_, hg⟩ := ctx.hGet0 ⟨0, by omega⟩ 0 hL; rw [stepRimEntries_get0] at hg; simp only [rimOff0_zero, Nat.add_zero] at hg
        have hw := ctx.hWpRim 0 (by have := hcyc.2.2.2.2.2.1; omega)
        have hpe : (_pat).vertex ((finRotate (_pat).size)^[0] (_r0s)) = bridge.pX := by rw [Function.iterate_zero_apply, hcyc.1]
        rw [hpe] at hw; exact hw.trans (by rw [hg]; unfold stepRimCoreEntry; simp [hFl, sfX, secTag, xyOn, b]))
    ctx.hWpD0 ctx.hWpD1
    (by rw [ctx.hWDD.1]; simp [sfX, cornerBaseLx])
    (by rw [show (bridge.d1, bridge.pX) = (bridge.pX, bridge.d1).swap from rfl, ctx.W.lx_antisymm, ctx.hWSD.2.2.2.2.1.1, cornerBaseLx_ek_neg_loc])
    (by rw [ctx.hWSD.1.1, cornerBaseLx_ek_pos_loc])
    (by rw [ctx.hWDD.2]; simp [sfX, cornerBaseLe])
    (by rw [show (bridge.d1, bridge.pX) = (bridge.pX, bridge.d1).swap from rfl, ctx.W.le_antisymm, ctx.hWSD.2.2.2.2.1.2, cornerBaseLe_ek_neg_loc])
    (by rw [ctx.hWSD.1.2, cornerBaseLe_ek_pos_loc])
  have hFY := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W bridge.fY hfYVal hfYDir fYIdx sfY hSdd'.2 hUY
    (by have hL : 0 < (stepRimEntries _uc b true S.a1 (_gn1) (_ch1) e0 e1 ⟨0, by omega⟩).length := by rw [stepRimEntries_length]; omega
        obtain ⟨_, hg⟩ := ctx.hGet1 ⟨0, by omega⟩ 0 hL; rw [stepRimEntries_get0] at hg; simp only [rimOff1_zero, Nat.add_zero] at hg
        have hw := ctx.hWpRim (rimOff0 S hCore hPockets S.a0) (by have := hcyc.2.2.2.2.2.1; omega)
        have hpe : (_pat).vertex ((finRotate (_pat).size)^[rimOff0 S hCore hPockets S.a0] (_r0s)) = bridge.pY := by rw [← hcyc.2.2.2.1, hcyc.2.1]
        rw [hpe] at hw; exact hw.trans (by rw [hg]; unfold stepRimCoreEntry; simp [hFl, sfY, secTag, xyOn, b]))
    ctx.hWpD1 ctx.hWpD0
    (by rw [show (bridge.d1, bridge.d0) = (bridge.d0, bridge.d1).swap from rfl, ctx.W.lx_antisymm, ctx.hWDD.1]; simp [sfY, cornerBaseLx])
    (by rw [show (bridge.d0, bridge.pY) = (bridge.pY, bridge.d0).swap from rfl, ctx.W.lx_antisymm, ctx.hWSD.2.1.1, cornerBaseLx_ek_neg_loc])
    (by rw [ctx.hWSD.2.2.2.1.1, cornerBaseLx_ek_pos_loc])
    (by rw [show (bridge.d1, bridge.d0) = (bridge.d0, bridge.d1).swap from rfl, ctx.W.le_antisymm, ctx.hWDD.2]; simp [sfY, cornerBaseLe])
    (by rw [show (bridge.d0, bridge.pY) = (bridge.pY, bridge.d0).swap from rfl, ctx.W.le_antisymm, ctx.hWSD.2.1.2, cornerBaseLe_ek_neg_loc])
    (by rw [ctx.hWSD.2.2.2.1.2, cornerBaseLe_ek_pos_loc])
  unfold sddGamShiftLoc; simp only [sfX, sfY, cornerIlam, zero_mul,
    show normSq D bridge.d1 bridge.d0 = normSq D bridge.d0 bridge.d1 from normSq_symm _ _ _,
    show normSq D bridge.d0 bridge.pY = normSq D bridge.pY bridge.d0 from normSq_symm _ _ _,
    show normSq D bridge.d1 bridge.pX = normSq D bridge.pX bridge.d1 from normSq_symm _ _ _] at hFX hFY ⊢; linarith

theorem k302_ctx_hWSO_right_pair
    (ctx : _mc)
    (j : Nat) (hj : j < (_pat).size) :
    let P := _pat; let b := _bkt; let T := _dt
    let rimIdx (k : ℕ) := (finRotate P.size)^[k] (_r0s)
    let entJ := (_ae)[j]'(ctx.hLen.symm ▸ hj)
    let jN := (j + 1) % P.size; let hjN : jN < P.size := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    let entN := (_ae)[jN]'(ctx.hLen.symm ▸ hjN); let o := P.support (rimIdx j)
    ctx.W.p o = (T.pInt (.outer entJ.oR) : ℝ) / _denR ∧
    ctx.W.lx (P.vertex (rimIdx j), o) = (T.lxInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entJ.sig) entJ.oR .soR entJ.sig.g) : ℝ) / _denR ∧
    ctx.W.le (P.vertex (rimIdx j), o) = (T.leInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entJ.sig) entJ.oR .soR entJ.sig.g) : ℝ) / _denR ∧
    ctx.W.lx (P.vertex (finRotate P.size (rimIdx j)), o) = (T.lxInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entN.sig) entJ.oR .soL entN.sig.g) : ℝ) / _denR ∧
    ctx.W.le (P.vertex (finRotate P.size (rimIdx j)), o) = (T.leInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entN.sig) entJ.oR .soL entN.sig.g) : ℝ) / _denR := by
  intro P b T rimIdx entJ jN hjN entN o
  let B0 := D.B - if e1Flag then 1 else 0; let rimG (k : ℕ) := _eff (P.vertex (rimIdx k))
  let rimCum (k : ℕ) := ∑ t ∈ Finset.range k, rimG t; let u : Fin B0 := ⟨(rimCum j + rimG j) % B0, Nat.mod_lt _ ctx.hB0⟩
  have hoEq : o = _own (ctx.bndNode u.val) := by dsimp only [o]; rw [← owner_supIdx P (rimIdx j), ctx.hSupCur j hj, Finset.sum_range_succ, ctx.hBndMod]
  have hOutU : ctx.outerLbl u = entJ.oR := ctx.hOutR j hj; have hgJ : entJ.sig.g = rimG j := ctx.hSigG j hj; have hgN : entN.sig.g = rimG jN := ctx.hSigG jN hjN
  have hjLt : j < P.size := hj
  have hjPos : 0 < P.size := Nat.lt_of_le_of_lt (Nat.zero_le j) hjLt
  have hRotEq : finRotate P.size (rimIdx j) = rimIdx jN := by
    apply Fin.ext; dsimp only [rimIdx, jN]; rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, finRotate_iter_val_loc, finRotate_iter_val_loc]
    by_cases hlt : j + 1 < P.size
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod, Nat.add_assoc]
    · have hjEq : j + 1 = P.size := by omega
      rw [hjEq, Nat.mod_self, Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc, hjEq, Nat.add_mod_right, Nat.add_zero]
  have huN : (⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩ : Fin B0) = u := by
    apply Fin.ext; dsimp only [u, jN]
    by_cases hlt : j + 1 < P.size
    · rw [Nat.mod_eq_of_lt hlt, Nat.add_zero]; exact congrArg (· % B0) (Finset.sum_range_succ rimG j)
    · have hjEq : j + 1 = P.size := by omega
      rw [hjEq, Nat.mod_self, Nat.add_zero, show rimCum 0 = 0 by simp [rimCum], show rimCum j + rimG j = B0 by rw [← Finset.sum_range_succ, hjEq]; exact ctx.hTotRim, Nat.mod_self, Nat.zero_mod]
  have hR := ctx.hWSO j hj (rimG j) le_rfl; have hL := ctx.hWSO jN hjN 0 (Nat.zero_le _)
  have htagR : (if rimG j == 0 then D2SoTag.soL else if rimG j == rimG j then .soR else .soIn) = (if rimG j == 0 then .soL else .soR) := by simp
  refine ⟨by rw [hoEq, (ctx.hWpOut u).1, hOutU],
    by rw [hoEq]; have h := hR.1; change ctx.W.lx (P.vertex (rimIdx j), _own (ctx.bndNode u.val)) = ((T.lxInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entJ.sig) (ctx.outerLbl u) (if rimG j == 0 then .soL else if rimG j == rimG j then .soR else .soIn) (rimG j)) : Int) : ℝ) / _denR at h; rwa [htagR, soKey_right_tag_loc, hOutU, ← hgJ] at h,
    by rw [hoEq]; have h := hR.2; change ctx.W.le (P.vertex (rimIdx j), _own (ctx.bndNode u.val)) = ((T.leInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entJ.sig) (ctx.outerLbl u) (if rimG j == 0 then .soL else if rimG j == rimG j then .soR else .soIn) (rimG j)) : Int) : ℝ) / _denR at h; rwa [htagR, soKey_right_tag_loc, hOutU, ← hgJ] at h,
    by rw [hoEq, hRotEq]; have h := hL.1; change ctx.W.lx (P.vertex (rimIdx jN), _own (ctx.bndNode (⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩ : Fin B0).val)) = ((T.lxInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entN.sig) (ctx.outerLbl ⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩) .soL (rimG jN)) : Int) : ℝ) / _denR at h; rwa [huN, hOutU, ← hgN] at h,
    by rw [hoEq, hRotEq]; have h := hL.2; change ctx.W.le (P.vertex (rimIdx jN), _own (ctx.bndNode (⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩ : Fin B0).val)) = ((T.leInt (soKey (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags b) entN.sig) (ctx.outerLbl ⟨(rimCum jN + 0) % B0, Nat.mod_lt _ ctx.hB0⟩) .soL (rimG jN)) : Int) : ℝ) / _denR at h; rwa [huN, hOutU, ← hgN] at h⟩

lemma k302_port_le_match
    (hAux : checkK302AuxGuardsTight cert = true) (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (ctx : _mc)
    (isY : Bool) (hOff : isY = true → _eff bridge.pX + walkPrefixL S.a0 (_gn0) (_ch0) S.a0 = (_bkt).gX + (_bkt).L0)
    (fs bs : List Nat) (cs : List D2CutOption)
    (hFM : _fanm fs bs cs (buildD2PortFanSpec _uc bi (_bkt) isY (if isY then e0.lastOut else e1.lastOut) (if isY then e1.firstOut else e0.firstOut)))
    (hCutAl : e1Flag = true → CutIdxAligned 0 fs bs cs)
    (hFU : ∀ fi ∈ fs, tc.usedF.find? fi = some ()) (hBU : ∀ bId ∈ bs, tc.usedB.find? bId = some ())
    (hCU : ∀ c ∈ cs, tc.usedF.find? c.cutFaceIdx = some () ∧ tc.usedB.find? c.cutBndIdx = some ()) :
    let b := _bkt; let sP := if isY then bridge.pY else bridge.pX; let cum0 := if isY then b.gX + b.L0 else 0
    let gP := if isY then b.gY else b.gX; let P := _pat
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, sP ≠ (extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd)).sCut) →
      (∑ kE ∈ _sh sP, (_df ctx.W (_bef kE) + _db ctx.W kE)) +
      fanGamShiftM0 D ctx.bndNode _uc bi b sP cum0 gP 0 (some isY) false ≤ (fs.map (fvOf vb tid tc)).sum + (bs.map (bovOf vb tid tc)).sum) ∧
    (∀ hT1 : e1Flag = true, let cd := extractSingleEarCutData D hT hCore P (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      sP = cd.sCut → ∃ hc : aCut.val < cs.length, let c := cs[aCut.val]'hc
        (∑ kE ∈ _sh sP, (_df ctx.W (_bef kE) + _db ctx.W kE)) +
        (_df ctx.W cd.fBack + _dcb ctx.W cd.kPrev 0 0) ≤
          (fs.map (fvOf vb tid tc)).sum - fvOf vb tid tc c.ordFaceIdx + fvOf vb tid tc c.cutFaceIdx +
          ((bs.map (bovOf vb tid tc)).sum - bovOf vb tid tc c.ordBndIdx + bcvOf vb tid tc c.cutBndIdx)) := by
  intro b sP cum0 gP P; have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd
  have ha0 := S.a0_ge_two; have ha1 := S.a1_ge_two
  have h0P : 1 ≤ rimOff0 S hCore hPockets S.a0 := by
    unfold rimOff0
    have h := Finset.single_le_sum (f := fun j : Fin S.a0 => if j.val < S.a0 then 1 + blockEarDelta (extractStepGeo0 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a0))
    simp only [show (0 : Nat) < S.a0 by omega, ↓reduceIte] at h; omega
  have h1P : 1 ≤ rimOff1 S hCore hPockets S.a1 := by
    unfold rimOff1
    have h := Finset.single_le_sum (f := fun j : Fin S.a1 => if j.val < S.a1 then 1 + blockEarDelta (extractStepGeo1 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a1))
    simp only [show (0 : Nat) < S.a1 by omega, ↓reduceIte] at h; omega
  let kP := if isY then rimOff0 S hCore hPockets S.a0 else 0
  have hkPLt : kP < P.size := by
    have hsz : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 = P.size := hcyc.2.2.2.2.2.1
    cases isY <;> dsimp [kP] <;> omega
  have hvP : P.vertex ((finRotate P.size)^[kP] (_r0s)) = sP := by
    cases isY <;> dsimp [kP, sP]
    · rw [hcyc.1]
    · rw [← hcyc.2.2.2.1, hcyc.2.1]
  have hCumP : (∑ j ∈ Finset.range kP, _eff (P.vertex ((finRotate P.size)^[j] (_r0s)))) = cum0 := by
    have hoff := rimCum_sector_offsets D hT hReg S hCore hPockets hBnd
    cases isY with
    | false => dsimp [kP, cum0]
    | true =>
      dsimp [kP, cum0]
      have hR := hoff.2.2.2.1; dsimp only at hR
      rw [hR]; exact hOff rfl
  have hFl := hSV.unified_flags_eq; let op := if isY then e0.lastOut else e1.lastOut; let on := if isY then e1.firstOut else e0.firstOut
  let sPort : D2SiteSig := ⟨if d2XyOn (_uc).flags b then (if isY then 12 else 11) else 1, gP, false, 0, 0⟩
  have hEntry : let ent := (_ae)[kP]'(ctx.hLen.symm ▸ hkPLt)
      sPort = ent.sig ∧ (1 ≤ sPort.g → portFanOL (d2XyOn (_uc).flags b) isY gP op = ent.oL ∧ portFanOR (d2XyOn (_uc).flags b) isY gP on = ent.oR) ∧
      (∀ pos, pos + 1 < sPort.g → o3Label (hasSecTag cert.hd.flags) (hasKeepO3Gb cert.hd.flags) sPort.g pos sPort.isTip (max 1 op.gCap) (max 1 on.gCap) sPort.sjt sPort.pt = ent.oIn pos) := by
    cases isY with
    | false =>
      have hL : 0 < (stepRimEntries _uc b false S.a0 (_gn0) (_ch0) e1 e0 ⟨0, by omega⟩).length := by rw [stepRimEntries_length]; omega
      obtain ⟨_, hg⟩ := ctx.hGet0 ⟨0, by omega⟩ 0 hL; rw [stepRimEntries_get0] at hg; simp only [rimOff0_zero, Nat.add_zero] at hg
      have hg' : (_ae)[kP]'(ctx.hLen.symm ▸ hkPLt) = _ := hg
      dsimp only [sPort, gP, op, on, b]; rw [hg']; exact ⟨by unfold stepRimCoreEntry; simp,
        fun h1 => by
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          exact ⟨by unfold stepRimCoreEntry; simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h1],
                 by unfold stepRimCoreEntry; simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h1]⟩,
        fun _ _ => by unfold stepRimCoreEntry; simp [hFl]⟩
    | true =>
      have hL : 0 < (stepRimEntries _uc b true S.a1 (_gn1) (_ch1) e0 e1 ⟨0, by omega⟩).length := by rw [stepRimEntries_length]; omega
      obtain ⟨_, hg⟩ := ctx.hGet1 ⟨0, by omega⟩ 0 hL; rw [stepRimEntries_get0] at hg; simp only [rimOff1_zero, Nat.add_zero] at hg
      have hg' : (_ae)[kP]'(ctx.hLen.symm ▸ hkPLt) = _ := hg
      dsimp only [sPort, gP, op, on, b]; rw [hg']; exact ⟨by unfold stepRimCoreEntry; simp,
        fun h1 => by
          simp only [↓reduceIte] at h1
          exact ⟨by unfold stepRimCoreEntry; simp only [↓reduceDIte, ↓reduceIte, h1],
                 by unfold stepRimCoreEntry; simp only [↓reduceDIte, ↓reduceIte, h1]⟩,
        fun _ _ => by unfold stepRimCoreEntry; simp [hFl]⟩
  have hRes := k302_sooFan_dual_le_match hAux hE1 ctx kP hkPLt sPort _ _ (max 1 op.gCap) (max 1 on.gCap) 0 (some isY) false (fun _ => rfl) fs bs cs hFM hCutAl hFU hBU hCU hEntry
  dsimp only at hRes
  have hGEq : _eff sP = gP := by
    have h := (hEntry.1 ▸ ctx.hSigG kP hkPLt).symm; rw [hvP] at h
    exact h.trans (by cases isY <;> rfl)
  rw [hvP, hCumP, hGEq] at hRes; exact hRes

lemma k302_ilam_nn {cert : K302FullCert} (sb : K302StrongBundle cert) (tc : TidChecked302)
    (hIlam : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0) (e : D2IeLabel) :
    0 ≤ ((dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).ilamInt e : ℝ) / (cert.hd.den : ℝ) :=
  div_nonneg (by exact_mod_cast (dualTableOf302 sb.maps tc.rtb sb.stFin hIlam).ilam_nonneg e) (by exact_mod_cast sb.hd_den_pos.le)

lemma k302_c2_nf (ctx : _mc)
    {u v dS oR : Fin D.m} {fD fS : D.Face} (hfD : fD.val = {u, v, dS}) (hdD : (u, v) ∈ directedEdges (positiveTriangle fD)) (hfS : fS.val = {u, oR, v}) (hdS : (u, oR) ∈ directedEdges (positiveTriangle fS))
    {sv1 sv2 tau : D2VertLabel} {oRL : D2OuterLabel} {ekSd1 ekSd2 ekSo1 ekSo2 : D2EdgeLabel} {eid : D2IeLabel} {gl1 gl2 : ℚ}
    (hpU : ctx.W.p u = ((_dt).pInt sv1 : ℝ) / _denR) (hpV : ctx.W.p v = ((_dt).pInt sv2 : ℝ) / _denR) (hpD : ctx.W.p dS = ((_dt).pInt tau : ℝ) / _denR) (hpO : ctx.W.p oR = ((_dt).pInt (.outer oRL) : ℝ) / _denR)
    (hlVD : ctx.W.lx (v, dS) = ((_dt).lxInt ekSd2 : ℝ) / _denR) (hmVD : ctx.W.le (v, dS) = ((_dt).leInt ekSd2 : ℝ) / _denR)
    (hlUD : ctx.W.lx (u, dS) = ((_dt).lxInt ekSd1 : ℝ) / _denR) (hmUD : ctx.W.le (u, dS) = ((_dt).leInt ekSd1 : ℝ) / _denR)
    (hlUO : ctx.W.lx (u, oR) = ((_dt).lxInt ekSo1 : ℝ) / _denR) (hmUO : ctx.W.le (u, oR) = ((_dt).leInt ekSo1 : ℝ) / _denR)
    (hlVO : ctx.W.lx (v, oR) = ((_dt).lxInt ekSo2 : ℝ) / _denR) (hmVO : ctx.W.le (v, oR) = ((_dt).leInt ekSo2 : ℝ) / _denR)
    (hlUV : ctx.W.lx (u, v) = ((_dt).ilxInt eid : ℝ) / _denR) (hmUV : ctx.W.le (u, v) = ((_dt).ileInt eid : ℝ) / _denR)
    (fi1 fi2 : Nat)
    (hM1 : _fm fi1 ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eid, 1, 0⟩⟩)
    (hM2 : _fm fi2 ⟨⟨sv1, some ekSo2, -1, none, 0, gl2⟩, ⟨.outer oRL, none, 0, some eid, -1, 0⟩, ⟨sv2, some ekSo1, 1, none, 0, gl1⟩⟩)
    (hU1 : tc.usedF.find? fi1 = some ()) (hU2 : tc.usedF.find? fi2 = some ()) :
    ∃ del : ℝ, 0 ≤ del ∧ _df ctx.W fD + _df ctx.W fS + del + (gl1 : ℝ) * normSq D u oR + (gl2 : ℝ) * normSq D oR v ≤ fvOf vb tid tc fi1 + fvOf vb tid tc fi2 + (((_dt).ilamInt eid : ℝ) / _denR) * Real.pi := by
  have hCut := _dcn D (k302_ilam_nn sb tc hIlam eid) hdD (by rw [directedEdges_of_pair D hfS hdS]; simp) hfD (hfS.trans (_p3 u oR v).2.2.2.1)
  have hF1 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fD hfD hdD fi1 _ hM1 hU1 hpU hpV hpD (by rw [hlVD, cornerBaseLx_ek_pos_loc]) (by rw [show (dS, u) = (u, dS).swap from rfl, ctx.W.lx_antisymm, hlUD, cornerBaseLx_ek_neg_loc]) (by rw [hlUV, cornerBaseLx_ie_pos_loc]) (by rw [hmVD, cornerBaseLe_ek_pos_loc]) (by rw [show (dS, u) = (u, dS).swap from rfl, ctx.W.le_antisymm, hmUD, cornerBaseLe_ek_neg_loc]) (by rw [hmUV, cornerBaseLe_ie_pos_loc])
  have hF2 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fS hfS hdS fi2 _ hM2 hU2 hpU hpO hpV (by rw [show (oR, v) = (v, oR).swap from rfl, ctx.W.lx_antisymm, hlVO, cornerBaseLx_ek_neg_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.lx_antisymm, hlUV, cornerBaseLx_ie_neg_loc]) (by rw [hlUO, cornerBaseLx_ek_pos_loc]) (by rw [show (oR, v) = (v, oR).swap from rfl, ctx.W.le_antisymm, hmVO, cornerBaseLe_ek_neg_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.le_antisymm, hmUV, cornerBaseLe_ie_neg_loc]) (by rw [hmUO, cornerBaseLe_ek_pos_loc])
  refine ⟨_, hCut, ?_⟩; dsimp only [cornerIlam] at hF1 hF2; simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero] at hF1 hF2; linarith

lemma k302_c4_nf (ctx : _mc)
    {u v dS tA oL oR : Fin D.m} {fD fS fL fR : D.Face} (hfD : fD.val = {u, v, dS}) (hdD : (u, v) ∈ directedEdges (positiveTriangle fD)) (hfS : fS.val = {u, tA, v}) (hdS : (u, tA) ∈ directedEdges (positiveTriangle fS)) (hfL : fL.val = {u, oL, tA}) (hdL : (u, oL) ∈ directedEdges (positiveTriangle fL)) (hfR : fR.val = {tA, oR, v}) (hdR : (tA, oR) ∈ directedEdges (positiveTriangle fR))
    {sv1 sv2 svT tau : D2VertLabel} {oLL oRL : D2OuterLabel} {ekSd1 ekSd2 ekSU ekTL ekTR ekSV : D2EdgeLabel} {eR eL e2 : D2IeLabel} {gl1 gl2 : ℚ}
    (hpU : ctx.W.p u = ((_dt).pInt sv1 : ℝ) / _denR) (hpV : ctx.W.p v = ((_dt).pInt sv2 : ℝ) / _denR) (hpT : ctx.W.p tA = ((_dt).pInt svT : ℝ) / _denR) (hpD : ctx.W.p dS = ((_dt).pInt tau : ℝ) / _denR) (hpOL : ctx.W.p oL = ((_dt).pInt (.outer oLL) : ℝ) / _denR) (hpOR : ctx.W.p oR = ((_dt).pInt (.outer oRL) : ℝ) / _denR)
    (hlVD : ctx.W.lx (v, dS) = ((_dt).lxInt ekSd2 : ℝ) / _denR) (hmVD : ctx.W.le (v, dS) = ((_dt).leInt ekSd2 : ℝ) / _denR)
    (hlUD : ctx.W.lx (u, dS) = ((_dt).lxInt ekSd1 : ℝ) / _denR) (hmUD : ctx.W.le (u, dS) = ((_dt).leInt ekSd1 : ℝ) / _denR)
    (hlUOL : ctx.W.lx (u, oL) = ((_dt).lxInt ekSU : ℝ) / _denR) (hmUOL : ctx.W.le (u, oL) = ((_dt).leInt ekSU : ℝ) / _denR)
    (hlTOL : ctx.W.lx (tA, oL) = ((_dt).lxInt ekTL : ℝ) / _denR) (hmTOL : ctx.W.le (tA, oL) = ((_dt).leInt ekTL : ℝ) / _denR)
    (hlTOR : ctx.W.lx (tA, oR) = ((_dt).lxInt ekTR : ℝ) / _denR) (hmTOR : ctx.W.le (tA, oR) = ((_dt).leInt ekTR : ℝ) / _denR)
    (hlVOR : ctx.W.lx (v, oR) = ((_dt).lxInt ekSV : ℝ) / _denR) (hmVOR : ctx.W.le (v, oR) = ((_dt).leInt ekSV : ℝ) / _denR)
    (hlUV : ctx.W.lx (u, v) = ((_dt).ilxInt eR : ℝ) / _denR) (hmUV : ctx.W.le (u, v) = ((_dt).ileInt eR : ℝ) / _denR)
    (hlUT : ctx.W.lx (u, tA) = ((_dt).ilxInt eL : ℝ) / _denR) (hmUT : ctx.W.le (u, tA) = ((_dt).ileInt eL : ℝ) / _denR)
    (hlTV : ctx.W.lx (tA, v) = ((_dt).ilxInt e2 : ℝ) / _denR) (hmTV : ctx.W.le (tA, v) = ((_dt).ileInt e2 : ℝ) / _denR)
    (f1 f2 f3 f4 : Nat)
    (hM1 : _fm f1 ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eR, 1, 0⟩⟩)
    (hM2 : _fm f2 ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩)
    (hM3 : _fm f3 ⟨⟨sv1, some ekTL, -1, none, 0, 0⟩, ⟨.outer oLL, none, 0, some eL, -1, 0⟩, ⟨svT, some ekSU, 1, none, 0, gl1⟩⟩)
    (hM4 : _fm f4 ⟨⟨svT, some ekSV, -1, none, 0, gl2⟩, ⟨.outer oRL, none, 0, some e2, -1, 0⟩, ⟨sv2, some ekTR, 1, none, 0, 0⟩⟩)
    (hU1 : tc.usedF.find? f1 = some ()) (hU2 : tc.usedF.find? f2 = some ()) (hU3 : tc.usedF.find? f3 = some ()) (hU4 : tc.usedF.find? f4 = some ()) :
    ∃ del : ℝ, 0 ≤ del ∧ _df ctx.W fD + _df ctx.W fS + _df ctx.W fL + _df ctx.W fR + del + (gl1 : ℝ) * normSq D u oL + (gl2 : ℝ) * normSq D oR v ≤ fvOf vb tid tc f1 + fvOf vb tid tc f2 + fvOf vb tid tc f3 + fvOf vb tid tc f4 + ((([eR, eL, e2].map (_dt).ilamInt).sum : Int) : ℝ) / _denR * Real.pi := by
  have hSD := directedEdges_of_pair D hfS hdS; have hLD := directedEdges_of_pair D hfL hdL; have hRD := directedEdges_of_pair D hfR hdR
  have hCR := _dcn D (k302_ilam_nn sb tc hIlam eR) hdD (by rw [hSD]; simp) hfD (hfS.trans (_p3 u tA v).2.2.2.1)
  have hCL := _dcn D (k302_ilam_nn sb tc hIlam eL) hdS (by rw [hLD]; simp) hfS (hfL.trans (_p3 u oL tA).2.2.2.1)
  have hC2 := _dcn D (k302_ilam_nn sb tc hIlam e2) (by rw [hSD]; simp) (by rw [hRD]; simp) (hfS.trans (_p3 u tA v).2.2.1) (hfR.trans (_p3 tA oR v).2.2.2.1)
  have hF1 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fD hfD hdD f1 _ hM1 hU1 hpU hpV hpD (by rw [hlVD, cornerBaseLx_ek_pos_loc]) (by rw [show (dS, u) = (u, dS).swap from rfl, ctx.W.lx_antisymm, hlUD, cornerBaseLx_ek_neg_loc]) (by rw [hlUV, cornerBaseLx_ie_pos_loc]) (by rw [hmVD, cornerBaseLe_ek_pos_loc]) (by rw [show (dS, u) = (u, dS).swap from rfl, ctx.W.le_antisymm, hmUD, cornerBaseLe_ek_neg_loc]) (by rw [hmUV, cornerBaseLe_ie_pos_loc])
  have hF2 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fS hfS hdS f2 _ hM2 hU2 hpU hpT hpV (by rw [hlTV, cornerBaseLx_ie_pos_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.lx_antisymm, hlUV, cornerBaseLx_ie_neg_loc]) (by rw [hlUT, cornerBaseLx_ie_pos_loc]) (by rw [hmTV, cornerBaseLe_ie_pos_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.le_antisymm, hmUV, cornerBaseLe_ie_neg_loc]) (by rw [hmUT, cornerBaseLe_ie_pos_loc])
  have hF3 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fL hfL hdL f3 _ hM3 hU3 hpU hpOL hpT (by rw [show (oL, tA) = (tA, oL).swap from rfl, ctx.W.lx_antisymm, hlTOL, cornerBaseLx_ek_neg_loc]) (by rw [show (tA, u) = (u, tA).swap from rfl, ctx.W.lx_antisymm, hlUT, cornerBaseLx_ie_neg_loc]) (by rw [hlUOL, cornerBaseLx_ek_pos_loc]) (by rw [show (oL, tA) = (tA, oL).swap from rfl, ctx.W.le_antisymm, hmTOL, cornerBaseLe_ek_neg_loc]) (by rw [show (tA, u) = (u, tA).swap from rfl, ctx.W.le_antisymm, hmUT, cornerBaseLe_ie_neg_loc]) (by rw [hmUOL, cornerBaseLe_ek_pos_loc])
  have hF4 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fR hfR hdR f4 _ hM4 hU4 hpT hpOR hpV (by rw [show (oR, v) = (v, oR).swap from rfl, ctx.W.lx_antisymm, hlVOR, cornerBaseLx_ek_neg_loc]) (by rw [show (v, tA) = (tA, v).swap from rfl, ctx.W.lx_antisymm, hlTV, cornerBaseLx_ie_neg_loc]) (by rw [hlTOR, cornerBaseLx_ek_pos_loc]) (by rw [show (oR, v) = (v, oR).swap from rfl, ctx.W.le_antisymm, hmVOR, cornerBaseLe_ek_neg_loc]) (by rw [show (v, tA) = (tA, v).swap from rfl, ctx.W.le_antisymm, hmTV, cornerBaseLe_ie_neg_loc]) (by rw [hmTOR, cornerBaseLe_ek_pos_loc])
  refine ⟨_, add_nonneg (add_nonneg hCR hCL) hC2, ?_⟩; dsimp only [cornerIlam] at hF1 hF2 hF3 hF4
  simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_add, add_div, add_mul] at hF1 hF2 hF3 hF4 ⊢; linarith

lemma k302_c6_nf (ctx : _mc)
    (diag : Bool) {u v dS tA tB oL oM oR : Fin D.m} {fD fS1 fS2 fL fM fR : D.Face} (hfD : fD.val = {u, v, dS}) (hdD : (u, v) ∈ directedEdges (positiveTriangle fD))
    (hfSF : diag = false → fS1.val = {u, v, tB} ∧ fS2.val = {u, tA, tB} ∧ directedEdges (positiveTriangle fS1) = {(v, u), (u, tB), (tB, v)} ∧ directedEdges (positiveTriangle fS2) = {(tB, u), (u, tA), (tA, tB)})
    (hfST : diag = true → fS1.val = {u, v, tA} ∧ fS2.val = {v, tA, tB} ∧ directedEdges (positiveTriangle fS1) = {(v, u), (u, tA), (tA, v)} ∧ directedEdges (positiveTriangle fS2) = {(v, tA), (tA, tB), (tB, v)})
    (hfL : fL.val = {u, oL, tA}) (hdL : (u, oL) ∈ directedEdges (positiveTriangle fL)) (hfM : fM.val = {tA, oM, tB}) (hdM : (tA, oM) ∈ directedEdges (positiveTriangle fM)) (hfR : fR.val = {tB, oR, v}) (hdR : (tB, oR) ∈ directedEdges (positiveTriangle fR))
    {sv1 sv2 svA svB tau : D2VertLabel} {oLL oML oRL : D2OuterLabel} {ekSd1 ekSd2 ekSU ekAL ekAR ekBL ekBR ekSV : D2EdgeLabel} {e12 e1A eAB eB2 eDg : D2IeLabel} {gl1 gl2 : ℚ}
    (hpU : ctx.W.p u = ((_dt).pInt sv1 : ℝ) / _denR) (hpV : ctx.W.p v = ((_dt).pInt sv2 : ℝ) / _denR) (hpA : ctx.W.p tA = ((_dt).pInt svA : ℝ) / _denR) (hpB : ctx.W.p tB = ((_dt).pInt svB : ℝ) / _denR) (hpD : ctx.W.p dS = ((_dt).pInt tau : ℝ) / _denR)
    (hpOL : ctx.W.p oL = ((_dt).pInt (.outer oLL) : ℝ) / _denR) (hpOM : ctx.W.p oM = ((_dt).pInt (.outer oML) : ℝ) / _denR) (hpOR : ctx.W.p oR = ((_dt).pInt (.outer oRL) : ℝ) / _denR)
    (hlVD : ctx.W.lx (v, dS) = ((_dt).lxInt ekSd2 : ℝ) / _denR) (hmVD : ctx.W.le (v, dS) = ((_dt).leInt ekSd2 : ℝ) / _denR) (hlUD : ctx.W.lx (u, dS) = ((_dt).lxInt ekSd1 : ℝ) / _denR) (hmUD : ctx.W.le (u, dS) = ((_dt).leInt ekSd1 : ℝ) / _denR)
    (hlUOL : ctx.W.lx (u, oL) = ((_dt).lxInt ekSU : ℝ) / _denR) (hmUOL : ctx.W.le (u, oL) = ((_dt).leInt ekSU : ℝ) / _denR) (hlAOL : ctx.W.lx (tA, oL) = ((_dt).lxInt ekAL : ℝ) / _denR) (hmAOL : ctx.W.le (tA, oL) = ((_dt).leInt ekAL : ℝ) / _denR)
    (hlAOM : ctx.W.lx (tA, oM) = ((_dt).lxInt ekAR : ℝ) / _denR) (hmAOM : ctx.W.le (tA, oM) = ((_dt).leInt ekAR : ℝ) / _denR) (hlBOM : ctx.W.lx (tB, oM) = ((_dt).lxInt ekBL : ℝ) / _denR) (hmBOM : ctx.W.le (tB, oM) = ((_dt).leInt ekBL : ℝ) / _denR)
    (hlBOR : ctx.W.lx (tB, oR) = ((_dt).lxInt ekBR : ℝ) / _denR) (hmBOR : ctx.W.le (tB, oR) = ((_dt).leInt ekBR : ℝ) / _denR) (hlVOR : ctx.W.lx (v, oR) = ((_dt).lxInt ekSV : ℝ) / _denR) (hmVOR : ctx.W.le (v, oR) = ((_dt).leInt ekSV : ℝ) / _denR)
    (hl12 : ctx.W.lx (u, v) = ((_dt).ilxInt e12 : ℝ) / _denR) (hm12 : ctx.W.le (u, v) = ((_dt).ileInt e12 : ℝ) / _denR) (hl1A : ctx.W.lx (u, tA) = ((_dt).ilxInt e1A : ℝ) / _denR) (hm1A : ctx.W.le (u, tA) = ((_dt).ileInt e1A : ℝ) / _denR)
    (hlAB : ctx.W.lx (tA, tB) = ((_dt).ilxInt eAB : ℝ) / _denR) (hmAB : ctx.W.le (tA, tB) = ((_dt).ileInt eAB : ℝ) / _denR) (hlB2 : ctx.W.lx (tB, v) = ((_dt).ilxInt eB2 : ℝ) / _denR) (hmB2 : ctx.W.le (tB, v) = ((_dt).ileInt eB2 : ℝ) / _denR)
    (hlDg : (if !diag then ctx.W.lx (u, tB) else ctx.W.lx (tA, v)) = ((_dt).ilxInt eDg : ℝ) / _denR) (hmDg : (if !diag then ctx.W.le (u, tB) else ctx.W.le (tA, v)) = ((_dt).ileInt eDg : ℝ) / _denR)
    (f1 f2 f3 f4 f5 f6 : Nat)
    (hM1 : _fm f1 ⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some e12, 1, 0⟩⟩)
    (hM2 : _fm f2 (if !diag then ⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩ else ⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩))
    (hM3 : _fm f3 (if !diag then ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩ else ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩))
    (hM4 : _fm f4 ⟨⟨sv1, some ekAL, -1, none, 0, 0⟩, ⟨.outer oLL, none, 0, some e1A, -1, 0⟩, ⟨svA, some ekSU, 1, none, 0, gl1⟩⟩)
    (hM5 : _fm f5 ⟨⟨svA, some ekBL, -1, none, 0, 0⟩, ⟨.outer oML, none, 0, some eAB, -1, 0⟩, ⟨svB, some ekAR, 1, none, 0, 0⟩⟩)
    (hM6 : _fm f6 ⟨⟨svB, some ekSV, -1, none, 0, gl2⟩, ⟨.outer oRL, none, 0, some eB2, -1, 0⟩, ⟨sv2, some ekBR, 1, none, 0, 0⟩⟩)
    (hU1 : tc.usedF.find? f1 = some ()) (hU2 : tc.usedF.find? f2 = some ()) (hU3 : tc.usedF.find? f3 = some ()) (hU4 : tc.usedF.find? f4 = some ()) (hU5 : tc.usedF.find? f5 = some ()) (hU6 : tc.usedF.find? f6 = some ()) :
    ∃ del : ℝ, 0 ≤ del ∧ _df ctx.W fD + _df ctx.W fS1 + _df ctx.W fS2 + _df ctx.W fL + _df ctx.W fM + _df ctx.W fR + del + (gl1 : ℝ) * normSq D u oL + (gl2 : ℝ) * normSq D oR v ≤ fvOf vb tid tc f1 + fvOf vb tid tc f2 + fvOf vb tid tc f3 + fvOf vb tid tc f4 + fvOf vb tid tc f5 + fvOf vb tid tc f6 + ((([e12, e1A, eAB, eB2, eDg].map (_dt).ilamInt).sum : Int) : ℝ) / _denR * Real.pi := by
  have hLD := directedEdges_of_pair D hfL hdL; have hMD := directedEdges_of_pair D hfM hdM; have hRD := directedEdges_of_pair D hfR hdR
  have hF1 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fD hfD hdD f1 _ hM1 hU1 hpU hpV hpD (by rw [hlVD, cornerBaseLx_ek_pos_loc]) (by rw [show (dS, u) = (u, dS).swap from rfl, ctx.W.lx_antisymm, hlUD, cornerBaseLx_ek_neg_loc]) (by rw [hl12, cornerBaseLx_ie_pos_loc]) (by rw [hmVD, cornerBaseLe_ek_pos_loc]) (by rw [show (dS, u) = (u, dS).swap from rfl, ctx.W.le_antisymm, hmUD, cornerBaseLe_ek_neg_loc]) (by rw [hm12, cornerBaseLe_ie_pos_loc])
  have hF4 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fL hfL hdL f4 _ hM4 hU4 hpU hpOL hpA (by rw [show (oL, tA) = (tA, oL).swap from rfl, ctx.W.lx_antisymm, hlAOL, cornerBaseLx_ek_neg_loc]) (by rw [show (tA, u) = (u, tA).swap from rfl, ctx.W.lx_antisymm, hl1A, cornerBaseLx_ie_neg_loc]) (by rw [hlUOL, cornerBaseLx_ek_pos_loc]) (by rw [show (oL, tA) = (tA, oL).swap from rfl, ctx.W.le_antisymm, hmAOL, cornerBaseLe_ek_neg_loc]) (by rw [show (tA, u) = (u, tA).swap from rfl, ctx.W.le_antisymm, hm1A, cornerBaseLe_ie_neg_loc]) (by rw [hmUOL, cornerBaseLe_ek_pos_loc])
  have hF5 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fM hfM hdM f5 _ hM5 hU5 hpA hpOM hpB (by rw [show (oM, tB) = (tB, oM).swap from rfl, ctx.W.lx_antisymm, hlBOM, cornerBaseLx_ek_neg_loc]) (by rw [show (tB, tA) = (tA, tB).swap from rfl, ctx.W.lx_antisymm, hlAB, cornerBaseLx_ie_neg_loc]) (by rw [hlAOM, cornerBaseLx_ek_pos_loc]) (by rw [show (oM, tB) = (tB, oM).swap from rfl, ctx.W.le_antisymm, hmBOM, cornerBaseLe_ek_neg_loc]) (by rw [show (tB, tA) = (tA, tB).swap from rfl, ctx.W.le_antisymm, hmAB, cornerBaseLe_ie_neg_loc]) (by rw [hmAOM, cornerBaseLe_ek_pos_loc])
  have hF6 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fR hfR hdR f6 _ hM6 hU6 hpB hpOR hpV (by rw [show (oR, v) = (v, oR).swap from rfl, ctx.W.lx_antisymm, hlVOR, cornerBaseLx_ek_neg_loc]) (by rw [show (v, tB) = (tB, v).swap from rfl, ctx.W.lx_antisymm, hlB2, cornerBaseLx_ie_neg_loc]) (by rw [hlBOR, cornerBaseLx_ek_pos_loc]) (by rw [show (oR, v) = (v, oR).swap from rfl, ctx.W.le_antisymm, hmVOR, cornerBaseLe_ek_neg_loc]) (by rw [show (v, tB) = (tB, v).swap from rfl, ctx.W.le_antisymm, hmB2, cornerBaseLe_ie_neg_loc]) (by rw [hmBOR, cornerBaseLe_ek_pos_loc])
  cases diag with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hlDg hmDg hM2 hM3; obtain ⟨hS1V, hS2V, hS1D, hS2D⟩ := hfSF rfl
    have hC12 := _dcn D (k302_ilam_nn sb tc hIlam e12) hdD (by rw [hS1D]; simp) hfD (hS1V.trans (_p3 u v tB).1)
    have hCDg := _dcn D (k302_ilam_nn sb tc hIlam eDg) (by rw [hS1D]; simp) (by rw [hS2D]; simp) (hS1V.trans (_p3 u v tB).2.1) (hS2V.trans (_p3 u tA tB).2.2.2.1)
    have hC1A := _dcn D (k302_ilam_nn sb tc hIlam e1A) (by rw [hS2D]; simp) (by rw [hLD]; simp) hS2V (hfL.trans (_p3 u oL tA).2.2.2.1)
    have hCAB := _dcn D (k302_ilam_nn sb tc hIlam eAB) (by rw [hS2D]; simp) (by rw [hMD]; simp) (hS2V.trans (_p3 u tA tB).2.2.1) (hfM.trans (_p3 tA oM tB).2.2.2.1)
    have hCB2 := _dcn D (k302_ilam_nn sb tc hIlam eB2) (by rw [hS1D]; simp) (by rw [hRD]; simp) (hS1V.trans (_p3 u v tB).2.2.2.2) (hfR.trans (_p3 tB oR v).2.2.2.1)
    have hF2 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fS1 (hS1V.trans (_p3 u v tB).2.1) (by rw [hS1D]; simp) f2 _ hM2 hU2 hpU hpB hpV (by rw [hlB2, cornerBaseLx_ie_pos_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.lx_antisymm, hl12, cornerBaseLx_ie_neg_loc]) (by rw [hlDg, cornerBaseLx_ie_pos_loc]) (by rw [hmB2, cornerBaseLe_ie_pos_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.le_antisymm, hm12, cornerBaseLe_ie_neg_loc]) (by rw [hmDg, cornerBaseLe_ie_pos_loc])
    have hF3 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fS2 hS2V (by rw [hS2D]; simp) f3 _ hM3 hU3 hpU hpA hpB (by rw [hlAB, cornerBaseLx_ie_pos_loc]) (by rw [show (tB, u) = (u, tB).swap from rfl, ctx.W.lx_antisymm, hlDg, cornerBaseLx_ie_neg_loc]) (by rw [hl1A, cornerBaseLx_ie_pos_loc]) (by rw [hmAB, cornerBaseLe_ie_pos_loc]) (by rw [show (tB, u) = (u, tB).swap from rfl, ctx.W.le_antisymm, hmDg, cornerBaseLe_ie_neg_loc]) (by rw [hm1A, cornerBaseLe_ie_pos_loc])
    refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hC12 hCDg) hC1A) hCAB) hCB2, ?_⟩; dsimp only [cornerIlam] at hF1 hF2 hF3 hF4 hF5 hF6
    simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_add, add_div, add_mul] at hF1 hF2 hF3 hF4 hF5 hF6 ⊢; linarith
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlDg hmDg hM2 hM3; obtain ⟨hS1V, hS2V, hS1D, hS2D⟩ := hfST rfl
    have hC12 := _dcn D (k302_ilam_nn sb tc hIlam e12) hdD (by rw [hS1D]; simp) hfD (hS1V.trans (_p3 u v tA).1)
    have hCDg := _dcn D (k302_ilam_nn sb tc hIlam eDg) (by rw [hS1D]; simp) (by rw [hS2D]; simp) (hS1V.trans (_p3 u v tA).2.2.2.2) hS2V
    have hC1A := _dcn D (k302_ilam_nn sb tc hIlam e1A) (by rw [hS1D]; simp) (by rw [hLD]; simp) (hS1V.trans (_p3 u v tA).2.1) (hfL.trans (_p3 u oL tA).2.2.2.1)
    have hCAB := _dcn D (k302_ilam_nn sb tc hIlam eAB) (by rw [hS2D]; simp) (by rw [hMD]; simp) (hS2V.trans (_p3 v tA tB).2.2.1) (hfM.trans (_p3 tA oM tB).2.2.2.1)
    have hCB2 := _dcn D (k302_ilam_nn sb tc hIlam eB2) (by rw [hS2D]; simp) (by rw [hRD]; simp) (hS2V.trans (_p3 v tA tB).2.2.2.1) (hfR.trans (_p3 tB oR v).2.2.2.1)
    have hF2 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fS1 (hS1V.trans (_p3 u v tA).2.1) (by rw [hS1D]; simp) f2 _ hM2 hU2 hpU hpA hpV (by rw [hlDg, cornerBaseLx_ie_pos_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.lx_antisymm, hl12, cornerBaseLx_ie_neg_loc]) (by rw [hl1A, cornerBaseLx_ie_pos_loc]) (by rw [hmDg, cornerBaseLe_ie_pos_loc]) (by rw [show (v, u) = (u, v).swap from rfl, ctx.W.le_antisymm, hm12, cornerBaseLe_ie_neg_loc]) (by rw [hm1A, cornerBaseLe_ie_pos_loc])
    have hF3 := symFace_dual_le_of_match hT hSV htid htc hIlam ctx.W fS2 (hS2V.trans (_p3 v tA tB).2.2.1) (by rw [hS2D]; simp) f3 _ hM3 hU3 hpA hpB hpV (by rw [hlB2, cornerBaseLx_ie_pos_loc]) (by rw [show (v, tA) = (tA, v).swap from rfl, ctx.W.lx_antisymm, hlDg, cornerBaseLx_ie_neg_loc]) (by rw [hlAB, cornerBaseLx_ie_pos_loc]) (by rw [hmB2, cornerBaseLe_ie_pos_loc]) (by rw [show (v, tA) = (tA, v).swap from rfl, ctx.W.le_antisymm, hmDg, cornerBaseLe_ie_neg_loc]) (by rw [hmAB, cornerBaseLe_ie_pos_loc])
    refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hC12 hCDg) hC1A) hCAB) hCB2, ?_⟩; dsimp only [cornerIlam] at hF1 hF2 hF3 hF4 hF5 hF6
    simp only [zero_mul, sub_zero, Rat.cast_zero, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_add, add_div, add_mul] at hF1 hF2 hF3 hF4 hF5 hF6 ⊢; linarith

lemma k302_paidVerts_sum_eq
    (ctx : _mc)
    (hPaid0 : ∀ r : Fin S.a0, ((walkStepSpec _uc bi (_bkt) false S.a0 (_gn0) (_ch0) r).paidVerts.map (_dt).pInt).sum + (if r.val = 0 then (_dt).pInt (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags (_bkt)) ⟨if d2XyOn cert.hd.flags (_bkt) then 11 else 1, (_bkt).gX, false, 0, 0⟩) else 0) =
      ((stepRimEntries _uc (_bkt) false S.a0 (_gn0) (_ch0) e1 e0 r).map fun e => (_dt).pInt (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags (_bkt)) e.sig)).sum)
    (hPaid1 : ∀ r : Fin S.a1, ((walkStepSpec _uc bi (_bkt) true S.a1 (_gn1) (_ch1) r).paidVerts.map (_dt).pInt).sum + (if r.val = 0 then (_dt).pInt (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags (_bkt)) ⟨if d2XyOn cert.hd.flags (_bkt) then 12 else 1, (_bkt).gY, false, 0, 0⟩) else 0) =
      ((stepRimEntries _uc (_bkt) true S.a1 (_gn1) (_ch1) e0 e1 r).map fun e => (_dt).pInt (svOf (hasSecTag cert.hd.flags) (d2XyOn cert.hd.flags (_bkt)) e.sig)).sum) :
    let b := _bkt; let T := _dt
    (-2 : ℝ) * Real.pi * ctx.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, ctx.W.p v) =
      ((buildD2BasePiAngleNum _uc b T : ℝ) / _denR) * Real.pi -
      (∑ r : Fin S.a0, ((2 * ((walkStepSpec _uc bi b false S.a0 (_gn0) (_ch0) r).paidVerts.map T.pInt).sum : Int) : ℝ) / _denR * Real.pi) -
      (∑ r : Fin S.a1, ((2 * ((walkStepSpec _uc bi b true S.a1 (_gn1) (_ch1) r).paidVerts.map T.pInt).sum : Int) : ℝ) / _denR * Real.pi) := by
  intro b T; let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags b
  let svX := svOf secTag xyOn ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩; let svY := svOf secTag xyOn ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
  have hMS : ∀ (n : Nat) (f : Fin n → List D2RimEntry) (g : D2RimEntry → Int), (((List.finRange n).flatMap f).map g).sum = ∑ r : Fin n, ((f r).map g).sum := fun n => by
    induction n with | zero => intro _ _; simp | succ _ ih => intro f g; rw [List.finRange_succ, List.flatMap_cons, List.map_append, List.sum_append, List.flatMap_map, Fin.sum_univ_succ]; congr 1; exact ih (fun r => f r.succ) g
  have hL : ∀ (xs : List D2RimEntry) (n : Nat) (hn : xs.length = n) (F : D2RimEntry → Int), (∑ j : Fin n, F (xs[j.val]'(hn.symm ▸ j.isLt))) = (xs.map F).sum := fun xs => by
    induction xs with | nil => intro n hn _; subst hn; simp | cons _ r ih => intro n hn F; have : n = r.length + 1 := hn.symm; subst this; rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]; congr 1; exact ih r.length rfl F
  have h01 : ∀ {n : Nat} (hn : 0 < n) (c : Int), (∑ r : Fin n, if r.val = 0 then c else 0) = c := fun {n} hn c => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)), Finset.sum_eq_zero (fun r hr => by simp [show r.val ≠ 0 from fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)]), add_zero]; simp
  have hInt : (∑ j : Fin (_pat).size, T.pInt (svOf secTag xyOn ((_ae)[j.val]'(ctx.hLen.symm ▸ j.isLt)).sig)) =
      T.pInt svX + T.pInt svY + (∑ r : Fin S.a0, ((walkStepSpec _uc bi b false S.a0 (_gn0) (_ch0) r).paidVerts.map T.pInt).sum) +
      (∑ r : Fin S.a1, ((walkStepSpec _uc bi b true S.a1 (_gn1) (_ch1) r).paidVerts.map T.pInt).sum) := by
    rw [hL (_ae) _ ctx.hLen (fun e => T.pInt (svOf secTag xyOn e.sig))]
    unfold allEntOf; rw [List.map_append, List.sum_append, hMS, hMS,
      Finset.sum_congr rfl fun r _ => (hPaid0 r).symm, Finset.sum_congr rfl fun r _ => (hPaid1 r).symm,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h01 (by have := S.a0_ge_two; omega), h01 (by have := S.a1_ge_two; omega)]; ring
  have hAllR : (∑ j : Fin (_pat).size, (T.pInt (svOf secTag xyOn ((_ae)[j.val]'(ctx.hLen.symm ▸ j.isLt)).sig) : ℝ)) =
      (T.pInt svX : ℝ) + (T.pInt svY : ℝ) + (∑ r : Fin S.a0, (((walkStepSpec _uc bi b false S.a0 (_gn0) (_ch0) r).paidVerts.map T.pInt).sum : ℝ)) +
      (∑ r : Fin S.a1, (((walkStepSpec _uc bi b true S.a1 (_gn1) (_ch1) r).paidVerts.map T.pInt).sum : ℝ)) := by
    have hCast := congrArg (Int.cast (R := ℝ)) hInt
    simp only [Int.cast_add, Int.cast_sum] at hCast; exact hCast
  have hL2R : ∀ xs : List D2VertLabel, (((2 * (xs.map T.pInt).sum : Int) : ℝ) / _denR) * Real.pi =
      (2 * Real.pi / _denR) * (((xs.map T.pInt).sum : Int) : ℝ) := fun _ => by push_cast; ring
  rw [ctx.hWL, ctx.hWpIntSum]; dsimp only [b, T, secTag, xyOn, svX, svY] at hAllR ⊢
  rw [hAllR, Finset.sum_congr rfl fun r _ => hL2R _, Finset.sum_congr rfl fun r _ => hL2R _, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold buildD2BasePiAngleNum; simp only [hSV.unified_flags_eq, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_add]; ring

lemma list_forall2_split_append {α β : Type*} {R : α → β → Prop} {xs : List α} {y1 y2 : List β}
    (h : List.Forall₂ R xs (y1 ++ y2)) :
    ∃ x1 x2, xs = x1 ++ x2 ∧ List.Forall₂ R x1 y1 ∧ List.Forall₂ R x2 y2 := by
  induction y1 generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons y r ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨x1, x2, hx, h1, h2⟩ := ih hrest
      exact ⟨_ :: x1, x2, by simp [hx], .cons hxy h1, h2⟩

lemma k302_blk_zero_shifts0 (ctx : _mc) (r : Fin S.a0)
    (hPreX : _eff bridge.pX = (_bkt).gX) (hPreL0 : walkPrefixL S.a0 (_gn0) (_ch0) S.a0 = (_bkt).L0) :
    let P := _pat; let b := _bkt
    let iS := (extractStepRimData0 D hT S hCore hPockets hBnd r).iStart
    let dlt := blockEarDelta (extractStepGeo0 S hCore hPockets r).kind
    let gl1 : ℚ := if !false && (r.val == 0) && b.gX == 0 then gamSoZeroPortShiftQ _uc bi false else 0
    let gl2 : ℚ := if !false && (r.val + 1 == S.a0) && b.gY == 0 then gamSoZeroPortShiftQ _uc bi true else 0
    (gl1 : ℝ) * normSq D (S.core0 r.castSucc) (P.support iS) = (if r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ _uc bi false : ℝ) * normSq D bridge.pX (_own (ctx.bndNode 0)) else 0) ∧
    (gl2 : ℝ) * normSq D (P.support ((finRotate P.size)^[dlt] iS)) (S.core0 r.succ) = (if r.val + 1 = S.a0 ∧ b.gY = 0 then (gamSoZeroPortShiftQ _uc bi true : ℝ) * normSq D (_own (ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) := by
  intro P b iS dlt gl1 gl2
  have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd
  have hoff := rimCum_sector_offsets D hT hReg S hCore hPockets hBnd
  have ha0 := S.a0_ge_two
  constructor
  · by_cases h0 : r.val = 0 ∧ b.gX = 0
    · rcases h0 with ⟨hr0, hgX0⟩
      have hX : S.core0 r.castSucc = bridge.pX := by rw [show r.castSucc = 0 from Fin.ext hr0]; exact S.core0_start
      have h0p : 1 ≤ rimOff0 S hCore hPockets S.a0 := by
        unfold rimOff0; have h := Finset.single_le_sum (f := fun j : Fin S.a0 => if j.val < S.a0 then 1 + blockEarDelta (extractStepGeo0 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a0))
        simp only [show (0 : Nat) < S.a0 by omega, ↓reduceIte] at h; omega
      have hlt : 0 < P.size := by
        have htot : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 = P.size := hcyc.2.2.2.2.2.1
        have ha1 := S.a1_ge_two
        have h1p : 1 ≤ rimOff1 S hCore hPockets S.a1 := by
          unfold rimOff1; have h := Finset.single_le_sum (f := fun j : Fin S.a1 => if j.val < S.a1 then 1 + blockEarDelta (extractStepGeo1 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a1))
          simp only [show (0 : Nat) < S.a1 by omega, ↓reduceIte] at h; omega
        omega
      have hSup : P.support iS = _own (ctx.bndNode 0) := by
        dsimp only [iS]
        rw [← owner_supIdx P _, hcyc.2.2.1 r, hr0, rimOff0_zero]
        have hs0 := ctx.hSupCur 0 hlt; rw [hs0]
        have hc := hoff.2.1; dsimp only at hc; simp only [Nat.zero_add, hc, hPreX]; rw [hgX0]
      simp only [gl1, hr0, hgX0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hX, hSup]
    · have hgl : gl1 = 0 := by dsimp only [gl1]; by_cases hr0 : r.val = 0 <;> by_cases hgX0 : b.gX = 0 <;> simp [hr0, hgX0] ; exact absurd ⟨hr0, hgX0⟩ h0
      rw [hgl, ite_eq_right h0]; simp
  · by_cases h1 : r.val + 1 = S.a0 ∧ b.gY = 0
    · rcases h1 with ⟨hlast, hgY0⟩
      have hY : S.core0 r.succ = bridge.pY := by rw [show r.succ = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext hlast]; exact S.core0_end
      have hsucc : rimOff0 S hCore hPockets r.val + dlt + 1 = rimOff0 S hCore hPockets S.a0 := by
        have hstep := rimOff0_succ S hCore hPockets r
        have h2 : rimOff0 S hCore hPockets (r.val + 1) = rimOff0 S hCore hPockets S.a0 := congrArg (rimOff0 S hCore hPockets) hlast
        dsimp only [dlt] at *; omega
      have hlt : rimOff0 S hCore hPockets r.val + dlt < P.size := by
        have htot : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 = P.size := hcyc.2.2.2.2.2.1
        have ha1 := S.a1_ge_two
        have h1p : 1 ≤ rimOff1 S hCore hPockets S.a1 := by
          unfold rimOff1; have h := Finset.single_le_sum (f := fun j : Fin S.a1 => if j.val < S.a1 then 1 + blockEarDelta (extractStepGeo1 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a1))
          simp only [show (0 : Nat) < S.a1 by omega, ↓reduceIte] at h; omega
        omega
      have hSup : P.support ((finRotate P.size)^[dlt] iS) = _own (ctx.bndNode (b.gX + b.L0)) := by
        dsimp only [iS]
        rw [← owner_supIdx P _, hcyc.2.2.1 r, ← Function.iterate_add_apply, Nat.add_comm, ctx.hSupCur _ hlt, hsucc]
        have hc := hoff.2.2.2.1; dsimp only at hc; rw [hc, hPreX, hPreL0]
      simp only [gl2, hlast, hgY0, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, hY, hSup]
    · have hgl : gl2 = 0 := by dsimp only [gl2]; by_cases hlast : r.val + 1 = S.a0 <;> by_cases hgY0 : b.gY = 0 <;> simp [hlast, hgY0] ; exact absurd ⟨hlast, hgY0⟩ h1
      rw [hgl, ite_eq_right h1]; simp

noncomputable def secPhysAtomsK {sj : Bool}
    (sec : (K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 sj)) (r : Fin sec.a) : ℝ :=
  let P := _pat
  _df sec.ctx.W (sec.dss r) + (∑ f ∈ (sec.geo r).sssFaces, _df sec.ctx.W f) +
  (∑ d ∈ Finset.range (1 + blockEarDelta (sec.geo r).kind), _df sec.ctx.W (P.outsideFace ((finRotate P.size)^[d] (sec.rim r).iStart))) +
  (if 0 < r.val then ∑ kE ∈ _sh (sec.core r.castSucc), (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE) else 0) +
  (∑ w ∈ (sec.geo r).pocketSites, ∑ kE ∈ _sh w, (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE))

noncomputable def secGamShiftK {sj : Bool}
    (sec : (K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 sj)) (r : Fin sec.a) : ℝ :=
  let b := _bkt
  (if sj = false ∧ r.val = 0 ∧ b.gX = 0 then (gamSoZeroPortShiftQ _uc bi false : ℝ) * normSq D bridge.pX (_own (sec.ctx.bndNode 0)) else 0) +
  (if sj = false ∧ r.val + 1 = sec.a ∧ b.gY = 0 then (gamSoZeroPortShiftQ _uc bi true : ℝ) * normSq D (_own (sec.ctx.bndNode (b.gX + b.L0))) bridge.pY else 0) +
  ∑ u ∈ Finset.Ico (secStepLEndLoc sec.a sec.gNxt sec.ch r.val) (secStepLEndLoc sec.a sec.gNxt sec.ch (r.val + 1)), arcGamTermM0 D sec.ctx.bndNode _uc bi b sj u

lemma walkPrefixL_mono_loc (a : Nat) (gNxt : Fin a → Nat) (ch : Fin a → D2StepChoice) {k m : Nat} (h : k ≤ m) :
    walkPrefixL a gNxt ch k ≤ walkPrefixL a gNxt ch m :=
  Finset.sum_le_sum fun j _ => by by_cases hj : j.val < k; simp [hj, Nat.lt_of_lt_of_le hj h]; simp [hj]

lemma k302_step_ep {sj : Bool}
    (sec : (K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 sj)) (r : Fin sec.a) :
    let P := _pat; let b := _bkt; let T := _dt; let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags b
    let sjt := if secTag then (if sj then 1 else 0) else 0; let degD := (if sj then b.a1 else b.a0) + 2; let k0 := sec.baseOff + sec.stepOff r.val
    let sEnd : D2SiteSig := if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sCur := (_sr _uc b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).sig
    let sNxt : D2SiteSig := if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩
    let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt
    (∃ hk0 : k0 < P.size, (sec.rim r).iStart = (finRotate P.size)^[k0] (_r0s) ∧ (_ae)[k0]'(sec.ctx.hLen.symm ▸ hk0) = _sr _uc b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r) ∧
    sec.ctx.W.p (sec.core r.castSucc) = (T.pInt sv1 : ℝ) / _denR ∧ sec.ctx.W.p (sec.core r.succ) = (T.pInt sv2 : ℝ) / _denR ∧
    sec.ctx.W.lx (sec.core r.castSucc, sec.dSite) = (T.lxInt (.sd (if sCur.xb == 0 then .sd0 else .sdR) degD) : ℝ) / _denR ∧
    sec.ctx.W.le (sec.core r.castSucc, sec.dSite) = (T.leInt (.sd (if sCur.xb == 0 then .sd0 else .sdR) degD) : ℝ) / _denR ∧
    sec.ctx.W.lx (sec.core r.succ, sec.dSite) = (T.lxInt (.sd (if sNxt.xb == 0 then .sd0 else .sdL) degD) : ℝ) / _denR ∧
    sec.ctx.W.le (sec.core r.succ, sec.dSite) = (T.leInt (.sd (if sNxt.xb == 0 then .sd0 else .sdL) degD) : ℝ) / _denR ∧
    (∀ hjN : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size < P.size, ((_ae)[(k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size]'(sec.ctx.hLen.symm ▸ hjN)).sig = sNxt) ∧
    (0 < r.val → sCur.g ≤ walkPrefixL sec.a sec.gNxt sec.ch r.val) ∧
    (walkPrefixL sec.a sec.gNxt sec.ch r.val + (sec.ch r).tipFanSum ≤ if sj then b.L1 else b.L0) := by
  intro P b T secTag xyOn sjt degD k0 sEnd sCur sNxt sv1 sv2
  have hFl := hSV.unified_flags_eq; have ha := sec.haGe2
  have h0Len : 0 < (stepRimEntries _uc b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).length := by rw [stepRimEntries_length]; omega
  obtain ⟨hk0Raw, hget0Raw⟩ := sec.hGet r 0 h0Len; have hk0 : k0 < P.size := by simpa [k0] using hk0Raw
  have hget0 : (_ae)[k0]'(sec.ctx.hLen.symm ▸ hk0) = _sr _uc b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r := by
    rw [stepRimEntries_get0] at hget0Raw; simpa only [k0, Nat.add_zero] using hget0Raw
  have hR0 := sec.hRimStart r
  have hWpU : sec.ctx.W.p (sec.core r.castSucc) = (T.pInt sv1 : ℝ) / _denR := by
    have h := sec.ctx.hWpRim k0 hk0; rw [← hR0, (sec.rim r).vStart_eq] at h
    exact h.trans (congrArg (fun e : D2RimEntry => (T.pInt (svOf secTag xyOn e.sig) : ℝ) / _denR) hget0)
  have hkNE : k0 + 1 + blockEarDelta (sec.geo r).kind = sec.baseOff + sec.stepOff (r.val + 1) := by dsimp only [k0]; rw [sec.hStepOffSucc r]; omega
  have hNextSig : ∀ hjN : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size < P.size, ((_ae)[(k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size]'(sec.ctx.hLen.symm ▸ hjN)).sig = sNxt := by
    intro hjN
    by_cases hlast : r.val + 1 < sec.a
    · let rN : Fin sec.a := ⟨r.val + 1, hlast⟩; have hkNLt := sec.hStepOffLt rN
      have hmod : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size = sec.baseOff + sec.stepOff (r.val + 1) := by rw [hkNE, Nat.mod_eq_of_lt hkNLt]
      simp only [hmod]
      have hLN : 0 < (stepRimEntries _uc b sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext rN).length := by rw [stepRimEntries_length]; omega
      obtain ⟨_, hgetN⟩ := sec.hGet rN 0 hLN; rw [stepRimEntries_get0] at hgetN
      have hne : (r.val + 1 == sec.a) = false := beq_false_of_ne (by omega)
      have hrP : (⟨rN.val - 1, by omega⟩ : Fin sec.a) = r := Fin.ext (by simp [rN])
      simp only [Nat.add_zero] at hgetN
      have h := congrArg D2RimEntry.sig hgetN
      have hne' : rN.val ≠ 0 := by dsimp [rN]; omega
      rw [h]; dsimp only [sNxt]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
      unfold stepRimCoreEntry; simp [hne', hFl, hrP]; rfl
    · have heq : r.val + 1 = sec.a := by omega
      have hmod : (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size = (sec.baseOff + sec.stepOff sec.a) % P.size := by rw [hkNE, heq]
      simp only [hmod]; dsimp only [sNxt]; simp only [heq, beq_self_eq_true, ↓reduceIte]; exact sec.hEndSig (Nat.mod_lt _ (by omega))
  have hWpV : sec.ctx.W.p (sec.core r.succ) = (T.pInt sv2 : ℝ) / _denR := by
    let jN := (k0 + 1 + blockEarDelta (sec.geo r).kind) % P.size; have hjN : jN < P.size := Nat.mod_lt _ (by omega)
    have h := sec.ctx.hWpRim jN hjN
    have hv : P.vertex ((finRotate P.size)^[jN] (_r0s)) = sec.core r.succ := by
      by_cases hlast : r.val + 1 < sec.a
      · have hmod : jN = sec.baseOff + sec.stepOff (r.val + 1) := by dsimp only [jN]; rw [hkNE, Nat.mod_eq_of_lt (sec.hStepOffLt ⟨r.val + 1, hlast⟩)]
        rw [hmod, ← hkNE, show k0 + 1 + blockEarDelta (sec.geo r).kind = (1 + blockEarDelta (sec.geo r).kind) + k0 by omega, Function.iterate_add_apply, ← hR0]; exact (sec.rim r).vEnd_eq
      · have heq : r.val + 1 = sec.a := by omega
        rw [show jN = (sec.baseOff + sec.stepOff sec.a) % P.size by dsimp only [jN]; rw [hkNE, heq], show r.succ = ⟨sec.a, Nat.lt_succ_self sec.a⟩ from Fin.ext heq]; exact sec.hEndVert
    rw [hv] at h; exact h.trans (congrArg (fun s : D2SiteSig => (T.pInt (svOf secTag xyOn s) : ℝ) / _denR) (hNextSig hjN))
  have hSDU : sec.ctx.W.lx (sec.core r.castSucc, sec.dSite) = (T.lxInt (.sd (if sCur.xb == 0 then .sd0 else .sdR) degD) : ℝ) / _denR ∧
      sec.ctx.W.le (sec.core r.castSucc, sec.dSite) = (T.leInt (.sd (if sCur.xb == 0 then .sd0 else .sdR) degD) : ℝ) / _denR := by
    by_cases hr0 : r.val = 0
    · have hxb : (sCur.xb == 0) = false := by dsimp only [sCur]; unfold stepRimCoreEntry; simp only [hr0, ↓reduceDIte]; cases sj <;> cases hxy : d2XyOn (_uc).flags b <;> simp
      rw [show r.castSucc = 0 from Fin.ext hr0]; simp only [hxb, Bool.false_eq_true, ↓reduceIte]; exact sec.hWSDStart
    · have hxb : (sCur.xb == 0) = true := by dsimp only [sCur]; unfold stepRimCoreEntry; simp [hr0]
      simp only [hxb, ↓reduceIte]; exact sec.hWSDInt r.castSucc (by simp; omega) (by simp)
  have hSDV : sec.ctx.W.lx (sec.core r.succ, sec.dSite) = (T.lxInt (.sd (if sNxt.xb == 0 then .sd0 else .sdL) degD) : ℝ) / _denR ∧
      sec.ctx.W.le (sec.core r.succ, sec.dSite) = (T.leInt (.sd (if sNxt.xb == 0 then .sd0 else .sdL) degD) : ℝ) / _denR := by
    by_cases hlast : r.val + 1 = sec.a
    · have hxb : (sNxt.xb == 0) = false := by dsimp only [sNxt]; simp only [hlast, beq_self_eq_true, ↓reduceIte]; cases sj <;> cases hxy : xyOn <;> simp [sEnd, hxy]
      rw [show r.succ = ⟨sec.a, Nat.lt_succ_self sec.a⟩ from Fin.ext hlast]; simp only [hxb, Bool.false_eq_true, ↓reduceIte]; exact sec.hWSDEnd
    · have hxb : (sNxt.xb == 0) = true := by dsimp only [sNxt]; simp [beq_false_of_ne hlast]
      simp only [hxb, ↓reduceIte]; exact sec.hWSDInt r.succ (by simp) (by simp; omega)
  have hGe : 0 < r.val → sCur.g ≤ walkPrefixL sec.a sec.gNxt sec.ch r.val := fun hrPos => by
    have hgEq : sCur.g = sec.gNxt ⟨r.val - 1, by omega⟩ := by dsimp only [sCur]; unfold stepRimCoreEntry; simp [show ¬(r.val = 0) by omega]
    have hsucc := walkPrefixL_succ_loc sec.a sec.gNxt sec.ch ⟨r.val - 1, by omega⟩
    dsimp only at hsucc; rw [show r.val - 1 + 1 = r.val by omega] at hsucc; simp only [r.isLt, ↓reduceIte] at hsucc; omega
  have hLeL : walkPrefixL sec.a sec.gNxt sec.ch r.val + (sec.ch r).tipFanSum ≤ if sj then b.L1 else b.L0 := by
    have h1 := walkPrefixL_succ_loc sec.a sec.gNxt sec.ch r
    have h2 := walkPrefixL_mono_loc sec.a sec.gNxt sec.ch r.isLt
    calc walkPrefixL sec.a sec.gNxt sec.ch r.val + (sec.ch r).tipFanSum ≤ walkPrefixL sec.a sec.gNxt sec.ch (r.val + 1) := by rw [h1]; omega
      _ ≤ walkPrefixL sec.a sec.gNxt sec.ch sec.a := h2
      _ = if sj then b.L1 else b.L0 := sec.hWalkL
  exact ⟨⟨hk0, hR0, hget0⟩, hWpU, hWpV, hSDU.1, hSDU.2, hSDV.1, hSDV.2, hNextSig, hGe, hLeL⟩

noncomputable def k302_secData0 (ctx : _mc)
    (hpreX : _eff bridge.pX = (_bkt).gX) (_hpreY : _eff bridge.pY = (_bkt).gY)
    (hpre : S.a0 = (_bkt).a0 ∧ _gn0 ⟨S.a0 - 1, by have := S.a0_ge_two; omega⟩ = (_bkt).gY ∧
      (∀ r : Fin S.a0, r.val + 1 < S.a0 → _gn0 r ≤ cert.hd.gmc) ∧
      (∀ r : Fin S.a0, match _ch0 r with | .c2 => True | .c4 gT => cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt | .c6 _ gA gB => cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt) ∧
      walkPrefixL S.a0 _gn0 _ch0 S.a0 = (_bkt).L0 ∧ walkPrefixE S.a0 _ch0 S.a0 ≤ cert.hd.K - (_bkt).a0 - (_bkt).a1)
    (hXyL : d2XyOn (_uc).flags _bkt = true → 1 ≤ (_bkt).L0 ∧ 1 ≤ (_bkt).L1)
    (he0 : walkNode _uc bi _bkt false S.a0 _gn0 _ch0 S.a0 le_rfl = .endNode e0) :
    K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 false :=
  have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd
  have hoff := rimCum_sector_offsets D hT hReg S hCore hPockets hBnd
  have ha0 := S.a0_ge_two; have ha1 := S.a1_ge_two
  have h0P : 1 ≤ rimOff0 S hCore hPockets S.a0 := by
    unfold rimOff0; have h := Finset.single_le_sum (f := fun j : Fin S.a0 => if j.val < S.a0 then 1 + blockEarDelta (extractStepGeo0 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a0))
    simp only [show (0 : Nat) < S.a0 by omega, ↓reduceIte] at h; omega
  have h1P : 1 ≤ rimOff1 S hCore hPockets S.a1 := by
    unfold rimOff1; have h := Finset.single_le_sum (f := fun j : Fin S.a1 => if j.val < S.a1 then 1 + blockEarDelta (extractStepGeo1 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a1))
    simp only [show (0 : Nat) < S.a1 by omega, ↓reduceIte] at h; omega
  have htot0Lt : rimOff0 S hCore hPockets S.a0 < (_pat).size := by have h : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 = (_pat).size := hcyc.2.2.2.2.2.1; omega
  { ctx := ctx, a := S.a0, haGe2 := ha0, haEq := hpre.1, dSite := bridge.d0, hWpD := hpre.1 ▸ ctx.hWpD0,
    core := S.core0, dss := S.dss0,
    hCoreDeep := fun j => Finset.mem_filter.mpr ⟨S.core0_shell j, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 j).symm⟩,
    hCoreStart := S.core0_start, hCoreEnd := S.core0_end, hDssVal := S.dss0_val, hDssEdge := S.dss0_edge,
    geo := extractStepGeo0 S hCore hPockets, rim := extractStepRimData0 D hT S hCore hPockets hBnd,
    hPocketsSub := fun r z hz => by rw [← (stepGeo_partition_and_centralFaces hT hReg S hCore hPockets).2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩),
    gNxt := _gn0, ch := _ch0, hGNxtDef := fun _ => rfl, hChDef := fun _ => rfl, ePrev := e1, eNext := e0, heNext := he0,
    hGEnd := hpre.2.1, hGInt := hpre.2.2.1, hChValid := hpre.2.2.2.1, hWalkL := hpre.2.2.2.2.1, hWalkE := hpre.2.2.2.2.2,
    baseOff := 0, stepOff := rimOff0 S hCore hPockets, hStepOff0 := rimOff0_zero S hCore hPockets,
    hStepOffSucc := fun r => by rw [rimOff0_succ]; omega,
    hStepOffLt := fun r => by obtain ⟨hlt, _⟩ := ctx.hGet0 r 0 (by rw [stepRimEntries_length]; omega); simpa using hlt,
    hRimStart := fun r => by simpa using hcyc.2.2.1 r, hGet := fun r d hd => by simpa using ctx.hGet0 r d hd,
    hEndSig := fun _ => by
      simp only [Nat.zero_add, Nat.mod_eq_of_lt htot0Lt]; let r10 : Fin S.a1 := ⟨0, by omega⟩
      obtain ⟨_, hg1⟩ := ctx.hGet1 r10 0 (by rw [stepRimEntries_length]; omega); rw [stepRimEntries_get0] at hg1
      have h1 := hg1; simp only [r10, rimOff1_zero, Nat.add_zero] at h1
      rw [h1]; unfold stepRimCoreEntry; simp [hSV.unified_flags_eq],
    hEndVert := by rw [Nat.zero_add, Nat.mod_eq_of_lt htot0Lt, ← hcyc.2.2.2.1, hcyc.2.1, S.core0_end],
    hWSDStart := by rw [S.core0_start]; exact ctx.hWSD.1,
    hWSDEnd := by rw [S.core0_end]; exact ctx.hWSD.2.1,
    hWSDInt := fun j hj0 hjA => ctx.hWSD.2.2.1 _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hjA⟩, rfl⟩),
    hWIE := fun r u v lbl h => ctx.hWIE0 r u v lbl (by simpa only [hSV.unified_flags_eq, Bool.false_eq_true, ↓reduceIte, ite_self] using h),
    hCum := fun r => by have h := hoff.2.2.1 r; dsimp only at h ⊢; rw [hpreX] at h; simpa only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] using h,
    hGL := fun r => by simpa only [Bool.false_eq_true, ↓reduceIte, true_and] using k302_blk_zero_shifts0 ctx r hpreX hpre.2.2.2.2.1,
    hXyL := hXyL }

noncomputable def k302_secData1 (ctx : _mc)
    (hpreX : _eff bridge.pX = (_bkt).gX) (hpreY : _eff bridge.pY = (_bkt).gY) (hpreL0 : walkPrefixL S.a0 _gn0 _ch0 S.a0 = (_bkt).L0)
    (hpre : S.a1 = (_bkt).a1 ∧ _gn1 ⟨S.a1 - 1, by have := S.a1_ge_two; omega⟩ = (_bkt).gX ∧
      (∀ r : Fin S.a1, r.val + 1 < S.a1 → _gn1 r ≤ cert.hd.gmc) ∧
      (∀ r : Fin S.a1, match _ch1 r with | .c2 => True | .c4 gT => cert.hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ cert.hd.gmt | .c6 _ gA gB => cert.hd.ac6 = true ∧ gA ≤ cert.hd.gmt ∧ gB ≤ cert.hd.gmt) ∧
      walkPrefixL S.a1 _gn1 _ch1 S.a1 = (_bkt).L1 ∧ walkPrefixE S.a1 _ch1 S.a1 ≤ cert.hd.K - (_bkt).a0 - (_bkt).a1)
    (hXyL : d2XyOn (_uc).flags _bkt = true → 1 ≤ (_bkt).L0 ∧ 1 ≤ (_bkt).L1)
    (he1St : walkNode _uc bi _bkt true S.a1 _gn1 _ch1 S.a1 le_rfl = .endNode e1) :
    K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 true :=
  have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd
  have hoff := rimCum_sector_offsets D hT hReg S hCore hPockets hBnd
  have ha0 := S.a0_ge_two; have ha1 := S.a1_ge_two
  have hTotMod : (rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1) % (_pat).size = 0 := by rw [hcyc.2.2.2.2.2.1, Nat.mod_self]
  { ctx := ctx, a := S.a1, haGe2 := ha1, haEq := hpre.1, dSite := bridge.d1, hWpD := hpre.1 ▸ ctx.hWpD1,
    core := S.core1, dss := S.dss1,
    hCoreDeep := fun j => Finset.mem_filter.mpr ⟨S.core1_shell j, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 j).symm⟩,
    hCoreStart := S.core1_start, hCoreEnd := S.core1_end, hDssVal := S.dss1_val, hDssEdge := S.dss1_edge,
    geo := extractStepGeo1 S hCore hPockets, rim := extractStepRimData1 D hT S hCore hPockets hBnd,
    hPocketsSub := fun r z hz => by rw [← (stepGeo_partition_and_centralFaces hT hReg S hCore hPockets).2.2.2.1]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hz⟩),
    gNxt := _gn1, ch := _ch1, hGNxtDef := fun _ => rfl, hChDef := fun _ => rfl, ePrev := e0, eNext := e1, heNext := he1St,
    hGEnd := hpre.2.1, hGInt := hpre.2.2.1, hChValid := hpre.2.2.2.1, hWalkL := hpre.2.2.2.2.1, hWalkE := hpre.2.2.2.2.2,
    baseOff := rimOff0 S hCore hPockets S.a0, stepOff := rimOff1 S hCore hPockets, hStepOff0 := rimOff1_zero S hCore hPockets,
    hStepOffSucc := fun r => by rw [rimOff1_succ]; omega,
    hStepOffLt := fun r => by obtain ⟨hlt, _⟩ := ctx.hGet1 r 0 (by rw [stepRimEntries_length]; omega); simpa using hlt,
    hRimStart := hcyc.2.2.2.2.1, hGet := ctx.hGet1,
    hEndSig := fun _ => by
      simp only [hTotMod]; let r00 : Fin S.a0 := ⟨0, by omega⟩
      obtain ⟨_, hg0⟩ := ctx.hGet0 r00 0 (by rw [stepRimEntries_length]; omega); rw [stepRimEntries_get0] at hg0
      have h0P : 0 < (_pat).size := by
        have h : rimOff0 S hCore hPockets S.a0 + rimOff1 S hCore hPockets S.a1 = (_pat).size := hcyc.2.2.2.2.2.1
        have h0p : 1 ≤ rimOff0 S hCore hPockets S.a0 := by
          unfold rimOff0; have hf := Finset.single_le_sum (f := fun j : Fin S.a0 => if j.val < S.a0 then 1 + blockEarDelta (extractStepGeo0 S hCore hPockets j).kind else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin S.a0))
          simp only [show (0 : Nat) < S.a0 by omega, ↓reduceIte] at hf; omega
        rw [← h]; omega
      have h0 := hg0; simp only [r00, rimOff0_zero, Nat.add_zero] at h0
      rw [h0]; unfold stepRimCoreEntry; simp [hSV.unified_flags_eq],
    hEndVert := by rw [hTotMod, Function.iterate_zero_apply, hcyc.1, S.core1_end],
    hWSDStart := by rw [S.core1_start]; exact ctx.hWSD.2.2.2.1,
    hWSDEnd := by rw [S.core1_end]; exact ctx.hWSD.2.2.2.2.1,
    hWSDInt := fun j hj0 hjA => ctx.hWSD.2.2.2.2.2 _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hjA⟩, rfl⟩),
    hWIE := fun r u v lbl h => ctx.hWIE1 r u v lbl (by simpa only [hSV.unified_flags_eq, ↓reduceIte] using h),
    hCum := fun r => by have h := hoff.2.2.2.2.2 r; dsimp only at h ⊢; rw [hpreX, hpreY, hpreL0] at h; simpa only [↓reduceIte] using h,
    hGL := fun _ => by simp,
    hXyL := hXyL }

structure D2BlockSpecOutLoc where
  oBlkL : D2OuterLabel
  oRight : D2OutOpt
  fb : List D2SymFace
  bb : List D2SymBnd
  cb : List (D2SymFace × D2SymBnd × D2SymFace × D2SymBnd)
  ieb : List D2IeLabel

def d2BlockSpecLoc (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (sCur sNxt : D2SiteSig) (lCur : Nat) (glSo1 glSo2 : ℚ) (radBlk : Bool)
    (ch : D2StepChoice) : D2BlockSpecOutLoc :=
  let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let tieC6Ie := hasTieC6Ie cert.flags; let aj := if sj then b.a1 else b.a0; let tau : D2VertLabel := .deep (aj + 2); let sjt : Nat := if secTag then (if sj then 1 else 0) else 0; let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt; let ekSd1 : D2EdgeLabel := .sd (if sCur.xb == 0 then .sd0 else .sdR) (aj + 2)
  let ekSd2 : D2EdgeLabel := .sd (if sNxt.xb == 0 then .sd0 else .sdL) (aj + 2); let gLc : ℚ := gamSectorLShiftQ cert bi sj
  match ch with
  | .c2 =>
      let oR := oBetween secTag xyOn b sj sCur sNxt lCur; let eid := c2IeKey secTag xyOn sjt sv1 sv2
      ⟨oR, mkOutOpt sNxt.g sNxt.isTip, [⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eid, 1, 0⟩⟩, ⟨⟨sv1, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eid, -1, 0⟩, ⟨sv2, some (soKey sv1 oR .soR sCur.g), 1, none, 0, glSo1⟩⟩], [], [], [eid]⟩
  | .c4 gT =>
      let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩; let svT := svOf secTag xyOn sT; let oL := oBetween secTag xyOn b sj sCur sT lCur; let oR := oBetween secTag xyOn b sj sT sNxt (lCur + gT); let eR := c4IeKey secTag xyOn 0 sjt sv1 sv2 svT; let eL := c4IeKey secTag xyOn 1 sjt sv1 sv2 svT; let e2 := c4IeKey secTag xyOn 2 sjt sv1 sv2 svT
      let fanT := buildD2SooFan cert bi b sT oL oR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) gLc none radBlk
      ⟨oL, ⟨min gT 2, true⟩, [⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some eR, 1, 0⟩⟩, ⟨⟨sv1, none, 0, some e2, 1, 0⟩, ⟨svT, none, 0, some eR, -1, 0⟩, ⟨sv2, none, 0, some eL, 1, 0⟩⟩, ⟨⟨sv1, some (soKey svT oL .soL gT), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some eL, -1, 0⟩, ⟨svT, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩, ⟨⟨svT, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some e2, -1, 0⟩, ⟨sv2, some (soKey svT oR .soR gT), 1, none, 0, 0⟩⟩] ++ fanT.faces, fanT.bnds, fanT.cutOpts, [eR, eL, e2]⟩
  | .c6 diag gA gB =>
      let ptA : Nat := if secTag then 1 else 0; let ptB : Nat := if secTag then 2 else 0; let sA : D2SiteSig := ⟨0, gA, true, sjt, ptA⟩; let sB : D2SiteSig := ⟨0, gB, true, sjt, ptB⟩; let svA := svOf secTag xyOn sA; let svB := svOf secTag xyOn sB; let oL := oBetween secTag xyOn b sj sCur sA lCur; let oM := oBetween secTag xyOn b sj sA sB (lCur + gA); let oR := oBetween secTag xyOn b sj sB sNxt (lCur + gA + gB)
      let e12 := c6IeKey secTag xyOn tieC6Ie 0 sjt sv1 sv2 svA svB diag; let e1A := c6IeKey secTag xyOn tieC6Ie 1 sjt sv1 sv2 svA svB diag; let eAB := c6IeKey secTag xyOn tieC6Ie 2 sjt sv1 sv2 svA svB diag; let eB2 := c6IeKey secTag xyOn tieC6Ie 3 sjt sv1 sv2 svA svB diag; let eDg := c6IeKey secTag xyOn tieC6Ie 4 sjt sv1 sv2 svA svB diag
      let (fS1, fS2) : D2SymFace × D2SymFace := if !diag then (⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩, ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩) else (⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩, ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩)
      let fanA := buildD2SooFan cert bi b sA oL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) gLc none (radBlk && decide (1 ≤ gA))
      let fanB := buildD2SooFan cert bi b sB oM oR (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) gLc none (radBlk && gA == 0 && decide (1 ≤ gB))
      ⟨oL, mkOutOpt gA true, [⟨⟨sv1, some ekSd2, 1, none, 0, 0⟩, ⟨sv2, some ekSd1, -1, none, 0, 0⟩, ⟨tau, none, 0, some e12, 1, 0⟩⟩, fS1, fS2, ⟨⟨sv1, some (soKey svA oL .soL gA), -1, none, 0, 0⟩, ⟨.outer oL, none, 0, some e1A, -1, 0⟩, ⟨svA, some (soKey sv1 oL .soR sCur.g), 1, none, 0, glSo1⟩⟩, ⟨⟨svA, some (soKey svB oM .soL gB), -1, none, 0, 0⟩, ⟨.outer oM, none, 0, some eAB, -1, 0⟩, ⟨svB, some (soKey svA oM .soR gA), 1, none, 0, 0⟩⟩, ⟨⟨svB, some (soKey sv2 oR .soL sNxt.g), -1, none, 0, glSo2⟩, ⟨.outer oR, none, 0, some eB2, -1, 0⟩, ⟨sv2, some (soKey svB oR .soR gB), 1, none, 0, 0⟩⟩] ++ fanA.faces ++ fanB.faces, fanA.bnds ++ fanB.bnds, fanA.cutOpts ++ fanB.cutOpts, [e12, e1A, eAB, eB2, eDg]⟩

theorem buildD2StepSpec_root_eq_loc (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (gNxt : Nat) (ch : D2StepChoice) :
    let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let aj := if sj then b.a1 else b.a0; let Lj := if sj then b.L1 else b.L0; let gPort := if sj then b.gY else b.gX; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
    let sCur : D2SiteSig := if sj then ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩ else ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩
    let sEnd : D2SiteSig := if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if 0 + 1 == aj then sEnd else ⟨0, gNxt, false, sjt, 0⟩; let radBlk : Bool := (gPort == 0 && decide (1 ≤ Lj))
    let glSo1 : ℚ := if !sj && (0 == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0
    let glSo2 : ℚ := if !sj && (0 + 1 == aj) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0
    let blk := d2BlockSpecLoc cert bi b sj sCur sNxt 0 glSo1 glSo2 radBlk ch; let sp := buildD2StepSpec cert bi b sj .root gNxt ch
    sp.faces = blk.fb ∧ sp.bnds = blk.bb ∧ sp.cutOpts = blk.cb ∧ sp.ieKeys = blk.ieb := by
  cases sj <;> cases ch <;> simp [buildD2StepSpec, d2BlockSpecLoc]

theorem buildD2StepSpec_mid_eq_loc (cert : D2BundleCert) (bi : Nat) (b : D2Bucket) (sj : Bool) (st : D2StepState) (hPos : 0 < st.t) (gNxt : Nat) (ch : D2StepChoice) :
    let secTag := hasSecTag cert.flags; let xyOn := d2XyOn cert.flags b; let aj := if sj then b.a1 else b.a0; let Lj := if sj then b.L1 else b.L0; let gPort := if sj then b.gY else b.gX; let sjt : Nat := if secTag then (if sj then 1 else 0) else 0
    let sCur : D2SiteSig := ⟨0, st.gCur, false, sjt, 0⟩
    let sEnd : D2SiteSig := if sj then ⟨if xyOn then 11 else 1, b.gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, b.gY, false, 0, 0⟩
    let sNxt : D2SiteSig := if st.t + 1 == aj then sEnd else ⟨0, gNxt, false, sjt, 0⟩; let needRad : Bool := (st.lCur - st.gCur == 0 && gPort == 0 && decide (1 ≤ Lj))
    let radSCur : Bool := needRad && decide (0 < st.gCur); let radBlk : Bool := needRad && !decide (0 < st.gCur)
    let glSo1 : ℚ := if !sj && (st.t == 0) && b.gX == 0 then gamSoZeroPortShiftQ cert bi false else 0
    let glSo2 : ℚ := if !sj && (st.t + 1 == aj) && b.gY == 0 then gamSoZeroPortShiftQ cert bi true else 0
    let blk := d2BlockSpecLoc cert bi b sj sCur sNxt st.lCur glSo1 glSo2 radBlk ch
    let fanC := buildD2SooFan cert bi b sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ cert bi sj) none radSCur
    let sp := buildD2StepSpec cert bi b sj (.mid st) gNxt ch
    sp.faces = blk.fb ++ fanC.faces ∧ sp.bnds = blk.bb ++ fanC.bnds ∧ sp.cutOpts = blk.cb ++ fanC.cutOpts ∧ sp.ieKeys = blk.ieb := by
  have hNe0 : (st.t == 0) = false := beq_false_of_ne (by omega)
  cases sj <;> cases ch <;> simp [buildD2StepSpec, d2BlockSpecLoc, hPos, hNe0]

lemma cutIdxAligned_split {off : Nat} {f1 f2 b1 b2 : List Nat} {c1 c2 : List D2CutOption}
    (h : CutIdxAligned off (f1 ++ f2) (b1 ++ b2) (c1 ++ c2))
    (hfb : f1.length = off + b1.length) (hbc : c1.length = b1.length) :
    CutIdxAligned off f1 b1 c1 ∧ CutIdxAligned 0 f2 b2 c2 := by
  obtain ⟨h1, h2, hget⟩ := h
  simp only [List.length_append] at h1 h2
  refine ⟨⟨hbc, hfb, fun k hk => ?_⟩, ⟨by omega, by omega, fun k hk => ?_⟩⟩
  · have hgk := hget k (by simp; omega)
    exact ⟨by simpa only [List.getElem_append_left hk, List.getElem_append_left (show off + k < f1.length by omega)] using hgk.1,
           by simpa only [List.getElem_append_left hk, List.getElem_append_left (show k < b1.length by omega)] using hgk.2⟩
  · have hgk := hget (c1.length + k) (by simp; omega)
    have h1' : (c1 ++ c2)[c1.length + k]'(by simp; omega) = c2[k]'hk := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
    have h2' : (f1 ++ f2)[off + (c1.length + k)]'(by simp; omega) = f2[0 + k]'(by omega) := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    have h3' : (b1 ++ b2)[c1.length + k]'(by simp; omega) = b2[k]'(by omega) := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    exact ⟨by rw [← h1', ← h2']; exact hgk.1, by rw [← h1', ← h3']; exact hgk.2⟩

set_option maxHeartbeats 600000 in
theorem k302_step_dual_le_match {sj : Bool}
    (hAux : checkK302AuxGuardsTight cert = true) (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (sec : (K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 sj))
    (r : Fin sec.a) (tr : D2RawTrans)
    (hTM : TransMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam tr (walkStepSpec _uc bi _bkt sj sec.a sec.gNxt sec.ch r))
    (hCutAl : e1Flag = true → CutIdxAligned (bkFaceOff tr.bk) tr.fs.toList tr.bs.toList tr.cs.toList)
    (hFU : ∀ fi ∈ tr.fs.toList, tc.usedF.find? fi = some ()) (hBU : ∀ bId ∈ tr.bs.toList, tc.usedB.find? bId = some ())
    (hCU : ∀ c ∈ tr.cs.toList, tc.usedF.find? c.cutFaceIdx = some () ∧ tc.usedB.find? c.cutBndIdx = some ()) :
    let sp := walkStepSpec _uc bi _bkt sj sec.a sec.gNxt sec.ch r
    let geo := sec.geo r; let rim := sec.rim r
    let ang : ℝ := ((sp.ieKeys.map (_dt).ilamInt).sum : Int) / _denR * Real.pi
    ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, let cd := extractSingleEarCutData D hT hCore _pat (hT1 ▸ hBnd)
        (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ geo.pocketSites) →
      ∃ del : ℝ, 0 ≤ del ∧ secPhysAtomsK sec r + del + secGamShiftK sec r ≤ (tr.fs.toList.map (fvOf vb tid tc)).sum + (tr.bs.toList.map (bovOf vb tid tc)).sum + ang) ∧
    (∀ hT1 : e1Flag = true, let cd := extractSingleEarCutData D hT hCore _pat (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
      ∀ (cIdx : Nat) (hlt : cIdx < tr.cs.size), ((0 < r.val ∧ cd.sCut = sec.core r.castSucc ∧ cIdx = (sec.ch r).tipFanSum + aCut.val) ∨ (geo.kind = .c4 ∧ cd.sCut = rim.tipA ∧ cIdx = aCut.val) ∨ (∃ diag, geo.kind = .c6 diag ∧ cd.sCut = rim.tipA ∧ cIdx = aCut.val) ∨ (∃ diag, geo.kind = .c6 diag ∧ cd.sCut = rim.tipB ∧ cIdx = _eff rim.tipA + aCut.val)) →
        let c := tr.cs[cIdx]'hlt
        ∃ del : ℝ, 0 ≤ del ∧ secPhysAtomsK sec r + (_df sec.ctx.W cd.fBack + _dcb sec.ctx.W cd.kPrev 0 0) + del ≤
          (tr.fs.toList.map (fvOf vb tid tc)).sum - fvOf vb tid tc c.ordFaceIdx + fvOf vb tid tc c.cutFaceIdx +
          ((tr.bs.toList.map (bovOf vb tid tc)).sum - bovOf vb tid tc c.ordBndIdx + bcvOf vb tid tc c.cutBndIdx) + ang) := by
  intro sp geo rim ang
  have hFl := hSV.unified_flags_eq; have hep := k302_step_ep sec r; obtain ⟨hk0, hR0, hget0⟩ := hep.1
  have hcyc := d2_rim_cycle_partition D hT hReg S hCore hPockets hBnd
  have ha2 := sec.haGe2; have hPpos : 0 < (_pat).size := by omega
  have hw := walkNode_invariants_and_admissible _uc bi _bkt sj sec.a sec.gNxt sec.ch sec.haEq ha2 sec.hGEnd (fun r hr => hSV.unified_gmc_eq ▸ sec.hGInt r hr) (fun r => by have h := sec.hChValid r; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]; exact h) sec.hWalkL (by rw [hSV.unified_K_eq]; exact sec.hWalkE)
  have heNE : sec.eNext = hw.2.1.choose := D2DagNode.endNode.inj (sec.heNext.symm.trans hw.2.1.choose_spec.1)
  have hFirst : sec.eNext.firstOut = DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.stepFirstOut sec.a sec.gNxt sec.ch ⟨0, by omega⟩ := heNE ▸ hw.2.1.choose_spec.2.2.1
  let k0 := sec.baseOff + sec.stepOff r.val; let secTag := hasSecTag cert.hd.flags; let xyOn := d2XyOn cert.hd.flags _bkt
  let sjt := if secTag then (if sj then 1 else 0) else 0; let lCur := walkPrefixL sec.a sec.gNxt sec.ch r.val
  let sEnd : D2SiteSig := if sj then ⟨if xyOn then 11 else 1, (_bkt).gX, false, 0, 0⟩ else ⟨if xyOn then 12 else 1, (_bkt).gY, false, 0, 0⟩
  let sCur := (_sr _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).sig
  let sNxt : D2SiteSig := if r.val + 1 == sec.a then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩
  let sv1 := svOf secTag xyOn sCur; let sv2 := svOf secTag xyOn sNxt
  let gl1 : ℚ := if !sj && (r.val == 0) && (_bkt).gX == 0 then gamSoZeroPortShiftQ _uc bi false else 0
  let gl2 : ℚ := if !sj && (r.val + 1 == sec.a) && (_bkt).gY == 0 then gamSoZeroPortShiftQ _uc bi true else 0
  have hNeedRad : ∀ (radBlk : Bool) (hRB : radBlk = true ↔ ((if sj then (_bkt).gY else (_bkt).gX) = 0 ∧ 1 ≤ (if sj then (_bkt).L1 else (_bkt).L0) ∧ lCur = 0)),
      let blk := d2BlockSpecLoc _uc bi _bkt sj sCur sNxt lCur gl1 gl2 radBlk (sec.ch r)
      ∀ (fsB bsB : List Nat) (csB : List D2CutOption), _fanm fsB bsB csB ⟨blk.fb, blk.bb, blk.cb⟩ →
        (e1Flag = true → CutIdxAligned (bkFaceOff (sec.ch r).toBlockKind) fsB bsB csB) →
        (∀ fi ∈ fsB, tc.usedF.find? fi = some ()) → (∀ bId ∈ bsB, tc.usedB.find? bId = some ()) →
        (∀ c ∈ csB, tc.usedF.find? c.cutFaceIdx = some () ∧ tc.usedB.find? c.cutBndIdx = some ()) →
        let blkAt : ℝ := _df sec.ctx.W (sec.dss r) + (∑ f ∈ geo.sssFaces, _df sec.ctx.W f) +
          (∑ d ∈ Finset.range (1 + blockEarDelta geo.kind), _df sec.ctx.W ((_pat).outsideFace ((finRotate (_pat).size)^[d] rim.iStart))) +
          (∑ w ∈ geo.pocketSites, ∑ kE ∈ _sh w, (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE))
        let zSh : ℝ := (if sj = false ∧ r.val = 0 ∧ (_bkt).gX = 0 then (gamSoZeroPortShiftQ _uc bi false : ℝ) * normSq D bridge.pX (_own (sec.ctx.bndNode 0)) else 0) +
          (if sj = false ∧ r.val + 1 = sec.a ∧ (_bkt).gY = 0 then (gamSoZeroPortShiftQ _uc bi true : ℝ) * normSq D (_own (sec.ctx.bndNode ((_bkt).gX + (_bkt).L0))) bridge.pY else 0)
        ((e1Flag = false ∨ ∀ hT1 : e1Flag = true, (extractSingleEarCutData D hT hCore _pat (hT1 ▸ hBnd)).sCut ∉ geo.pocketSites) →
          ∃ del : ℝ, 0 ≤ del ∧ blkAt + del + zSh + (∑ u ∈ Finset.Ico lCur (lCur + (sec.ch r).tipFanSum), arcGamTermM0 D sec.ctx.bndNode _uc bi _bkt sj u) ≤
            (fsB.map (fvOf vb tid tc)).sum + (bsB.map (bovOf vb tid tc)).sum + (((blk.ieb.map (_dt).ilamInt).sum : Int) : ℝ) / _denR * Real.pi) ∧
        (∀ hT1 : e1Flag = true, let cd := extractSingleEarCutData D hT hCore _pat (hT1 ▸ hBnd); let aCut := physSingleEarCutPos D hT hCore (hT1 ▸ hBnd)
          ∀ (ci : Nat) (hci : ci < csB.length), ((geo.kind = .c4 ∧ cd.sCut = rim.tipA ∧ ci = aCut.val) ∨ (∃ diag, geo.kind = .c6 diag ∧ cd.sCut = rim.tipA ∧ ci = aCut.val) ∨ (∃ diag, geo.kind = .c6 diag ∧ cd.sCut = rim.tipB ∧ ci = _eff rim.tipA + aCut.val)) →
            let c := csB[ci]'hci
            ∃ del : ℝ, 0 ≤ del ∧ blkAt + (_df sec.ctx.W cd.fBack + _dcb sec.ctx.W cd.kPrev 0 0) + del ≤
              (fsB.map (fvOf vb tid tc)).sum - fvOf vb tid tc c.ordFaceIdx + fvOf vb tid tc c.cutFaceIdx + ((bsB.map (bovOf vb tid tc)).sum - bovOf vb tid tc c.ordBndIdx + bcvOf vb tid tc c.cutBndIdx) + (((blk.ieb.map (_dt).ilamInt).sum : Int) : ℝ) / _denR * Real.pi) := by
    intro radBlk hRB blk fsB bsB csB hBM hBCA hFUB hBUB hCUB blkAt zSh
    have hGL := sec.hGL r; have hDssV : (sec.dss r).val = {sec.core r.castSucc, sec.core r.succ, sec.dSite} := (sec.hDssVal r).trans (_p3 _ _ _).2.2.1
    have hoR0 := k302_blk_oR_eq_oBetween _uc _bkt sj (eP := sec.ePrev) (r := r) ha2 hFirst sec.hXyL; have hNextSig := hep.2.2.2.2.2.2.2.1 (Nat.mod_lt _ hPpos)
    have hDisjDP : Disjoint (deepShellSites D) (pureShellSites D) := S.shellSites_eq_union.2
    have hzG : e1Flag = true → (_uc).gamEntries.isEmpty = true := fun hT1 => by
      have hAuxS := hAux; unfold checkK302AuxGuardsTight at hAuxS; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hAuxS
      rw [hSV.unified_gam_eq]; exact hAuxS.1.1.resolve_left (by intro h0; rw [h0] at hE1; rw [hT1] at hE1; cases hE1)
    cases hk : geo.kind with
    | c2 =>
      have hchR : sec.ch r = .c2 := by rw [sec.hChDef]; unfold physStepChoice; rw [show (sec.geo r).kind = .c2 from hk]
      let oR := _oB secTag xyOn _bkt sj sCur sNxt lCur; let eid := c2IeKey secTag xyOn sjt sv1 sv2
      have hPair := k302_ctx_hWSO_right_pair sec.ctx k0 hk0
      have hkG : (sec.geo r).kind = .c2 := hk
      simp only [hkG, blockEarDelta, Nat.add_zero] at hNextSig
      have hRotV : (_pat).vertex (finRotate (_pat).size rim.iStart) = sec.core r.succ := by have hv := rim.vEnd_eq; simp only [hkG, blockEarDelta, Nat.add_zero, Function.iterate_one] at hv; exact hv
      have hRotV' : (_pat).vertex (finRotate (_pat).size ((finRotate (_pat).size)^[k0] (_r0s))) = sec.core r.succ := by rw [← hR0]; exact hRotV
      have hVS' : (_pat).vertex ((finRotate (_pat).size)^[k0] (_r0s)) = sec.core r.castSucc := by rw [← hR0]; exact rim.vStart_eq
      dsimp only at hPair; rw [hVS', hRotV', hget0] at hPair
      have hSig1 : ((_ae)[(k0 + 1) % (_pat).size]'(sec.ctx.hLen.symm ▸ Nat.mod_lt _ hPpos)).sig = sNxt := hNextSig
      rw [hSig1] at hPair
      have hoRE : (_ae[k0]'(sec.ctx.hLen.symm ▸ hk0)).oR = oR := by rw [hget0]; simpa [hchR, hFl, oR, sCur, sNxt, sEnd, lCur, sjt, secTag, xyOn] using hoR0
      rw [show (_sr _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).oR = oR by rwa [hget0] at hoRE] at hPair
      have hIE := sec.hWIE r (sec.core r.castSucc) (sec.core r.succ) eid (by unfold stepIeLabel; rw [hchR]; simp [hFl, eid, sv1, sv2, sCur, sNxt, sEnd, sjt, secTag, xyOn])
      have hFSso : ((_pat).outsideFace rim.iStart).val = {sec.core r.castSucc, (_pat).support rim.iStart, sec.core r.succ} := by rw [(_pat).outside_vertices rim.iStart, rim.vStart_eq, hRotV]; exact (_p3 _ _ _).2.1
      have hDSso : (sec.core r.castSucc, (_pat).support rim.iStart) ∈ directedEdges (positiveTriangle ((_pat).outsideFace rim.iStart)) := by rw [outsideFace_directedEdges _pat rim.iStart, rim.vStart_eq]; simp
      have hF2 := hBM.1; dsimp only [blk] at hF2; rw [hchR] at hF2; simp only [d2BlockSpecLoc, hFl] at hF2
      have hbsNil : bsB = [] := List.forall₂_nil_right_iff.mp (by simpa only [blk, hchR, d2BlockSpecLoc] using hBM.2.1)
      rcases fsB with _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩
      · cases hF2
      · cases hF2 with | cons _ h => cases h
      · cases hF2 with | cons hF1 h =>
        cases h with | cons hF2' hnil =>
        rw [← hR0] at hPair
        obtain ⟨del, hdel, hle⟩ := k302_c2_nf sec.ctx hDssV (sec.hDssEdge r) hFSso hDSso hep.2.1 hep.2.2.1 sec.hWpD hPair.1 hep.2.2.2.2.2.1 hep.2.2.2.2.2.2.1 hep.2.2.2.1 hep.2.2.2.2.1 hPair.2.1 hPair.2.2.1 hPair.2.2.2.1 hPair.2.2.2.2 hIE.1 hIE.2 f1 f2 hF1 hF2' (hFUB f1 (by simp)) (hFUB f2 (by simp))
        have hG1 := hGL.1; have hG2 := hGL.2; dsimp only [geo] at hk; rw [hk] at hG2; simp only [blockEarDelta, Function.iterate_zero_apply] at hG2
        refine ⟨fun _ => ⟨del, hdel, ?_⟩, fun _ _ _ hC => by rcases hC with ⟨h4, _⟩ | ⟨_, h6, _⟩ | ⟨_, h6, _⟩ <;> [cases h4; cases h6; cases h6]⟩
        dsimp only [blkAt, blk, zSh]; rw [hk, (geo.c2_spec hk).2.1, (geo.c2_spec hk).2.2, hbsNil]; rw [hchR]
        simp only [D2StepChoice.tipFanSum, Finset.Ico_self, Finset.sum_empty, blockEarDelta, Finset.range_one, Finset.sum_singleton, Function.iterate_zero_apply, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d2BlockSpecLoc, eid, hFl] at hle ⊢
        rw [hG1, hG2] at hle; linarith
      · cases hF2 with | cons _ h => cases h with | cons _ h' => cases h'
    | c4 =>
      let gT := _eff rim.tipA; have hchR : sec.ch r = .c4 gT := by rw [sec.hChDef]; unfold physStepChoice; rw [show (sec.geo r).kind = .c4 from hk]
      let sT : D2SiteSig := ⟨0, gT, true, sjt, 0⟩; let svT := svOf secTag xyOn sT
      let oL := _oB secTag xyOn _bkt sj sCur sT lCur; let oR := _oB secTag xyOn _bkt sj sT sNxt (lCur + gT)
      let eR := c4IeKey secTag xyOn 0 sjt sv1 sv2 svT; let eL := c4IeKey secTag xyOn 1 sjt sv1 sv2 svT; let e2 := c4IeKey secTag xyOn 2 sjt sv1 sv2 svT
      let fanT := _bso _uc bi _bkt sT oL oR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) (gamSectorLShiftQ _uc bi sj) none radBlk
      obtain ⟨hk1, hget1⟩ := sec.hGet r 1 (by rw [stepRimEntries_length, hchR]; simp [D2StepChoice.earDelta])
      have hEnt4 : stepRimEntries _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r = [_sr _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r, ⟨sT, oL, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gT pos true (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) sjt 0⟩] := by
        unfold stepRimEntries; rw [hchR]; simp only [hFl, List.cons.injEq, true_and, and_true]; congr 1 <;> (by_cases hr0 : r.val = 0 <;> simp [hr0, sT, oL, sCur, sNxt, sEnd, lCur, sjt, secTag, xyOn, hFl, sec.haEq, stepRimCoreEntry])
      have hg1' : _ae[k0 + 1]'(sec.ctx.hLen.symm ▸ hk1) = ⟨sT, oL, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gT pos true (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) sjt 0⟩ := by rw [hget1]; simp only [hEnt4]; rfl
      have hr4 := rim.c4_rim hk; have hg4 := geo.c4_spec hk
      have hv1 : (_pat).vertex ((finRotate (_pat).size)^[k0 + 1] _r0s) = rim.tipA := by rw [Function.iterate_succ_apply', ← hR0]; exact hr4.2.1
      have hv2 : (_pat).vertex (finRotate (_pat).size ((finRotate (_pat).size)^[k0 + 1] (_r0s))) = sec.core r.succ := by have hv := rim.vEnd_eq; rw [hk] at hv; rw [← Function.iterate_succ_apply' (finRotate (_pat).size), show (k0 + 1).succ = 2 + k0 by omega, Function.iterate_add_apply, ← hR0]; simpa [blockEarDelta] using hv
      have hWpT : sec.ctx.W.p rim.tipA = ((_dt).pInt svT : ℝ) / _denR := by have h := sec.ctx.hWpRim (k0 + 1) hk1; rw [hv1] at h; rw [hg1'] at h; exact h
      have hPairL := k302_ctx_hWSO_right_pair sec.ctx k0 hk0; have hPairR := k302_ctx_hWSO_right_pair sec.ctx (k0 + 1) hk1
      have hrot0 : finRotate (_pat).size rim.iStart = (finRotate (_pat).size)^[k0 + 1] _r0s := by rw [Function.iterate_succ_apply', ← hR0]
      have hgm : _ae[(k0 + 1) % (_pat).size]'(sec.ctx.hLen.symm ▸ Nat.mod_lt _ hPpos) = ⟨sT, oL, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gT pos true (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) sjt 0⟩ := by
        rw [← hg1']; congr 1; exact Nat.mod_eq_of_lt hk1
      have hoLE : (_sr _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).oR = oL := by simpa [hchR, hFl, oL, sT, sCur, lCur, sjt, secTag, xyOn] using hoR0
      dsimp only at hPairL hPairR
      have hNextSig' : ((_ae)[(k0 + 1 + 1) % (_pat).size]'(sec.ctx.hLen.symm ▸ Nat.mod_lt _ hPpos)).sig = sNxt := by
        have h := hNextSig; dsimp only [geo] at hk; rw [hk] at h; simpa only [blockEarDelta] using h
      rw [← hR0, rim.vStart_eq, hrot0, hv1, hget0, hoLE, hgm] at hPairL; rw [hv1, hv2, ← hrot0, hg1', hNextSig'] at hPairR
      have htP : rim.tipA ∈ pureShellSites D := by rw [hr4.1]; exact (Finset.mem_filter.mp hg4.1).1
      have hneUT : sec.core r.castSucc ≠ rim.tipA := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ sec.hCoreDeep r.castSucc) htP
      have hneVT : sec.core r.succ ≠ rim.tipA := fun h => Finset.disjoint_left.mp hDisjDP (h ▸ sec.hCoreDeep r.succ) htP
      have hIE_R := sec.hWIE r (sec.core r.castSucc) (sec.core r.succ) eR (by unfold stepIeLabel; rw [hchR]; simp [hFl, eR, sv1, sv2, svT, sT, sCur, sNxt, sEnd, sjt, secTag, xyOn])
      have hIE_L := sec.hWIE r (sec.core r.castSucc) rim.tipA eL (by unfold stepIeLabel; rw [hchR]; simp [hFl, hneVT.symm, eL, sv1, sv2, svT, sT, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rfl)
      have hIE_2 := sec.hWIE r rim.tipA (sec.core r.succ) e2 (by unfold stepIeLabel; rw [hchR]; simp [hFl, hneUT.symm, e2, sv1, sv2, svT, sT, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rfl)
      have hFSss : rim.fSss1.val = {sec.core r.castSucc, rim.tipA, sec.core r.succ} := by rw [hr4.2.2.1, geo.oppFace_val, ← hr4.1]; exact (_p3 _ _ _).2.1
      have hFOL : ((_pat).outsideFace rim.iStart).val = {sec.core r.castSucc, (_pat).support rim.iStart, rim.tipA} := by rw [(_pat).outside_vertices rim.iStart, rim.vStart_eq, hr4.2.1]; exact (_p3 _ _ _).2.1
      have hFOR : ((_pat).outsideFace (finRotate (_pat).size rim.iStart)).val = {rim.tipA, (_pat).support (finRotate (_pat).size rim.iStart), sec.core r.succ} := by
        rw [(_pat).outside_vertices _, hr4.2.1, show (_pat).vertex (finRotate (_pat).size (finRotate (_pat).size rim.iStart)) = sec.core r.succ by
          change (_pat).vertex ((finRotate (_pat).size)^[2] rim.iStart) = sec.core r.succ
          have h := rim.vEnd_eq; dsimp only [geo] at hk; rw [hk] at h; simpa only [blockEarDelta] using h]
        exact (_p3 _ _ _).2.1
      have hBMs := hBM; dsimp only [blk] at hBMs; simp only [hchR, d2BlockSpecLoc, hFl] at hBMs
      obtain ⟨fH, fsT, hfsEq, hFHM, hFTM⟩ := list_forall2_split_append hBMs.1
      rcases fH with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | _⟩⟩⟩⟩
      · cases hFHM
      · cases hFHM with | cons _ h => cases h
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
      · cases hFHM with | cons h1 h => cases h with | cons h2 h => cases h with | cons h3 h => cases h with | cons h4 hnil =>
        obtain ⟨del, hdel, hNF⟩ := k302_c4_nf sec.ctx hDssV (sec.hDssEdge r) hFSss (by rw [hr4.2.2.2]; simp) hFOL (by rw [outsideFace_directedEdges _pat rim.iStart, rim.vStart_eq]; simp) hFOR (by rw [outsideFace_directedEdges _pat (finRotate (_pat).size rim.iStart), hr4.2.1]; simp) hep.2.1 hep.2.2.1 hWpT sec.hWpD hPairL.1 hPairR.1 hep.2.2.2.2.2.1 hep.2.2.2.2.2.2.1 hep.2.2.2.1 hep.2.2.2.2.1 hPairL.2.1 hPairL.2.2.1 hPairL.2.2.2.1 hPairL.2.2.2.2 hPairR.2.1 hPairR.2.2.1 hPairR.2.2.2.1 hPairR.2.2.2.2 hIE_R.1 hIE_R.2 hIE_L.1 hIE_L.2 hIE_2.1 hIE_2.2 f1 f2 f3 f4 h1 h2 h3 h4 (hFUB f1 (by simp [hfsEq])) (hFUB f2 (by simp [hfsEq])) (hFUB f3 (by simp [hfsEq])) (hFUB f4 (by simp [hfsEq]))
        have hCutT : e1Flag = true → CutIdxAligned 0 fsT bsB csB := fun hT1 =>
          (cutIdxAligned_split (off := 4) (f1 := [f1, f2, f3, f4]) (f2 := fsT) (b1 := []) (b2 := bsB) (c1 := []) (c2 := csB)
            (by rw [← hfsEq]; simpa [hchR, D2StepChoice.toBlockKind, bkFaceOff] using hBCA hT1) (by simp) rfl).2
        have hSooT := k302_sooFan_dual_le_match hAux hE1 sec.ctx (k0 + 1) hk1 sT oL oR (max 1 (min sCur.g 2)) (max 1 (min sNxt.g 2)) (gamSectorLShiftQ _uc bi sj) none radBlk (fun hT1 => (gam_shifts_zero_of_empty_loc _uc bi _bkt (hzG hT1)).2.2.2.2.1 sj) fsT bsB csB ⟨hFTM, hBMs.2.1, hBMs.2.2⟩ hCutT (fun fi hf => hFUB fi (by simp [hfsEq, hf])) hBUB hCUB (by dsimp only; rw [hg1']; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
        have hBlkEq : blkAt = _df sec.ctx.W (sec.dss r) + _df sec.ctx.W rim.fSss1 + _df sec.ctx.W ((_pat).outsideFace rim.iStart) + _df sec.ctx.W ((_pat).outsideFace (finRotate (_pat).size rim.iStart)) + (∑ kE ∈ _sh rim.tipA, (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE)) := by
          dsimp only [blkAt]; rw [hg4.2.2, ← hr4.2.2.1, hg4.2.1, ← hr4.1, hk]; simp [blockEarDelta, Finset.sum_range_succ]; ring
        have hG1 := hGL.1; have hG2 := hGL.2; simp only [blockEarDelta] at hG2
        constructor
        · intro hOrd; have hT1 := hSooT.1 (by rcases hOrd with h | hN; exact Or.inl h; exact Or.inr fun hT => by rw [hv1]; intro hEq; exact hN hT (by rw [hg4.2.1, ← hr4.1, hEq]; simp))
          rw [hv1, (sec.hCum r).1] at hT1
          rw [fanGamShiftM0_sector_eq_Ico D sec.ctx.bndNode _uc bi _bkt sj rim.tipA lCur gT radBlk (by have := hep.2.2.2.2.2.2.2.2.2; simpa [hchR, D2StepChoice.tipFanSum, lCur] using this) (fun _ => hRB)] at hT1
          refine ⟨del, hdel, ?_⟩
          rw [hBlkEq, hfsEq]
          dsimp only [zSh]; rw [← hG1, ← hG2, show (sec.geo r).kind = .c4 from hk]
          simp only [hchR, D2StepChoice.tipFanSum, Function.iterate_one, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, blk, d2BlockSpecLoc, gl1, gl2, eR, eL, e2, hFl, sjt, secTag, xyOn, sv1, sv2, svT, sT] at hNF hT1 ⊢
          linarith
        · intro hT1 cd aCut ci hci hCase; have hsC : cd.sCut = rim.tipA ∧ ci = aCut.val := by rcases hCase with ⟨_, h1, h2⟩ | ⟨_, h6, _⟩ | ⟨_, h6, _⟩ <;> [exact ⟨h1, h2⟩; cases h6; cases h6]
          obtain ⟨hc, hTCut⟩ := hSooT.2 hT1 (by rw [hv1, hsC.1]); rw [hv1] at hTCut
          have hz := gam_shifts_zero_of_empty_loc _uc bi _bkt (hzG hT1)
          have hg1Z : (gl1 : ℝ) = 0 := by dsimp [gl1]; split_ifs <;> simp [hz.2.2.2.1]
          have hg2Z : (gl2 : ℝ) = 0 := by dsimp [gl2]; split_ifs <;> simp [hz.2.2.2.1]
          have hFE : (fsB.map (fvOf vb tid tc)).sum - fvOf vb tid tc (csB[ci]'hci).ordFaceIdx = (([f1, f2, f3, f4]).map (fvOf vb tid tc)).sum + ((fsT.map (fvOf vb tid tc)).sum - fvOf vb tid tc (csB[ci]'hci).ordFaceIdx) := by rw [hfsEq, List.map_append, List.sum_append]; ring
          refine ⟨del, hdel, ?_⟩
          rw [hBlkEq, hFE]
          simp only [hsC.2, hchR, blk, d2BlockSpecLoc, eR, eL, e2, hFl, sjt, secTag, xyOn, sv1, sv2, svT, sT] at hTCut hNF ⊢
          rw [hg1Z, hg2Z] at hNF
          simp only [zero_mul, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hNF ⊢
          linarith
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
    | c6 diag =>
      let gA := _eff rim.tipA; let gB := _eff rim.tipB; have hchR : sec.ch r = .c6 diag gA gB := by rw [sec.hChDef]; unfold physStepChoice; rw [show (sec.geo r).kind = .c6 diag from hk]
      let ptA := if secTag then 1 else 0; let ptB := if secTag then 2 else 0
      let sA : D2SiteSig := ⟨0, gA, true, sjt, ptA⟩; let sB : D2SiteSig := ⟨0, gB, true, sjt, ptB⟩
      let svA := svOf secTag xyOn sA; let svB := svOf secTag xyOn sB
      let oL := _oB secTag xyOn _bkt sj sCur sA lCur; let oM := _oB secTag xyOn _bkt sj sA sB (lCur + gA); let oR := _oB secTag xyOn _bkt sj sB sNxt (lCur + gA + gB)
      let tie := hasTieC6Ie cert.hd.flags
      let e12 := c6IeKey secTag xyOn tie 0 sjt sv1 sv2 svA svB diag; let e1A := c6IeKey secTag xyOn tie 1 sjt sv1 sv2 svA svB diag; let eAB := c6IeKey secTag xyOn tie 2 sjt sv1 sv2 svA svB diag; let eB2 := c6IeKey secTag xyOn tie 3 sjt sv1 sv2 svA svB diag; let eDg := c6IeKey secTag xyOn tie 4 sjt sv1 sv2 svA svB diag
      let radA := radBlk && decide (1 ≤ gA); let radB := radBlk && gA == 0 && decide (1 ≤ gB)
      obtain ⟨hk1, hget1⟩ := sec.hGet r 1 (by rw [stepRimEntries_length, hchR]; simp [D2StepChoice.earDelta]); obtain ⟨hk2, hget2⟩ := sec.hGet r 2 (by rw [stepRimEntries_length, hchR]; simp [D2StepChoice.earDelta])
      have hEnt6 : stepRimEntries _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r = [_sr _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r, ⟨sA, oL, oM, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gA pos true (max 1 (min sCur.g 2)) (max 1 (min gB 2)) sjt ptA⟩, ⟨sB, oM, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gB pos true (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) sjt ptB⟩] := by
        unfold stepRimEntries; rw [hchR]; simp only [hFl, List.cons.injEq, true_and, and_true]; refine ⟨by congr 1 <;> (by_cases hr0 : r.val = 0 <;> simp [hr0, sA, ptA, oL, sCur, lCur, sjt, secTag, xyOn, hFl, stepRimCoreEntry]), by congr 1⟩
      have hg1' : _ae[k0 + 1]'(sec.ctx.hLen.symm ▸ hk1) = ⟨sA, oL, oM, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gA pos true (max 1 (min sCur.g 2)) (max 1 (min gB 2)) sjt ptA⟩ := by rw [hget1]; simp only [hEnt6]; rfl
      have hg2' : _ae[k0 + 2]'(sec.ctx.hLen.symm ▸ hk2) = ⟨sB, oM, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gB pos true (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) sjt ptB⟩ := by rw [hget2]; simp only [hEnt6]; rfl
      have hr6 := rim.c6_rim diag hk
      have hv1 : (_pat).vertex ((finRotate (_pat).size)^[k0 + 1] _r0s) = rim.tipA := by rw [Function.iterate_succ_apply', ← hR0]; exact hr6.2.2.2.2.1
      have hv2 : (_pat).vertex ((finRotate (_pat).size)^[k0 + 2] _r0s) = rim.tipB := by rw [show k0 + 2 = 2 + k0 by omega, Function.iterate_add_apply, ← hR0]; exact hr6.2.2.2.2.2.1
      have hv3 : (_pat).vertex (finRotate (_pat).size ((finRotate (_pat).size)^[k0 + 2] _r0s)) = sec.core r.succ := by have hv := rim.vEnd_eq; rw [hk] at hv; rw [← Function.iterate_succ_apply' (finRotate (_pat).size), show (k0 + 2).succ = 3 + k0 by omega, Function.iterate_add_apply, ← hR0]; simpa [blockEarDelta] using hv
      have hWpA : sec.ctx.W.p rim.tipA = ((_dt).pInt svA : ℝ) / _denR := by have h := sec.ctx.hWpRim (k0 + 1) hk1; rw [hv1] at h; rw [hg1'] at h; exact h
      have hWpB : sec.ctx.W.p rim.tipB = ((_dt).pInt svB : ℝ) / _denR := by have h := sec.ctx.hWpRim (k0 + 2) hk2; rw [hv2] at h; rw [hg2'] at h; exact h
      have hPairL := k302_ctx_hWSO_right_pair sec.ctx k0 hk0; have hPairM := k302_ctx_hWSO_right_pair sec.ctx (k0 + 1) hk1; have hPairR := k302_ctx_hWSO_right_pair sec.ctx (k0 + 2) hk2
      have hoLE : (_sr _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).oR = oL := by simpa [hchR, hFl, oL, sA, ptA, sCur, lCur, sjt, secTag, xyOn] using hoR0
      have hgm1 : _ae[(k0 + 1) % (_pat).size]'(sec.ctx.hLen.symm ▸ Nat.mod_lt _ hPpos) = ⟨sA, oL, oM, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gA pos true (max 1 (min sCur.g 2)) (max 1 (min gB 2)) sjt ptA⟩ := by rw [← hg1']; congr 1; exact Nat.mod_eq_of_lt hk1
      have hgm2 : _ae[(k0 + 2) % (_pat).size]'(sec.ctx.hLen.symm ▸ Nat.mod_lt _ hPpos) = ⟨sB, oM, oR, fun pos => o3Label secTag (hasKeepO3Gb cert.hd.flags) gB pos true (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) sjt ptB⟩ := by rw [← hg2']; congr 1; exact Nat.mod_eq_of_lt hk2
      dsimp only at hPairL hPairM hPairR
      have hNextSig' : ((_ae)[(k0 + 2 + 1) % (_pat).size]'(sec.ctx.hLen.symm ▸ Nat.mod_lt _ hPpos)).sig = sNxt := by
        have h := hNextSig; dsimp only [geo] at hk; rw [hk] at h; simpa only [blockEarDelta, show k0 + 1 + 2 = k0 + 2 + 1 by omega] using h
      have hrot1 : finRotate (_pat).size rim.iStart = (finRotate (_pat).size)^[k0 + 1] _r0s := by rw [Function.iterate_succ_apply', ← hR0]
      have hrot2 : finRotate (_pat).size ((finRotate (_pat).size)^[k0 + 1] _r0s) = (finRotate (_pat).size)^[k0 + 2] _r0s := (Function.iterate_succ_apply' _ _ _).symm
      rw [← hR0, rim.vStart_eq, hrot1, hv1, hget0, hoLE, hgm1] at hPairL
      rw [hv1, hrot2, hv2, hg1', hgm2, ← hrot1] at hPairM
      rw [hv2, hv3, show (finRotate (_pat).size)^[k0 + 2] _r0s = (finRotate (_pat).size)^[2] rim.iStart by rw [show k0 + 2 = 2 + k0 by omega, Function.iterate_add_apply, ← hR0], hg2', hNextSig'] at hPairR
      have hneAB : rim.tipA ≠ rim.tipB := hr6.2.2.1
      have hSubP : {rim.tipA, rim.tipB} ⊆ pureShellSites D := by rw [← hr6.2.2.2.1]; exact sec.hPocketsSub r
      have hneU : rim.tipA ≠ sec.core r.castSucc ∧ rim.tipB ≠ sec.core r.castSucc := ⟨fun h => Finset.disjoint_left.mp hDisjDP (h ▸ sec.hCoreDeep r.castSucc) (hSubP (by simp)), fun h => Finset.disjoint_left.mp hDisjDP (h ▸ sec.hCoreDeep r.castSucc) (hSubP (by simp))⟩
      have hneV : rim.tipA ≠ sec.core r.succ ∧ rim.tipB ≠ sec.core r.succ := ⟨fun h => Finset.disjoint_left.mp hDisjDP (h ▸ sec.hCoreDeep r.succ) (hSubP (by simp)), fun h => Finset.disjoint_left.mp hDisjDP (h ▸ sec.hCoreDeep r.succ) (hSubP (by simp))⟩
      have hIE12 := sec.hWIE r (sec.core r.castSucc) (sec.core r.succ) e12 (by unfold stepIeLabel; rw [hchR]; dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]; dsimp only [e12, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rw [hFl])
      have hIE1A := sec.hWIE r (sec.core r.castSucc) rim.tipA e1A (by unfold stepIeLabel; rw [hchR]; dsimp only; rw [ite_eq_right (fun h => hneV.1 h.2), ite_eq_left ⟨rfl, rfl⟩]; dsimp only [e1A, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rw [hFl])
      have hIEAB := sec.hWIE r rim.tipA rim.tipB eAB (by unfold stepIeLabel; rw [hchR]; dsimp only; rw [ite_eq_right (fun h => hneU.1 h.1), ite_eq_right (fun h => hneU.1 h.1), ite_eq_left ⟨rfl, rfl⟩]; dsimp only [eAB, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rw [hFl])
      have hIEB2 := sec.hWIE r rim.tipB (sec.core r.succ) eB2 (by unfold stepIeLabel; rw [hchR]; dsimp only; rw [ite_eq_right (fun h => hneU.2 h.1), ite_eq_right (fun h => hneU.2 h.1), ite_eq_right (fun h => hneAB.symm h.1), ite_eq_left ⟨rfl, rfl⟩]; dsimp only [eB2, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rw [hFl])
      have hIEDg := sec.hWIE r (if !diag then sec.core r.castSucc else rim.tipA) (if !diag then rim.tipB else sec.core r.succ) eDg (by unfold stepIeLabel; rw [hchR]; dsimp only; cases diag with
        | false => simp only [Bool.not_false, ↓reduceIte]; rw [ite_eq_right (fun h => hneV.2 h.2), ite_eq_right (fun h => hneAB.symm h.2), ite_eq_right (fun h => hneU.1 h.1.symm), ite_eq_right (fun h => hneU.2 h.1.symm), ite_eq_left ⟨trivial, rfl⟩]; dsimp only [eDg, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rw [hFl]
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (fun h => hneU.1 h.1), ite_eq_right (fun h => hneU.1 h.1), ite_eq_right (fun h => hneV.2 h.2.symm), ite_eq_right (fun h => hneAB h.1), ite_eq_left ⟨rfl, trivial⟩]; dsimp only [eDg, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sCur, sNxt, sEnd, sjt, secTag, xyOn]; rw [hFl])
      have hBMs := hBM; dsimp only [blk] at hBMs; simp only [hchR, d2BlockSpecLoc, hFl] at hBMs
      obtain ⟨fsAB, fsB', hfs1, hFABM, hFBM⟩ := list_forall2_split_append hBMs.1
      obtain ⟨fH, fsA', hfs2, hFHM, hFAM⟩ := list_forall2_split_append hFABM
      obtain ⟨bsA', bsB', hbsEq, hBAM, hBBM⟩ := list_forall2_split_append hBMs.2.1
      obtain ⟨csA', csB', hcsEq, hCAM, hCBM⟩ := list_forall2_split_append hBMs.2.2
      rcases fH with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | _⟩⟩⟩⟩⟩⟩
      · cases hFHM
      · cases hFHM with | cons _ h => cases h
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
      · cases hFHM with | cons h1 h => cases h with | cons h2 h => cases h with | cons h3 h => cases h with | cons h4 h => cases h with | cons h5 h => cases h with | cons h6 hnil =>
        have hD1 : (if !diag then sec.ctx.W.lx (sec.core r.castSucc, rim.tipB) else sec.ctx.W.lx (rim.tipA, sec.core r.succ)) = ((_dt).ilxInt eDg : ℝ) / _denR := by
          cases hd : diag <;> (simp only [hd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIEDg ⊢; exact hIEDg.1)
        have hD2 : (if !diag then sec.ctx.W.le (sec.core r.castSucc, rim.tipB) else sec.ctx.W.le (rim.tipA, sec.core r.succ)) = ((_dt).ileInt eDg : ℝ) / _denR := by
          cases hd : diag <;> (simp only [hd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIEDg ⊢; exact hIEDg.2)
        have h2' : _fm f2 (if !diag then ⟨⟨sv1, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some eDg, 1, 0⟩⟩ else ⟨⟨sv1, none, 0, some eDg, 1, 0⟩, ⟨svA, none, 0, some e12, -1, 0⟩, ⟨sv2, none, 0, some e1A, 1, 0⟩⟩) := by
          cases hd : diag <;> (simp only [hd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eB2, e12, eDg, e1A, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sjt, secTag, xyOn] at h2 ⊢; exact h2)
        have h3' : _fm f3 (if !diag then ⟨⟨sv1, none, 0, some eAB, 1, 0⟩, ⟨svA, none, 0, some eDg, -1, 0⟩, ⟨svB, none, 0, some e1A, 1, 0⟩⟩ else ⟨⟨svA, none, 0, some eB2, 1, 0⟩, ⟨svB, none, 0, some eDg, -1, 0⟩, ⟨sv2, none, 0, some eAB, 1, 0⟩⟩) := by
          cases hd : diag <;> (simp only [hd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eB2, eDg, e1A, eAB, tie, sv1, sv2, svA, svB, sA, sB, ptA, ptB, sjt, secTag, xyOn] at h3 ⊢; exact h3)
        obtain ⟨del, hdel, hNF⟩ := k302_c6_nf sec.ctx diag (oL := (_pat).support rim.iStart) (oM := (_pat).support (finRotate (_pat).size rim.iStart)) (oR := (_pat).support ((finRotate (_pat).size)^[2] rim.iStart)) (e12 := e12) (e1A := e1A) (eAB := eAB) (eB2 := eB2) (eDg := eDg) hDssV (sec.hDssEdge r) hr6.2.2.2.2.2.2.2.2.1 hr6.2.2.2.2.2.2.2.2.2
          (by rw [(_pat).outside_vertices rim.iStart, rim.vStart_eq, hr6.2.2.2.2.1]; exact (_p3 _ _ _).2.1) (by rw [outsideFace_directedEdges _pat rim.iStart, rim.vStart_eq]; simp)
          (by rw [(_pat).outside_vertices _, hr6.2.2.2.2.1, show (_pat).vertex (finRotate (_pat).size (finRotate (_pat).size rim.iStart)) = rim.tipB by change (_pat).vertex ((finRotate (_pat).size)^[2] rim.iStart) = rim.tipB; exact hr6.2.2.2.2.2.1]; exact (_p3 _ _ _).2.1) (by rw [outsideFace_directedEdges _pat _, hr6.2.2.2.2.1]; simp)
          (by rw [(_pat).outside_vertices _, hr6.2.2.2.2.2.1, show (_pat).vertex (finRotate (_pat).size ((finRotate (_pat).size)^[2] rim.iStart)) = sec.core r.succ by rw [← Function.iterate_succ_apply' (finRotate (_pat).size)]; have hv := rim.vEnd_eq; dsimp only [geo] at hk; rw [hk] at hv; simpa only [blockEarDelta] using hv]; exact (_p3 _ _ _).2.1) (by rw [outsideFace_directedEdges _pat _, hr6.2.2.2.2.2.1]; simp)
          hep.2.1 hep.2.2.1 hWpA hWpB sec.hWpD hPairL.1 hPairM.1 hPairR.1 hep.2.2.2.2.2.1 hep.2.2.2.2.2.2.1 hep.2.2.2.1 hep.2.2.2.2.1 hPairL.2.1 hPairL.2.2.1 hPairL.2.2.2.1 hPairL.2.2.2.2 hPairM.2.1 hPairM.2.2.1 hPairM.2.2.2.1 hPairM.2.2.2.2 hPairR.2.1 hPairR.2.2.1 hPairR.2.2.2.1 hPairR.2.2.2.2 hIE12.1 hIE12.2 hIE1A.1 hIE1A.2 hIEAB.1 hIEAB.2 hIEB2.1 hIEB2.2 hD1 hD2 f1 f2 f3 f4 f5 f6 h1 h2' h3' h4 h5 h6 (hFUB f1 (by simp [hfs1, hfs2])) (hFUB f2 (by simp [hfs1, hfs2])) (hFUB f3 (by simp [hfs1, hfs2])) (hFUB f4 (by simp [hfs1, hfs2])) (hFUB f5 (by simp [hfs1, hfs2])) (hFUB f6 (by simp [hfs1, hfs2]))
        have hCutAB : e1Flag = true → CutIdxAligned 0 fsA' bsA' csA' ∧ CutIdxAligned 0 fsB' bsB' csB' := fun hT1 => by
          have h1 := hBCA hT1; simp only [hchR, D2StepChoice.toBlockKind, bkFaceOff, hfs1, hfs2, hbsEq, hcsEq] at h1
          have hspA := buildD2SooFan_spec _uc bi _bkt sA oL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) (gamSectorLShiftQ _uc bi sj) none radA
          have hE1C : (_uc).e1Flag = true := (hSV.unified_e1_eq.trans hE1).trans hT1
          have hs1 := cutIdxAligned_split (off := 6) (f1 := [f1,f2,f3,f4,f5,f6] ++ fsA') (f2 := fsB') (b1 := bsA') (b2 := bsB') (c1 := csA') (c2 := csB') h1
            (by have hfa := (list_forall2_getElem hFAM).1; have hba := (list_forall2_getElem hBAM).1; rw [hspA.1] at hfa; rw [hspA.2.1] at hba; change fsA'.length = gA at hfa; change bsA'.length = gA at hba; simp only [List.length_append, List.length_cons, List.length_nil, hfa, hba])
            (by have hca := (list_forall2_getElem hCAM).1; have hba := (list_forall2_getElem hBAM).1; rw [(hspA.2.2 hE1C).1] at hca; rw [hspA.2.1] at hba; change csA'.length = gA at hca; change bsA'.length = gA at hba; omega)
          exact ⟨(cutIdxAligned_split (off := 6) (f1 := [f1,f2,f3,f4,f5,f6]) (f2 := fsA') (b1 := []) (b2 := bsA') (c1 := []) (c2 := csA') (show CutIdxAligned 6 ([f1,f2,f3,f4,f5,f6] ++ fsA') ([] ++ bsA') ([] ++ csA') by simpa using hs1.1) (by simp) rfl).2, hs1.2⟩
        have hSooA := k302_sooFan_dual_le_match hAux hE1 sec.ctx (k0 + 1) hk1 sA oL oM (max 1 (min sCur.g 2)) (max 1 (min gB 2)) (gamSectorLShiftQ _uc bi sj) none radA (fun hT1 => (gam_shifts_zero_of_empty_loc _uc bi _bkt (hzG hT1)).2.2.2.2.1 sj) fsA' bsA' csA' ⟨hFAM, hBAM, hCAM⟩ (fun hT1 => (hCutAB hT1).1) (fun fi hf => hFUB fi (by simp [hfs1, hfs2, hf])) (fun bi' hb => hBUB bi' (by simp [hbsEq, hb])) (fun c hc => hCUB c (by simp [hcsEq, hc])) (by dsimp only; rw [hg1']; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
        have hSooB := k302_sooFan_dual_le_match hAux hE1 sec.ctx (k0 + 2) hk2 sB oM oR (max 1 (min gA 2)) (max 1 (min sNxt.g 2)) (gamSectorLShiftQ _uc bi sj) none radB (fun hT1 => (gam_shifts_zero_of_empty_loc _uc bi _bkt (hzG hT1)).2.2.2.2.1 sj) fsB' bsB' csB' ⟨hFBM, hBBM, hCBM⟩ (fun hT1 => (hCutAB hT1).2) (fun fi hf => hFUB fi (by simp [hfs1, hf])) (fun bi' hb => hBUB bi' (by simp [hbsEq, hb])) (fun c hc => hCUB c (by simp [hcsEq, hc])) (by dsimp only; rw [hg2']; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
        have hCumA := (sec.hCum r).1; have hCumB : (∑ j ∈ Finset.range (k0 + 2), _eff ((_pat).vertex ((finRotate (_pat).size)^[j] _r0s))) = (if sj then (_bkt).gX + (_bkt).L0 + (_bkt).gY else (_bkt).gX) + (lCur + gA) := by rw [show k0 + 2 = (k0 + 1) + 1 by omega, Finset.sum_range_succ, hCumA, hv1, Nat.add_assoc]
        have hBlkEq : blkAt = _df sec.ctx.W (sec.dss r) + _df sec.ctx.W rim.fSss1 + _df sec.ctx.W rim.fSss2 + _df sec.ctx.W ((_pat).outsideFace rim.iStart) + _df sec.ctx.W ((_pat).outsideFace (finRotate (_pat).size rim.iStart)) + _df sec.ctx.W ((_pat).outsideFace ((finRotate (_pat).size)^[2] rim.iStart)) + (∑ kE ∈ _sh rim.tipA, (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE)) + (∑ kE ∈ _sh rim.tipB, (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE)) := by
          dsimp only [blkAt]; rw [hr6.2.2.2.2.2.2.2.1, Finset.sum_pair hr6.2.2.2.2.2.2.1, hr6.2.2.2.1, Finset.sum_pair hneAB, hk]; simp [blockEarDelta, Finset.sum_range_succ]; ring
        have hG1 := hGL.1; have hG2 := hGL.2; simp only [blockEarDelta] at hG2
        have hBoundAB : lCur + (gA + gB) ≤ if sj then (_bkt).L1 else (_bkt).L0 := by have := hep.2.2.2.2.2.2.2.2.2; simpa [hchR, D2StepChoice.tipFanSum, lCur] using this
        constructor
        · intro hOrd
          have hA1 := hSooA.1 (hOrd.imp_right fun hN hT => by rw [hv1]; intro hEq; exact hN hT (by rw [hr6.2.2.2.1, hEq]; simp))
          have hB1 := hSooB.1 (hOrd.imp_right fun hN hT => by rw [hv2]; intro hEq; exact hN hT (by rw [hr6.2.2.2.1, hEq]; simp))
          rw [hv1, hCumA] at hA1; rw [hv2, hCumB] at hB1
          rw [fanGamShiftM0_sector_eq_Ico D sec.ctx.bndNode _uc bi _bkt sj rim.tipA lCur gA radA (by omega) (fun hg => by simp only [radA, Bool.and_eq_true, decide_eq_true_eq, hRB]; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩)] at hA1
          rw [fanGamShiftM0_sector_eq_Ico D sec.ctx.bndNode _uc bi _bkt sj rim.tipB (lCur + gA) gB radB (by omega) (fun hg => by simp only [radB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hRB]; exact ⟨fun ⟨⟨h, hz⟩, _⟩ => ⟨h.1, h.2.1, by rw [h.2.2, hz]⟩, fun ⟨a, b, c⟩ => ⟨⟨⟨a, b, (Nat.add_eq_zero_iff.mp c).1⟩, (Nat.add_eq_zero_iff.mp c).2⟩, by omega⟩⟩)] at hB1
          have hCons := Finset.sum_Ico_consecutive (arcGamTermM0 D sec.ctx.bndNode _uc bi _bkt sj) (Nat.le_add_right lCur gA) (by omega : lCur + gA ≤ lCur + (gA + gB))
          rw [Nat.add_assoc] at hB1; refine ⟨del, hdel, ?_⟩
          rw [hBlkEq, hfs1, hfs2, hbsEq]
          dsimp only [zSh]; rw [← hG1, ← hG2, show (sec.geo r).kind = .c6 diag from hk]
          simp only [hchR, D2StepChoice.tipFanSum, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, blk, d2BlockSpecLoc, gl1, gl2, e12, e1A, eAB, eB2, eDg, hFl, sjt, secTag, xyOn, sv1, sv2, svA, svB, sA, sB, ptA, ptB, tie] at hNF hA1 hB1 ⊢
          linarith
        · intro hT1 cd aCut ci hci hCase; have hz := gam_shifts_zero_of_empty_loc _uc bi _bkt (hzG hT1)
          have hg1Z : (gl1 : ℝ) = 0 := by dsimp [gl1]; split_ifs <;> simp [hz.2.2.2.1]
          have hg2Z : (gl2 : ℝ) = 0 := by dsimp [gl2]; split_ifs <;> simp [hz.2.2.2.1]
          have hE1C : (_uc).e1Flag = true := (hSV.unified_e1_eq.trans hE1).trans hT1
          have hALen : csA'.length = gA := (list_forall2_getElem hCAM).1.trans (((buildD2SooFan_spec _uc bi _bkt sA oL oM _ _ _ _ _).2.2 hE1C).1)
          rcases hCase with ⟨h4, _⟩ | ⟨_, _, hsA, hciE⟩ | ⟨_, _, hsB, hciE⟩
          · cases h4
          · obtain ⟨hcA, hAC⟩ := hSooA.2 hT1 (by rw [hv1, hsA]); have hBO := hSooB.1 (Or.inr fun _ => by rw [hv2, hsA]; exact hneAB.symm)
            rw [hv1] at hAC; rw [hv2] at hBO
            have hzB := fanGamShiftM0_zero_of_empty D sec.ctx.bndNode _uc bi _bkt rim.tipB (∑ j ∈ Finset.range (k0 + 2), _eff ((_pat).vertex ((finRotate (_pat).size)^[j] _r0s))) (_eff rim.tipB) (gamSectorLShiftQ _uc bi sj) none radB (hzG hT1) (hz.2.2.2.2.1 sj)
            unfold fanGamShiftM0 at hBO; rw [hzB, add_zero] at hBO
            have hgc : csB[ci]'hci = csA'[aCut.val]'hcA := by simp only [hcsEq, hciE]; exact List.getElem_append_left hcA
            refine ⟨del, hdel, ?_⟩; rw [hBlkEq, hgc, hfs1, hfs2, hbsEq]
            simp only [hchR, blk, d2BlockSpecLoc, e12, e1A, eAB, eB2, eDg, hFl, sjt, secTag, xyOn, sv1, sv2, svA, svB, sA, sB, ptA, ptB, tie, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hNF ⊢
            rw [hg1Z, hg2Z] at hNF; simp only [zero_mul, add_zero] at hNF ⊢; linarith
          · obtain ⟨hcB, hBC⟩ := hSooB.2 hT1 (by rw [hv2, hsB]); have hAO := hSooA.1 (Or.inr fun _ => by rw [hv1, hsB]; exact hneAB)
            rw [hv2] at hBC; rw [hv1] at hAO
            have hzA := fanGamShiftM0_zero_of_empty D sec.ctx.bndNode _uc bi _bkt rim.tipA (∑ j ∈ Finset.range (k0 + 1), _eff ((_pat).vertex ((finRotate (_pat).size)^[j] _r0s))) (_eff rim.tipA) (gamSectorLShiftQ _uc bi sj) none radA (hzG hT1) (hz.2.2.2.2.1 sj)
            unfold fanGamShiftM0 at hAO; rw [hzA, add_zero] at hAO
            have hgc : csB[ci]'hci = csB'[aCut.val]'hcB := by simp only [hcsEq, hciE]; rw [List.getElem_append_right (by omega)]; congr 1; omega
            refine ⟨del, hdel, ?_⟩; rw [hBlkEq, hgc, hfs1, hfs2, hbsEq]
            simp only [hchR, blk, d2BlockSpecLoc, e12, e1A, eAB, eB2, eDg, hFl, sjt, secTag, xyOn, sv1, sv2, svA, svB, sA, sB, ptA, ptB, tie, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hNF ⊢
            rw [hg1Z, hg2Z] at hNF; simp only [zero_mul, add_zero] at hNF ⊢; linarith
      · cases hFHM with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  have hzG' : e1Flag = true → (_uc).gamEntries.isEmpty = true := fun hT1 => by
    have hAuxS := hAux; unfold checkK302AuxGuardsTight at hAuxS; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hAuxS
    rw [hSV.unified_gam_eq]; exact hAuxS.1.1.resolve_left (by intro h0; rw [h0] at hE1; rw [hT1] at hE1; cases hE1)
  by_cases hr0 : r.val = 0
  · have hsrc : walkNode _uc bi _bkt sj sec.a sec.gNxt sec.ch r.val (Nat.le_of_lt r.isLt) = .root := by rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]; rfl
    have hspEq : sp = buildD2StepSpec _uc bi _bkt sj .root (sec.gNxt r) (sec.ch r) := by dsimp [sp]; unfold walkStepSpec; rw [hsrc]
    have hspBk : sp.blockKind = (sec.ch r).toBlockKind := by dsimp only [sp]; unfold walkStepSpec; rw [hsrc]; cases sec.ch r <;> rfl
    have hRt := buildD2StepSpec_root_eq_loc _uc bi _bkt sj (sec.gNxt r) (sec.ch r)
    have hBR := hNeedRad ((if sj then (_bkt).gY else (_bkt).gX) == 0 && decide (1 ≤ if sj then (_bkt).L1 else (_bkt).L0)) (by simp [lCur, hr0, (show walkPrefixL sec.a sec.gNxt sec.ch 0 = 0 by simp [walkPrefixL])]) tr.fs.toList tr.bs.toList tr.cs.toList
      ⟨by have h := hTM.2.1; dsimp only [sp] at hspEq; rw [hspEq, hRt.1] at h; simpa only [hFl, sec.haEq, hr0, (show walkPrefixL sec.a sec.gNxt sec.ch 0 = 0 by simp [walkPrefixL]), sCur, stepRimCoreEntry, sNxt, sEnd, sjt, secTag, xyOn, gl1, gl2, lCur, ↓reduceDIte, ↓reduceIte] using h,
       by have h := hTM.2.2.1; dsimp only [sp] at hspEq; rw [hspEq, hRt.2.1] at h; simpa only [hFl, sec.haEq, hr0, (show walkPrefixL sec.a sec.gNxt sec.ch 0 = 0 by simp [walkPrefixL]), sCur, stepRimCoreEntry, sNxt, sEnd, sjt, secTag, xyOn, gl1, gl2, lCur, ↓reduceDIte, ↓reduceIte] using h,
       by have h := hTM.2.2.2.1; dsimp only [sp] at hspEq; rw [hspEq, hRt.2.2.1] at h; simpa only [hFl, sec.haEq, hr0, (show walkPrefixL sec.a sec.gNxt sec.ch 0 = 0 by simp [walkPrefixL]), sCur, stepRimCoreEntry, sNxt, sEnd, sjt, secTag, xyOn, gl1, gl2, lCur, ↓reduceDIte, ↓reduceIte] using h⟩
      (fun hT1 => by have h := hCutAl hT1; rw [hTM.1, hspBk] at h; exact h) hFU hBU hCU
    have hIcoEq : Finset.Ico (secStepLEndLoc sec.a sec.gNxt sec.ch r.val) (secStepLEndLoc sec.a sec.gNxt sec.ch (r.val + 1)) = Finset.Ico lCur (lCur + (sec.ch r).tipFanSum) := by rw [secStepLEndLoc_succ]; congr 1; unfold secStepLEndLoc; simp [hr0, lCur, (show walkPrefixL sec.a sec.gNxt sec.ch 0 = 0 by simp [walkPrefixL])]
    have hpa : secPhysAtomsK sec r = _df sec.ctx.W (sec.dss r) + (∑ f ∈ geo.sssFaces, _df sec.ctx.W f) + (∑ d ∈ Finset.range (1 + blockEarDelta geo.kind), _df sec.ctx.W ((_pat).outsideFace ((finRotate (_pat).size)^[d] rim.iStart))) + (∑ w ∈ geo.pocketSites, ∑ kE ∈ _sh w, (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE)) := by unfold secPhysAtomsK; simp only [hr0, lt_self_iff_false, ↓reduceIte, add_zero]; rfl
    have hieE : sp.ieKeys = (d2BlockSpecLoc _uc bi _bkt sj sCur sNxt lCur gl1 gl2 ((if sj then (_bkt).gY else (_bkt).gX) == 0 && decide (1 ≤ if sj then (_bkt).L1 else (_bkt).L0)) (sec.ch r)).ieb := by
      rw [hspEq, hRt.2.2.2]
      have hSC : (if sj then (⟨if xyOn then 12 else 1, (_bkt).gY, false, 0, 0⟩ : D2SiteSig) else ⟨if xyOn then 11 else 1, (_bkt).gX, false, 0, 0⟩) = sCur := by
        dsimp only [sCur]; unfold stepRimCoreEntry; simp only [hr0, ↓reduceDIte, hFl, xyOn]
      have hLC : (0 : Nat) = lCur := by dsimp only [lCur]; rw [hr0]; simp [walkPrefixL]
      have hSN : (if (0 + 1 == if sj then (_bkt).a1 else (_bkt).a0) = true then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩) = sNxt := by
        dsimp only [sNxt]; simp only [hr0, sec.haEq]
      have hG1' : (if (!sj && (0 == 0) && (_bkt).gX == 0) = true then gamSoZeroPortShiftQ _uc bi false else 0) = gl1 := by
        dsimp only [gl1]; simp only [hr0]
      have hG2' : (if (!sj && (0 + 1 == if sj then (_bkt).a1 else (_bkt).a0) && (_bkt).gY == 0) = true then gamSoZeroPortShiftQ _uc bi true else 0) = gl2 := by
        dsimp only [gl2]; simp only [hr0, sec.haEq]
      rw [show hasSecTag (_uc).flags = secTag from by dsimp [secTag]; rw [hFl],
          show d2XyOn (_uc).flags (_bkt) = xyOn from by dsimp [xyOn]; rw [hFl]]
      dsimp only [sEnd, sjt] at hSN ⊢
      cases hch : sec.ch r <;> simp only [d2BlockSpecLoc, hFl, secTag, xyOn, hSC, hSN, hG1', hG2', ← hLC]
    refine ⟨fun hOrd => by obtain ⟨del, hd, hl⟩ := hBR.1 (hOrd.imp_right fun hN hT => (hN hT).2); refine ⟨del, hd, ?_⟩; unfold secGamShiftK; rw [hpa, hIcoEq]; dsimp [ang]; rw [hieE]; linarith,
      fun hT1 ci hci hC => by obtain ⟨del, hd, hl⟩ := hBR.2 hT1 ci hci (by rcases hC with ⟨hp, _⟩ | h4 | h6a | h6b <;> [omega; exact Or.inl h4; exact Or.inr (Or.inl h6a); exact Or.inr (Or.inr h6b)]); refine ⟨del, hd, ?_⟩; rw [hpa]; dsimp [ang]; rw [hieE]; simp only [Array.getElem_toList] at hl; linarith⟩
  · have hrPos : 0 < r.val := Nat.pos_of_ne_zero hr0
    obtain ⟨st, hst, hstT, hstL, hstG, hstO, hstPG⟩ := walkNode_prevO_eq _uc bi _bkt sj sec.a sec.gNxt sec.ch sec.haEq ha2 sec.hGEnd (fun r hr => hSV.unified_gmc_eq ▸ sec.hGInt r hr) (fun r => by have h := sec.hChValid r; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]; exact h) sec.hWalkL (by rw [hSV.unified_K_eq]; exact sec.hWalkE) r.val hrPos r.isLt
    have hstPos : 0 < st.t := by omega
    have hspEq : sp = buildD2StepSpec _uc bi _bkt sj (.mid st) (sec.gNxt r) (sec.ch r) := by dsimp [sp]; unfold walkStepSpec; rw [hst]
    have hspBk : sp.blockKind = (sec.ch r).toBlockKind := by dsimp only [sp]; unfold walkStepSpec; rw [hst]; cases sec.ch r <;> rfl
    have hMid := buildD2StepSpec_mid_eq_loc _uc bi _bkt sj st hstPos (sec.gNxt r) (sec.ch r)
    let needRad : Bool := (st.lCur - st.gCur == 0 && (if sj then (_bkt).gY else (_bkt).gX) == 0 && decide (1 ≤ if sj then (_bkt).L1 else (_bkt).L0))
    let radSCur : Bool := needRad && decide (0 < st.gCur); let radBlk : Bool := needRad && !decide (0 < st.gCur)
    let blk := d2BlockSpecLoc _uc bi _bkt sj sCur sNxt lCur gl1 gl2 radBlk (sec.ch r)
    have hsCurEq : (⟨0, st.gCur, false, sjt, 0⟩ : D2SiteSig) = sCur := by
      dsimp only [sCur]; unfold stepRimCoreEntry; simp [hr0, hstG, sjt, secTag, hFl]
    have hsNxtEq : (if st.t + 1 == (if sj then (_bkt).a1 else (_bkt).a0) then sEnd else ⟨0, sec.gNxt r, false, sjt, 0⟩) = sNxt := by
      dsimp only [sNxt]; simp only [hstT, sec.haEq]
    have hgl1Eq : (if !sj && (st.t == 0) && (_bkt).gX == 0 then gamSoZeroPortShiftQ _uc bi false else 0) = gl1 := by
      dsimp only [gl1]; rw [hstT]
    have hgl2Eq : (if !sj && (st.t + 1 == (if sj then (_bkt).a1 else (_bkt).a0)) && (_bkt).gY == 0 then gamSoZeroPortShiftQ _uc bi true else 0) = gl2 := by
      dsimp only [gl2]; simp only [hstT, sec.haEq]
    have hTMF : List.Forall₂ _fm tr.fs.toList (blk.fb ++ (_bso _uc bi _bkt sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ _uc bi sj) none radSCur).faces) := by
      have h := hTM.2.1; dsimp only [sp] at hspEq; rw [hspEq, hMid.1] at h
      simpa only [hFl, hsCurEq, hsNxtEq, hstL, hgl1Eq, hgl2Eq, sjt, secTag, xyOn, blk, sEnd, needRad, radSCur, radBlk] using h
    have hTMB : List.Forall₂ _bm tr.bs.toList (blk.bb ++ (_bso _uc bi _bkt sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ _uc bi sj) none radSCur).bnds) := by
      have h := hTM.2.2.1; dsimp only [sp] at hspEq; rw [hspEq, hMid.2.1] at h
      simpa only [hFl, hsCurEq, hsNxtEq, hstL, hgl1Eq, hgl2Eq, sjt, secTag, xyOn, blk, sEnd, needRad, radSCur, radBlk] using h
    have hTMC : List.Forall₂ _cm tr.cs.toList (blk.cb ++ (_bso _uc bi _bkt sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ _uc bi sj) none radSCur).cutOpts) := by
      have h := hTM.2.2.2.1; dsimp only [sp] at hspEq; rw [hspEq, hMid.2.2.1] at h
      simpa only [hFl, hsCurEq, hsNxtEq, hstL, hgl1Eq, hgl2Eq, sjt, secTag, xyOn, blk, sEnd, needRad, radSCur, radBlk] using h
    obtain ⟨fsB, fsC, hfsEq, hFBM, hFCM⟩ := list_forall2_split_append hTMF
    obtain ⟨bsB, bsC, hbsEq, hBBM, hBCM⟩ := list_forall2_split_append hTMB
    obtain ⟨csB, csC, hcsEq, hCBM, hCCM⟩ := list_forall2_split_append hTMC
    have hCutSplit : e1Flag = true → CutIdxAligned (bkFaceOff (sec.ch r).toBlockKind) fsB bsB csB ∧ CutIdxAligned 0 fsC bsC csC := fun hT1 => by
      have h1 := hCutAl hT1; rw [hTM.1, hspBk, hfsEq, hbsEq, hcsEq] at h1
      have hE1C : (_uc).e1Flag = true := (hSV.unified_e1_eq.trans hE1).trans hT1
      have hfL := (list_forall2_getElem hFBM).1; have hbL := (list_forall2_getElem hBBM).1; have hcL := (list_forall2_getElem hCBM).1
      cases hch : sec.ch r with
      | c2 =>
        rw [hch] at h1
        simp only [blk, d2BlockSpecLoc, hch, List.length_cons, List.length_nil] at hfL hbL hcL
        exact cutIdxAligned_split h1 (by simp [D2StepChoice.toBlockKind, bkFaceOff]; omega) (by omega)
      | c4 gT =>
        rw [hch] at h1
        simp only [blk, d2BlockSpecLoc, hFl, hch, List.length_append, List.length_cons, List.length_nil] at hfL hbL hcL
        rw [(buildD2SooFan_spec _uc bi _bkt ⟨0, gT, true, sjt, 0⟩ _ _ _ _ _ _ _).1] at hfL
        rw [(buildD2SooFan_spec _uc bi _bkt ⟨0, gT, true, sjt, 0⟩ _ _ _ _ _ _ _).2.1] at hbL; rw [((buildD2SooFan_spec _uc bi _bkt ⟨0, gT, true, sjt, 0⟩ _ _ _ _ _ _ _).2.2 hE1C).1] at hcL
        exact cutIdxAligned_split h1 (by simp only [D2StepChoice.toBlockKind, bkFaceOff]; omega) (by omega)
      | c6 diag gA gB =>
        rw [hch] at h1
        simp only [blk, d2BlockSpecLoc, hFl, hch, List.length_append, List.length_cons, List.length_nil] at hfL hbL hcL
        rw [(buildD2SooFan_spec _uc bi _bkt ⟨0, gA, true, sjt, if secTag then 1 else 0⟩ _ _ _ _ _ _ _).1, (buildD2SooFan_spec _uc bi _bkt ⟨0, gB, true, sjt, if secTag then 2 else 0⟩ _ _ _ _ _ _ _).1] at hfL
        rw [(buildD2SooFan_spec _uc bi _bkt ⟨0, gA, true, sjt, if secTag then 1 else 0⟩ _ _ _ _ _ _ _).2.1, (buildD2SooFan_spec _uc bi _bkt ⟨0, gB, true, sjt, if secTag then 2 else 0⟩ _ _ _ _ _ _ _).2.1] at hbL
        rw [((buildD2SooFan_spec _uc bi _bkt ⟨0, gA, true, sjt, if secTag then 1 else 0⟩ _ _ _ _ _ _ _).2.2 hE1C).1, ((buildD2SooFan_spec _uc bi _bkt ⟨0, gB, true, sjt, if secTag then 2 else 0⟩ _ _ _ _ _ _ _).2.2 hE1C).1] at hcL
        exact cutIdxAligned_split h1 (by simp only [D2StepChoice.toBlockKind, bkFaceOff]; omega) (by omega)

    have hStLe : st.gCur ≤ st.lCur := by
      have h := hep.2.2.2.2.2.2.2.2.1 hrPos; unfold stepRimCoreEntry at h
      simpa only [hr0, ↓reduceDIte, ← hstG, ← hstL] using h
    have hRB : radBlk = true ↔ ((if sj then (_bkt).gY else (_bkt).gX) = 0 ∧ 1 ≤ (if sj then (_bkt).L1 else (_bkt).L0) ∧ lCur = 0) := by
      simp only [radBlk, needRad, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Nat.le_zero, hstL]
      exact ⟨fun ⟨⟨⟨hsub, hgP⟩, hL⟩, hg0⟩ => ⟨hgP, hL, by omega⟩, fun ⟨hgP, hL, hl0⟩ => ⟨⟨⟨by omega, hgP⟩, hL⟩, by omega⟩⟩
    have hBR := hNeedRad radBlk hRB fsB bsB csB ⟨hFBM, hBBM, hCBM⟩ (fun hT1 => (hCutSplit hT1).1) (fun fi hf => hFU fi (hfsEq ▸ List.mem_append_left _ hf)) (fun bi' hb => hBU bi' (hbsEq ▸ List.mem_append_left _ hb)) (fun c hc => hCU c (hcsEq ▸ List.mem_append_left _ hc))
    have hFC := k302_sooFan_dual_le_match hAux hE1 sec.ctx k0 hk0 sCur st.prevO blk.oBlkL (max 1 st.prevG) (max 1 blk.oRight.gCap) (gamSectorLShiftQ _uc bi sj) none radSCur
      (fun hT1 => (gam_shifts_zero_of_empty_loc _uc bi _bkt (hzG' hT1)).2.2.2.2.1 sj)
      fsC bsC csC ⟨hFCM, hBCM, hCCM⟩ (fun hT1 => (hCutSplit hT1).2) (fun fi hf => hFU fi (hfsEq ▸ List.mem_append_right _ hf)) (fun bi' hb => hBU bi' (hbsEq ▸ List.mem_append_right _ hb)) (fun c hc => hCU c (hcsEq ▸ List.mem_append_right _ hc))
      (by dsimp only; rw [hget0]; refine ⟨rfl, fun _ => ⟨by unfold stepRimCoreEntry; simp [hr0, hstO], ?_⟩, fun _ _ => ?_⟩
          · have hOR := k302_blk_oR_eq_oBetween _uc _bkt sj (eP := sec.ePrev) (r := r) ha2 hFirst sec.hXyL
            have hOR' : (_sr _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).oR = blk.oBlkL := by
              rw [hOR]; cases hch : sec.ch r <;> simp [blk, d2BlockSpecLoc, hch, hFl, sCur, sNxt, sEnd, lCur, sjt, secTag, xyOn]
            exact hOR'.symm
          · cases hch : sec.ch r <;> cases sj <;> simp only [stepRimCoreEntry, hr0, ↓reduceDIte, hstPG, hFl, sec.haEq, blk, d2BlockSpecLoc, hch, sCur, sNxt, sEnd, lCur, sjt, secTag, xyOn, mkOutOpt, Bool.false_eq_true, ↓reduceIte])
    have hvg : (_pat).vertex ((finRotate (_pat).size)^[k0] _r0s) = sec.core r.castSucc := by rw [← hR0]; exact rim.vStart_eq
    have hgCEq : _eff (sec.core r.castSucc) = st.gCur := by rw [hstG, sec.hGNxtDef, show (⟨r.val - 1, by omega⟩ : Fin sec.a).succ = r.castSucc from Fin.ext (by simp; omega)]
    have hpaPos : secPhysAtomsK sec r = (_df sec.ctx.W (sec.dss r) + (∑ f ∈ geo.sssFaces, _df sec.ctx.W f) + (∑ d ∈ Finset.range (1 + blockEarDelta geo.kind), _df sec.ctx.W ((_pat).outsideFace ((finRotate (_pat).size)^[d] rim.iStart))) + (∑ w ∈ geo.pocketSites, ∑ kE ∈ _sh w, (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE))) + (∑ kE ∈ _sh (sec.core r.castSucc), (_df sec.ctx.W (_bef kE) + _db sec.ctx.W kE)) := by unfold secPhysAtomsK; simp only [hrPos, ↓reduceIte]; ring
    have hieE : sp.ieKeys = blk.ieb := by
      rw [hspEq, hMid.2.2.2, show hasSecTag (_uc).flags = secTag from by dsimp [secTag]; rw [hFl], show d2XyOn (_uc).flags _bkt = xyOn from by dsimp [xyOn]; rw [hFl]]
      cases hch : sec.ch r <;> simp only [d2BlockSpecLoc, hFl, secTag, xyOn, sjt, sEnd, hsCurEq, hsNxtEq, hstL, hgl1Eq, hgl2Eq, blk, hch]
    have hEndS : secStepLEndLoc sec.a sec.gNxt sec.ch (r.val + 1) = lCur + (sec.ch r).tipFanSum := secStepLEndLoc_succ sec.a sec.gNxt sec.ch r
    have hLEndEq : secStepLEndLoc sec.a sec.gNxt sec.ch r.val = lCur - st.gCur := by unfold secStepLEndLoc; simp [hr0, r.isLt, hstG, lCur]
    have hleL : secStepLEndLoc sec.a sec.gNxt sec.ch r.val ≤ lCur := by rw [hLEndEq]; exact Nat.sub_le _ _
    have hCons := Finset.sum_Ico_consecutive (arcGamTermM0 D sec.ctx.bndNode _uc bi _bkt sj) hleL (Nat.le_add_right lCur (sec.ch r).tipFanSum)
    constructor
    · intro hOrd; obtain ⟨del, hd, hbl⟩ := hBR.1 (hOrd.imp_right fun hN hT => (hN hT).2)
      have hNotC : e1Flag = false ∨ ∀ hT1 : e1Flag = true, (_pat).vertex ((finRotate (_pat).size)^[k0] _r0s) ≠ (extractSingleEarCutData D hT hCore _pat (hT1 ▸ hBnd)).sCut := by
        rcases hOrd with h | h; exact Or.inl h; exact Or.inr fun hT1 hEq => (h hT1).1 hrPos (hvg.symm.trans hEq)
      have hfcl := hFC.1 hNotC
      rw [hvg, (sec.hCum r).2 hrPos, hgCEq, ← hLEndEq] at hfcl
      have hFR : ∀ hg : st.gCur ≠ 0, radSCur = true ↔ ((if sj then (_bkt).gY else (_bkt).gX) = 0 ∧ 1 ≤ (if sj then (_bkt).L1 else (_bkt).L0) ∧ secStepLEndLoc sec.a sec.gNxt sec.ch r.val = 0) := fun hg => by
        rw [hLEndEq]; simp only [radSCur, needRad, decide_eq_true (Nat.pos_of_ne_zero hg), Bool.and_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hstL]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      -- hFR
      rw [fanGamShiftM0_sector_eq_Ico D sec.ctx.bndNode _uc bi _bkt sj (sec.core r.castSucc) _ st.gCur radSCur (by have := hep.2.2.2.2.2.2.2.2.2; rw [hLEndEq]; omega) hFR] at hfcl
      have hAddG : secStepLEndLoc sec.a sec.gNxt sec.ch r.val + st.gCur = lCur := by rw [hLEndEq]; have := hStLe; rw [hstL] at this; omega
      rw [hAddG] at hfcl
      refine ⟨del, hd, ?_⟩; unfold secGamShiftK; rw [hpaPos, hfsEq, hbsEq, hEndS]; dsimp [ang]; rw [hieE]; simp only [List.map_append, List.sum_append] at hfcl ⊢; linarith
    · intro hT1 cd aCut ci hci hCase
      have hGE : (_uc).gamEntries.isEmpty = true := hzG' hT1
      have hz := gam_shifts_zero_of_empty_loc _uc bi _bkt hGE
      have hE1C : (_uc).e1Flag = true := (hSV.unified_e1_eq.trans hE1).trans hT1
      have hBLen : csB.length = (sec.ch r).tipFanSum := by
        have h1 := (list_forall2_getElem hCBM).1
        cases hch : sec.ch r with
        | c2 => simp [blk, d2BlockSpecLoc, hch, D2StepChoice.tipFanSum] at h1 ⊢; exact h1
        | c4 gT =>
          simp only [blk, d2BlockSpecLoc, hch, D2StepChoice.tipFanSum] at h1 ⊢
          exact h1.trans ((buildD2SooFan_spec _uc bi _bkt _ _ _ _ _ _ _ _).2.2 hE1C).1
        | c6 diag gA gB =>
          simp only [blk, d2BlockSpecLoc, hch, D2StepChoice.tipFanSum, List.length_append] at h1 ⊢
          rw [((buildD2SooFan_spec _uc bi _bkt _ _ _ _ _ _ _ _).2.2 hE1C).1, ((buildD2SooFan_spec _uc bi _bkt _ _ _ _ _ _ _ _).2.2 hE1C).1] at h1; exact h1
      rcases hCase with ⟨_, hsC, hciE⟩ | hP
      · obtain ⟨hcC, hCC⟩ := hFC.2 hT1 (hvg.trans hsC.symm); rw [hvg] at hCC
        have hNotM : (extractSingleEarCutData D hT hCore _pat (hT1 ▸ hBnd)).sCut ∉ geo.pocketSites := fun hM => Finset.disjoint_left.mp S.shellSites_eq_union.2 (sec.hCoreDeep r.castSucc) (by rw [← hsC]; exact sec.hPocketsSub r hM)
        obtain ⟨del, hd, hbl⟩ := hBR.1 (Or.inr fun _ => hNotM)
        have hIZ : (∑ u ∈ Finset.Ico lCur (lCur + (sec.ch r).tipFanSum), arcGamTermM0 D sec.ctx.bndNode _uc bi _bkt sj u) = 0 := Finset.sum_eq_zero fun _ _ => by unfold arcGamTermM0; simp only [hz.2.2.2.2.1 sj, hz.2.2.2.2.2.2.1, Rat.cast_zero, zero_mul, ite_self, add_zero]
        have hzSh0 : (if sj = false ∧ r.val = 0 ∧ (_bkt).gX = 0 then (gamSoZeroPortShiftQ _uc bi false : ℝ) * normSq D bridge.pX (_own (sec.ctx.bndNode 0)) else 0) + (if sj = false ∧ r.val + 1 = sec.a ∧ (_bkt).gY = 0 then (gamSoZeroPortShiftQ _uc bi true : ℝ) * normSq D (_own (sec.ctx.bndNode ((_bkt).gX + (_bkt).L0))) bridge.pY else 0) = 0 := by simp only [hz.2.2.2.1, Rat.cast_zero, zero_mul, ite_self, add_zero]
        have hgc : tr.cs[ci]'hci = csC[aCut.val]'hcC := by have hcs : tr.cs.toList = csB ++ csC := hcsEq; change tr.cs.toList[ci]'hci = _; simp only [hcs, hciE, ← hBLen, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        refine ⟨del, hd, ?_⟩; rw [hpaPos, show tr.cs[ci]'hci = csC[aCut.val]'hcC from hgc, hfsEq, hbsEq]; dsimp [ang]; rw [hieE]; simp only [List.map_append, List.sum_append] at hbl ⊢; rw [hIZ, hzSh0] at hbl; linarith
      · have hciLt : ci < csB.length := by
          have haLt := aCut.isLt
          rcases hP with ⟨hk4, hs, hciE⟩ | ⟨d6, hk6, hs, hciE⟩ | ⟨d6, hk6, hs, hciE⟩
          · have hch4 : sec.ch r = .c4 (_eff rim.tipA) := by rw [sec.hChDef]; unfold physStepChoice; rw [show (sec.geo r).kind = .c4 from hk4]
            have hT' : (sec.ch r).tipFanSum = _eff rim.tipA := by rw [hch4]; rfl
            rw [hBLen, hT', hciE]; exact lt_of_lt_of_eq haLt (by have hEF : ∀ (b : Bool) (hb : D2OuterBoundaryRegime D b) (hbt : b = true) (x : Fin D.m), physicalEffFan D hT hCore (hbt ▸ hb) x = physicalEffFan D hT hCore hb x := by { rintro _ hb rfl x; rfl }; rw [hEF e1Flag hBnd hT1, hs])
          · have hch6 : sec.ch r = .c6 d6 (_eff rim.tipA) (_eff rim.tipB) := by rw [sec.hChDef]; unfold physStepChoice; rw [hk6]
            have hT' : (sec.ch r).tipFanSum = _eff rim.tipA + _eff rim.tipB := by rw [hch6]; rfl
            rw [hBLen, hT', hciE]; have ha' : aCut.val < _eff rim.tipA := lt_of_lt_of_eq haLt (by have hEF : ∀ (b : Bool) (hb : D2OuterBoundaryRegime D b) (hbt : b = true) (x : Fin D.m), physicalEffFan D hT hCore (hbt ▸ hb) x = physicalEffFan D hT hCore hb x := by { rintro _ hb rfl x; rfl }; rw [hEF e1Flag hBnd hT1, hs]); omega
          · have hch6 : sec.ch r = .c6 d6 (_eff rim.tipA) (_eff rim.tipB) := by rw [sec.hChDef]; unfold physStepChoice; rw [hk6]
            have hT' : (sec.ch r).tipFanSum = _eff rim.tipA + _eff rim.tipB := by rw [hch6]; rfl
            rw [hBLen, hT', hciE]; have ha' : aCut.val < _eff rim.tipB := lt_of_lt_of_eq haLt (by have hEF : ∀ (b : Bool) (hb : D2OuterBoundaryRegime D b) (hbt : b = true) (x : Fin D.m), physicalEffFan D hT hCore (hbt ▸ hb) x = physicalEffFan D hT hCore hb x := by { rintro _ hb rfl x; rfl }; rw [hEF e1Flag hBnd hT1, hs]); omega
        obtain ⟨del, hd, hbl⟩ := hBR.2 hT1 ci hciLt hP
        have hNotC : e1Flag = false ∨ ∀ hT1 : e1Flag = true, (_pat).vertex ((finRotate (_pat).size)^[k0] _r0s) ≠ (extractSingleEarCutData D hT hCore _pat (hT1 ▸ hBnd)).sCut := by
          refine Or.inr fun _ hEq => ?_; rw [hvg] at hEq; rcases hP with ⟨hk4, hs, _⟩ | ⟨_, hk6, hs, _⟩ | ⟨_, hk6, hs, _⟩
          · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 (sec.hCoreDeep r.castSucc) (sec.hPocketsSub r (by rw [((sec.geo r).c4_spec hk4).2.1, ← ((sec.rim r).c4_rim hk4).1, ← hs, ← hEq]; simp))
          · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 (sec.hCoreDeep r.castSucc) (sec.hPocketsSub r (by rw [((sec.rim r).c6_rim _ hk6).2.2.2.1, ← hs, ← hEq]; simp))
          · exact Finset.disjoint_left.mp S.shellSites_eq_union.2 (sec.hCoreDeep r.castSucc) (sec.hPocketsSub r (by rw [((sec.rim r).c6_rim _ hk6).2.2.2.1, ← hs, ← hEq]; simp))
        have hFC0 := hFC.1 hNotC; rw [hvg] at hFC0; unfold fanGamShiftM0 at hFC0; rw [fanGamShiftM0_zero_of_empty D sec.ctx.bndNode _uc bi _bkt _ _ _ _ none radSCur hGE (hz.2.2.2.2.1 sj), add_zero] at hFC0
        have hgc : tr.cs[ci]'hci = csB[ci]'hciLt := by
          have : tr.cs.toList = csB ++ csC := hcsEq
          change tr.cs.toList[ci]'(by rw [Array.length_toList]; exact hci) = csB[ci]'hciLt
          simp only [this]; exact List.getElem_append_left hciLt
        refine ⟨del, hd, ?_⟩; rw [hpaPos, show tr.cs[ci]'hci = csB[ci]'hciLt from hgc, hfsEq, hbsEq]; dsimp [ang]; rw [hieE]; simp only [List.map_append, List.sum_append]; linarith

local notation "_dj" => Finset.disjoint_left.mp
local notation "_ec" => extractSingleEarCutData D hT hCore _pat
local notation "_ac" => physSingleEarCutPos D hT hCore
local notation "_oK" => d2_k2Oracle302_of_cover
local notation "_tr0" => extractD2PhysicalSectorTrace_of_data D hT hReg S hCore hPockets hBnd
local notation "_ly0" => physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
local notation "_dp0" => vb.unifiedCert.bucketDPs.getD bi defaultBucketDP

lemma _j302_h3 {gm : Array GamMeta302} {bg : List Nat} {b : D2Bucket} {eT : Nat} {pg xy : Bool} {sX sY : Sig302} {s0 s1 : Array D2NdKey2} {e0 e1 : Nat} {acc : JoinAcc302}
    (hw : D2BuilderStateFullWF acc.2.2.2.2.2) (hi : ∀ j ∈ acc.2.2.2.2.1.toList, acc.2.2.2.2.2.hasH3 = false ∨ pg = true ∨ (s0.getD j.end0 default).h3 = true ∨ (s1.getD j.end1 default).h3 = true) :
    let r := joinInnerStep302 gm bg b eT pg xy sX sY s0 s1 e0 acc e1
    D2BuilderStateFullWF r.2.2.2.2.2 ∧ r.2.2.2.2.2.hasH3 = acc.2.2.2.2.2.hasH3 ∧ ∀ j ∈ r.2.2.2.2.1.toList, r.2.2.2.2.2.hasH3 = false ∨ pg = true ∨ (s0.getD j.end0 default).h3 = true ∨ (s1.getD j.end1 default).h3 = true := by
  rcases acc with ⟨fxM, fyM, fXs, fYs, jns, sC⟩; unfold joinInnerStep302; dsimp only at hw hi ⊢
  cases hC : (!((s0.getD e0 default).eCur + (s1.getD e1 default).eCur == eT && (!sC.hasH3 || pg || (s0.getD e0 default).h3 || (s1.getD e1 default).h3)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hH : sC.hasH3 = false ∨ pg = true ∨ (s0.getD e0 default).h3 = true ∨ (s1.getD e1 default).h3 = true := by simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hC; rcases hC.2 with ((h | h) | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
    have hP : ∀ {sF : D2BuilderState} {id0 id1 : Nat}, D2BuilderStateFullWF sF → sF.hasH3 = sC.hasH3 → D2BuilderStateFullWF sF ∧ sF.hasH3 = sC.hasH3 ∧ ∀ j ∈ (jns.push ⟨e0, e1, id0, id1⟩).toList, sF.hasH3 = false ∨ pg = true ∨ (s0.getD j.end0 default).h3 = true ∨ (s1.getD j.end1 default).h3 = true := fun hwf hEq => ⟨hwf, hEq, fun j hj => (List.mem_append.mp (Array.toList_push ▸ hj)).elim (fun hm => (hi j hm).imp_left fun h => hEq.trans h) (fun hm => List.mem_singleton.mp hm ▸ hH.imp_left fun h => hEq.trans h)⟩
    cases fxM.find? _
    · cases fyM.find? _
      · refine hP (buildSooCost302_ext (buildSooCost302_ext hw ..).1 ..).1 ?_
        exact (buildSooCost302_ext (buildSooCost302_ext hw ..).1 ..).2.hasH3_eq.trans (buildSooCost302_ext hw ..).2.hasH3_eq
      · refine hP (buildSooCost302_ext hw ..).1 ?_
        exact (buildSooCost302_ext hw ..).2.hasH3_eq
    · cases fyM.find? _
      · refine hP (buildSooCost302_ext hw ..).1 ?_
        exact (buildSooCost302_ext hw ..).2.hasH3_eq
      · exact hP hw rfl
  · simp only [↓reduceIte]; exact ⟨hw, trivial, hi⟩

lemma _rf_h3 {st : D2BuilderState} (hw : D2BuilderStateFullWF st) {k c0 c1 c2 ft} : D2BuilderStateFullWF (st.regFace k c0 c1 c2 ft).2 ∧ (st.regFace k c0 c1 c2 ft).2.hasH3 = st.hasH3 := let x := regFace_fullWF_and_eval hw k c0 c1 c2 ft; ⟨x.1, x.2.1.hasH3_eq⟩
lemma _bs_h3 {st : D2BuilderState} (hw : D2BuilderStateFullWF st) {cert gm bg b eT sj aj Lj tau s1 s2 xy gLC gx gy rX rY} : D2BuilderStateFullWF (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildOneSector302Exact st cert gm bg b eT sj aj Lj tau s1 s2 xy gLC gx gy rX rY).2.2.2 ∧ (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildOneSector302Exact st cert gm bg b eT sj aj Lj tau s1 s2 xy gLC gx gy rX rY).2.2.2.hasH3 = st.hasH3 := let x := buildOneSector302Exact_fullWF_ext hw cert gm bg b eT sj aj Lj tau s1 s2 xy gLC gx gy rX rY; ⟨x.1, x.2.hasH3_eq⟩
lemma _b302_h3 {stP : D2BuilderState} (hw : D2BuilderStateFullWF stP) (hh : stP.hasH3 = decide (3 ≤ cert.hd.gmm)) (gm : Array GamMeta302) (bg : List Nat) (bi : Nat) (b : D2Bucket) :
    let bb := (buildOneBucket302 stP cert gm bg bi b).1
    ∀ j ∈ bb.joins.toList, decide (3 ≤ cert.hd.gmm) = false ∨ bb.portGe3 = true ∨ (bb.sec0Nodes.getD j.end0 default).h3 = true ∨ (bb.sec1Nodes.getD j.end1 default).h3 = true := by
  have hI : ∀ eT pg xy sX sY (a c : Array D2NdKey2) e0 (xs : List Nat) (acc : JoinAcc302), D2BuilderStateFullWF acc.2.2.2.2.2 → acc.2.2.2.2.2.hasH3 = decide (3 ≤ cert.hd.gmm) → (∀ j ∈ acc.2.2.2.2.1.toList, decide (3 ≤ cert.hd.gmm) = false ∨ pg = true ∨ (a.getD j.end0 default).h3 = true ∨ (c.getD j.end1 default).h3 = true) →
      let r := xs.foldl (joinInnerStep302 gm bg b eT pg xy sX sY a c e0) acc; D2BuilderStateFullWF r.2.2.2.2.2 ∧ r.2.2.2.2.2.hasH3 = decide (3 ≤ cert.hd.gmm) ∧ ∀ j ∈ r.2.2.2.2.1.toList, decide (3 ≤ cert.hd.gmm) = false ∨ pg = true ∨ (a.getD j.end0 default).h3 = true ∨ (c.getD j.end1 default).h3 = true := fun eT pg xy sX sY a c e0 xs => by
    induction xs with
    | nil => intro acc w h i; exact ⟨w, h, i⟩
    | cons e _ ih => intro acc w h i; dsimp only [List.foldl_cons]; have x := _j302_h3 (gm := gm) (bg := bg) (b := b) (eT := eT) (pg := pg) (xy := xy) (sX := sX) (sY := sY) (s0 := a) (s1 := c) (e0 := e0) (e1 := e) w (fun j hm => (i j hm).imp_left (h.symm ▸ ·)); exact ih _ x.1 (x.2.1.trans h) (fun j hm => (x.2.2 j hm).imp_left ((x.2.1.trans h) ▸ ·))
  have hO : ∀ eT pg xy sX sY (a c : Array D2NdKey2) (ys xs : Array Nat) (acc : JoinAcc302), D2BuilderStateFullWF acc.2.2.2.2.2 → acc.2.2.2.2.2.hasH3 = decide (3 ≤ cert.hd.gmm) → (∀ j ∈ acc.2.2.2.2.1.toList, decide (3 ≤ cert.hd.gmm) = false ∨ pg = true ∨ (a.getD j.end0 default).h3 = true ∨ (c.getD j.end1 default).h3 = true) →
      ∀ j ∈ (ys.foldl (fun q e0 => xs.foldl (joinInnerStep302 gm bg b eT pg xy sX sY a c e0) q) acc).2.2.2.2.1.toList, decide (3 ≤ cert.hd.gmm) = false ∨ pg = true ∨ (a.getD j.end0 default).h3 = true ∨ (c.getD j.end1 default).h3 = true := fun eT pg xy sX sY a c ys xs acc w h i => by
    rw [← Array.foldl_toList]; revert acc; induction ys.toList with
    | nil => intro acc _ _ i; exact i
    | cons e0 _ ih => intro acc w h i; dsimp only [List.foldl_cons]; refine ih _ ?_ ?_ ?_ <;> (rw [← Array.foldl_toList]; first | exact (hI eT pg xy sX sY a c e0 xs.toList acc w h i).1 | exact (hI eT pg xy sX sY a c e0 xs.toList acc w h i).2.1 | exact (hI eT pg xy sX sY a c e0 xs.toList acc w h i).2.2)
  unfold buildOneBucket302; dsimp only
  intro j hj
  refine hO _ _ _ _ _ _ _ _ _ _ ?_ ?_ (fun _ h => by simp at h) j hj
  · exact (_bs_h3 (_bs_h3 (_rf_h3 (_rf_h3 hw).1).1).1).1
  · exact (_bs_h3 (_bs_h3 (_rf_h3 (_rf_h3 hw).1).1).1).2.trans ((_bs_h3 (_rf_h3 (_rf_h3 hw).1).1).2.trans ((_rf_h3 (_rf_h3 hw).1).2.trans ((_rf_h3 hw).2.trans hh)))

lemma _pv_eq {sj : Bool} (sec : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 sj) (r : Fin sec.a) :
    let st := hasSecTag cert.hd.flags; let xy := d2XyOn cert.hd.flags _bkt
    ((walkStepSpec _uc bi _bkt sj sec.a sec.gNxt sec.ch r).paidVerts.map (_dt).pInt).sum + (if r.val = 0 then (_dt).pInt (svOf st xy ⟨if xy then (if sj then 12 else 11) else 1, if sj then (_bkt).gY else (_bkt).gX, false, 0, 0⟩) else 0) =
    ((stepRimEntries _uc _bkt sj sec.a sec.gNxt sec.ch sec.ePrev sec.eNext r).map fun e => (_dt).pInt (svOf st xy e.sig)).sum := by
  intro st xy; have hF := hSV.unified_flags_eq
  by_cases h0 : r.val = 0
  · have hs : walkNode _uc bi _bkt sj sec.a sec.gNxt sec.ch r.val (Nat.le_of_lt r.isLt) = .root := by rcases r with ⟨rv, rlt⟩; cases rv with | zero => rfl | succ _ => simp at h0
    unfold walkStepSpec; rw [hs]; unfold stepRimEntries; cases hc : sec.ch r <;> cases sj <;> (dsimp only [st, xy]; simp only [buildD2StepSpec, stepRimCoreEntry, hF, h0, Nat.lt_irrefl, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring)
  · obtain ⟨q, hq, _, _, hg, _, _⟩ := walkNode_prevO_eq _uc bi _bkt sj sec.a sec.gNxt sec.ch sec.haEq sec.haGe2 sec.hGEnd (fun r hr => hSV.unified_gmc_eq ▸ sec.hGInt r hr) (fun r => by have h := sec.hChValid r; rw [hSV.unified_ac4_eq, hSV.unified_ac6_eq, hSV.unified_gmt_eq]; exact h) sec.hWalkL (by rw [hSV.unified_K_eq]; exact sec.hWalkE) r.val (Nat.pos_of_ne_zero h0) r.isLt
    unfold walkStepSpec; rw [hq]; unfold stepRimEntries; cases hc : sec.ch r <;> cases sj <;> simp only [buildD2StepSpec, stepRimCoreEntry, hc, hF, h0, show 0 < q.t by omega, hg, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, st, xy] <;> ring

abbrev _mkC (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (c : D2CutOption) :=
  shiftCutOption (vb.fOffs.getD tid 0) (vb.boOffs.getD tid 0) (vb.bcOffs.getD tid 0) ⟨(tc.fRemap.find? c.ordFaceIdx).getD 0, (tc.bOrdRemap.find? c.ordBndIdx).getD 0, (tc.fRemap.find? c.cutFaceIdx).getD 0, (tc.bCutRemap.find? c.cutBndIdx).getD 0⟩
abbrev _mkT (vb : K302VerifiedBundle cert) (sb : K302StrongBundle cert) (tid : Nat) (tc : TidChecked302) (x : D2RawTrans) :=
  shiftSectorTrans (vb.fOffs.getD tid 0) (vb.boOffs.getD tid 0) (vb.bcOffs.getD tid 0)
    ⟨x.src, x.dst, x.bk, x.fs.map fun i => (tc.fRemap.find? i).getD 0, x.bs.map fun i => (tc.bOrdRemap.find? i).getD 0, x.cs.map fun c => ⟨(tc.fRemap.find? c.ordFaceIdx).getD 0, (tc.bOrdRemap.find? c.ordBndIdx).getD 0, (tc.fRemap.find? c.cutFaceIdx).getD 0, (tc.bCutRemap.find? c.cutBndIdx).getD 0⟩,
     x.ies.foldl (fun a e => a + tc.rtb.ilamA.getD ((sb.maps.ieIdxMap.find? e).getD 0) 0) 0 + x.svsP.foldl (fun a v => a - 2 * tc.rtb.pA.getD ((sb.maps.vIdxMap.find? v).getD 0) 0) 0, #[0]⟩
abbrev _mkF (vb : K302VerifiedBundle cert) (tid : Nat) (tc : TidChecked302) (x : D2RawFan) :=
  shiftEndpointFan (vb.fOffs.getD tid 0) (vb.boOffs.getD tid 0) (vb.bcOffs.getD tid 0)
    ⟨x.fs.map fun i => (tc.fRemap.find? i).getD 0, x.bs.map fun i => (tc.bOrdRemap.find? i).getD 0, x.cs.map fun c => ⟨(tc.fRemap.find? c.ordFaceIdx).getD 0, (tc.bOrdRemap.find? c.ordBndIdx).getD 0, (tc.fRemap.find? c.cutFaceIdx).getD 0, (tc.bCutRemap.find? c.cutBndIdx).getD 0⟩, #[0]⟩

lemma _cmem {o i : Nat} {fs bs : List Nat} {cs : List D2CutOption} (h : CutIdxAligned o fs bs cs) (hi : i < cs.length) : (cs[i]'hi).ordFaceIdx ∈ fs ∧ (cs[i]'hi).ordBndIdx ∈ bs := by
  have m := h.2.2 i hi; have := h.1; have := h.2.1; exact ⟨by rw [m.1]; exact List.getElem_mem _, by rw [m.2]; exact List.getElem_mem _⟩
lemma _cmt {o i : Nat} (x : D2RawTrans) (h : CutIdxAligned o x.fs.toList x.bs.toList x.cs.toList) (hi : i < x.cs.size) :
    let c := _mkC vb tid tc (x.cs[i]'hi); let t := _mkT vb sb tid tc x; c ∈ t.cutOpts.toList ∧ c.ordFaceIdx ∈ t.faceIdxs.toList ∧ c.ordBndIdx ∈ t.bndIdxs.toList := by
  intro c t; obtain ⟨hf, hb⟩ := _cmem h (by simpa using hi); dsimp only [c, t, _mkC, _mkT, shiftCutOption, shiftSectorTrans]; simp only [Array.toList_map, List.mem_map]
  exact ⟨⟨⟨(tc.fRemap.find? (x.cs[i]'hi).ordFaceIdx).getD 0, (tc.bOrdRemap.find? (x.cs[i]'hi).ordBndIdx).getD 0, (tc.fRemap.find? (x.cs[i]'hi).cutFaceIdx).getD 0, (tc.bCutRemap.find? (x.cs[i]'hi).cutBndIdx).getD 0⟩, ⟨x.cs[i]'hi, Array.getElem_mem_toList hi, rfl⟩, rfl⟩,
    ⟨(tc.fRemap.find? (x.cs[i]'hi).ordFaceIdx).getD 0, ⟨(x.cs[i]'hi).ordFaceIdx, hf, rfl⟩, rfl⟩,
    ⟨(tc.bOrdRemap.find? (x.cs[i]'hi).ordBndIdx).getD 0, ⟨(x.cs[i]'hi).ordBndIdx, hb, rfl⟩, rfl⟩⟩
lemma _cmf {i : Nat} (x : D2RawFan) (h : CutIdxAligned 0 x.fs.toList x.bs.toList x.cs.toList) (hi : i < x.cs.size) :
    let c := _mkC vb tid tc (x.cs[i]'hi); let f := _mkF vb tid tc x; c ∈ f.cutOpts.toList ∧ c.ordFaceIdx ∈ f.faceIdxs.toList ∧ c.ordBndIdx ∈ f.bndIdxs.toList := by
  intro c f; obtain ⟨hf, hb⟩ := _cmem h (by simpa using hi); dsimp only [c, f, _mkC, _mkF, shiftCutOption, shiftEndpointFan]; simp only [Array.toList_map, List.mem_map]
  exact ⟨⟨⟨(tc.fRemap.find? (x.cs[i]'hi).ordFaceIdx).getD 0, (tc.bOrdRemap.find? (x.cs[i]'hi).ordBndIdx).getD 0, (tc.fRemap.find? (x.cs[i]'hi).cutFaceIdx).getD 0, (tc.bCutRemap.find? (x.cs[i]'hi).cutBndIdx).getD 0⟩, ⟨x.cs[i]'hi, Array.getElem_mem_toList hi, rfl⟩, rfl⟩,
    ⟨(tc.fRemap.find? (x.cs[i]'hi).ordFaceIdx).getD 0, ⟨(x.cs[i]'hi).ordFaceIdx, hf, rfl⟩, rfl⟩,
    ⟨(tc.bOrdRemap.find? (x.cs[i]'hi).ordBndIdx).getD 0, ⟨(x.cs[i]'hi).ordBndIdx, hb, rfl⟩, rfl⟩⟩

lemma _evR (hSV : StrongVerifiedSpec sb vb) (W0 : GlobalDualWeights D) :
    let oc := _oK D hT W0 vb.oracle ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) none
    (∀ x sp, TransMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam x sp → evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal (_mkT vb sb tid tc x) none = (x.fs.toList.map (fvOf vb tid tc)).sum + (x.bs.toList.map (bovOf vb tid tc)).sum + (((sp.ieKeys.map (_dt).ilamInt).sum : Int) : ℝ) / _denR * Real.pi - ((2 * (sp.paidVerts.map (_dt).pInt).sum : Int) : ℝ) / _denR * Real.pi) ∧
    (∀ x sp {o i : Nat}, TransMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam x sp → CutIdxAligned o x.fs.toList x.bs.toList x.cs.toList → ∀ hi : i < x.cs.size, let c := x.cs[i]'hi
      evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal (_mkT vb sb tid tc x) (some (_mkC vb tid tc c)) = (x.fs.toList.map (fvOf vb tid tc)).sum - fvOf vb tid tc c.ordFaceIdx + fvOf vb tid tc c.cutFaceIdx + ((x.bs.toList.map (bovOf vb tid tc)).sum - bovOf vb tid tc c.ordBndIdx + bcvOf vb tid tc c.cutBndIdx) + (((sp.ieKeys.map (_dt).ilamInt).sum : Int) : ℝ) / _denR * Real.pi - ((2 * (sp.paidVerts.map (_dt).pInt).sum : Int) : ℝ) / _denR * Real.pi) ∧
    (∀ x : D2RawFan, evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (_mkF vb tid tc x) none = (x.fs.toList.map (fvOf vb tid tc)).sum + (x.bs.toList.map (bovOf vb tid tc)).sum) ∧
    (∀ (x : D2RawFan) {i : Nat}, CutIdxAligned 0 x.fs.toList x.bs.toList x.cs.toList → ∀ hi : i < x.cs.size, let c := x.cs[i]'hi
      evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal (_mkF vb tid tc x) (some (_mkC vb tid tc c)) = (x.fs.toList.map (fvOf vb tid tc)).sum - fvOf vb tid tc c.ordFaceIdx + fvOf vb tid tc c.cutFaceIdx + ((x.bs.toList.map (bovOf vb tid tc)).sum - bovOf vb tid tc c.ordBndIdx + bcvOf vb tid tc c.cutBndIdx)) := by
  intro oc; obtain ⟨hf, hb, hc⟩ := d2_k2Oracle302_empty_vals D hT W0 vb.oracle
  have mf : ∀ a : Array Nat, ((a.map fun i => (tc.fRemap.find? i).getD 0).map (vb.fOffs.getD tid 0 + ·)).toList.map oc.faceVal = a.toList.map (fvOf vb tid tc) := fun _ => by simp only [Array.toList_map, List.map_map, Function.comp_def]; exact List.map_congr_left fun _ _ => hf _
  have mb : ∀ a : Array Nat, ((a.map fun i => (tc.bOrdRemap.find? i).getD 0).map (vb.boOffs.getD tid 0 + ·)).toList.map oc.bndOrdVal = a.toList.map (bovOf vb tid tc) := fun _ => by simp only [Array.toList_map, List.map_map, Function.comp_def]; exact List.map_congr_left fun _ _ => hb _
  refine ⟨fun x sp ht => by rw [evalD2StepReal_none_eq]; dsimp [_mkT, shiftSectorTrans]; rw [mf, mb, hSV.unified_den_eq, ht.2.2.2.2]; unfold D2SymStepSpec.piAngleNum; push_cast; ring,
    fun x sp _ _ ht ha hi => by intro c; obtain ⟨_, hm, hn⟩ := _cmt (vb := vb) (sb := sb) (tid := tid) (tc := tc) x ha hi; dsimp only [c]; rw [evalD2StepReal_some_eq _uc oc.faceVal oc.bndOrdVal oc.bndCutVal (_mkT vb sb tid tc x) (_mkC vb tid tc (x.cs[_]'hi)) hm hn]; dsimp [_mkT, _mkC, shiftSectorTrans, shiftCutOption]; rw [mf, mb, hf, hf, hb, hc, hSV.unified_den_eq, ht.2.2.2.2]; unfold D2SymStepSpec.piAngleNum; push_cast; ring,
    fun x => by dsimp [evalD2EndpointFanReal, _mkF, shiftEndpointFan]; rw [mf, mb],
    fun x _ ha hi => by intro c; obtain ⟨_, hm, hn⟩ := _cmf (vb := vb) (tid := tid) (tc := tc) x ha hi; dsimp only [c]; rw [evalD2EndpointFanReal_some_eq oc.faceVal oc.bndOrdVal oc.bndCutVal (_mkF vb tid tc x) (_mkC vb tid tc (x.cs[_]'hi)) hm hn]; dsimp [_mkF, _mkC, shiftEndpointFan, shiftCutOption]; rw [mf, mb, hf, hf, hb, hc]⟩

lemma _sec_le {sj : Bool} (hA : checkK302AuxGuardsTight cert = true) (hE : (cert.hd.e1f != 0) = e1Flag)
    (sec : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 sj)
    (rs : List D2RawTrans) (hL : rs.length = sec.a)
    (hT0 : ∀ r : Fin sec.a, TransMatches sb.stFin sb.maps tc.rtb sb.gamMeta cert.hd.den hIlam (rs[r.val]'(by rw [hL]; exact r.isLt)) (walkStepSpec _uc bi _bkt sj sec.a sec.gNxt sec.ch r))
    (hCA : ∀ r : Fin sec.a, e1Flag = true → CutIdxAligned (bkFaceOff (rs[r.val]'(by rw [hL]; exact r.isLt)).bk) (rs[r.val]'(by rw [hL]; exact r.isLt)).fs.toList (rs[r.val]'(by rw [hL]; exact r.isLt)).bs.toList (rs[r.val]'(by rw [hL]; exact r.isLt)).cs.toList)
    (hFU : ∀ r : Fin sec.a, ∀ fi ∈ (rs[r.val]'(by rw [hL]; exact r.isLt)).fs.toList, tc.usedF.find? fi = some ())
    (hBU : ∀ r : Fin sec.a, ∀ b ∈ (rs[r.val]'(by rw [hL]; exact r.isLt)).bs.toList, tc.usedB.find? b = some ())
    (hCU : ∀ r : Fin sec.a, ∀ c ∈ (rs[r.val]'(by rw [hL]; exact r.isLt)).cs.toList, tc.usedF.find? c.cutFaceIdx = some () ∧ tc.usedB.find? c.cutBndIdx = some ()) :
    let oc := _oK D hT sec.ctx.W vb.oracle ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) ∅ (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim) none
    let ts := rs.map (_mkT vb sb tid tc); let pS : ℝ := ∑ r : Fin sec.a, ((2 * ((walkStepSpec _uc bi _bkt sj sec.a sec.gNxt sec.ch r).paidVerts.map (_dt).pInt).sum : Int) : ℝ) / _denR * Real.pi
    ((e1Flag = false ∨ ∀ h1 : e1Flag = true, let cd := _ec (h1 ▸ hBnd); ∀ r : Fin sec.a, (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (sec.geo r).pocketSites) →
      ∃ d : ℝ, 0 ≤ d ∧ (∑ r : Fin sec.a, secPhysAtomsK sec r) + d + (∑ r : Fin sec.a, secGamShiftK sec r) ≤ ((attachCutAt ts none).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + pS) ∧
    (∀ h1 : e1Flag = true, let cd := _ec (h1 ▸ hBnd); let ac := _ac (h1 ▸ hBnd)
      ∀ (rC : Fin sec.a) (ci : Nat) (hlt : ci < (rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs.size),
        (∀ r : Fin sec.a, r ≠ rC → (0 < r.val → sec.core r.castSucc ≠ cd.sCut) ∧ cd.sCut ∉ (sec.geo r).pocketSites) →
        ((0 < rC.val ∧ cd.sCut = sec.core rC.castSucc ∧ ci = (sec.ch rC).tipFanSum + ac.val) ∨ ((sec.geo rC).kind = .c4 ∧ cd.sCut = (sec.rim rC).tipA ∧ ci = ac.val) ∨ (∃ d, (sec.geo rC).kind = .c6 d ∧ cd.sCut = (sec.rim rC).tipA ∧ ci = ac.val) ∨ (∃ d, (sec.geo rC).kind = .c6 d ∧ cd.sCut = (sec.rim rC).tipB ∧ ci = _eff (sec.rim rC).tipA + ac.val)) →
        ∃ d : ℝ, 0 ≤ d ∧ (∑ r : Fin sec.a, secPhysAtomsK sec r) + (_df sec.ctx.W cd.fBack + _dcb sec.ctx.W cd.kPrev 0 0) + d ≤ ((attachCutAt ts (some (rC.val, _mkC vb tid tc ((rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs[ci]'hlt)))).map fun s => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum + pS) := by
  intro oc ts pS; have ev := _evR (hT := hT) (tid := tid) (tc := tc) (hIlam := hIlam) hSV sec.ctx.W
  let rE (r : Fin sec.a) : ℝ := ((rs[r.val]'(by rw [hL]; exact r.isLt)).fs.toList.map (fvOf vb tid tc)).sum + ((rs[r.val]'(by rw [hL]; exact r.isLt)).bs.toList.map (bovOf vb tid tc)).sum + (((walkStepSpec _uc bi _bkt sj sec.a sec.gNxt sec.ch r).ieKeys.map (_dt).ilamInt).sum : Int) / _denR * Real.pi
  have hSR : (ts.map fun t => evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal t none).sum + pS = ∑ r : Fin sec.a, rE r := by
    rw [list_map_sum_eq_fin_sum_loc ts sec.a (by simp [ts, hL])]; dsimp [pS]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [ts, List.getElem_map]; rw [ev.1 _ _ (hT0 r)]; dsimp [rE]; ring
  have hS := fun r => k302_step_dual_le_match hA hE sec r _ (hT0 r) (hCA r) (hFU r) (hBU r) (hCU r)
  constructor
  · intro hO; choose ds hn hl using fun r => (hS r).1 (hO.imp_right fun h h1 => h h1 r)
    exact ⟨∑ r, ds r, Finset.sum_nonneg fun r _ => hn r, by rw [attachCutAt_map_sum_none, hSR]; have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hl r; rwa [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum⟩
  · intro h1 cd ac rC ci hlt hO hC
    have hAO := fun r (hr : r ≠ rC) => (hS r).1 (Or.inr fun _ => hO r hr); obtain ⟨dC, hdC, hlC⟩ := (hS rC).2 h1 ci hlt hC
    have hz : (_uc).gamEntries.isEmpty = true := by have x := hA; unfold checkK302AuxGuardsTight at x; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at x; rw [hSV.unified_gam_eq]; exact x.1.1.resolve_left (by intro h0; rw [h0, h1] at hE; cases hE)
    have hzg := gam_shifts_zero_of_empty_loc _uc bi _bkt hz
    have hG0 : ∀ r : Fin sec.a, secGamShiftK sec r = 0 := fun r => by unfold secGamShiftK; simp only [hzg.2.2.2.1, Rat.cast_zero, zero_mul, ite_self, zero_add]; exact Finset.sum_eq_zero fun _ _ => by unfold arcGamTermM0; simp [hzg.2.2.2.2.1 sj, hzg.2.2.2.2.2.2.1]
    let f (r : Fin sec.a) : ℝ := if h : r ≠ rC then (hAO r h).choose else 0
    have hdR : 0 ≤ ∑ r ∈ Finset.univ.erase rC, f r := Finset.sum_nonneg fun r hr => by have hn : r ≠ rC := (Finset.mem_erase.mp hr).1; show 0 ≤ if h : r ≠ rC then (hAO r h).choose else 0; rw [dite_eq_left hn]; exact (hAO r hn).choose_spec.1
    have hlR : (∑ r ∈ Finset.univ.erase rC, secPhysAtomsK sec r) + ∑ r ∈ Finset.univ.erase rC, f r ≤ ∑ r ∈ Finset.univ.erase rC, rE r := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun r hr => by have hn : r ≠ rC := (Finset.mem_erase.mp hr).1; show secPhysAtomsK sec r + (if h : r ≠ rC then (hAO r h).choose else 0) ≤ rE r; rw [dite_eq_left hn]; linarith [hG0 r, (hAO r hn).choose_spec.2]
    refine ⟨dC + ∑ r ∈ Finset.univ.erase rC, f r, add_nonneg hdC hdR, ?_⟩; rw [attachCutAt_map_sum_some ts rC.val _ (by simp [ts, hL])]
    have hD : evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal (ts[rC.val]'(by simp [ts, hL])) (some (_mkC vb tid tc ((rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs[ci]'hlt))) - evalD2StepReal _uc oc.faceVal oc.bndOrdVal oc.bndCutVal (ts[rC.val]'(by simp [ts, hL])) none = -fvOf vb tid tc ((rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs[ci]'hlt).ordFaceIdx + fvOf vb tid tc ((rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs[ci]'hlt).cutFaceIdx - bovOf vb tid tc ((rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs[ci]'hlt).ordBndIdx + bcvOf vb tid tc ((rs[rC.val]'(by rw [hL]; exact rC.isLt)).cs[ci]'hlt).cutBndIdx := by
      simp only [ts, List.getElem_map]; rw [ev.2.1 _ _ (hT0 rC) (hCA rC h1) hlt, ev.1 _ _ (hT0 rC)]; ring
    linarith [(Finset.add_sum_erase Finset.univ (secPhysAtomsK sec) (Finset.mem_univ rC)).symm, (Finset.add_sum_erase Finset.univ rE (Finset.mem_univ rC)).symm]

lemma _sub_mem {α : Type*} {xs ys : List α} (h : IsSubseq xs ys) : ∀ x ∈ xs, x ∈ ys := by
  induction h with | nil _ => intro _ hx; cases hx | skip _ ih => intro x hx; exact List.mem_cons_of_mem _ (ih x hx) | cons _ ih => intro x hx; exact (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (ih x h))

lemma _eff_eq :
    let L := _ly0; _eff bridge.pX = L.gXEff ∧ _eff bridge.pY = L.gYEff ∧ walkPrefixL S.a0 _gn0 _ch0 S.a0 = L.L0 ∧ walkPrefixL S.a1 _gn1 _ch1 S.a1 = L.L1 ∧ walkPrefixE S.a0 _ch0 S.a0 = L.pockets0.card ∧ walkPrefixE S.a1 _ch1 S.a1 = L.pockets1.card := by
  intro L; have hp := stepGeo_partition_and_centralFaces hT hReg S hCore hPockets
  have hP : ∀ p : Fin D.m, (p = bridge.pX ∨ p = bridge.pY) → _eff p = fanDegree D p + if L.cutRegion = some (if p = bridge.pX then .portX else .portY) then 1 else 0 := fun p hp' => by
    cases e1Flag with
    | false => change fanDegree D p = _; rw [show L.cutRegion = none from rfl]; simp
    | true => change fanDegree D p + (if p = _ then 1 else 0) = fanDegree D p + if some (DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.classifyCutRegion S L.pockets0 _) = _ then 1 else 0; congr 1; have hce : ∀ sC : Fin D.m, (if p = sC then 1 else 0) = if some (DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.classifyCutRegion S L.pockets0 sC) = some (if p = bridge.pX then .portX else .portY) then 1 else 0 := fun sC => by { dsimp only [DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction.classifyCutRegion]; rcases hp' with rfl | rfl <;> (by_cases h1 : sC = bridge.pX <;> by_cases h2 : sC = bridge.pY <;> by_cases h3 : sC ∈ S.internalCore0 ∪ L.pockets0 <;> simp [h1, h2, h3, Ne.symm, bridge.pX_ne_pY, bridge.pX_ne_pY.symm]) }; exact hce _
  have hS : ∀ {a : Nat} (ic : Finset (Fin D.m)) (cr : Fin (a + 1) → Fin D.m) (gn : Fin a → Nat) (ch : Fin a → D2StepChoice) (pk : Fin a → Finset (Fin D.m)) (ps : Finset (Fin D.m)),
      (∀ i j, cr i = cr j → i = j) → (∀ r : Fin a, r.val + 1 < a → gn r = _eff (cr r.succ)) → (∀ r : Fin a, (ch r).tipFanSum = ∑ s ∈ pk r, _eff s) → (∀ r : Fin a, (ch r).earDelta = (pk r).card) →
      (ic = (Finset.univ.filter fun r : Fin a => r.val + 1 < a).image (fun r => cr r.succ)) → ps = Finset.univ.biUnion pk →
      ((Finset.univ : Finset (Fin a)) : Set (Fin a)).PairwiseDisjoint pk →
      walkPrefixL a gn ch a = (∑ s ∈ ic, _eff s) + (∑ s ∈ ps, _eff s) ∧ walkPrefixE a ch a = ps.card := fun {a} ic cr gn ch pk ps hi hg ht he hic hps hpd => by
    refine ⟨?_, by unfold walkPrefixE; rw [Finset.sum_congr rfl fun r _ => by simp only [r.isLt, ↓reduceIte]; exact he r, hps]; exact (Finset.card_biUnion hpd).symm⟩
    unfold walkPrefixL; rw [Finset.sum_congr rfl (g := fun j : Fin a => (if j.val + 1 < a then gn j else 0) + (ch j).tipFanSum) (fun j _ => by simp [j.isLt]), Finset.sum_add_distrib]
    have h1 : (∑ j : Fin a, if j.val + 1 < a then gn j else 0) = ∑ s ∈ ic, _eff s := by rw [hic, Finset.sum_image (fun _ _ _ _ h => Fin.succ_inj.mp (hi _ _ h)), Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ => by by_cases h : r.val + 1 < a <;> simp [h, hg]
    have h2 : (∑ j : Fin a, (ch j).tipFanSum) = ∑ s ∈ ps, _eff s := by rw [hps, Finset.sum_biUnion hpd]; exact Finset.sum_congr rfl fun r _ => ht r
    change (∑ j : Fin a, if j.val + 1 < a then gn j else 0) + (∑ j : Fin a, (ch j).tipFanSum) = _
    rw [h1, h2]
  have hI0 : S.internalCore0 = (Finset.univ.filter fun r : Fin S.a0 => r.val + 1 < S.a0).image (fun r => S.core0 r.succ) := by ext x; simp only [TwoDeepSectorData.internalCore0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨i, ⟨h1, h2⟩, hE⟩ => ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, by rw [show (⟨i.val - 1, by omega⟩ : Fin S.a0).succ = i from Fin.ext (by simp; omega)]; exact hE⟩, fun ⟨r, hr, hE⟩ => ⟨r.succ, ⟨Nat.zero_lt_succ _, hr⟩, hE⟩⟩
  have hI1 : S.internalCore1 = (Finset.univ.filter fun r : Fin S.a1 => r.val + 1 < S.a1).image (fun r => S.core1 r.succ) := by ext x; simp only [TwoDeepSectorData.internalCore1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨i, ⟨h1, h2⟩, hE⟩ => ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, by rw [show (⟨i.val - 1, by omega⟩ : Fin S.a1).succ = i from Fin.ext (by simp; omega)]; exact hE⟩, fun ⟨r, hr, hE⟩ => ⟨r.succ, ⟨Nat.zero_lt_succ _, hr⟩, hE⟩⟩
  have s0 := hS S.internalCore0 S.core0 _gn0 _ch0 (fun r => (extractStepGeo0 S hCore hPockets r).pocketSites) L.pockets0 S.core0_inj (fun _ _ => rfl) (fun _ => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_tipFanSum _ _) (fun _ => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_earDelta _ _) hI0 rfl hp.1
  have s1 := hS S.internalCore1 S.core1 _gn1 _ch1 (fun r => (extractStepGeo1 S hCore hPockets r).pocketSites) L.pockets1 S.core1_inj (fun _ _ => rfl) (fun _ => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_tipFanSum _ _) (fun _ => DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec.physStepChoice_earDelta _ _) hI1 rfl hp.2.1
  exact ⟨by unfold PhysicalD2SectorLayout.gXEff; simpa only [↓reduceIte] using hP bridge.pX (Or.inl rfl), by unfold PhysicalD2SectorLayout.gYEff; simpa only [bridge.pX_ne_pY.symm, ↓reduceIte] using hP bridge.pY (Or.inr rfl), s0.1.trans (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sum_effFan_internalCore0_add_pockets0 D hT hReg S hCore hPockets hBnd), s1.1.trans (DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.sum_effFan_internalCore1_add_pockets1 D hT hReg S hCore hPockets hBnd), s0.2, s1.2⟩

lemma _sec_disj {sj : Bool} (s : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 sj)
    (o : K302SecData D hT hReg S hCore hPockets hBnd sb vb hSV bi hbi tid htid tc htc hIlam e0 e1 (!sj))
    (hI : ∀ r : Fin s.a, 0 < r.val → s.core r.castSucc ∈ if sj then S.internalCore1 else S.internalCore0) (hIO : ∀ r : Fin o.a, 0 < r.val → o.core r.castSucc ∈ if !sj then S.internalCore1 else S.internalCore0)
    (hDI : Disjoint (if sj then S.internalCore1 else S.internalCore0) (if !sj then S.internalCore1 else S.internalCore0))
    (hDX : Disjoint ({bridge.pX} : Finset (Fin D.m)) (if sj then S.internalCore1 else S.internalCore0)) (hDY : Disjoint ({bridge.pY} : Finset (Fin D.m)) (if sj then S.internalCore1 else S.internalCore0))
    (hDP : ∀ r r' : Fin s.a, r ≠ r' → Disjoint (s.geo r').pocketSites (s.geo r).pocketSites) (hDPO : ∀ (r : Fin s.a) (r' : Fin o.a), Disjoint (o.geo r').pocketSites (s.geo r).pocketSites)
    (hIn : Function.Injective s.core) {sc : Fin D.m} {rC : Fin s.a} (hC : (0 < rC.val ∧ sc = s.core rC.castSucc) ∨ sc ∈ (s.geo rC).pocketSites) :
    (∀ r : Fin s.a, r ≠ rC → (0 < r.val → s.core r.castSucc ≠ sc) ∧ sc ∉ (s.geo r).pocketSites) ∧ (∀ r : Fin o.a, (0 < r.val → o.core r.castSucc ≠ sc) ∧ sc ∉ (o.geo r).pocketSites) ∧ bridge.pX ≠ sc ∧ bridge.pY ≠ sc := by
  have hd := S.shellSites_eq_union.2; rcases hC with ⟨hp, hs⟩ | hm
  · exact ⟨fun r hr => ⟨fun _ he => hr (Fin.castSucc_inj.mp (hIn (he.trans hs))), fun m => _dj hd (hs ▸ s.hCoreDeep rC.castSucc) (s.hPocketsSub r m)⟩, fun r => ⟨fun hr he => _dj hDI (hs ▸ hI rC hp) (he ▸ hIO r hr), fun m => _dj hd (hs ▸ s.hCoreDeep rC.castSucc) (o.hPocketsSub r m)⟩, fun he => _dj hDX (Finset.mem_singleton_self _) (by rw [he, hs]; exact hI rC hp), fun he => _dj hDY (Finset.mem_singleton_self _) (by rw [he, hs]; exact hI rC hp)⟩
  · exact ⟨fun r hr => ⟨fun _ he => _dj hd (he ▸ s.hCoreDeep r.castSucc) (s.hPocketsSub rC hm), fun m => _dj (hDP rC r hr.symm) m hm⟩, fun r => ⟨fun _ he => _dj hd (he ▸ o.hCoreDeep r.castSucc) (s.hPocketsSub rC hm), fun m => _dj (hDPO rC r) m hm⟩, fun he => _dj hd (he ▸ by rw [S.deepShellSites_eq_union]; simp) (s.hPocketsSub rC hm), fun he => _dj hd (he ▸ by rw [S.deepShellSites_eq_union]; simp) (s.hPocketsSub rC hm)⟩


end Sec4C

end DiskCovering.N30.Lower.Residual.TwoDeep.OracleExclusion

end
