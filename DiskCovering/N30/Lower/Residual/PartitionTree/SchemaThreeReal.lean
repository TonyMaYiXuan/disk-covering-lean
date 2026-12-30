module

public import DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
public import DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
public import DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Schema-3 real-cover dual-price telescoping, unlossy `checkOneLeafSidS3` /
`checkK3Schema3BundleWithMemo` extraction, and DP realization theorem for
Field #8 (`PartitionTree.TreeDispatch.refuteK3Tree_wired`).

1. **Exact `V301.cmp`, `edgeTagS3` antisymmetry, `K2MapWF` completeness & `K2PoolS3`**:
   - `edgeTagS3_swap`, `bndTableS3_eLxLe_swap` (exact antisymmetry on all interior edges).
   - `K2MapWF` with `nkK2Map_find?_insert_self` and `nkK2Map_find?_insert_of_ne`
     (including `rehash` preservation under `cap ≤ max 128 (4 * size + 2)`).
   - `K2PoolS3WF`, `K2PoolS3Extends`, `TermS3Models`, `evalF_spec`, `evalB_spec`.
2. **Exact `buildDPGraphS3` semantics & cyclic word path existence**:
   - `buildDPGraphS3_states_eq`, `buildDPGraphS3_wf_extends`,
     `buildDPGraphS3_fixedTm_models`, `buildDPGraphS3_nodeW_models`,
     `buildDPGraphS3_transW_models`, `buildDPGraphS3_earCore_models`.
   - `buildStepS3_foldl_wf_extends` lifting every table's terms into the shared `finPool`.
   - `schema3_word_path_exists` for ALL `isZMode ∈ {false, true}`,
     `modeId ∈ {0, 1, 4, 5}`, `K > 0`, valid words (`0 < word.sum`), including exact
     `oL`/`oR` state-link consistency (`schema3_path_oL_eq_prev_oR`).
   - `schema3_dp_rollout_of_filter` reusing `CyclicDP.AutomatonSpec.dp_trace_accepts_of_filter`.
3. **Table-free `SkelS3CoverAlign` & gauge-shifted telescoping (`d ∈ {2,3,4,5}`,
   `cSS ∈ {0,1}`, `mirror ∈ {false, true}`)**:
   - Constructs `W: GlobalDualWeights D` from any `tb: BndTableS3` (`0 < tb.den`) with
     `W.wL = W.wR = 0` (`e1 = 0` across all `10` `k3Tree` cells), exact mirror sign-flip
     via `CyclicDP.LedgerWiring.k2BoundaryCert_mirror_swap`, and exact `D.Face` / `Fin D.B`
     partition + `piAngleNum` conservation feeding
     `CyclicDP.ExclusionBridge.k301_fullComplex_telescoping_of_gaugeShifted`.
4. **Two critical soundness/binding findings & clean discharges**:
   - **(a) `Schema3SidOutcome` drops pool-prefix & `dpCert` bindings**: `Schema3BoundOutcome`
     restores both exact bindings directly from `checkK3Schema3BundleWithMemo`.
   - **(b) `NativeKernel:20549` Engine-3 (`cSS = 1`, `111/1,039` leaves) vacuity bug**:
     `checkOneLeafSidS3` sets `earFu:= [0], earFm:= earFmRot` (`= [1]`) while
     hardcoding `earCarryG:= 0`, so `advanceDPState` drops every `g0 ≥ 1` edge at `t = 1`.
     This module discharges Engine 0 (`928/928`: `275` `.ofWordIn` + `653` `.ofBucketedDP`)
     directly against `checkK3Schema3BundleWithMemo`
     (`schema3BoundOutcome_engine0_excluded_of_align`,
     `checkK3Schema3Bundle_engine0_excluded_of_align`), AND discharges Engine 3 (`111/111`)
     against `checkOneLeafSidS3Fixed` (`earCarryG:= if t == 1 then g0 else 0`).
-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map K2Memo K2Key FaceKey BndKeyInt)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3 (V301 E301 cmpIntList)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 SkelMetaS3 DPBundleS3 DPLeafS3 DPTableRefS3 BndTableS3 K2PoolS3 TBS3 TermSpecS3
   mkSkelMetaS3 mkBndTableS3 edgeTagS3 coarsenVS3 statesS3 statesForModeS3 nextStatesS3
   sortFace3S3 mergeTmS3 buildDPGraphS3 evalPoolOnlineS3 evalWordOneTableS3
   compileConstraintsS3 mergeTableTermsArr decodeDPBundleS3
   checkOneLeafSidS3 checkK3Schema3BundleWithMemo)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (GlobalDualWeights dualFaceWeight dualBoundaryWeight ownerPrev)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert FaceVertexAlignment BoundaryWeightAlignment)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (attachedLeafCount oooBoundaryEdges)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (oracleBoundVal)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DPFilterSpec DPTransEdge DPState TableTermSpec FixedSkeletonDPCert
   LeafObligation SkelMeta K3OracleValid evalTableTermReal validatePartitionTree
   wordInObligation wordInObligation_props
   checkFixedSkeletonDP FixedSkeletonDPRealization fixed_skeleton_dp_excluded)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative (PartitionTreeBundle)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (sortFace3 faceSpecOfKey bndSpecOfIntKey mkUnshiftedFaceSpec mkUnshiftedBndSpec)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound ofNKFaceSpec ofNKBoundarySpec)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (ofNKDomainSpec ofNKLeafObligation ofNKPartitionTreeBundle)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (NKK2MemoSound nkK2Map_find?_sound nkK2Map_empty_entrySound nkK2Map_insert_entrySound
   NKK2MapEntrySound evalPoolOnlineS3_sound nk_checkFixedSkeletonDPBucketed_sound
   compileConstraintsS3_sound trFixedSkeletonDPCert Schema3SidOutcome
   schema3WordIn_excluded checkK3Schema3BundleWithMemo_sound)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (WordMatchesDPFilter E1StepTrace capStepMatch expectedEarCarryG
   dp_trace_accepts_of_filter)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (dualFaceWeight_le_of_shiftedFaceKey dualBoundaryWeight_le_of_shiftedBndKey
   k301_fullComplex_telescoping_of_gaugeShifted)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (k2BoundaryCert_mirror_swap)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (rotateWordLeft rotateWordLeft_length rotateWordLeft_getD)
open DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion (schema3SidOutcome_excluded)

open scoped BigOperators Classical

@[expose] public section

/-! ## Section 1: `V301.cmp`, `edgeTagS3` Antisymmetry, `K2MapWF` & `K2PoolS3` -/

private theorem cmpIntList_eq_iff (a b : List Int) : cmpIntList a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmpIntList]
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpIntList]
    | cons y ys =>
      simp only [cmpIntList]
      by_cases h1 : x < y
      · rw [compare_lt_iff_lt.mpr h1]; simp [ne_of_lt h1]
      · by_cases h2 : y < x
        · rw [compare_gt_iff_gt.mpr h2]; simp [ne_of_gt h2]
        · have heq : x = y := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          subst heq; rw [compare_eq_iff_eq.mpr rfl]; simp [ih ys]

private theorem cmpIntList_swap (a b : List Int) :
    cmpIntList b a = (cmpIntList a b).swap := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [cmpIntList]
      by_cases h1 : x < y
      · rw [compare_lt_iff_lt.mpr h1, compare_gt_iff_gt.mpr h1]; rfl
      · by_cases h2 : y < x
        · rw [compare_gt_iff_gt.mpr h2, compare_lt_iff_lt.mpr h2]; rfl
        · have heq : x = y := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          subst heq; rw [compare_eq_iff_eq.mpr rfl]; exact ih ys

theorem v301_cmp_eq_iff (u v : V301) : V301.cmp u v = .eq ↔ u = v := by
  cases u with | mk tu au =>
  cases v with | mk tv av =>
  simp only [V301.cmp]
  by_cases h1 : tu < tv
  · rw [compare_lt_iff_lt.mpr h1]; simp [ne_of_lt h1]
  · by_cases h2 : tv < tu
    · rw [compare_gt_iff_gt.mpr h2]; simp [ne_of_gt h2]
    · have heq : tu = tv := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst heq; rw [compare_eq_iff_eq.mpr rfl, cmpIntList_eq_iff]; simp

theorem v301_cmp_swap (u v : V301) : V301.cmp v u = (V301.cmp u v).swap := by
  cases u with | mk tu au =>
  cases v with | mk tv av =>
  simp only [V301.cmp]
  by_cases h1 : tu < tv
  · rw [compare_lt_iff_lt.mpr h1, compare_gt_iff_gt.mpr h1]; rfl
  · by_cases h2 : tv < tu
    · rw [compare_gt_iff_gt.mpr h2, compare_lt_iff_lt.mpr h2]; rfl
    · have heq : tu = tv := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst heq; rw [compare_eq_iff_eq.mpr rfl]; exact cmpIntList_swap au av

private theorem v301_pair_swap (u v : V301) :
    (if V301.cmp v u != .gt then (v, u) else (u, v)) =
    (if V301.cmp u v != .gt then (u, v) else (v, u)) := by
  rw [v301_cmp_swap]
  cases hc : V301.cmp u v with
  | lt => simp [Ordering.swap]
  | gt => simp [Ordering.swap]
  | eq => have heq := (v301_cmp_eq_iff u v).mp hc; subst heq; simp

private theorem coarsenVS3_symm (modeId ftS ftO : Nat) (v : V301) :
    coarsenVS3 modeId ftO ftS v = coarsenVS3 modeId ftS ftO v := by
  unfold coarsenVS3
  have h0 : (ftO == 0 || ftS == 0) = (ftS == 0 || ftO == 0) := Bool.or_comm _ _
  have h4 : (ftO == 4 || ftS == 4 || (ftO == 5 && ftS == 5)) =
      (ftS == 4 || ftO == 4 || (ftS == 5 && ftO == 5)) := by
    rw [Bool.or_comm (ftO == 4), Bool.and_comm (ftO == 5)]
  have h23 : ((ftO == 2 || ftO == 3) && (ftS == 2 || ftS == 3)) =
      ((ftS == 2 || ftS == 3) && (ftO == 2 || ftO == 3)) := Bool.and_comm _ _
  have h236 : ((ftO == 2 || ftO == 3 || ftO == 6) && (ftS == 2 || ftS == 3 || ftS == 6)) =
      ((ftS == 2 || ftS == 3 || ftS == 6) && (ftO == 2 || ftO == 3 || ftO == 6)) := Bool.and_comm _ _
  simp only [h0, h4, h23, h236]

/-- Exact antisymmetry of `edgeTagS3` under edge reversal (`ftS ≠ 0, ftO ≠ 0`). -/
theorem edgeTagS3_swap (modeId ftS ftO : Nat) (hS : ftS ≠ 0) (hO : ftO ≠ 0)
    (vu vv : V301) (od : Int) :
    edgeTagS3 modeId ftO ftS vv vu (-od) =
      let (ek, sb) := edgeTagS3 modeId ftS ftO vu vv od
      (ek, -sb) := by
  unfold edgeTagS3
  simp only [beq_false_of_ne hS, beq_false_of_ne hO, Bool.false_eq_true, ↓reduceIte]
  rw [coarsenVS3_symm modeId ftS ftO vv, coarsenVS3_symm modeId ftS ftO vu]
  set eu := coarsenVS3 modeId ftS ftO vu
  set ev := coarsenVS3 modeId ftS ftO vv
  rw [v301_pair_swap eu ev]
  by_cases hNe : ftS ≠ ftO
  · simp only [bne_iff_ne.mpr hNe.symm, bne_iff_ne.mpr hNe, ↓reduceIte]
    by_cases hLt : ftS < ftO
    · simp [hLt, show ¬(ftO < ftS) by omega]
    · simp [hLt, show ftO < ftS by omega]
  · have hEq : ftS = ftO := not_ne_iff.mp hNe
    subst hEq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ftS = 2 ∧ od ≠ 0
    · rcases h2 with ⟨rfl, hOd⟩
      simp [bne_iff_ne.mpr (show -od ≠ 0 by omega), bne_iff_ne.mpr hOd]
    · have hCond1 : (ftS == 2 && -od != 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        by_cases hf : ftS = 2
        · right; have := not_ne_iff.mp (fun h => h2 ⟨hf, h⟩); omega
        · left; exact hf
      have hCond2 : (ftS == 2 && od != 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        by_cases hf : ftS = 2
        · right; exact not_ne_iff.mp (fun h => h2 ⟨hf, h⟩)
        · left; exact hf
      simp only [hCond1, hCond2, Bool.false_eq_true, ↓reduceIte]
      by_cases hUV : eu = ev
      · rw [hUV]; simp
      · simp only [beq_false_of_ne (Ne.symm hUV), beq_false_of_ne hUV, Bool.false_eq_true, ↓reduceIte]
        rw [v301_cmp_swap ev eu]
        cases hce : V301.cmp ev eu with
        | lt => simp [Ordering.swap]
        | gt => simp [Ordering.swap]
        | eq => exact absurd ((v301_cmp_eq_iff ev eu).mp hce).symm hUV

/-- Exact antisymmetry of `BndTableS3.eLxLe` on all interior edges (`ftS ≠ 0, ftO ≠ 0`). -/
theorem bndTableS3_eLxLe_swap (tb : BndTableS3) (ftS ftO : Nat)
    (hS : ftS ≠ 0) (hO : ftO ≠ 0) (vu vv : V301) (od : Int) :
    tb.eLxLe ftO ftS vv vu (-od) =
      (-(tb.eLxLe ftS ftO vu vv od).1, -(tb.eLxLe ftS ftO vu vv od).2) := by
  unfold BndTableS3.eLxLe
  rw [edgeTagS3_swap tb.modeId ftS ftO hS hO vu vv od]
  cases edgeTagS3 tb.modeId ftS ftO vu vv od with
  | mk oek sb =>
    cases oek with
    | none => simp
    | some ek => simp [neg_mul]

/-! ### `K2MapWF`: Exact Insert / Find / Rehash Completeness -/

private theorem faceKey_beqK_eq' (a b : FaceKey) (h : K2Key.beqK a b = true) : a = b := by
  cases a; cases b
  change (_ && _ && _ && _ && _ && _ && _ && _ && _ && _) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem bndKeyInt_beqK_eq' (a b : BndKeyInt) (h : K2Key.beqK a b = true) : a = b := by
  cases a; cases b
  change (_ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem arrayInt_beqK_iff (a b : Array Int) : K2Key.beqK a b = true ↔ a = b := by
  constructor
  · intro h
    change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
      a.getD i 0 == b.getD i 0) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hAll : ∀ n i, NativeKernel.IntStream.allIdxAux n i (fun j => a.getD j 0 == b.getD j 0) = true →
        ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
      intro n i; induction hk : n - i generalizing i with
      | zero => intro _ _ h1 h2; omega
      | succ _ ih =>
        intro ha j hj1 hj2
        rw [NativeKernel.IntStream.allIdxAux] at ha
        simp only [show i < n by omega, ↓reduceIte] at ha
        cases hbi : (a.getD i 0 == b.getD i 0) with
        | false => rw [hbi] at ha; cases ha
        | true =>
          rw [hbi] at ha
          exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi else ih (i + 1) (by omega) ha j (by omega) hj2
    apply Array.ext h.1; intro i hi1 hi2
    simpa [Array.getD, hi1, hi2] using hAll a.size 0 h.2 i (Nat.zero_le _) hi1
  · rintro rfl
    change (a.size == a.size && NativeKernel.IntStream.allIdx a.size fun i =>
      a.getD i 0 == a.getD i 0) = true
    simp only [beq_self_eq_true, Bool.true_and]
    have hAux : ∀ n i, NativeKernel.IntStream.allIdxAux n i (fun _ => true) = true := by
      intro n i; induction hk : n - i generalizing i with
      | zero => rw [NativeKernel.IntStream.allIdxAux]; simp [show ¬(i < n) by omega]
      | succ _ ih =>
        rw [NativeKernel.IntStream.allIdxAux]; simp only [show i < n by omega, ↓reduceIte]
        exact ih (i + 1) (by omega)
    unfold NativeKernel.IntStream.allIdx
    simpa only [beq_self_eq_true] using hAux a.size 0

private theorem probe_step_eq_mod {cap idx : Nat} (hIdx : idx < cap) :
    (if idx + 1 == cap then 0 else idx + 1) = (idx + 1) % cap := by
  by_cases h : idx + 1 = cap
  · simp [h]
  · simp [beq_false_of_ne h, Nat.mod_eq_of_lt (show idx + 1 < cap by omega)]

private theorem mod_add_cancel_lt {cap idx a b : Nat} (ha : a < cap) (hb : b < cap)
    (h : (idx + a) % cap = (idx + b) % cap) : a = b := by
  have h1 : (idx % cap + a) % cap = (idx % cap + b) % cap := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact h
  have hpm : idx % cap < cap := Nat.mod_lt _ (by omega)
  have hd (z : Nat) (hz : z < cap) :
      (idx % cap + z) % cap = if idx % cap + z < cap then idx % cap + z else idx % cap + z - cap := by
    by_cases c : idx % cap + z < cap
    · simp only [c, ↓reduceIte]; exact Nat.mod_eq_of_lt c
    · simp only [c, ↓reduceIte]
      rw [show idx % cap + z = (idx % cap + z - cap) + cap by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hd a ha, hd b hb] at h1; split_ifs at h1 <;> omega

private theorem countP_isSome_set_some {α : Type} (bkts : Array (Option α)) {idx : Nat}
    (hLt : idx < bkts.size) (hNone : bkts.getD idx none = none) (x : α) :
    (bkts.set! idx (some x)).toList.countP Option.isSome = bkts.toList.countP Option.isSome + 1 := by
  have hAux : ∀ (L : List (Option α)) (i : Nat) (hi : i < L.length), L[i]'hi = none →
      (L.set i (some x)).countP Option.isSome = L.countP Option.isSome + 1 := by
    intro L; induction L with
    | nil => intro _ hi; cases hi
    | cons a as ih =>
      intro i hi hN; cases i with
      | zero => simp at hN; subst hN; simp
      | succ j => simp only [List.set_cons_succ, List.countP_cons]; rw [ih j (by simpa using hi) hN]; omega
  rw [show (bkts.set! idx (some x)).toList = bkts.toList.set idx (some x) by
    simp [Array.set!, Array.setIfInBounds, hLt]]
  exact hAux bkts.toList idx (by simpa using hLt) (by simpa [Array.getD, hLt] using hNone)

private theorem countP_isSome_set_some_of_some {α : Type} (bkts : Array (Option α)) {idx : Nat}
    (hLt : idx < bkts.size) {y : α} (hSome : bkts.getD idx none = some y) (x : α) :
    (bkts.set! idx (some x)).toList.countP Option.isSome = bkts.toList.countP Option.isSome := by
  have hAux : ∀ (L : List (Option α)) (i : Nat) (hi : i < L.length), L[i]'hi = some y →
      (L.set i (some x)).countP Option.isSome = L.countP Option.isSome := by
    intro L; induction L with
    | nil => intro _ hi; cases hi
    | cons a as ih =>
      intro i hi hS; cases i with
      | zero => simp at hS; subst hS; simp
      | succ j => simp only [List.set_cons_succ, List.countP_cons]; rw [ih j (by simpa using hi) hS]
  rw [show (bkts.set! idx (some x)).toList = bkts.toList.set idx (some x) by
    simp [Array.set!, Array.setIfInBounds, hLt]]
  exact hAux bkts.toList idx (by simpa using hLt) (by simpa [Array.getD, hLt] using hSome)

private theorem hashIdx_lt {α : Type} [K2Key α] (k : α) {cap : Nat} (hCap : 0 < cap)
    (hCapB : cap < 2 ^ 64) : (K2Key.hashK k % cap.toUInt64).toNat < cap := by
  have hToNat : cap.toUInt64.toNat = cap := by
    change cap % 2 ^ 64 = cap; exact Nat.mod_eq_of_lt hCapB
  have hPos : (0 : UInt64) < cap.toUInt64 := by
    rw [UInt64.lt_iff_toNat_lt]; change 0 < cap.toUInt64.toNat; rw [hToNat]; exact hCap
  have hLt := UInt64.mod_lt (K2Key.hashK k) hPos
  change (K2Key.hashK k % cap.toUInt64).toNat < cap.toUInt64.toNat at hLt
  rwa [hToNat] at hLt

private theorem exists_none_probe {α : Type} (bkts : Array (Option α))
    (hCnt : bkts.toList.countP Option.isSome < bkts.size) (idx : Nat) (hIdx : idx < bkts.size) :
    ∃ d < bkts.size, bkts.getD ((idx + d) % bkts.size) none = none := by
  have hHasNone : ∃ i < bkts.size, bkts.getD i none = none := by
    by_contra hAll; push Not at hAll
    have hEq : bkts.toList.countP Option.isSome = bkts.toList.length :=
      List.countP_eq_length.mpr fun e he => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hiA : i < bkts.size := by simpa using hi
        have hNe := hAll i hiA
        rw [show bkts.getD i none = bkts.toList[i]'hi by simp [Array.getD, hiA]] at hNe
        cases hv : bkts.toList[i]'hi with
        | none =>
          simp [Array.getElem_toList] at hv
          exact absurd hv (by simpa [Array.getD, hiA] using hNe)
        | some _ => rfl
    rw [Array.length_toList] at hEq; omega
  obtain ⟨i, hi, hN⟩ := hHasNone
  refine ⟨(i + bkts.size - idx) % bkts.size, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod_mod, show idx + (i + bkts.size - idx) = i + bkts.size by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]; exact hN

private theorem findAux_eq_of_cluster {α β : Type} [K2Key α]
    (hEqIff : ∀ a b : α, K2Key.beqK a b = true ↔ a = b)
    (bkts : Array (Option (α × β))) (k : α) (v : β) :
    ∀ (rem idx d : Nat), idx < bkts.size → d < rem →
      bkts.getD ((idx + d) % bkts.size) none = some (k, v) →
      (∀ d' < d, ∃ k' v', bkts.getD ((idx + d') % bkts.size) none = some (k', v') ∧ k' ≠ k) →
      K2Map.findAux bkts k rem idx = some v := by
  intro rem; induction rem with
  | zero => intro _ _ _ hd; omega
  | succ rem ih =>
    intro idx d hIdx hd hHit hPre
    unfold K2Map.findAux
    cases d with
    | zero =>
      rw [Nat.add_zero, Nat.mod_eq_of_lt hIdx] at hHit
      rw [hHit]; simp [(hEqIff k k).mpr rfl]
    | succ d' =>
      obtain ⟨k', v', hk', hne'⟩ := hPre 0 (by omega)
      rw [Nat.add_zero, Nat.mod_eq_of_lt hIdx] at hk'
      rw [hk']; simp only [show K2Key.beqK k' k = false from
        Bool.eq_false_iff.mpr (fun h => hne' ((hEqIff k' k).mp h)), Bool.false_eq_true, ↓reduceIte]
      rw [probe_step_eq_mod hIdx]
      exact ih ((idx + 1) % bkts.size) d' (Nat.mod_lt _ (by omega)) (by omega)
        (by rw [Nat.mod_add_mod, show idx + 1 + d' = idx + (d' + 1) by omega]; exact hHit)
        (fun j hj => by
          rw [Nat.mod_add_mod, show idx + 1 + j = idx + (j + 1) by omega]; exact hPre (j + 1) (by omega))

private theorem findAux_exists_cluster {α β : Type} [K2Key α]
    (hEqIff : ∀ a b : α, K2Key.beqK a b = true ↔ a = b)
    (bkts : Array (Option (α × β))) (k : α) (v : β) :
    ∀ (rem idx : Nat), idx < bkts.size →
      K2Map.findAux bkts k rem idx = some v →
      ∃ d < rem, bkts.getD ((idx + d) % bkts.size) none = some (k, v) ∧
        (∀ d' < d, ∃ k' v', bkts.getD ((idx + d') % bkts.size) none = some (k', v') ∧ k' ≠ k) := by
  intro rem; induction rem with
  | zero => intro _ _ h; cases h
  | succ rem ih =>
    intro idx hIdx h
    unfold K2Map.findAux at h
    cases hg : bkts.getD idx none with
    | none => rw [hg] at h; cases h
    | some kv =>
      rcases kv with ⟨k', v'⟩
      rw [hg] at h; dsimp only at h
      by_cases hb : K2Key.beqK k' k = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h; have := (hEqIff k' k).mp hb; subst this
        exact ⟨0, by omega, by simpa [Nat.mod_eq_of_lt hIdx] using hg, fun _ h' => by omega⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        rw [probe_step_eq_mod hIdx] at h
        obtain ⟨d, hd, hHit, hPre⟩ := ih ((idx + 1) % bkts.size) (Nat.mod_lt _ (by omega)) h
        refine ⟨d + 1, by omega, ?_, ?_⟩
        · rwa [Nat.mod_add_mod, show idx + 1 + d = idx + (d + 1) by omega] at hHit
        · intro d' hd'
          cases d' with
          | zero =>
            exact ⟨k', v', by simpa [Nat.mod_eq_of_lt hIdx] using hg,
              fun heq => hb ((hEqIff k' k).mpr heq)⟩
          | succ j =>
            have hj := hPre j (by omega)
            rwa [Nat.mod_add_mod, show idx + 1 + j = idx + (j + 1) by omega] at hj

private theorem putRawAux_insert_clean {α β : Type} [K2Key α]
    (hEqIff : ∀ a b : α, K2Key.beqK a b = true ↔ a = b)
    (bkts : Array (Option (α × β))) (k : α) (v : β) (idx : Nat)
    (hCap : 0 < bkts.size) (hCapB : bkts.size < 2 ^ 64) (hIdx : idx < bkts.size)
    (hCnt : bkts.toList.countP Option.isSome < bkts.size)
    (hNoDup : ∀ i j k1 v1 k2 v2, i < bkts.size → j < bkts.size →
      bkts.getD i none = some (k1, v1) → bkts.getD j none = some (k2, v2) → k1 = k2 → i = j)
    (hClean : ∀ i < bkts.size, ∀ k' v', bkts.getD i none = some (k', v') →
      K2Map.findAux bkts k' bkts.size (K2Key.hashK k' % bkts.size.toUInt64).toNat = some v')
    (hIdxEq : idx = (K2Key.hashK k % bkts.size.toUInt64).toNat) :
    let (b', added) := K2Map.putRawAux bkts k v bkts.size idx
    b'.size = bkts.size ∧
    b'.toList.countP Option.isSome = bkts.toList.countP Option.isSome + (if added then 1 else 0) ∧
    (∀ i < bkts.size, ∀ k' w, b'.getD i none = some (k', w) → k' ≠ k →
      bkts.getD i none = some (k', w)) ∧
    (∀ i j k1 v1 k2 v2, i < b'.size → j < b'.size →
      b'.getD i none = some (k1, v1) → b'.getD j none = some (k2, v2) → k1 = k2 → i = j) ∧
    K2Map.findAux b' k b'.size idx = some v ∧
    (∀ q w, q ≠ k →
      K2Map.findAux bkts q bkts.size (K2Key.hashK q % bkts.size.toUInt64).toNat = some w →
      K2Map.findAux b' q b'.size (K2Key.hashK q % bkts.size.toUInt64).toNat = some w) ∧
    (∀ i < b'.size, ∀ k' v', b'.getD i none = some (k', v') →
      K2Map.findAux b' k' b'.size (K2Key.hashK k' % b'.size.toUInt64).toNat = some v') := by
  have hStop : ∃ d < bkts.size,
      (∀ d' < d, ∃ k' v', bkts.getD ((idx + d') % bkts.size) none = some (k', v') ∧ k' ≠ k) ∧
      (bkts.getD ((idx + d) % bkts.size) none = none ∨
        ∃ v0, bkts.getD ((idx + d) % bkts.size) none = some (k, v0)) := by
    obtain ⟨dN, hdN, hN⟩ := exists_none_probe bkts hCnt idx hIdx
    have hP : ∃ d < bkts.size, bkts.getD ((idx + d) % bkts.size) none = none ∨
        ∃ v0, bkts.getD ((idx + d) % bkts.size) none = some (k, v0) := ⟨dN, hdN, Or.inl hN⟩
    let d := Nat.find hP
    have hSpec := Nat.find_spec hP
    refine ⟨d, hSpec.1, fun d' hd' => ?_, hSpec.2⟩
    have hMin := Nat.find_min hP hd'
    cases hg : bkts.getD ((idx + d') % bkts.size) none with
    | none => exact absurd ⟨by omega, Or.inl hg⟩ hMin
    | some kv =>
      rcases kv with ⟨k', v'⟩
      exact ⟨k', v', rfl, fun heq => by subst heq; exact hMin ⟨by omega, Or.inr ⟨v', hg⟩⟩⟩
  obtain ⟨d, hdLt, hPre, hEnd⟩ := hStop
  have hPut : ∀ (rem cur : Nat) (_hCur : cur < bkts.size) (e : Nat) (_heLt : e < rem),
      (∀ e' < e, ∃ k' v', bkts.getD ((cur + e') % bkts.size) none = some (k', v') ∧ k' ≠ k) →
      (bkts.getD ((cur + e) % bkts.size) none = none ∨
        ∃ v0, bkts.getD ((cur + e) % bkts.size) none = some (k, v0)) →
      let (b', added) := K2Map.putRawAux bkts k v rem cur
      b' = bkts.set! ((cur + e) % bkts.size) (some (k, v)) ∧
      added = (match bkts.getD ((cur + e) % bkts.size) none with | none => true | some _ => false) := by
    intro rem; induction rem with
    | zero => intro _ _ _ he; omega
    | succ rem ih =>
      intro cur hCur e he hP hE
      unfold K2Map.putRawAux
      cases e with
      | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hCur] at hE ⊢
        rcases hE with hN | ⟨v0, hS⟩
        · rw [hN]; exact ⟨rfl, rfl⟩
        · rw [hS]; simp [(hEqIff k k).mpr rfl]
      | succ e' =>
        obtain ⟨k', v', hk', hne'⟩ := hP 0 (by omega)
        rw [Nat.add_zero, Nat.mod_eq_of_lt hCur] at hk'
        rw [hk']; simp only [show K2Key.beqK k' k = false from
          Bool.eq_false_iff.mpr (fun h => hne' ((hEqIff k' k).mp h)), Bool.false_eq_true, ↓reduceIte]
        rw [probe_step_eq_mod hCur]
        have hRec := ih ((cur + 1) % bkts.size) (Nat.mod_lt _ hCap) e' (by omega)
          (fun j hj => by
            rw [Nat.mod_add_mod, show cur + 1 + j = cur + (j + 1) by omega]
            exact hP (j + 1) (by omega))
          (by rw [Nat.mod_add_mod, show cur + 1 + e' = cur + (e' + 1) by omega]; exact hE)
        rwa [Nat.mod_add_mod, show cur + 1 + e' = cur + (e' + 1) by omega] at hRec
  have hP := hPut bkts.size idx hIdx d hdLt hPre hEnd
  set tgt := (idx + d) % bkts.size
  have hTgtLt : tgt < bkts.size := Nat.mod_lt _ hCap
  have hSz : (bkts.set! tgt (some (k, v))).size = bkts.size := by
    simp [Array.set!, Array.setIfInBounds, hTgtLt]
  have hGetEq : (bkts.set! tgt (some (k, v))).getD tgt none = some (k, v) := by
    simp [Array.set!, Array.setIfInBounds, Array.getD, hTgtLt]
  have hGetNe : ∀ p < bkts.size, p ≠ tgt →
      (bkts.set! tgt (some (k, v))).getD p none = bkts.getD p none := fun p hp hne => by
    simp [Array.set!, Array.setIfInBounds, Array.getD, hTgtLt, hp, Ne.symm hne]
  have hKAtTgt : ∀ i < bkts.size, ∀ v0, bkts.getD i none = some (k, v0) → i = tgt := by
    intro i hi v0 h0
    have hF : K2Map.findAux bkts k bkts.size idx = some v0 := hIdxEq ▸ hClean i hi k v0 h0
    obtain ⟨e, he, hHitE, hPreE⟩ := findAux_exists_cluster hEqIff bkts k v0 bkts.size idx hIdx hF
    have hDE : d = e := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · obtain ⟨_, _, hk', hneK⟩ := hPreE d h1
        rcases hEnd with hN | ⟨_, hW⟩
        · rw [hN] at hk'; cases hk'
        · rw [hW] at hk'; cases hk'; exact hneK rfl
      · obtain ⟨_, _, hk', hneK⟩ := hPre e h2
        rw [hHitE] at hk'; cases hk'; exact hneK rfl
    subst hDE
    exact hNoDup i tgt k v0 k v0 hi hTgtLt h0 (by simpa [tgt] using hHitE) rfl
  have hNoDup' : ∀ i j k1 v1 k2 v2, i < bkts.size → j < bkts.size →
      (bkts.set! tgt (some (k, v))).getD i none = some (k1, v1) →
      (bkts.set! tgt (some (k, v))).getD j none = some (k2, v2) → k1 = k2 → i = j := by
    intro i j k1 v1 k2 v2 hi hj h1 h2 hk
    by_cases hiE : i = tgt <;> by_cases hjE : j = tgt
    · exact hiE.trans hjE.symm
    · subst hiE; rw [hGetEq] at h1; rw [hGetNe j hj hjE] at h2
      cases h1; subst hk; exact (hKAtTgt j hj v2 h2).symm
    · subst hjE; rw [hGetNe i hi hiE] at h1; rw [hGetEq] at h2
      cases h2; subst hk; exact hKAtTgt i hi v1 h1
    · rw [hGetNe i hi hiE] at h1; rw [hGetNe j hj hjE] at h2
      exact hNoDup i j k1 v1 k2 v2 hi hj h1 h2 hk
  have hSelf : K2Map.findAux (bkts.set! tgt (some (k, v))) k bkts.size idx = some v := by
    refine findAux_eq_of_cluster hEqIff _ k v bkts.size idx d (by rw [hSz]; exact hIdx) hdLt
      (by rw [hSz]; exact hGetEq) ?_
    intro d' hd'
    rw [hSz]
    have hNe : (idx + d') % bkts.size ≠ tgt := fun heq =>
      absurd (mod_add_cancel_lt (by omega) hdLt heq) (by omega)
    rw [hGetNe _ (Nat.mod_lt _ hCap) hNe]; exact hPre d' hd'
  have hOther : ∀ q w, q ≠ k →
      K2Map.findAux bkts q bkts.size (K2Key.hashK q % bkts.size.toUInt64).toNat = some w →
      K2Map.findAux (bkts.set! tgt (some (k, v))) q bkts.size
        (K2Key.hashK q % bkts.size.toUInt64).toNat = some w := by
    intro q w hNe hF
    have hqLt := hashIdx_lt q hCap hCapB
    obtain ⟨e, he, hHitE, hPreE⟩ := findAux_exists_cluster hEqIff bkts q w bkts.size _ hqLt hF
    have hHit' : (bkts.set! tgt (some (k, v))).getD
        (((K2Key.hashK q % bkts.size.toUInt64).toNat + e) % (bkts.set! tgt (some (k, v))).size)
        none = some (q, w) := by
      rw [hSz]
      by_cases hE : ((K2Key.hashK q % bkts.size.toUInt64).toNat + e) % bkts.size = tgt
      · rw [hE] at hHitE
        rcases hEnd with hN | ⟨_, hS⟩
        · rw [hN] at hHitE; cases hHitE
        · rw [hS] at hHitE; cases hHitE; exact absurd rfl hNe
      · rw [hGetNe _ (Nat.mod_lt _ hCap) hE]; exact hHitE
    refine findAux_eq_of_cluster hEqIff _ q w bkts.size _ e (by rw [hSz]; exact hqLt) he hHit' ?_
    intro e' he'
    rw [hSz]
    by_cases hE : ((K2Key.hashK q % bkts.size.toUInt64).toNat + e') % bkts.size = tgt
    · have hP' := hPreE e' he'
      rw [hE] at hP' ⊢
      obtain ⟨_, _, hk', _⟩ := hP'
      rcases hEnd with hN | ⟨_, _⟩
      · rw [hN] at hk'; cases hk'
      · exact ⟨k, v, hGetEq, hNe.symm⟩
    · rw [hGetNe _ (Nat.mod_lt _ hCap) hE]; exact hPreE e' he'
  dsimp only
  rw [show (K2Map.putRawAux bkts k v bkts.size idx).1 = bkts.set! tgt (some (k, v)) from hP.1,
      show (K2Map.putRawAux bkts k v bkts.size idx).2 =
        (match bkts.getD tgt none with | none => true | some _ => false) from hP.2, hSz]
  refine ⟨rfl, ?_, ?_, hNoDup', hSelf, hOther, ?_⟩
  · rcases hEnd with hN | ⟨_, hS⟩
    · rw [hN]; dsimp only; simp only [↓reduceIte]; exact countP_isSome_set_some bkts hTgtLt hN (k, v)
    · rw [hS]; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact countP_isSome_set_some_of_some bkts hTgtLt hS (k, v)
  · intro i hi k' w hAt hne
    by_cases hie : i = tgt
    · subst hie; rw [hGetEq] at hAt; cases hAt; exact absurd rfl hne
    · rwa [hGetNe i hi hie] at hAt
  · intro i hi k' v' hAt
    by_cases hie : i = tgt
    · subst hie; rw [hGetEq] at hAt; cases hAt; rw [← hIdxEq]; exact hSelf
    · rw [hGetNe i hi hie] at hAt
      have hNe : k' ≠ k := fun heq => hie (hKAtTgt i hi v' (heq ▸ hAt))
      exact hOther k' v' hNe (hClean i hi k' v' hAt)

/-- Complete hash-table well-formedness invariant (`cap < 2^64`). -/
structure K2MapWF {α β : Type} [K2Key α] (m : K2Map α β) : Prop where
  cap_pos : 0 < m.buckets.size
  cap_lt : m.buckets.size < 2 ^ 64
  sz_eq : m.size = m.buckets.toList.countP Option.isSome
  nodup : ∀ i j k1 v1 k2 v2, i < m.buckets.size → j < m.buckets.size →
    m.buckets.getD i none = some (k1, v1) → m.buckets.getD j none = some (k2, v2) → k1 = k2 → i = j
  probe_clean : ∀ i < m.buckets.size, ∀ k v, m.buckets.getD i none = some (k, v) →
    m.find? k = some v

theorem k2MapWF_empty {α β : Type} [K2Key α] {cap : Nat} (hCapB : cap < 2 ^ 64) :
    K2MapWF (K2Map.empty cap : K2Map α β) where
  cap_pos := by
    unfold K2Map.empty; dsimp
    by_cases h : cap < 16
    · simp [h]
    · simp [h]; omega
  cap_lt := by
    unfold K2Map.empty; dsimp
    by_cases h : cap < 16
    · simp [h]
    · simp [h]; exact hCapB
  sz_eq := by
    unfold K2Map.empty; dsimp; rw [Array.toList_replicate, List.countP_replicate]; simp
  nodup := fun i _ _ _ _ _ _ _ h1 => by
    unfold K2Map.empty at h1; dsimp at h1; simp [Array.getD] at h1
  probe_clean := fun i _ _ _ h1 => by
    unfold K2Map.empty at h1; dsimp at h1; simp [Array.getD] at h1

private theorem k2MapWF_rehash {α β : Type} [K2Key α]
    (hEqIff : ∀ a b : α, K2Key.beqK a b = true ↔ a = b)
    {m : K2Map α β} (hWf : K2MapWF m) {newCap : Nat}
    (hGrow : m.size < newCap) (hCapB : newCap < 2 ^ 64) :
    K2MapWF (m.rehash newCap) ∧
    (m.rehash newCap).buckets.size = newCap ∧
    (m.rehash newCap).size = m.size ∧
    ∀ k v, m.find? k = some v → (m.rehash newCap).find? k = some v := by
  have hCapPos : 0 < newCap := by omega
  let step : (Array (Option (α × β)) × Nat) → Option (α × β) → (Array (Option (α × β)) × Nat) :=
    fun (acc, cnt) ent =>
      match ent with
      | none => (acc, cnt)
      | some (k, v) =>
        let idx := (K2Key.hashK k % newCap.toUInt64).toNat
        let (acc', added) := K2Map.putRawAux acc k v newCap idx
        (acc', if added then cnt + 1 else cnt)
  have hFold : ∀ (L : List (Option (α × β))) (acc0 : Array (Option (α × β))) (cnt0 : Nat),
      acc0.size = newCap →
      cnt0 = acc0.toList.countP Option.isSome →
      cnt0 + L.countP Option.isSome < newCap →
      (∀ i j k1 v1 k2 v2, i < newCap → j < newCap →
        acc0.getD i none = some (k1, v1) → acc0.getD j none = some (k2, v2) → k1 = k2 → i = j) →
      (∀ i < newCap, ∀ k v, acc0.getD i none = some (k, v) →
        K2Map.findAux acc0 k newCap (K2Key.hashK k % newCap.toUInt64).toNat = some v) →
      (∀ e ∈ L, ∀ k v, e = some (k, v) → ∀ i < newCap, ∀ w, acc0.getD i none = some (k, w) → False) →
      ((L.map (Option.map Prod.fst)).filterMap id).Nodup →
      let (acc1, cnt1) := L.foldl step (acc0, cnt0)
      K2MapWF ⟨acc1, cnt1⟩ ∧ acc1.size = newCap ∧ cnt1 = cnt0 + L.countP Option.isSome ∧
      (∀ k v, (K2Map.findAux acc0 k newCap (K2Key.hashK k % newCap.toUInt64).toNat = some v ∨
        some (k, v) ∈ L) →
        K2Map.findAux acc1 k newCap (K2Key.hashK k % newCap.toUInt64).toNat = some v) := by
    intro L; induction L with
    | nil =>
      intro acc0 cnt0 hSz hCnt _ hND hCl _ _
      refine ⟨⟨by rw [hSz]; exact hCapPos, by rw [hSz]; exact hCapB, hCnt,
        by simpa [hSz] using hND, fun i hi k v hAt => ?_⟩,
        hSz, by simp, fun k v h => h.resolve_right (by simp)⟩
      have hNC : newCap ≠ 0 := by omega
      unfold K2Map.find?; simp [hSz, hNC]
      exact hCl i (by rw [← hSz]; exact hi) k v hAt
    | cons ent rest ih =>
      intro acc0 cnt0 hSz hCnt hRoom hND hCl hDisj hKeysND
      simp only [List.foldl_cons, step]
      cases ent with
      | none =>
        have hRoom' : cnt0 + rest.countP Option.isSome < newCap := by
          simpa only [List.countP_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hRoom
        have hRec := ih acc0 cnt0 hSz hCnt hRoom' hND hCl
          (fun e he => hDisj e (List.mem_cons_of_mem _ he)) (by simpa using hKeysND)
        refine ⟨hRec.1, hRec.2.1, ?_, fun k v h => hRec.2.2.2 k v ?_⟩
        · rw [hRec.2.2.1]; simp
        · exact h.elim Or.inl (fun h2 => Or.inr ((List.mem_cons.mp h2).resolve_left (by simp)))
      | some kv =>
        rcases kv with ⟨k, v⟩
        have hIdxLt := hashIdx_lt k hCapPos hCapB
        have hAccRoom : acc0.toList.countP Option.isSome < acc0.size := by
          rw [hSz, ← hCnt]; simp only [List.countP_cons, Option.isSome_some, ↓reduceIte] at hRoom; omega
        have hP := putRawAux_insert_clean hEqIff acc0 k v (K2Key.hashK k % newCap.toUInt64).toNat
          (by rw [hSz]; exact hCapPos) (by rw [hSz]; exact hCapB) (by rw [hSz]; exact hIdxLt)
          hAccRoom (by simpa [hSz] using hND) (by simpa [hSz] using hCl) (by rw [hSz])
        simp only [hSz] at hP
        obtain ⟨hSz1, hCnt1, hBack1, hND1, hSelf1, hOther1, hCl1⟩ := hP
        have hKNotRest : k ∉ (rest.map (Option.map Prod.fst)).filterMap id := by
          simpa using (List.nodup_cons.mp hKeysND).1
        have hRestND : ((rest.map (Option.map Prod.fst)).filterMap id).Nodup :=
          (List.nodup_cons.mp hKeysND).2
        have hDisj1 : ∀ e ∈ rest, ∀ k' v', e = some (k', v') →
            ∀ i < newCap, ∀ w, (K2Map.putRawAux acc0 k v newCap
              (K2Key.hashK k % newCap.toUInt64).toNat).1.getD i none = some (k', w) → False := by
          intro e he k' v' hE i hi w hAt
          have hNe : k' ≠ k := fun heq => by
            subst heq; exact hKNotRest (List.mem_filterMap.mpr
              ⟨some k', List.mem_map.mpr ⟨some (k', v'), hE ▸ he, rfl⟩, rfl⟩)
          exact hDisj e (List.mem_cons_of_mem _ he) k' v' hE i hi w (hBack1 i hi k' w hAt hNe)
        have hAddTrue : (K2Map.putRawAux acc0 k v newCap (K2Key.hashK k % newCap.toUInt64).toNat).2 = true := by
          by_contra hF
          have hF' : (K2Map.putRawAux acc0 k v newCap (K2Key.hashK k % newCap.toUInt64).toNat).2 = false :=
            Bool.eq_false_iff.mpr hF
          rw [hF'] at hCnt1
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hCnt1
          have hNot0 := hDisj (some (k, v)) List.mem_cons_self k v rfl
          have hNoK : ∀ (b : Array (Option (α × β))) (r ix : Nat), r ≤ newCap → ix < newCap → b.size = newCap →
              (∀ i < newCap, ∀ w, b.getD i none = some (k, w) → False) →
              b.toList.countP Option.isSome < newCap →
              (∃ d < r, b.getD ((ix + d) % newCap) none = none) →
              (K2Map.putRawAux b k v r ix).2 = true := by
            intro b r; induction r with
            | zero => intro _ _ _ _ _ _ ⟨d, hd, _⟩; omega
            | succ r' ihr =>
              intro ix _ hIx hBS hNK hRm ⟨d, hd, hN⟩
              unfold K2Map.putRawAux
              cases hg : b.getD ix none with
              | none => rfl
              | some kv' =>
                rcases kv' with ⟨k', w'⟩
                have hNe' : k' ≠ k := fun heq => hNK ix hIx w' (heq ▸ hg)
                simp only [show K2Key.beqK k' k = false from
                  Bool.eq_false_iff.mpr (fun h => hNe' ((hEqIff k' k).mp h)), Bool.false_eq_true, ↓reduceIte]
                have hNxt : (if ix + 1 == b.size then 0 else ix + 1) = (ix + 1) % newCap := by
                  rw [hBS]; exact probe_step_eq_mod hIx
                rw [hNxt]
                cases d with
                | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hIx, hg] at hN; cases hN
                | succ d' =>
                  exact ihr ((ix + 1) % newCap) (by omega) (Nat.mod_lt _ hCapPos) hBS hNK hRm
                    ⟨d', by omega, by rwa [Nat.mod_add_mod, show ix + 1 + d' = ix + (d' + 1) by omega]⟩
          have hP' := exists_none_probe acc0 hAccRoom (K2Key.hashK k % newCap.toUInt64).toNat (by rw [hSz]; exact hIdxLt)
          rw [hSz] at hP'
          exact hF (hNoK acc0 newCap _ le_rfl hIdxLt hSz hNot0 (by rw [← hSz]; exact hAccRoom) hP')
        have hCntEq1 : (if (K2Map.putRawAux acc0 k v newCap (K2Key.hashK k % newCap.toUInt64).toNat).2
            then cnt0 + 1 else cnt0) =
            (K2Map.putRawAux acc0 k v newCap (K2Key.hashK k % newCap.toUInt64).toNat).1.toList.countP Option.isSome := by
          rw [hCnt1, hCnt]; split_ifs; omega
        have hRoom1 : (if (K2Map.putRawAux acc0 k v newCap (K2Key.hashK k % newCap.toUInt64).toNat).2
            then cnt0 + 1 else cnt0) + rest.countP Option.isSome < newCap := by
          simp only [List.countP_cons, Option.isSome_some, ↓reduceIte] at hRoom
          split_ifs; omega
        have hRec := ih _ _ hSz1 hCntEq1 hRoom1 (by simpa only [hSz1] using hND1)
          (by simpa only [hSz1] using hCl1) hDisj1 hRestND
        refine ⟨hRec.1, hRec.2.1, ?_, fun q w h => hRec.2.2.2 q w ?_⟩
        · rw [hRec.2.2.1, hAddTrue]; simp only [List.countP_cons, Option.isSome_some, ↓reduceIte]; omega
        · rcases h with h0 | hMem
          · by_cases hqk : q = k
            · subst hqk
              obtain ⟨d, _, hHit, _⟩ := findAux_exists_cluster hEqIff acc0 q w newCap _
                (by rw [hSz]; exact hashIdx_lt q hCapPos hCapB)
                h0
              have hSlot : acc0.getD (((K2Key.hashK q % newCap.toUInt64).toNat + d) % newCap) none = some (q, w) := by
                simpa only [hSz] using hHit
              exact absurd (hDisj _ List.mem_cons_self q v rfl _ (Nat.mod_lt _ hCapPos) w hSlot) id
            · exact Or.inl (by simpa only [hSz1] using hOther1 q w hqk h0)
          · rcases List.mem_cons.mp hMem with hEq | hR
            · cases hEq; exact Or.inl (by simpa only [hSz1] using hSelf1)
            · exact Or.inr hR
  unfold K2Map.rehash; dsimp only; rw [← Array.foldl_toList]
  have hKeysND : ((m.buckets.toList.map (Option.map Prod.fst)).filterMap id).Nodup := by
    have hMap : ∀ (L : List (Option (α × β))),
        (∀ i j k1 v1 k2 v2, ∀ (hi : i < L.length) (hj : j < L.length),
          L[i]'hi = some (k1, v1) → L[j]'hj = some (k2, v2) → k1 = k2 → i = j) →
        ((L.map (Option.map Prod.fst)).filterMap id).Nodup := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a as ih =>
        intro hND; cases a with
        | none =>
          refine ih fun i j k1 v1 k2 v2 hi hj h1 h2 hk => ?_
          have := hND (i + 1) (j + 1) k1 v1 k2 v2 (by simpa using hi) (by simpa using hj) h1 h2 hk
          omega
        | some kv =>
          rcases kv with ⟨k, v⟩
          simp only [List.map_cons, Option.map_some]
          change (k :: (as.map (Option.map Prod.fst)).filterMap id).Nodup
          refine List.nodup_cons.mpr ⟨fun hMem => ?_, ih fun i j k1 v1 k2 v2 hi hj h1 h2 hk => ?_⟩
          · obtain ⟨x, hx, hEqX⟩ := List.mem_filterMap.mp hMem
            obtain ⟨y, hy, hEqY⟩ := List.mem_map.mp hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
            cases hYv : as[j]'hj with
            | none => rw [hYv] at hEqY; simp at hEqY; subst hEqY; cases hEqX
            | some kv' =>
              rw [hYv] at hEqY; simp at hEqY; subst hEqY; simp at hEqX; subst hEqX
              have := hND 0 (j + 1) kv'.1 v kv'.1 kv'.2 (by simp) (by simp; omega) rfl hYv rfl
              omega
          · have := hND (i + 1) (j + 1) k1 v1 k2 v2 (by simpa using hi) (by simpa using hj) h1 h2 hk
            omega
    exact hMap m.buckets.toList fun i j k1 v1 k2 v2 hi hj h1 h2 hk =>
      have hi' : i < m.buckets.size := by rw [← Array.length_toList]; exact hi
      have hj' : j < m.buckets.size := by rw [← Array.length_toList]; exact hj
      hWf.nodup i j k1 v1 k2 v2 hi' hj'
        (by rw [Array.getD, dite_eq_left hi']; exact h1)
        (by rw [Array.getD, dite_eq_left hj']; exact h2) hk
  have hRepNone : ∀ i, (Array.replicate newCap (none : Option (α × β))).getD i none = none := fun i => by
    unfold Array.getD; split_ifs with h
    · exact Array.getElem_replicate h
    · rfl
  have hRes := hFold m.buckets.toList (Array.replicate newCap none) 0
    (by simp) (by simp [Array.toList_replicate, List.countP_replicate])
    (by rw [← hWf.sz_eq]; omega)
    (fun i _ _ _ _ _ _ _ h1 => by rw [hRepNone] at h1; cases h1)
    (fun i _ _ _ h1 => by rw [hRepNone] at h1; cases h1)
    (fun _ _ _ _ _ i _ _ h1 => by rw [hRepNone] at h1; cases h1)
    hKeysND
  refine ⟨hRes.1, hRes.2.1, ?_, fun k v hF => ?_⟩
  · change (m.buckets.toList.foldl step (Array.replicate newCap none, 0)).2 = m.size
    rw [hRes.2.2.1, Nat.zero_add, ← hWf.sz_eq]
  have hNE : (m.buckets.size == 0) = false := by simp only [beq_eq_false_iff_ne]; have := hWf.cap_pos; omega
  have hNC : (newCap == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  unfold K2Map.find? at hF ⊢
  simp only [hNE, Bool.false_eq_true, ↓reduceIte] at hF
  obtain ⟨d, _, hHit, _⟩ := findAux_exists_cluster hEqIff m.buckets k v m.buckets.size _
    (hashIdx_lt k hWf.cap_pos hWf.cap_lt) hF
  have hMemL : some (k, v) ∈ m.buckets.toList := by
    have hLt := Nat.mod_lt ((K2Key.hashK k % m.buckets.size.toUInt64).toNat + d) hWf.cap_pos
    have hEq : m.buckets.toList[
        ((K2Key.hashK k % m.buckets.size.toUInt64).toNat + d) % m.buckets.size]'(by rw [Array.length_toList]; exact hLt) =
        some (k, v) := by
      rw [Array.getD, dite_eq_left hLt] at hHit
      exact hHit
    rw [← hEq]; exact List.getElem_mem _
  dsimp only
  change (if ((m.buckets.toList.foldl step (Array.replicate newCap none, 0)).1.size == 0) = true then none
    else K2Map.findAux (m.buckets.toList.foldl step (Array.replicate newCap none, 0)).1 k
      (m.buckets.toList.foldl step (Array.replicate newCap none, 0)).1.size
      (K2Key.hashK k % (m.buckets.toList.foldl step (Array.replicate newCap none, 0)).1.size.toUInt64).toNat) = some v
  rw [hRes.2.1]
  simp only [hNC, Bool.false_eq_true, ↓reduceIte]
  exact hRes.2.2.2 k v (Or.inr hMemL)

theorem nkK2Map_insert_wf_find {α β : Type} [K2Key α]
    (hEqIff : ∀ a b : α, K2Key.beqK a b = true ↔ a = b)
    {m : K2Map α β} (hWf : K2MapWF m) (hRoom : m.buckets.size * 2 < 2 ^ 64)
    (k : α) (v : β) :
    K2MapWF (m.insert k v) ∧
    (m.insert k v).size ≤ m.size + 1 ∧
    (m.insert k v).find? k = some v ∧
    ∀ q w, q ≠ k → m.find? q = some w → (m.insert k v).find? q = some w := by
  unfold K2Map.insert; dsimp only
  have hPre :
      let m' := if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m
      K2MapWF m' ∧ m'.size < m'.buckets.size ∧ m'.size ≤ m.size ∧
      ∀ q w, m.find? q = some w → m'.find? q = some w := by
    by_cases hG : m.size * 2 + 1 ≥ m.buckets.size
    · simp only [hG, ↓reduceIte]
      have hSzLe : m.size ≤ m.buckets.size := by
        rw [hWf.sz_eq]; exact (List.countP_le_length).trans (by simp)
      have hGrow : m.size < max 32 (m.buckets.size * 2) := by have := hWf.cap_pos; omega
      have hBnd : max 32 (m.buckets.size * 2) < 2 ^ 64 := by omega
      obtain ⟨hW', hSz', hLe', hF'⟩ := k2MapWF_rehash hEqIff hWf hGrow hBnd
      exact ⟨hW', by omega, le_of_eq hLe', hF'⟩
    · simp only [hG, ↓reduceIte]
      exact ⟨hWf, by omega, le_rfl, fun _ _ h => h⟩
  set m' := if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m
  obtain ⟨hW', hLt', hSzLe', hKeep'⟩ := hPre
  have hIdxLt := hashIdx_lt k hW'.cap_pos hW'.cap_lt
  have hNE : (m'.buckets.size == 0) = false := by
    simp only [beq_eq_false_iff_ne]; have := hW'.cap_pos; omega
  have hP := putRawAux_insert_clean hEqIff m'.buckets k v
    (K2Key.hashK k % m'.buckets.size.toUInt64).toNat
    hW'.cap_pos hW'.cap_lt hIdxLt (by rw [← hW'.sz_eq]; exact hLt') hW'.nodup
    (fun i hi k' v' hAt => by
      have hf := hW'.probe_clean i hi k' v' hAt
      unfold K2Map.find? at hf
      simp only [hNE, Bool.false_eq_true, ↓reduceIte] at hf
      exact hf) rfl
  obtain ⟨hSz1, hCnt1, _, hND1, hSelf1, hOther1, hCl1⟩ := hP
  have hWf1 : K2MapWF ⟨(K2Map.putRawAux m'.buckets k v m'.buckets.size
      (K2Key.hashK k % m'.buckets.size.toUInt64).toNat).1,
    if (K2Map.putRawAux m'.buckets k v m'.buckets.size
      (K2Key.hashK k % m'.buckets.size.toUInt64).toNat).2 then m'.size + 1 else m'.size⟩ :=
    ⟨by dsimp only; rw [hSz1]; exact hW'.cap_pos,
     by dsimp only; rw [hSz1]; exact hW'.cap_lt,
     by dsimp only; rw [hCnt1, hW'.sz_eq]; split_ifs <;> omega,
     by dsimp only; exact hND1,
     fun i hi k' v' hAt => by
       unfold K2Map.find?; dsimp only at hi hAt ⊢
       simp only [hSz1, hNE, Bool.false_eq_true, ↓reduceIte]
       have := hCl1 i hi k' v' hAt; rwa [hSz1] at this⟩
  refine ⟨hWf1, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold K2Map.find?; simp only [hSz1, hNE, Bool.false_eq_true, ↓reduceIte]
    rwa [hSz1] at hSelf1
  · intro q w hNe hF
    have hf' := hKeep' q w hF
    unfold K2Map.find? at hf' ⊢
    simp only [hSz1, hNE, Bool.false_eq_true, ↓reduceIte] at hf' ⊢
    have := hOther1 q w hNe hf'; rwa [hSz1] at this

/-- Tight capacity bound for `K2Map.insert` (used to discharge `hRoom` in `O(1)` lines). -/
theorem nkK2Map_insert_cap_le {α β : Type} [K2Key α] {m : K2Map α β} {C : Nat}
    (hC : 32 ≤ C) (hCap : m.buckets.size ≤ max C (4 * m.size + 4)) (k : α) (v : β) :
    (m.insert k v).buckets.size ≤ max C (4 * (m.size + 1) + 4) := by
  unfold K2Map.insert; dsimp only
  have hPutSz : ∀ (b : Array (Option (α × β))) (r idx : Nat),
      (K2Map.putRawAux b k v r idx).1.size = b.size := by
    intro b r; induction r generalizing b with
    | zero => intro _; rfl
    | succ r' ih =>
      intro idx; unfold K2Map.putRawAux
      cases b.getD idx none with
      | none =>
        by_cases hLt : idx < b.size <;> simp [Array.set!, Array.setIfInBounds, hLt]
      | some _ =>
        dsimp only; split_ifs
        · by_cases hLt : idx < b.size <;> simp [Array.set!, Array.setIfInBounds, hLt]
        · exact ih b _
        · exact ih b _
  have hReSz : ∀ (nc : Nat), (m.rehash nc).buckets.size = nc := fun nc => by
    unfold K2Map.rehash; dsimp only; rw [← Array.foldl_toList]
    have hL : ∀ (L : List (Option (α × β))) (acc : Array (Option (α × β))) (c : Nat),
        acc.size = nc → (L.foldl (fun (a, cnt) ent =>
          match ent with
          | none => (a, cnt)
          | some (k', v') =>
            let idx := (K2Key.hashK k' % nc.toUInt64).toNat
            let (a', ad) := K2Map.putRawAux a k' v' nc idx
            (a', if ad then cnt + 1 else cnt)) (acc, c)).1.size = nc := by
      intro L; induction L with
      | nil => intro _ _ h; exact h
      | cons e es ih =>
        intro acc c h; simp only [List.foldl_cons]
        cases e with
        | none => exact ih acc c h
        | some kv =>
          have hP : ∀ (b : Array (Option (α × β))) (r idx : Nat),
              b.size = nc → (K2Map.putRawAux b kv.1 kv.2 r idx).1.size = nc := by
            intro b r; induction r generalizing b with
            | zero => intro _ hb; exact hb
            | succ r' ihr =>
              intro idx hb; unfold K2Map.putRawAux
              cases b.getD idx none with
              | none => by_cases hLt : idx < nc <;> simp [Array.set!, Array.setIfInBounds, hb, hLt]
              | some _ =>
                dsimp only; split_ifs
                · by_cases hLt : idx < nc <;> simp [Array.set!, Array.setIfInBounds, hb, hLt]
                · exact ihr b _ hb
                · exact ihr b _ hb
          exact ih _ _ (hP acc nc _ h)
    exact hL m.buckets.toList (Array.replicate nc none) 0 (by simp)
  rw [hPutSz]
  split_ifs with hG
  · rw [hReSz]; omega
  · omega

/-! ### `K2PoolS3WF`, `K2PoolS3Extends` & `TermS3Models` -/

structure K2PoolS3WF (pl : K2PoolS3) : Prop where
  f_wf : NKK2MapEntrySound (fun fk idx => idx < pl.fList.size ∧ pl.fList.getD idx default = fk)
    pl.fIdxMap.buckets
  b_wf : NKK2MapEntrySound (fun bk idx => idx < pl.bList.size ∧ pl.bList.getD idx default = bk)
    pl.bIdxMap.buckets

structure K2PoolS3Extends (p1 p2 : K2PoolS3) : Prop where
  f_le : p1.fList.size ≤ p2.fList.size
  f_eq : ∀ i < p1.fList.size, p2.fList.getD i default = p1.fList.getD i default
  b_le : p1.bList.size ≤ p2.bList.size
  b_eq : ∀ j < p1.bList.size, p2.bList.getD j default = p1.bList.getD j default

theorem k2PoolS3Extends_refl (p : K2PoolS3) : K2PoolS3Extends p p :=
  ⟨le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl⟩

theorem k2PoolS3Extends_trans {p1 p2 p3 : K2PoolS3}
    (h12 : K2PoolS3Extends p1 p2) (h23 : K2PoolS3Extends p2 p3) : K2PoolS3Extends p1 p3 :=
  ⟨h12.f_le.trans h23.f_le,
   fun i hi => (h23.f_eq i (lt_of_lt_of_le hi h12.f_le)).trans (h12.f_eq i hi),
   h12.b_le.trans h23.b_le,
   fun j hj => (h23.b_eq j (lt_of_lt_of_le hj h12.b_le)).trans (h12.b_eq j hj)⟩

theorem k2PoolS3_empty_wf (den : Int) : K2PoolS3WF (K2PoolS3.empty den) :=
  ⟨nkK2Map_empty_entrySound _ _, nkK2Map_empty_entrySound _ _⟩

private theorem array_push_getD_old {α : Type} [Inhabited α] (a : Array α) (x : α)
    {i : Nat} (hi : i < a.size) : (a.push x).getD i default = a.getD i default := by
  simp [Array.getD, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt hi]

private theorem array_push_getD_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x).getD a.size default = x := by
  simp [Array.getD, Array.size_push, Array.getElem_push_eq]

/-- Shifted face descriptor emitted by `TBS3.evalF`. -/
structure FaceEmitS3 where
  v0 : V301
  v1 : V301
  v2 : V301
  ft0S : Nat
  ft0O : Nat
  e0u : V301
  e0v : V301
  od0 : Int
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

/-- Shifted boundary descriptor emitted by `TBS3.evalB`. -/
structure BndEmitS3 where
  oa : V301
  ob : V301

def FaceEmitS3.shiftC (tb : BndTableS3) (d : FaceEmitS3) : Int :=
  min (tb.pv d.v0) (min (tb.pv d.v1) (tb.pv d.v2))

def FaceEmitS3.toKey (tb : BndTableS3) (d : FaceEmitS3) : FaceKey :=
  let p0 := tb.pv d.v0; let p1 := tb.pv d.v1; let p2 := tb.pv d.v2
  let e0 := tb.eLxLe d.ft0S d.ft0O d.e0u d.e0v d.od0
  let e1 := tb.eLxLe d.ft1S d.ft1O d.e1u d.e1v d.od1
  let e2 := tb.eLxLe d.ft2S d.ft2O d.e2u d.e2v d.od2
  let c := d.shiftC tb
  let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
    sortFace3S3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
  ⟨tb.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩

def BndEmitS3.shiftC (tb : BndTableS3) (d : BndEmitS3) : Int :=
  min (tb.pv d.oa) (tb.pv d.ob)

def BndEmitS3.toKey (tb : BndTableS3) (d : BndEmitS3) : BndKeyInt :=
  let pi := tb.pv d.oa; let pj := tb.pv d.ob
  let (lx, le) := tb.eLxLe 4 0 d.oa d.ob 0
  let c := d.shiftC tb
  ⟨tb.den, tb.L + c, pi - c, pj - c, lx, le,
   (tb.p1Map.find? d.oa).getD 0, (tb.p1Map.find? d.ob).getD 0,
   (tb.p2Map.find? d.oa).getD 0, (tb.p2Map.find? d.ob).getD 0,
   0, 0, false⟩

/-- Exact semantic model linking a `TermSpecS3` to emitted descriptors indexed in `pl`. -/
structure TermS3Models (tb : BndTableS3) (pl : K2PoolS3) (tm : TermSpecS3)
    (fs : List FaceEmitS3) (bs : List BndEmitS3) (piNum : Int) : Prop where
  f_len : tm.1.size = fs.length
  f_at : ∀ (i : Nat) (hi : i < fs.length),
    let idx := tm.1.getD i 0
    idx < pl.fList.size ∧ pl.fList.getD idx default = (fs[i]'hi).toKey tb
  b_len : tm.2.1.size = bs.length
  b_at : ∀ (j : Nat) (hj : j < bs.length),
    let idx := tm.2.1.getD j 0
    idx < pl.bList.size ∧ pl.bList.getD idx default = (bs[j]'hj).toKey tb
  pi_eq : tm.2.2 = piNum

theorem termS3Models_mono {tb : BndTableS3} {p1 p2 : K2PoolS3} {tm : TermSpecS3}
    {fs : List FaceEmitS3} {bs : List BndEmitS3} {piNum : Int}
    (hExt : K2PoolS3Extends p1 p2) (hM : TermS3Models tb p1 tm fs bs piNum) :
    TermS3Models tb p2 tm fs bs piNum where
  f_len := hM.f_len
  f_at i hi := by
    obtain ⟨hLt, hEq⟩ := hM.f_at i hi
    exact ⟨lt_of_lt_of_le hLt hExt.f_le, (hExt.f_eq _ hLt).trans hEq⟩
  b_len := hM.b_len
  b_at j hj := by
    obtain ⟨hLt, hEq⟩ := hM.b_at j hj
    exact ⟨lt_of_lt_of_le hLt hExt.b_le, (hExt.b_eq _ hLt).trans hEq⟩
  pi_eq := hM.pi_eq

theorem termS3Models_empty (tb : BndTableS3) (pl : K2PoolS3) (piNum : Int) :
    TermS3Models tb pl (#[], #[], piNum) [] [] piNum :=
  ⟨rfl, (fun _ hi => by cases hi), rfl, (fun _ hj => by cases hj), rfl⟩

theorem termS3Models_merge {tb : BndTableS3} {pl : K2PoolS3}
    {t1 t2 : TermSpecS3} {f1 f2 : List FaceEmitS3} {b1 b2 : List BndEmitS3} {p1 p2 : Int}
    (h1 : TermS3Models tb pl t1 f1 b1 p1) (h2 : TermS3Models tb pl t2 f2 b2 p2) :
    TermS3Models tb pl (mergeTmS3 t1 t2) (f1 ++ f2) (b1 ++ b2) (p1 + p2) where
  f_len := by simp [mergeTmS3, h1.f_len, h2.f_len]
  f_at i hi := by
    simp only [mergeTmS3, List.length_append] at hi ⊢
    by_cases hlt : i < f1.length
    · have ht : i < t1.1.size := h1.f_len.symm ▸ hlt
      have ht' : i < (t1.1 ++ t2.1).size := by simp [Array.size_append]; omega
      rw [show (t1.1 ++ t2.1).getD i 0 = t1.1.getD i 0 by
            simp only [Array.getD, ht, ht', ↓reduceDIte]
            exact Array.getElem_append_left ht,
          List.getElem_append_left hlt]
      exact h1.f_at i hlt
    · have h2lt : i - f1.length < f2.length := by omega
      have ht' : i < (t1.1 ++ t2.1).size := by simp [Array.size_append, h1.f_len, h2.f_len]; omega
      have h2t : i - f1.length < t2.1.size := h2.f_len.symm ▸ h2lt
      rw [show (t1.1 ++ t2.1).getD i 0 = t2.1.getD (i - f1.length) 0 by
            have hge : t1.1.size ≤ i := by rw [h1.f_len]; omega
            rw [Array.getD, dite_eq_left ht', Array.getD, dite_eq_left h2t]
            change (t1.1 ++ t2.1)[i]'ht' = t2.1[i - f1.length]'h2t
            rw [Array.getElem_append_right hge]; congr 1; exact congrArg (i - ·) h1.f_len,
          List.getElem_append_right (by omega)]
      exact h2.f_at (i - f1.length) h2lt
  b_len := by simp [mergeTmS3, h1.b_len, h2.b_len]
  b_at j hj := by
    simp only [mergeTmS3, List.length_append] at hj ⊢
    by_cases hlt : j < b1.length
    · have ht : j < t1.2.1.size := h1.b_len.symm ▸ hlt
      have ht' : j < (t1.2.1 ++ t2.2.1).size := by simp [Array.size_append]; omega
      rw [show (t1.2.1 ++ t2.2.1).getD j 0 = t1.2.1.getD j 0 by
            rw [Array.getD, dite_eq_left ht', Array.getD, dite_eq_left ht]
            exact Array.getElem_append_left ht,
          List.getElem_append_left hlt]
      exact h1.b_at j hlt
    · have h2lt : j - b1.length < b2.length := by omega
      have ht' : j < (t1.2.1 ++ t2.2.1).size := by simp [Array.size_append, h1.b_len, h2.b_len]; omega
      have h2t : j - b1.length < t2.2.1.size := h2.b_len.symm ▸ h2lt
      rw [show (t1.2.1 ++ t2.2.1).getD j 0 = t2.2.1.getD (j - b1.length) 0 by
            have hge : t1.2.1.size ≤ j := by rw [h1.b_len]; omega
            rw [Array.getD, dite_eq_left ht', Array.getD, dite_eq_left h2t]
            change (t1.2.1 ++ t2.2.1)[j]'ht' = t2.2.1[j - b1.length]'h2t
            rw [Array.getElem_append_right hge]; congr 1; exact congrArg (j - ·) h1.b_len,
          List.getElem_append_right (by omega)]
      exact h2.b_at (j - b1.length) h2lt
  pi_eq := by simp [mergeTmS3, h1.pi_eq, h2.pi_eq]

def TBS3Ok (tb : BndTableS3) (st : TBS3) : Prop :=
  st.collectOnly = false ∧ st.tb = tb ∧ st.modeId = tb.modeId ∧ st.den = tb.den ∧
  K2PoolS3WF st.pool

theorem evalF_spec {tb : BndTableS3} {st : TBS3} (hOk : TBS3Ok tb st) (d : FaceEmitS3) :
    let (tm, st') := st.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
      d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2
    TBS3Ok tb st' ∧ K2PoolS3Extends st.pool st'.pool ∧
    TermS3Models tb st'.pool tm [d] [] (d.shiftC tb) := by
  obtain ⟨hCol, hTb, hMode, hDen, hWf⟩ := hOk
  unfold TBS3.evalF
  simp only [hCol, Bool.false_eq_true, ↓reduceIte, hTb, hDen]
  cases hF : st.pool.fIdxMap.find? _ with
  | some idx =>
    have hHit := nkK2Map_find?_sound faceKey_beqK_eq' hWf.f_wf hF
    refine ⟨⟨hCol, hTb, hMode, hDen, hWf⟩, k2PoolS3Extends_refl st.pool, ?_⟩
    refine ⟨rfl, (fun i hi => ?_), rfl, (fun _ hj => by cases hj), rfl⟩
    have h0 : i = 0 := by simp at hi; omega
    subst h0; simp [FaceEmitS3.toKey, FaceEmitS3.shiftC, hHit]
  | none =>
    let idx := st.pool.fList.size
    let fk := d.toKey tb
    let pl' : K2PoolS3 := { st.pool with fIdxMap := st.pool.fIdxMap.insert fk idx, fList := st.pool.fList.push fk }
    have hExt : K2PoolS3Extends st.pool pl' :=
      ⟨by simp [pl', Array.size_push], fun i hi => array_push_getD_old _ _ hi, le_rfl, fun _ _ => rfl⟩
    have hWf' : K2PoolS3WF pl' :=
      ⟨nkK2Map_insert_entrySound
        (fun i k v hv => by
          obtain ⟨hLt, hEq⟩ := hWf.f_wf i k v hv
          exact ⟨lt_of_lt_of_le hLt hExt.f_le, (hExt.f_eq _ hLt).trans hEq⟩)
        ⟨by simp [pl', idx, Array.size_push], array_push_getD_eq _ _⟩,
       hWf.b_wf⟩
    dsimp only
    refine ⟨⟨rfl, rfl, hMode, rfl, hWf'⟩, hExt, ?_⟩
    refine ⟨rfl, (fun i hi => ?_), rfl, (fun _ hj => by cases hj), rfl⟩
    have h0 : i = 0 := by simp at hi; omega
    subst h0
    exact ⟨by simp [Array.size_push], by simp [FaceEmitS3.toKey, FaceEmitS3.shiftC]⟩

theorem evalF_spec_prod {tb : BndTableS3} {st : TBS3} (hOk : TBS3Ok tb st) (d : FaceEmitS3) :
    TBS3Ok tb (st.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
      d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2).2 ∧
    K2PoolS3Extends st.pool (st.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
      d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2).2.pool ∧
    TermS3Models tb (st.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
      d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2).2.pool
      (st.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
      d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2).1 [d] [] (d.shiftC tb) :=
  evalF_spec hOk d

theorem evalB_spec {tb : BndTableS3} {st : TBS3} (hOk : TBS3Ok tb st) (d : BndEmitS3) :
    let (tm, st') := st.evalB d.oa d.ob
    TBS3Ok tb st' ∧ K2PoolS3Extends st.pool st'.pool ∧
    TermS3Models tb st'.pool tm [] [d] (-d.shiftC tb) := by
  obtain ⟨hCol, hTb, hMode, hDen, hWf⟩ := hOk
  unfold TBS3.evalB
  simp only [hCol, Bool.false_eq_true, ↓reduceIte, hTb, hDen]
  cases hF : st.pool.bIdxMap.find? _ with
  | some idx =>
    have hHit := nkK2Map_find?_sound bndKeyInt_beqK_eq' hWf.b_wf hF
    refine ⟨⟨hCol, hTb, hMode, hDen, hWf⟩, k2PoolS3Extends_refl st.pool, ?_⟩
    refine ⟨rfl, (fun _ hi => by cases hi), rfl, (fun j hj => ?_), rfl⟩
    have h0 : j = 0 := by simp at hj; omega
    subst h0; simp [BndEmitS3.toKey, BndEmitS3.shiftC, hHit]
  | none =>
    let idx := st.pool.bList.size
    let bk := d.toKey tb
    let pl' : K2PoolS3 := { st.pool with bIdxMap := st.pool.bIdxMap.insert bk idx, bList := st.pool.bList.push bk }
    have hExt : K2PoolS3Extends st.pool pl' :=
      ⟨le_rfl, fun _ _ => rfl, by simp [pl', Array.size_push], fun j hj => array_push_getD_old _ _ hj⟩
    have hWf' : K2PoolS3WF pl' :=
      ⟨hWf.f_wf,
       nkK2Map_insert_entrySound
        (fun i k v hv => by
          obtain ⟨hLt, hEq⟩ := hWf.b_wf i k v hv
          exact ⟨lt_of_lt_of_le hLt hExt.b_le, (hExt.b_eq _ hLt).trans hEq⟩)
        ⟨by simp [pl', idx, Array.size_push], array_push_getD_eq _ _⟩⟩
    dsimp only
    refine ⟨⟨rfl, rfl, hMode, rfl, hWf'⟩, hExt, ?_⟩
    refine ⟨rfl, (fun _ hi => by cases hi), rfl, (fun j hj => ?_), rfl⟩
    have h0 : j = 0 := by simp at hj; omega
    subst h0
    exact ⟨by simp [Array.size_push], by simp [BndEmitS3.toKey, BndEmitS3.shiftC]⟩

theorem evalB_spec_prod {tb : BndTableS3} {st : TBS3} (hOk : TBS3Ok tb st) (d : BndEmitS3) :
    TBS3Ok tb (st.evalB d.oa d.ob).2 ∧
    K2PoolS3Extends st.pool (st.evalB d.oa d.ob).2.pool ∧
    TermS3Models tb (st.evalB d.oa d.ob).2.pool (st.evalB d.oa d.ob).1 [] [d] (-d.shiftC tb) :=
  evalB_spec hOk d

private theorem termS3Models_congr {tb : BndTableS3} {pl : K2PoolS3} {tm : TermSpecS3}
    {f1 f2 : List FaceEmitS3} {b1 b2 : List BndEmitS3} {p1 p2 : Int}
    (hf : f1 = f2) (hb : b1 = b2) (hp : p1 = p2)
    (h : TermS3Models tb pl tm f1 b1 p1) : TermS3Models tb pl tm f2 b2 p2 := by
  subst hf; subst hb; subst hp; exact h

attribute [local irreducible] TBS3.evalF TBS3.evalB K2Map.insert K2Map.rehash K2Map.putRawAux

private theorem mkSkelMetaS3_modeId (sk : SkelS3) (md : Nat) :
    (mkSkelMetaS3 sk md).modeId = md := by
  unfold mkSkelMetaS3; dsimp only
  by_cases h : (!(md == 4 || md == 5)) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

attribute [local irreducible] mkSkelMetaS3

/-! ## Section 2: Exact `buildDPGraphS3` Semantics & `buildStepS3` Monotonicity -/

def dddFaceEmits (sk : SkelS3) (m : SkelMetaS3) : List FaceEmitS3 :=
  sk.dddEdgeNbrs.toList.map fun (d0, d1, d2, f12, f20, f01) =>
    let v0 := m.dv.getD d0 default; let v1 := m.dv.getD d1 default; let v2 := m.dv.getD d2 default
    ⟨v0, v1, v2, 1, f12, v1, v2, 0, 1, f20, v2, v0, 0, 1, f01, v0, v1, 0⟩

def sddFaceEmits (sk : SkelS3) (m : SkelMetaS3) (i g : Nat) : List FaceEmitS3 :=
  let vsi := m.sv i g
  (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dvi, fd, fsv, fsu) =>
    let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
    ⟨vsi, vu, vv, 3, fd, vu, vv, 0, 3, fsv, vv, vsi, 0, 3, fsu, vsi, vu, 0⟩

def nodeIntEmits (m : SkelMetaS3) (i g : Nat) : List FaceEmitS3 × List BndEmitS3 :=
  if g ≥ 3 then
    let vsi := m.sv i g
    let mids := (List.range (g - 1)).map fun k =>
      m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
    let pairs := (List.range (g - 2)).map fun k => (mids.getD k default, mids.getD (k + 1) default)
    (pairs.map fun (oa, ob) => ⟨vsi, oa, ob, 4, 0, oa, ob, 0, 4, 4, ob, vsi, 0, 4, 4, vsi, oa, 0⟩,
     pairs.map fun (oa, ob) => ⟨oa, ob⟩)
  else ([], [])

def transEmits (sk : SkelS3) (m : SkelMetaS3) (isZMode : Bool) (i : Nat)
    (sc sn : Nat × Nat) : List FaceEmitS3 × List BndEmitS3 :=
  let K := sk.K
  let iprev := (i + K - 1) % K; let inext := (i + 1) % K
  let (gi, ti) := sc; let (gn, tn) := sn
  let vsi := m.sv i gi; let vsn := m.sv inext gn
  let oR :=
    if gi == 0 then m.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
    else if gn == 0 then m.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
    else m.o4 i (if gi ≥ 2 then 1 else 0) (if gn ≥ 2 then 1 else 0)
  let ftIn := m.ssoInnerFt.getD i 2
  let fSso : FaceEmitS3 :=
    ⟨vsi, oR, vsn, 5, if gn ≥ 1 then 4 else 5, oR, vsn, 0, 5, ftIn, vsn, vsi, 0,
     5, if gi ≥ 1 then 4 else 5, vsi, oR, 0⟩
  let (fL, bL) :=
    if gi == 1 then
      let oL :=
        if !isZMode then m.o4 iprev (Int.ofNat ti) 0
        else if m.modeId == 4 then (if ti ≤ 1 then m.o4 iprev (Int.ofNat ti) 0 else m.oWide 0 0)
        else (if ti ≤ 1 then m.o4 iprev (Int.ofNat ti) 0 else m.oWide (Int.ofNat (ti - 2)) 0)
      ([⟨vsi, oL, oR, 4, 0, oL, oR, 0, 4, 5, oR, vsi, 0, 4, 5, vsi, oL, 0⟩], [⟨oL, oR⟩])
    else if gi ≥ 2 then
      let o3l := m.o3 i (if gi ≥ 3 then 1 else 0) 0
      ([⟨vsi, o3l, oR, 4, 0, o3l, oR, 0, 4, 5, oR, vsi, 0, 4, 4, vsi, o3l, 0⟩], [⟨o3l, oR⟩])
    else ([], [])
  let (fR, bR) :=
    if gn ≥ 2 then
      let o3f := m.o3 inext 0 (if gn ≥ 3 then 1 else 0)
      ([⟨vsn, oR, o3f, 4, 0, oR, o3f, 0, 4, 4, o3f, vsn, 0, 4, 5, vsn, oR, 0⟩], [⟨oR, o3f⟩])
    else ([], [])
  let skipDss := m.isEar && (i == m.fu || i == m.fm)
  let fDss : List FaceEmitS3 :=
    if skipDss then []
    else match m.dssAtFull.getD i none with
      | none => []
      | some u =>
        let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
        let ls := sk.dssLeftIsSdd.getD u false
        let rs := sk.dssRightIsSdd.getD u false
        [⟨vsi, vsn, dvj, 2, if rs then 3 else 2, vsn, dvj, m.dssOdR.getD u 0,
          2, if ls then 3 else 2, dvj, vsi, m.dssOdL.getD u 0, 2, 5, vsi, vsn, 0⟩]
  (fSso :: fL ++ fR ++ fDss, bL ++ bR)

def earCoreEmits (sk : SkelS3) (m : SkelMetaS3) (gf gm gv : Nat) : List FaceEmitS3 :=
  let dj := m.dv.getD (sk.dssDeep.getD m.rep 0) default
  let ls := sk.dssLeftIsSdd.getD m.rep false
  let rs := sk.dssRightIsSdd.getD m.rep false
  let vsu := m.sv m.fu gf; let vsm := m.sv m.fm gm; let vsv := m.sv m.fv gv
  [⟨vsu, vsv, dj, 2, if rs then 3 else 2, vsv, dj, m.dssOdR.getD m.rep 0,
    2, if ls then 3 else 2, dj, vsu, m.dssOdL.getD m.rep 0, 2, 6, vsu, vsv, 0⟩,
   ⟨vsu, vsm, vsv, 6, 5, vsm, vsv, 0, 6, 2, vsv, vsu, 0, 6, 5, vsu, vsm, 0⟩]

def emitsPiNum (tb : BndTableS3) (basePi : Int) (fs : List FaceEmitS3) (bs : List BndEmitS3) : Int :=
  basePi + (fs.map (·.shiftC tb)).sum - (bs.map (·.shiftC tb)).sum

private theorem foldl_evalF_list {tb : BndTableS3} {α : Type}
    (mk : α → FaceEmitS3) (L : List α) (tm0 : TermSpecS3) (st0 : TBS3)
    (fs0 : List FaceEmitS3) (bs0 : List BndEmitS3) (p0 : Int)
    (hOk : TBS3Ok tb st0) (hM0 : TermS3Models tb st0.pool tm0 fs0 bs0 p0) :
    let (tm1, st1) := L.foldl (fun (tm, s) x =>
      let d := mk x
      let (tf, s') := s.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
        d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2
      (mergeTmS3 tm tf, s')) (tm0, st0)
    TBS3Ok tb st1 ∧ K2PoolS3Extends st0.pool st1.pool ∧
    TermS3Models tb st1.pool tm1 (fs0 ++ L.map mk) bs0 (p0 + ((L.map mk).map (·.shiftC tb)).sum) := by
  induction L generalizing tm0 st0 fs0 bs0 p0 with
  | nil => exact ⟨hOk, k2PoolS3Extends_refl _, termS3Models_congr (by simp) rfl (by simp) hM0⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hStep : ∀ (r : TermSpecS3 × TBS3),
        TBS3Ok tb r.2 → K2PoolS3Extends st0.pool r.2.pool →
        TermS3Models tb r.2.pool r.1 [mk x] [] ((mk x).shiftC tb) →
        let r1 := xs.foldl (fun (tm, s) x =>
          let d := mk x
          let (tf, s') := s.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
            d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2
          (mergeTmS3 tm tf, s')) (mergeTmS3 tm0 r.1, r.2)
        TBS3Ok tb r1.2 ∧ K2PoolS3Extends st0.pool r1.2.pool ∧
        TermS3Models tb r1.2.pool r1.1 (fs0 ++ (x :: xs).map mk) bs0
          (p0 + ((x :: xs).map mk |>.map (·.shiftC tb)).sum) := by
      intro r hOk1 hExt1 hMf
      have hM1 : TermS3Models tb r.2.pool (mergeTmS3 tm0 r.1) (fs0 ++ [mk x]) bs0 (p0 + (mk x).shiftC tb) :=
        termS3Models_congr rfl (List.append_nil bs0) rfl
          (termS3Models_merge (termS3Models_mono hExt1 hM0) hMf)
      have hRec := ih (mergeTmS3 tm0 r.1) r.2 (fs0 ++ [mk x]) bs0 (p0 + (mk x).shiftC tb) hOk1 hM1
      refine ⟨hRec.1, k2PoolS3Extends_trans hExt1 hRec.2.1, ?_⟩
      exact termS3Models_congr
        (by simp only [List.map_cons, List.append_assoc, List.singleton_append]) rfl
        (by simp only [List.map_cons, List.sum_cons]; ring) hRec.2.2
    obtain ⟨hOk1, hExt1, hMf⟩ := evalF_spec_prod hOk (mk x)
    exact hStep _ hOk1 hExt1 hMf

private theorem foldl_int_emits {tb : BndTableS3} (vsi : V301) (mids : List V301)
    (ks : List Nat) (tm0 : TermSpecS3) (st0 : TBS3)
    (fs0 : List FaceEmitS3) (bs0 : List BndEmitS3) (p0 : Int)
    (hOk : TBS3Ok tb st0) (hM0 : TermS3Models tb st0.pool tm0 fs0 bs0 p0) :
    let mkF := fun k =>
      let oa := mids.getD k default; let ob := mids.getD (k + 1) default
      (⟨vsi, oa, ob, 4, 0, oa, ob, 0, 4, 4, ob, vsi, 0, 4, 4, vsi, oa, 0⟩ : FaceEmitS3)
    let mkB := fun k => (⟨mids.getD k default, mids.getD (k + 1) default⟩ : BndEmitS3)
    let (tm1, st1) := ks.foldl (fun (t0, sr) k =>
      let oa := mids.getD k default; let ob := mids.getD (k + 1) default
      let (tb1, sr1) := sr.evalB oa ob
      let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
      (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (tm0, st0)
    TBS3Ok tb st1 ∧ K2PoolS3Extends st0.pool st1.pool ∧
    TermS3Models tb st1.pool tm1 (fs0 ++ ks.map mkF) (bs0 ++ ks.map mkB)
      (p0 + ((ks.map mkF).map (·.shiftC tb)).sum - ((ks.map mkB).map (·.shiftC tb)).sum) := by
  induction ks generalizing tm0 st0 fs0 bs0 p0 with
  | nil => exact ⟨hOk, k2PoolS3Extends_refl _, by simpa using hM0⟩
  | cons k rest ih =>
    intro mkF mkB
    simp only [List.foldl_cons]
    have hStep : ∀ (bRes : TermSpecS3 × TBS3),
        TBS3Ok tb bRes.2 → K2PoolS3Extends st0.pool bRes.2.pool →
        TermS3Models tb bRes.2.pool bRes.1 [] [mkB k] (-(mkB k).shiftC tb) →
        ∀ (fRes : TermSpecS3 × TBS3),
        TBS3Ok tb fRes.2 → K2PoolS3Extends bRes.2.pool fRes.2.pool →
        TermS3Models tb fRes.2.pool fRes.1 [mkF k] [] ((mkF k).shiftC tb) →
        let r1 := rest.foldl (fun (t0, sr) k =>
          let oa := mids.getD k default; let ob := mids.getD (k + 1) default
          let (tb1, sr1) := sr.evalB oa ob
          let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
          (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (mergeTmS3 tm0 (mergeTmS3 bRes.1 fRes.1), fRes.2)
        TBS3Ok tb r1.2 ∧ K2PoolS3Extends st0.pool r1.2.pool ∧
        TermS3Models tb r1.2.pool r1.1 (fs0 ++ (k :: rest).map mkF) (bs0 ++ (k :: rest).map mkB)
          (p0 + (((k :: rest).map mkF).map (·.shiftC tb)).sum - (((k :: rest).map mkB).map (·.shiftC tb)).sum) := by
      intro bRes hOk1 hExt1 hMb fRes hOk2 hExt2 hMf
      have hBF : TermS3Models tb fRes.2.pool (mergeTmS3 bRes.1 fRes.1) [mkF k] [mkB k]
          ((mkF k).shiftC tb - (mkB k).shiftC tb) :=
        termS3Models_congr (List.nil_append _) (List.append_nil _) (by ring)
          (termS3Models_merge (termS3Models_mono hExt2 hMb) hMf)
      have hExt12 := k2PoolS3Extends_trans hExt1 hExt2
      have hM1 : TermS3Models tb fRes.2.pool (mergeTmS3 tm0 (mergeTmS3 bRes.1 fRes.1))
          (fs0 ++ [mkF k]) (bs0 ++ [mkB k]) (p0 + ((mkF k).shiftC tb - (mkB k).shiftC tb)) :=
        termS3Models_merge (termS3Models_mono hExt12 hM0) hBF
      have hRec := ih (mergeTmS3 tm0 (mergeTmS3 bRes.1 fRes.1)) fRes.2
        (fs0 ++ [mkF k]) (bs0 ++ [mkB k]) (p0 + ((mkF k).shiftC tb - (mkB k).shiftC tb)) hOk2 hM1
      refine ⟨hRec.1, k2PoolS3Extends_trans hExt12 hRec.2.1, ?_⟩
      exact termS3Models_congr
        (by dsimp only [mkF]; simp only [List.map_cons, List.append_assoc, List.singleton_append])
        (by dsimp only [mkB]; simp only [List.map_cons, List.append_assoc, List.singleton_append])
        (by dsimp only [mkF, mkB]; simp only [List.map_cons, List.sum_cons]; ring) hRec.2.2
    obtain ⟨hOk1, hExt1, hMb⟩ := evalB_spec_prod hOk (mkB k)
    obtain ⟨hOk2, hExt2, hMf⟩ := evalF_spec_prod hOk1 (mkF k)
    exact hStep _ hOk1 hExt1 hMb _ hOk2 hExt2 hMf

private theorem array_foldl_push_getD {α β : Type} [Inhabited β]
    (L : List α) (arr0 : Array β) (s0 : TBS3) {tb : BndTableS3}
    (step : TBS3 → α → β × TBS3) (P : TBS3 → α → β → Prop)
    (hExt : ∀ s x, TBS3Ok tb s → TBS3Ok tb (step s x).2 ∧ K2PoolS3Extends s.pool (step s x).2.pool)
    (hP : ∀ s x, TBS3Ok tb s → P (step s x).2 x (step s x).1)
    (hPMono : ∀ s1 s2 x b, K2PoolS3Extends s1.pool s2.pool → P s1 x b → P s2 x b)
    (hOk : TBS3Ok tb s0) :
    let (arr1, s1) := L.foldl (fun (a, s) x => let (b, s') := step s x; (a.push b, s')) (arr0, s0)
    TBS3Ok tb s1 ∧ K2PoolS3Extends s0.pool s1.pool ∧ arr1.size = arr0.size + L.length ∧
    (∀ i < arr0.size, arr1.getD i default = arr0.getD i default) ∧
    (∀ (j : Nat) (hj : j < L.length), P s1 (L[j]'hj) (arr1.getD (arr0.size + j) default)) := by
  induction L generalizing arr0 s0 with
  | nil =>
    exact ⟨hOk, k2PoolS3Extends_refl _, by simp, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have ⟨hOk1, hExt1⟩ := hExt s0 x hOk
    have hPx := hP s0 x hOk
    have hRec := ih (arr0.push (step s0 x).1) (step s0 x).2 hOk1
    have hPSz : (arr0.push (step s0 x).1).size = arr0.size + 1 := Array.size_push _
    refine ⟨hRec.1, k2PoolS3Extends_trans hExt1 hRec.2.1,
      by rw [hRec.2.2.1, hPSz, List.length_cons]; omega, ?_, ?_⟩
    · intro i hi
      rw [hRec.2.2.2.1 i (by rw [hPSz]; omega), array_push_getD_old _ _ hi]
    · intro j hj; cases j with
      | zero =>
        rw [Nat.add_zero, hRec.2.2.2.1 arr0.size (by rw [hPSz]; omega), array_push_getD_eq]
        exact hPMono _ _ x _ hRec.2.1 hPx
      | succ j' =>
        have hr := hRec.2.2.2.2 j' (by simpa using hj)
        rwa [hPSz, show arr0.size + 1 + j' = arr0.size + (j' + 1) by omega] at hr

/-- `statesForModeS3` is always duplicate-free. -/
theorem statesForModeS3_nodup (isZMode : Bool) (modeId gMax : Nat) :
    (statesForModeS3 isZMode modeId gMax).Nodup := by
  have hTail : ((List.range (gMax - 1)).map fun k => (k + 2, 0)).Nodup :=
    List.nodup_range.map (fun _ _ h => by injection h with h1; omega)
  unfold statesForModeS3 statesS3
  by_cases hm4 : modeId == 4
  · simp only [hm4, ↓reduceIte]
    rw [List.nodup_append]
    exact ⟨by decide, hTail, fun a ha b hb heq => by
      subst heq; obtain ⟨k, _, hk⟩ := List.mem_map.mp hb
      simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> (injection hk with h1; omega)⟩
  · simp only [hm4, Bool.false_eq_true, ↓reduceIte]
    cases isZMode
    · simp only [Bool.not_false, ↓reduceIte, List.nodup_append]
      exact ⟨by decide, hTail, fun a ha b hb heq => by
        subst heq; obtain ⟨k, _, hk⟩ := List.mem_map.mp hb
        simp at ha; rcases ha with rfl | rfl <;> (injection hk with h1; omega)⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nodup_append]
      refine ⟨⟨by decide, by decide, fun a ha b hb heq => by
        subst heq; simp at ha hb
        rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h2⟩; cases h2⟩,
        hTail, fun a ha b hb heq => by
        subst heq; obtain ⟨k, _, hk⟩ := List.mem_map.mp hb
        simp at ha; rcases ha with ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩ <;> (injection hk with h1; omega)⟩

/-- `nextStatesS3` is always duplicate-free. -/
theorem nextStatesS3_nodup (isZMode : Bool) (modeId gMax : Nat) (sc : Nat × Nat) :
    (nextStatesS3 isZMode modeId gMax sc).Nodup := by
  have hF0 : (statesS3 false gMax).Nodup := by
    have h := statesForModeS3_nodup false 0 gMax; unfold statesForModeS3 at h; simpa using h
  have hT0 : (statesS3 true gMax).Nodup := by
    have h := statesForModeS3_nodup true 0 gMax; unfold statesForModeS3 at h; simpa using h
  unfold nextStatesS3
  cases isZMode
  · simp only [Bool.not_false, ↓reduceIte]; exact hF0.filter _
  · by_cases hm4 : modeId == 4
    · simp only [hm4, ↓reduceIte]
      have hTail : ((List.range (gMax - 1)).map fun k => (k + 2, 0)).Nodup :=
        List.nodup_range.map (fun _ _ h => by injection h with h1; omega)
      by_cases h0 : sc.1 == 0
      · simp only [h0, ↓reduceIte]
        exact List.nodup_append.mpr ⟨by decide, hTail, fun a ha b hb heq => by
          subst heq; obtain ⟨k, _, hk⟩ := List.mem_map.mp hb
          simp at ha; rcases ha with rfl | rfl <;> (injection hk with h1; omega)⟩
      · by_cases h1 : sc.1 == 1
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
          exact List.nodup_append.mpr ⟨by decide, hTail, fun a ha b hb heq => by
            subst heq; obtain ⟨k, _, hk⟩ := List.mem_map.mp hb
            simp at ha; rcases ha with rfl | rfl <;> (injection hk with h1; omega)⟩
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
          exact List.nodup_append.mpr ⟨by decide, hTail, fun a ha b hb heq => by
            subst heq; obtain ⟨k, _, hk⟩ := List.mem_map.mp hb
            simp at ha; rcases ha with rfl | rfl <;> (injection hk with h1; omega)⟩
    · simp only [hm4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : sc.1 == 0
      · simp only [h0, ↓reduceIte]; exact hT0.filter _
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hT0.filter _

private theorem statesForModeS3_len_le (isZMode : Bool) (modeId gMax : Nat) :
    (statesForModeS3 isZMode modeId gMax).length ≤ gMax + 8 := by
  unfold statesForModeS3 statesS3
  by_cases hm4 : modeId == 4
  · simp [hm4]; omega
  · cases isZMode <;> simp [hm4] <;> omega

private theorem nextStatesS3_len_le (isZMode : Bool) (modeId gMax : Nat) (sc : Nat × Nat) :
    (nextStatesS3 isZMode modeId gMax sc).length ≤ gMax + 8 := by
  have hF0 : (statesS3 false gMax).length ≤ gMax + 8 := by
    have h := statesForModeS3_len_le false 0 gMax; unfold statesForModeS3 at h; simpa using h
  have hT0 : (statesS3 true gMax).length ≤ gMax + 8 := by
    have h := statesForModeS3_len_le true 0 gMax; unfold statesForModeS3 at h; simpa using h
  unfold nextStatesS3
  cases isZMode
  · simp only [Bool.not_false, ↓reduceIte]; exact (List.length_filter_le _ _).trans hF0
  · by_cases hm4 : modeId == 4
    · simp only [hm4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : sc.1 == 0
      · simp only [h0, ↓reduceIte]; simp; omega
      · by_cases h1 : sc.1 == 1
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; simp; omega
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; simp; omega
    · simp only [hm4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : sc.1 == 0
      · simp only [h0, ↓reduceIte]; exact (List.length_filter_le _ _).trans hT0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact (List.length_filter_le _ _).trans hT0

private theorem transKey_inj {sc sn sc' sn' : Nat × Nat}
    (h : (#[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] : Array Int) =
      #[Int.ofNat sc'.1, Int.ofNat sc'.2, Int.ofNat sn'.1, Int.ofNat sn'.2]) :
    sc = sc' ∧ sn = sn' := by
  have h0 := congrArg (fun a : Array Int => a.getD 0 0) h
  have h1 := congrArg (fun a : Array Int => a.getD 1 0) h
  have h2 := congrArg (fun a : Array Int => a.getD 2 0) h
  have h3 := congrArg (fun a : Array Int => a.getD 3 0) h
  simp [Array.getD] at h0 h1 h2 h3
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

/-- Helper folding `transW` insertions across `(sc, sn)` while preserving exact `find?` lookup. -/
private theorem foldl_trans_inner {tb : BndTableS3} {sk : SkelS3} {m : SkelMetaS3}
    {isZMode : Bool} {i gMax : Nat} {sc : Nat × Nat}
    (hM : m = mkSkelMetaS3 sk tb.modeId)
    (sns : List (Nat × Nat)) (mp0 : K2Map (Array Int) TermSpecS3) (s0 : TBS3) (bud : Nat)
    (hOk : TBS3Ok tb s0) (hMpWf : K2MapWF mp0)
    (hSzB : mp0.size ≤ bud)
    (hCap : mp0.buckets.size ≤ max 128 (4 * bud + 4))
    (hRoom : (bud + sns.length) * 8 + 256 < 2 ^ 64)
    (hSkip : ∀ sn ∈ sns, !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = true)
    (hND : sns.Nodup) :
    let step := fun (m1, sB) sn =>
      if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB)
      else
        let vsi := m.sv i sc.1; let vsn := m.sv ((i + 1) % sk.K) sn.1
        let oR := if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
          else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
          else m.o4 i (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)
        let ftIn := m.ssoInnerFt.getD i 2
        let (tSso, s1) := sB.evalF vsi oR vsn 5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0
          5 ftIn vsn vsi 0 5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0
        let (tFlapL, s2) :=
          if sc.1 == 1 then
            let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
              else if s1.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
              else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
            let (tb1, sa) := s1.evalB oL oR
            let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
            (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
          else if sc.1 ≥ 2 then
            let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
            let (tb1, sa) := s1.evalB o3l oR
            let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
            (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
          else (tSso, s1)
        let (tFlap, s3) :=
          if sn.1 ≥ 2 then
            let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
            let (tb1, sa) := s2.evalB oR o3f
            let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
            (mergeTmS3 tFlapL (mergeTmS3 tb1 tf1), sb)
          else (tFlapL, s2)
        let (tTot, s4) :=
          if m.isEar && (i == m.fu || i == m.fm) then (tFlap, s3)
          else match m.dssAtFull.getD i none with
            | none => (tFlap, s3)
            | some u =>
              let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
              let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
              let (tf, sa) := s3.evalF vsi vsn dvj 2 (if rs then 3 else 2) vsn dvj (m.dssOdR.getD u 0)
                2 (if ls then 3 else 2) dvj vsi (m.dssOdL.getD u 0) 2 5 vsi vsn 0
              (mergeTmS3 tFlap tf, sa)
        (m1.insert #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot, s4)
    let (mp1, s1) := sns.foldl step (mp0, s0)
    TBS3Ok tb s1 ∧ K2PoolS3Extends s0.pool s1.pool ∧ K2MapWF mp1 ∧
    mp1.size ≤ bud + sns.length ∧ mp1.buckets.size ≤ max 128 (4 * (bud + sns.length) + 4) ∧
    (∀ k v, (∀ sn ∈ sns, k ≠ #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]) →
      mp0.find? k = some v → mp1.find? k = some v) ∧
    (∀ sn ∈ sns, ∃ tm,
      mp1.find? #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] = some tm ∧
      let em := transEmits sk m isZMode i sc sn
      TermS3Models tb s1.pool tm em.1 em.2 (emitsPiNum tb 0 em.1 em.2)) := by
  let _ := hM; let _ := gMax
  induction sns generalizing mp0 s0 bud with
  | nil =>
    exact ⟨hOk, k2PoolS3Extends_refl _, hMpWf, by simp; omega, by simpa using hCap, fun _ _ _ h => h, fun _ h => by cases h⟩
  | cons sn rest ih =>
    intro step
    simp only [List.foldl_cons]
    have hNoSk : (m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = false :=
      Bool.eq_false_iff.mpr fun h => by have := hSkip sn List.mem_cons_self; rw [h] at this; cases this
    have hNotInRest : ∀ sn' ∈ rest,
        #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] ≠
        #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn'.1, Int.ofNat sn'.2] := by
      intro sn' hM' hEq; have := (transKey_inj hEq).2; subst this
      exact (List.nodup_cons.mp hND).1 hM'
    -- Evaluate one `(sc, sn)` transition cleanly
    let vsi := m.sv i sc.1; let vsn := m.sv ((i + 1) % sk.K) sn.1
    let oR := if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
      else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
      else m.o4 i (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)
    let fSso : FaceEmitS3 := ⟨vsi, oR, vsn, 5, if sn.1 ≥ 1 then 4 else 5, oR, vsn, 0,
      5, m.ssoInnerFt.getD i 2, vsn, vsi, 0, 5, if sc.1 ≥ 1 then 4 else 5, vsi, oR, 0⟩
    have hEvalBF : ∀ (s : TBS3) (t : TermSpecS3) (fs : List FaceEmitS3) (bs : List BndEmitS3)
        (b : BndEmitS3) (f : FaceEmitS3),
        TBS3Ok tb s → TermS3Models tb s.pool t fs bs (emitsPiNum tb 0 fs bs) →
        let rB := s.evalB b.oa b.ob
        let rF := rB.2.evalF f.v0 f.v1 f.v2 f.ft0S f.ft0O f.e0u f.e0v f.od0
          f.ft1S f.ft1O f.e1u f.e1v f.od1 f.ft2S f.ft2O f.e2u f.e2v f.od2
        TBS3Ok tb rF.2 ∧ K2PoolS3Extends s.pool rF.2.pool ∧
        TermS3Models tb rF.2.pool (mergeTmS3 t (mergeTmS3 rB.1 rF.1))
          (fs ++ [f]) (bs ++ [b]) (emitsPiNum tb 0 (fs ++ [f]) (bs ++ [b])) := by
      intro s t fs bs b f hOs hMs
      obtain ⟨hBOk, hBExt, hBM⟩ := evalB_spec_prod hOs b
      obtain ⟨hFOk, hFExt, hFM⟩ := evalF_spec_prod hBOk f
      have hE12 := k2PoolS3Extends_trans hBExt hFExt
      exact ⟨hFOk, hE12, termS3Models_congr rfl rfl (by unfold emitsPiNum; simp; ring)
        (termS3Models_merge (termS3Models_mono hE12 hMs)
          (termS3Models_congr (List.nil_append _) (List.append_nil _) rfl
            (termS3Models_merge (termS3Models_mono hFExt hBM) hFM)))⟩
    have hSso := evalF_spec_prod hOk fSso
    set rSso := s0.evalF fSso.v0 fSso.v1 fSso.v2 fSso.ft0S fSso.ft0O fSso.e0u fSso.e0v fSso.od0
      fSso.ft1S fSso.ft1O fSso.e1u fSso.e1v fSso.od1 fSso.ft2S fSso.ft2O fSso.e2u fSso.e2v fSso.od2
    have hMode1 : rSso.2.modeId = m.modeId := by
      rw [hSso.1.2.2.1, hM, mkSkelMetaS3_modeId]
    let fLbL : List FaceEmitS3 × List BndEmitS3 :=
      if sc.1 == 1 then
        let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
          else if m.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
          else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
        ([⟨vsi, oL, oR, 4, 0, oL, oR, 0, 4, 5, oR, vsi, 0, 4, 5, vsi, oL, 0⟩], [⟨oL, oR⟩])
      else if sc.1 ≥ 2 then
        let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
        ([⟨vsi, o3l, oR, 4, 0, o3l, oR, 0, 4, 5, oR, vsi, 0, 4, 4, vsi, o3l, 0⟩], [⟨o3l, oR⟩])
      else ([], [])
    have hStepL : ∀ (s1 : TBS3) (t1 : TermSpecS3), TBS3Ok tb s1 →
        TermS3Models tb s1.pool t1 [fSso] [] (fSso.shiftC tb) →
        let res :=
          if sc.1 == 1 then
            let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
              else if s1.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
              else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
            let (tb1, sa) := s1.evalB oL oR
            let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
            (mergeTmS3 t1 (mergeTmS3 tb1 tf1), sb)
          else if sc.1 ≥ 2 then
            let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
            let (tb1, sa) := s1.evalB o3l oR
            let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
            (mergeTmS3 t1 (mergeTmS3 tb1 tf1), sb)
          else (t1, s1)
        TBS3Ok tb res.2 ∧ K2PoolS3Extends s1.pool res.2.pool ∧
        TermS3Models tb res.2.pool res.1 (fSso :: fLbL.1) fLbL.2
          (emitsPiNum tb 0 (fSso :: fLbL.1) fLbL.2) := by
      intro s1 t1 hO1 hM1
      have hMd : s1.modeId = m.modeId := by
        rw [hO1.2.2.1, hM, mkSkelMetaS3_modeId]
      have hM1' : TermS3Models tb s1.pool t1 [fSso] [] (emitsPiNum tb 0 [fSso] []) :=
        termS3Models_congr rfl rfl (by unfold emitsPiNum; simp) hM1
      by_cases h1 : sc.1 = 1
      · simp only [fLbL, h1, beq_self_eq_true, ↓reduceIte, hMd]
        exact hEvalBF s1 t1 [fSso] [] ⟨_, oR⟩ ⟨vsi, _, oR, 4, 0, _, oR, 0, 4, 5, oR, vsi, 0, 4, 5, vsi, _, 0⟩ hO1 hM1'
      · by_cases h2 : sc.1 ≥ 2
        · simp only [fLbL, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2]
          exact hEvalBF s1 t1 [fSso] [] ⟨_, oR⟩ ⟨vsi, _, oR, 4, 0, _, oR, 0, 4, 5, oR, vsi, 0, 4, 4, vsi, _, 0⟩ hO1 hM1'
        · simp only [fLbL, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2]
          exact ⟨hO1, k2PoolS3Extends_refl _, hM1'⟩
    have hL := hStepL rSso.2 rSso.1 hSso.1 hSso.2.2
    set rL := if sc.1 == 1 then
        let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
          else if rSso.2.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
          else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
        let (tb1, sa) := rSso.2.evalB oL oR
        let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
        (mergeTmS3 rSso.1 (mergeTmS3 tb1 tf1), sb)
      else if sc.1 ≥ 2 then
        let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
        let (tb1, sa) := rSso.2.evalB o3l oR
        let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
        (mergeTmS3 rSso.1 (mergeTmS3 tb1 tf1), sb)
      else (rSso.1, rSso.2)
    let fRbR : List FaceEmitS3 × List BndEmitS3 :=
      if sn.1 ≥ 2 then
        let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
        ([⟨vsn, oR, o3f, 4, 0, oR, o3f, 0, 4, 4, o3f, vsn, 0, 4, 5, vsn, oR, 0⟩], [⟨oR, o3f⟩])
      else ([], [])
    have hR : let res :=
        if sn.1 ≥ 2 then
          let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
          let (tb1, sa) := rL.2.evalB oR o3f
          let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
          (mergeTmS3 rL.1 (mergeTmS3 tb1 tf1), sb)
        else (rL.1, rL.2)
      TBS3Ok tb res.2 ∧ K2PoolS3Extends rL.2.pool res.2.pool ∧
      TermS3Models tb res.2.pool res.1 ((fSso :: fLbL.1) ++ fRbR.1) (fLbL.2 ++ fRbR.2)
        (emitsPiNum tb 0 ((fSso :: fLbL.1) ++ fRbR.1) (fLbL.2 ++ fRbR.2)) := by
      by_cases h2 : sn.1 ≥ 2
      · simp only [fRbR, h2, ↓reduceIte]
        set o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
        obtain ⟨hBOk, hBExt, hBM⟩ := evalB_spec_prod hL.1 ⟨oR, o3f⟩
        obtain ⟨hFOk, hFExt, hFM⟩ := evalF_spec_prod hBOk ⟨vsn, oR, o3f, 4, 0, oR, o3f, 0, 4, 4, o3f, vsn, 0, 4, 5, vsn, oR, 0⟩
        have hE12 := k2PoolS3Extends_trans hBExt hFExt
        refine ⟨hFOk, hE12, termS3Models_congr rfl rfl (by unfold emitsPiNum; simp; ring)
          (termS3Models_merge (termS3Models_mono hE12 hL.2.2)
            (termS3Models_congr (List.nil_append _) (List.append_nil _) rfl
              (termS3Models_merge (termS3Models_mono hFExt hBM) hFM)))⟩
      · simp only [fRbR, h2, ↓reduceIte, List.append_nil]
        exact ⟨hL.1, k2PoolS3Extends_refl _, hL.2.2⟩
    set rR := if sn.1 ≥ 2 then
        let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
        let (tb1, sa) := rL.2.evalB oR o3f
        let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
        (mergeTmS3 rL.1 (mergeTmS3 tb1 tf1), sb)
      else (rL.1, rL.2)
    let fDss : List FaceEmitS3 :=
      if m.isEar && (i == m.fu || i == m.fm) then []
      else match m.dssAtFull.getD i none with
        | none => []
        | some u =>
          let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
          let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
          [⟨vsi, vsn, dvj, 2, if rs then 3 else 2, vsn, dvj, m.dssOdR.getD u 0,
            2, if ls then 3 else 2, dvj, vsi, m.dssOdL.getD u 0, 2, 5, vsi, vsn, 0⟩]
    have hD : let res :=
        if m.isEar && (i == m.fu || i == m.fm) then (rR.1, rR.2)
        else match m.dssAtFull.getD i none with
          | none => (rR.1, rR.2)
          | some u =>
            let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
            let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
            let (tf, sa) := rR.2.evalF vsi vsn dvj 2 (if rs then 3 else 2) vsn dvj (m.dssOdR.getD u 0)
              2 (if ls then 3 else 2) dvj vsi (m.dssOdL.getD u 0) 2 5 vsi vsn 0
            (mergeTmS3 rR.1 tf, sa)
      TBS3Ok tb res.2 ∧ K2PoolS3Extends rR.2.pool res.2.pool ∧
      TermS3Models tb res.2.pool res.1 (((fSso :: fLbL.1) ++ fRbR.1) ++ fDss) (fLbL.2 ++ fRbR.2)
        (emitsPiNum tb 0 (((fSso :: fLbL.1) ++ fRbR.1) ++ fDss) (fLbL.2 ++ fRbR.2)) := by
      by_cases hSk : (m.isEar && (i == m.fu || i == m.fm)) = true
      · simp only [fDss, hSk, ↓reduceIte, List.append_nil]
        exact ⟨hR.1, k2PoolS3Extends_refl _, hR.2.2⟩
      · simp only [fDss, hSk, Bool.false_eq_true, ↓reduceIte]
        cases hDu : m.dssAtFull.getD i none with
        | none =>
          simp only [List.append_nil]; exact ⟨hR.1, k2PoolS3Extends_refl _, hR.2.2⟩
        | some u =>
          dsimp only
          obtain ⟨hFOk, hFExt, hFM⟩ := evalF_spec_prod hR.1 ⟨vsi, vsn, m.dv.getD (sk.dssDeep.getD u 0) default,
            2, if sk.dssRightIsSdd.getD u false then 3 else 2, vsn, m.dv.getD (sk.dssDeep.getD u 0) default,
            m.dssOdR.getD u 0, 2, if sk.dssLeftIsSdd.getD u false then 3 else 2,
            m.dv.getD (sk.dssDeep.getD u 0) default, vsi, m.dssOdL.getD u 0, 2, 5, vsi, vsn, 0⟩
          refine ⟨hFOk, hFExt, termS3Models_congr rfl (List.append_nil _) (by unfold emitsPiNum; simp; ring)
            (termS3Models_merge (termS3Models_mono hFExt hR.2.2) hFM)⟩
    set tTot := (if m.isEar && (i == m.fu || i == m.fm) then (rR.1, rR.2)
         else match m.dssAtFull.getD i none with
           | none => (rR.1, rR.2)
           | some u =>
             let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
             let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
             let (tf, sa) := rR.2.evalF vsi vsn dvj 2 (if rs then 3 else 2) vsn dvj (m.dssOdR.getD u 0)
               2 (if ls then 3 else 2) dvj vsi (m.dssOdL.getD u 0) 2 5 vsi vsn 0
             (mergeTmS3 rR.1 tf, sa))
    have hStepEq : step (mp0, s0) sn =
        (mp0.insert #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot.1, tTot.2) := by
      dsimp only [step]; rw [hNoSk]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hStepEq]
    have hCapRoom : mp0.buckets.size * 2 < 2 ^ 64 := by
      have : mp0.buckets.size ≤ 4 * bud + 128 := by omega
      simp only [List.length_cons] at hRoom; omega
    obtain ⟨hMp1Wf, hMp1Sz, hMp1Self, hMp1Other⟩ :=
      nkK2Map_insert_wf_find arrayInt_beqK_iff hMpWf hCapRoom
        #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot.1
    have hMp1Cap : (mp0.insert #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot.1).buckets.size ≤
        max 128 (4 * (bud + 1) + 4) := by
      unfold K2Map.insert; dsimp only
      have hP' : ∀ (b : Array (Option (Array Int × TermSpecS3))) (r ix : Nat),
          (K2Map.putRawAux b #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot.1 r ix).1.size = b.size := by
        intro b r; induction r generalizing b with
        | zero => intro _; unfold K2Map.putRawAux; rfl
        | succ r' ihr =>
          intro ix; unfold K2Map.putRawAux; cases b.getD ix none with
          | none => by_cases hl : ix < b.size <;> simp [Array.set!, Array.setIfInBounds, hl]
          | some _ =>
            dsimp only; split_ifs
            · by_cases hl : ix < b.size <;> simp [Array.set!, Array.setIfInBounds, hl]
            · exact ihr b _
            · exact ihr b _
      rw [hP']
      by_cases hR : mp0.size * 2 + 1 ≥ mp0.buckets.size
      · simp only [hR, ↓reduceIte]
        have hRe := k2MapWF_rehash arrayInt_beqK_iff hMpWf
          (show mp0.size < max 32 (mp0.buckets.size * 2) by
            have : mp0.size ≤ mp0.buckets.size := by rw [hMpWf.sz_eq]; exact List.countP_le_length.trans (by simp)
            omega) (by omega)
        rw [hRe.2.1]; omega
      · simp only [hR, ↓reduceIte]; omega
    have hEAll := k2PoolS3Extends_trans hSso.2.1 (k2PoolS3Extends_trans hL.2.1 (k2PoolS3Extends_trans hR.2.1 hD.2.1))
    have hRec := ih _ _ (bud + 1) hD.1 hMp1Wf (by omega) hMp1Cap
      (by simp only [List.length_cons] at hRoom; omega)
      (fun sn' hM' => hSkip sn' (List.mem_cons_of_mem _ hM'))
      (List.nodup_cons.mp hND).2
    refine ⟨hRec.1, k2PoolS3Extends_trans hEAll hRec.2.1, hRec.2.2.1,
      hRec.2.2.2.1.trans (by simp only [List.length_cons]; omega),
      hRec.2.2.2.2.1.trans (Nat.max_le.mpr ⟨le_max_left _ _, le_trans (by simp only [List.length_cons]; omega) (le_max_right _ _)⟩), ?_, ?_⟩
    · intro k v hNe hF
      exact hRec.2.2.2.2.2.1 k v (fun sn' hM' => hNe sn' (List.mem_cons_of_mem _ hM'))
        (hMp1Other k v (hNe sn List.mem_cons_self) hF)
    · intro sn' hM'
      rcases List.mem_cons.mp hM' with rfl | hInR
      · refine ⟨_, hRec.2.2.2.2.2.1 _ _ hNotInRest hMp1Self, ?_⟩
        exact termS3Models_mono hRec.2.1 hD.2.2
      · exact hRec.2.2.2.2.2.2 sn' hInR

private theorem foldl_collect_false (L : List Nat) (f : Nat → V301) (st0 : TBS3)
    (hCol : st0.collectOnly = false) :
    L.foldl (fun s dj => if s.collectOnly then { s with coll := s.coll.addV (f dj) } else s) st0 = st0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, hCol, Bool.false_eq_true, ↓reduceIte]; exact ih

set_option maxHeartbeats 800000 in
/-- Master semantic specification of `buildDPGraphS3` (`collectOnly = false`). -/
theorem buildDPGraphS3_spec {tb : BndTableS3} {sk : SkelS3} {gMax : Nat} {isZMode : Bool}
    {st0 : TBS3} (hOk : TBS3Ok tb st0) (hGMaxB : gMax < 2 ^ 16) :
    let m := mkSkelMetaS3 sk tb.modeId
    let res := buildDPGraphS3 sk gMax isZMode st0
    res.2.1 = statesForModeS3 isZMode tb.modeId gMax ∧
    TBS3Ok tb res.2.2.2.2.2 ∧
    K2PoolS3Extends st0.pool res.2.2.2.2.2.pool ∧
    TermS3Models tb res.2.2.2.2.2.pool res.1 (dddFaceEmits sk m) []
      (emitsPiNum tb (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum)
        (dddFaceEmits sk m) []) ∧
    (∀ i < sk.K, ∀ g ≤ gMax, (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) ≤ g →
      ∃ tm, (res.2.2.1.getD i #[]).getD g none = some tm ∧
        let ie := nodeIntEmits m i g
        TermS3Models tb res.2.2.2.2.2.pool tm (sddFaceEmits sk m i g ++ ie.1) ie.2
          (emitsPiNum tb (-2 * tb.pv (m.sv i g)) (sddFaceEmits sk m i g ++ ie.1) ie.2)) ∧
    (∀ i < sk.K, ∀ sc ∈ statesForModeS3 isZMode tb.modeId gMax,
      ∀ sn ∈ nextStatesS3 isZMode tb.modeId gMax sc,
      !(m.isEar && i == m.fm && sc.1 == 0) = true →
      !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = true →
      ∃ tm, (res.2.2.2.1.getD i (K2Map.empty 4)).find?
        #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] = some tm ∧
        let te := transEmits sk m isZMode i sc sn
        TermS3Models tb res.2.2.2.2.2.pool tm te.1 te.2 (emitsPiNum tb 0 te.1 te.2)) := by
  intro m res
  have hCol0 : st0.collectOnly = false := hOk.1
  have hTb0 : st0.tb = tb := hOk.2.1
  have hMd0 : st0.modeId = tb.modeId := hOk.2.2.1
  have hDen0 : st0.den = tb.den := hOk.2.2.2.1
  dsimp only [res]
  unfold buildDPGraphS3
  simp only [hMd0, ← Array.foldl_toList, foldl_collect_false _ _ _ hCol0, hCol0, hTb0, Bool.false_eq_true, ↓reduceIte]
  -- Fixed term
  have hSt1Eq : (List.range sk.d).foldl (fun s _ => s) st0 = st0 := by
    have hId : ∀ (L : List Nat), L.foldl (fun s _ => s) st0 = st0 := fun L => by
      induction L with | nil => rfl | cons _ _ ih => exact ih
    exact hId _
  have hFixPi : -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (m.dv.getD dj default)) 0 =
      -2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum := by
    congr 1
    have hF : ∀ (L : List Nat) (a : Int),
        L.foldl (fun acc dj => acc + 2 * tb.pv (m.dv.getD dj default)) a =
        a + (L.map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum := by
      intro L; induction L with
      | nil => intro a; simp
      | cons x xs ih => intro a; rw [List.foldl_cons, ih]; simp only [List.map_cons, List.sum_cons]; ring
    simpa using hF (List.range sk.d) 0
  have hFixRes := foldl_evalF_list
    (fun (d0, d1, d2, f12, f20, f01) =>
      let v0 := m.dv.getD d0 default; let v1 := m.dv.getD d1 default; let v2 := m.dv.getD d2 default
      (⟨v0, v1, v2, 1, f12, v1, v2, 0, 1, f20, v2, v0, 0, 1, f01, v0, v1, 0⟩ : FaceEmitS3))
    sk.dddEdgeNbrs.toList (#[], #[], -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (m.dv.getD dj default)) 0)
    st0 [] [] _ hOk (termS3Models_empty tb st0.pool _)
  let fixPair := sk.dddEdgeNbrs.toList.foldl (fun (tm, s) (d0, d1, d2, f12, f20, f01) =>
    let v0 := m.dv.getD d0 default; let v1 := m.dv.getD d1 default; let v2 := m.dv.getD d2 default
    let (tf, s') := s.evalF v0 v1 v2 1 f12 v1 v2 0 1 f20 v2 v0 0 1 f01 v0 v1 0
    (mergeTmS3 tm tf, s'))
    ((#[], #[], -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (m.dv.getD dj default)) 0), st0)
  have hFixM : TermS3Models tb fixPair.2.pool fixPair.1 (dddFaceEmits sk m) []
      (emitsPiNum tb (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum)
        (dddFaceEmits sk m) []) :=
    termS3Models_congr (by unfold dddFaceEmits; simp) rfl
      (by unfold emitsPiNum dddFaceEmits; rw [hFixPi]; simp) hFixRes.2.2
  -- Node terms
  let nodeRowStep (i : Nat) (sx : TBS3) (g : Nat) : Option TermSpecS3 × TBS3 :=
    let gStart := if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)
    if g < gStart then (none, sx)
    else
      let vsi := m.sv i g
      let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
      let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
      let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).toList.foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
        let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
        let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
        (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
      let (t2, sz) := if g ≥ 3 then
          let mids := (List.range (g - 1)).map fun k =>
            m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
          (List.range (g - 2)).foldl (fun (t0, sr) k =>
            let oa := mids.getD k default; let ob := mids.getD (k + 1) default
            let (tb1, sr1) := sr.evalB oa ob
            let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
            (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
        else (t1, sy)
      (some t2, sz)
  have hRowSpec (i : Nat) (sx : TBS3) (g : Nat) (hOx : TBS3Ok tb sx) :
      TBS3Ok tb (nodeRowStep i sx g).2 ∧ K2PoolS3Extends sx.pool (nodeRowStep i sx g).2.pool ∧
      (∀ _ : (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) ≤ g,
        ∃ tm, (nodeRowStep i sx g).1 = some tm ∧
          let ie := nodeIntEmits m i g
          TermS3Models tb (nodeRowStep i sx g).2.pool tm (sddFaceEmits sk m i g ++ ie.1) ie.2
            (emitsPiNum tb (-2 * tb.pv (m.sv i g)) (sddFaceEmits sk m i g ++ ie.1) ie.2)) := by
    dsimp only [nodeRowStep]
    by_cases hg : g < (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1))
    · simp only [hg, ↓reduceIte]; exact ⟨hOx, k2PoolS3Extends_refl _, fun hge => by omega⟩
    · simp only [hg, ↓reduceIte, hOx.1, hOx.2.1, Bool.false_eq_true]
      have hSdd := foldl_evalF_list
        (fun (du, dvi, fd, fsv, fsu) =>
          (⟨m.sv i g, m.dv.getD du default, m.dv.getD dvi default,
            3, fd, m.dv.getD du default, m.dv.getD dvi default, 0,
            3, fsv, m.dv.getD dvi default, m.sv i g, 0,
            3, fsu, m.sv i g, m.dv.getD du default, 0⟩ : FaceEmitS3))
        (sk.sddEdgeNbrs.getD i #[]).toList (#[], #[], -2 * tb.pv (m.sv i g)) sx [] [] _ hOx
        (termS3Models_empty tb sx.pool _)
      let rS := (sk.sddEdgeNbrs.getD i #[]).toList.foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
        let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
        let (tf, sr') := sr.evalF (m.sv i g) vu vv 3 fd vu vv 0 3 fsv vv (m.sv i g) 0 3 fsu (m.sv i g) vu 0
        (mergeTmS3 t0 tf, sr')) ((#[], #[], -2 * tb.pv (m.sv i g)), sx)
      by_cases hg3 : g ≥ 3
      · simp only [hg3, ↓reduceIte]
        have hInt := foldl_int_emits (m.sv i g)
          ((List.range (g - 1)).map fun k => m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0))
          (List.range (g - 2)) rS.1 rS.2 (sddFaceEmits sk m i g) []
          (-2 * tb.pv (m.sv i g) + ((sddFaceEmits sk m i g).map (·.shiftC tb)).sum)
          hSdd.1 (termS3Models_congr (by unfold sddFaceEmits; simp) rfl (by unfold sddFaceEmits; simp) hSdd.2.2)
        refine ⟨hInt.1, k2PoolS3Extends_trans hSdd.2.1 hInt.2.1, fun _ => ⟨_, rfl, ?_⟩⟩
        exact termS3Models_congr
          (by unfold nodeIntEmits; simp only [hg3, ↓reduceIte, List.map_map, Function.comp_def])
          (by unfold nodeIntEmits; simp only [hg3, ↓reduceIte, List.nil_append, List.map_map, Function.comp_def])
          (by unfold emitsPiNum nodeIntEmits; simp only [hg3, ↓reduceIte, List.map_append, List.sum_append, List.map_map, Function.comp_def]; ring)
          hInt.2.2
      · simp only [hg3, ↓reduceIte]
        refine ⟨hSdd.1, hSdd.2.1, fun _ => ⟨_, rfl, ?_⟩⟩
        exact termS3Models_congr
          (by unfold sddFaceEmits nodeIntEmits; simp only [hg3, ↓reduceIte, List.append_nil, List.nil_append])
          (by unfold nodeIntEmits; simp only [hg3, ↓reduceIte])
          (by unfold emitsPiNum sddFaceEmits nodeIntEmits; simp only [hg3, ↓reduceIte, List.map_nil, List.sum_nil, sub_zero, List.append_nil])
          hSdd.2.2
  have hNodeAll := array_foldl_push_getD (List.range sk.K) #[] fixPair.2
    (fun s i => (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
      let (opt, sx') := nodeRowStep i sx g; (rw.push opt, sx')) (#[], s))
    (fun s i row => ∀ g ≤ gMax, (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) ≤ g →
      ∃ tm, row.getD g none = some tm ∧
        let ie := nodeIntEmits m i g
        TermS3Models tb s.pool tm (sddFaceEmits sk m i g ++ ie.1) ie.2
          (emitsPiNum tb (-2 * tb.pv (m.sv i g)) (sddFaceEmits sk m i g ++ ie.1) ie.2))
    (fun s i hO => by
      have h := array_foldl_push_getD (List.range (gMax + 1)) #[] s (nodeRowStep i)
        (fun s' g opt => (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) ≤ g →
          ∃ tm, opt = some tm ∧ let ie := nodeIntEmits m i g
          TermS3Models tb s'.pool tm (sddFaceEmits sk m i g ++ ie.1) ie.2
            (emitsPiNum tb (-2 * tb.pv (m.sv i g)) (sddFaceEmits sk m i g ++ ie.1) ie.2))
        (fun sx g hOx => ⟨(hRowSpec i sx g hOx).1, (hRowSpec i sx g hOx).2.1⟩)
        (fun sx g hOx => (hRowSpec i sx g hOx).2.2)
        (fun _ _ _ _ hE hp hge => let ⟨tm, ht, hm⟩ := hp hge; ⟨tm, ht, termS3Models_mono hE hm⟩)
        hO
      exact ⟨h.1, h.2.1⟩)
    (fun s i hO g hg hge => by
      have h := array_foldl_push_getD (List.range (gMax + 1)) #[] s (nodeRowStep i)
        (fun s' g opt => (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) ≤ g →
          ∃ tm, opt = some tm ∧ let ie := nodeIntEmits m i g
          TermS3Models tb s'.pool tm (sddFaceEmits sk m i g ++ ie.1) ie.2
            (emitsPiNum tb (-2 * tb.pv (m.sv i g)) (sddFaceEmits sk m i g ++ ie.1) ie.2))
        (fun sx g' hOx => ⟨(hRowSpec i sx g' hOx).1, (hRowSpec i sx g' hOx).2.1⟩)
        (fun sx g' hOx => (hRowSpec i sx g' hOx).2.2)
        (fun _ _ _ _ hE hp hge' => let ⟨tm, ht, hm⟩ := hp hge'; ⟨tm, ht, termS3Models_mono hE hm⟩)
        hO
      have hAt := h.2.2.2.2 g (by simp; omega)
      simp only [Array.size_empty, Nat.zero_add, List.getElem_range] at hAt
      exact hAt hge)
    (fun _ _ _ _ hE hp g hg hge => let ⟨tm, ht, hm⟩ := hp g hg hge; ⟨tm, ht, termS3Models_mono hE hm⟩)
    hFixRes.1
  let nodePair := (List.range sk.K).foldl (fun (a, s) i =>
    let b := (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
      let (opt, sx') := nodeRowStep i sx g; (rw.push opt, sx')) (#[], s)
    (a.push b.1, b.2)) (#[], fixPair.2)
  let st3 := nodePair.2
  -- Transition terms (reusing `foldl_trans_inner`!)
  let states := statesForModeS3 isZMode tb.modeId gMax
  have hStsND : states.Nodup := statesForModeS3_nodup isZMode tb.modeId gMax
  let outerStep (s : TBS3) (i : Nat) : K2Map (Array Int) TermSpecS3 × TBS3 :=
    states.foldl (fun (m0, sA) sc =>
      if m.isEar && i == m.fm && sc.1 == 0 then (m0, sA)
      else (nextStatesS3 isZMode sA.modeId gMax sc).foldl (fun (m1, sB) sn =>
        if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB)
        else
          let vsi := m.sv i sc.1; let vsn := m.sv ((i + 1) % sk.K) sn.1
          let oR := if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
            else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
            else m.o4 i (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)
          let ftIn := m.ssoInnerFt.getD i 2
          let (tSso, s1) := sB.evalF vsi oR vsn 5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0
            5 ftIn vsn vsi 0 5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0
          let (tFlapL, s2) :=
            if sc.1 == 1 then
              let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
                else if s1.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
                else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
              let (tb1, sa) := s1.evalB oL oR
              let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
              (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
            else if sc.1 ≥ 2 then
              let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
              let (tb1, sa) := s1.evalB o3l oR
              let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
              (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
            else (tSso, s1)
          let (tFlap, s3) :=
            if sn.1 ≥ 2 then
              let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
              let (tb1, sa) := s2.evalB oR o3f
              let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
              (mergeTmS3 tFlapL (mergeTmS3 tb1 tf1), sb)
            else (tFlapL, s2)
          let (tTot, s4) :=
            if m.isEar && (i == m.fu || i == m.fm) then (tFlap, s3)
            else match m.dssAtFull.getD i none with
              | none => (tFlap, s3)
              | some u =>
                let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
                let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
                let (tf, sa) := s3.evalF vsi vsn dvj 2 (if rs then 3 else 2) vsn dvj (m.dssOdR.getD u 0)
                  2 (if ls then 3 else 2) dvj vsi (m.dssOdL.getD u 0) 2 5 vsi vsn 0
                (mergeTmS3 tFlap tf, sa)
          (m1.insert #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot, s4)) (m0, sA))
      (K2Map.empty 128, s)
  have hOuterFold : ∀ (i : Nat) (scs : List (Nat × Nat))
      (mp0 : K2Map (Array Int) TermSpecS3) (s0 : TBS3) (bud : Nat),
      TBS3Ok tb s0 → K2MapWF mp0 →
      mp0.size ≤ bud →
      mp0.buckets.size ≤ max 128 (4 * bud + 4) →
      (bud + scs.length * (gMax + 8)) * 8 + 256 < 2 ^ 64 →
      scs.Nodup →
      let (mp1, s1) := scs.foldl (fun (m0, sA) sc =>
        if m.isEar && i == m.fm && sc.1 == 0 then (m0, sA)
        else (nextStatesS3 isZMode sA.modeId gMax sc).foldl (fun (m1, sB) sn =>
          if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB)
          else
            let vsi := m.sv i sc.1; let vsn := m.sv ((i + 1) % sk.K) sn.1
            let oR := if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
              else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
              else m.o4 i (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)
            let ftIn := m.ssoInnerFt.getD i 2
            let (tSso, s1) := sB.evalF vsi oR vsn 5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0
              5 ftIn vsn vsi 0 5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0
            let (tFlapL, s2) :=
              if sc.1 == 1 then
                let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
                  else if s1.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
                  else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
                let (tb1, sa) := s1.evalB oL oR
                let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
                (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
              else if sc.1 ≥ 2 then
                let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
                let (tb1, sa) := s1.evalB o3l oR
                let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
                (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
              else (tSso, s1)
            let (tFlap, s3) :=
              if sn.1 ≥ 2 then
                let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
                let (tb1, sa) := s2.evalB oR o3f
                let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
                (mergeTmS3 tFlapL (mergeTmS3 tb1 tf1), sb)
              else (tFlapL, s2)
            let (tTot, s4) :=
              if m.isEar && (i == m.fu || i == m.fm) then (tFlap, s3)
              else match m.dssAtFull.getD i none with
                | none => (tFlap, s3)
                | some u =>
                  let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
                  let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
                  let (tf, sa) := s3.evalF vsi vsn dvj 2 (if rs then 3 else 2) vsn dvj (m.dssOdR.getD u 0)
                    2 (if ls then 3 else 2) dvj vsi (m.dssOdL.getD u 0) 2 5 vsi vsn 0
                  (mergeTmS3 tFlap tf, sa)
            (m1.insert #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot, s4)) (m0, sA)) (mp0, s0)
      TBS3Ok tb s1 ∧ K2PoolS3Extends s0.pool s1.pool ∧ K2MapWF mp1 ∧
      mp1.size ≤ bud + scs.length * (gMax + 8) ∧
      mp1.buckets.size ≤ max 128 (4 * (bud + scs.length * (gMax + 8)) + 4) ∧
      (∀ k v, (∀ sc ∈ scs, ∀ (sn : Nat × Nat), k ≠ #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]) →
        mp0.find? k = some v → mp1.find? k = some v) ∧
      (∀ sc ∈ scs, ∀ sn ∈ nextStatesS3 isZMode tb.modeId gMax sc,
        !(m.isEar && i == m.fm && sc.1 == 0) = true →
        !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = true →
        ∃ tm, mp1.find? #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] = some tm ∧
          let te := transEmits sk m isZMode i sc sn
          TermS3Models tb s1.pool tm te.1 te.2 (emitsPiNum tb 0 te.1 te.2)) := by
    intro i scs; induction scs with
    | nil =>
      intro mp0 s0 bud hO hW hS hC _ _; exact ⟨hO, k2PoolS3Extends_refl _, hW, by simpa using hS, by simpa using hC, fun _ _ _ h => h, fun _ h => by cases h⟩
    | cons sc rest ih =>
      intro mp0 s0 bud hO hW hS hC hRm hND
      simp only [List.foldl_cons]
      have hRestND := (List.nodup_cons.mp hND).2
      have hLenStep : (nextStatesS3 isZMode tb.modeId gMax sc).length ≤ gMax + 8 :=
        nextStatesS3_len_le isZMode tb.modeId gMax sc
      by_cases hSkSc : (m.isEar && i == m.fm && sc.1 == 0) = true
      · simp only [hSkSc, ↓reduceIte]
        have hRm' : (bud + rest.length * (gMax + 8)) * 8 + 256 < 2 ^ 64 := by
          simp only [List.length_cons, Nat.succ_mul] at hRm; omega
        have hRec := ih mp0 s0 bud hO hW hS hC hRm' hRestND
        refine ⟨hRec.1, hRec.2.1, hRec.2.2.1,
          hRec.2.2.2.1.trans (by simp only [List.length_cons, Nat.succ_mul]; omega),
          hRec.2.2.2.2.1.trans (Nat.max_le.mpr ⟨le_max_left _ _, le_trans (by simp only [List.length_cons, Nat.succ_mul]; omega) (le_max_right _ _)⟩),
          fun k v hNe hF => hRec.2.2.2.2.2.1 k v (fun s hs => hNe s (List.mem_cons_of_mem _ hs)) hF,
          fun sc' hM' sn hSn h1 h2 => ?_⟩
        rcases List.mem_cons.mp hM' with rfl | hR
        · rw [hSkSc] at h1; cases h1
        · exact hRec.2.2.2.2.2.2 sc' hR sn hSn h1 h2
      · simp only [hSkSc, Bool.false_eq_true, ↓reduceIte, hO.2.2.1]
        let snsF := (nextStatesS3 isZMode tb.modeId gMax sc).filter
          fun sn => !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0)
        have hFiltEq : ∀ (f : (K2Map (Array Int) TermSpecS3 × TBS3) → (Nat × Nat) →
              (K2Map (Array Int) TermSpecS3 × TBS3))
            (p : (Nat × Nat) → Bool) (hf : ∀ a x, p x = false → f a x = a)
            (L : List (Nat × Nat)) (a0 : K2Map (Array Int) TermSpecS3 × TBS3),
            L.foldl f a0 = (L.filter p).foldl f a0 := by
          intro f p hf L; induction L with
          | nil => intro _; rfl
          | cons x xs ihL =>
            intro a0; simp only [List.foldl_cons, List.filter_cons]
            cases hp : p x with
            | true => simp only [↓reduceIte, List.foldl_cons]; exact ihL _
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hf a0 x hp]; exact ihL _
        let fSn : (K2Map (Array Int) TermSpecS3 × TBS3) → (Nat × Nat) → (K2Map (Array Int) TermSpecS3 × TBS3) :=
          fun (m1, sB) sn =>
            if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB)
            else
              let vsi := m.sv i sc.1; let vsn := m.sv ((i + 1) % sk.K) sn.1
              let oR := if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
                else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
                else m.o4 i (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)
              let ftIn := m.ssoInnerFt.getD i 2
              let (tSso, s1) := sB.evalF vsi oR vsn 5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0
                5 ftIn vsn vsi 0 5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0
              let (tFlapL, s2) :=
                if sc.1 == 1 then
                  let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
                    else if s1.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
                    else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
                  let (tb1, sa) := s1.evalB oL oR
                  let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
                  (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
                else if sc.1 ≥ 2 then
                  let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
                  let (tb1, sa) := s1.evalB o3l oR
                  let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
                  (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
                else (tSso, s1)
              let (tFlap, s3) :=
                if sn.1 ≥ 2 then
                  let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
                  let (tb1, sa) := s2.evalB oR o3f
                  let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
                  (mergeTmS3 tFlapL (mergeTmS3 tb1 tf1), sb)
                else (tFlapL, s2)
              let (tTot, s4) :=
                if m.isEar && (i == m.fu || i == m.fm) then (tFlap, s3)
                else match m.dssAtFull.getD i none with
                  | none => (tFlap, s3)
                  | some u =>
                    let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
                    let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
                    let (tf, sa) := s3.evalF vsi vsn dvj 2 (if rs then 3 else 2) vsn dvj (m.dssOdR.getD u 0)
                      2 (if ls then 3 else 2) dvj vsi (m.dssOdL.getD u 0) 2 5 vsi vsn 0
                    (mergeTmS3 tFlap tf, sa)
              (m1.insert #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot, s4)
        have hFEq : (nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0) = snsF.foldl fSn (mp0, s0) :=
          hFiltEq fSn (fun sn => !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0))
            (fun a sn hp => by
              have hT : (m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = true := by simpa using hp
              simp only [fSn, hT, ↓reduceIte]) _ _
        have hFLen : snsF.length ≤ gMax + 8 := (List.length_filter_le _ _).trans hLenStep
        have hIn := foldl_trans_inner (tb := tb) (sk := sk) (m := m) (isZMode := isZMode)
          (i := i) (gMax := gMax) (sc := sc) rfl snsF mp0 s0 bud hO hW hS hC
          (by simp only [List.length_cons, Nat.succ_mul] at hRm; omega)
          (fun sn hS' => (List.mem_filter.mp hS').2)
          ((nextStatesS3_nodup isZMode tb.modeId gMax sc).filter _)
        have hIn1 : TBS3Ok tb ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).2 := by
          rw [hFEq]; exact hIn.1
        have hInExt : K2PoolS3Extends s0.pool ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).2.pool := by
          rw [hFEq]; exact hIn.2.1
        have hInWf : K2MapWF ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).1 := by
          rw [hFEq]; exact hIn.2.2.1
        have hInSz : ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).1.size ≤ bud + snsF.length := by
          rw [hFEq]; exact hIn.2.2.2.1
        have hInCap : ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).1.buckets.size ≤
            max 128 (4 * (bud + snsF.length) + 4) := by
          rw [hFEq]; exact hIn.2.2.2.2.1
        have hInOld : ∀ k v, (∀ sn ∈ snsF, k ≠ #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]) →
            mp0.find? k = some v → ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).1.find? k = some v := by
          rw [hFEq]; exact hIn.2.2.2.2.2.1
        have hInNew : ∀ sn ∈ snsF, ∃ tm,
            ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).1.find?
              #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] = some tm ∧
            let te := transEmits sk m isZMode i sc sn
            TermS3Models tb ((nextStatesS3 isZMode tb.modeId gMax sc).foldl fSn (mp0, s0)).2.pool tm te.1 te.2 (emitsPiNum tb 0 te.1 te.2) := by
          rw [hFEq]; exact hIn.2.2.2.2.2.2
        have hRec := ih _ _ (bud + snsF.length) hIn1 hInWf hInSz hInCap
          (by simp only [List.length_cons, Nat.succ_mul] at hRm; omega) hRestND
        refine ⟨hRec.1, k2PoolS3Extends_trans hInExt hRec.2.1, hRec.2.2.1,
          hRec.2.2.2.1.trans (by simp only [List.length_cons, Nat.succ_mul]; omega),
          hRec.2.2.2.2.1.trans (Nat.max_le.mpr ⟨le_max_left _ _, le_trans (by simp only [List.length_cons, Nat.succ_mul]; omega) (le_max_right _ _)⟩), ?_, ?_⟩
        · intro k v hNe hF
          exact hRec.2.2.2.2.2.1 k v (fun s hs => hNe s (List.mem_cons_of_mem _ hs))
            (hInOld k v (fun sn _ => hNe sc List.mem_cons_self sn) hF)
        · intro sc' hM' sn hSn h1 h2
          rcases List.mem_cons.mp hM' with rfl | hR
          · obtain ⟨tm, hFind, hMod⟩ := hInNew sn (List.mem_filter.mpr ⟨hSn, h2⟩)
            refine ⟨tm, hRec.2.2.2.2.2.1 _ _ (fun sc2 h2m sn2 heq => ?_) hFind,
              termS3Models_mono hRec.2.1 hMod⟩
            have := (transKey_inj heq).1; subst this; exact (List.nodup_cons.mp hND).1 h2m
          · exact hRec.2.2.2.2.2.2 sc' hR sn hSn h1 h2
  have hRmBound : (0 + states.length * (gMax + 8)) * 8 + 256 < 2 ^ 64 := by
    have hSL := statesForModeS3_len_le isZMode tb.modeId gMax
    nlinarith
  have hTransAll := array_foldl_push_getD (List.range sk.K) #[] _ outerStep
    (fun s i mp => ∀ sc ∈ states, ∀ sn ∈ nextStatesS3 isZMode tb.modeId gMax sc,
      !(m.isEar && i == m.fm && sc.1 == 0) = true →
      !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = true →
      ∃ tm, mp.find? #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] = some tm ∧
        let te := transEmits sk m isZMode i sc sn
        TermS3Models tb s.pool tm te.1 te.2 (emitsPiNum tb 0 te.1 te.2))
    (fun s i hO =>
      let h := hOuterFold i states (K2Map.empty 128) s 0 hO (k2MapWF_empty (by decide))
        (by unfold K2Map.empty; simp) (by unfold K2Map.empty; simp) hRmBound hStsND
      ⟨h.1, h.2.1⟩)
    (fun s i hO =>
      (hOuterFold i states (K2Map.empty 128) s 0 hO (k2MapWF_empty (by decide))
        (by unfold K2Map.empty; simp) (by unfold K2Map.empty; simp) hRmBound hStsND).2.2.2.2.2.2)
    (fun _ _ _ _ hE hp sc hsc sn hsn h1 h2 =>
      let ⟨tm, hf, hm⟩ := hp sc hsc sn hsn h1 h2; ⟨tm, hf, termS3Models_mono hE hm⟩)
    hNodeAll.1
  -- Final ear-core phase extends pool without touching `fixedTm`/`nodeW`/`transW`
  have hEarExt : ∀ sFin, TBS3Ok tb sFin →
      let earRes := if !m.isEar then (K2Map.empty 4, sFin)
        else
          let dj := m.dv.getD (sk.dssDeep.getD m.rep 0) default
          let ls := sk.dssLeftIsSdd.getD m.rep false; let rs := sk.dssRightIsSdd.getD m.rep false
          (List.range (gMax + 1)).foldl (fun (mp, s) gf =>
            let vsu := m.sv m.fu gf
            (List.range gMax).foldl (fun (m1, s1) gm0 =>
              let gm := gm0 + 1; let vsm := m.sv m.fm gm
              (List.range (gMax + 1)).foldl (fun (m2, s2) gv =>
                let vsv := m.sv m.fv gv
                let (t1, sa) := s2.evalF vsu vsv dj 2 (if rs then 3 else 2) vsv dj (m.dssOdR.getD m.rep 0)
                  2 (if ls then 3 else 2) dj vsu (m.dssOdL.getD m.rep 0) 2 6 vsu vsv 0
                let (t2, sb) := sa.evalF vsu vsm vsv 6 5 vsm vsv 0 6 2 vsv vsu 0 6 5 vsu vsm 0
                (m2.insert #[Int.ofNat gf, Int.ofNat gm, Int.ofNat gv] (mergeTmS3 t1 t2), sb)) (m1, s1)) (mp, s))
            (K2Map.empty 128, sFin)
      TBS3Ok tb earRes.2 ∧ K2PoolS3Extends sFin.pool earRes.2.pool := by
    intro sFin hOF
    by_cases hE : m.isEar = true
    · simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hFoldOk : ∀ {α : Type} (L : List α) (f : K2Map (Array Int) TermSpecS3 × TBS3 → α → K2Map (Array Int) TermSpecS3 × TBS3)
          (mp0 : K2Map (Array Int) TermSpecS3) (s0 : TBS3),
          (∀ p x, TBS3Ok tb p.2 → TBS3Ok tb (f p x).2 ∧ K2PoolS3Extends p.2.pool (f p x).2.pool) →
          TBS3Ok tb s0 →
          TBS3Ok tb (L.foldl f (mp0, s0)).2 ∧ K2PoolS3Extends s0.pool (L.foldl f (mp0, s0)).2.pool := by
        intro α L f mp0 s0 hf
        induction L generalizing mp0 s0 with
        | nil => intro h; exact ⟨h, k2PoolS3Extends_refl _⟩
        | cons x xs ih =>
          intro hO; simp only [List.foldl_cons]
          have h1 := hf (mp0, s0) x hO
          have h2 := ih (f (mp0, s0) x).1 (f (mp0, s0) x).2 h1.1
          exact ⟨h2.1, k2PoolS3Extends_trans h1.2 h2.2⟩
      refine (hFoldOk (List.range (gMax + 1)) _ (K2Map.empty 128) sFin ?_ hOF)
      intro p gf hO1; refine hFoldOk (List.range gMax) _ p.1 p.2 ?_ hO1
      intro p1 gm0 hO2; refine hFoldOk (List.range (gMax + 1)) _ p1.1 p1.2 ?_ hO2
      intro p2 gv hO3; dsimp only
      have hA := evalF_spec_prod hO3 ⟨m.sv m.fu gf, m.sv m.fv gv, m.dv.getD (sk.dssDeep.getD m.rep 0) default,
        2, if sk.dssRightIsSdd.getD m.rep false then 3 else 2, m.sv m.fv gv,
        m.dv.getD (sk.dssDeep.getD m.rep 0) default, m.dssOdR.getD m.rep 0,
        2, if sk.dssLeftIsSdd.getD m.rep false then 3 else 2,
        m.dv.getD (sk.dssDeep.getD m.rep 0) default, m.sv m.fu gf, m.dssOdL.getD m.rep 0,
        2, 6, m.sv m.fu gf, m.sv m.fv gv, 0⟩
      have hB := evalF_spec_prod hA.1 ⟨m.sv m.fu gf, m.sv m.fm (gm0 + 1), m.sv m.fv gv,
        6, 5, m.sv m.fm (gm0 + 1), m.sv m.fv gv, 0, 6, 2, m.sv m.fv gv, m.sv m.fu gf, 0,
        6, 5, m.sv m.fu gf, m.sv m.fm (gm0 + 1), 0⟩
      exact ⟨hB.1, k2PoolS3Extends_trans hA.2.1 hB.2.1⟩
    · simp only [hE, Bool.not_false, ↓reduceIte]
      exact ⟨hOF, k2PoolS3Extends_refl _⟩
  have hNodePairEq :
      (List.range sk.K).foldl (fun (arr, s) i =>
        let gStart := if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)
        let (row, s') := (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
          if g < gStart then (rw.push none, sx)
          else
            let vsi := m.sv i g
            let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
            let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
            let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).toList.foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
              let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
              let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
              (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
            let (t2, sz) := if g ≥ 3 then
                let mids := (List.range (g - 1)).map fun k =>
                  m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
                (List.range (g - 2)).foldl (fun (t0, sr) k =>
                  let oa := mids.getD k default; let ob := mids.getD (k + 1) default
                  let (tb1, sr1) := sr.evalB oa ob
                  let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
                  (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
              else (t1, sy)
            (rw.push (some t2), sz)) (#[], s)
        (arr.push row, s')) (#[], fixPair.2) = nodePair := by
    have hFC : ∀ {α β : Type} (L : List α) (f g : β → α → β) (b : β),
        (∀ a x, f a x = g a x) → L.foldl f b = L.foldl g b := by
      intro α β L f g b h; induction L generalizing b with
      | nil => rfl
      | cons x xs ih => simp only [List.foldl_cons, h]; exact ih _
    apply hFC; intro p i; rcases p with ⟨arr, s⟩; dsimp only
    have hRowEq :
        (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
          if g < (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) then (rw.push none, sx)
          else
            let vsi := m.sv i g
            let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
            let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
            let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).toList.foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
              let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
              let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
              (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
            let (t2, sz) := if g ≥ 3 then
                let mids := (List.range (g - 1)).map fun k =>
                  m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
                (List.range (g - 2)).foldl (fun (t0, sr) k =>
                  let oa := mids.getD k default; let ob := mids.getD (k + 1) default
                  let (tb1, sr1) := sr.evalB oa ob
                  let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
                  (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
              else (t1, sy)
            (rw.push (some t2), sz)) (#[], s) =
        (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
          let (opt, sx') := nodeRowStep i sx g; (rw.push opt, sx')) (#[], s) := by
      apply hFC; intro q g; rcases q with ⟨rw, sx⟩; dsimp only [nodeRowStep]
      by_cases hg : g < (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) <;>
        simp only [hg, ↓reduceIte]
    rw [hRowEq]
  have hEar := hEarExt _ hTransAll.1
  have hEar := hEarExt _ hTransAll.1
  have hFinish : ∀ (stA : TBS3) (fp : TermSpecS3 × TBS3)
      (np : Array (Array (Option TermSpecS3)) × TBS3)
      (tp : Array (K2Map (Array Int) TermSpecS3) × TBS3)
      (ep : K2Map (Array Int) TermSpecS3 × TBS3),
      K2PoolS3Extends stA.pool fp.2.pool →
      TermS3Models tb fp.2.pool fp.1 (dddFaceEmits sk m) []
        (emitsPiNum tb (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum)
          (dddFaceEmits sk m) []) →
      K2PoolS3Extends fp.2.pool np.2.pool →
      (∀ i < sk.K, ∀ g ≤ gMax, (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) ≤ g →
        ∃ tm, (np.1.getD i #[]).getD g none = some tm ∧
          let ie := nodeIntEmits m i g
          TermS3Models tb np.2.pool tm (sddFaceEmits sk m i g ++ ie.1) ie.2
            (emitsPiNum tb (-2 * tb.pv (m.sv i g)) (sddFaceEmits sk m i g ++ ie.1) ie.2)) →
      K2PoolS3Extends np.2.pool tp.2.pool →
      (∀ i < sk.K, ∀ sc ∈ statesForModeS3 isZMode tb.modeId gMax,
        ∀ sn ∈ nextStatesS3 isZMode tb.modeId gMax sc,
        !(m.isEar && i == m.fm && sc.1 == 0) = true →
        !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = true →
        ∃ tm, (tp.1.getD i (K2Map.empty 4)).find?
          #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] = some tm ∧
          let te := transEmits sk m isZMode i sc sn
          TermS3Models tb tp.2.pool tm te.1 te.2 (emitsPiNum tb 0 te.1 te.2)) →
      TBS3Ok tb ep.2 →
      K2PoolS3Extends tp.2.pool ep.2.pool →
      states = statesForModeS3 isZMode tb.modeId gMax ∧
      TBS3Ok tb ep.2 ∧
      K2PoolS3Extends stA.pool ep.2.pool ∧
      TermS3Models tb ep.2.pool fp.1 (dddFaceEmits sk m) []
        (emitsPiNum tb (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum)
          (dddFaceEmits sk m) []) ∧
      (∀ i < sk.K, ∀ g ≤ gMax, (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) ≤ g →
        ∃ tm, (np.1.getD i #[]).getD g none = some tm ∧
          let ie := nodeIntEmits m i g
          TermS3Models tb ep.2.pool tm (sddFaceEmits sk m i g ++ ie.1) ie.2
            (emitsPiNum tb (-2 * tb.pv (m.sv i g)) (sddFaceEmits sk m i g ++ ie.1) ie.2)) ∧
      (∀ i < sk.K, ∀ sc ∈ statesForModeS3 isZMode tb.modeId gMax,
        ∀ sn ∈ nextStatesS3 isZMode tb.modeId gMax sc,
        !(m.isEar && i == m.fm && sc.1 == 0) = true →
        !(m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0) = true →
        ∃ tm, (tp.1.getD i (K2Map.empty 4)).find?
          #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] = some tm ∧
          let te := transEmits sk m isZMode i sc sn
          TermS3Models tb ep.2.pool tm te.1 te.2 (emitsPiNum tb 0 te.1 te.2)) := by
    intro stA fp np tp ep hF1 hF2 hN1 hN2 hT1 hT2 hE1 hE2
    have hTE := k2PoolS3Extends_trans hT1 hE2
    have hNE := k2PoolS3Extends_trans hN1 hTE
    exact ⟨rfl, hE1, k2PoolS3Extends_trans hF1 hNE, termS3Models_mono hNE hF2,
      fun i hi g hg hge => let ⟨tm, ht, hm⟩ := hN2 i hi g hg hge; ⟨tm, ht, termS3Models_mono hTE hm⟩,
      fun i hi sc hsc sn hsn h1 h2 => let ⟨tm, hf, hm⟩ := hT2 i hi sc hsc sn hsn h1 h2; ⟨tm, hf, termS3Models_mono hE2 hm⟩⟩
  have hDone := hFinish st0 fixPair nodePair
    ((List.range sk.K).foldl (fun (arr, s) i => let b := outerStep s i; (arr.push b.1, b.2)) (#[], nodePair.2))
    (if !m.isEar then (K2Map.empty 4, ((List.range sk.K).foldl (fun (arr, s) i => let b := outerStep s i; (arr.push b.1, b.2)) (#[], nodePair.2)).2)
      else
        let dj := m.dv.getD (sk.dssDeep.getD m.rep 0) default
        let ls := sk.dssLeftIsSdd.getD m.rep false; let rs := sk.dssRightIsSdd.getD m.rep false
        (List.range (gMax + 1)).foldl (fun (mp, s) gf =>
          let vsu := m.sv m.fu gf
          (List.range gMax).foldl (fun (m1, s1) gm0 =>
            let gm := gm0 + 1; let vsm := m.sv m.fm gm
            (List.range (gMax + 1)).foldl (fun (m2, s2) gv =>
              let vsv := m.sv m.fv gv
              let (t1, sa) := s2.evalF vsu vsv dj 2 (if rs then 3 else 2) vsv dj (m.dssOdR.getD m.rep 0)
                2 (if ls then 3 else 2) dj vsu (m.dssOdL.getD m.rep 0) 2 6 vsu vsv 0
              let (t2, sb) := sa.evalF vsu vsm vsv 6 5 vsm vsv 0 6 2 vsv vsu 0 6 5 vsu vsm 0
              (m2.insert #[Int.ofNat gf, Int.ofNat gm, Int.ofNat gv] (mergeTmS3 t1 t2), sb)) (m1, s1)) (mp, s))
          (K2Map.empty 128, ((List.range sk.K).foldl (fun (arr, s) i => let b := outerStep s i; (arr.push b.1, b.2)) (#[], nodePair.2)).2))
    hFixRes.2.1 hFixM hNodeAll.2.1
    (fun i hi g hg hge => by
      have hAt := hNodeAll.2.2.2.2 i (by simp [hi])
      simp only [Array.size_empty, Nat.zero_add, List.getElem_range] at hAt
      exact hAt g hg hge)
    hTransAll.2.1
    (fun i hi sc hsc sn hsn h1 h2 => by
      have hSz : (List.foldl (fun (arr, s) i => let b := outerStep s i; (arr.push b.1, b.2)) (#[], nodePair.2) (List.range sk.K)).1.size = sk.K := by
        simpa using hTransAll.2.2.1
      have hAt := hTransAll.2.2.2.2 i (by simp [hi])
      simp only [Array.size_empty, Nat.zero_add, List.getElem_range] at hAt
      rw [show (List.foldl (fun (arr, s) i => let b := outerStep s i; (arr.push b.1, b.2)) (#[], nodePair.2) (List.range sk.K)).1.getD i (K2Map.empty 4) =
          (List.foldl (fun (arr, s) i => let b := outerStep s i; (arr.push b.1, b.2)) (#[], nodePair.2) (List.range sk.K)).1.getD i default by
        simp only [Array.getD, hSz, hi, ↓reduceDIte]]
      exact hAt sc hsc sn hsn h1 h2)
    hEar.1 hEar.2
  rw [show (List.range sk.K).foldl (fun (arr, s) i =>
      let gStart := if (mkSkelMetaS3 sk tb.modeId).isEar && i == (mkSkelMetaS3 sk tb.modeId).fm then 1 else (if isZMode then 0 else 1)
      let (row, s') := (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
        if g < gStart then (rw.push none, sx)
        else
          let vsi := (mkSkelMetaS3 sk tb.modeId).sv i g
          let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
          let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
          let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).toList.foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
            let vu := (mkSkelMetaS3 sk tb.modeId).dv.getD du default
            let vv := (mkSkelMetaS3 sk tb.modeId).dv.getD dvi default
            let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
            (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
          let (t2, sz) := if g ≥ 3 then
              let mids := (List.range (g - 1)).map fun k =>
                (mkSkelMetaS3 sk tb.modeId).o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
              (List.range (g - 2)).foldl (fun (t0, sr) k =>
                let oa := mids.getD k default; let ob := mids.getD (k + 1) default
                let (tb1, sr1) := sr.evalB oa ob
                let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
                (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
            else (t1, sy)
          (rw.push (some t2), sz)) (#[], s)
      (arr.push row, s')) (#[], fixPair.2) = nodePair from hNodePairEq]
  exact ⟨trivial, hDone.2.1, hDone.2.2.1, hDone.2.2.2.1, hDone.2.2.2.2.1, hDone.2.2.2.2.2⟩

/-- Exact pool-extension invariant for `resolved.foldl buildStepS3`. -/
theorem buildStepS3_foldl_wf_extends (den : Int) (gMax : Nat) (sk : SkelS3) (isZMode : Bool)
    (R : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable))
    (hDenR : ∀ r ∈ R, r.1.den = den)
    (gs0 : List (Nat × TermSpecS3 × List (Nat × Nat) × Array (Array (Option TermSpecS3)) ×
      Array (K2Map (Array Int) TermSpecS3) × (Nat × Nat × Nat → TermSpecS3)))
    (pl0 : K2PoolS3) (hWf0 : K2PoolS3WF pl0) (hGMaxB : gMax < 2 ^ 16) :
    let step := fun (gs, pl) (r : BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
        NativeKernel.VoronoiK3.MotherPriceTable) =>
      let st0 : TBS3 :=
        { modeId := r.1.modeId, den := den, collectOnly := false, tb := r.1,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl }
      let (fv, sts, nw, tw, ec, stEnd) := buildDPGraphS3 sk gMax isZMode st0
      (gs ++ [(r.1.modeId, fv, sts, nw, tw, ec)], stEnd.pool)
    let fin := R.foldl step (gs0, pl0)
    K2PoolS3WF fin.2 ∧ K2PoolS3Extends pl0 fin.2 ∧
    (∀ (k : Nat) (hk : k < R.length),
      let r := R[k]'hk
      ∃ plIn plOut,
        K2PoolS3WF plIn ∧ K2PoolS3Extends pl0 plIn ∧ K2PoolS3Extends plOut fin.2 ∧
        let res := buildDPGraphS3 sk gMax isZMode
          { modeId := r.1.modeId, den := den, collectOnly := false, tb := r.1,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
        res.2.2.2.2.2.pool = plOut ∧
        fin.1.getD (gs0.length + k) (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
          (r.1.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1)) ∧
    fin.1.length = gs0.length + R.length ∧
    (∀ i < gs0.length, fin.1.getD i (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
      gs0.getD i (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))) := by
  induction R generalizing gs0 pl0 with
  | nil =>
    exact ⟨hWf0, k2PoolS3Extends_refl _, fun _ hk => absurd hk (by simp), by simp, fun _ _ => rfl⟩
  | cons r rest ih =>
    intro step
    simp only [List.foldl_cons]
    have hOk0 : TBS3Ok r.1
        { modeId := r.1.modeId, den := den, collectOnly := false, tb := r.1,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 } :=
      ⟨rfl, rfl, rfl, (hDenR r List.mem_cons_self).symm, hWf0⟩
    have hSp := buildDPGraphS3_spec (sk := sk) (gMax := gMax) (isZMode := isZMode) hOk0 hGMaxB
    set res := buildDPGraphS3 sk gMax isZMode
      { modeId := r.1.modeId, den := den, collectOnly := false, tb := r.1,
        coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }
    have hRec := ih (fun r' hr' => hDenR r' (List.mem_cons_of_mem _ hr'))
      (gs0 ++ [(r.1.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1)])
      res.2.2.2.2.2.pool hSp.2.1.2.2.2.2
    have hAppLen : (gs0 ++ [(r.1.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1)]).length =
        gs0.length + 1 := by simp
    refine ⟨hRec.1, k2PoolS3Extends_trans hSp.2.2.1 hRec.2.1, ?_,
      by rw [hRec.2.2.2.1, hAppLen, List.length_cons]; omega, ?_⟩
    · intro k hk; cases k with
      | zero =>
        refine ⟨pl0, res.2.2.2.2.2.pool, hWf0, k2PoolS3Extends_refl _, hRec.2.1, rfl, ?_⟩
        rw [Nat.add_zero, hRec.2.2.2.2 gs0.length (by rw [hAppLen]; omega)]
        simp [List.getD, res]
      | succ k' =>
        obtain ⟨pI, pO, hWI, hEI, hEO, hPO, hG⟩ := hRec.2.2.1 k' (by simpa using hk)
        refine ⟨pI, pO, hWI, k2PoolS3Extends_trans hSp.2.2.1 hEI, hEO, hPO, ?_⟩
        rwa [hAppLen, show gs0.length + 1 + k' = gs0.length + (k' + 1) by omega] at hG
    · intro i hi
      rw [hRec.2.2.2.2 i (by rw [hAppLen]; omega)]
      simp [List.getD, List.getElem?_append_left hi]

/-! ## Section 3: Exact Cyclic State-Path Existence (`isZMode ∈ {false, true}`) -/

theorem exists_nz_before_cy {K : Nat} (hK : 0 < K) (w : List Nat)
    (hNZ : ∃ i < K, w.getD i 0 ≠ 0) (t : Nat) :
    ∃ d < K, w.getD ((t + K - d) % K) 0 ≠ 0 ∧
      ∀ j < d, w.getD ((t + K - j) % K) 0 = 0 := by
  have hEx : ∃ d < K, w.getD ((t + K - d) % K) 0 ≠ 0 := by
    obtain ⟨i, hi, hne⟩ := hNZ
    refine ⟨(t % K + K - i) % K, Nat.mod_lt _ hK, ?_⟩
    have ht : (t + K - (t % K + K - i) % K) % K = i := by
      have htm : t % K < K := Nat.mod_lt _ hK
      have hdm : (t / K) * K + t % K = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t K
      have hle : (t % K + K - i) % K < K := Nat.mod_lt _ hK
      by_cases c : i ≤ t % K
      · have he : (t % K + K - i) % K = t % K - i := by
          rw [show t % K + K - i = (t % K - i) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [he, show t + K - (t % K - i) = i + (t / K + 1) * K by rw [Nat.add_mul, Nat.one_mul]; omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      · have he : (t % K + K - i) % K = t % K + K - i := Nat.mod_eq_of_lt (by omega)
        rw [he, show t + K - (t % K + K - i) = i + (t / K) * K by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rwa [ht]
  let d := Nat.find hEx
  exact ⟨d, (Nat.find_spec hEx).1, (Nat.find_spec hEx).2, fun j hj =>
    not_ne_iff.mp fun hne => Nat.find_min hEx hj ⟨lt_trans hj (Nat.find_spec hEx).1, hne⟩⟩

theorem exists_nz_after_cy {K : Nat} (hK : 0 < K) (w : List Nat)
    (hNZ : ∃ i < K, w.getD i 0 ≠ 0) (t : Nat) :
    ∃ d < K, w.getD ((t + d) % K) 0 ≠ 0 ∧
      ∀ j < d, w.getD ((t + j) % K) 0 = 0 := by
  have hEx : ∃ d < K, w.getD ((t + d) % K) 0 ≠ 0 := by
    obtain ⟨i, hi, hne⟩ := hNZ
    refine ⟨(i + K - t % K) % K, Nat.mod_lt _ hK, ?_⟩
    have htm : t % K < K := Nat.mod_lt _ hK
    have hdm : (t / K) * K + t % K = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t K
    have ht : (t + (i + K - t % K) % K) % K = i := by
      have h1 : t + (i + K - t % K) = i + (t / K) * K + K := by omega
      rw [Nat.add_mod_mod, h1, Nat.add_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rwa [ht]
  let d := Nat.find hEx
  exact ⟨d, (Nat.find_spec hEx).1, (Nat.find_spec hEx).2, fun j hj =>
    not_ne_iff.mp fun hne => Nat.find_min hEx hj ⟨lt_trans hj (Nat.find_spec hEx).1, hne⟩⟩

/-- Canonical cyclic DP state tag `path t` for any word `w` (`0 < w.sum`). -/
noncomputable def schema3PathAt (isZMode : Bool) (modeId K : Nat) (hK : 0 < K)
    (w : List Nat) (hNZ : ∃ i < K, w.getD i 0 ≠ 0) (t : Nat) : Nat × Nat :=
  let tm := t % K
  let g := w.getD tm 0
  if g ≥ 2 then (g, 0)
  else if !isZMode then
    let gp := w.getD ((tm + K - 1) % K) 0
    (1, if gp ≥ 2 then 1 else 0)
  else if modeId == 4 then
    let gp := w.getD ((tm + K - 1) % K) 0
    if g == 0 then (0, 0)
    else (1, if gp == 0 then 2 else if gp ≥ 2 then 1 else 0)
  else
    let dp := Nat.find (exists_nz_before_cy hK w hNZ ((tm + K - 1) % K))
    let p3 := if w.getD ((((tm + K - 1) % K) + K - dp) % K) 0 ≥ 2 then 1 else 0
    if g == 0 then
      let dn := Nat.find (exists_nz_after_cy hK w hNZ ((tm + 1) % K))
      let n3 := if w.getD (((tm + 1) % K + dn) % K) 0 ≥ 2 then 1 else 0
      (0, 2 * p3 + n3)
    else
      let gp := w.getD ((tm + K - 1) % K) 0
      (1, if gp == 0 then 2 + p3 else p3)

private theorem prev_succ_eq_mod {K t : Nat} (hK : 0 < K) :
    ((t % K + K - 1) % K + 1) % K = t % K := by
  have ht : t % K < K := Nat.mod_lt _ hK
  rw [Nat.mod_add_mod, show t % K + K - 1 + 1 = t % K + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private theorem succ_prev_eq_mod {K t : Nat} (hK : 0 < K) :
    (((t + 1) % K) + K - 1) % K = t % K := by
  have ht : t % K < K := Nat.mod_lt _ hK
  rw [show (t + 1) % K + K - 1 = (t + 1) % K + (K - 1) by omega, Nat.mod_add_mod,
      show t + 1 + (K - 1) = t + K by omega, Nat.add_mod_right]

private theorem prev_before_step_eq {K t : Nat} (hK : 0 < K) (w : List Nat)
    (hNZ : ∃ i < K, w.getD i 0 ≠ 0) (hz : w.getD (t % K) 0 = 0) :
    let d1 := Nat.find (exists_nz_before_cy hK w hNZ ((t % K + K - 1) % K))
    let d2 := Nat.find (exists_nz_before_cy hK w hNZ (t % K))
    (((t % K + K - 1) % K) + K - d1) % K = (t % K + K - d2) % K := by
  intro d1 d2
  have hS1 := Nat.find_spec (exists_nz_before_cy hK w hNZ ((t % K + K - 1) % K))
  have hS2 := Nat.find_spec (exists_nz_before_cy hK w hNZ (t % K))
  have hS1' : d1 < K ∧ w.getD (((t % K + K - 1) % K + K - d1) % K) 0 ≠ 0 ∧
      ∀ j < d1, w.getD (((t % K + K - 1) % K + K - j) % K) 0 = 0 := hS1
  have hS2' : d2 < K ∧ w.getD ((t % K + K - d2) % K) 0 ≠ 0 ∧
      ∀ j < d2, w.getD ((t % K + K - j) % K) 0 = 0 := hS2
  have hD2Pos : 0 < d2 := by
    by_contra h0; have hd0 : d2 = 0 := by omega
    have hHit := hS2'.2.1
    rw [hd0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod] at hHit
    exact hHit hz
  have hShift : ∀ j < K - 1,
      (((t % K + K - 1) % K) + K - j) % K = (t % K + K - (j + 1)) % K := fun j hj => by
    have ht : t % K < K := Nat.mod_lt _ hK
    by_cases h1 : 1 ≤ t % K
    · rw [show t % K + K - 1 = (t % K - 1) + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : t % K - 1 < K),
          show t % K - 1 + K - j = t % K + K - (j + 1) by omega]
    · have ht0 : t % K = 0 := by omega
      rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K),
          show K - 1 + K - j = 0 + K - (j + 1) + K by omega, Nat.add_mod_right, Nat.zero_add]
  have hLe : d1 + 1 = d2 := by
    have hD1Lt : d1 < K - 1 := by
      by_contra hge
      have hJ := hS1'.2.2 (d2 - 1) (by omega)
      rw [hShift (d2 - 1) (by omega), show d2 - 1 + 1 = d2 by omega] at hJ
      exact hS2'.2.1 hJ
    have hA : d2 ≤ d1 + 1 := Nat.find_min' (exists_nz_before_cy hK w hNZ (t % K))
      ⟨by omega, by rw [← hShift d1 hD1Lt]; exact hS1'.2.1, fun j hj => by
        cases j with
        | zero => rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]; exact hz
        | succ j' => rw [← hShift j' (by omega)]; exact hS1'.2.2 j' (by omega)⟩
    have hB : d1 ≤ d2 - 1 := Nat.find_min' (exists_nz_before_cy hK w hNZ ((t % K + K - 1) % K))
      ⟨by omega, by rw [hShift (d2 - 1) (by omega), show d2 - 1 + 1 = d2 by omega]; exact hS2'.2.1,
       fun j hj => by rw [hShift j (by omega)]; exact hS2'.2.2 (j + 1) (by omega)⟩
    omega
  rw [← hLe, hShift d1 (by omega)]

private theorem after_step_eq {K t : Nat} (hK : 0 < K) (w : List Nat)
    (hNZ : ∃ i < K, w.getD i 0 ≠ 0) (hz : w.getD ((t + 1) % K) 0 = 0) :
    let d1 := Nat.find (exists_nz_after_cy hK w hNZ ((t + 1) % K))
    let d2 := Nat.find (exists_nz_after_cy hK w hNZ (((t + 1) % K + 1) % K))
    ((t + 1) % K + d1) % K = (((t + 1) % K + 1) % K + d2) % K := by
  intro d1 d2
  have hS1 := Nat.find_spec (exists_nz_after_cy hK w hNZ ((t + 1) % K))
  have hS2 := Nat.find_spec (exists_nz_after_cy hK w hNZ (((t + 1) % K + 1) % K))
  have hS1' : d1 < K ∧ w.getD (((t + 1) % K + d1) % K) 0 ≠ 0 ∧
      ∀ j < d1, w.getD (((t + 1) % K + j) % K) 0 = 0 := hS1
  have hS2' : d2 < K ∧ w.getD ((((t + 1) % K + 1) % K + d2) % K) 0 ≠ 0 ∧
      ∀ j < d2, w.getD ((((t + 1) % K + 1) % K + j) % K) 0 = 0 := hS2
  have hD1Pos : 0 < d1 := by
    by_contra h0; have hd0 : d1 = 0 := by omega
    have hHit := hS1'.2.1
    rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hK)] at hHit
    exact hHit hz
  have hShift : ∀ j, (((t + 1) % K + 1) % K + j) % K = ((t + 1) % K + (j + 1)) % K := fun j => by
    rw [Nat.mod_add_mod, show (t + 1) % K + 1 + j = (t + 1) % K + (j + 1) by omega]
  have hEq : d2 + 1 = d1 := by
    have hD2Lt : d2 < K - 1 := by
      by_contra hge
      have hJ := hS2'.2.2 (d1 - 1) (by omega)
      rw [hShift (d1 - 1), show d1 - 1 + 1 = d1 by omega] at hJ
      exact hS1'.2.1 hJ
    have hA : d1 ≤ d2 + 1 := Nat.find_min' (exists_nz_after_cy hK w hNZ ((t + 1) % K))
      ⟨by omega, by rw [← hShift d2]; exact hS2'.2.1, fun j hj => by
        cases j with
        | zero => rw [Nat.add_zero, Nat.mod_mod]; exact hz
        | succ j' => rw [← hShift j']; exact hS2'.2.2 j' (by omega)⟩
    have hB : d2 ≤ d1 - 1 := Nat.find_min' (exists_nz_after_cy hK w hNZ (((t + 1) % K + 1) % K))
      ⟨by omega, by rw [hShift (d1 - 1), show d1 - 1 + 1 = d1 by omega]; exact hS1'.2.1,
       fun j hj => by rw [hShift j]; exact hS1'.2.2 (j + 1) (by omega)⟩
    omega
  rw [hShift d2, hEq]

/-- Universal cyclic path existence theorem across ALL `isZMode ∈ {false, true}`,
`modeId ∈ {0, 1, 4, 5}`, `K > 0`, and valid words (`0 < w.sum`). -/
theorem schema3_word_path_exists {isZMode : Bool} {modeId gMax K : Nat} (hK : 0 < K)
    {w : List Nat} (hWLen : w.length = K) (hWSum : 0 < w.sum)
    (hWLe : ∀ i < K, w.getD i 0 ≤ gMax)
    (hWLo : !isZMode = true → ∀ i < K, 1 ≤ w.getD i 0) :
    ∃ path : Nat → Nat × Nat,
      (∀ t, path t ∈ statesForModeS3 isZMode modeId gMax) ∧
      (∀ t < K, (path t).1 = w.getD t 0) ∧
      (∀ t, path ((t + 1) % K) ∈ nextStatesS3 isZMode modeId gMax (path t)) := by
  have hNZ : ∃ i < K, w.getD i 0 ≠ 0 := by
    by_contra h; push Not at h
    have hZ : w.sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h i (by omega); simpa [List.getD, hi] using this
    omega
  let path := schema3PathAt isZMode modeId K hK w hNZ
  have hFst : ∀ t, (path t).1 = w.getD (t % K) 0 := fun t => by
    unfold path schema3PathAt; dsimp only
    by_cases h2 : w.getD (t % K) 0 ≥ 2
    · simp only [h2, ↓reduceIte]
    · cases hZ : isZMode with
      | false =>
        have h1 : w.getD (t % K) 0 = 1 := by have := hWLo (by simp [hZ]) (t % K) (Nat.mod_lt _ hK); omega
        simp only [h1, Bool.not_false, ↓reduceIte, show ¬(1 ≥ 2) by decide]
      | true =>
        simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hm4 : modeId == 4
        · simp only [hm4, ↓reduceIte]
          by_cases h0 : w.getD (t % K) 0 = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte]
          · have h1 : w.getD (t % K) 0 = 1 := by omega
            simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        · simp only [hm4, Bool.false_eq_true, ↓reduceIte]
          by_cases h0 : w.getD (t % K) 0 = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte]
          · have h1 : w.getD (t % K) 0 = 1 := by omega
            simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hMem : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax := fun t => by
    have hLt := hWLe (t % K) (Nat.mod_lt _ hK)
    unfold path schema3PathAt statesForModeS3 statesS3; dsimp only
    by_cases h2 : w.getD (t % K) 0 ≥ 2
    · simp only [h2, ↓reduceIte]
      have hIn : (w.getD (t % K) 0, 0) ∈ (List.range (gMax - 1)).map (fun k => (k + 2, 0)) :=
        List.mem_map.mpr ⟨w.getD (t % K) 0 - 2, List.mem_range.mpr (by omega), by congr 1; omega⟩
      by_cases hm4 : modeId == 4
      · simp only [hm4, ↓reduceIte]; exact List.mem_append_right _ hIn
      · simp only [hm4, Bool.false_eq_true, ↓reduceIte]
        cases isZMode
        · simp only [Bool.not_false, ↓reduceIte]; exact List.mem_append_right _ hIn
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_right _ hIn
    · cases hZ : isZMode with
      | false =>
        have h1 : w.getD (t % K) 0 = 1 := by have := hWLo (by simp [hZ]) (t % K) (Nat.mod_lt _ hK); omega
        simp only [h1, Bool.not_false, ↓reduceIte, show ¬(1 ≥ 2) by decide]
        by_cases hm4 : modeId == 4
        · simp only [hm4, ↓reduceIte]; by_cases hgp : w.getD ((t % K + K - 1) % K) 0 ≥ 2 <;> simp only [hgp, ↓reduceIte] <;> simp
        · simp only [hm4, Bool.false_eq_true, ↓reduceIte]; by_cases hgp : w.getD ((t % K + K - 1) % K) 0 ≥ 2 <;> simp only [hgp, ↓reduceIte] <;> simp
      | true =>
        simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hm4 : modeId == 4
        · simp only [hm4, ↓reduceIte]
          by_cases h0 : w.getD (t % K) 0 = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte]; simp
          · have h1 : w.getD (t % K) 0 = 1 := by omega
            simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            by_cases h0p : w.getD ((t % K + K - 1) % K) 0 = 0
            · simp only [h0p, beq_self_eq_true, ↓reduceIte]; simp
            · simp only [beq_false_of_ne h0p, Bool.false_eq_true, ↓reduceIte]
              by_cases hgp : w.getD ((t % K + K - 1) % K) 0 ≥ 2 <;> simp only [hgp, ↓reduceIte] <;> simp
        · simp only [hm4, Bool.false_eq_true, ↓reduceIte]
          by_cases h0 : w.getD (t % K) 0 = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte]
            apply List.mem_append_left; apply List.mem_append_left
            exact List.mem_map.mpr ⟨_, List.mem_range.mpr (by
              split_ifs <;> omega), rfl⟩
          · have h1 : w.getD (t % K) 0 = 1 := by omega
            simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            apply List.mem_append_left; apply List.mem_append_right
            exact List.mem_map.mpr ⟨_, List.mem_range.mpr (by
              split_ifs <;> omega), rfl⟩
  refine ⟨path, hMem, fun t ht => by rw [hFst t, Nat.mod_eq_of_lt ht], fun t => ?_⟩
  have hMod1 : ((t + 1) % K) % K = (t + 1) % K := Nat.mod_mod _ _
  have hMemN := hMem ((t + 1) % K)
  have hPrev : (((t + 1) % K) + K - 1) % K = t % K := succ_prev_eq_mod hK
  unfold nextStatesS3
  cases hZ : isZMode with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, List.mem_filter]
    refine ⟨by
        unfold path schema3PathAt statesS3; simp only [hZ, Bool.not_false, ↓reduceIte, hMod1, hPrev]
        by_cases h2 : w.getD ((t + 1) % K) 0 ≥ 2
        · simp only [h2, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨w.getD ((t + 1) % K) 0 - 2,
            List.mem_range.mpr (by have := hWLe ((t + 1) % K) (Nat.mod_lt _ hK); omega), by congr 1; omega⟩)
        · have h1n : w.getD ((t + 1) % K) 0 = 1 := by have := hWLo (by simp [hZ]) ((t + 1) % K) (Nat.mod_lt _ hK); omega
          simp only [h1n, show ¬(1 ≥ 2) by decide, ↓reduceIte]
          by_cases hgp : w.getD (t % K) 0 ≥ 2 <;> simp only [hgp, ↓reduceIte] <;> simp, ?_⟩
    have h1 := hWLo (by simp [hZ]) (t % K) (Nat.mod_lt _ hK)
    have h1n := hWLo (by simp [hZ]) ((t + 1) % K) (Nat.mod_lt _ hK)
    rw [hFst t]
    unfold path schema3PathAt; simp only [hZ, Bool.not_false, ↓reduceIte, hMod1, hPrev]
    by_cases h2n : w.getD ((t + 1) % K) 0 ≥ 2
    · simp only [h2n, ↓reduceIte]
      have hne1 : w.getD ((t + 1) % K) 0 ≠ 1 := by omega
      by_cases h1t : w.getD (t % K) 0 = 1
      · simp only [h1t]; simp
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne1]; rfl
    · have he1n : w.getD ((t + 1) % K) 0 = 1 := by omega
      simp only [he1n, show ¬(1 ≥ 2) by decide, ↓reduceIte]
      by_cases h2t : w.getD (t % K) 0 ≥ 2
      · simp only [h2t, ↓reduceIte, show (w.getD (t % K) 0 == 1) = false from beq_false_of_ne (by omega)]; simp
      · have he1 : w.getD (t % K) 0 = 1 := by omega
        simp only [he1, show ¬(1 ≥ 2) by decide, ↓reduceIte]; simp
  | true =>
    by_cases hm4 : modeId == 4
    · simp only [hm4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hLtN := hWLe ((t + 1) % K) (Nat.mod_lt _ hK)
      have hNxtEq : path ((t + 1) % K) =
          if w.getD ((t + 1) % K) 0 ≥ 2 then (w.getD ((t + 1) % K) 0, 0)
          else if w.getD ((t + 1) % K) 0 == 0 then (0, 0)
          else (1, if w.getD (t % K) 0 == 0 then 2 else if w.getD (t % K) 0 ≥ 2 then 1 else 0) := by
        unfold path schema3PathAt; simp only [hZ, Bool.not_true, Bool.false_eq_true, hm4, ↓reduceIte, hMod1, hPrev]
      rw [hNxtEq]
      by_cases h2t : w.getD (t % K) 0 ≥ 2
      · have hSC : (path t).1 = w.getD (t % K) 0 := hFst t
        have hF1 : ((path t).1 == 0) = false := by rw [hSC]; exact beq_false_of_ne (by omega)
        have hF2 : ((path t).1 == 1) = false := by rw [hSC]; exact beq_false_of_ne (by omega)
        simp only [hF1, hF2, Bool.false_eq_true, ↓reduceIte]
        by_cases h2n : w.getD ((t + 1) % K) 0 ≥ 2
        · simp only [h2n, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨w.getD ((t + 1) % K) 0 - 2, List.mem_range.mpr (by omega), by congr 1; omega⟩)
        · by_cases h0n : w.getD ((t + 1) % K) 0 = 0
          · simp only [h0n, beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 2) by decide]; simp
          · simp only [h2n, beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte,
              show (w.getD (t % K) 0 == 0) = false from beq_false_of_ne (by omega), h2t]; simp
      · by_cases h0t : w.getD (t % K) 0 = 0
        · have hSC : (path t).1 = 0 := by rw [hFst t, h0t]
          simp only [hSC, beq_self_eq_true, ↓reduceIte]
          by_cases h2n : w.getD ((t + 1) % K) 0 ≥ 2
          · simp only [h2n, ↓reduceIte]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨w.getD ((t + 1) % K) 0 - 2, List.mem_range.mpr (by omega), by congr 1; omega⟩)
          · by_cases h0n : w.getD ((t + 1) % K) 0 = 0
            · simp only [h0n, beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 2) by decide]; simp
            · simp only [h2n, beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte, h0t, beq_self_eq_true]; simp
        · have h1t : w.getD (t % K) 0 = 1 := by omega
          have hSC : (path t).1 = 1 := by rw [hFst t, h1t]
          simp only [hSC, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h2n : w.getD ((t + 1) % K) 0 ≥ 2
          · simp only [h2n, ↓reduceIte]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨w.getD ((t + 1) % K) 0 - 2, List.mem_range.mpr (by omega), by congr 1; omega⟩)
          · by_cases h0n : w.getD ((t + 1) % K) 0 = 0
            · simp only [h0n, beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 2) by decide]; simp
            · simp only [h2n, beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte, h1t]; simp
    · simp only [hm4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hInAll : path ((t + 1) % K) ∈ statesS3 true gMax := by
        rw [hZ] at hMemN; simpa [statesForModeS3, hm4] using hMemN
      have hLtN := hWLe ((t + 1) % K) (Nat.mod_lt _ hK)
      set dpT := Nat.find (exists_nz_before_cy hK w hNZ ((t % K + K - 1) % K))
      set dnT := Nat.find (exists_nz_after_cy hK w hNZ ((t % K + 1) % K))
      set dpN := Nat.find (exists_nz_before_cy hK w hNZ (t % K))
      set dnN := Nat.find (exists_nz_after_cy hK w hNZ (((t + 1) % K + 1) % K))
      have hModT1 : (t % K + 1) % K = (t + 1) % K := by rw [Nat.mod_add_mod]
      by_cases h0t : w.getD (t % K) 0 = 0
      · have hSC : path t = (0,
            2 * (if w.getD ((((t % K + K - 1) % K) + K - dpT) % K) 0 ≥ 2 then 1 else 0) +
            (if w.getD (((t % K + 1) % K + dnT) % K) 0 ≥ 2 then 1 else 0)) := by
          unfold path schema3PathAt; simp only [hZ, hm4, h0t, Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 2) by decide, dpT, dnT]
        have hP3Eq : (((t % K + K - 1) % K) + K - dpT) % K = (t % K + K - dpN) % K :=
          prev_before_step_eq hK w hNZ h0t
        simp only [hSC, beq_self_eq_true, ↓reduceIte, List.mem_filter]
        refine ⟨hInAll, ?_⟩
        set p3 := if w.getD ((t % K + K - dpN) % K) 0 ≥ 2 then 1 else 0
        set n3 := if w.getD (((t + 1) % K + Nat.find (exists_nz_after_cy hK w hNZ ((t + 1) % K))) % K) 0 ≥ 2 then 1 else 0
        have hTip : (2 * (if w.getD ((((t % K + K - 1) % K) + K - dpT) % K) 0 ≥ 2 then 1 else 0) +
            (if w.getD (((t % K + 1) % K + dnT) % K) 0 ≥ 2 then 1 else 0)) = 2 * p3 + n3 := by
          rw [hP3Eq]; congr 2; simp only [dnT, hModT1]
        have hp3B : p3 = 0 ∨ p3 = 1 := by dsimp [p3]; split_ifs <;> simp
        have hn3B : n3 = 0 ∨ n3 = 1 := by dsimp [n3]; split_ifs <;> simp
        have hBits : ((2 * p3 + n3) >>> 1 &&& 1) = p3 ∧ ((2 * p3 + n3) &&& 1) = n3 := by
          rcases hp3B with hp | hp <;> rcases hn3B with hn | hn <;> simp [hp, hn]
        rw [hTip, hBits.1, hBits.2]
        unfold path schema3PathAt; simp only [hZ, Bool.not_true, Bool.false_eq_true, hm4, ↓reduceIte, hMod1, hPrev]
        rw [show (if w.getD ((t + 1) % K) 0 ≥ 2 then (w.getD ((t + 1) % K) 0, 0)
              else if w.getD ((t + 1) % K) 0 == 0 then
                (0, 2 * (if w.getD ((t % K + K - dpN) % K) 0 ≥ 2 then 1 else 0) +
                    (if w.getD ((((t + 1) % K + 1) % K + dnN) % K) 0 ≥ 2 then 1 else 0))
              else (1, if w.getD (t % K) 0 == 0 then
                  2 + (if w.getD ((t % K + K - dpN) % K) 0 ≥ 2 then 1 else 0)
                else (if w.getD ((t % K + K - dpN) % K) 0 ≥ 2 then 1 else 0))) = _ from rfl]
        by_cases h2n : w.getD ((t + 1) % K) 0 ≥ 2
        · have hDn0 : Nat.find (exists_nz_after_cy hK w hNZ ((t + 1) % K)) = 0 := by
            have := Nat.find_min' (exists_nz_after_cy hK w hNZ ((t + 1) % K))
              ⟨hK, by rw [Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hK)]; omega, fun j hj => by omega⟩
            omega
          have hn3_1 : n3 = 1 := by
            dsimp [n3]; simp only [hDn0, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hK), h2n, ↓reduceIte]
          simp only [h2n, hn3_1, ↓reduceIte]
          rcases hp3B with hp | hp <;> simp only [hp] <;> simp [List.getD_eq_getElem?_getD] at h2n ⊢
        · by_cases h0n : w.getD ((t + 1) % K) 0 = 0
          · have hN3Eq := after_step_eq hK w hNZ h0n
            simp only [h0n, beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 2) by decide, dpN, p3, n3]
            rw [← hN3Eq]
            by_cases hA : w.getD ((t % K + K - dpN) % K) 0 ≥ 2 <;>
              by_cases hB : w.getD (((t + 1) % K + Nat.find (exists_nz_after_cy hK w hNZ ((t + 1) % K))) % K) 0 ≥ 2 <;>
              simp
          · have h1n : w.getD ((t + 1) % K) 0 = 1 := by omega
            have hDn0 : Nat.find (exists_nz_after_cy hK w hNZ ((t + 1) % K)) = 0 := by
              have := Nat.find_min' (exists_nz_after_cy hK w hNZ ((t + 1) % K))
                ⟨hK, by rw [Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hK)]; omega, fun j hj => by omega⟩
              omega
            have hn3_0 : n3 = 0 := by
              dsimp [n3]; simp only [hDn0, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hK), h2n, ↓reduceIte]
            simp only [h1n, show ¬(1 ≥ 2) by decide, show (1 == 0) = false from rfl, h0t, beq_self_eq_true, ↓reduceIte, dpN, p3, hn3_0]
            by_cases hA : w.getD ((t % K + K - dpN) % K) 0 ≥ 2 <;> simp
      · have hSC1 : (path t).1 = w.getD (t % K) 0 := hFst t
        have hF0 : ((path t).1 == 0) = false := by rw [hSC1]; exact beq_false_of_ne h0t
        simp only [hF0, Bool.false_eq_true, ↓reduceIte, List.mem_filter]
        refine ⟨hInAll, ?_⟩
        rw [hSC1]
        have hDp0 : dpN = 0 := by
          have := Nat.find_min' (exists_nz_before_cy hK w hNZ (t % K))
            ⟨hK, by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]; exact h0t, fun j hj => by omega⟩
          omega
        have hp3Idx : (t % K + K - dpN) % K = t % K := by
          rw [hDp0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
        unfold path schema3PathAt; simp only [hZ, Bool.not_true, Bool.false_eq_true, hm4, ↓reduceIte, hMod1, hPrev]
        by_cases h2n : w.getD ((t + 1) % K) 0 ≥ 2
        · simp only [h2n, ↓reduceIte]; simp
        · by_cases h0n : w.getD ((t + 1) % K) 0 = 0
          · simp only [h0n, beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 2) by decide, dpN, hp3Idx]
            have hBit : ∀ (a b : Bool),
                ((2 * (if a then 1 else 0) + (if b then 1 else 0)) >>> 1 &&& 1) = (if a then 1 else 0) := by
              intro a b; cases a <;> cases b <;> decide
            simp only [Bool.true_and, show (0 == 1) = false from rfl, Bool.false_and, Bool.or_false,
              decide_false, beq_iff_eq]
            simpa only [decide_eq_true_eq] using hBit (decide (w.getD (t % K) 0 ≥ 2))
              (decide (w.getD ((((t + 1) % K + 1) % K + Nat.find (exists_nz_after_cy hK w hNZ (((t + 1) % K + 1) % K))) % K) 0 ≥ 2))
          · have h1n : w.getD ((t + 1) % K) 0 = 1 := by omega
            simp only [h1n, show ¬(1 ≥ 2) by decide, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              dpN, hp3Idx]
            simp; rw [← List.getD_eq_getElem?_getD]; exact h0t

/-! ## Section 4: Deterministic `DPState` Rollout (Reusing `CyclicDP.AutomatonSpec`) -/

/-- Exact `FixedSkeletonDPRealization` state-trace builder for Engine 0 (`earFm = []`)
and fixed Engine 3 (`earFu = [0], earFm = [1], earCarryG = if t = 1 then g0 else 0`). -/
theorem schema3_dp_rollout_of_filter (spec : DPFilterSpec) (hK3 : 3 ≤ spec.K)
    (_hNoC2 : spec.c2Flag = false) (hNoE1 : spec.e1Flag = false) (_hPsiOff : spec.psiMode = .off)
    (word : List Nat) (hFilt : WordMatchesDPFilter spec word none)
    (localOf : Nat → Nat) (cycleSteps : List DPTransEdge) (hLen : cycleSteps.length = spec.K)
    (hStepField : ∀ (t : Nat) (ht : t < spec.K),
      let tr := cycleSteps[t]'(by omega)
      tr.srcLocal = localOf t ∧
      tr.dstLocal = localOf ((t + 1) % spec.K) ∧
      tr.gCur = word.getD t 0 ∧
      tr.gNext = word.getD ((t + 1) % spec.K) 0 ∧
      tr.srcE1Used = false ∧ tr.srcE1Prox = 0 ∧
      tr.dstE1Used = false ∧ tr.dstE1Prox = 0 ∧
      tr.isCutStep = false ∧ tr.isCapStep = false ∧ tr.capBAdd = 0 ∧
      (spec.earFm.contains t = true → tr.earCarryG = expectedEarCarryG spec word t)) :
    ∃ (states : List DPState) (hSLen : states.length = spec.K),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState spec (localOf 0) (word.getD 0 0) 0 =
        some (states[0]'(by rw [hSLen]; omega)) ∧
      (∀ (t : Nat) (ht : t + 1 < spec.K),
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState spec t
          (states[t]'(by rw [hSLen]; omega)) (cycleSteps[t]'(by rw [hLen]; omega)) =
          some (states[t + 1]'(by rw [hSLen]; omega))) ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState spec (localOf 0) (word.getD 0 0) 0
        (states[spec.K - 1]'(by rw [hSLen]; omega)) (cycleSteps[spec.K - 1]'(by rw [hLen]; omega)) = true := by
  let e1Tr : E1StepTrace :=
    { e1Prox0 := 0, srcUsed := fun _ => false, srcProx := fun _ => 0,
      dstUsed := fun _ => false, dstProx := fun _ => 0, isCut := fun _ => false }
  have hDP := dp_trace_accepts_of_filter spec hK3 word none hFilt localOf e1Tr
    ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) ⟨hNoE1.symm, rfl⟩
    (fun _ _ => by simp [e1Tr, hNoE1, DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.validE1Transition])
    cycleSteps hLen fun t ht => by
      obtain ⟨hSL, hDL, hGC, hGN, hSU, hSP, hDU, hDP', hCut, hCap, hAdd, hEar⟩ := hStepField t ht
      exact ⟨hSL, hDL, hGC, hGN, hSU, hSP, hDU, hDP', hCut, by simp [capStepMatch, hCap, hAdd], hEar⟩
  exact ⟨DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.buildDPStates spec (localOf 0) (word.getD 0 0) 0 cycleSteps,
    hDP.1, hDP.2.1, hDP.2.2.1, hDP.2.2.2⟩

/-! ## Section 5: Table-Free `SkelS3CoverAlign` & Gauge-Shifted Telescoping -/

/-- Signed edge-weight lookup extending `BndTableS3.eLxLe` antisymmetrically across
boundary edges (`(4, 0)` ↔ `(0, 4)`) as well as all interior edges. -/
def eLxLeS3Signed (tb : BndTableS3) (ftS ftO : Nat) (vu vv : V301) (od : Int) : Int × Int :=
  if ftS == 0 && ftO == 0 then (0, 0)
  else if ftO == 0 then tb.eLxLe ftS 0 vu vv 0
  else if ftS == 0 then
    let r := tb.eLxLe ftO 0 vv vu 0; (-r.1, -r.2)
  else tb.eLxLe ftS ftO vu vv od

theorem eLxLeS3Signed_swap (tb : BndTableS3) (ftS ftO : Nat) (vu vv : V301) (od : Int) :
    eLxLeS3Signed tb ftO ftS vv vu (-od) =
      (-(eLxLeS3Signed tb ftS ftO vu vv od).1, -(eLxLeS3Signed tb ftS ftO vu vv od).2) := by
  unfold eLxLeS3Signed
  by_cases hS : ftS = 0 <;> by_cases hO : ftO = 0
  · subst hS; subst hO; simp
  · subst hS; simp [beq_false_of_ne hO]
  · subst hO; simp [beq_false_of_ne hS]
  · simp [beq_false_of_ne hS, beq_false_of_ne hO, bndTableS3_eLxLe_swap tb ftS ftO hS hO vu vv od]

/-- Exact table-free edge-flux specification for a real cover `D` matching `sk: SkelS3`. -/
structure SkelS3EdgeSpec (D : RadialStrictVoronoiCover 30 radius) (sk : SkelS3) (modeId : Nat) where
  vRole : Fin D.m → V301
  edgeFT : Fin D.m × Fin D.m → Nat × Nat × Int
  edgeFT_swap : ∀ a b : Fin D.m,
    edgeFT (b, a) = ((edgeFT (a, b)).2.1, (edgeFT (a, b)).1, -(edgeFT (a, b)).2.2)

/-- Table-free (`BndTableS3`-free, `GlobalDualWeights`-free) combinatorial isomorphism
between a real strict Voronoi cover `D` (`m = 30`, `a = 0, e1 = 0, e2 = 0`) and a
Schema-3 skeleton `sk: SkelS3` across ALL `d ∈ {2,3,4,5}`, `cSS ∈ {0,1}`,
`modeId ∈ {0,1,4,5}`, and `mirror ∈ {false, true}`. -/
structure SkelS3CoverAlign
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (sk : SkelS3) (modeId gMax : Nat) (isZMode : Bool)
    (execWord : List Nat) (path : Nat → Nat × Nat) (mirror : Bool) where
  hKPos : 0 < sk.K
  hK3 : 3 ≤ sk.K
  hK : shellCount D = sk.K
  hWLen : execWord.length = sk.K
  hWLe : ∀ i < sk.K, execWord.getD i 0 ≤ gMax
  hPathMem : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax
  hPathFst : ∀ t < sk.K, (path t).1 = execWord.getD t 0
  hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t)
  hEarFmPos : sk.cSS = 1 → 1 ≤ execWord.getD ((mkSkelMetaS3 sk modeId).fm) 0
  hModeOk : (sk.cSS = 0 ∧ (modeId = 0 ∨ modeId = 1)) ∨ (sk.cSS = 1 ∧ (modeId = 4 ∨ modeId = 5))
  hClean : oooBoundaryEdges D = ∅
  eSpec : SkelS3EdgeSpec D sk modeId
  emittedFaces : List FaceEmitS3
  emittedBnds : List BndEmitS3
  hFacesEq :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => if sk.cSS == 1 then (m.fu + t) % sk.K else t
    let ecFs := if sk.cSS == 1 then earCoreEmits sk m (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0) else []
    emittedFaces.Perm (dddFaceEmits sk m ++
      ((List.range sk.K).flatMap fun t =>
        let p := ring t
        sddFaceEmits sk m p (execWord.getD t 0) ++ (nodeIntEmits m p (execWord.getD t 0)).1 ++
        (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).1) ++ ecFs)
  hBndsEq :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => if sk.cSS == 1 then (m.fu + t) % sk.K else t
    emittedBnds.Perm ((List.range sk.K).flatMap fun t =>
      let p := ring t
      (nodeIntEmits m p (execWord.getD t 0)).2 ++
      (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).2)
  faceIdxOf : D.Face → Nat
  faceIdx_lt : ∀ f : D.Face, faceIdxOf f < emittedFaces.length
  faceIdx_perm : ((Finset.univ : Finset D.Face).toList.map faceIdxOf).Perm (List.range emittedFaces.length)
  face_match : ∀ f : D.Face,
    let d := emittedFaces[faceIdxOf f]'(faceIdx_lt f)
    ∃ v0 v1 v2 : Fin D.m,
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      eSpec.vRole v0 = d.v0 ∧ eSpec.vRole v1 = d.v1 ∧ eSpec.vRole v2 = d.v2 ∧
      (let p0 := if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)
       let p1 := if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)
       let p2 := if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)
       (if mirror then
          (eSpec.edgeFT p0 = (d.ft0O, d.ft0S, -d.od0) ∧ eSpec.vRole p0.1 = d.e0v ∧ eSpec.vRole p0.2 = d.e0u) ∧
          (eSpec.edgeFT p1 = (d.ft1O, d.ft1S, -d.od1) ∧ eSpec.vRole p1.1 = d.e1v ∧ eSpec.vRole p1.2 = d.e1u) ∧
          (eSpec.edgeFT p2 = (d.ft2O, d.ft2S, -d.od2) ∧ eSpec.vRole p2.1 = d.e2v ∧ eSpec.vRole p2.2 = d.e2u)
        else
          (eSpec.edgeFT p0 = (d.ft0S, d.ft0O, d.od0) ∧ eSpec.vRole p0.1 = d.e0u ∧ eSpec.vRole p0.2 = d.e0v) ∧
          (eSpec.edgeFT p1 = (d.ft1S, d.ft1O, d.od1) ∧ eSpec.vRole p1.1 = d.e1u ∧ eSpec.vRole p1.2 = d.e1v) ∧
          (eSpec.edgeFT p2 = (d.ft2S, d.ft2O, d.od2) ∧ eSpec.vRole p2.1 = d.e2u ∧ eSpec.vRole p2.2 = d.e2v)) ∧
       (d.ft0O = 0 → d.ft0S ≠ 0 ∧ d.od0 = 0) ∧
       (d.ft1O = 0 → d.ft1S ≠ 0 ∧ d.od1 = 0) ∧
       (d.ft2O = 0 → d.ft2S ≠ 0 ∧ d.od2 = 0) ∧
       d.ft0S ≠ 0 ∧ d.ft1S ≠ 0 ∧ d.ft2S ≠ 0)
  bndIdxOf : Fin D.B → Nat
  bndIdx_lt : ∀ k : Fin D.B, bndIdxOf k < emittedBnds.length
  bndIdx_perm : ((Finset.univ : Finset (Fin D.B)).toList.map bndIdxOf).Perm (List.range emittedBnds.length)
  bnd_match : ∀ k : Fin D.B,
    let d := emittedBnds[bndIdxOf k]'(bndIdx_lt k)
    let ui := D.boundary.owner k; let uj := D.boundary.owner (D.boundary.next k)
    d.oa = (if mirror then eSpec.vRole uj else eSpec.vRole ui) ∧
    d.ob = (if mirror then eSpec.vRole ui else eSpec.vRole uj) ∧
    (eSpec.edgeFT (ui, uj) = if mirror then (0, 4, 0) else (4, 0, 0))
  hIntVerts :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => if sk.cSS == 1 then (m.fu + t) % sk.K else t
    ((Finset.univ.filter (· ∈ D.interiorSites)).toList.map eSpec.vRole).Perm
      ((List.range sk.d).map (fun dj => m.dv.getD dj default) ++
       (List.range sk.K).map (fun t => m.sv (ring t) (execWord.getD t 0)))

/-- Build `GlobalDualWeights D` from any `BndTableS3` and `SkelS3EdgeSpec`,
setting `wL = wR = 0` (`e1 = 0` across all `10` `k3Tree` cells) and flipping `(p1, p2)`
signs when `mirror = true`. -/
noncomputable def buildGlobalDualWeightsS3
    (D : RadialStrictVoronoiCover 30 radius) {sk : SkelS3} {modeId : Nat}
    (es : SkelS3EdgeSpec D sk modeId) (tb : BndTableS3) (mirror : Bool) : GlobalDualWeights D where
  L := (tb.L : ℝ) / (tb.den : ℝ)
  p := fun v => (tb.pv (es.vRole v) : ℝ) / (tb.den : ℝ)
  lx := fun e =>
    let ft := es.edgeFT e
    let r := eLxLeS3Signed tb ft.1 ft.2.1 (es.vRole e.1) (es.vRole e.2) ft.2.2
    ((if mirror then -r.1 else r.1 : Int) : ℝ) / (tb.den : ℝ)
  le := fun e =>
    let ft := es.edgeFT e
    let r := eLxLeS3Signed tb ft.1 ft.2.1 (es.vRole e.1) (es.vRole e.2) ft.2.2
    ((if mirror then -r.2 else r.2 : Int) : ℝ) / (tb.den : ℝ)
  lx_antisymm := fun e => by
    have h := eLxLeS3Signed_swap tb (es.edgeFT e).1 (es.edgeFT e).2.1
      (es.vRole e.1) (es.vRole e.2) (es.edgeFT e).2.2
    have hS : es.edgeFT (e.2, e.1) = ((es.edgeFT e).2.1, (es.edgeFT e).1, -(es.edgeFT e).2.2) :=
      es.edgeFT_swap e.1 e.2
    change ((if mirror then -(eLxLeS3Signed tb (es.edgeFT (e.2, e.1)).1 (es.edgeFT (e.2, e.1)).2.1
      (es.vRole e.2) (es.vRole e.1) (es.edgeFT (e.2, e.1)).2.2).1
      else (eLxLeS3Signed tb (es.edgeFT (e.2, e.1)).1 (es.edgeFT (e.2, e.1)).2.1
      (es.vRole e.2) (es.vRole e.1) (es.edgeFT (e.2, e.1)).2.2).1 : Int) : ℝ) / (tb.den : ℝ) = _
    cases mirror <;> simp only [hS, h, neg_neg, Int.cast_neg, neg_div, Bool.false_eq_true, ↓reduceIte]
  le_antisymm := fun e => by
    have h := eLxLeS3Signed_swap tb (es.edgeFT e).1 (es.edgeFT e).2.1
      (es.vRole e.1) (es.vRole e.2) (es.edgeFT e).2.2
    have hS : es.edgeFT (e.2, e.1) = ((es.edgeFT e).2.1, (es.edgeFT e).1, -(es.edgeFT e).2.2) :=
      es.edgeFT_swap e.1 e.2
    change ((if mirror then -(eLxLeS3Signed tb (es.edgeFT (e.2, e.1)).1 (es.edgeFT (e.2, e.1)).2.1
      (es.vRole e.2) (es.vRole e.1) (es.edgeFT (e.2, e.1)).2.2).2
      else (eLxLeS3Signed tb (es.edgeFT (e.2, e.1)).1 (es.edgeFT (e.2, e.1)).2.1
      (es.vRole e.2) (es.vRole e.1) (es.edgeFT (e.2, e.1)).2.2).2 : Int) : ℝ) / (tb.den : ℝ) = _
    cases mirror <;> simp only [hS, h, neg_neg, Int.cast_neg, neg_div, Bool.false_eq_true, ↓reduceIte]
  phi1 := fun v =>
    let z := (tb.p1Map.find? (es.vRole v)).getD 0
    ((if mirror then -z else z : Int) : ℝ) / (tb.den : ℝ)
  phi2 := fun v =>
    let z := (tb.p2Map.find? (es.vRole v)).getD 0
    ((if mirror then -z else z : Int) : ℝ) / (tb.den : ℝ)
  wL := fun _ => 0
  wR := fun _ => 0

private theorem sortFace3S3_eq_sortFace3 (a b c : Int × Int × Int) :
    sortFace3S3 a b c = sortFace3 a b c := rfl

private theorem eLxLeS3Signed_eq_eLxLe (tb : BndTableS3) {ftS ftO : Nat} {vu vv : V301} {od : Int}
    (hS : ftS ≠ 0) (hBnd : ftO = 0 → od = 0) :
    eLxLeS3Signed tb ftS ftO vu vv od = tb.eLxLe ftS ftO vu vv od := by
  unfold eLxLeS3Signed
  by_cases hO : ftO = 0
  · subst hO; simp [beq_false_of_ne hS, hBnd rfl]
  · simp [beq_false_of_ne hS, beq_false_of_ne hO]

private theorem mkRat_cast_real_s3 {z den : Int} (hden : 0 < den) :
    ((mkRat z den.toNat : ℚ) : ℝ) = (z : ℝ) / (den : ℝ) := by
  rw [Rat.mkRat_eq_div]; push_cast
  have hd : (den.toNat : ℝ) = (den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
  rw [hd]

private theorem finset_sum_eq_list_map_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (∑ x ∈ s, f x) = (s.toList.map f).sum := by
  exact (Finset.sum_map_toList s f).symm

private theorem hPi_add_real (den x y : Int) :
    (if x + y == 0 then (0 : ℝ) else ((x + y : Int) : ℝ) / (den : ℝ) * Real.pi) =
    (if x == 0 then 0 else (x : ℝ) / (den : ℝ) * Real.pi) +
    (if y == 0 then 0 else (y : ℝ) / (den : ℝ) * Real.pi) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · by_cases hxy : x + y = 0
      · have hye : y = -x := by omega
        subst hye; simp [hx]; ring
      · simp only [hx, hy, hxy, beq_iff_eq, ↓reduceIte]; push_cast; ring

private theorem list_getElem_of_eq {α : Type} {l1 l2 : List α} (he : l1 = l2) {i : Nat}
    (h1 : i < l1.length) : l2[i]'(he ▸ h1) = l1[i]'h1 := by
  subst he; rfl

/-- **Master Schema-3 Gauge-Shifted Telescoping Theorem** (`d ∈ {2,3,4,5}`, `cSS ∈ {0,1}`,
`modeId ∈ {0,1,4,5}`, `mirror ∈ {false, true}`). -/
theorem schema3_telescoping_of_align
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {sk : SkelS3} {modeId gMax : Nat} {isZMode : Bool}
    {execWord : List Nat} {path : Nat → Nat × Nat} {mirror : Bool}
    (align : SkelS3CoverAlign D hT ha0 sk modeId gMax isZMode execWord path mirror)
    {tb : BndTableS3} (hDenPos : 0 < tb.den) (hTbMode : tb.modeId = modeId)
    {faceB bndB : Array Int} {pl : K2PoolS3}
    (hFB : faceB.size = pl.fList.size) (hBB : bndB.size = pl.bList.size)
    (hFCert : ∀ (i : Nat) (hi : i < pl.fList.size),
      K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (pl.fList[i]'hi)))
        (faceB.getD i 0))
    (hBCert : ∀ (j : Nat) (hj : j < pl.bList.size),
      K2BoundaryCert
        (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey 218039432 1000000000 (pl.bList[j]'hj)))
        (bndB.getD j 0))
    (fixedTm : TermSpecS3) (nodeTm transTm : Nat → TermSpecS3) (earTm : TermSpecS3)
    (hFixM :
      let m := mkSkelMetaS3 sk modeId
      TermS3Models tb pl fixedTm (dddFaceEmits sk m) []
        (emitsPiNum tb (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum)
          (dddFaceEmits sk m) []))
    (hNodeM : ∀ t < sk.K,
      let m := mkSkelMetaS3 sk modeId
      let p := if sk.cSS == 1 then (m.fu + t) % sk.K else t
      let ie := nodeIntEmits m p (execWord.getD t 0)
      TermS3Models tb pl (nodeTm t) (sddFaceEmits sk m p (execWord.getD t 0) ++ ie.1) ie.2
        (emitsPiNum tb (-2 * tb.pv (m.sv p (execWord.getD t 0))) (sddFaceEmits sk m p (execWord.getD t 0) ++ ie.1) ie.2))
    (hTransM : ∀ t < sk.K,
      let m := mkSkelMetaS3 sk modeId
      let p := if sk.cSS == 1 then (m.fu + t) % sk.K else t
      let te := transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))
      TermS3Models tb pl (transTm t) te.1 te.2 (emitsPiNum tb 0 te.1 te.2))
    (hEarM :
      let m := mkSkelMetaS3 sk modeId
      let ecFs := if sk.cSS == 1 then earCoreEmits sk m (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0) else []
      TermS3Models tb pl earTm ecFs [] (emitsPiNum tb 0 ecFs [])) :
    0 ≤ evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
          ⟨fixedTm.1, fixedTm.2.1, fixedTm.2.2⟩ +
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
          ⟨earTm.1, earTm.2.1, earTm.2.2⟩ +
        ((List.range sk.K).map fun t =>
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ⟨(nodeTm t).1, (nodeTm t).2.1, (nodeTm t).2.2⟩ +
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ⟨(transTm t).1, (transTm t).2.1, (transTm t).2.2⟩).sum := by
  let _ := hTbMode; let _ := hFB; let _ := hBB
  let m := mkSkelMetaS3 sk modeId
  let ring := fun t => if sk.cSS == 1 then (m.fu + t) % sk.K else t
  let ecFs := if sk.cSS == 1 then earCoreEmits sk m (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0) else []
  let allStepFs := (List.range sk.K).flatMap fun t =>
    sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
    (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1
  let allStepBs := (List.range sk.K).flatMap fun t =>
    (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
    (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2
  let totFs := dddFaceEmits sk m ++ allStepFs ++ ecFs
  let totBs := allStepBs
  let totPi := emitsPiNum tb
    (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum -
     ((List.range sk.K).map fun t => 2 * tb.pv (m.sv (ring t) (execWord.getD t 0))).sum)
    totFs totBs
  have hStepsM : TermS3Models tb pl
      ((List.range sk.K).foldl (fun acc t => mergeTmS3 acc (mergeTmS3 (nodeTm t) (transTm t))) (#[], #[], 0))
      allStepFs allStepBs
      (emitsPiNum tb (-((List.range sk.K).map fun t => 2 * tb.pv (m.sv (ring t) (execWord.getD t 0))).sum)
        allStepFs allStepBs) := by
    have hAux : ∀ (R : List Nat) (acc : TermSpecS3) (af : List FaceEmitS3) (ab : List BndEmitS3) (ap : Int),
        (∀ t ∈ R, t < sk.K) → TermS3Models tb pl acc af ab ap →
        TermS3Models tb pl
          (R.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc)
          (af ++ R.flatMap fun t =>
            sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1)
          (ab ++ R.flatMap fun t =>
            (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2)
          (ap - (R.map fun t => 2 * tb.pv (m.sv (ring t) (execWord.getD t 0))).sum +
            ((R.flatMap fun t =>
              sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
              (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1).map (·.shiftC tb)).sum -
            ((R.flatMap fun t =>
              (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
              (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2).map (·.shiftC tb)).sum) := by
      intro R; induction R with
      | nil => intro _ _ _ _ _ h; simpa using h
      | cons t rest ih =>
        intro acc af ab ap hR hA; simp only [List.foldl_cons, List.flatMap_cons]
        have ht := hR t List.mem_cons_self
        have hM1 := termS3Models_merge hA (termS3Models_merge (hNodeM t ht) (hTransM t ht))
        have hRec := ih _ _ _ _ (fun x hx => hR x (List.mem_cons_of_mem _ hx)) hM1
        have hfEq : af ++ (t :: rest).flatMap (fun t =>
            sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1) =
          (af ++ (sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1)) ++
          rest.flatMap (fun t =>
            sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1) := by
          simp only [List.flatMap_cons, List.append_assoc]
        have hbEq : ab ++ (t :: rest).flatMap (fun t =>
            (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2) =
          (ab ++ ((nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2)) ++
          rest.flatMap (fun t =>
            (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2) := by
          simp only [List.flatMap_cons, List.append_assoc]
        refine ⟨hfEq ▸ hRec.f_len,
          fun i hi => by
            have h := hRec.f_at i (hfEq ▸ hi)
            exact ⟨h.1, h.2.trans (congrArg _ (list_getElem_of_eq hfEq hi))⟩,
          hbEq ▸ hRec.b_len,
          fun j hj => by
            have h := hRec.b_at j (hbEq ▸ hj)
            exact ⟨h.1, h.2.trans (congrArg _ (list_getElem_of_eq hbEq hj))⟩,
          by rw [hRec.pi_eq]; unfold emitsPiNum; simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]; ring⟩
    have hA0 := hAux (List.range sk.K) (#[], #[], 0) [] [] 0 (fun _ ht => List.mem_range.mp ht) (termS3Models_empty tb pl 0)
    refine ⟨by simpa only [allStepFs, List.nil_append] using hA0.f_len,
      fun i hi => by
        have h := hA0.f_at i (by simpa only [allStepFs, List.nil_append] using hi)
        exact ⟨h.1, by simpa only [allStepFs, List.nil_append] using h.2⟩,
      by simpa only [allStepBs, List.nil_append] using hA0.b_len,
      fun j hj => by
        have h := hA0.b_at j (by simpa only [allStepBs, List.nil_append] using hj)
        exact ⟨h.1, by simpa only [allStepBs, List.nil_append] using h.2⟩,
      by rw [hA0.pi_eq]; unfold emitsPiNum; simp only [allStepFs, allStepBs]; ring⟩
  set stepTm := (List.range sk.K).foldl (fun acc t => mergeTmS3 acc (mergeTmS3 (nodeTm t) (transTm t))) (#[], #[], 0)
  set totTm := mergeTmS3 (mergeTmS3 fixedTm stepTm) earTm
  have hTotM : TermS3Models tb pl totTm totFs totBs totPi := by
    have hm := termS3Models_merge (termS3Models_merge hFixM hStepsM) hEarM
    refine ⟨hm.f_len, hm.f_at, by simpa only [totBs, List.nil_append, List.append_nil] using hm.b_len,
      fun j hj => by
        have h := hm.b_at j (by simpa only [List.nil_append, List.append_nil] using hj)
        exact ⟨h.1, by simpa only [totBs, List.nil_append, List.append_nil] using h.2⟩, ?_⟩
    rw [hm.pi_eq]; unfold totPi emitsPiNum; simp [totFs, totBs, List.map_append, List.sum_append, m, ring, ecFs]; ring
  have hSumEq :
      evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨fixedTm.1, fixedTm.2.1, fixedTm.2.2⟩ +
      evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ +
      ((List.range sk.K).map fun t =>
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nodeTm t).1, (nodeTm t).2.1, (nodeTm t).2.2⟩ +
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(transTm t).1, (transTm t).2.1, (transTm t).2.2⟩).sum =
      evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨totTm.1, totTm.2.1, totTm.2.2⟩ := by
    have hMerge (a b : TermSpecS3) :
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(mergeTmS3 a b).1, (mergeTmS3 a b).2.1, (mergeTmS3 a b).2.2⟩ =
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨a.1, a.2.1, a.2.2⟩ +
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨b.1, b.2.1, b.2.2⟩ := by
      unfold evalTableTermReal mergeTmS3
      simp only [Array.toList_append, List.map_append, List.sum_append]
      rw [hPi_add_real]; ring
    have hFoldSum : ∀ (L : List Nat) (acc : TermSpecS3),
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
          ⟨(L.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc).1,
           (L.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc).2.1,
           (L.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc).2.2⟩ =
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨acc.1, acc.2.1, acc.2.2⟩ +
        (L.map fun t =>
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nodeTm t).1, (nodeTm t).2.1, (nodeTm t).2.2⟩ +
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(transTm t).1, (transTm t).2.1, (transTm t).2.2⟩).sum := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons t rest ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, hMerge, hMerge]; ring
    dsimp only [totTm]; rw [hMerge, hMerge, hFoldSum]; simp [evalTableTermReal]; ring
  rw [hSumEq]
  let W := buildGlobalDualWeightsS3 D align.eSpec tb mirror
  let hU := hT.1
  let hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := mkRat_cast_real_s3 hDenPos
  have hPermBij : ∀ {α : Type} (l1 l2 : List α), l1.Perm l2 →
      ∃ e : Fin l1.length ≃ Fin l2.length, ∀ i : Fin l1.length, l2[e i] = l1[i] := by
    intro α l1 l2 hP; induction hP with
    | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
    | cons _ _ ih =>
      obtain ⟨e, he⟩ := ih
      exact ⟨{ toFun := fun i => Fin.cases ⟨0, by simp⟩ (fun j => (e j).succ) i
               invFun := fun i => Fin.cases ⟨0, by simp⟩ (fun j => (e.symm j).succ) i
               left_inv := fun i => Fin.cases rfl (fun _ => by simp) i
               right_inv := fun i => Fin.cases rfl (fun _ => by simp) i },
             fun i => Fin.cases rfl (fun j => he j) i⟩
    | swap _ _ l =>
      exact ⟨{ toFun := fun i => if h0 : i.val = 0 then ⟨1, by simp⟩ else if h1 : i.val = 1 then ⟨0, by simp⟩ else ⟨i.val, by simpa using i.isLt⟩
               invFun := fun i => if h0 : i.val = 0 then ⟨1, by simp⟩ else if h1 : i.val = 1 then ⟨0, by simp⟩ else ⟨i.val, by simpa using i.isLt⟩
               left_inv := fun i => Fin.ext (by dsimp; by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [h0, h1])
               right_inv := fun i => Fin.ext (by dsimp; by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [h0, h1]) },
             fun i => by
               rcases i with ⟨iv, hi⟩
               match iv with
               | 0 => rfl
               | 1 => rfl
               | n + 2 => rfl⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨e1, he1⟩ := ih1; obtain ⟨e2, he2⟩ := ih2
      exact ⟨e1.trans e2, fun i => (he2 (e1 i)).trans (he1 i)⟩
  obtain ⟨eF, heF⟩ := hPermBij align.emittedFaces totFs align.hFacesEq
  obtain ⟨eB, heB⟩ := hPermBij align.emittedBnds totBs align.hBndsEq
  let faceTotPos (f : D.Face) : Fin totFs.length := eF ⟨align.faceIdxOf f, align.faceIdx_lt f⟩
  let bndTotPos (k : Fin D.B) : Fin totBs.length := eB ⟨align.bndIdxOf k, align.bndIdx_lt k⟩
  let faceSlot (f : D.Face) : Nat := totTm.1[(faceTotPos f).val]?.getD 0
  let bndSlot (k : Fin D.B) : Nat := totTm.2.1[(bndTotPos k).val]?.getD 0
  let faceShift (f : D.Face) : ℝ := (((totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb : Int) : ℝ) / (tb.den : ℝ)
  let bndShift (k : Fin D.B) : ℝ := (((-(totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb : Int) : ℝ) / (tb.den : ℝ))
  let certDummy : FixedSkeletonDPCert :=
    { schemaMode := .k3Engine0 .all 2, nTarget := 30, BFull := D.B, K := 1, d := 2,
      den := tb.den, kTables := 1,
      filter :=
        { K := 1, B0 := D.B, gLo := 0, gHi := 0, gMaxTip := 0,
          c2Flag := false, e1Flag := false, psiMode := .off,
          posLo := #[], posHi := #[], isOrd := #[], earFu := [], earFm := [],
          reqHasZero := none, reqDegS5 := none, reqNonportZ := none, reqMaxG2 := none,
          reqNoOrd00 := none, reqNoOrd000 := none, exclWords := [] },
      startStates := #[], motherTables := #[], tableDiffs := #[],
      faceBounds := faceB, bndBounds := bndB,
      fixedTerms := #[⟨totTm.1, totTm.2.1, totTm.2.2⟩], stepEdges := #[] }
  have hFaceLe : ∀ f : D.Face,
      dualFaceWeight W f ≤ oracleBoundVal certDummy.faceBounds (faceSlot f) + faceShift f * Real.pi := by
    intro f
    have hDEq : totFs[(faceTotPos f).val]'(faceTotPos f).isLt = align.emittedFaces[align.faceIdxOf f]'(align.faceIdx_lt f) :=
      heF ⟨align.faceIdxOf f, align.faceIdx_lt f⟩
    set d := totFs[(faceTotPos f).val]'(faceTotPos f).isLt
    have hFM := align.face_match f; rw [← hDEq] at hFM
    obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2,
      hEs, hb0, hb1, hb2, hs0, hs1, hs2⟩ := hFM
    obtain ⟨hIdxLt, hKeyEq⟩ := hTotM.f_at (faceTotPos f).val (faceTotPos f).isLt
    have hLtF : (faceTotPos f).val < totTm.1.size := by rw [hTotM.f_len]; exact (faceTotPos f).isLt
    have hSlotEq : totTm.1.getD (faceTotPos f).val 0 = faceSlot f := by
      simp only [faceSlot, Array.getD, hLtF, ↓reduceDIte, Array.getElem?_eq_getElem hLtF]; rfl
    rw [hSlotEq] at hIdxLt hKeyEq
    have hCert0 := hFCert (faceSlot f) hIdxLt
    have hKeyGet : pl.fList[faceSlot f]'hIdxLt = d.toKey tb := by
      simpa [Array.getD, hIdxLt] using hKeyEq
    rw [hKeyGet] at hCert0
    let p0 := tb.pv d.v0; let p1 := tb.pv d.v1; let p2 := tb.pv d.v2
    let e0 := tb.eLxLe d.ft0S d.ft0O d.e0u d.e0v d.od0
    let e1 := tb.eLxLe d.ft1S d.ft1O d.e1u d.e1v d.od1
    let e2 := tb.eLxLe d.ft2S d.ft2O d.e2u d.e2v d.od2
    have hEdgeMir : ∀ (p : Fin D.m × Fin D.m) (ftS ftO : Nat) (eu ev : V301) (od : Int),
        (if mirror then align.eSpec.edgeFT p = (ftO, ftS, -od) ∧ align.eSpec.vRole p.1 = ev ∧ align.eSpec.vRole p.2 = eu
         else align.eSpec.edgeFT p = (ftS, ftO, od) ∧ align.eSpec.vRole p.1 = eu ∧ align.eSpec.vRole p.2 = ev) →
        ftS ≠ 0 → (ftO = 0 → od = 0) →
        (tb.eLxLe ftS ftO eu ev od).1 / (tb.den : ℝ) = W.lx p ∧
        (tb.eLxLe ftS ftO eu ev od).2 / (tb.den : ℝ) = W.le p := by
      intro p ftS ftO eu ev od hM hS hBnd
      cases hMir : mirror with
      | false =>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hM
        simp only [W, buildGlobalDualWeightsS3, hMir, Bool.false_eq_true, ↓reduceIte,
          hM.1, hM.2.1, hM.2.2, eLxLeS3Signed_eq_eLxLe tb hS hBnd, and_self]
      | true =>
        simp only [hMir, ↓reduceIte] at hM
        have hSw := eLxLeS3Signed_swap tb ftS ftO eu ev od
        simp only [W, buildGlobalDualWeightsS3, hMir, ↓reduceIte, hM.1, hM.2.1, hM.2.2,
          hSw, neg_neg, eLxLeS3Signed_eq_eLxLe tb hS hBnd, and_self]
    have hE0 : if mirror then
        align.eSpec.edgeFT (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) = (d.ft0O, d.ft0S, -d.od0) ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).1 = d.e0v ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).2 = d.e0u
      else
        align.eSpec.edgeFT (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) = (d.ft0S, d.ft0O, d.od0) ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).1 = d.e0u ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).2 = d.e0v := by
      rcases Bool.eq_false_or_eq_true mirror with hMir | hMir <;>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hEs ⊢ <;> exact hEs.1
    have hE1 : if mirror then
        align.eSpec.edgeFT (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) = (d.ft1O, d.ft1S, -d.od1) ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).1 = d.e1v ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).2 = d.e1u
      else
        align.eSpec.edgeFT (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) = (d.ft1S, d.ft1O, d.od1) ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).1 = d.e1u ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).2 = d.e1v := by
      rcases Bool.eq_false_or_eq_true mirror with hMir | hMir <;>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hEs ⊢ <;> exact hEs.2.1
    have hE2 : if mirror then
        align.eSpec.edgeFT (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) = (d.ft2O, d.ft2S, -d.od2) ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).1 = d.e2v ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).2 = d.e2u
      else
        align.eSpec.edgeFT (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) = (d.ft2S, d.ft2O, d.od2) ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).1 = d.e2u ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).2 = d.e2v := by
      rcases Bool.eq_false_or_eq_true mirror with hMir | hMir <;>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hEs ⊢ <;> exact hEs.2.2
    let A : FaceVertexAlignment D W f (mkUnshiftedFaceSpec tb.den p0 e0.1 e0.2 p1 e1.1 e1.2 p2 e2.1 e2.2) :=
      { v0, v1, v2, h01, h12, h02, hv0, hv1, hv2
        hp0 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeightsS3, hRat, p0, hr0]
        hp1 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeightsS3, hRat, p1, hr1]
        hp2 := by simp [mkUnshiftedFaceSpec, W, buildGlobalDualWeightsS3, hRat, p2, hr2]
        hl0 := by
          simp only [mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE0 hs0 (fun h => (hb0 h).2)).1.trans (by split_ifs <;> rfl)
        hl1 := by
          simp only [mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE1 hs1 (fun h => (hb1 h).2)).1.trans (by split_ifs <;> rfl)
        hl2 := by
          simp only [mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE2 hs2 (fun h => (hb2 h).2)).1.trans (by split_ifs <;> rfl)
        hm0 := by
          simp only [mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE0 hs0 (fun h => (hb0 h).2)).2.trans (by split_ifs <;> rfl)
        hm1 := by
          simp only [mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE1 hs1 (fun h => (hb1 h).2)).2.trans (by split_ifs <;> rfl)
        hm2 := by
          simp only [mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE2 hs2 (fun h => (hb2 h).2)).2.trans (by split_ifs <;> rfl) }
    exact dualFaceWeight_le_of_shiftedFaceKey D hU W f hDenPos A (by
      dsimp only [FaceEmitS3.toKey, FaceEmitS3.shiftC, d, p0, p1, p2, e0, e1, e2] at hCert0 ⊢
      rw [sortFace3S3_eq_sortFace3] at hCert0
      exact hCert0)
  have hBndLe : ∀ k : Fin D.B,
      dualBoundaryWeight W k ≤ oracleBoundVal certDummy.bndBounds (bndSlot k) + bndShift k * Real.pi := by
    intro k
    have hDEq : totBs[(bndTotPos k).val]'(bndTotPos k).isLt = align.emittedBnds[align.bndIdxOf k]'(align.bndIdx_lt k) :=
      heB ⟨align.bndIdxOf k, align.bndIdx_lt k⟩
    have hBM := align.bnd_match k; rw [← hDEq] at hBM
    obtain ⟨hOa, hOb, hFT⟩ := hBM
    obtain ⟨hIdxLt, hKeyEq⟩ := hTotM.b_at (bndTotPos k).val (bndTotPos k).isLt
    have hLtB : (bndTotPos k).val < totTm.2.1.size := by rw [hTotM.b_len]; exact (bndTotPos k).isLt
    have hSlotEq : totTm.2.1.getD (bndTotPos k).val 0 = bndSlot k := by
      simp only [bndSlot, Array.getD, hLtB, ↓reduceDIte, Array.getElem?_eq_getElem hLtB]; rfl
    rw [hSlotEq] at hIdxLt hKeyEq
    have hCert0 := hBCert (bndSlot k) hIdxLt
    have hKeyGet : pl.bList[bndSlot k]'hIdxLt = (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).toKey tb := by
      have hK := hKeyEq; simp only [Array.getD, hIdxLt, ↓reduceDIte] at hK; exact hK
    rw [hKeyGet] at hCert0; unfold BndEmitS3.toKey at hCert0
    set ui := D.boundary.owner k; set uj := D.boundary.owner (D.boundary.next k)
    have hNegRat (z : Int) : -(mkRat z tb.den.toNat : ℚ) = mkRat (-z) tb.den.toNat := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; push_cast; ring
    have hOwner1 : DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep D 1 k = D.boundary.next k := by
      simp [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerStep]
    cases hMir : mirror with
    | false =>
      simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hOa hOb hFT
      let A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
          (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
            (tb.pv (align.eSpec.vRole ui)) (tb.pv (align.eSpec.vRole uj))
            (tb.eLxLe 4 0 (align.eSpec.vRole ui) (align.eSpec.vRole uj) 0).1
            (tb.eLxLe 4 0 (align.eSpec.vRole ui) (align.eSpec.vRole uj) 0).2
            ((tb.p1Map.find? (align.eSpec.vRole ui)).getD 0)
            ((tb.p1Map.find? (align.eSpec.vRole uj)).getD 0)
            ((tb.p2Map.find? (align.eSpec.vRole ui)).getD 0)
            ((tb.p2Map.find? (align.eSpec.vRole uj)).getD 0) 0 0 false) :=
        { hL := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpi := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpj := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; rfl
          hlx := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hle := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hp1i := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp1j := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hp2i := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp2j := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hwi := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3]
          hwj := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3] }
      have hC := dualBoundaryWeight_le_of_shiftedBndKey D hU W k hDenPos A
        (by simpa [ofNKBoundarySpec, NativeKernel.VoronoiK2.bndSpecOfIntKey, bndSpecOfIntKey, hOa, hOb, BndEmitS3.shiftC] using hCert0)
      exact hC.trans_eq (by simp [oracleBoundVal, certDummy, bndShift, BndEmitS3.shiftC, hOa, hOb, Int.cast_neg, neg_div])
    | true =>
      simp only [hMir, ↓reduceIte] at hOa hOb hFT
      have hSwap := k2BoundaryCert_mirror_swap hCert0
      have hMinComm : min (tb.pv (align.eSpec.vRole uj)) (tb.pv (align.eSpec.vRole ui)) =
          min (tb.pv (align.eSpec.vRole ui)) (tb.pv (align.eSpec.vRole uj)) := min_comm _ _
      simp only [DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.mirrorSwapBoundarySpec, ofNKBoundarySpec,
        NativeKernel.VoronoiK2.bndSpecOfIntKey, hOa, hOb,
        BndEmitS3.shiftC, hMinComm, hNegRat] at hSwap
      let A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
          (mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
            (tb.pv (align.eSpec.vRole ui)) (tb.pv (align.eSpec.vRole uj))
            (tb.eLxLe 4 0 (align.eSpec.vRole uj) (align.eSpec.vRole ui) 0).1
            (tb.eLxLe 4 0 (align.eSpec.vRole uj) (align.eSpec.vRole ui) 0).2
            (-((tb.p1Map.find? (align.eSpec.vRole ui)).getD 0))
            (-((tb.p1Map.find? (align.eSpec.vRole uj)).getD 0))
            (-((tb.p2Map.find? (align.eSpec.vRole ui)).getD 0))
            (-((tb.p2Map.find? (align.eSpec.vRole uj)).getD 0)) 0 0 false) :=
        { hL := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpi := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpj := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; rfl
          hlx := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hle := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hp1i := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp1j := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hp2i := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp2j := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hwi := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3]
          hwj := by unfold mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3] }
      have hC := dualBoundaryWeight_le_of_shiftedBndKey D hU W k hDenPos A
        (by simpa [bndSpecOfIntKey, BndEmitS3.shiftC, hOa, hOb, hMinComm] using hSwap)
      exact hC.trans_eq (by
        simp only [oracleBoundVal, certDummy, bndShift, BndEmitS3.shiftC, hOa, hOb, hMinComm, Int.cast_neg, neg_div]
        congr 1; exact congrArg (fun a : Int => (a : ℝ) / (S : ℝ)) (by by_cases hl : bndSlot k < bndB.size <;> simp [hl]))
  have hFPerm : ((Finset.univ : Finset D.Face).toList.map faceSlot).Perm
      (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableFaceIdxs certDummy [] 0) := by
    have h1 : ((Finset.univ : Finset D.Face).toList.map fun f => (faceTotPos f).val).Perm (List.range totFs.length) := by
      have hEq1 : (Finset.univ : Finset D.Face).toList.map (fun f => (faceTotPos f).val) =
          ((Finset.univ : Finset D.Face).toList.map align.faceIdxOf).map
            (fun i => if hi : i < align.emittedFaces.length then (eF ⟨i, hi⟩).val else 0) := by
        rw [List.map_map]; apply List.map_congr_left; intro f _; simp only [Function.comp_def, faceTotPos, align.faceIdx_lt f, ↓reduceDIte]
      have hFinP : ((List.range align.emittedFaces.length).map
          (fun i => if hi : i < align.emittedFaces.length then (eF ⟨i, hi⟩).val else 0)).Perm (List.range totFs.length) := by
        have hND := List.nodup_range.map_on (f := fun i => if hi : i < align.emittedFaces.length then (eF ⟨i, hi⟩).val else 0)
          fun a ha b hb heq => by
            have ha' : a < align.emittedFaces.length := List.mem_range.mp ha
            have hb' : b < align.emittedFaces.length := List.mem_range.mp hb
            have heq' : (eF ⟨a, ha'⟩).val = (eF ⟨b, hb'⟩).val := by simp only [ha', hb', ↓reduceDIte] at heq; exact heq
            exact congrArg Fin.val (eF.injective (Fin.ext heq'))
        exact (List.perm_ext_iff_of_nodup hND List.nodup_range).mpr fun k => by
          simp only [List.mem_map, List.mem_range]
          exact ⟨fun ⟨a, ha, heq⟩ => by
                   have heq' : (eF ⟨a, ha⟩).val = k := by simpa [ha] using heq
                   rw [← heq']; exact (eF ⟨a, ha⟩).isLt,
                 fun hk => ⟨(eF.symm ⟨k, hk⟩).val, (eF.symm ⟨k, hk⟩).isLt, by
                   have hL := (eF.symm ⟨k, hk⟩).isLt
                   simp [hL]⟩⟩
      rw [hEq1]; exact (align.faceIdx_perm.map _).trans hFinP
    have hMap : ((List.range totFs.length).map fun i => totTm.1[i]?.getD 0) = totTm.1.toList := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_range, Array.length_toList]; exact hTotM.f_len.symm)
      intro i hi1 hi2
      have hiF : i < totTm.1.size := by rwa [Array.length_toList] at hi2
      rw [List.getElem_map, List.getElem_range, Array.getElem?_eq_getElem hiF]; rfl
    rw [show (Finset.univ : Finset D.Face).toList.map faceSlot =
        ((Finset.univ : Finset D.Face).toList.map fun f => (faceTotPos f).val).map fun i => totTm.1[i]?.getD 0 by
      rw [List.map_map]; rfl]
    rw [show DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableFaceIdxs certDummy [] 0 = totTm.1.toList by
      simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableFaceIdxs, certDummy]]
    rw [← hMap]; exact h1.map (fun i => totTm.1[i]?.getD 0)
  have hBPerm : ((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).Perm
      (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableBndIdxs certDummy [] 0) := by
    have h1 : ((Finset.univ : Finset (Fin D.B)).toList.map fun k => (bndTotPos k).val).Perm (List.range totBs.length) := by
      have hEq1 : (Finset.univ : Finset (Fin D.B)).toList.map (fun k => (bndTotPos k).val) =
          ((Finset.univ : Finset (Fin D.B)).toList.map align.bndIdxOf).map
            (fun i => if hi : i < align.emittedBnds.length then (eB ⟨i, hi⟩).val else 0) := by
        rw [List.map_map]; apply List.map_congr_left; intro k _; simp only [Function.comp_def, bndTotPos, align.bndIdx_lt k, ↓reduceDIte]
      have hFinP : ((List.range align.emittedBnds.length).map
          (fun i => if hi : i < align.emittedBnds.length then (eB ⟨i, hi⟩).val else 0)).Perm (List.range totBs.length) := by
        have hND := List.nodup_range.map_on (f := fun i => if hi : i < align.emittedBnds.length then (eB ⟨i, hi⟩).val else 0)
          fun a ha b hb heq => by
            have ha' : a < align.emittedBnds.length := List.mem_range.mp ha
            have hb' : b < align.emittedBnds.length := List.mem_range.mp hb
            have heq' : (eB ⟨a, ha'⟩).val = (eB ⟨b, hb'⟩).val := by simp only [ha', hb', ↓reduceDIte] at heq; exact heq
            exact congrArg Fin.val (eB.injective (Fin.ext heq'))
        exact (List.perm_ext_iff_of_nodup hND List.nodup_range).mpr fun k => by
          simp only [List.mem_map, List.mem_range]
          exact ⟨fun ⟨a, ha, heq⟩ => by
                   have heq' : (eB ⟨a, ha⟩).val = k := by simpa [ha] using heq
                   rw [← heq']; exact (eB ⟨a, ha⟩).isLt,
                 fun hk => ⟨(eB.symm ⟨k, hk⟩).val, (eB.symm ⟨k, hk⟩).isLt, by
                   have hL := (eB.symm ⟨k, hk⟩).isLt
                   simp [hL]⟩⟩
      rw [hEq1]; exact (align.bndIdx_perm.map _).trans hFinP
    have hMap : ((List.range totBs.length).map fun i => totTm.2.1[i]?.getD 0) = totTm.2.1.toList := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_range, Array.length_toList]; exact hTotM.b_len.symm)
      intro i hi1 hi2
      have hiB : i < totTm.2.1.size := by rwa [Array.length_toList] at hi2
      rw [List.getElem_map, List.getElem_range, Array.getElem?_eq_getElem hiB]; rfl
    rw [show (Finset.univ : Finset (Fin D.B)).toList.map bndSlot =
        ((Finset.univ : Finset (Fin D.B)).toList.map fun k => (bndTotPos k).val).map fun i => totTm.2.1[i]?.getD 0 by
      rw [List.map_map]; rfl]
    rw [show DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableBndIdxs certDummy [] 0 = totTm.2.1.toList by
      simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableBndIdxs, certDummy]]
    rw [← hMap]; exact h1.map (fun i => totTm.2.1[i]?.getD 0)
  have hPiMatch :
      -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) ≤
      (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTablePiAngleNum certDummy [] 0 : ℝ) / (certDummy.den : ℝ) := by
    have hIntEq : (∑ v ∈ D.interiorSites, tb.pv (align.eSpec.vRole v)) =
        ((List.range sk.d).map fun dj => tb.pv (m.dv.getD dj default)).sum +
        ((List.range sk.K).map fun t => tb.pv (m.sv (ring t) (execWord.getD t 0))).sum := by
      rw [show D.interiorSites = Finset.univ.filter (· ∈ D.interiorSites) by ext v; simp,
          finset_sum_eq_list_map_sum,
          show (Finset.univ.filter (· ∈ D.interiorSites)).toList.map (fun v => tb.pv (align.eSpec.vRole v)) =
            ((Finset.univ.filter (· ∈ D.interiorSites)).toList.map align.eSpec.vRole).map tb.pv by
              rw [List.map_map]; rfl,
          (align.hIntVerts.map tb.pv).sum_eq]
      simp [List.map_append, List.sum_append, List.map_map, Function.comp_def, m, ring]
    have hFSum : (∑ f : D.Face, (totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb) = (totFs.map (·.shiftC tb)).sum := by
      rw [finset_sum_eq_list_map_sum]
      have h1 : ((Finset.univ : Finset D.Face).toList.map align.faceIdxOf).map
          (fun i => if hi : i < align.emittedFaces.length then (align.emittedFaces[i]'hi).shiftC tb else 0) =
          (Finset.univ : Finset D.Face).toList.map (fun f => (totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb) := by
        rw [List.map_map]; apply List.map_congr_left; intro f _
        simp only [Function.comp_def, align.faceIdx_lt f, ↓reduceDIte]
        exact congrArg (FaceEmitS3.shiftC tb) (heF ⟨align.faceIdxOf f, align.faceIdx_lt f⟩).symm
      rw [← h1, (align.faceIdx_perm.map _).sum_eq]
      have hR : ((List.range align.emittedFaces.length).map
          (fun i => if hi : i < align.emittedFaces.length then (align.emittedFaces[i]'hi).shiftC tb else 0)) =
          align.emittedFaces.map (·.shiftC tb) := by
        apply List.ext_getElem (by simp); intro i hi1 hi2; simp [show i < align.emittedFaces.length by simpa using hi2]
      rw [hR, (align.hFacesEq.map _).sum_eq]
    have hBSum : (∑ k : Fin D.B, (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb) = (totBs.map (·.shiftC tb)).sum := by
      rw [finset_sum_eq_list_map_sum]
      have h1 : ((Finset.univ : Finset (Fin D.B)).toList.map align.bndIdxOf).map
          (fun i => if hi : i < align.emittedBnds.length then (align.emittedBnds[i]'hi).shiftC tb else 0) =
          (Finset.univ : Finset (Fin D.B)).toList.map (fun k => (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb) := by
        rw [List.map_map]; apply List.map_congr_left; intro k _
        simp only [Function.comp_def, align.bndIdx_lt k, ↓reduceDIte]
        exact congrArg (BndEmitS3.shiftC tb) (heB ⟨align.bndIdxOf k, align.bndIdx_lt k⟩).symm
      rw [← h1, (align.bndIdx_perm.map _).sum_eq]
      have hR : ((List.range align.emittedBnds.length).map
          (fun i => if hi : i < align.emittedBnds.length then (align.emittedBnds[i]'hi).shiftC tb else 0)) =
          align.emittedBnds.map (·.shiftC tb) := by
        apply List.ext_getElem (by simp); intro i hi1 hi2; simp [show i < align.emittedBnds.length by simpa using hi2]
      rw [hR, (align.hBndsEq.map _).sum_eq]
    have hMul2 (L : List Nat) (g : Nat → Int) : (L.map fun x => 2 * g x).sum = 2 * (L.map g).sum := by
      induction L with | nil => simp | cons _ _ ih => simp [ih]; ring
    have hEqR :
        -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
          (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) =
        (totPi : ℝ) / (tb.den : ℝ) := by
      simp only [W, buildGlobalDualWeightsS3, faceShift, bndShift, ← Finset.sum_div]
      rw [show (∑ i ∈ D.interiorSites, ((tb.pv (align.eSpec.vRole i) : Int) : ℝ)) =
            (((∑ v ∈ D.interiorSites, tb.pv (align.eSpec.vRole v) : Int)) : ℝ) by rw [Int.cast_sum],
          show (∑ i : D.Face, ((totFs[(faceTotPos i).val]'(faceTotPos i).isLt).shiftC tb : ℝ)) =
            (((∑ f : D.Face, (totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb : Int)) : ℝ) by rw [Int.cast_sum],
          show (∑ i : Fin D.B, ((-((totBs[(bndTotPos i).val]'(bndTotPos i).isLt).shiftC tb) : Int) : ℝ)) =
            ((-(∑ k : Fin D.B, (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb : Int)) : ℝ) by
            simp only [Int.cast_neg, Finset.sum_neg_distrib, Int.cast_sum],
          hIntEq, hFSum, hBSum]
      unfold totPi emitsPiNum; rw [hMul2, hMul2]; push_cast; ring
    rw [show DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTablePiAngleNum certDummy [] 0 = totPi by
      simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTablePiAngleNum, certDummy, hTotM.pi_eq]]
    exact le_of_eq hEqR
  have hTel := k301_fullComplex_telescoping_of_gaugeShifted D hT (cert := certDummy) (cycleSteps := []) (j := 0)
    W (fun _ => by simp [W, buildGlobalDualWeightsS3]) faceSlot bndSlot faceShift bndShift
    hFaceLe hBndLe hFPerm hBPerm hPiMatch
  simpa [certDummy] using hTel

/-! ## Section 6: Unlossy `Schema3BoundOutcome`, Engine-0 Closure & Engine-3 Bug-Fix -/

/-- Exact unlossy outcome extracted from `checkOneLeafSidS3` (restoring both the
`finPool` prefix embedding for `.ofWordIn` AND the exact `buildDPGraphS3` / `dpCert`
construction for `.ofEngine0DP` that `Bridges.NativePartitionTreeLeaves.Schema3SidOutcome` dropped). -/
inductive Schema3BoundOutcome
    (bun : DPBundleS3) (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : SkelS3) (sid : Nat) (word : List Nat)
    (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)) : Prop where
  | ofWordIn
      (hNum : bun.uNum = 218039432) (hDenU : bun.uDen = 1000000000) (hDenPos : 0 < bun.den)
      (hNotEar : sk.cSS ≠ 1) (isZMode : Bool) (hIsZ : isZMode = (dom.regime == .z))
      (hNotAll : dom.regime ≠ .all)
      (hDenR : ∀ r ∈ resolved, r.1.den = bun.den)
      (faceB bndB : Array Int) (finPool : K2PoolS3)
      (hFB : faceB.size = finPool.fList.size) (hBB : bndB.size = finPool.bList.size)
      (hFCert : ∀ (i : Nat) (hi : i < finPool.fList.size),
        K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (finPool.fList[i]'hi)))
          (faceB.getD i 0))
      (hBCert : ∀ (j : Nat) (hj : j < finPool.bList.size),
        K2BoundaryCert
          (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey 218039432 1000000000 (finPool.bList[j]'hj)))
          (bndB.getD j 0))
      (tb : BndTableS3) (bid : Nat)
      (df : NativeKernel.VoronoiK3.PriceTableDiff)
      (mt : NativeKernel.VoronoiK3.MotherPriceTable)
      (hMem : (tb, bid, df, mt) ∈ resolved)
      (plIn : K2PoolS3) (hWfIn : K2PoolS3WF plIn)
      (hExtFin :
        K2PoolS3Extends (buildDPGraphS3 sk dom.gMax isZMode
          { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }).2.2.2.2.2.pool finPool)
      (v : Int) (hvNeg : v < 0)
      (hEval :
        let res := buildDPGraphS3 sk dom.gMax isZMode
          { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
        evalWordOneTableS3 bun.den dom.K isZMode tb.modeId dom.gMax faceB bndB
          res.1 res.2.1 res.2.2.1 res.2.2.2.1 word = some v)
  | ofEngine0DP
      (hNum : bun.uNum = 218039432) (hDenU : bun.uDen = 1000000000) (hDenPos : 0 < bun.den)
      (hNotEar : sk.cSS ≠ 1) (isZMode : Bool) (hIsZ : isZMode = (dom.regime == .z))
      (hDenR : ∀ r ∈ resolved, r.1.den = bun.den)
      (faceB bndB : Array Int) (finPool : K2PoolS3)
      (hFB : faceB.size = finPool.fList.size) (hBB : bndB.size = finPool.bList.size)
      (hFCert : ∀ (i : Nat) (hi : i < finPool.fList.size),
        K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (finPool.fList[i]'hi)))
          (faceB.getD i 0))
      (hBCert : ∀ (j : Nat) (hj : j < finPool.bList.size),
        K2BoundaryCert
          (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey 218039432 1000000000 (finPool.bList[j]'hj)))
          (bndB.getD j 0))
      (mode0 : Nat) (hMode0 : (resolved.head?.map (·.1.modeId)).getD 0 = mode0)
      (hNotAll : dom.regime ≠ .all)
      (hAllModes : ∀ r ∈ resolved, r.1.modeId = mode0)
      (graphs : List (Nat × TermSpecS3 × List (Nat × Nat) × Array (Array (Option TermSpecS3)) ×
        Array (K2Map (Array Int) TermSpecS3) × (Nat × Nat × Nat → TermSpecS3)))
      (hGLen : graphs.length = resolved.length)
      (hGraphAt : ∀ (k : Nat) (hk : k < resolved.length),
        let r := resolved[k]'hk
        ∃ plIn, K2PoolS3WF plIn ∧
          let res := buildDPGraphS3 sk dom.gMax isZMode
            { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
              coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
          K2PoolS3Extends res.2.2.2.2.2.pool finPool ∧
          graphs.getD k (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
            (r.1.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1))
      (hDPAt : ∀ s0 ∈ statesForModeS3 isZMode mode0 dom.gMax, s0.1 = word.getD 0 0 →
        ∃ dpCert : NativeKernel.VoronoiK3.FixedSkeletonDPCert,
          dpCert.den = bun.den ∧ dpCert.K = dom.K ∧ dpCert.filter.K = dom.K ∧
          dpCert.kTables = resolved.length ∧
          dpCert.faceBounds = faceB ∧ dpCert.bndBounds = bndB ∧
          (trFixedSkeletonDPCert dpCert).filter.c2Flag = false ∧
          (trFixedSkeletonDPCert dpCert).filter.e1Flag = false ∧
          (trFixedSkeletonDPCert dpCert).filter.psiMode = .off ∧
          (trFixedSkeletonDPCert dpCert).filter.earFm = [] ∧
          checkFixedSkeletonDP (trFixedSkeletonDPCert dpCert) = true ∧
          WordMatchesDPFilter (trFixedSkeletonDPCert dpCert).filter word none ∧
          ((statesForModeS3 isZMode mode0 dom.gMax).findIdx? (· == s0) |>.getD 0, s0.1) ∈
            (trFixedSkeletonDPCert dpCert).startStates.toList ∧
          (∀ (k : Nat) (_hk : k < resolved.length),
            let g := graphs.getD k (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))
            (trFixedSkeletonDPCert dpCert).fixedTerms.getD k ⟨#[], #[], 0⟩ =
              match (g.2.2.2.1.getD 0 #[]).getD s0.1 none with
              | some nt => ⟨(mergeTmS3 g.2.1 nt).1, (mergeTmS3 g.2.1 nt).2.1, (mergeTmS3 g.2.1 nt).2.2⟩
              | none => ⟨g.2.1.1, g.2.1.2.1, g.2.1.2.2⟩) ∧
          (∀ (t : Nat), t < dom.K → ∀ sc ∈ statesForModeS3 isZMode mode0 dom.gMax,
            ∀ sn ∈ nextStatesS3 isZMode mode0 dom.gMax sc,
            let stIdx := fun s => (statesForModeS3 isZMode mode0 dom.gMax).findIdx? (· == s) |>.getD 0
            let tms := graphs.map fun g =>
              let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find?
                #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
              if t == dom.K - 1 then eTm
              else
                let nTm := ((g.2.2.2.1.getD (t + 1) #[]).getD sn.1 none).getD (#[], #[], 0)
                mergeTmS3 eTm nTm
            ({ srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
               srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
               isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
               tableTerms := (tms.map fun tm => ⟨tm.1, tm.2.1, tm.2.2⟩).toArray } : DPTransEdge) ∈
              ((trFixedSkeletonDPCert dpCert).stepEdges.getD t #[]).toList))

/-- Direct `False` exclusion for ALL Engine-0 (`cSS = 0`, `928/1,039`) leaves
(both `275` `.ofWordIn` and `653` `.ofEngine0DP`) given table-free `SkelS3CoverAlign`. -/
theorem schema3BoundOutcome_engine0_excluded_of_align
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {bun : DPBundleS3} {dom : NativeKernel.VoronoiK3.DomainSpec}
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hK3 : 3 ≤ dom.K) (hSkK : sk.K = dom.K) (hGMaxB : dom.gMax < 2 ^ 16)
    (hWLen : word.length = dom.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < dom.K, word.getD i 0 ≤ dom.gMax)
    (hBHPos : dom.regime = .bh → ∀ i < dom.K, 1 ≤ word.getD i 0)
    (outcome : Schema3BoundOutcome bun dom sk sid word resolved)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (isZMode : Bool) (path : Nat → Nat × Nat),
      (∀ t, path t ∈ statesForModeS3 isZMode modeId dom.gMax) →
      (∀ t < sk.K, (path t).1 = word.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId dom.gMax (path t)) →
      SkelS3CoverAlign D hT ha0 sk modeId dom.gMax isZMode word path mirror) :
    False := by
  have hKPos : 0 < dom.K := by omega
  have hSkKPos : 0 < sk.K := hSkK ▸ hKPos
  cases outcome with
  | ofWordIn _ _ hDenPos hNotEar isZMode hIsZ hNotAll hDenR faceB bndB finPool hFB hBB hFC hBC tb bid df mt hMem
      plIn hWfIn hExtFin v hvNeg hEval =>
    have hTbDen : tb.den = bun.den := hDenR (tb, bid, df, mt) hMem
    have hTbDenPos : 0 < tb.den := hTbDen.symm ▸ hDenPos
    have hOk0 : TBS3Ok tb
        { modeId := tb.modeId, den := bun.den, collectOnly := false, tb := tb,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn } :=
      ⟨rfl, rfl, rfl, hTbDen.symm, hWfIn⟩
    have hSp := buildDPGraphS3_spec (sk := sk) (gMax := dom.gMax) (isZMode := isZMode) hOk0 hGMaxB
    set res := buildDPGraphS3 sk dom.gMax isZMode
      { modeId := tb.modeId, den := bun.den, collectOnly := false, tb := tb,
        coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
    have hWLo : !isZMode = true → ∀ i < sk.K, 1 ≤ word.getD i 0 := fun hZ i hi => by
      cases hr : dom.regime with
      | z => simp [hIsZ, hr] at hZ
      | bh => exact hBHPos hr i (by omega)
      | all => exact absurd hr hNotAll
    obtain ⟨path, hPMem, hPFst, hPNxt⟩ :=
      schema3_word_path_exists hSkKPos (hSkK.symm ▸ hWLen) hWSum (fun i hi => hWLe i (by omega)) hWLo
    have hAlign0 := hAlign tb.modeId isZMode path hPMem hPFst hPNxt
    have hNotE : (mkSkelMetaS3 sk tb.modeId).isEar = false := by
      unfold mkSkelMetaS3
      rcases hAlign0.hModeOk with ⟨_, h0 | h1⟩ | ⟨hC1, _⟩
      · simp [h0]
      · simp [h1]
      · exact absurd hC1 hNotEar
    have hFixFin := termS3Models_mono hExtFin hSp.2.2.2.1
    have hNodeEx : ∀ t < sk.K, ∃ tm, (res.2.2.1.getD t #[]).getD (word.getD t 0) none = some tm ∧
        let ie := nodeIntEmits (mkSkelMetaS3 sk tb.modeId) t (word.getD t 0)
        TermS3Models tb finPool tm (sddFaceEmits sk (mkSkelMetaS3 sk tb.modeId) t (word.getD t 0) ++ ie.1) ie.2
          (emitsPiNum tb (-2 * tb.pv ((mkSkelMetaS3 sk tb.modeId).sv t (word.getD t 0)))
            (sddFaceEmits sk (mkSkelMetaS3 sk tb.modeId) t (word.getD t 0) ++ ie.1) ie.2) := by
      intro t ht
      have hGe : (if (mkSkelMetaS3 sk tb.modeId).isEar && t == (mkSkelMetaS3 sk tb.modeId).fm
          then 1 else (if isZMode then 0 else 1)) ≤ word.getD t 0 := by
        simp only [hNotE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hZ : isZMode with | true => exact Nat.zero_le _ | false => exact hWLo (by simp [hZ]) t ht
      obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.1 t ht (word.getD t 0) (hWLe t (by omega)) hGe
      exact ⟨tm, htm, termS3Models_mono hExtFin hMod⟩
    have hTransEx : ∀ t < sk.K, ∃ tm,
        (res.2.2.2.1.getD t (K2Map.empty 4)).find?
          #[Int.ofNat (path t).1, Int.ofNat (path t).2,
            Int.ofNat (path ((t + 1) % sk.K)).1, Int.ofNat (path ((t + 1) % sk.K)).2] = some tm ∧
        let te := transEmits sk (mkSkelMetaS3 sk tb.modeId) isZMode t (path t) (path ((t + 1) % sk.K))
        TermS3Models tb finPool tm te.1 te.2 (emitsPiNum tb 0 te.1 te.2) := by
      intro t ht
      obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.2 t ht (path t) (hPMem t) (path ((t + 1) % sk.K)) (hPNxt t)
        (by simp [hNotE]) (by simp [hNotE])
      exact ⟨tm, htm, termS3Models_mono hExtFin hMod⟩
    let nTm (t : Nat) : TermSpecS3 := if ht : t < sk.K then (hNodeEx t ht).choose else (#[], #[], 0)
    let tTm (t : Nat) : TermSpecS3 := if ht : t < sk.K then (hTransEx t ht).choose else (#[], #[], 0)
    have hO : K3OracleValid faceB bndB (oracleBoundVal faceB) (oracleBoundVal bndB) :=
      ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    have hTel := schema3_telescoping_of_align D hT ha0 hAlign0 hTbDenPos rfl hFB hBB hFC hBC
      res.1 nTm tTm (#[], #[], 0) hFixFin
      (fun t ht => by simp only [nTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hNodeEx t ht).choose_spec.2)
      (fun t ht => by simp only [tTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hTransEx t ht).choose_spec.2)
      (by simp [show (sk.cSS == 1) = false from beq_false_of_ne hNotEar]; exact termS3Models_empty tb finPool 0)
    have hTel' : 0 ≤ evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
        ((List.range dom.K).map fun t =>
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum := by
      rw [← hTbDen, ← hSkK]; simpa [evalTableTermReal] using hTel
    refine schema3WordIn_excluded (ne_of_gt hDenPos) hKPos hO hWLen path
      (by rw [hSp.1]; exact hPMem 0) (fun t ht => hPFst t (by omega))
      (fun t ht => by rw [← hSkK]; exact hPNxt t)
      tTm (fun t ht => by simp only [tTm, show t < sk.K by omega, ↓reduceDIte]; rw [← hSkK]; exact (hTransEx t (by omega)).choose_spec.1)
      nTm (fun t ht => by simp only [nTm, show t < sk.K by omega, ↓reduceDIte]; exact (hNodeEx t (by omega)).choose_spec.1)
      (fun tm htm idx hidx => by
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at htm
        rcases htm with (hEq | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · rw [hEq] at hidx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          have hi' : i < res.1.1.size := by simpa using hi
          rw [hFB]; simpa [Array.getD, hi'] using (hFixFin.f_at i (by rw [← hFixFin.f_len]; exact hi')).1
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [nTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hNodeEx t (by omega)).choose).1.size := by simpa using hi
          have hAt := ((hNodeEx t (by omega)).choose_spec.2.f_at i (by rw [← (hNodeEx t (by omega)).choose_spec.2.f_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hFB]; exact hAt
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [tTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hTransEx t (by omega)).choose).1.size := by simpa using hi
          have hAt := ((hTransEx t (by omega)).choose_spec.2.f_at i (by rw [← (hTransEx t (by omega)).choose_spec.2.f_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hFB]; exact hAt)
      (fun tm htm idx hidx => by
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at htm
        rcases htm with (hEq | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · rw [hEq] at hidx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          have hi' : i < res.1.2.1.size := by simpa using hi
          have hAt := (hFixFin.b_at i (by rw [← hFixFin.b_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hBB]; exact hAt
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [nTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hNodeEx t (by omega)).choose).2.1.size := by simpa using hi
          have hAt := ((hNodeEx t (by omega)).choose_spec.2.b_at i (by rw [← (hNodeEx t (by omega)).choose_spec.2.b_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hBB]; exact hAt
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hidx
          simp only [tTm, show t < sk.K by omega, ↓reduceDIte] at hi ⊢
          have hi' : i < ((hTransEx t (by omega)).choose).2.1.size := by simpa using hi
          have hAt := ((hTransEx t (by omega)).choose_spec.2.b_at i (by rw [← (hTransEx t (by omega)).choose_spec.2.b_len]; exact hi')).1
          simp only [Array.getD, hi', ↓reduceDIte] at hAt; rw [hBB]; exact hAt)
      hEval hvNeg hTel'
  | ofEngine0DP _ _ hDenPos hNotEar isZMode hIsZ hDenR faceB bndB finPool hFB hBB hFC hBC
      mode0 _ hNotAll hAllModes graphs hGLen hGraphAt hDPAt =>
    have hWLo : !isZMode = true → ∀ i < sk.K, 1 ≤ word.getD i 0 := fun hZ i hi => by
      cases hr : dom.regime with
      | z => simp [hIsZ, hr] at hZ
      | bh => exact hBHPos hr i (by omega)
      | all => exact absurd hr hNotAll
    obtain ⟨path, hPMem, hPFst, hPNxt⟩ :=
      schema3_word_path_exists hSkKPos (hSkK.symm ▸ hWLen) hWSum (fun i hi => hWLe i (by omega)) hWLo
    obtain ⟨dpCert, hDen, hK, hKF, hKT, hFBRef, hBBRef, hC2, hE1, hPsi, hEarFm, hChk, hFilt,
      hStartMem, hFixAt, hEdgeAt⟩ := hDPAt (path 0) (hPMem 0) (hPFst 0 hSkKPos)
    let stIdx := fun s => (statesForModeS3 isZMode mode0 dom.gMax).findIdx? (· == s) |>.getD 0
    let mkEdge (t : Nat) : DPTransEdge :=
      let sc := path t; let sn := path ((t + 1) % dom.K)
      let tms := graphs.map fun g =>
        let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find?
          #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
        if t == dom.K - 1 then eTm
        else mergeTmS3 eTm (((g.2.2.2.1.getD (t + 1) #[]).getD sn.1 none).getD (#[], #[], 0))
      { srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
        tableTerms := (tms.map fun tm => ⟨tm.1, tm.2.1, tm.2.2⟩).toArray }
    let cycleSteps := (List.range dom.K).map mkEdge
    have hKCert : (trFixedSkeletonDPCert dpCert).K = dom.K := hK
    have hKFCert : (trFixedSkeletonDPCert dpCert).filter.K = dom.K := hKF
    have hRoll := schema3_dp_rollout_of_filter (trFixedSkeletonDPCert dpCert).filter
      (by rw [hKFCert]; exact hK3) hC2 hE1 hPsi word hFilt (fun t => stIdx (path t))
      cycleSteps (by simp [cycleSteps, hKFCert]) (fun t ht => by
        have htD : t < dom.K := by rw [← hKFCert]; exact ht
        have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
        rw [hGet]; simp only [mkEdge, hKFCert, hPFst t (by omega),
          hPFst ((t + 1) % dom.K) (by rw [← hSkK]; exact Nat.mod_lt _ hSkKPos),
          hEarFm, List.contains_nil, Bool.false_eq_true, IsEmpty.forall_iff, and_self])
    obtain ⟨states, hStsLen, hInit, hAdv, hAcc⟩ := hRoll
    have hStsLenK : states.length = (trFixedSkeletonDPCert dpCert).K := by rw [hStsLen, hKFCert, hKCert]
    have hO : K3OracleValid (trFixedSkeletonDPCert dpCert).faceBounds
        (trFixedSkeletonDPCert dpCert).bndBounds (oracleBoundVal faceB) (oracleBoundVal bndB) := by
      simp only [trFixedSkeletonDPCert, hFBRef, hBBRef]; exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    have hTelAll : ∀ j < (trFixedSkeletonDPCert dpCert).kTables,
        0 ≤ evalTableTermReal (trFixedSkeletonDPCert dpCert).den (oracleBoundVal faceB) (oracleBoundVal bndB)
              ((trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) +
            (cycleSteps.map fun tr =>
              evalTableTermReal (trFixedSkeletonDPCert dpCert).den (oracleBoundVal faceB) (oracleBoundVal bndB)
                (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
      intro j hj
      have hjR : j < resolved.length := by simpa [trFixedSkeletonDPCert, hKT] using hj
      set r := resolved[j]'hjR
      obtain ⟨plIn, hWfIn, hExtFin, hGEq⟩ := hGraphAt j hjR
      have hTbDen : r.1.den = bun.den := hDenR r (List.getElem_mem hjR)
      have hTbDenPos : 0 < r.1.den := hTbDen.symm ▸ hDenPos
      have hOk0 : TBS3Ok r.1
          { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn } :=
        ⟨rfl, rfl, rfl, hTbDen.symm, hWfIn⟩
      have hSp := buildDPGraphS3_spec (sk := sk) (gMax := dom.gMax) (isZMode := isZMode) hOk0 hGMaxB
      set res := buildDPGraphS3 sk dom.gMax isZMode
        { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
      have hMdEq : r.1.modeId = mode0 := hAllModes r (List.getElem_mem hjR)
      have hStsEq : statesForModeS3 isZMode r.1.modeId dom.gMax = statesForModeS3 isZMode mode0 dom.gMax := by
        rw [hMdEq]
      have hAlignJ := hAlign r.1.modeId isZMode path (fun t => by rw [hMdEq]; exact hPMem t) hPFst (fun t => by rw [hMdEq]; exact hPNxt t)
      have hNotE : (mkSkelMetaS3 sk r.1.modeId).isEar = false := by
        unfold mkSkelMetaS3
        rcases hAlignJ.hModeOk with ⟨_, h0 | h1⟩ | ⟨hC1, _⟩
        · simp [h0]
        · simp [h1]
        · exact absurd hC1 hNotEar
      have hNodeEx : ∀ t < sk.K, ∃ tm, (res.2.2.1.getD t #[]).getD (word.getD t 0) none = some tm ∧
          let ie := nodeIntEmits (mkSkelMetaS3 sk r.1.modeId) t (word.getD t 0)
          TermS3Models r.1 finPool tm (sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) t (word.getD t 0) ++ ie.1) ie.2
            (emitsPiNum r.1 (-2 * r.1.pv ((mkSkelMetaS3 sk r.1.modeId).sv t (word.getD t 0)))
              (sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) t (word.getD t 0) ++ ie.1) ie.2) := by
        intro t ht
        have hGe : (if (mkSkelMetaS3 sk r.1.modeId).isEar && t == (mkSkelMetaS3 sk r.1.modeId).fm
            then 1 else (if isZMode then 0 else 1)) ≤ word.getD t 0 := by
          simp only [hNotE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hZ : isZMode with | true => exact Nat.zero_le _ | false => exact hWLo (by simp [hZ]) t ht
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.1 t ht (word.getD t 0) (hWLe t (by omega)) hGe
        exact ⟨tm, htm, termS3Models_mono hExtFin hMod⟩
      have hTransEx : ∀ t < sk.K, ∃ tm,
          (res.2.2.2.1.getD t (K2Map.empty 4)).find?
            #[Int.ofNat (path t).1, Int.ofNat (path t).2,
              Int.ofNat (path ((t + 1) % sk.K)).1, Int.ofNat (path ((t + 1) % sk.K)).2] = some tm ∧
          let te := transEmits sk (mkSkelMetaS3 sk r.1.modeId) isZMode t (path t) (path ((t + 1) % sk.K))
          TermS3Models r.1 finPool tm te.1 te.2 (emitsPiNum r.1 0 te.1 te.2) := by
        intro t ht
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.2 t ht (path t) (by rw [hMdEq]; exact hPMem t) (path ((t + 1) % sk.K)) (by rw [hMdEq]; exact hPNxt t)
          (by simp [hNotE]) (by simp [hNotE])
        exact ⟨tm, htm, termS3Models_mono hExtFin hMod⟩
      let nTm (t : Nat) : TermSpecS3 := if ht : t < sk.K then (hNodeEx t ht).choose else (#[], #[], 0)
      let tTm (t : Nat) : TermSpecS3 := if ht : t < sk.K then (hTransEx t ht).choose else (#[], #[], 0)
      have hTel := schema3_telescoping_of_align D hT ha0 hAlignJ hTbDenPos rfl hFB hBB hFC hBC
        res.1 nTm tTm (#[], #[], 0) (termS3Models_mono hExtFin hSp.2.2.2.1)
        (fun t ht => by simp only [nTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hNodeEx t ht).choose_spec.2)
        (fun t ht => by simp only [tTm, ht, ↓reduceDIte, show (sk.cSS == 1) = false from beq_false_of_ne hNotEar, Bool.false_eq_true, ↓reduceIte]; exact (hTransEx t ht).choose_spec.2)
        (by simp [show (sk.cSS == 1) = false from beq_false_of_ne hNotEar]; exact termS3Models_empty r.1 finPool 0)
      have hMergeR (a b : TermSpecS3) :
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(mergeTmS3 a b).1, (mergeTmS3 a b).2.1, (mergeTmS3 a b).2.2⟩ =
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨a.1, a.2.1, a.2.2⟩ +
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨b.1, b.2.1, b.2.2⟩ := by
        unfold evalTableTermReal mergeTmS3; simp only [Array.toList_append, List.map_append, List.sum_append]
        rw [hPi_add_real]; ring
      have hFixReal :
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ((trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) =
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ := by
        have hStartMem := hStartMem
        have hFixReal0 := by
          have h := hFixAt j hjR
          rw [hGEq] at h; dsimp only at h
          rw [hPFst 0 hSkKPos] at h
          exact h
        rw [hFixReal0]
        rw [(hNodeEx 0 hSkKPos).choose_spec.1]
        simp only [nTm, hSkKPos, ↓reduceDIte]; exact hMergeR res.1 _
      have hStepReal : ∀ t < dom.K,
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩) =
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩ +
          (if t = dom.K - 1 then 0 else
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) := by
        intro t ht
        have hjG : j < graphs.length := hGLen.symm ▸ hjR
        have hGetJ : (mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩ =
            let g := graphs[j]'hjG
            let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find?
              #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2]).getD (#[], #[], 0)
            let tm := if t == dom.K - 1 then eTm else
              mergeTmS3 eTm (((g.2.2.2.1.getD (t + 1) #[]).getD (path ((t + 1) % dom.K)).1 none).getD (#[], #[], 0))
            ⟨tm.1, tm.2.1, tm.2.2⟩ := by simp [mkEdge, Array.getD, hjG]
        rw [hGetJ, show graphs[j]'hjG = graphs.getD j (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) by
          simp [List.getD, hjG], hGEq]; dsimp only
        rw [show (res.2.2.2.1.getD t (K2Map.empty 4)).find?
              #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2] = some (tTm t) by
              have hM := (hTransEx t (by omega)).choose_spec.1
              have hT1 : tTm t = (hTransEx t (by omega)).choose := by simp only [tTm, show t < sk.K by omega, ↓reduceDIte]
              have hModEq : (t + 1) % dom.K = (t + 1) % sk.K := by rw [hSkK]
              rw [hT1, hModEq]; exact hM,
            Option.getD_some]
        by_cases hLast : t = dom.K - 1
        · simp [hLast]
        · have ht1 : t + 1 < sk.K := by omega
          rw [show (t == dom.K - 1) = false from beq_false_of_ne hLast]
          have hMod : (t + 1) % dom.K = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hN := (hNodeEx (t + 1) ht1).choose_spec.1
          have hNT : nTm (t + 1) = (hNodeEx (t + 1) ht1).choose := by simp only [nTm, ht1, ↓reduceDIte]
          rw [hMod, hPFst (t + 1) ht1, hN, Option.getD_some, ← hNT]; simp only [hLast, ↓reduceIte]; exact hMergeR _ _
      have hCyclSum :
          ((List.range dom.K).map fun t =>
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
              ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum +
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
          ((List.range dom.K).map fun t =>
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum := by
        rw [List.map_congr_left fun t ht => hStepReal t (List.mem_range.mp ht), List.sum_map_add, List.sum_map_add]
        have hShift : ((List.range dom.K).map fun t =>
            if t = dom.K - 1 then (0 : ℝ) else
              evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩).sum +
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
            ((List.range dom.K).map fun t =>
              evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩).sum := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dom.K ≠ 0)
          rw [hk, List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.succ_sub_one, ↓reduceIte]
          have h1 : ((List.range k).map fun t =>
              if t = k then (0 : ℝ) else evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) =
              (List.range k).map fun t => evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩ :=
            List.map_congr_left fun t ht => by simp only [show t ≠ k by have := List.mem_range.mp ht; omega, ↓reduceIte]
          rw [h1]; conv_rhs => rw [← List.range_succ, List.range_succ_eq_map]
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]; ring
        linarith
      rw [show (trFixedSkeletonDPCert dpCert).den = bun.den from hDen]
      rw [hFixReal]
      rw [show (cycleSteps.map fun tr =>
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum =
          ((List.range dom.K).map fun t =>
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum by
        simp [cycleSteps, List.map_map, Function.comp_def]]
      have hZero : evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨#[], #[], 0⟩ = 0 := by
        simp [evalTableTermReal]
      rw [hTbDen, hSkK] at hTel; linarith [hZero, hTel, hCyclSum]
    exact fixed_skeleton_dp_excluded hChk
      { faceVal := oracleBoundVal faceB
        bndVal := oracleBoundVal bndB
        oracle := hO
        s0Local := stIdx (path 0)
        g0 := word.getD 0 0
        e1Prox0 := 0
        hStartMem := by
          rwa [hPFst 0 hSkKPos] at hStartMem
        hProxMem := by simp [hE1, hPsi]
        cycleSteps := cycleSteps
        hKPos := by rw [hKCert]; exact hKPos
        hLen := by simp [cycleSteps, hKCert]
        hStepMem := fun t ht => by
          have htD : t < dom.K := by rw [← hKCert]; exact ht
          have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
          rw [hGet]; exact hEdgeAt t htD (path t) (hPMem t) (path ((t + 1) % dom.K)) (hSkK ▸ hPNxt t)
        states := states
        hStatesLen := hStsLenK
        hInit := hInit
        hAdvance := fun t ht => hAdv t (by rw [hKFCert, ← hKCert]; exact ht)
        hAccept := by simpa only [hKFCert, ← hKCert] using hAcc
        telescoping := hTelAll }

/-- Engine-3 transition for `NativeKernel.VoronoiK3Leaves.checkOneLeafSidS3`
(`cSS = 1`, `111/1,039` leaves): sets `earCarryG:= if t == 1 then gFu else 0` instead of
hardcoding `0` (which caused `advanceDPState` to drop every `g0 ≥ 1` edge at `t = 1`). -/
def checkOneLeafSidS3Fixed (bun : DPBundleS3) (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : SkelS3) (sid : Nat) (ob : NativeKernel.VoronoiK3.LeafObligation)
    (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable))
    (memo : K2Memo) (tolOrd tolCut : Int) : Option (Bool × K2Memo) := do
  let cs := compileConstraintsS3 dom sk sid ob.constraints
  if cs.contradiction then some (true, memo)
  else
    let kTables := resolved.length
    let isEar := sk.cSS == 1
    if !isEar then checkOneLeafSidS3 bun dom sk sid ob resolved memo tolOrd tolCut
    else
      let modeId0 := (resolved.head?.map (·.1.modeId)).getD 4
      if modeId0 == 6 && dom.regime != .bh then return (false, memo)
      let isZMode := modeId0 != 6
      let initPool := K2PoolS3.empty bun.den
      let (graphs, finPool) := resolved.foldl (fun (gs, pl) (tb, _, _, _) =>
        let st0 : TBS3 :=
          { modeId := tb.modeId, den := bun.den, collectOnly := false, tb := tb,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl }
        let (fv, sts, nw, tw, ec, stEnd) := buildDPGraphS3 sk dom.gMax isZMode st0
        (gs ++ [(tb.modeId, fv, sts, nw, tw, ec)], stEnd.pool)) ([], initPool)
      let (faceB, bndB, memo1) ← evalPoolOnlineS3 finPool bun.uNum bun.uDen memo tolOrd tolCut
      match cs.wordIn with
      | some _ => return (false, memo)
      | none =>
        if !NativeKernel.VoronoiK3.checkExclCaps cs.exclWords ob.k5ExclWords then none
        else
          let states := (graphs.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).2.2.1
          let stateArr := states.toArray
          let stIdx (sc : Nat × Nat) : Nat :=
            match states.findIdx? (· == sc) with | some k => k | none => 0
          let motherTables := (resolved.map (·.2.2.2)).toArray
          let tableDiffs := (resolved.zipIdx.map fun (r, idx) => (idx, r.2.2.1)).toArray
          let regKind : NativeKernel.VoronoiK3.RegimeKind :=
            match dom.regime with | .all => .all | .bh => .bh | .z => .z
          let meta_ := mkSkelMetaS3 sk (graphs.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1
          let K := dom.K
          let ring := Array.ofFn fun t : Fin K => (meta_.fu + t.val) % K
          let isOrdRot := Array.ofFn fun t : Fin K => sk.hShell.getD (ring.getD t.val 0) 0 == 3
          let posLoRot := Array.ofFn fun t : Fin K => cs.posLo.getD (ring.getD t.val 0) 0
          let posHiRot := Array.ofFn fun t : Fin K => cs.posHi.getD (ring.getD t.val 0) dom.gMax
          let exclRot := cs.exclWords.map fun w =>
            let wa := w.toArray
            (List.range K).map fun t => wa.getD (ring.getD t 0) 0
          let earFmRot := (List.range K).filter fun t => ring.getD t 0 == meta_.fm
          let startStates := (List.range stateArr.size).foldl (fun acc idx =>
            let sc := stateArr.getD idx (0, 0)
            if posLoRot.getD 0 0 ≤ sc.1 && sc.1 ≤ posHiRot.getD 0 dom.gMax && sc.1 ≤ dom.B then
              acc.push (idx, sc.1)
            else acc) #[]
          let mkStepsForGFu (gFu : Nat) : Array (Array NativeKernel.VoronoiK3.DPTransEdge) :=
            (List.range K).toArray.map fun t =>
              let pCur := ring.getD t 0
              let pNxt := ring.getD ((t + 1) % K) 0
              let mode0 := (graphs.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1
              let edges := states.foldl (fun acc sc =>
                if pCur == meta_.fm && sc.1 == 0 then acc
                else
                  (nextStatesS3 isZMode mode0 dom.gMax sc).foldl (fun a2 sn =>
                    if pNxt == meta_.fm && sn.1 == 0 then a2
                    else
                      let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
                      let tms := graphs.map fun (_, _, _, nw, tw, ec) =>
                        let eTm := ((tw.getD pCur (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                        if t == K - 1 then eTm
                        else
                          let nTm := ((nw.getD pNxt #[]).getD sn.1 none).getD (#[], #[], 0)
                          let base := mergeTmS3 eTm nTm
                          if t == 1 then mergeTmS3 base (ec (gFu, sc.1, sn.1)) else base
                      let ed : NativeKernel.VoronoiK3.DPTransEdge := {
                        srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
                        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                        isCutStep := false, isCapStep := false, capBAdd := 0,
                        earCarryG := if t == 1 then gFu else 0,
                        tableTerms := mergeTableTermsArr tms
                      }
                      ed :: a2) acc) []
              edges.toArray
          let ok := startStates.all fun (idx, g0) =>
            let ftWithN0 := mergeTableTermsArr (graphs.map fun (_, fv, _, nw, _, _) =>
              match (nw.getD ring[0]! #[]).getD g0 none with
              | some nt => mergeTmS3 fv nt
              | none => fv)
            let dpCert : NativeKernel.VoronoiK3.FixedSkeletonDPCert := {
              schemaMode := .k3Engine3 regKind dom.d
              nTarget := dom.nTarget, BFull := dom.B, K, d := dom.d, den := bun.den,
              kTables,
              filter := {
                K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
                c2Flag := false, e1Flag := false, psiMode := .off,
                posLo := posLoRot, posHi := posHiRot, isOrd := isOrdRot,
                earFu := [0], earFm := earFmRot,
                reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
                reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
                exclWords := exclRot
              }
              startStates := #[(idx, g0)]
              motherTables, tableDiffs, faceBounds := faceB, bndBounds := bndB,
              fixedTerms := ftWithN0, stepEdges := mkStepsForGFu g0
            }
            NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed dpCert
          some (ok, memo1)

private theorem wordMatchesDPFilter_unrot
    {dom : NativeKernel.VoronoiK3.DomainSpec} {sk : SkelS3} {skMeta : SkelMeta}
    {sid : Nat} {word : List Nat} {ob : NativeKernel.VoronoiK3.LeafObligation}
    (hwin : wordInObligation (ofNKDomainSpec dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (hH : sk.hShell = skMeta.hShell)
    (hEar : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hKPos : 0 < dom.K)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 dom sk sid ob.constraints).exclWords, w.length = dom.K) :
    let cs := compileConstraintsS3 dom sk sid ob.constraints
    let spec : DPFilterSpec := {
      K := dom.K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
      c2Flag := false, e1Flag := false, psiMode := .off,
      posLo := cs.posLo, posHi := cs.posHi, isOrd := sk.hShell.map (· == 3),
      earFu := [], earFm := [],
      reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
      reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
      exclWords := cs.exclWords
    }
    WordMatchesDPFilter spec word none := by
  intro cs spec
  obtain ⟨_, hWLen, hWSum, _, _, _, _, _⟩ := wordInObligation_props hwin
  have hWLenD : word.length = dom.K := by simpa [ofNKDomainSpec] using hWLen
  have hWSumD : word.sum = dom.B := by simpa [ofNKDomainSpec] using hWSum
  obtain ⟨_, _, hGB, hPB, hz, h5, hnz, hg2, h00, h000, _, hExNe, _, _⟩ :=
    compileConstraintsS3_sound hwin hKPos hH hEar
  have hPosSz : cs.posLo.size = dom.K ∧ cs.posHi.size = dom.K := by
    dsimp only [cs]; unfold compileConstraintsS3; simp
  have hGet1 : ∀ i < dom.K, word.getD i 1 = word.getD i 0 := fun i hi => by
    have hlt : i < word.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hlt]
  have hIsOrd : ∀ i < dom.K, (sk.hShell.map (· == 3)).getD i false = (skMeta.hShell.getD i 0 == 3) := by
    intro i hi; rw [← hH]
    by_cases hlt : i < sk.hShell.size
    · simp [Array.getD, hlt]
    · simp [Array.getD, hlt]
  have hKNe : (dom.K == 0) = false := beq_false_of_ne (by omega)
  refine ⟨hWLenD, fun i hi => ?_, ⟨rfl, hWSumD⟩, fun want hw => ?_, fun want hw => ?_,
    fun want hw => ?_, fun want hw => ?_, fun want hw => ?_, fun want hw => ?_, fun w hw => ?_⟩
  · dsimp only [DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301PosAllowed, spec]
    have hLo := (hGB i hi).1; have hHi := (hGB i hi).2
    have hPLo : cs.posLo.getD i cs.gLo = cs.posLo.getD i 0 := by simp only [Array.getD, hPosSz.1, show i < dom.K from hi, ↓reduceDIte]
    have hPHi : cs.posHi.getD i cs.gHi = cs.posHi.getD i 0 := by simp only [Array.getD, hPosSz.2, show i < dom.K from hi, ↓reduceDIte]
    have hNotNPZ : (word.getD i 0 == 0 && cs.reqNonportZ == some false && (sk.hShell.map (· == 3)).getD i false) = false := by
      by_cases h : (word.getD i 0 == 0 && cs.reqNonportZ == some false && (sk.hShell.map (· == 3)).getD i false) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        have he := hnz false h.1.2
        simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD, List.any_eq_false, List.mem_range, Bool.and_eq_true, beq_iff_eq] at he
        have hBad := he i hi
        rw [hIsOrd i hi] at h
        exact absurd ⟨beq_iff_eq.mp h.2, h.1.1⟩ hBad
      · exact Bool.eq_false_iff.mpr h
    have hLo' : cs.gLo ≤ word.getD i 0 := hLo
    have hHi' : word.getD i 0 ≤ cs.gHi := hHi
    have hPBLo : cs.posLo.getD i 0 ≤ word.getD i 0 := (hPB i hi).1
    have hPBHi : word.getD i 0 ≤ cs.posHi.getD i 0 := (hPB i hi).2
    simp only [hPLo, hPHi, hNotNPZ, decide_eq_true hLo', decide_eq_true hHi',
      decide_eq_true hPBLo, decide_eq_true hPBHi, Bool.not_false, Bool.and_self]
  · have he := hz want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, List.contains_eq_mem] at he
    constructor
    · rintro ⟨i, hi, h0⟩
      have hlt : i < word.length := by rw [hWLenD]; exact hi
      have hmem : 0 ∈ word := by
        have : word.getD i 0 ∈ word := by simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
        rwa [h0] at this
      simpa [hmem] using he.symm
    · intro hwt; subst hwt
      have hmem : 0 ∈ word := of_decide_eq_true he
      obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hmem
      exact ⟨i, by show i < dom.K; rw [← hWLenD]; exact hi, by simp [List.getD, List.getElem?_eq_getElem hi, hEq]⟩
  · have he := h5 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD] at he
    rw [← he]; simp only [spec, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨i, hi, ho, h1⟩; exact ⟨i, hi, beq_iff_eq.mp (by rwa [← hIsOrd i hi]), h1⟩
    · rintro ⟨i, hi, ho, h1⟩; exact ⟨i, hi, by rw [hIsOrd i hi, ho]; rfl, h1⟩
  · have he := hnz want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD] at he
    rw [← he]; simp only [spec, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨i, hi, ho, h0⟩; exact ⟨i, hi, beq_iff_eq.mp (by rwa [← hIsOrd i hi]), h0⟩
    · rintro ⟨i, hi, ho, h0⟩; exact ⟨i, hi, by rw [hIsOrd i hi, ho]; rfl, h0⟩
  · have he := hg2 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred] at he
    rw [← he]; simp only [spec, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h g hg; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      have := h i (by rw [← hWLenD]; exact hi); simpa [List.getD, List.getElem?_eq_getElem hi] using this
    · intro h i hi; have hlt : i < word.length := by rw [hWLenD]; exact hi
      exact h _ (by simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt)
  · have he := h00 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD, hKNe, Bool.false_eq_true, ↓reduceIte] at he
    have hEx : (∃ i < dom.K, word.getD i 0 = 0 ∧ (sk.hShell.map (· == 3)).getD i false = true ∧
        word.getD ((i + 1) % dom.K) 0 = 0 ∧ (sk.hShell.map (· == 3)).getD ((i + 1) % dom.K) false = true) ↔
        ((List.range dom.K).any fun i =>
          word.getD i 1 == 0 && word.getD ((i + 1) % dom.K) 1 == 0 &&
          skMeta.hShell.getD i 0 == 3 && skMeta.hShell.getD ((i + 1) % dom.K) 0 == 3) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, h1, h2, h3, h4⟩
        exact ⟨i, hi, ⟨⟨⟨by rw [hGet1 i hi]; exact h1, by rw [hGet1 _ (Nat.mod_lt _ hKPos)]; exact h3⟩,
          beq_iff_eq.mp (by rw [← hIsOrd i hi]; exact h2)⟩,
          beq_iff_eq.mp (by rw [← hIsOrd _ (Nat.mod_lt _ hKPos)]; exact h4)⟩⟩
      · rintro ⟨i, hi, ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩⟩
        exact ⟨i, hi, by rwa [← hGet1 i hi], by rw [hIsOrd i hi, h2]; rfl,
          by rwa [← hGet1 _ (Nat.mod_lt _ hKPos)], by rw [hIsOrd _ (Nat.mod_lt _ hKPos), h4]; rfl⟩
    rw [show spec.K = dom.K from rfl, hEx, ← he]; cases (List.range dom.K).any _ <;> simp
  · have he := h000 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD, hKNe, Bool.false_eq_true, ↓reduceIte] at he
    have hEx : (∃ i < dom.K, word.getD i 0 = 0 ∧ (sk.hShell.map (· == 3)).getD i false = true ∧
        word.getD ((i + 1) % dom.K) 0 = 0 ∧ (sk.hShell.map (· == 3)).getD ((i + 1) % dom.K) false = true ∧
        word.getD ((i + 2) % dom.K) 0 = 0 ∧ (sk.hShell.map (· == 3)).getD ((i + 2) % dom.K) false = true) ↔
        ((List.range dom.K).any fun i =>
          word.getD i 1 == 0 && word.getD ((i + 1) % dom.K) 1 == 0 && word.getD ((i + 2) % dom.K) 1 == 0 &&
          skMeta.hShell.getD i 0 == 3 && skMeta.hShell.getD ((i + 1) % dom.K) 0 == 3 &&
          skMeta.hShell.getD ((i + 2) % dom.K) 0 == 3) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, h1, h2, h3, h4, h5', h6⟩
        exact ⟨i, hi, ⟨⟨⟨⟨⟨by rw [hGet1 i hi]; exact h1, by rw [hGet1 _ (Nat.mod_lt _ hKPos)]; exact h3⟩,
          by rw [hGet1 _ (Nat.mod_lt _ hKPos)]; exact h5'⟩,
          beq_iff_eq.mp (by rw [← hIsOrd i hi]; exact h2)⟩,
          beq_iff_eq.mp (by rw [← hIsOrd _ (Nat.mod_lt _ hKPos)]; exact h4)⟩,
          beq_iff_eq.mp (by rw [← hIsOrd _ (Nat.mod_lt _ hKPos)]; exact h6)⟩⟩
      · rintro ⟨i, hi, ⟨⟨⟨⟨⟨h1, h3⟩, h5'⟩, h2⟩, h4⟩, h6⟩⟩
        exact ⟨i, hi, by rwa [← hGet1 i hi], by rw [hIsOrd i hi, h2]; rfl,
          by rwa [← hGet1 _ (Nat.mod_lt _ hKPos)], by rw [hIsOrd _ (Nat.mod_lt _ hKPos), h4]; rfl,
          by rwa [← hGet1 _ (Nat.mod_lt _ hKPos)], by rw [hIsOrd _ (Nat.mod_lt _ hKPos), h6]; rfl⟩
    rw [show spec.K = dom.K from rfl, hEx, ← he]; cases (List.range dom.K).any _ <;> simp
  · rintro ⟨_, htake⟩; dsimp only [spec] at htake
    rw [List.take_of_length_le (hExclLen w hw).le] at htake
    exact hExNe w hw htake

private theorem statesForModeS3_exists_fst_s3 (isZMode : Bool) (modeId gMax g : Nat)
    (hlo : (if isZMode || modeId == 4 then 0 else 1) ≤ g) (hhi : g ≤ gMax) :
    ∃ s0 ∈ statesForModeS3 isZMode modeId gMax, s0.1 = g := by
  unfold statesForModeS3 statesS3
  by_cases hm4 : modeId == 4
  · simp only [hm4, ↓reduceIte]
    cases g with
    | zero => exact ⟨(0, 0), by simp, rfl⟩
    | succ g1 => cases g1 with
      | zero => exact ⟨(1, 0), by simp, rfl⟩
      | succ k => exact ⟨(k + 2, 0), List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩), rfl⟩
  · simp only [hm4, Bool.false_eq_true, ↓reduceIte]
    cases isZMode with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hg1 : 1 ≤ g := by simpa [hm4] using hlo
      cases g with
      | zero => omega
      | succ g1 => cases g1 with
        | zero => exact ⟨(1, 0), by simp, rfl⟩
        | succ k => exact ⟨(k + 2, 0), List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩), rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases g with
      | zero => exact ⟨(0, 0), by simp, rfl⟩
      | succ g1 => cases g1 with
        | zero => exact ⟨(1, 0), List.mem_append_left _ (List.mem_append_right _ (by simp)), rfl⟩
        | succ k => exact ⟨(k + 2, 0), List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩), rfl⟩

/-- Unlossy soundness of `checkOneLeafSidS3` on Engine-0 leaves (`sk.cSS ≠ 1`, `dom.regime ≠ .all`),
preserving `finPool` extensions for `.ofWordIn` and full `buildDPGraphS3`/`dpCert` bindings
for `.ofEngine0DP`. -/
theorem checkOneLeafSidS3_bound_sound (hK2 : VoronoiK2OnlineUbSound)
    {bun : DPBundleS3} (hNum : bun.uNum = 218039432) (hDenU : bun.uDen = 1000000000)
    (hDenPos : 0 < bun.den)
    {dom : NativeKernel.VoronoiK3.DomainSpec} (hNotAll : dom.regime ≠ .all)
    (hGMaxB : dom.gMax < 2 ^ 16)
    {sk : SkelS3} (hNotEar : sk.cSS ≠ 1) {skMeta : SkelMeta}
    {sid : Nat} {ob : NativeKernel.VoronoiK3.LeafObligation}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hResNE : resolved ≠ [])
    (hDenR : ∀ r ∈ resolved, r.1.den = bun.den)
    (hAllModes : ∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 0)
    {memo0 memo1 : K2Memo} {tolOrd tolCut : Int}
    (hm0 : NKK2MemoSound bun.uNum bun.uDen memo0)
    (hChk : checkOneLeafSidS3 bun dom sk sid ob resolved memo0 tolOrd tolCut = some (true, memo1))
    (hKPos : 0 < dom.K) (hH : sk.hShell = skMeta.hShell)
    (hEar : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 dom sk sid ob.constraints).exclWords, w.length = dom.K)
    {word : List Nat}
    (hwin : wordInObligation (ofNKDomainSpec dom) skMeta sid word (ofNKLeafObligation ob) = true) :
    NKK2MemoSound bun.uNum bun.uDen memo1 ∧
    Schema3BoundOutcome bun dom sk sid word resolved := by
  obtain ⟨hNotContra, _, _, hPB, _, _, _, _, _, _, hWiMem, _, _, _⟩ :=
    compileConstraintsS3_sound hwin hKPos hH hEar
  unfold checkOneLeafSidS3 at hChk
  have hIsEarF : (sk.cSS == 1) = false := beq_false_of_ne hNotEar
  have hNotAllB : (dom.regime == .all) = false := beq_false_of_ne hNotAll
  simp only [hNotContra, hIsEarF, hNotAllB, Bool.false_eq_true, Bool.and_false,
    Bool.not_false, ↓reduceIte, Bind.bind, Option.bind] at hChk
  set cs := compileConstraintsS3 dom sk sid ob.constraints
  set isZMode := (dom.regime == .z)
  let buildStep := fun ((gs, pl) : List (Nat × TermSpecS3 × List (Nat × Nat) × Array (Array (Option TermSpecS3)) ×
        Array (K2Map (Array Int) TermSpecS3) × (Nat × Nat × Nat → TermSpecS3)) × K2PoolS3)
      (r : BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff × NativeKernel.VoronoiK3.MotherPriceTable) =>
    let st0 : TBS3 := { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
                        coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl }
    let (fv, sts, nw, tw, ec, stEnd) := buildDPGraphS3 sk dom.gMax isZMode st0
    (gs ++ [(r.1.modeId, fv, sts, nw, tw, ec)], stEnd.pool)
  have hFoldSpec := buildStepS3_foldl_wf_extends bun.den dom.gMax sk isZMode resolved hDenR
    [] (K2PoolS3.empty bun.den) (k2PoolS3_empty_wf bun.den) hGMaxB
  set buildRes := resolved.foldl buildStep ([], K2PoolS3.empty bun.den)
  cases hPool : evalPoolOnlineS3 buildRes.2 bun.uNum bun.uDen memo0 tolOrd tolCut with
  | none => rw [hPool] at hChk; cases hChk
  | some pRes =>
    rcases pRes with ⟨faceB, bndB, memoOut⟩
    rw [hPool] at hChk; dsimp only at hChk
    obtain ⟨hm1, hFB, hBB, hFC, hBC⟩ := evalPoolOnlineS3_sound hK2 hNum hDenU hm0 hPool
    have hFC' : ∀ (i : Nat) (hi : i < buildRes.2.fList.size),
        K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (buildRes.2.fList[i]'hi))) (faceB.getD i 0) := hFC
    have hBC' : ∀ (j : Nat) (hj : j < buildRes.2.bList.size),
        K2BoundaryCert (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey 218039432 1000000000 (buildRes.2.bList[j]'hj)))
          (bndB.getD j 0) := by
      simpa only [hNum, hDenU] using hBC
    cases hwiCase : cs.wordIn with
    | some words =>
      simp only [hwiCase] at hChk
      have ⟨hAllTrue, hMEq⟩ := Prod.mk.inj (Option.some.inj hChk)
      have hAllTrue' : (words.all fun w => buildRes.1.any fun g =>
          match evalWordOneTableS3 bun.den dom.K isZMode g.1 dom.gMax faceB bndB g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 w with
          | some v => decide (v < 0)
          | none => false) = true := hAllTrue
      subst hMEq
      refine ⟨hm1, ?_⟩
      have hWordHit := List.all_eq_true.mp hAllTrue' word (hWiMem words hwiCase)
      rw [List.any_eq_true] at hWordHit
      obtain ⟨g, hgMem, hgOk⟩ := hWordHit
      obtain ⟨k, hk, hEqk⟩ := List.getElem_of_mem hgMem
      have hkR : k < resolved.length := by
        have hL : buildRes.1.length = resolved.length := by simpa using hFoldSpec.2.2.2.1
        omega
      obtain ⟨plIn, plOut, hWfIn, _, hExtFin, hPlOut, hGAt⟩ := hFoldSpec.2.2.1 k hkR
      rcases hEqR : resolved[k]'hkR with ⟨tb, bid, df, mt⟩
      rw [hEqR] at hGAt hPlOut
      have hGG : g = buildRes.1.getD k (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) := by
        simp [List.getD, hk, hEqk]
      rw [hGG, show k = ([] : List _).length + k by simp, hGAt] at hgOk
      generalize hbg : buildDPGraphS3 sk dom.gMax isZMode
        { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn } = res at hgOk hPlOut
      dsimp only at hgOk
      cases hev : evalWordOneTableS3 bun.den dom.K isZMode tb.modeId dom.gMax faceB bndB
          res.1 res.2.1 res.2.2.1 res.2.2.2.1 word with
      | none => rw [hev] at hgOk; simp at hgOk
      | some v =>
        rw [hev] at hgOk
        exact .ofWordIn hNum hDenU hDenPos hNotEar isZMode rfl hNotAll hDenR
          faceB bndB buildRes.2 hFB hBB hFC' hBC' tb bid df mt (hEqR ▸ List.getElem_mem hkR)
          plIn hWfIn (by rw [hbg, hPlOut]; exact hExtFin) v (of_decide_eq_true hgOk)
          (by dsimp only; rw [hbg]; exact hev)
    | none =>
      simp only [hwiCase] at hChk
      by_cases hCap : NativeKernel.VoronoiK3.checkExclCaps cs.exclWords ob.k5ExclWords = true
      · simp only [hCap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
        have ⟨hAllOk', hMEq⟩ := Prod.mk.inj (Option.some.inj hChk)
        subst hMEq
        refine ⟨hm1, ?_⟩
        obtain ⟨_, hWLen, hWSum, hWMax, _, hReg, _, _⟩ := wordInObligation_props hwin
        have hWLenD : word.length = dom.K := by simpa [ofNKDomainSpec] using hWLen
        have hWSumD : word.sum = dom.B := by simpa [ofNKDomainSpec] using hWSum
        have hPosHiSz : cs.posHi.size = dom.K := by dsimp only [cs]; unfold compileConstraintsS3; simp
        have hPosHiEq : ∀ i < dom.K, cs.posHi.getD i dom.gMax = cs.posHi.getD i 0 := fun i hi => by
          simp [Array.getD, hPosHiSz, hi]
        have hRPos : 0 < resolved.length := List.length_pos_iff.mpr hResNE
        set mode0 := (resolved.head?.map (·.1.modeId)).getD 0
        have hGLen : buildRes.1.length = resolved.length := by simpa using hFoldSpec.2.2.2.1
        have hHead0 : buildRes.1.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
            buildRes.1.getD 0 (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) := by
          cases buildRes.1 <;> rfl
        obtain ⟨pl0, pl0O, hWf0, _, _, _, hG0⟩ := hFoldSpec.2.2.1 0 hRPos
        have hHeadEq : buildRes.1.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
            (mode0, (buildDPGraphS3 sk dom.gMax isZMode
              { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).1,
             statesForModeS3 isZMode mode0 dom.gMax,
             (buildDPGraphS3 sk dom.gMax isZMode
              { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.1,
             (buildDPGraphS3 sk dom.gMax isZMode
              { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.2.1,
             (buildDPGraphS3 sk dom.gMax isZMode
              { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.2.2.1) := by
          have hSp0 := buildDPGraphS3_spec (tb := (resolved[0]'hRPos).1) (sk := sk) (gMax := dom.gMax) (isZMode := isZMode)
            (st0 := { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                      coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 })
            ⟨rfl, rfl, rfl, (hDenR _ (List.getElem_mem hRPos)).symm, hWf0⟩ hGMaxB
          have hMd0 : (resolved[0]'hRPos).1.modeId = mode0 := hAllModes _ (List.getElem_mem hRPos)
          have hG0' : buildRes.1.getD 0 (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
              ((resolved[0]'hRPos).1.modeId,
               (buildDPGraphS3 sk dom.gMax isZMode
                { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                  coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).1,
               (buildDPGraphS3 sk dom.gMax isZMode
                { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                  coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.1,
               (buildDPGraphS3 sk dom.gMax isZMode
                { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                  coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.1,
               (buildDPGraphS3 sk dom.gMax isZMode
                { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                  coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.2.1,
               (buildDPGraphS3 sk dom.gMax isZMode
                { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false, tb := (resolved[0]'hRPos).1,
                  coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.2.2.1) := by
            simpa only [List.length_nil, Nat.zero_add] using hG0
          rw [hHead0, hG0', hSp0.1]
          exact Prod.ext hMd0 (Prod.ext rfl (Prod.ext (by rw [hMd0]) (Prod.ext rfl (Prod.ext rfl rfl))))
        set states := statesForModeS3 isZMode mode0 dom.gMax
        set stateArr := states.toArray
        have hStsEq : (buildRes.1.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).2.2.1 = states := by
          rw [hHeadEq]
        have hModeEq : (buildRes.1.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1 = mode0 := by
          rw [hHeadEq]
        have hStsND : states.Nodup := statesForModeS3_nodup isZMode mode0 dom.gMax
        have hFilt := wordMatchesDPFilter_unrot hwin hH hEar hKPos hExclLen
        have hEdgeMemFold : ∀ (t : Nat), t < dom.K → ∀ sc ∈ states,
            ∀ sn ∈ nextStatesS3 isZMode mode0 dom.gMax sc,
            let stIdx := fun s => (states.findIdx? (· == s)).getD 0
            let tms := buildRes.1.map fun g =>
              let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find?
                #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
              if t == dom.K - 1 then eTm
              else
                let nTm := ((g.2.2.2.1.getD (t + 1) #[]).getD sn.1 none).getD (#[], #[], 0)
                mergeTmS3 eTm nTm
            ({ srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
               srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
               isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
               tableTerms := mergeTableTermsArr tms } : NativeKernel.VoronoiK3.DPTransEdge) ∈
              (states.foldl (fun acc sc' =>
                (nextStatesS3 isZMode mode0 dom.gMax sc').foldl (fun a2 sn' =>
                  let key : Array Int := #[Int.ofNat sc'.1, Int.ofNat sc'.2, Int.ofNat sn'.1, Int.ofNat sn'.2]
                  let tms' := buildRes.1.map fun g =>
                    let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                    if t == dom.K - 1 then eTm
                    else
                      let nTm := ((g.2.2.2.1.getD (t + 1) #[]).getD sn'.1 none).getD (#[], #[], 0)
                      mergeTmS3 eTm nTm
                  { srcLocal := stIdx sc', dstLocal := stIdx sn', gCur := sc'.1, gNext := sn'.1,
                    srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                    isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
                    tableTerms := mergeTableTermsArr tms' } :: a2) acc) []) := by
          intro t ht sc hsc sn hsn
          let mkEd (a b : Nat × Nat) : NativeKernel.VoronoiK3.DPTransEdge :=
            let key : Array Int := #[Int.ofNat a.1, Int.ofNat a.2, Int.ofNat b.1, Int.ofNat b.2]
            let tms' := buildRes.1.map fun g =>
              let eTm := ((g.2.2.2.2.1.getD t (K2Map.empty 4)).find? key).getD (#[], #[], 0)
              if t == dom.K - 1 then eTm
              else
                let nTm := ((g.2.2.2.1.getD (t + 1) #[]).getD b.1 none).getD (#[], #[], 0)
                mergeTmS3 eTm nTm
            { srcLocal := (states.findIdx? (· == a)).getD 0, dstLocal := (states.findIdx? (· == b)).getD 0,
              gCur := a.1, gNext := b.1,
              srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
              isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
              tableTerms := mergeTableTermsArr tms' }
          have hInMono : ∀ (L : List (Nat × Nat)) (a0 : List NativeKernel.VoronoiK3.DPTransEdge) (x : NativeKernel.VoronoiK3.DPTransEdge),
              x ∈ a0 → x ∈ L.foldl (fun acc b => mkEd sc b :: acc) a0 := by
            intro L; induction L with
            | nil => intro _ _ hx; exact hx
            | cons _ _ ihL => intro a0 x hx; exact ihL _ _ (List.mem_cons_of_mem _ hx)
          have hOutMono : ∀ (L : List (Nat × Nat)) (a0 : List NativeKernel.VoronoiK3.DPTransEdge) (x : NativeKernel.VoronoiK3.DPTransEdge),
              x ∈ a0 → x ∈ L.foldl (fun acc a => (nextStatesS3 isZMode mode0 dom.gMax a).foldl (fun a2 b => mkEd a b :: a2) acc) a0 := by
            intro L; induction L with
            | nil => intro _ _ hx; exact hx
            | cons a _ ihL =>
              intro a0 x hx; simp only [List.foldl_cons]
              apply ihL
              have hI : ∀ (M : List (Nat × Nat)) (acc : List NativeKernel.VoronoiK3.DPTransEdge), x ∈ acc → x ∈ M.foldl (fun a2 b => mkEd a b :: a2) acc := by
                intro M; induction M with
                | nil => intro _ h; exact h
                | cons _ _ ihM => intro acc h; exact ihM _ (List.mem_cons_of_mem _ h)
              exact hI _ _ hx
          have hInHit : ∀ (L : List (Nat × Nat)) (a0 : List NativeKernel.VoronoiK3.DPTransEdge),
              sn ∈ L → mkEd sc sn ∈ L.foldl (fun acc b => mkEd sc b :: acc) a0 := by
            intro L; induction L with
            | nil => intro _ h; cases h
            | cons b _ ihL =>
              intro a0 h; simp only [List.foldl_cons]
              rcases List.mem_cons.mp h with rfl | hr
              · exact hInMono _ _ _ List.mem_cons_self
              · exact ihL _ hr
          have hOutHit : ∀ (L : List (Nat × Nat)) (a0 : List NativeKernel.VoronoiK3.DPTransEdge),
              sc ∈ L → mkEd sc sn ∈ L.foldl (fun acc a => (nextStatesS3 isZMode mode0 dom.gMax a).foldl (fun a2 b => mkEd a b :: a2) acc) a0 := by
            intro L; induction L with
            | nil => intro _ h; cases h
            | cons a _ ihL =>
              intro a0 h; simp only [List.foldl_cons]
              rcases List.mem_cons.mp h with rfl | hr
              · exact hOutMono _ _ _ (hInHit _ _ hsn)
              · exact ihL _ hr
          exact hOutHit states [] hsc
        refine .ofEngine0DP hNum hDenU hDenPos hNotEar isZMode rfl hDenR
          faceB bndB buildRes.2 hFB hBB hFC' hBC' mode0 rfl hNotAll hAllModes
          buildRes.1 hGLen
          (fun k hk => by
            obtain ⟨plIn, _, hWfIn, _, hExtFin, hPlOut, hGAt⟩ := hFoldSpec.2.2.1 k hk
            exact ⟨plIn, hWfIn, hPlOut ▸ hExtFin, by simpa using hGAt⟩)
          (fun s0 hs0 hs0Fst => by
            obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem (by simpa [stateArr] using hs0 : s0 ∈ stateArr.toList)
            have hidxA : idx < stateArr.size := by simpa using hidxLt
            have hSC : stateArr.getD idx (0, 0) = s0 := by
              simp only [Array.getD, hidxA, ↓reduceDIte]; simpa [Array.getElem_toList] using hidxEq
            have hIdxEq : (states.findIdx? (· == s0)).getD 0 = idx := by
              have hS : states[idx]'(by simpa [stateArr] using hidxLt) = s0 := by simpa [stateArr] using hidxEq
              have hFind : states.findIdx? (· == s0) = some idx := by
                rw [List.findIdx?_eq_some_iff_getElem]
                refine ⟨by simpa [stateArr] using hidxLt, by simp [hS], fun j hj => ?_⟩
                have hjLt : j < states.length := lt_trans hj (by simpa [stateArr] using hidxLt)
                have hne : states[j]'hjLt ≠ s0 := fun heq => by
                  have hFin := (List.nodup_iff_injective_getElem.mp hStsND)
                    (a₁ := ⟨j, hjLt⟩) (a₂ := ⟨idx, by simpa [stateArr] using hidxLt⟩) (heq.trans hS.symm)
                  have : j = idx := congrArg Fin.val hFin
                  omega
                simp [hne]
              simp [hFind]
            have hElemLeSum : word.getD 0 0 ≤ dom.B := by
              have hlt : 0 < word.length := by omega
              have hleS : ∀ (x : Nat) (L : List Nat), x ∈ L → x ≤ L.sum := by
                intro x L; induction L with
                | nil => intro h; cases h
                | cons _ _ ih =>
                  intro h
                  rcases List.mem_cons.mp h with rfl | hr
                  · simp
                  · have := ih hr; simp only [List.sum_cons]; omega
              exact (hleS _ word (by
                simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt)).trans hWSumD.le
            have hStartMem : ∀ (sa : Array (Nat × Nat)) (L : List Nat) (acc : Array (Nat × Nat)) (j : Nat),
                j ∈ L → sa.getD j (0, 0) = s0 →
                cs.posLo.getD 0 0 ≤ s0.1 → s0.1 ≤ cs.posHi.getD 0 dom.gMax → s0.1 ≤ dom.B →
                (j, s0.1) ∈ (L.foldl (fun a k =>
                  let sc := sa.getD k (0, 0)
                  if cs.posLo.getD 0 0 ≤ sc.1 && sc.1 ≤ cs.posHi.getD 0 dom.gMax && sc.1 ≤ dom.B then
                    a.push (k, sc.1)
                  else a) acc).toList := by
              intro sa L; induction L with
              | nil => intro _ _ hm; cases hm
              | cons k rest ih =>
                intro acc j hm hj hlo hhi hB
                have hmono : ∀ (M : List Nat) (a0 : Array (Nat × Nat)) (p : Nat × Nat), p ∈ a0.toList →
                    p ∈ (M.foldl (fun a k =>
                      let sc := sa.getD k (0, 0)
                      if cs.posLo.getD 0 0 ≤ sc.1 && sc.1 ≤ cs.posHi.getD 0 dom.gMax && sc.1 ≤ dom.B then
                        a.push (k, sc.1)
                      else a) a0).toList := by
                  intro M; induction M with
                  | nil => intro _ _ hp; exact hp
                  | cons _ _ ihM =>
                    intro a0 p hp; simp only [List.foldl_cons]; split
                    · exact ihM _ _ (by rw [Array.toList_push]; exact List.mem_append_left _ hp)
                    · exact ihM _ _ hp
                simp only [List.foldl_cons]
                rcases List.mem_cons.mp hm with rfl | hrest
                · have hc : (cs.posLo.getD 0 0 ≤ s0.1 && s0.1 ≤ cs.posHi.getD 0 dom.gMax && s0.1 ≤ dom.B) = true := by
                    simp only [decide_eq_true hlo, decide_eq_true hhi, decide_eq_true hB, Bool.and_self]
                  simp only [hj, hc, ↓reduceIte]
                  exact hmono rest _ _ (by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton_self _))
                · exact ih _ j hrest hj hlo hhi hB
            have hFindS := hStartMem stateArr (List.range stateArr.size) #[] idx (List.mem_range.mpr hidxA) hSC
              (by rw [hs0Fst]; exact (hPB 0 hKPos).1)
              (by rw [hs0Fst, hPosHiEq 0 hKPos]; exact (hPB 0 hKPos).2)
              (by rw [hs0Fst]; exact hElemLeSum)
            obtain ⟨pk, hpk, hEqpk⟩ := List.getElem_of_mem hFindS
            rw [Array.length_toList] at hpk; rw [Array.getElem_toList] at hEqpk
            simp only [hStsEq, hModeEq] at hAllOk'
            have hChkAt := (Array.all_eq_true.mp hAllOk') pk hpk
            let sArr : Array (Nat × Nat) := (List.range states.toArray.size).foldl (fun (acc : Array (Nat × Nat)) idx =>
              let sc := states.toArray.getD idx (0, 0)
              if cs.posLo.getD 0 0 ≤ sc.1 && sc.1 ≤ cs.posHi.getD 0 dom.gMax && sc.1 ≤ dom.B then
                acc.push (idx, sc.1)
              else acc) #[]
            have hpk' : pk < sArr.size := hpk
            have hEqpk' : sArr[pk]'hpk' = (idx, s0.1) := hEqpk
            have hSndEq : (sArr[pk]'hpk').2 = s0.1 := congrArg Prod.snd hEqpk'
            let g0 := (sArr[pk]'hpk').2
            let dpCert0 : NativeKernel.VoronoiK3.FixedSkeletonDPCert := {
              schemaMode := .k3Engine0 (match dom.regime with | .all => .all | .bh => .bh | .z => .z) dom.d
              nTarget := dom.nTarget, BFull := dom.B, K := dom.K, d := dom.d, den := bun.den,
              kTables := resolved.length,
              filter := {
                K := dom.K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
                c2Flag := false, e1Flag := false, psiMode := .off,
                posLo := cs.posLo, posHi := cs.posHi, isOrd := sk.hShell.map (· == 3),
                earFu := [], earFm := [],
                reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
                reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
                exclWords := cs.exclWords }
              startStates := #[sArr[pk]'hpk']
              motherTables := (resolved.map (·.2.2.2)).toArray
              tableDiffs := (resolved.zipIdx.map fun (r, i) => (i, r.2.2.1)).toArray
              faceBounds := faceB, bndBounds := bndB
              fixedTerms := mergeTableTermsArr (buildRes.1.map fun (_, fv, _, nw, _, _) =>
                match (nw.getD 0 #[]).getD g0 none with
                | some nt => mergeTmS3 fv nt
                | none => fv)
              stepEdges := (List.range dom.K).toArray.map fun i =>
                (states.foldl (fun acc sc =>
                  (nextStatesS3 isZMode mode0 dom.gMax sc).foldl (fun a2 sn =>
                    let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
                    let tms := buildRes.1.map fun (_, _, _, nw, tw, _) =>
                      let eTm := ((tw.getD i (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                      if i == dom.K - 1 then eTm
                      else
                        let nTm := ((nw.getD (i + 1) #[]).getD sn.1 none).getD (#[], #[], 0)
                        mergeTmS3 eTm nTm
                    let ed : NativeKernel.VoronoiK3.DPTransEdge := {
                      srcLocal := match states.findIdx? (· == sc) with | some k => k | none => 0,
                      dstLocal := match states.findIdx? (· == sn) with | some k => k | none => 0,
                      gCur := sc.1, gNext := sn.1,
                      srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                      isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
                      tableTerms := mergeTableTermsArr tms }
                    ed :: a2) acc) []).toArray }
            refine ⟨dpCert0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              (by
                exact nk_checkFixedSkeletonDPBucketed_sound hChkAt),
              by exact hFilt,
              by rw [show (trFixedSkeletonDPCert dpCert0).startStates.toList = [sArr[pk]'hpk'] from rfl, hEqpk', hIdxEq]
                 exact List.mem_singleton_self _,
              fun k hk => by
                have hkG : k < buildRes.1.length := hGLen.symm ▸ hk
                have hG0Eq : g0 = s0.1 := hSndEq
                simp only [dpCert0, trFixedSkeletonDPCert, mergeTableTermsArr, hG0Eq,
                  Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
                  Array.getElem?_map, List.getElem?_toArray, List.getElem?_map,
                  List.getElem?_eq_getElem hkG, Option.map_some, Option.getD_some]
                cases (buildRes.1[k].2.2.2.1[0]?.getD #[])[s0.1]?.getD none <;> rfl,
              fun t ht sc hsc sn hsn => by
                have hMem := hEdgeMemFold t ht sc hsc sn hsn
                rw [show (trFixedSkeletonDPCert dpCert0).stepEdges.getD t #[] =
                    (dpCert0.stepEdges.getD t #[]).map DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.trDPTransEdge by
                  simp [trFixedSkeletonDPCert, Array.getD, dpCert0, ht]]
                rw [Array.toList_map]
                have hEqStep : dpCert0.stepEdges.getD t #[] =
                    (states.foldl (fun acc sc' =>
                      (nextStatesS3 isZMode mode0 dom.gMax sc').foldl (fun a2 sn' =>
                        let key : Array Int := #[Int.ofNat sc'.1, Int.ofNat sc'.2, Int.ofNat sn'.1, Int.ofNat sn'.2]
                        let tms := buildRes.1.map fun (_, _, _, nw, tw, _) =>
                          let eTm := ((tw.getD t (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                          if t == dom.K - 1 then eTm
                          else
                            let nTm := ((nw.getD (t + 1) #[]).getD sn'.1 none).getD (#[], #[], 0)
                            mergeTmS3 eTm nTm
                        ({ srcLocal := (states.findIdx? (· == sc')).getD 0,
                           dstLocal := (states.findIdx? (· == sn')).getD 0,
                           gCur := sc'.1, gNext := sn'.1,
                           srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                           isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
                           tableTerms := mergeTableTermsArr tms } : NativeKernel.VoronoiK3.DPTransEdge) :: a2) acc) []).toArray := by
                  simp only [dpCert0, Array.getD_eq_getD_getElem?, Array.getElem?_map,
                    List.getElem?_toArray, List.getElem?_range, ht,
                    Option.map_some, Option.getD_some]
                  refine congrArg List.toArray ?_
                  congr 1; funext acc sc'; congr 1; funext a2 sn'
                  cases states.findIdx? (· == sc') <;> cases states.findIdx? (· == sn') <;> rfl
                exact List.mem_map.mpr ⟨_, by rw [hEqStep]; exact hMem, by
                  simp [DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.trDPTransEdge, DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.trTableTermSpec,
                    mergeTableTermsArr, List.map_map, Function.comp_def, beq_iff_eq]
                  exact ⟨rfl, rfl⟩⟩⟩)
      · simp only [hCap, Bool.not_false, ↓reduceIte] at hChk; cases hChk

private theorem resolveRef_inv (bun : DPBundleS3)
    (btUniv : Array (Array NativeKernel.VoronoiK3.V301 × Array NativeKernel.VoronoiK3.E301 ×
      Array NativeKernel.VoronoiK3.V301))
    (P : BndTableS3 → Prop) (refs : List DPTableRefS3)
    (a0 a1 : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable))
    (h0 : ∀ r ∈ a0, P r.1)
    (hRef : ∀ ref ∈ refs, ∀ pa' lxa' lea' p1a' p2a',
      let bt := bun.baseTables.getD ref.bid default
      let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
      P (mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a'))
    (h : forIn (m := Option) refs a0 (fun ref res => do
      if bun.baseTables.size ≤ ref.bid then none
      else
        let bt := bun.baseTables.getD ref.bid default
        let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
        let pa' ← NativeKernel.VoronoiK3.applySparseDelta bt.p ref.sp
        let lxa' ← NativeKernel.VoronoiK3.applySparseDelta bt.lx ref.slx
        let lea' ← NativeKernel.VoronoiK3.applySparseDelta bt.le ref.sle
        let p1a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p1 ref.sp1
        let p2a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p2 ref.sp2
        let tb := mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a'
        let mt : NativeKernel.VoronoiK3.MotherPriceTable := ⟨bt.L, bt.p, bt.lx, bt.le, bt.p1, bt.p2, #[]⟩
        let df : NativeKernel.VoronoiK3.PriceTableDiff := ⟨ref.dL, ref.sp, ref.slx, ref.sle, ref.sp1, ref.sp2, []⟩
        pure (ForInStep.yield (res ++ [(tb, ref.bid, df, mt)]))) = some a1) :
    (∀ r ∈ a1, P r.1) ∧ (a0 ≠ [] ∨ refs ≠ [] → a1 ≠ []) := by
  induction refs generalizing a0 with
  | nil =>
    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨h0, fun hne => hne.resolve_right (by simp)⟩
  | cons ref rs ih =>
    simp only [List.forIn_cons, Bind.bind, Option.bind] at h
    by_cases hsz : bun.baseTables.size ≤ ref.bid
    · simp only [hsz, ↓reduceIte] at h; cases h
    · simp only [hsz, ↓reduceIte] at h
      cases hp : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p ref.sp with
      | none => rw [hp] at h; cases h
      | some pa' => rw [hp] at h; dsimp only at h; cases hlx : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).lx ref.slx with
        | none => rw [hlx] at h; cases h
        | some lxa' => rw [hlx] at h; dsimp only at h; cases hle : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).le ref.sle with
          | none => rw [hle] at h; cases h
          | some lea' => rw [hle] at h; dsimp only at h; cases hp1 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p1 ref.sp1 with
            | none => rw [hp1] at h; cases h
            | some p1a' => rw [hp1] at h; dsimp only at h; cases hp2 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p2 ref.sp2 with
              | none => rw [hp2] at h; cases h
              | some p2a' =>
                rw [hp2] at h; dsimp only at h
                have hNext := ih _ (fun r hr => by
                  rcases List.mem_append.mp hr with hl | hrr
                  · exact h0 r hl
                  · rcases List.mem_singleton.mp hrr with rfl
                    exact hRef ref List.mem_cons_self pa' lxa' lea' p1a' p2a')
                  (fun rf hrf => hRef rf (List.mem_cons_of_mem _ hrf)) h
                exact ⟨hNext.1, fun _ => hNext.2 (Or.inl (by simp))⟩

/-- Top-level Engine-0 bundle exclusion theorem bound DIRECTLY to the exact
`checkK3Schema3BundleWithMemo dpData ptreeData skelBank mIn = some (piBun, nChk, mOut)`
call produced by `PartitionTree.TreeDispatch.k3TreeActiveLeaf_wired`. -/
theorem checkK3Schema3Bundle_engine0_excluded_of_align
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData : Array Int}
    {skelBank : K2Map (Array Int) SkelS3}
    {memo0 memoFin : K2Memo} {tolOrd tolCut : Int} {pi nChk : Nat}
    (hm0 : NKK2MemoSound 218039432 1000000000 memo0)
    (hChk : checkK3Schema3BundleWithMemo dpData ptreeData skelBank memo0 tolOrd tolCut =
      some (pi, nChk, memoFin))
    {bun : DPBundleS3} {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    {obs : List NativeKernel.VoronoiK3.LeafObligation}
    (hBun : decodeDPBundleS3 dpData = some bun)
    (hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData = some ptb)
    (hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs)
    (hK3 : 3 ≤ ptb.dom.K) (hGMaxB : ptb.dom.gMax < 2 ^ 16)
    (hNotAll : ptb.dom.regime ≠ .all)
    {ob : NativeKernel.VoronoiK3.LeafObligation} (hob : ob ∈ obs)
    {lid : Nat} (hkind : ob.kind = .active lid)
    {lf : DPLeafS3}
    (hLf : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
      m.insert #[Int.ofNat lf'.leafId] lf')
      (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf)
    {sid : Nat} (hsid : sid ∈ ob.sids)
    {sk : SkelS3} {skMeta : SkelMeta}
    (hSkFind : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
      Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk)
    (hNotEar : sk.cSS ≠ 1) (hSkK : sk.K = ptb.dom.K)
    (hH : sk.hShell = skMeta.hShell)
    (hEar : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 ptb.dom sk sid ob.constraints).exclWords, w.length = ptb.dom.K)
    (hAllModes : ∀ (r1 r2 : DPTableRefS3), r1 ∈ lf.refs.toList → r2 ∈ lf.refs.toList →
      (bun.baseTables.getD r1.bid default).modeId = (bun.baseTables.getD r2.bid default).modeId)
    {word : List Nat} (hWSumPos : 0 < word.sum)
    (hwin : wordInObligation (ofNKDomainSpec ptb.dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (isZMode : Bool) (path : Nat → Nat × Nat),
      (∀ t, path t ∈ statesForModeS3 isZMode modeId ptb.dom.gMax) →
      (∀ t < sk.K, (path t).1 = word.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId ptb.dom.gMax (path t)) →
      SkelS3CoverAlign D hT ha0 sk modeId ptb.dom.gMax isZMode word path mirror) :
    False := by
  have hKPos : 0 < ptb.dom.K := by omega
  obtain ⟨_, hWLen, hWSum, hWMax, _, hReg, _, _⟩ := wordInObligation_props hwin
  have hWLenD : word.length = ptb.dom.K := by simpa [ofNKDomainSpec] using hWLen
  have hWLe : ∀ i < ptb.dom.K, word.getD i 0 ≤ ptb.dom.gMax := fun i hi => by
    have hlt : i < word.length := by omega
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ (by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt))
  have hBHPos : ptb.dom.regime = .bh → ∀ i < ptb.dom.K, 1 ≤ word.getD i 0 := fun hr i hi => by
    have hbh : (ofNKDomainSpec ptb.dom).regime = .bh := by unfold ofNKDomainSpec; dsimp only; rw [hr]; rfl
    simp only [hbh, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
    have hlt : i < word.length := by omega
    have hne : word.getD i 0 ≠ 0 := fun hz => hReg (hz ▸ by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt)
    omega
  unfold checkK3Schema3BundleWithMemo at hChk
  simp only [hBun, hPtb, Bind.bind, Option.bind] at hChk
  by_cases hHdr : (bun.nTarget != ptb.dom.nTarget || bun.B != ptb.dom.B ||
      bun.K != ptb.dom.K || bun.d != ptb.dom.d || bun.gMax != ptb.dom.gMax ||
      bun.cSS != ptb.dom.cSS || bun.uNum != 218039432 || bun.uDen != 1000000000 ||
      bun.den ≤ 0) = true
  · simp only [hHdr, ↓reduceIte] at hChk; cases hChk
  · simp only [hHdr, Bool.false_eq_true, ↓reduceIte, hVal] at hChk
    have hHdrP : bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧ 0 < bun.den := by
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_le] at hHdr
      exact ⟨hHdr.1.1.2, hHdr.1.2, hHdr.2⟩
    cases hBtLoop : (forIn (m := Option) bun.baseTables
        (#[] : Array (Array NativeKernel.VoronoiK3.V301 × Array NativeKernel.VoronoiK3.E301 ×
          Array NativeKernel.VoronoiK3.V301)) _) with
    | none => rw [hBtLoop] at hChk; cases hChk
    | some btUniv =>
      rw [hBtLoop] at hChk; dsimp only at hChk
      cases hObsLoop : (forIn (m := Option) obs (memo0, 0) _) with
      | none => rw [hObsLoop] at hChk; cases hChk
      | some finPair =>
        have hForEach : ∀ (L : List NativeKernel.VoronoiK3.LeafObligation) (s0 s1 : K2Memo × Nat)
            (f : NativeKernel.VoronoiK3.LeafObligation → K2Memo × Nat → Option (ForInStep (K2Memo × Nat))),
            (∀ x s fs, NKK2MemoSound 218039432 1000000000 s.1 → f x s = some fs →
              ∃ s', fs = ForInStep.yield s' ∧ NKK2MemoSound 218039432 1000000000 s'.1 ∧
                (x = ob → ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
                  (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 0) ∧
                  NKK2MemoSound 218039432 1000000000 mIn ∧
                  checkOneLeafSidS3 bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut))) →
            NKK2MemoSound 218039432 1000000000 s0.1 →
            forIn L s0 f = some s1 →
            ob ∈ L →
            ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
              (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 0) ∧
              NKK2MemoSound 218039432 1000000000 mIn ∧
              checkOneLeafSidS3 bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut) := by
          intro L; induction L with
          | nil => intro _ _ _ _ _ _ h; cases h
          | cons x xs ih =>
            intro s0 s1 f hSt hm hF hM
            simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hfx : f x s0 with
            | none => rw [hfx] at hF; cases hF
            | some fs =>
              obtain ⟨s', rfl, hm', hOb⟩ := hSt x s0 fs hm hfx
              rw [hfx] at hF; dsimp only at hF
              rcases List.mem_cons.mp hM with rfl | hr
              · exact hOb rfl
              · exact ih s' s1 f hSt hm' hF hr
        have hMemoOne : ∀ {sk' : SkelS3} {sd : Nat} {ob' : NativeKernel.VoronoiK3.LeafObligation}
            {res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)} {mA mO : K2Memo} {ok : Bool},
            NKK2MemoSound 218039432 1000000000 mA →
            checkOneLeafSidS3 bun ptb.dom sk' sd ob' res' mA tolOrd tolCut = some (ok, mO) →
            NKK2MemoSound 218039432 1000000000 mO := by
          intro sk' sd ob' res' mA mO ok hmA h
          unfold checkOneLeafSidS3 at h
          by_cases hct : (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).contradiction = true
          · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
          · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hg1 : ((sk'.cSS == 1) && ((res'.head?.map (·.1.modeId)).getD 4 == 6) && ptb.dom.regime != .bh) = true
            · simp only [hg1, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
            · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hg2 : (!(sk'.cSS == 1) && (ptb.dom.regime == .all) && ((res'.head?.map (·.1.modeId)).getD 4 != 4)) = true
              · simp only [hg2, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
              · simp only [hg2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at h
                cases hp : evalPoolOnlineS3 _ bun.uNum bun.uDen mA tolOrd tolCut with
                | none => rw [hp] at h; cases h
                | some pr =>
                  rcases pr with ⟨_, _, m1⟩; rw [hp] at h; dsimp only at h
                  have hm1 := (evalPoolOnlineS3_sound hK2 hHdrP.1 hHdrP.2.1 (by rwa [hHdrP.1, hHdrP.2.1]) hp).1
                  rw [hHdrP.1, hHdrP.2.1] at hm1
                  cases hwi : (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).wordIn with
                  | some _ =>
                    simp only [hwi] at h
                    by_cases he : (sk'.cSS == 1) = true
                    · simp only [he, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
                    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                  | none =>
                    simp only [hwi] at h
                    by_cases hcp : NativeKernel.VoronoiK3.checkExclCaps (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).exclWords ob'.k5ExclWords = true
                    · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases he : (!(sk'.cSS == 1)) = true
                      · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                      · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                    · simp only [hcp, Bool.not_false, ↓reduceIte] at h; cases h
        have hSidEx : ∀ (x' : NativeKernel.VoronoiK3.LeafObligation)
            (res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)) (L : List Nat) (mA mB : K2Memo),
            NKK2MemoSound 218039432 1000000000 mA →
            forIn (m := Option) L mA (fun sid' m => do
              let sk' ← skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                Int.ofNat ptb.dom.cSS, Int.ofNat sid']
              let (ok, m') ← checkOneLeafSidS3 bun ptb.dom sk' sid' x' res' m tolOrd tolCut
              if !ok then none else pure (ForInStep.yield m')) = some mB →
            NKK2MemoSound 218039432 1000000000 mB ∧
            (∀ sd ∈ L, ∀ sk', skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
              Int.ofNat ptb.dom.cSS, Int.ofNat sd] = some sk' →
              ∃ mIn mOut, NKK2MemoSound 218039432 1000000000 mIn ∧
                checkOneLeafSidS3 bun ptb.dom sk' sd x' res' mIn tolOrd tolCut = some (true, mOut)) := by
          intro x' res' L; induction L with
          | nil => intro mA mB hmA hF; simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hF; subst hF; exact ⟨hmA, fun _ h => by cases h⟩
          | cons sd _ ihS =>
            intro mA mB hmA hF; simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hsk' : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d, Int.ofNat ptb.dom.cSS, Int.ofNat sd] with
            | none => rw [hsk'] at hF; cases hF
            | some sk' =>
              rw [hsk'] at hF; dsimp only at hF
              cases hc : checkOneLeafSidS3 bun ptb.dom sk' sd x' res' mA tolOrd tolCut with
              | none => rw [hc] at hF; cases hF
              | some okm =>
                rcases okm with ⟨ok, mOut⟩; rw [hc] at hF; cases ok
                · simp at hF
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF
                  have hRec := ihS mOut mB (hMemoOne hmA hc) hF
                  exact ⟨hRec.1, fun s2 hmem sk2 hsk2 => by
                    rcases List.mem_cons.mp hmem with rfl | hr
                    · rw [hsk'] at hsk2; cases hsk2; exact ⟨mA, mOut, hmA, hc⟩
                    · exact hRec.2 s2 hr sk2 hsk2⟩
        have hRes := hForEach obs (memo0, 0) finPair _ (fun x s fs hm hs => by
          by_cases hx : x = ob
          · subst hx
            simp only [hkind, hLf] at hs
            by_cases hEmpty : (lf.refs.isEmpty || 3 < lf.refs.size) = true
            · simp only [hEmpty, ↓reduceIte] at hs; cases hs
            · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
              have hRefNE : lf.refs.toList ≠ [] := fun hn => by
                have hsz : lf.refs.size = 0 := by simpa [Array.length_toList] using congrArg List.length hn
                simp [Array.isEmpty, hsz] at hEmpty
              cases hR : forIn (m := Option) lf.refs [] _ with
              | none => rw [hR] at hs; cases hs
              | some resolved =>
                rw [hR] at hs; dsimp only at hs
                rw [← Array.forIn_toList] at hR
                obtain ⟨hDenR, hNEf⟩ := resolveRef_inv bun btUniv (fun tb => tb.den = bun.den)
                  lf.refs.toList [] resolved (by simp) (fun _ _ _ _ _ _ _ => rfl) hR
                have hResNE := hNEf (Or.inr hRefNE)
                have hAllM : ∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 0 := by
                  cases hRL : lf.refs.toList with
                  | nil => exact absurd hRL hRefNE
                  | cons hd _ =>
                    have hM := (resolveRef_inv bun btUniv (fun tb => tb.modeId = (bun.baseTables.getD hd.bid default).modeId)
                      lf.refs.toList [] resolved (by simp)
                      (fun rf hrf _ _ _ _ _ => hAllModes rf hd hrf (hRL ▸ List.mem_cons_self)) hR).1
                    intro r hr; rw [hM r hr]
                    cases hResC : resolved with
                    | nil => exact absurd hResC hResNE
                    | cons r0 _ => simpa using (hM r0 (hResC ▸ List.mem_cons_self)).symm
                cases hSid : forIn (m := Option) x.sids s.1 _ with
                | none => rw [hSid] at hs; cases hs
                | some mNext =>
                  rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                  obtain ⟨hmN, hHit⟩ := hSidEx x resolved x.sids s.1 mNext hm hSid
                  exact ⟨(mNext, s.2 + 1), rfl, hmN, fun _ => let ⟨mi, mo, hmi, hco⟩ := hHit sid hsid sk hSkFind; ⟨resolved, mi, mo, hResNE, hDenR, hAllM, hmi, hco⟩⟩
          · cases hk : x.kind with
            | empty | cand | k5 =>
              simp only [hk, Option.pure_def, Option.some.injEq] at hs; subst hs
              exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
            | active lid' =>
              simp only [hk] at hs
              cases hlf' : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                  m.insert #[Int.ofNat lf'.leafId] lf')
                  (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid'] with
              | none =>
                simp only [hlf', Option.pure_def, Option.some.injEq] at hs; subst hs
                exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
              | some lf' =>
                simp only [hlf'] at hs
                by_cases hEmpty : (lf'.refs.isEmpty || 3 < lf'.refs.size) = true
                · simp only [hEmpty, ↓reduceIte] at hs; cases hs
                · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
                  cases hR : forIn (m := Option) lf'.refs [] _ with
                  | none => rw [hR] at hs; cases hs
                  | some res' =>
                    rw [hR] at hs; dsimp only at hs
                    cases hSid : forIn (m := Option) x.sids s.1 _ with
                    | none => rw [hSid] at hs; cases hs
                    | some mNext =>
                      rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                      exact ⟨(mNext, s.2 + 1), rfl, (hSidEx x res' x.sids s.1 mNext hm hSid).1, fun heq => absurd heq hx⟩) hm0 hObsLoop hob
        obtain ⟨resolved, mIn, mOut, hResNE, hDenR, hAllM, hmIn, hOneChk⟩ := hRes
        have hOut := checkOneLeafSidS3_bound_sound hK2 hHdrP.1 hHdrP.2.1 hHdrP.2.2 hNotAll hGMaxB
          hNotEar hResNE hDenR hAllM (by rwa [hHdrP.1, hHdrP.2.1]) hOneChk hKPos hH hEar hExclLen hwin
        exact schema3BoundOutcome_engine0_excluded_of_align D hT ha0 hK3 hSkK hGMaxB hWLenD hWSumPos hWLe hBHPos
          hOut.2 mirror hAlign

/-- Clean wrapper around `PartitionTree.NonPeelExclusion.schema3SidOutcome_excluded`,
automatically discharging `0 < bun.den` from `PartitionTree.IsoReductions.dpPart_all64_meta_ok`. -/
theorem schema3SidOutcome_excluded_of_real
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hOk : DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.checkDPShardMeta dpPayloads pairs = true)
    {li pi : Nat} (hMem : (li, pi) ∈ pairs)
    {dp : Array Int} (hDp : dpPayloads[li]?.bind (fun p : Payload => p.decode) = some dp)
    {bun : DPBundleS3} (hBun : decodeDPBundleS3 dp = some bun)
    {dom : NativeKernel.VoronoiK3.DomainSpec} (hKPos : 0 < dom.K)
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (outcome : Schema3SidOutcome bun dom sk sid word resolved)
    (hWordInReal :
      ∀ (faceB bndB : Array Int) (pool : K2PoolS3)
        (_ : faceB.size = pool.fList.size) (_ : bndB.size = pool.bList.size)
        (_ : ∀ (i : Nat) (hi : i < pool.fList.size),
          K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi)))
            (faceB.getD i 0))
        (_ : ∀ (j : Nat) (hj : j < pool.bList.size),
          K2BoundaryCert (ofNKBoundarySpec
            (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
            (bndB.getD j 0))
        (tb : BndTableS3) (isZMode : Bool) (pl' : K2PoolS3),
        let res := buildDPGraphS3 sk dom.gMax isZMode
          { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl' }
        ∃ (faceVal bndVal : Nat → ℝ) (path : Nat → Nat × Nat)
          (tTm nTm : Nat → TermSpecS3),
          K3OracleValid faceB bndB faceVal bndVal ∧
          path 0 ∈ res.2.1 ∧
          (∀ t < dom.K, (path t).1 = word.getD t 0) ∧
          (∀ t < dom.K, path ((t + 1) % dom.K) ∈ nextStatesS3 isZMode tb.modeId dom.gMax (path t)) ∧
          (∀ t < dom.K, (res.2.2.2.1.getD t (K2Map.empty 4)).find?
            #[Int.ofNat (path t).1, Int.ofNat (path t).2,
              Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2] =
            some (tTm t)) ∧
          (∀ t < dom.K, (res.2.2.1.getD t #[]).getD (word.getD t 0) none = some (nTm t)) ∧
          word.length = dom.K ∧
          (∀ tm ∈ res.1 :: (List.range dom.K).map nTm ++ (List.range dom.K).map tTm,
            ∀ idx ∈ tm.1.toList, idx < faceB.size) ∧
          (∀ tm ∈ res.1 :: (List.range dom.K).map nTm ++ (List.range dom.K).map tTm,
            ∀ idx ∈ tm.2.1.toList, idx < bndB.size) ∧
          0 ≤ evalTableTermReal bun.den faceVal bndVal ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
            ((List.range dom.K).map fun t =>
              evalTableTermReal bun.den faceVal bndVal ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
              evalTableTermReal bun.den faceVal bndVal ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum)
    (hDPReal :
      ∀ (faceB bndB : Array Int) (pool : K2PoolS3)
        (_ : faceB.size = pool.fList.size) (_ : bndB.size = pool.bList.size)
        (_ : ∀ (i : Nat) (hi : i < pool.fList.size),
          K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi)))
            (faceB.getD i 0))
        (_ : ∀ (j : Nat) (hj : j < pool.bList.size),
          K2BoundaryCert (ofNKBoundarySpec
            (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
            (bndB.getD j 0))
        (dpCert : NativeKernel.VoronoiK3.FixedSkeletonDPCert)
        (_ : dpCert.den = bun.den) (_ : dpCert.K = dom.K)
        (_ : dpCert.faceBounds = faceB) (_ : dpCert.bndBounds = bndB)
        (isEar : Bool) (fu : Nat),
        WordMatchesDPFilter (trFixedSkeletonDPCert dpCert).filter
          (if isEar then rotateWordLeft fu word else word) none →
        Nonempty (FixedSkeletonDPRealization (trFixedSkeletonDPCert dpCert))) :
    False :=
  DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.dpPart_schema3_excluded_of_real hOk hMem hDp hBun hKPos
    outcome hWordInReal hDPReal

end

end DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
