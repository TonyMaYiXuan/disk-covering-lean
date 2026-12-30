module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
public import DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
public import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
import Mathlib.Tactic

@[expose] public section

/-!
Soundness bridge for `DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves`
(all `1,039` active `LEAF_MODE_DP` leaves across `64` schema-3 `PartitionTree`
bundles) and `PhysPart00` (all `7` active `LEAF_MODE_PHYS` leaves), connecting
directly to the `hActive` obligation of
`DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.partitionTree_cell_final_closed`.

Runtime Bool guard discharge (zero manual `hNoWordInOnEar` / `hModeOk` hypotheses):
1. `checkOneLeafSidS3` guards `cs.wordIn = some _` with `if isEar then return (false, memo)`,
   discharging `hNotEar: sk.cSS ≠ 1` directly inside `Schema3SidOutcome.ofWordIn`.
2. `checkOneLeafSidS3` guards `isEar && modeId0 == 6 && dom.regime != .bh` and
   `!isEar && dom.regime == .all && modeId0 != 4` with `return (false, memo)`,
   eliminating the `hModeOk` side-hypothesis from all exported bridge theorems.
3. Reuses `Bridges.NativeAuxGlobal.nk_validatePartitionTree_eq` +
   `Bridges.AuxNative.validatePartitionTreeFast_eq` (and `Bridges.NativeCyclicDP.{trTableTermSpec,
   trDPTransEdge}`).
   Note: `Bridges.NativeCyclicDP.nk_checkFixedSkeletonDPBucketed_eq` currently mentions
   `private def trFixedSkeletonDPCert` inside `Bridges.NativeCyclicDP`, so this module
   keeps a public `trFixedSkeletonDPCert` and self-contained
   `nk_checkFixedSkeletonDPBucketed_sound`.
4. `CyclicDP.TreeWiring.PTFinalActiveWitness` currently has `.ofCyclicDPShard` and
   `.ofPhysLeafOnlineSum`; DP active leaves prove `False` directly
   (`schema3DP_active_leaf_excluded`) and discharge `Nonempty (PTFinalActiveWitness ...)`
   via `False.elim` (`schema3DP_hActive_of_bundle`).
5. For `PhysPart00` (`7` `LEAF_MODE_PHYS` leaves), `payloads[4]` (`l0`) uses
   `tol = 184467440737095` and the other 6 use `tol = 1000000000000000`.
   Includes lightweight non-unfolding extraction helpers for `PhysPart00` and
   `GlobalOracleShared`.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (attachedLeafCount oooBoundaryEdges singleEarCount quadCapCount)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (AtScaleU30)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2FaceCert K2BoundaryCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DomainSpec SkelMeta LeafObligation LeafKind WordPred DPFilterSpec
   DPTransEdge TableTermSpec FixedSkeletonDPCert PhysLeafCert
   K3OracleValid evalTableTermReal evalWordPred validatePartitionTree
   wordInObligation wordInObligation_props tightenPosBounds tightenPosBounds_sound
   regimeMinG checkFixedSkeletonDP FixedSkeletonDPRealization
   fixed_skeleton_dp_excluded)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload
   decodePhysLeafBundleFromPayload)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (atScaleU30_bndSpecOfIntKey)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound ofNKFaceSpec ofNKBoundarySpec trTableTermSpec trDPTransEdge)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (ofNKRegimeKind ofNKWordPred ofNKDomainSpec ofNKLeafKind ofNKLeafObligation
   ofNKPartitionTree ofNKPartitionTreeBundle nk_decodePartitionTreeBundle_eq)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec (WordMatchesDPFilter k301PosAllowed)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalShellWord canonicalK1Faces canonicalDihedralWord canonicalDihedralHShell)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkPhysLeafWordComplete checkPhysLeafWordComplete_sound domainPoint_mem_props
   checkNativePTreePayload checkNativePhysLeafPayload
   checkNativeHermitianPayload checkNativeSchurPayload)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox skelCatalogMatch_of_findPTree
   findPTreeSkelCatalogMatch GlobalOracleK5ShardWitness)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (PTFinalActiveWitness checkPhysLeafOnlineSumPayload
   physLeaf_onlineSum_payload_excluded_of_cover partitionTree_cell_final_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (rotateWordLeft rotateWordLeft_length rotateWordLeft_getD rotateWordLeft_sum
   rotateWordLeft_mem_iff)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox gReqByB extractDomainPoint)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves

/-! ## Section 1: Generic Helpers, `NKK2Map` / `NKK2Memo` Soundness & `evalPoolOnlineS3` -/

private theorem nk_allIdxAux_eq (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux n i f := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    rw [NativeKernel.IntStream.allIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux]
    simp [hge]
  | succ k ih =>
    have hlt : i < n := by omega
    rw [NativeKernel.IntStream.allIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux]
    simp only [hlt, ↓reduceIte]
    cases f i
    · rfl
    · exact ih (i + 1) (by omega)

private theorem nk_allIdx_eq (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdx n f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdx n f :=
  nk_allIdxAux_eq n 0 f

private theorem nk_anyIdxAux_eq_list_any (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdxAux n i f = (List.range' i (n - i)).any f := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    rw [NativeKernel.IntStream.anyIdxAux]
    simp [hge]
  | succ k ih =>
    have hlt : i < n := by omega
    rw [NativeKernel.IntStream.anyIdxAux]
    simp only [hlt, ↓reduceIte, List.range'_succ, List.any_cons]
    cases f i
    · simp only [Bool.false_or]
      exact ih (i + 1) (by omega)
    · simp

private theorem nk_anyIdx_eq_list_any (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdx n f = (List.range n).any f := by
  rw [NativeKernel.IntStream.anyIdx, nk_anyIdxAux_eq_list_any, Nat.sub_zero, List.range_eq_range']

private theorem nk_allArrayAux_eq {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    NativeKernel.IntStream.allArrayAux a i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux a i f := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬(i < a.size) := by omega
    rw [NativeKernel.IntStream.allArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux]
    simp [hge]
  | succ k ih =>
    have hlt : i < a.size := by omega
    rw [NativeKernel.IntStream.allArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux]
    simp only [hlt, ↓reduceDIte]
    cases f a[i]
    · rfl
    · exact ih (i + 1) (by omega)

private theorem nk_allArray_eq {α : Type} (a : Array α) (f : α → Bool) :
    NativeKernel.IntStream.allArray a f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray a f :=
  nk_allArrayAux_eq a 0 f

private theorem nk_sumBoundIdxsAux_eq (bounds : Array Int) (idxs : Array Nat)
    (pos : Nat) (acc : Int) :
    NativeKernel.IntStream.sumBoundIdxsAux bounds idxs pos acc =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux bounds idxs pos acc := by
  induction hn : idxs.size - pos generalizing pos acc with
  | zero =>
    have hge : ¬(pos < idxs.size) := by omega
    rw [NativeKernel.IntStream.sumBoundIdxsAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]
    simp [hge]
  | succ k ih =>
    have hlt : pos < idxs.size := by omega
    rw [NativeKernel.IntStream.sumBoundIdxsAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · rfl
    · exact ih (pos + 1) _ (by omega)

private theorem nk_sumBoundIdxsArr_eq (bounds : Array Int) (idxs : Array Nat) :
    NativeKernel.IntStream.sumBoundIdxsArr bounds idxs =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bounds idxs :=
  nk_sumBoundIdxsAux_eq bounds idxs 0 0

private theorem nk_fdivS_eq (a : Int) :
    NativeKernel.VoronoiK2.fdivS a = DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos a S := by
  unfold NativeKernel.VoronoiK2.fdivS DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos S
  have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hshift : ∀ n : Nat, n >>> 64 = n / 18446744073709551616 := by
    intro n; rw [Nat.shiftRight_eq_div_pow, hpow]
  cases a with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hshift]
    exact (Int.natCast_ediv n 18446744073709551616).symm
  | negSucc n =>
    have hneg : ¬((0 : Int) ≤ Int.negSucc n) := by omega
    simp only [hneg, ↓reduceIte, hshift]
    have hto : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [hto, Nat.add_sub_cancel]
    have hmul : (18446744073709551616 : Int) * (Int.negSucc n / (18446744073709551616 : Int)) +
        Int.negSucc n % (18446744073709551616 : Int) = Int.negSucc n :=
      Int.mul_ediv_add_emod (Int.negSucc n) 18446744073709551616
    have hrem0 : (0 : Int) ≤ Int.negSucc n % (18446744073709551616 : Int) :=
      Int.emod_nonneg _ (by decide)
    have hrem1 : Int.negSucc n % (18446744073709551616 : Int) < 18446744073709551616 :=
      Int.emod_lt_of_pos _ (by decide)
    have hnat : (n : Int) = 18446744073709551616 * ↑(n / 18446744073709551616) +
        ↑(n % 18446744073709551616) := by
      exact_mod_cast (Nat.div_add_mod n 18446744073709551616).symm
    have hnrem : n % 18446744073709551616 < 18446744073709551616 :=
      Nat.mod_lt n (by decide)
    have hns : Int.negSucc n = -(n : Int) - 1 := by omega
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
    omega

private theorem nk_cdivS_eq (a : Int) :
    NativeKernel.VoronoiK2.cdivS a = DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos a S := by
  unfold NativeKernel.VoronoiK2.cdivS DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos
  rw [nk_fdivS_eq]; rfl

private theorem fdivPos_le_cdivPos (a d : Int) (hd : 0 < d) :
    a / d ≤ -((-a) / d) := by
  have h1 := Int.mul_ediv_add_emod a d
  have h2 := Int.mul_ediv_add_emod (-a) d
  have h3 := Int.emod_nonneg a (by omega : d ≠ 0)
  have h4 := Int.emod_nonneg (-a) (by omega : d ≠ 0)
  have h5 := Int.emod_lt_of_pos a hd
  have h6 := Int.emod_lt_of_pos (-a) hd
  nlinarith

private theorem nk_upperPiRat_eq (num den : Int) :
    NativeKernel.VoronoiK2.upperPiRat num den = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat num den := by
  unfold NativeKernel.VoronoiK2.upperPiRat DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat
  unfold NativeKernel.VoronoiK2.FixedIv.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.mul
  have hofLo :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).lo =
        (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac num den).lo := by
    unfold NativeKernel.VoronoiK2.FixedIv.ofFrac DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac
    split_ifs <;> rfl
  have hofHi :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).hi =
        (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac num den).hi := by
    unfold NativeKernel.VoronoiK2.FixedIv.ofFrac DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac
    split_ifs <;> rfl
  have hofOrd :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).lo ≤
        (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).hi := by
    unfold NativeKernel.VoronoiK2.FixedIv.ofFrac NativeKernel.VoronoiK2.fdivPos
      NativeKernel.VoronoiK2.cdivPos NativeKernel.VoronoiK2.FixedIv.zero
    split_ifs with h1 h2
    · exact fdivPos_le_cdivPos _ _ h1
    · exact fdivPos_le_cdivPos _ _ (by omega)
    · exact le_rfl
  set a := NativeKernel.VoronoiK2.FixedIv.ofFrac num den
  set b := NativeKernel.VoronoiK2.FixedIv.pi
  have hbLo : (0 : Int) ≤ b.lo := by decide
  have hbHi : (0 : Int) ≤ b.hi := by decide
  have hbOrd : b.lo ≤ b.hi := by decide
  have hpiLo : b.lo = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi.lo := rfl
  have hpiHi : b.hi = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi.hi := rfl
  rw [← hofLo, ← hofHi, ← hpiLo, ← hpiHi]
  by_cases h1 : 0 ≤ a.lo
  · simp only [h1, ↓reduceIte, hbHi, nk_cdivS_eq]
    congr 1
    have h12 : a.lo * b.lo ≤ a.hi * b.hi := by nlinarith
    have h13 : a.lo * b.hi ≤ a.hi * b.hi := by nlinarith
    have h14 : a.hi * b.lo ≤ a.hi * b.hi := by nlinarith
    omega
  · by_cases h2 : a.hi ≤ 0
    · simp only [h1, h2, ↓reduceIte, hbLo, nk_cdivS_eq]
      congr 1
      have h21 : a.lo * b.lo ≤ a.hi * b.lo := by nlinarith
      have h22 : a.lo * b.hi ≤ a.hi * b.lo := by nlinarith
      have h23 : a.hi * b.hi ≤ a.hi * b.lo := by nlinarith
      omega
    · simp only [h1, h2, ↓reduceIte, hbLo, nk_cdivS_eq]
      congr 1
      have h31 : a.lo * b.lo ≤ a.hi * b.hi := by nlinarith
      have h32 : a.lo * b.hi ≤ a.hi * b.hi := by nlinarith
      have h33 : a.hi * b.lo ≤ a.hi * b.hi := by nlinarith
      omega

private theorem array_map_getD {α β : Type} (f : α → β) (a : Array α) (i : Nat) (d : α) :
    (a.map f).getD i (f d) = f (a.getD i d) := by
  by_cases hi : i < a.size
  · have hi' : i < (a.map f).size := by simpa using hi
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.array_getD_eq_getElem (a.map f) hi',
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.array_getD_eq_getElem a hi, Array.getElem_map]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem array_map_set! {α β : Type} (f : α → β) (a : Array α) (i : Nat) (x : α) :
    (a.set! i x).map f = (a.map f).set! i (f x) := by
  by_cases hi : i < a.size
  · have hi' : i < (a.map f).size := by simpa using hi
    apply Array.ext
    · simp [Array.set!, Array.setIfInBounds, hi]
    · intro j hj1 hj2
      simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte, Array.getElem_map]
      by_cases hji : i = j
      · subst hji; simp
      · simp [Array.getElem_set, hji]
  · simp [Array.set!, Array.setIfInBounds, hi]

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, h hd List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_toArray_map {α β : Type} (f : α → β) (L : List α) :
    (L.map f).toArray = L.toArray.map f := by
  apply Array.ext <;> simp

private theorem option_map_ite_bool {α β : Type} (f : α → β) (c : Bool) (a b : Option α) :
    (if c then a else b).map f = if c then a.map f else b.map f := by
  cases c <;> rfl

/-- Generic extractor returning per-element witness from a yield-only `forIn` loop on `List`. -/
private theorem list_forIn_option_each {α σ : Type} (I : σ → Prop) (R : α → Prop)
    (step : α → σ → Option (ForInStep σ))
    (hstep : ∀ x s fs, I s → step x s = some fs →
      ∃ s', fs = ForInStep.yield s' ∧ I s' ∧ R x) :
    ∀ (L : List α) (s0 s1 : σ), I s0 →
      forIn L s0 step = some s1 →
      I s1 ∧ ∀ x ∈ L, R x := by
  intro L; induction L with
  | nil =>
    intro s0 s1 hi h
    change some s0 = some s1 at h
    exact ⟨(Option.some.inj h) ▸ hi, fun _ hx => by cases hx⟩
  | cons a rest ih =>
    intro s0 s1 hi h
    rw [List.forIn_cons] at h
    cases hs : step a s0 with
    | none => rw [hs] at h; cases h
    | some fs =>
      obtain ⟨s', rfl, hi', hRa⟩ := hstep a s0 fs hi hs
      rw [hs] at h
      obtain ⟨hi1, hRrest⟩ := ih s' s1 hi' h
      exact ⟨hi1, fun x hx => (List.mem_cons.mp hx).elim (· ▸ hRa) (hRrest x)⟩

/-- Generic extractor returning per-element witness (with input state) from a yield-only `forIn` loop on `List`. -/
private theorem list_forIn_option_each_state {α σ : Type} (I : σ → Prop)
    (R : α → σ → σ → Prop)
    (step : α → σ → Option (ForInStep σ))
    (hstep : ∀ x s fs, I s → step x s = some fs →
      ∃ s', fs = ForInStep.yield s' ∧ I s' ∧ R x s s') :
    ∀ (L : List α) (s0 s1 : σ), I s0 →
      forIn L s0 step = some s1 →
      I s1 ∧ ∀ x ∈ L, ∃ sIn sOut, I sIn ∧ I sOut ∧ R x sIn sOut := by
  intro L; induction L with
  | nil =>
    intro s0 s1 hi h
    change some s0 = some s1 at h
    exact ⟨(Option.some.inj h) ▸ hi, fun _ hx => by cases hx⟩
  | cons a rest ih =>
    intro s0 s1 hi h
    rw [List.forIn_cons] at h
    cases hs : step a s0 with
    | none => rw [hs] at h; cases h
    | some fs =>
      obtain ⟨s', rfl, hi', hRa⟩ := hstep a s0 fs hi hs
      rw [hs] at h
      obtain ⟨hi1, hRrest⟩ := ih s' s1 hi' h
      exact ⟨hi1, fun x hx =>
        (List.mem_cons.mp hx).elim (fun hx => ⟨s0, s', hi, hi', hx ▸ hRa⟩) (hRrest x)⟩

/-- Bucket-level soundness invariant for `NativeKernel.VoronoiK2.K2Map`. -/
def NKK2MapEntrySound {α β : Type} (P : α → β → Prop)
    (bkts : Array (Option (α × β))) : Prop :=
  ∀ (i : Nat) (k : α) (v : β), bkts.getD i none = some (k, v) → P k v

theorem nkK2Map_empty_entrySound {α β : Type} (P : α → β → Prop) (cap : Nat) :
    NKK2MapEntrySound P (NativeKernel.VoronoiK2.K2Map.empty cap).buckets := by
  intro i k v h
  unfold NativeKernel.VoronoiK2.K2Map.empty at h
  dsimp only at h
  by_cases hi : i < (if cap < 16 then 16 else cap) <;> simp [Array.getD, hi] at h

theorem nkK2Map_findAux_sound {α β : Type} [NativeKernel.VoronoiK2.K2Key α]
    {P : α → β → Prop}
    (hbeq : ∀ a b : α, NativeKernel.VoronoiK2.K2Key.beqK a b = true → a = b)
    {bkts : Array (Option (α × β))} (hS : NKK2MapEntrySound P bkts)
    {k : α} {v : β} :
    ∀ (rem idx : Nat),
      NativeKernel.VoronoiK2.K2Map.findAux bkts k rem idx = some v → P k v := by
  intro rem; induction rem with
  | zero => intro _ h; cases h
  | succ rem ih =>
    intro idx h
    unfold NativeKernel.VoronoiK2.K2Map.findAux at h
    cases hg : bkts.getD idx none with
    | none => rw [hg] at h; cases h
    | some kv =>
      rcases kv with ⟨k', v'⟩
      rw [hg] at h; dsimp only at h
      by_cases hb : NativeKernel.VoronoiK2.K2Key.beqK k' k = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h; have hkk := hbeq k' k hb; subst hkk
        exact hS idx k' v' hg
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        exact ih _ h

theorem nkK2Map_find?_sound {α β : Type} [NativeKernel.VoronoiK2.K2Key α]
    {P : α → β → Prop}
    (hbeq : ∀ a b : α, NativeKernel.VoronoiK2.K2Key.beqK a b = true → a = b)
    {m : NativeKernel.VoronoiK2.K2Map α β} (hS : NKK2MapEntrySound P m.buckets)
    {k : α} {v : β} (hf : m.find? k = some v) : P k v := by
  unfold NativeKernel.VoronoiK2.K2Map.find? at hf
  by_cases h0 : (m.buckets.size == 0) = true
  · simp only [h0, ↓reduceIte] at hf; cases hf
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hf
    exact nkK2Map_findAux_sound hbeq hS m.buckets.size _ hf

private theorem set!_entrySound {α β : Type} {P : α → β → Prop}
    {bkts : Array (Option (α × β))} (hS : NKK2MapEntrySound P bkts)
    (idx : Nat) {k : α} {v : β} (hkv : P k v) :
    NKK2MapEntrySound P (bkts.set! idx (some (k, v))) := by
  intro i k' v' hi
  by_cases hlt : idx < bkts.size
  · by_cases heq : i = idx
    · subst heq
      have hget : (bkts.set! i (some (k, v))).getD i none = some (k, v) := by
        simp [Array.set!, Array.setIfInBounds, Array.getD, hlt]
      rw [hget] at hi; cases hi; exact hkv
    · have hget : (bkts.set! idx (some (k, v))).getD i none = bkts.getD i none := by
        by_cases hiLt : i < bkts.size <;>
          simp [Array.set!, Array.setIfInBounds, Array.getD, hlt, hiLt, Ne.symm heq]
      rw [hget] at hi; exact hS i k' v' hi
  · have hno : bkts.set! idx (some (k, v)) = bkts := by
      simp [Array.set!, Array.setIfInBounds, hlt]
    rw [hno] at hi; exact hS i k' v' hi

theorem nkK2Map_putRawAux_entrySound {α β : Type} [NativeKernel.VoronoiK2.K2Key α]
    {P : α → β → Prop} {bkts : Array (Option (α × β))} (hS : NKK2MapEntrySound P bkts)
    {k : α} {v : β} (hkv : P k v) :
    ∀ (rem idx : Nat),
      NKK2MapEntrySound P (NativeKernel.VoronoiK2.K2Map.putRawAux bkts k v rem idx).1 := by
  intro rem; induction rem with
  | zero => intro _; exact hS
  | succ rem ih =>
    intro idx; unfold NativeKernel.VoronoiK2.K2Map.putRawAux
    cases hg : bkts.getD idx none with
    | none => exact set!_entrySound hS idx hkv
    | some _ =>
      dsimp only
      split_ifs
      · exact set!_entrySound hS idx hkv
      · exact ih _
      · exact ih _

theorem nkK2Map_rehash_entrySound {α β : Type} [NativeKernel.VoronoiK2.K2Key α]
    {P : α → β → Prop} {m : NativeKernel.VoronoiK2.K2Map α β}
    (hS : NKK2MapEntrySound P m.buckets) (newCap : Nat) :
    NKK2MapEntrySound P (m.rehash newCap).buckets := by
  unfold NativeKernel.VoronoiK2.K2Map.rehash; dsimp only; rw [← Array.foldl_toList]
  have hMem : ∀ ent ∈ m.buckets.toList, ∀ k v, ent = some (k, v) → P k v := by
    intro ent hent k v heq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hent
    have hiA : i < m.buckets.size := by simpa using hi
    have hget : m.buckets.getD i none = some (k, v) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiA, Option.getD_some]
      simpa only [Array.getElem_toList] using heq
    exact hS i k v hget
  suffices hL : ∀ (L : List (Option (α × β))) (acc : Array (Option (α × β))) (cnt : Nat),
      NKK2MapEntrySound P acc → (∀ ent ∈ L, ∀ k v, ent = some (k, v) → P k v) →
      NKK2MapEntrySound P (L.foldl (fun (a, c) ent =>
        match ent with
        | none => (a, c)
        | some (k, v) =>
          let idx := (NativeKernel.VoronoiK2.K2Key.hashK k % newCap.toUInt64).toNat
          let (a', added) := NativeKernel.VoronoiK2.K2Map.putRawAux a k v newCap idx
          (a', if added then c + 1 else c)) (acc, cnt)).1 by
    refine hL m.buckets.toList (Array.replicate newCap none) 0 ?_ hMem
    intro i _ _ h; by_cases hi : i < newCap <;> simp [Array.getD, hi] at h
  intro L; induction L with
  | nil => intro _ _ hacc _; exact hacc
  | cons hd tl ih =>
    intro acc cnt hacc hL'; simp only [List.foldl_cons]
    cases hd with
    | none => exact ih acc cnt hacc (fun e he => hL' e (List.mem_cons_of_mem _ he))
    | some kv =>
      rcases kv with ⟨k, v⟩
      exact ih _ _ (nkK2Map_putRawAux_entrySound hacc (hL' _ List.mem_cons_self k v rfl) _ _)
        (fun e he => hL' e (List.mem_cons_of_mem _ he))

theorem nkK2Map_insert_entrySound {α β : Type} [NativeKernel.VoronoiK2.K2Key α]
    {P : α → β → Prop} {m : NativeKernel.VoronoiK2.K2Map α β}
    (hS : NKK2MapEntrySound P m.buckets) {k : α} {v : β} (hkv : P k v) :
    NKK2MapEntrySound P (m.insert k v).buckets := by
  unfold NativeKernel.VoronoiK2.K2Map.insert; dsimp only
  have hm' : NKK2MapEntrySound P
      (if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m).buckets := by
    split_ifs <;> [exact nkK2Map_rehash_entrySound hS _; exact hS]
  exact nkK2Map_putRawAux_entrySound hm' hkv _ _

private theorem faceKey_beqK_eq (a b : NativeKernel.VoronoiK2.FaceKey)
    (h : NativeKernel.VoronoiK2.K2Key.beqK a b = true) : a = b := by
  cases a; cases b
  change (_ && _ && _ && _ && _ && _ && _ && _ && _ && _) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem bndKeyInt_beqK_eq (a b : NativeKernel.VoronoiK2.BndKeyInt)
    (h : NativeKernel.VoronoiK2.K2Key.beqK a b = true) : a = b := by
  cases a; cases b
  change (_ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem arrayInt_beqK_eq (a b : Array Int)
    (h : NativeKernel.VoronoiK2.K2Key.beqK a b = true) : a = b := by
  change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
    a.getD i 0 == b.getD i 0) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq, nk_allIdx_eq,
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdx_iff] at h
  apply Array.ext h.1
  intro i hi1 hi2
  have := h.2 i hi1
  simpa [Array.getD, hi1, hi2] using this

/-- Direct soundness invariant for `NativeKernel.VoronoiK2.K2Memo`. -/
structure NKK2MemoSound (uNum uDen : Int) (memo : NativeKernel.VoronoiK2.K2Memo) : Prop where
  faces_sound : NKK2MapEntrySound
    (fun fk v => K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey fk)) v)
    memo.faces.buckets
  bnds_sound : NKK2MapEntrySound
    (fun bk v => K2BoundaryCert
      (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen bk)) v)
    memo.bndsInt.buckets

theorem nkK2Memo_empty_sound (uNum uDen : Int) (fCap bCap : Nat) :
    NKK2MemoSound uNum uDen (NativeKernel.VoronoiK2.K2Memo.empty fCap bCap) where
  faces_sound := nkK2Map_empty_entrySound _ fCap
  bnds_sound := nkK2Map_empty_entrySound _ bCap

private theorem atScaleU30_ofNKBndSpec {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    (bk : NativeKernel.VoronoiK2.BndKeyInt) :
    AtScaleU30 (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen bk)) :=
  atScaleU30_bndSpecOfIntKey hNum hDen
    ⟨bk.den, bk.L, bk.pi, bk.pj, bk.lx, bk.le, bk.p1i, bk.p1j, bk.p2i, bk.p2j,
     bk.wi, bk.wj, bk.isCut⟩

theorem nk_getOrEvalFace_sound (hK2 : VoronoiK2OnlineUbSound) {uNum uDen : Int}
    {memo memo' : NativeKernel.VoronoiK2.K2Memo}
    {fk : NativeKernel.VoronoiK2.FaceKey} {tolRaw v : Int}
    (hm : NKK2MemoSound uNum uDen memo)
    (heval : memo.getOrEvalFace fk tolRaw = some (v, memo')) :
    K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey fk)) v ∧
    NKK2MemoSound uNum uDen memo' := by
  unfold NativeKernel.VoronoiK2.K2Memo.getOrEvalFace at heval; dsimp only at heval
  cases hf : memo.faces.find? fk with
  | some v0 =>
    rw [hf] at heval; simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨nkK2Map_find?_sound faceKey_beqK_eq hm.faces_sound hf, ⟨hm.faces_sound, hm.bnds_sound⟩⟩
  | none =>
    rw [hf] at heval
    cases ho : NativeKernel.VoronoiK2.evalFaceUpperOnline
        (NativeKernel.VoronoiK2.faceSpecOfKey fk) tolRaw with
    | none => rw [ho] at heval; cases heval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [ho] at heval; simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have hcert : K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey fk)) v0 :=
        ⟨Or.inl rfl, fun hdom => hK2.face_sound _ tolRaw v0 fb ho hdom⟩
      exact ⟨hcert, ⟨nkK2Map_insert_entrySound hm.faces_sound hcert, hm.bnds_sound⟩⟩

theorem nk_getOrEvalBndInt_sound (hK2 : VoronoiK2OnlineUbSound) {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    {memo memo' : NativeKernel.VoronoiK2.K2Memo}
    {bk : NativeKernel.VoronoiK2.BndKeyInt} {tolOrd tolCut v : Int}
    (hm : NKK2MemoSound uNum uDen memo)
    (heval : memo.getOrEvalBndInt uNum uDen bk tolOrd tolCut = some (v, memo')) :
    K2BoundaryCert (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen bk)) v ∧
    NKK2MemoSound uNum uDen memo' := by
  unfold NativeKernel.VoronoiK2.K2Memo.getOrEvalBndInt at heval; dsimp only at heval
  cases hf : memo.bndsInt.find? bk with
  | some v0 =>
    rw [hf] at heval; simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨nkK2Map_find?_sound bndKeyInt_beqK_eq hm.bnds_sound hf, ⟨hm.faces_sound, hm.bnds_sound⟩⟩
  | none =>
    rw [hf] at heval
    cases ho : NativeKernel.VoronoiK2.evalBoundaryUpperOnline
        (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen bk)
        (if bk.isCut || (!bk.isCut && (bk.wi != 0 || bk.wj != 0)) then tolCut else tolOrd) with
    | none => rw [ho] at heval; cases heval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [ho] at heval; simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have hU := atScaleU30_ofNKBndSpec hNum hDen bk
      have hcert : K2BoundaryCert
          (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen bk)) v0 :=
        ⟨hU, fun hdom => hK2.bnd_sound _ _ v0 fb hU ho hdom⟩
      exact ⟨hcert, ⟨hm.faces_sound, nkK2Map_insert_entrySound hm.bnds_sound hcert⟩⟩

private theorem list_foldlM_eval_sound {α : Type} {Q : α → Int → Prop}
    {step : NativeKernel.VoronoiK2.K2Memo → α → Option (Int × NativeKernel.VoronoiK2.K2Memo)}
    {uNum uDen : Int}
    (hstep : ∀ m x v m', NKK2MemoSound uNum uDen m → step m x = some (v, m') →
      Q x v ∧ NKK2MemoSound uNum uDen m') :
    ∀ (L : List α) (arr0 arr1 : Array Int) (m0 m1 : NativeKernel.VoronoiK2.K2Memo),
      NKK2MemoSound uNum uDen m0 →
      L.foldlM (fun (arr, m) x => do
        let (v, m') ← step m x
        some (arr.push v, m')) (arr0, m0) = some (arr1, m1) →
      NKK2MemoSound uNum uDen m1 ∧
      arr1.size = arr0.size + L.length ∧
      (∀ (i : Nat), i < arr0.size → arr1.getD i 0 = arr0.getD i 0) ∧
      (∀ (j : Nat) (hj : j < L.length), Q (L[j]'hj) (arr1.getD (arr0.size + j) 0)) := by
  intro L; induction L with
  | nil =>
    intro arr0 arr1 m0 m1 hm h
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hm, by simp, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | cons x rest ih =>
    intro arr0 arr1 m0 m1 hm h
    simp only [List.foldlM_cons, Bind.bind, Option.bind] at h
    cases hs : step m0 x with
    | none => rw [hs] at h; cases h
    | some vm =>
      rcases vm with ⟨v, m'⟩
      rw [hs] at h; dsimp only at h
      obtain ⟨hQx, hm'⟩ := hstep m0 x v m' hm hs
      obtain ⟨hm1, hsz, hpre, hrest⟩ := ih (arr0.push v) arr1 m' m1 hm' h
      have hpushSz : (arr0.push v).size = arr0.size + 1 := Array.size_push v
      refine ⟨hm1, by rw [hsz, hpushSz, List.length_cons]; omega, ?_, ?_⟩
      · intro i hi
        rw [hpre i (by rw [hpushSz]; omega)]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hpushSz]; omega),
            Option.getD_some, Array.getElem_push_lt hi,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      · intro j hj
        cases j with
        | zero =>
          have h0 := hpre arr0.size (by rw [hpushSz]; omega)
          have hget : (arr0.push v).getD arr0.size 0 = v := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hpushSz]; omega),
                Option.getD_some, Array.getElem_push_eq]
          rw [Nat.add_zero, h0, hget]; exact hQx
        | succ j' =>
          have hr := hrest j' (by simpa using hj)
          have hidx : arr0.size + (j' + 1) = (arr0.push v).size + j' := by rw [hpushSz]; omega
          rw [hidx]; exact hr

/-- Soundness of `evalPoolOnlineS3`: every returned integer face and boundary bound
is certified by `VoronoiK2OnlineUbSound`, and the updated `K2Memo` remains sound. -/
theorem evalPoolOnlineS3_sound (hK2 : VoronoiK2OnlineUbSound)
    {pool : K2PoolS3} {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    {memo0 memo1 : NativeKernel.VoronoiK2.K2Memo} {tolOrd tolCut : Int}
    {faceB bndB : Array Int}
    (hm0 : NKK2MemoSound uNum uDen memo0)
    (heval : evalPoolOnlineS3 pool uNum uDen memo0 tolOrd tolCut = some (faceB, bndB, memo1)) :
    NKK2MemoSound uNum uDen memo1 ∧
    faceB.size = pool.fList.size ∧
    bndB.size = pool.bList.size ∧
    (∀ (i : Nat) (hi : i < pool.fList.size),
      K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi)))
        (faceB.getD i 0)) ∧
    (∀ (j : Nat) (hj : j < pool.bList.size),
      K2BoundaryCert
        (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen (pool.bList[j]'hj)))
        (bndB.getD j 0)) := by
  let stepF : (Array Int × NativeKernel.VoronoiK2.K2Memo) → NativeKernel.VoronoiK2.FaceKey →
      Option (Array Int × NativeKernel.VoronoiK2.K2Memo) :=
    fun (arr, m) fk => do
      let (v, m') ← m.getOrEvalFace fk tolOrd
      some (arr.push v, m')
  let stepB : (Array Int × NativeKernel.VoronoiK2.K2Memo) → NativeKernel.VoronoiK2.BndKeyInt →
      Option (Array Int × NativeKernel.VoronoiK2.K2Memo) :=
    fun (arr, m) bk => do
      let (v, m') ← m.getOrEvalBndInt uNum uDen bk tolOrd tolCut
      some (arr.push v, m')
  have hev : (do
      let (fb0, m1) ← pool.fList.foldlM stepF (#[], memo0)
      let (bb0, m2) ← pool.bList.foldlM stepB (#[], m1)
      some (fb0, bb0, m2)) = some (faceB, bndB, memo1) := heval
  cases hf : pool.fList.foldlM stepF (#[], memo0) with
  | none => rw [hf] at hev; cases hev
  | some fm =>
    rcases fm with ⟨fb0, m1⟩
    rw [hf] at hev; dsimp only [Bind.bind, Option.bind] at hev
    cases hb : pool.bList.foldlM stepB (#[], m1) with
    | none => rw [hb] at hev; cases hev
    | some bm =>
      rcases bm with ⟨bb0, m2⟩
      rw [hb] at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      rw [← Array.foldlM_toList] at hf hb
      obtain ⟨hm1, hfSz, _, hfQ⟩ := list_foldlM_eval_sound
        (step := fun m fk => m.getOrEvalFace fk tolOrd)
        (fun _ _ _ _ hm hs => nk_getOrEvalFace_sound hK2 hm hs)
        pool.fList.toList #[] fb0 memo0 m1 hm0 (by simpa only [stepF] using hf)
      obtain ⟨hm2, hbSz, _, hbQ⟩ := list_foldlM_eval_sound
        (step := fun m bk => m.getOrEvalBndInt uNum uDen bk tolOrd tolCut)
        (fun _ _ _ _ hm hs => nk_getOrEvalBndInt_sound hK2 hNum hDen hm hs)
        pool.bList.toList #[] bb0 m1 m2 hm1 (by simpa only [stepB] using hb)
      refine ⟨hm2, by simpa using hfSz, by simpa using hbSz, ?_, ?_⟩
      · intro i hi
        have h := hfQ i (by simpa using hi)
        rw [Array.getElem_toList, Array.size_empty, Nat.zero_add] at h
        exact h
      · intro j hj
        have h := hbQ j (by simpa using hj)
        rw [Array.getElem_toList, Array.size_empty, Nat.zero_add] at h
        exact h

/-! ## Section 2: `NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed` Soundness -/

def trPsiMode : NativeKernel.VoronoiK3.PsiMode → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode
  | .off => .off
  | .cutEp => .cutEp

def trMotherPriceTable (m : NativeKernel.VoronoiK3.MotherPriceTable) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.MotherPriceTable :=
  ⟨m.L, m.p, m.lx, m.le, m.p1, m.p2, m.psi⟩

def trPriceTableDiff (d : NativeKernel.VoronoiK3.PriceTableDiff) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PriceTableDiff :=
  ⟨d.dL, d.dp, d.dlx, d.dle, d.dp1, d.dp2, d.dpsi⟩

def trPriceTable (t : NativeKernel.VoronoiK3.PriceTable) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PriceTable :=
  ⟨t.L, t.p, t.lx, t.le, t.p1, t.p2, t.psi⟩

def trSchema301Mode :
    NativeKernel.VoronoiK3.Schema301Mode → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.Schema301Mode
  | .oPort => .oPort
  | .pos => .pos

def trDPSchemaMode :
    NativeKernel.VoronoiK3.DPSchemaMode → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPSchemaMode
  | .schema301 m cSS c2 e1 pm no00 gb =>
    .schema301 (trSchema301Mode m) cSS c2 e1 (trPsiMode pm) no00 gb
  | .k3Engine0 rk d => .k3Engine0 (ofNKRegimeKind rk) d
  | .k3Engine3 rk d => .k3Engine3 (ofNKRegimeKind rk) d

def trDPFilterSpec (s : NativeKernel.VoronoiK3.DPFilterSpec) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPFilterSpec :=
  { K := s.K, B0 := s.B0, gLo := s.gLo, gHi := s.gHi, gMaxTip := s.gMaxTip,
    c2Flag := s.c2Flag, e1Flag := s.e1Flag, psiMode := trPsiMode s.psiMode,
    posLo := s.posLo, posHi := s.posHi, isOrd := s.isOrd,
    earFu := s.earFu, earFm := s.earFm,
    reqHasZero := s.reqHasZero, reqDegS5 := s.reqDegS5, reqNonportZ := s.reqNonportZ,
    reqMaxG2 := s.reqMaxG2, reqNoOrd00 := s.reqNoOrd00, reqNoOrd000 := s.reqNoOrd000,
    exclWords := s.exclWords }

def trDPState (s : NativeKernel.VoronoiK3.DPState) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPState :=
  { localState := s.localState, bSum := s.bSum, e1Used := s.e1Used, e1Prox := s.e1Prox,
    capUsed := s.capUsed, earCarryG := s.earCarryG, hasZero := s.hasZero,
    hasDegS5 := s.hasDegS5, hasNonportZ := s.hasNonportZ, hasGGe3 := s.hasGGe3,
    ordRun := s.ordRun, leadOrdRun := s.leadOrdRun, allOrdZero := s.allOrdZero,
    hasOrd00 := s.hasOrd00, hasOrd000 := s.hasOrd000, exclMask := s.exclMask }

private theorem trDPState_inj {a b : NativeKernel.VoronoiK3.DPState}
    (h : trDPState a = trDPState b) : a = b := by
  cases a; cases b
  simp only [trDPState, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPState.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem trDPState_beq (a b : NativeKernel.VoronoiK3.DPState) :
    (trDPState a == trDPState b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simp only [beq_iff_eq] at h ⊢; exact trDPState_inj h,
         fun h => by simp only [beq_iff_eq] at h ⊢; rw [h]⟩

/-- Translate a `NativeKernel.VoronoiK3.FixedSkeletonDPCert` to `FixedSkeletonDPCert`. -/
def trFixedSkeletonDPCert (c : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    FixedSkeletonDPCert :=
  { schemaMode := trDPSchemaMode c.schemaMode, nTarget := c.nTarget, BFull := c.BFull,
    K := c.K, d := c.d, den := c.den, kTables := c.kTables,
    filter := trDPFilterSpec c.filter, startStates := c.startStates,
    motherTables := c.motherTables.map trMotherPriceTable,
    tableDiffs := c.tableDiffs.map fun (mid, diff) => (mid, trPriceTableDiff diff),
    faceBounds := c.faceBounds, bndBounds := c.bndBounds,
    fixedTerms := c.fixedTerms.map trTableTermSpec,
    stepEdges := c.stepEdges.map (fun arr => arr.map trDPTransEdge) }

private theorem nk_applySparseDeltaAux_eq (seen : List Nat) (cur : Array Int)
    (deltas : List (Nat × Int)) :
    NativeKernel.VoronoiK3.applySparseDeltaAux seen cur deltas =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDeltaAux seen cur deltas := by
  induction deltas generalizing seen cur with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, _⟩
    unfold NativeKernel.VoronoiK3.applySparseDeltaAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDeltaAux
    dsimp only; split_ifs <;> [rfl; exact ih (idx :: seen) _]

private theorem nk_resolvePriceTable_eq (pm : NativeKernel.VoronoiK3.PsiMode)
    (m : NativeKernel.VoronoiK3.MotherPriceTable) (d : NativeKernel.VoronoiK3.PriceTableDiff) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.resolvePriceTable (trPsiMode pm) (trMotherPriceTable m) (trPriceTableDiff d) =
      (NativeKernel.VoronoiK3.resolvePriceTable pm m d).map trPriceTable := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.resolvePriceTable NativeKernel.VoronoiK3.resolvePriceTable
  have hps : NativeKernel.VoronoiK3.checkPsiModeShape pm m d =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPsiModeShape (trPsiMode pm) (trMotherPriceTable m) (trPriceTableDiff d) := by
    cases pm <;> rfl
  have hsp : ∀ b ds, NativeKernel.VoronoiK3.applySparseDelta b ds =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDelta b ds := nk_applySparseDeltaAux_eq []
  rw [← hps]
  by_cases h : NativeKernel.VoronoiK3.checkPsiModeShape pm m d = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      trMotherPriceTable, trPriceTableDiff, ← hsp]
    by_cases hsz : (m.lx.size != m.le.size || m.p1.size != m.p2.size) = true
    · simp only [hsz, ↓reduceIte]; rfl
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      cases NativeKernel.VoronoiK3.applySparseDelta m.p d.dp with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.lx d.dlx with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.le d.dle with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.p1 d.dp1 with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.p2 d.dp2 with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.psi d.dpsi with | none => rfl | some _ => rfl
  · simp only [h, Bool.not_false, ↓reduceIte, trMotherPriceTable]; split_ifs <;> rfl

private theorem nk_validateGBoundsAux_eq (K gLo gmc gmt : Nat) (earTips seen : List Nat)
    (gb : List (Nat × Nat × Nat)) :
    NativeKernel.VoronoiK3.validateGBoundsAux K gLo gmc gmt earTips seen gb =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validateGBoundsAux K gLo gmc gmt earTips seen gb := by
  induction gb generalizing seen with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨idx, _, _⟩
    unfold NativeKernel.VoronoiK3.validateGBoundsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validateGBoundsAux
    dsimp only; rw [ih (idx :: seen)]

private theorem nk_checkDPSchemaMode_eq (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    NativeKernel.VoronoiK3.checkDPSchemaMode cert =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode (trFixedSkeletonDPCert cert) := by
  unfold NativeKernel.VoronoiK3.checkDPSchemaMode DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode
  dsimp only [trFixedSkeletonDPCert, trDPFilterSpec]; simp only [Array.size_map]
  cases cert.schemaMode with
  | schema301 mode cSS c2 e1 pm no00 gb =>
    have hpm : (trPsiMode cert.filter.psiMode == trPsiMode pm) = (cert.filter.psiMode == pm) := by
      cases cert.filter.psiMode <;> cases pm <;> rfl
    have hpmOff : (trPsiMode pm == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.off) =
        (pm == NativeKernel.VoronoiK3.PsiMode.off) := by cases pm <;> rfl
    have hgb : NativeKernel.VoronoiK3.validateGBounds cert.K cert.filter.gLo cert.filter.gHi
        cert.filter.gMaxTip cert.filter.earFm gb =
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validateGBounds cert.K cert.filter.gLo cert.filter.gHi
        cert.filter.gMaxTip cert.filter.earFm gb :=
      nk_validateGBoundsAux_eq cert.K cert.filter.gLo cert.filter.gHi
        cert.filter.gMaxTip cert.filter.earFm [] gb
    cases mode <;> simp only [trDPSchemaMode, trSchema301Mode, hpm, hpmOff, hgb] <;> rfl
  | k3Engine0 rk d =>
    have hpmOff : (trPsiMode cert.filter.psiMode == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.off) =
        (cert.filter.psiMode == NativeKernel.VoronoiK3.PsiMode.off) := by
      cases cert.filter.psiMode <;> rfl
    cases rk <;> simp only [trDPSchemaMode, ofNKRegimeKind, hpmOff] <;> rfl
  | k3Engine3 rk d =>
    have hpmOff : (trPsiMode cert.filter.psiMode == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.off) =
        (cert.filter.psiMode == NativeKernel.VoronoiK3.PsiMode.off) := by
      cases cert.filter.psiMode <;> rfl
    cases rk <;> simp only [trDPSchemaMode, ofNKRegimeKind, hpmOff] <;> rfl

private theorem nk_checkMotherTableDiffs_eq (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    NativeKernel.VoronoiK3.checkMotherTableDiffs cert =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkMotherTableDiffsArr (trFixedSkeletonDPCert cert) := by
  unfold NativeKernel.VoronoiK3.checkMotherTableDiffs
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkMotherTableDiffsArr
  rw [nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all]
  dsimp only [trFixedSkeletonDPCert, trDPFilterSpec]
  rw [Array.toList_map, List.all_map]
  symm; apply list_all_congr; intro p _; rcases p with ⟨mid, diff⟩
  simp only [Function.comp_apply, Array.size_map]
  rw [show (⟨0, #[], #[], #[], #[], #[], #[]⟩ : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.MotherPriceTable) =
        trMotherPriceTable ⟨0, #[], #[], #[], #[], #[], #[]⟩ from rfl,
      array_map_getD trMotherPriceTable cert.motherTables mid
        ⟨0, #[], #[], #[], #[], #[], #[]⟩, nk_resolvePriceTable_eq]
  cases NativeKernel.VoronoiK3.resolvePriceTable cert.filter.psiMode
      (cert.motherTables.getD mid ⟨0, #[], #[], #[], #[], #[], #[]⟩) diff <;> rfl

private theorem nk_evalTableTerm_eq (den : Int) (faceBounds bndBounds : Array Int)
    (ts : NativeKernel.VoronoiK3.TableTermSpec) :
    NativeKernel.VoronoiK3.evalTableTerm den faceBounds bndBounds ts =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermArr den faceBounds bndBounds (trTableTermSpec ts) := by
  unfold NativeKernel.VoronoiK3.evalTableTerm DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermArr
  dsimp only [trTableTermSpec]; rw [nk_sumBoundIdxsArr_eq, nk_sumBoundIdxsArr_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr faceBounds ts.faceIdxs <;>
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bndBounds ts.bndIdxs <;>
  simp [nk_upperPiRat_eq]

private theorem nk_evalTableTermsVec_eq (den : Int) (kTables : Nat)
    (faceBounds bndBounds : Array Int) (terms : List NativeKernel.VoronoiK3.TableTermSpec) :
    NativeKernel.VoronoiK3.evalTableTermsVec den kTables faceBounds bndBounds terms =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr den kTables faceBounds bndBounds
        (terms.map trTableTermSpec) := by
  unfold NativeKernel.VoronoiK3.evalTableTermsVec DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr
  simp only [List.length_map]; split_ifs
  · rfl
  · suffices hgo : ∀ L : List NativeKernel.VoronoiK3.TableTermSpec,
        NativeKernel.VoronoiK3.evalTableTermsVec.go den faceBounds bndBounds L =
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr.go den faceBounds bndBounds
            (L.map trTableTermSpec) from hgo terms
    intro L; induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons]
      unfold NativeKernel.VoronoiK3.evalTableTermsVec.go
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr.go
      rw [nk_evalTableTerm_eq, ih]
      cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermArr den faceBounds bndBounds (trTableTermSpec hd) <;>
      cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr.go den faceBounds bndBounds
        (tl.map trTableTermSpec) <;> rfl

private theorem nk_preweightStepEdges_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) (t : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr (trFixedSkeletonDPCert cert) t =
      (NativeKernel.VoronoiK3.preweightStepEdges cert t).map
        (List.map fun (tr, wv) => (trDPTransEdge tr, wv)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr NativeKernel.VoronoiK3.preweightStepEdges
  have hget : ((trFixedSkeletonDPCert cert).stepEdges.getD t #[]).toList =
      ((cert.stepEdges.getD t #[]).toList).map trDPTransEdge := by
    dsimp only [trFixedSkeletonDPCert]
    have h0 := array_map_getD (fun arr => arr.map trDPTransEdge) cert.stepEdges t #[]
    simp only [Array.map_empty] at h0; rw [h0, Array.toList_map]
  rw [hget]
  suffices hgo : ∀ L : List NativeKernel.VoronoiK3.DPTransEdge,
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr.go (trFixedSkeletonDPCert cert)
          (L.map trDPTransEdge) =
        (NativeKernel.VoronoiK3.preweightStepEdges.go cert L).map
          (List.map fun (tr, wv) => (trDPTransEdge tr, wv)) from hgo _
  intro L; induction L with
  | nil => rfl
  | cons tr rest ih =>
    simp only [List.map_cons]
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr.go
      NativeKernel.VoronoiK3.preweightStepEdges.go
    have hterms : (trDPTransEdge tr).tableTerms.toList = tr.tableTerms.toList.map trTableTermSpec := by
      simp [trDPTransEdge]
    rw [hterms, ih]; dsimp only [trFixedSkeletonDPCert]; rw [← nk_evalTableTermsVec_eq]
    cases NativeKernel.VoronoiK3.evalTableTermsVec cert.den cert.kTables
        cert.faceBounds cert.bndBounds tr.tableTerms.toList <;>
    cases NativeKernel.VoronoiK3.preweightStepEdges.go cert rest <;> rfl

private theorem nk_preweightAllSteps_eq (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr (trFixedSkeletonDPCert cert) =
      (NativeKernel.VoronoiK3.preweightAllSteps cert).map
        (Array.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr NativeKernel.VoronoiK3.preweightAllSteps
  suffices hgo : ∀ t : Nat,
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr.go (trFixedSkeletonDPCert cert) t =
        (NativeKernel.VoronoiK3.preweightAllSteps.go cert t).map
          (List.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))) by
    rw [show (trFixedSkeletonDPCert cert).K = cert.K from rfl, hgo cert.K]
    cases NativeKernel.VoronoiK3.preweightAllSteps.go cert cert.K with
    | none => rfl
    | some _ => dsimp only [Option.map_some]; rw [list_toArray_map]
  intro t; induction t with
  | zero => rfl
  | succ _ ih =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr.go
      NativeKernel.VoronoiK3.preweightAllSteps.go
    rw [ih, nk_preweightStepEdges_eq]
    cases NativeKernel.VoronoiK3.preweightAllSteps.go cert _ <;>
    cases NativeKernel.VoronoiK3.preweightStepEdges cert _ <;> simp [Option.map]

private theorem nk_vecDom_eq (a b : List Int) :
    NativeKernel.VoronoiK3.vecDom a b = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecDom a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons _ _ ih =>
    cases b with
    | nil => rfl
    | cons _ ys => unfold NativeKernel.VoronoiK3.vecDom DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecDom; rw [ih ys]

private theorem nk_vecHasNeg_eq (v : List Int) :
    NativeKernel.VoronoiK3.vecHasNeg v = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecHasNeg v := rfl

private theorem nk_vecAdd_eq (a b : List Int) :
    NativeKernel.VoronoiK3.vecAdd a b = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd a b := by
  induction a generalizing b with
  | nil => rfl
  | cons _ _ ih =>
    cases b with
    | nil => rfl
    | cons _ ys => unfold NativeKernel.VoronoiK3.vecAdd DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd; rw [ih ys]

private theorem nk_matchBitsAt_eq (p g : Nat) (words : List (List Nat)) :
    NativeKernel.VoronoiK3.matchBitsAt p g words = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.matchBitsAt p g words := by
  induction words with
  | nil => rfl
  | cons _ _ ih =>
    unfold NativeKernel.VoronoiK3.matchBitsAt DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.matchBitsAt; rw [ih]

private theorem nk_validE1Step_eq (e1Flag : Bool) (pm : NativeKernel.VoronoiK3.PsiMode)
    (tr : NativeKernel.VoronoiK3.DPTransEdge) :
    NativeKernel.VoronoiK3.validE1Step e1Flag pm tr =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step e1Flag (trPsiMode pm) (trDPTransEdge tr) := by
  unfold NativeKernel.VoronoiK3.validE1Step DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step
  cases e1Flag <;> cases pm <;> rfl

private theorem nk_initDPState_eq (spec : NativeKernel.VoronoiK3.DPFilterSpec)
    (s0Local g0 e1Prox0 : Nat) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState (trDPFilterSpec spec) s0Local g0 e1Prox0 =
      (NativeKernel.VoronoiK3.initDPState spec s0Local g0 e1Prox0).map trDPState := by
  rcases spec with ⟨K, B0, gLo, gHi, gMaxTip, c2Flag, e1Flag, psiMode, posLo, posHi, isOrd,
    earFu, earFm, reqHasZero, reqDegS5, reqNonportZ, reqMaxG2, reqNoOrd00, reqNoOrd000, exclWords⟩
  cases psiMode <;>
  · unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState NativeKernel.VoronoiK3.initDPState
    dsimp only [trDPFilterSpec, trPsiMode]
    simp only [option_map_ite_bool, Option.map_none, Option.map_some, nk_matchBitsAt_eq]; rfl

private theorem nk_advanceDPState_eq (spec : NativeKernel.VoronoiK3.DPFilterSpec)
    (t : Nat) (st : NativeKernel.VoronoiK3.DPState) (tr : NativeKernel.VoronoiK3.DPTransEdge) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t (trDPState st) (trDPTransEdge tr) =
      (NativeKernel.VoronoiK3.advanceDPState spec t st tr).map trDPState := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState NativeKernel.VoronoiK3.advanceDPState
  rw [show DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step (trDPFilterSpec spec).e1Flag (trDPFilterSpec spec).psiMode
        (trDPTransEdge tr) = NativeKernel.VoronoiK3.validE1Step spec.e1Flag spec.psiMode tr from
        (nk_validE1Step_eq spec.e1Flag spec.psiMode tr).symm]
  dsimp only [trDPFilterSpec, trDPState, trDPTransEdge]
  simp only [option_map_ite_bool, Option.map_none, Option.map_some, nk_matchBitsAt_eq]; rfl

private theorem nk_acceptFinalDPState_eq (spec : NativeKernel.VoronoiK3.DPFilterSpec)
    (s0Local g0 e1Prox0 : Nat) (st : NativeKernel.VoronoiK3.DPState)
    (tr : NativeKernel.VoronoiK3.DPTransEdge) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState (trDPFilterSpec spec) s0Local g0 e1Prox0
        (trDPState st) (trDPTransEdge tr) =
      NativeKernel.VoronoiK3.acceptFinalDPState spec s0Local g0 e1Prox0 st tr := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState NativeKernel.VoronoiK3.acceptFinalDPState
  rw [show DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step (trDPFilterSpec spec).e1Flag (trDPFilterSpec spec).psiMode
        (trDPTransEdge tr) = NativeKernel.VoronoiK3.validE1Step spec.e1Flag spec.psiMode tr from
        (nk_validE1Step_eq spec.e1Flag spec.psiMode tr).symm]
  rfl

private abbrev mapDPTable (tbl : NativeKernel.VoronoiK3.DPTable) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTable :=
  tbl.map fun (q, vs) => (trDPState q, vs)

private abbrev mapBucketDP (bt : NativeKernel.VoronoiK3.BucketDPTable) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BucketDPTable :=
  bt.map mapDPTable

private theorem nk_insertDP_eq (q : NativeKernel.VoronoiK3.DPState) (v : List Int)
    (tbl : NativeKernel.VoronoiK3.DPTable) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.insertDP (trDPState q) v (mapDPTable tbl) =
      mapDPTable (NativeKernel.VoronoiK3.insertDP q v tbl) := by
  induction tbl with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨q', vs⟩
    unfold mapDPTable; simp only [List.map_cons]
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.insertDP NativeKernel.VoronoiK3.insertDP
    rw [trDPState_beq]; split_ifs
    · rfl
    · simp only [List.map_cons]; exact congrArg ((trDPState q', vs) :: ·) ih

private theorem nk_pruneDP_eq (tbl : NativeKernel.VoronoiK3.DPTable) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.pruneDP (mapDPTable tbl) = mapDPTable (NativeKernel.VoronoiK3.pruneDP tbl) := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.pruneDP NativeKernel.VoronoiK3.pruneDP mapDPTable
  rw [List.map_map, List.map_map]; apply List.map_congr_left; intro p _
  rcases p with ⟨q, vs⟩
  simp only [Function.comp_apply, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.paretoPrune, NativeKernel.VoronoiK3.paretoPrune,
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.paretoInsert, NativeKernel.VoronoiK3.paretoInsert, nk_vecDom_eq]

private theorem nk_insertDPBucketed_eq (bt : NativeKernel.VoronoiK3.BucketDPTable)
    (q : NativeKernel.VoronoiK3.DPState) (v : List Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed (mapBucketDP bt) (trDPState q) v =
      mapBucketDP (NativeKernel.VoronoiK3.insertDPBucketed bt q v) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed NativeKernel.VoronoiK3.insertDPBucketed mapBucketDP
  dsimp only
  have hget := array_map_getD mapDPTable bt (NativeKernel.VoronoiK3.hashDPState q) []
  rw [show DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashDPState (trDPState q) =
        NativeKernel.VoronoiK3.hashDPState q from rfl,
      show ([] : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTable) = mapDPTable [] from rfl, hget, nk_insertDP_eq,
      ← array_map_set! mapDPTable bt _ [], ← array_map_set! mapDPTable _ _ _]

private theorem nk_pruneDPBucketed_eq (bt : NativeKernel.VoronoiK3.BucketDPTable) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.pruneDPBucketed (mapBucketDP bt) =
      mapBucketDP (NativeKernel.VoronoiK3.pruneDPBucketed bt) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.pruneDPBucketed NativeKernel.VoronoiK3.pruneDPBucketed mapBucketDP
  rw [Array.map_map, Array.map_map]; apply Array.ext <;> simp [nk_pruneDP_eq]

private theorem nk_stepDPBucketedAux_eq (spec : NativeKernel.VoronoiK3.DPFilterSpec) (t : Nat)
    (wEdges : List (NativeKernel.VoronoiK3.DPTransEdge × List Int))
    (bt : NativeKernel.VoronoiK3.BucketDPTable) :
    ∀ (i : Nat) (acc : NativeKernel.VoronoiK3.BucketDPTable),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux (trDPFilterSpec spec) t
          (wEdges.map fun (tr, wv) => (trDPTransEdge tr, wv)) (mapBucketDP bt) i (mapBucketDP acc) =
        mapBucketDP (NativeKernel.VoronoiK3.stepDPBucketedAux spec t wEdges bt i acc) := by
  intro i acc
  induction hn : bt.size - i generalizing i acc with
  | zero =>
    have hge : ¬(i < bt.size) := by omega
    have hge' : ¬(i < (mapBucketDP bt).size) := by simpa [mapBucketDP] using hge
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux, NativeKernel.VoronoiK3.stepDPBucketedAux]
    simp only [hge, hge', ↓reduceDIte]
  | succ _ ih =>
    have hlt : i < bt.size := by omega
    have hlt' : i < (mapBucketDP bt).size := by simpa [mapBucketDP] using hlt
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux, NativeKernel.VoronoiK3.stepDPBucketedAux]
    simp only [hlt, hlt', ↓reduceDIte]
    have hfold :
        (mapBucketDP bt)[i].foldl (fun a (st, vs) =>
          (wEdges.map fun (tr, wv) => (trDPTransEdge tr, wv)).foldl (fun a2 (tr, wv) =>
            match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t st tr with
            | none => a2
            | some st' => vs.foldl (fun a3 v =>
                DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 st' (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v wv)) a2) a)
          (mapBucketDP acc) =
        mapBucketDP (bt[i].foldl (fun a (st, vs) =>
          wEdges.foldl (fun a2 (tr, wv) =>
            match NativeKernel.VoronoiK3.advanceDPState spec t st tr with
            | none => a2
            | some st' => vs.foldl (fun a3 v =>
                NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                  (NativeKernel.VoronoiK3.vecAdd v wv)) a2) a) acc) := by
      simp only [Array.getElem_map, mapDPTable, List.foldl_map]
      suffices hL1 : ∀ (L : NativeKernel.VoronoiK3.DPTable)
          (a0 : NativeKernel.VoronoiK3.BucketDPTable),
          L.foldl (fun a p => wEdges.foldl (fun a2 e =>
            match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t (trDPState p.1) (trDPTransEdge e.1) with
            | none => a2
            | some st' => p.2.foldl (fun a3 v =>
                DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 st' (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v e.2)) a2) a)
            (mapBucketDP a0) =
          mapBucketDP (L.foldl (fun a p => wEdges.foldl (fun a2 e =>
            match NativeKernel.VoronoiK3.advanceDPState spec t p.1 e.1 with
            | none => a2
            | some st' => p.2.foldl (fun a3 v =>
                NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                  (NativeKernel.VoronoiK3.vecAdd v e.2)) a2) a) a0) from hL1 bt[i] acc
      intro L; induction L with
      | nil => intro _; rfl
      | cons hd _ ihL =>
        intro a0; rcases hd with ⟨st, vs⟩; simp only [List.foldl_cons]
        have hW : ∀ (W : List (NativeKernel.VoronoiK3.DPTransEdge × List Int))
            (b0 : NativeKernel.VoronoiK3.BucketDPTable),
            W.foldl (fun a2 e =>
              match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t (trDPState st) (trDPTransEdge e.1) with
              | none => a2
              | some st' => vs.foldl (fun a3 v =>
                  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 st' (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v e.2)) a2)
              (mapBucketDP b0) =
            mapBucketDP (W.foldl (fun a2 e =>
              match NativeKernel.VoronoiK3.advanceDPState spec t st e.1 with
              | none => a2
              | some st' => vs.foldl (fun a3 v =>
                  NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                    (NativeKernel.VoronoiK3.vecAdd v e.2)) a2) b0) := by
          intro W; induction W with
          | nil => intro _; rfl
          | cons e _ ihW =>
            intro b0; simp only [List.foldl_cons]; rw [nk_advanceDPState_eq]
            cases NativeKernel.VoronoiK3.advanceDPState spec t st e.1 with
            | none => exact ihW b0
            | some st' =>
              dsimp only [Option.map_some]
              have hV : ∀ (V : List (List Int)) (c0 : NativeKernel.VoronoiK3.BucketDPTable),
                  V.foldl (fun a3 v =>
                    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 (trDPState st')
                      (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v e.2)) (mapBucketDP c0) =
                  mapBucketDP (V.foldl (fun a3 v =>
                    NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                      (NativeKernel.VoronoiK3.vecAdd v e.2)) c0) := by
                intro V; induction V with
                | nil => intro _; rfl
                | cons _ _ ihV =>
                  intro _; simp only [List.foldl_cons]
                  rw [← nk_vecAdd_eq, nk_insertDPBucketed_eq]; exact ihV _
              rw [hV vs b0]; exact ihW _
        rw [hW wEdges a0]; exact ihL _
    exact (congrArg (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux (trDPFilterSpec spec) t
        (wEdges.map fun (tr, wv) => (trDPTransEdge tr, wv)) (mapBucketDP bt) (i + 1)) hfold).trans
      (ih (i + 1) _ (by omega))

private theorem nk_runDPIntermediateBucketed_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert)
    (allWEdges : Array (List (NativeKernel.VoronoiK3.DPTransEdge × List Int))) :
    ∀ (steps : Nat) (bt : NativeKernel.VoronoiK3.BucketDPTable),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.runDPIntermediateBucketed (trFixedSkeletonDPCert cert)
          (allWEdges.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))) steps (mapBucketDP bt) =
        mapBucketDP (NativeKernel.VoronoiK3.runDPIntermediateBucketed cert allWEdges steps bt) := by
  intro steps; induction steps with
  | zero => intro _; rfl
  | succ steps ih =>
    intro bt
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.runDPIntermediateBucketed
      NativeKernel.VoronoiK3.runDPIntermediateBucketed
    rw [ih bt]
    have hget := array_map_getD (List.map fun (tr, wv) => (trDPTransEdge tr, wv)) allWEdges steps []
    simp only [List.map_nil] at hget; dsimp only [trFixedSkeletonDPCert]; rw [hget]
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketed NativeKernel.VoronoiK3.stepDPBucketed
    have hemp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP =
        mapBucketDP NativeKernel.VoronoiK3.emptyBucketDP := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP NativeKernel.VoronoiK3.emptyBucketDP mapBucketDP
      simp [Array.map_replicate, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.dpBucketCount,
        NativeKernel.VoronoiK3.dpBucketCount, mapDPTable]
    rw [hemp, nk_stepDPBucketedAux_eq, nk_pruneDPBucketed_eq]

/-- Direct soundness theorem from `NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed`
to `FixedSkeletonDP.checkFixedSkeletonDP`. -/
theorem nk_checkFixedSkeletonDPBucketed_sound
    {cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert}
    (h : NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed cert = true) :
    checkFixedSkeletonDP (trFixedSkeletonDPCert cert) = true := by
  apply DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkFixedSkeletonDPBucketed_sound
  suffices hEq : NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed cert =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkFixedSkeletonDPBucketed (trFixedSkeletonDPCert cert) by
    rwa [← hEq]
  unfold NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkFixedSkeletonDPBucketed
  rw [nk_checkDPSchemaMode_eq, nk_checkMotherTableDiffs_eq]
  have hfixed : (trFixedSkeletonDPCert cert).fixedTerms.toList =
      cert.fixedTerms.toList.map trTableTermSpec := by simp [trFixedSkeletonDPCert]
  have hev : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr (trFixedSkeletonDPCert cert).den
      (trFixedSkeletonDPCert cert).kTables (trFixedSkeletonDPCert cert).faceBounds
      (trFixedSkeletonDPCert cert).bndBounds (trFixedSkeletonDPCert cert).fixedTerms.toList =
      NativeKernel.VoronoiK3.evalTableTermsVec cert.den cert.kTables
        cert.faceBounds cert.bndBounds cert.fixedTerms.toList := by
    rw [hfixed]
    exact (nk_evalTableTermsVec_eq cert.den cert.kTables cert.faceBounds cert.bndBounds
      cert.fixedTerms.toList).symm
  rw [hev, nk_preweightAllSteps_eq cert]
  cases NativeKernel.VoronoiK3.evalTableTermsVec cert.den cert.kTables
      cert.faceBounds cert.bndBounds cert.fixedTerms.toList with
  | none => rfl
  | some fixedVec =>
    cases NativeKernel.VoronoiK3.preweightAllSteps cert with
    | none => rfl
    | some allWEdges =>
      dsimp only [Option.map_some]
      have hpm : ((trFixedSkeletonDPCert cert).filter.psiMode == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.cutEp) =
          (cert.filter.psiMode == NativeKernel.VoronoiK3.PsiMode.cutEp) := by
        dsimp only [trFixedSkeletonDPCert, trDPFilterSpec]; cases cert.filter.psiMode <;> rfl
      rw [hpm, show (trFixedSkeletonDPCert cert).filter.e1Flag = cert.filter.e1Flag from rfl,
          show (trFixedSkeletonDPCert cert).startStates = cert.startStates from rfl,
          nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all]
      congr 1; apply list_all_congr; intro p _; rcases p with ⟨s0Local, g0⟩
      apply list_all_congr; intro p0 _; symm
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkSingleStartDPBucketed
        NativeKernel.VoronoiK3.checkSingleStartDPBucketed
      rw [show DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState (trFixedSkeletonDPCert cert).filter s0Local g0 p0 =
            (NativeKernel.VoronoiK3.initDPState cert.filter s0Local g0 p0).map trDPState from
            nk_initDPState_eq cert.filter s0Local g0 p0]
      cases NativeKernel.VoronoiK3.initDPState cert.filter s0Local g0 p0 with
      | none => rfl
      | some st0 =>
        dsimp only [Option.map_some]
        have hemp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP =
            mapBucketDP NativeKernel.VoronoiK3.emptyBucketDP := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP NativeKernel.VoronoiK3.emptyBucketDP mapBucketDP
          simp [Array.map_replicate, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.dpBucketCount,
            NativeKernel.VoronoiK3.dpBucketCount, mapDPTable]
        rw [hemp, show (trFixedSkeletonDPCert cert).K = cert.K from rfl,
            nk_insertDPBucketed_eq, nk_runDPIntermediateBucketed_eq]
        have hlast := array_map_getD (List.map fun (tr, wv) => (trDPTransEdge tr, wv))
          allWEdges (cert.K - 1) []
        simp only [List.map_nil] at hlast
        rw [hlast, nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
            DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all]
        dsimp only [mapBucketDP]; rw [Array.toList_map, List.all_map]
        apply list_all_congr; intro bucket _
        simp only [Function.comp_apply, mapDPTable, List.all_map]
        apply list_all_congr; intro q _; rcases q with ⟨st, vs⟩
        simp only [Function.comp_apply]; apply list_all_congr; intro e _; rcases e with ⟨tr, wv⟩
        dsimp only [Function.comp_apply, trFixedSkeletonDPCert]
        have hacc := nk_acceptFinalDPState_eq cert.filter s0Local g0 p0 st tr
        cases h1 : NativeKernel.VoronoiK3.acceptFinalDPState cert.filter s0Local g0 p0 st tr
        · simp only [hacc, h1, Bool.false_eq_true, ↓reduceIte]
        · simp only [hacc, h1, ↓reduceIte, nk_vecAdd_eq]
          apply list_all_congr; intro v _; exact (nk_vecHasNeg_eq _).symm

/-! ## Section 3: `compileConstraintsS3`, `evalTermS3` & `evalWordOneTableS3` Soundness -/

theorem nk_evalWordPred_eq_fixed (pred : NativeKernel.VoronoiK3.WordPred)
    (hShell : Array Nat) (sid : Nat) (word : List Nat) :
    NativeKernel.VoronoiK3.evalWordPred pred hShell sid word =
      evalWordPred (ofNKWordPred pred) hShell sid word := by
  cases pred <;>
    simp [NativeKernel.VoronoiK3.evalWordPred, evalWordPred, ofNKWordPred, nk_anyIdx_eq_list_any]

theorem nk_wordInBaseDomain_eq_fixed (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : NativeKernel.VoronoiK3.SkelMeta) (sid : Nat) (word : List Nat) :
    NativeKernel.VoronoiK3.wordInBaseDomain dom sk sid word =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInBaseDomain (ofNKDomainSpec dom)
        (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKSkelMeta sk) sid word := by
  unfold NativeKernel.VoronoiK3.wordInBaseDomain DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInBaseDomain
  dsimp only [ofNKDomainSpec, DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKSkelMeta]
  cases dom.regime <;> rfl

theorem nk_wordInObligation_eq_fixed (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : NativeKernel.VoronoiK3.SkelMeta) (sid : Nat) (word : List Nat)
    (ob : NativeKernel.VoronoiK3.LeafObligation) :
    NativeKernel.VoronoiK3.wordInObligation dom sk sid word ob =
      wordInObligation (ofNKDomainSpec dom) (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKSkelMeta sk)
        sid word (ofNKLeafObligation ob) := by
  unfold NativeKernel.VoronoiK3.wordInObligation wordInObligation
  rw [nk_wordInBaseDomain_eq_fixed]
  simp only [ofNKLeafObligation, List.all_map]
  refine congrArg (_ && ·) ?_
  apply list_all_congr; intro pw _; rcases pw with ⟨p, w⟩
  simp [nk_evalWordPred_eq_fixed, DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.ofNKSkelMeta]

theorem nk_validatePartitionTree_eq_fixed
    (dom : NativeKernel.VoronoiK3.DomainSpec) (nLeaves : Nat)
    (tree : NativeKernel.VoronoiK3.PartitionTree) :
    validatePartitionTree (ofNKDomainSpec dom) nLeaves (ofNKPartitionTree tree) =
      (NativeKernel.VoronoiK3.validatePartitionTree dom nLeaves tree).map
        (List.map ofNKLeafObligation) := by
  rw [← DiskCovering.N30.Lower.Residual.Bridges.AuxNative.validatePartitionTreeFast_eq,
      ← DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_validatePartitionTree_eq]

/-- Exact bridge relating `evalTermS3` to `FixedSkeletonDP.evalTableTermReal` under
`K3OracleValid`. -/
theorem evalTermS3_ge_real {den : Int} (hden : den ≠ 0)
    {faceB bndB : Array Int} {faceVal bndVal : Nat → ℝ}
    (hO : K3OracleValid faceB bndB faceVal bndVal)
    (tm : TermSpecS3) (hF : ∀ idx ∈ tm.1.toList, idx < faceB.size)
    (hB : ∀ idx ∈ tm.2.1.toList, idx < bndB.size) :
    evalTableTermReal den faceVal bndVal ⟨tm.1, tm.2.1, tm.2.2⟩ ≤
      (evalTermS3 den faceB bndB tm : ℝ) / (S : ℝ) := by
  have hSumLe : ∀ (bounds : Array Int) (vals : Nat → ℝ) (idxs : Array Nat),
      (∀ idx < bounds.size, vals idx ≤ (bounds.getD idx 0 : ℝ) / (S : ℝ)) →
      (∀ idx ∈ idxs.toList, idx < bounds.size) →
      ∃ s : Int,
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bounds idxs = some s ∧
        (idxs.toList.map vals).sum ≤ (s : ℝ) / (S : ℝ) := by
    intro bounds vals idxs hVal hLt
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr
    suffices hgo : ∀ (pos : Nat) (acc : Int),
        ∃ s : Int,
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux bounds idxs pos acc = some s ∧
          ((idxs.toList.drop pos).map vals).sum ≤ ((s - acc : Int) : ℝ) / (S : ℝ) by
      obtain ⟨s, hs, hle⟩ := hgo 0 0; exact ⟨s, hs, by simpa using hle⟩
    intro pos acc
    induction hn : idxs.size - pos generalizing pos acc with
    | zero =>
      have hge : ¬(pos < idxs.size) := by omega
      refine ⟨acc, by rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]; simp [hge], ?_⟩
      have hnil : idxs.toList.drop pos = [] :=
        List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)
      simp [hnil]
    | succ _ ih =>
      have hlt : pos < idxs.size := by omega
      have hbLt : idxs[pos]'hlt < bounds.size := hLt _ (Array.getElem_mem_toList hlt)
      obtain ⟨s, hs, hle⟩ := ih (pos + 1) (acc + bounds.getD (idxs[pos]'hlt) 0) (by omega)
      refine ⟨s, ?_, ?_⟩
      · rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]
        simp only [hlt, ↓reduceDIte, show ¬(bounds.size ≤ idxs[pos]'hlt) by omega, ↓reduceIte]
        simpa [Array.getD, hbLt] using hs
      · have hdrop : idxs.toList.drop pos = idxs[pos]'hlt :: idxs.toList.drop (pos + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simpa using hlt)]; simp
        rw [hdrop, List.map_cons, List.sum_cons]
        have hv := hVal (idxs[pos]'hlt) hbLt
        have hsplit : ((s - acc : Int) : ℝ) / (S : ℝ) =
            (bounds.getD (idxs[pos]'hlt) 0 : ℝ) / (S : ℝ) +
            ((s - (acc + bounds.getD (idxs[pos]'hlt) 0) : Int) : ℝ) / (S : ℝ) := by
          rw [← add_div]; congr 1; push_cast; ring
        linarith
  obtain ⟨fs, hfs, hfsLe⟩ := hSumLe faceB faceVal tm.1 hO.face_le hF
  obtain ⟨bs, hbs, hbsLe⟩ := hSumLe bndB bndVal tm.2.1 hO.bnd_le hB
  unfold evalTermS3 evalTableTermReal
  rw [nk_sumBoundIdxsArr_eq, nk_sumBoundIdxsArr_eq, hfs, hbs, nk_upperPiRat_eq]
  simp only [Option.getD_some]
  have hpi : (if tm.2.2 == 0 then (0 : ℝ) else ((tm.2.2 : ℝ) / (den : ℝ)) * Real.pi) ≤
      ((if tm.2.2 == 0 then (0 : Int) else DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat tm.2.2 den : Int) : ℝ) /
        (S : ℝ) := by
    by_cases hz : tm.2.2 = 0
    · simp [hz]
    · simp only [beq_iff_eq, hz, ↓reduceIte]; exact DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat_ge hden
  rw [Int.cast_add, Int.cast_add, add_div, add_div]; linarith

private def ccStepS3 (dom : NativeKernel.VoronoiK3.DomainSpec) (sid : Nat)
    (c : CompiledConstraintsS3) (pw : NativeKernel.VoronoiK3.WordPred × Bool) :
    CompiledConstraintsS3 :=
  match pw.1 with
  | .skInSet sids => if sids.contains sid == pw.2 then c else { c with contradiction := true }
  | .hasZero =>
    let bad := match c.reqHasZero with | some w => w != pw.2 | none => false
    { c with reqHasZero := some pw.2, contradiction := c.contradiction || bad }
  | .degS5 =>
    let bad := match c.reqDegS5 with | some w => w != pw.2 | none => false
    { c with reqDegS5 := some pw.2, contradiction := c.contradiction || bad }
  | .hasNonportZ =>
    let bad := match c.reqNonportZ with | some w => w != pw.2 | none => false
    { c with reqNonportZ := some pw.2, contradiction := c.contradiction || bad }
  | .br1MaxG2 =>
    let bad := match c.reqMaxG2 with | some w => w != pw.2 | none => false
    { c with reqMaxG2 := some pw.2, contradiction := c.contradiction || bad }
  | .noOrd00 =>
    let bad := match c.reqNoOrd00 with | some w => w != pw.2 | none => false
    { c with reqNoOrd00 := some pw.2, contradiction := c.contradiction || bad }
  | .noOrd000 =>
    let bad := match c.reqNoOrd000 with | some w => w != pw.2 | none => false
    { c with reqNoOrd000 := some pw.2, contradiction := c.contradiction || bad }
  | .wordInSet ws =>
    if pw.2 then
      let wi := match c.wordIn with
        | none => ws
        | some cur => cur.filter (fun w => ws.contains w)
      { c with wordIn := some wi, contradiction := c.contradiction || wi.isEmpty }
    else
      { c with exclWords := c.exclWords ++ ws }
  | .posGe pos thr =>
    if pw.2 then
      { c with posLo := c.posLo.set! pos (max (c.posLo.getD pos 0) thr) }
    else
      { c with posHi := c.posHi.set! pos (min (c.posHi.getD pos dom.gMax) (thr - 1)) }

private def ccInitS3 (dom : NativeKernel.VoronoiK3.DomainSpec) : CompiledConstraintsS3 :=
  let gLo0 := match dom.regime with | .bh => 1 | _ => 0
  { contradiction := false, gLo := gLo0, gHi := dom.gMax,
    posLo := Array.replicate dom.K gLo0, posHi := Array.replicate dom.K dom.gMax,
    reqHasZero := match dom.regime with | .z => some true | .bh => some false | .all => none,
    reqDegS5 := none, reqNonportZ := none, reqMaxG2 := none,
    reqNoOrd00 := none, reqNoOrd000 := none, wordIn := none, exclWords := [] }

private theorem compileConstraintsS3_eq (dom : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3)
    (sid : Nat) (constraints : List (NativeKernel.VoronoiK3.WordPred × Bool)) :
    compileConstraintsS3 dom sk sid constraints =
      let c1 := constraints.foldl (ccStepS3 dom sid) (ccInitS3 dom)
      let gLo := if c1.reqHasZero == some false then max c1.gLo 1 else c1.gLo
      let gHi := if c1.reqMaxG2 == some true then min c1.gHi 2 else c1.gHi
      let posLo := (List.range dom.K).toArray.map fun i =>
        let x := max gLo (c1.posLo.getD i 0)
        if sk.cSS == 1 && sk.ears.any (fun (_, fm) => fm == i) then max x 1 else x
      let posHi := (List.range dom.K).toArray.map fun i => min gHi (c1.posHi.getD i dom.gMax)
      let badPos := NativeKernel.IntStream.anyIdx dom.K fun i => posHi.getD i 0 < posLo.getD i 0
      let hasOrd := sk.hShell.any (· == 3)
      let badOrd := (c1.reqDegS5 == some true && !hasOrd) || (c1.reqNonportZ == some true && !hasOrd)
      let badZ := (c1.reqMaxG2 == some false && dom.gMax < 3) ||
        (c1.reqNonportZ == some true && c1.reqHasZero == some false)
      let (wiFinal, exFinal, badWi) :=
        match c1.wordIn with
        | some wi =>
          let filt := wi.filter fun w => !c1.exclWords.contains w
          (some filt, [], filt.isEmpty)
        | none => (none, c1.exclWords, false)
      { c1 with
        gLo, gHi, posLo, posHi, wordIn := wiFinal, exclWords := exFinal,
        contradiction := c1.contradiction || (gHi < gLo) || badPos || badOrd || badZ || badWi } := rfl

/-- Complete soundness of `compileConstraintsS3`: any word satisfying `wordInObligation`
never triggers `cs.contradiction` and satisfies every compiled bound, flag, `wordIn`,
and exclusion list. -/
theorem compileConstraintsS3_sound
    {dom : NativeKernel.VoronoiK3.DomainSpec} {sk : SkelS3}
    {skMeta : SkelMeta} {sid : Nat} {word : List Nat}
    {ob : NativeKernel.VoronoiK3.LeafObligation}
    (hwin : wordInObligation (ofNKDomainSpec dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (hKPos : 0 < dom.K)
    (hH : sk.hShell = skMeta.hShell)
    (hEar : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips) :
    let cs := compileConstraintsS3 dom sk sid ob.constraints
    cs.contradiction = false ∧
    cs.gLo ≤ cs.gHi ∧
    (∀ i < dom.K, cs.gLo ≤ word.getD i 0 ∧ word.getD i 0 ≤ cs.gHi) ∧
    (∀ i < dom.K, cs.posLo.getD i 0 ≤ word.getD i 0 ∧ word.getD i 0 ≤ cs.posHi.getD i 0) ∧
    (∀ want, cs.reqHasZero = some want → evalWordPred .hasZero skMeta.hShell sid word = want) ∧
    (∀ want, cs.reqDegS5 = some want → evalWordPred .degS5 skMeta.hShell sid word = want) ∧
    (∀ want, cs.reqNonportZ = some want → evalWordPred .hasNonportZ skMeta.hShell sid word = want) ∧
    (∀ want, cs.reqMaxG2 = some want → evalWordPred .br1MaxG2 skMeta.hShell sid word = want) ∧
    (∀ want, cs.reqNoOrd00 = some want → evalWordPred .noOrd00 skMeta.hShell sid word = want) ∧
    (∀ want, cs.reqNoOrd000 = some want → evalWordPred .noOrd000 skMeta.hShell sid word = want) ∧
    (∀ words, cs.wordIn = some words → word ∈ words) ∧
    (∀ w ∈ cs.exclWords, w ≠ word) ∧
    (∀ w ∈ cs.exclWords, ∃ ws : List (List Nat),
      (.wordInSet ws, false) ∈ (ofNKLeafObligation ob).constraints ∧ w ∈ ws) ∧
    (cs.wordIn = none → ∀ ws : List (List Nat),
      (.wordInSet ws, false) ∈ (ofNKLeafObligation ob).constraints →
      ∀ w ∈ ws, w ∈ cs.exclWords) := by
  obtain ⟨_, hWLen, _, hWMax, hEarTips, hReg, _, hCons⟩ := wordInObligation_props hwin
  have hWLenD : word.length = dom.K := by simpa [ofNKDomainSpec] using hWLen
  have hElemLe (i : Nat) (hi : i < dom.K) : word.getD i 0 ≤ dom.gMax := by
    have hlt : i < word.length := by rw [hWLenD]; exact hi
    have hmem : word.getD i 0 ∈ word := by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ hmem)
  have hElemGe (i : Nat) (hi : i < dom.K) :
      (match dom.regime with | .bh => 1 | _ => 0) ≤ word.getD i 0 := by
    cases hr : dom.regime with
    | all | z => exact Nat.zero_le _
    | bh =>
      have hbh : (ofNKDomainSpec dom).regime = .bh := by simp [ofNKDomainSpec, ofNKRegimeKind, hr]
      simp only [hbh, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
      have hlt : i < word.length := by rw [hWLenD]; exact hi
      have hmem : word.getD i 0 ∈ word := by
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hne : word.getD i 0 ≠ 0 := fun hz => hReg (hz ▸ hmem)
      exact Nat.one_le_iff_ne_zero.mpr hne
  have hPred : ∀ p ∈ ob.constraints, evalWordPred (ofNKWordPred p.1) skMeta.hShell sid word = p.2 := by
    intro p hp
    have hmem : (ofNKWordPred p.1, p.2) ∈ (ofNKLeafObligation ob).constraints :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp hCons _ hmem)
  let stepFn := ccStepS3 dom sid
  have hFold : ∀ (L : List (NativeKernel.VoronoiK3.WordPred × Bool)) (c0 : CompiledConstraintsS3),
      (∀ p ∈ L, evalWordPred (ofNKWordPred p.1) skMeta.hShell sid word = p.2) →
      c0.contradiction = false →
      (∀ i < dom.K, c0.gLo ≤ word.getD i 0 ∧ word.getD i 0 ≤ c0.gHi) →
      (∀ i < dom.K, c0.posLo.getD i 0 ≤ word.getD i 0 ∧ word.getD i 0 ≤ c0.posHi.getD i 0) →
      (∀ want, c0.reqHasZero = some want → evalWordPred .hasZero skMeta.hShell sid word = want) →
      (∀ want, c0.reqDegS5 = some want → evalWordPred .degS5 skMeta.hShell sid word = want) →
      (∀ want, c0.reqNonportZ = some want → evalWordPred .hasNonportZ skMeta.hShell sid word = want) →
      (∀ want, c0.reqMaxG2 = some want → evalWordPred .br1MaxG2 skMeta.hShell sid word = want) →
      (∀ want, c0.reqNoOrd00 = some want → evalWordPred .noOrd00 skMeta.hShell sid word = want) →
      (∀ want, c0.reqNoOrd000 = some want → evalWordPred .noOrd000 skMeta.hShell sid word = want) →
      (∀ words, c0.wordIn = some words → word ∈ words) →
      (∀ w ∈ c0.exclWords, w ≠ word) →
      let c := L.foldl stepFn c0
      c.contradiction = false ∧
      c.gLo = c0.gLo ∧ c.gHi = c0.gHi ∧
      (∀ i < dom.K, c.posLo.getD i 0 ≤ word.getD i 0 ∧ word.getD i 0 ≤ c.posHi.getD i 0) ∧
      (∀ want, c.reqHasZero = some want → evalWordPred .hasZero skMeta.hShell sid word = want) ∧
      (∀ want, c.reqDegS5 = some want → evalWordPred .degS5 skMeta.hShell sid word = want) ∧
      (∀ want, c.reqNonportZ = some want → evalWordPred .hasNonportZ skMeta.hShell sid word = want) ∧
      (∀ want, c.reqMaxG2 = some want → evalWordPred .br1MaxG2 skMeta.hShell sid word = want) ∧
      (∀ want, c.reqNoOrd00 = some want → evalWordPred .noOrd00 skMeta.hShell sid word = want) ∧
      (∀ want, c.reqNoOrd000 = some want → evalWordPred .noOrd000 skMeta.hShell sid word = want) ∧
      (∀ words, c.wordIn = some words → word ∈ words) ∧
      (∀ w ∈ c.exclWords, w ≠ word) ∧
      (∀ w ∈ c.exclWords, w ∈ c0.exclWords ∨
        ∃ ws, (NativeKernel.VoronoiK3.WordPred.wordInSet ws, false) ∈ L ∧ w ∈ ws) ∧
      (∀ ws, (NativeKernel.VoronoiK3.WordPred.wordInSet ws, false) ∈ L →
        ∀ w ∈ ws, w ∈ c.exclWords) ∧
      (∀ w ∈ c0.exclWords, w ∈ c.exclWords) := by
    intro L; induction L with
    | nil =>
      intro c0 _ hc _ hpos hz h5 hnz hg2 h00 h000 hwi hex
      exact ⟨hc, rfl, rfl, hpos, hz, h5, hnz, hg2, h00, h000, hwi, hex,
        fun _ h => Or.inl h, (fun _ h => by cases h), fun _ h => h⟩
    | cons hd tl ih =>
      intro c0 hL hc hg hpos hz h5 hnz hg2 h00 h000 hwi hex
      have hhd := hL hd List.mem_cons_self
      have htl : ∀ p ∈ tl, evalWordPred (ofNKWordPred p.1) skMeta.hShell sid word = p.2 :=
        fun p hp => hL p (List.mem_cons_of_mem _ hp)
      rcases hd with ⟨pred, want⟩
      simp only [List.foldl_cons]
      have hstep :
          (stepFn c0 (pred, want)).contradiction = false ∧
          (stepFn c0 (pred, want)).gLo = c0.gLo ∧
          (stepFn c0 (pred, want)).gHi = c0.gHi ∧
          (∀ i < dom.K, (stepFn c0 (pred, want)).posLo.getD i 0 ≤ word.getD i 0 ∧
            word.getD i 0 ≤ (stepFn c0 (pred, want)).posHi.getD i 0) ∧
          (∀ w, (stepFn c0 (pred, want)).reqHasZero = some w →
            evalWordPred .hasZero skMeta.hShell sid word = w) ∧
          (∀ w, (stepFn c0 (pred, want)).reqDegS5 = some w →
            evalWordPred .degS5 skMeta.hShell sid word = w) ∧
          (∀ w, (stepFn c0 (pred, want)).reqNonportZ = some w →
            evalWordPred .hasNonportZ skMeta.hShell sid word = w) ∧
          (∀ w, (stepFn c0 (pred, want)).reqMaxG2 = some w →
            evalWordPred .br1MaxG2 skMeta.hShell sid word = w) ∧
          (∀ w, (stepFn c0 (pred, want)).reqNoOrd00 = some w →
            evalWordPred .noOrd00 skMeta.hShell sid word = w) ∧
          (∀ w, (stepFn c0 (pred, want)).reqNoOrd000 = some w →
            evalWordPred .noOrd000 skMeta.hShell sid word = w) ∧
          (∀ ws, (stepFn c0 (pred, want)).wordIn = some ws → word ∈ ws) ∧
          (∀ w ∈ (stepFn c0 (pred, want)).exclWords, w ≠ word) ∧
          (∀ w ∈ (stepFn c0 (pred, want)).exclWords, w ∈ c0.exclWords ∨
            ∃ ws, (pred, want) = (NativeKernel.VoronoiK3.WordPred.wordInSet ws, false) ∧ w ∈ ws) ∧
          (∀ w ∈ c0.exclWords, w ∈ (stepFn c0 (pred, want)).exclWords) ∧
          (∀ ws, (pred, want) = (NativeKernel.VoronoiK3.WordPred.wordInSet ws, false) →
            ∀ w ∈ ws, w ∈ (stepFn c0 (pred, want)).exclWords) := by
        cases pred with
        | skInSet sids =>
          simp only [ofNKWordPred, evalWordPred] at hhd
          simp only [stepFn, ccStepS3, hhd, beq_self_eq_true, ↓reduceIte]
          exact ⟨hc, trivial, trivial, hpos, hz, h5, hnz, hg2, h00, h000, hwi, hex,
            fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
        | hasZero =>
          simp only [ofNKWordPred] at hhd
          have hbad : (match c0.reqHasZero with | some w => w != want | none => false) = false := by
            cases hq : c0.reqHasZero with
            | none => rfl
            | some w => have := hz w hq; rw [hhd] at this; simp [this]
          simp only [stepFn, ccStepS3, hbad, hc, Bool.or_false]
          exact ⟨trivial, trivial, trivial, hpos,
            fun w hw => by cases hw; exact hhd, h5, hnz, hg2, h00, h000, hwi, hex,
            fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
        | degS5 =>
          simp only [ofNKWordPred] at hhd
          have hbad : (match c0.reqDegS5 with | some w => w != want | none => false) = false := by
            cases hq : c0.reqDegS5 with
            | none => rfl
            | some w => have := h5 w hq; rw [hhd] at this; simp [this]
          simp only [stepFn, ccStepS3, hbad, hc, Bool.or_false]
          exact ⟨trivial, trivial, trivial, hpos, hz,
            fun w hw => by cases hw; exact hhd, hnz, hg2, h00, h000, hwi, hex,
            fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
        | hasNonportZ =>
          simp only [ofNKWordPred] at hhd
          have hbad : (match c0.reqNonportZ with | some w => w != want | none => false) = false := by
            cases hq : c0.reqNonportZ with
            | none => rfl
            | some w => have := hnz w hq; rw [hhd] at this; simp [this]
          simp only [stepFn, ccStepS3, hbad, hc, Bool.or_false]
          exact ⟨trivial, trivial, trivial, hpos, hz, h5,
            fun w hw => by cases hw; exact hhd, hg2, h00, h000, hwi, hex,
            fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
        | br1MaxG2 =>
          simp only [ofNKWordPred] at hhd
          have hbad : (match c0.reqMaxG2 with | some w => w != want | none => false) = false := by
            cases hq : c0.reqMaxG2 with
            | none => rfl
            | some w => have := hg2 w hq; rw [hhd] at this; simp [this]
          simp only [stepFn, ccStepS3, hbad, hc, Bool.or_false]
          exact ⟨trivial, trivial, trivial, hpos, hz, h5, hnz,
            fun w hw => by cases hw; exact hhd, h00, h000, hwi, hex,
            fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
        | noOrd00 =>
          simp only [ofNKWordPred] at hhd
          have hbad : (match c0.reqNoOrd00 with | some w => w != want | none => false) = false := by
            cases hq : c0.reqNoOrd00 with
            | none => rfl
            | some w => have := h00 w hq; rw [hhd] at this; simp [this]
          simp only [stepFn, ccStepS3, hbad, hc, Bool.or_false]
          exact ⟨trivial, trivial, trivial, hpos, hz, h5, hnz, hg2,
            fun w hw => by cases hw; exact hhd, h000, hwi, hex,
            fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
        | noOrd000 =>
          simp only [ofNKWordPred] at hhd
          have hbad : (match c0.reqNoOrd000 with | some w => w != want | none => false) = false := by
            cases hq : c0.reqNoOrd000 with
            | none => rfl
            | some w => have := h000 w hq; rw [hhd] at this; simp [this]
          simp only [stepFn, ccStepS3, hbad, hc, Bool.or_false]
          exact ⟨trivial, trivial, trivial, hpos, hz, h5, hnz, hg2, h00,
            fun w hw => by cases hw; exact hhd, hwi, hex,
            fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
        | wordInSet ws =>
          simp only [ofNKWordPred, evalWordPred, List.contains_eq_mem] at hhd
          cases want with
          | true =>
            have hmemWs : word ∈ ws := of_decide_eq_true hhd
            have hmemWi : word ∈ match c0.wordIn with
                | none => ws | some cur => cur.filter (fun w => ws.contains w) := by
              cases hw0 : c0.wordIn with
              | none => exact hmemWs
              | some cur =>
                exact List.mem_filter.mpr ⟨hwi cur hw0, decide_eq_true hmemWs⟩
            have hne : (match c0.wordIn with
                | none => ws | some cur => cur.filter (fun w => ws.contains w)).isEmpty = false := by
              cases hw : match c0.wordIn with
                  | none => ws | some cur => cur.filter (fun w => ws.contains w) with
              | nil => rw [hw] at hmemWi; cases hmemWi
              | cons _ _ => rfl
            simp only [stepFn, ccStepS3, ↓reduceIte, hc, hne, Bool.or_false]
            exact ⟨trivial, trivial, trivial, hpos, hz, h5, hnz, hg2, h00, h000,
              fun _ hw => by cases hw; exact hmemWi, hex,
              fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
          | false =>
            have hnotWs : word ∉ ws := of_decide_eq_false hhd
            simp only [stepFn, ccStepS3, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hc, trivial, trivial, hpos, hz, h5, hnz, hg2, h00, h000, hwi, ?_, ?_, ?_, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact hex w h1
              · exact fun heq => hnotWs (heq ▸ h2)
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨ws, rfl, h2⟩
            · intro w hw; exact List.mem_append_left _ hw
            · intro _ heq w hw; cases heq; exact List.mem_append_right _ hw
        | posGe pos thr =>
          simp only [ofNKWordPred, evalWordPred] at hhd
          cases want with
          | true =>
            have hthr : thr ≤ word.getD pos 0 := by simpa using hhd
            simp only [stepFn, ccStepS3, ↓reduceIte]
            refine ⟨hc, trivial, trivial, ?_, hz, h5, hnz, hg2, h00, h000, hwi, hex,
              fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
            intro i hi
            refine ⟨?_, (hpos i hi).2⟩
            by_cases hlt : pos < c0.posLo.size
            · by_cases heq : i = pos
              · subst heq
                have hget : (c0.posLo.set! i (max (c0.posLo.getD i 0) thr)).getD i 0 =
                    max (c0.posLo.getD i 0) thr := by
                  simp [Array.set!, Array.setIfInBounds, Array.getD, hlt]
                rw [hget]; exact max_le (hpos i hi).1 hthr
              · have hget : (c0.posLo.set! pos (max (c0.posLo.getD pos 0) thr)).getD i 0 =
                    c0.posLo.getD i 0 := by
                  by_cases hiLt : i < c0.posLo.size <;>
                    simp [Array.set!, Array.setIfInBounds, Array.getD, hlt, hiLt, Ne.symm heq]
                rw [hget]; exact (hpos i hi).1
            · simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]; exact (hpos i hi).1
          | false =>
            have hthr : word.getD pos 0 ≤ thr - 1 := by
              have : ¬(thr ≤ word.getD pos 0) := by simpa using hhd
              omega
            simp only [stepFn, ccStepS3, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hc, trivial, trivial, ?_, hz, h5, hnz, hg2, h00, h000, hwi, hex,
              fun _ h => Or.inl h, (fun _ h => h), fun _ h => by cases h⟩
            intro i hi
            refine ⟨(hpos i hi).1, ?_⟩
            by_cases hlt : pos < c0.posHi.size
            · by_cases heq : i = pos
              · subst heq
                have hget : (c0.posHi.set! i (min (c0.posHi.getD i dom.gMax) (thr - 1))).getD i 0 =
                    min (c0.posHi.getD i dom.gMax) (thr - 1) := by
                  simp [Array.set!, Array.setIfInBounds, Array.getD, hlt]
                have hget0 : c0.posHi.getD i dom.gMax = c0.posHi.getD i 0 := by
                  simp [Array.getD, hlt]
                rw [hget, hget0]; exact le_min (hpos i hi).2 hthr
              · have hget : (c0.posHi.set! pos (min (c0.posHi.getD pos dom.gMax) (thr - 1))).getD i 0 =
                    c0.posHi.getD i 0 := by
                  by_cases hiLt : i < c0.posHi.size <;>
                    simp [Array.set!, Array.setIfInBounds, Array.getD, hlt, hiLt, Ne.symm heq]
                rw [hget]; exact (hpos i hi).2
            · simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]; exact (hpos i hi).2
      rcases hstep with ⟨h1, h2, h3, h4, h5s, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ :=
        ih (stepFn c0 (pred, want)) htl h1 (by rw [h2, h3]; exact hg) h4 h5s h6 h7 h8 h9 h10 h11 h12
      refine ⟨r1, r2.trans h2, r3.trans h3, r4, r5, r6, r7, r8, r9, r10, r11, r12, ?_, ?_, ?_⟩
      · intro w hw
        rcases r13 w hw with hmid | ⟨ws, hmem, hwws⟩
        · rcases h13 w hmid with h0 | ⟨ws, heq, hwws⟩
          · exact Or.inl h0
          · exact Or.inr ⟨ws, heq ▸ List.mem_cons_self, hwws⟩
        · exact Or.inr ⟨ws, List.mem_cons_of_mem _ hmem, hwws⟩
      · intro ws hmem w hw
        rcases List.mem_cons.mp hmem with heq | htlMem
        · exact r15 w (h15 ws heq.symm w hw)
        · exact r14 ws htlMem w hw
      · intro w hw; exact r15 w (h14 w hw)
  -- Apply `hFold` to initial state of `compileConstraintsS3`
  let gLo0 := match dom.regime with | .bh => 1 | _ => 0
  let init : CompiledConstraintsS3 := ccInitS3 dom
  have hInitZ : ∀ want, init.reqHasZero = some want →
      evalWordPred .hasZero skMeta.hShell sid word = want := by
    intro want hw
    cases hr : dom.regime with
    | all => simp [init, ccInitS3, hr] at hw
    | bh =>
      simp only [init, ccInitS3, hr, Option.some.injEq] at hw; subst hw
      have hbh : (ofNKDomainSpec dom).regime = .bh := by simp [ofNKDomainSpec, ofNKRegimeKind, hr]
      simpa [hbh, evalWordPred] using hReg
    | z =>
      simp only [init, ccInitS3, hr, Option.some.injEq] at hw; subst hw
      have hz : (ofNKDomainSpec dom).regime = .z := by simp [ofNKDomainSpec, ofNKRegimeKind, hr]
      simpa [hz, evalWordPred] using hReg
  obtain ⟨hc1, hGLo1, hGHi1, hpos1, hz1, h51, hnz1, hg21, h001, h0001, hwi1, hex1,
    hexSrc, hexCov, _⟩ :=
    hFold ob.constraints init hPred rfl (fun i hi => ⟨hElemGe i hi, hElemLe i hi⟩)
      (fun i hi => ⟨by simp [init, ccInitS3, Array.getD, hi]; exact hElemGe i hi,
                    by simp [init, ccInitS3, Array.getD, hi]; exact hElemLe i hi⟩)
      hInitZ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h)
  -- Final tightening checks in `compileConstraintsS3`
  rw [compileConstraintsS3_eq]
  dsimp only
  set c1 := ob.constraints.foldl (ccStepS3 dom sid) (ccInitS3 dom)
  have hPosHiSz : c1.posHi.size = dom.K := by
    have hSzStep : ∀ (L : List (NativeKernel.VoronoiK3.WordPred × Bool))
        (c0 : CompiledConstraintsS3), (L.foldl (ccStepS3 dom sid) c0).posHi.size = c0.posHi.size := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons hd _ ih =>
        intro c0; rcases hd with ⟨p, w⟩; simp only [List.foldl_cons]; rw [ih]
        cases p with
        | hasZero | degS5 | hasNonportZ | br1MaxG2 | noOrd00 | noOrd000 => rfl
        | skInSet _ => dsimp only [ccStepS3]; split_ifs <;> rfl
        | wordInSet _ => cases w <;> rfl
        | posGe _ _ => cases w <;> simp only [ccStepS3, Bool.false_eq_true, ↓reduceIte, Array.set!, Array.size_setIfInBounds]
    exact (hSzStep ob.constraints (ccInitS3 dom)).trans (by simp [ccInitS3])
  set gLo := if c1.reqHasZero == some false then max c1.gLo 1 else c1.gLo
  set gHi := if c1.reqMaxG2 == some true then min c1.gHi 2 else c1.gHi
  have hGBnd : ∀ i < dom.K, gLo ≤ word.getD i 0 ∧ word.getD i 0 ≤ gHi := by
    intro i hi
    have h0 : c1.gLo ≤ word.getD i 0 := by rw [hGLo1]; exact hElemGe i hi
    have h1 : word.getD i 0 ≤ c1.gHi := by rw [hGHi1]; exact hElemLe i hi
    refine ⟨?_, ?_⟩
    · dsimp only [gLo]; split_ifs with hf
      · have hzero := hz1 false (beq_iff_eq.mp hf)
        simp only [evalWordPred, List.contains_eq_mem, decide_eq_false_iff_not] at hzero
        have hlt : i < word.length := by omega
        have hmem : word.getD i 0 ∈ word := by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        have hne : word.getD i 0 ≠ 0 := fun hz => hzero (hz ▸ hmem)
        exact max_le h0 (by omega)
      · exact h0
    · dsimp only [gHi]; split_ifs with ht
      · have h2 := hg21 true (beq_iff_eq.mp ht)
        simp only [evalWordPred, List.all_eq_true, decide_eq_true_eq] at h2
        have hlt : i < word.length := by omega
        have hmem : word.getD i 0 ∈ word := by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        exact le_min h1 (h2 _ hmem)
      · exact h1
  have hGLoLeHi : gLo ≤ gHi := (hGBnd 0 hKPos).1.trans (hGBnd 0 hKPos).2
  set posLo := (List.range dom.K).toArray.map fun i =>
    let x := max gLo (c1.posLo.getD i 0)
    if sk.cSS == 1 && sk.ears.any (fun (_, fm) => fm == i) then max x 1 else x
  set posHi := (List.range dom.K).toArray.map fun i => min gHi (c1.posHi.getD i dom.gMax)
  have hPosBnd : ∀ i < dom.K, posLo.getD i 0 ≤ word.getD i 0 ∧ word.getD i 0 ≤ posHi.getD i 0 := by
    intro i hi
    have hlo : posLo.getD i 0 =
        let x := max gLo (c1.posLo.getD i 0)
        if sk.cSS == 1 && sk.ears.any (fun (_, fm) => fm == i) then max x 1 else x := by
      simp [posLo, Array.getD, hi]
    have hhi : posHi.getD i 0 = min gHi (c1.posHi.getD i dom.gMax) := by
      simp [posHi, Array.getD, hi]
    have hci := hpos1 i hi
    have hgi := hGBnd i hi
    have hhiEq : c1.posHi.getD i dom.gMax = c1.posHi.getD i 0 := by
      simp [Array.getD, hPosHiSz, hi]
    rw [hlo, hhi, hhiEq]
    refine ⟨?_, le_min hgi.2 hci.2⟩
    dsimp only; split_ifs with hear
    · simp only [Bool.and_eq_true, beq_iff_eq] at hear
      have hfm := hEar hear.1 i hear.2
      have hge1 : 1 ≤ word.getD i 0 := of_decide_eq_true (List.all_eq_true.mp hEarTips i hfm)
      exact max_le (max_le hgi.1 hci.1) hge1
    · exact max_le hgi.1 hci.1
  have hBadPos : (NativeKernel.IntStream.anyIdx dom.K fun i =>
      posHi.getD i 0 < posLo.getD i 0) = false := by
    rw [nk_anyIdx_eq_list_any, List.any_eq_false]
    intro i hi; have hiK : i < dom.K := List.mem_range.mp hi
    have hb := hPosBnd i hiK
    simp only [decide_eq_true_eq, not_lt]
    exact hb.1.trans hb.2
  have hBadOrd : ((c1.reqDegS5 == some true && !sk.hShell.any (· == 3)) ||
      (c1.reqNonportZ == some true && !sk.hShell.any (· == 3))) = false := by
    rw [Bool.or_eq_false_iff]; constructor
    · by_cases h5 : (c1.reqDegS5 == some true) = true
      · have he := h51 true (beq_iff_eq.mp h5)
        simp only [evalWordPred, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨i, _, hi3, _⟩ := he
        have hlt : i < sk.hShell.size := by
          by_contra hge
          have h0 : skMeta.hShell.getD i 0 = 0 := by rw [← hH]; simp [Array.getD, hge]
          rw [h0] at hi3; cases hi3
        have hany : sk.hShell.any (· == 3) = true := by
          rw [Array.any_eq_true]; exact ⟨i, hlt, by rw [← hH] at hi3; simp [Array.getD, hlt] at hi3; exact beq_iff_eq.mpr hi3⟩
        simp [hany]
      · simp [h5]
    · by_cases hnz : (c1.reqNonportZ == some true) = true
      · have he := hnz1 true (beq_iff_eq.mp hnz)
        simp only [evalWordPred, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨i, _, hi3, _⟩ := he
        have hlt : i < sk.hShell.size := by
          by_contra hge
          have h0 : skMeta.hShell.getD i 0 = 0 := by rw [← hH]; simp [Array.getD, hge]
          rw [h0] at hi3; cases hi3
        have hany : sk.hShell.any (· == 3) = true := by
          rw [Array.any_eq_true]; exact ⟨i, hlt, by rw [← hH] at hi3; simp [Array.getD, hlt] at hi3; exact beq_iff_eq.mpr hi3⟩
        simp [hany]
      · simp [hnz]
  have hBadZ : ((c1.reqMaxG2 == some false && dom.gMax < 3) ||
      (c1.reqNonportZ == some true && c1.reqHasZero == some false)) = false := by
    rw [Bool.or_eq_false_iff]; constructor
    · by_cases hg : (c1.reqMaxG2 == some false) = true
      · have he := hg21 false (beq_iff_eq.mp hg)
        simp only [evalWordPred, List.all_eq_false] at he
        obtain ⟨x, hx, hxGt⟩ := he
        have hxGt' : 2 < x := by
          have : ¬(x ≤ 2) := by simpa using hxGt
          omega
        have hle : x ≤ dom.gMax := of_decide_eq_true (List.all_eq_true.mp hWMax x hx)
        simp [hg, show ¬(dom.gMax < 3) by omega]
      · simp [hg]
    · by_cases hnz : (c1.reqNonportZ == some true) = true
      · by_cases hz : (c1.reqHasZero == some false) = true
        · have he := hnz1 true (beq_iff_eq.mp hnz)
          have h0 := hz1 false (beq_iff_eq.mp hz)
          simp only [evalWordPred, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at he
          simp only [evalWordPred, List.contains_eq_mem, decide_eq_false_iff_not] at h0
          obtain ⟨i, hi, _, hi0⟩ := he
          have hmem : word.getD i 0 ∈ word := by
            have hlt : i < word.length := List.mem_range.mp hi
            simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          exact absurd (hi0 ▸ hmem) h0
        · simp [hz]
      · simp [hnz]
  cases hwiCase : c1.wordIn with
  | some wi =>
    have hmemWi : word ∈ wi := hwi1 wi hwiCase
    have hmemFilt : word ∈ wi.filter (fun w => !c1.exclWords.contains w) :=
      List.mem_filter.mpr ⟨hmemWi, by
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        exact fun h => hex1 word h rfl⟩
    have hne : (wi.filter (fun w => !c1.exclWords.contains w)).isEmpty = false := by
      cases hf : wi.filter (fun w => !c1.exclWords.contains w) with
      | nil => rw [hf] at hmemFilt; cases hmemFilt
      | cons _ _ => rfl
    simp only [hc1, hGLoLeHi, hBadPos, hBadOrd, hBadZ, hne,
      Bool.or_false, decide_false, not_lt.mpr hGLoLeHi]
    refine ⟨trivial, trivial, hGBnd, hPosBnd, hz1, h51, hnz1, hg21, h001, h0001,
      fun _ hw => by cases hw; exact hmemFilt,
      (fun _ h => by cases h), (fun _ h => by cases h), fun h => by cases h⟩
  | none =>
    simp only [hc1, hGLoLeHi, hBadPos, hBadOrd, hBadZ,
      Bool.or_false, decide_false, not_lt.mpr hGLoLeHi]
    refine ⟨trivial, trivial, hGBnd, hPosBnd, hz1, h51, hnz1, hg21, h001, h0001,
      (fun _ h => by cases h), hex1, ?_, ?_⟩
    · intro w hw
      rcases hexSrc w hw with h0 | ⟨ws, hmem, hwws⟩
      · cases h0
      · exact ⟨ws, List.mem_map.mpr ⟨_, hmem, rfl⟩, hwws⟩
    · intro _ ws hmem w hw
      obtain ⟨⟨p, b⟩, hpmem, heq⟩ := List.mem_map.mp hmem
      cases p <;> simp [ofNKWordPred] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hexCov _ hpmem w hw

/-! ### `evalWordOneTableS3` Soundness -/

private theorem foldl_nx_update_ge (sn : Nat × Nat) (nv : Int) :
    ∀ (nx : List ((Nat × Nat) × Int)),
      let nx' :=
        if nx.any (fun (st, _) => st == sn) then
          nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
        else (sn, nv) :: nx
      (∃ ov', (sn, ov') ∈ nx' ∧ nv ≤ ov') ∧
      (∀ s v, (s, v) ∈ nx → ∃ v', (s, v') ∈ nx' ∧ v ≤ v') := by
  intro nx; dsimp only
  split_ifs with hany
  · have hmem : ∃ ov, (sn, ov) ∈ nx := by
      rw [List.any_eq_true] at hany
      obtain ⟨⟨s, v⟩, hm, hb⟩ := hany
      have hss : s = sn := beq_iff_eq.mp hb; subst hss; exact ⟨v, hm⟩
    constructor
    · obtain ⟨ov, hov⟩ := hmem
      exact ⟨max ov nv, List.mem_map.mpr ⟨(sn, ov), hov, by simp⟩, le_max_right _ _⟩
    · intro s v hsv
      by_cases h : s = sn
      · subst h; exact ⟨max v nv, List.mem_map.mpr ⟨(s, v), hsv, by simp⟩, le_max_left _ _⟩
      · exact ⟨v, List.mem_map.mpr ⟨(s, v), hsv, by simp [h]⟩, le_rfl⟩
  · constructor
    · exact ⟨nv, List.mem_cons_self, le_rfl⟩
    · intro s v hsv; exact ⟨v, List.mem_cons_of_mem _ hsv, le_rfl⟩

/-- Exact soundness of `evalWordOneTableS3`: if a valid cyclic state chain `path`
matches word `w` (`w.length = K`, `0 < K`) and every transition key exists in `transW`,
then `evalWordOneTableS3 ... w = some v` with `v < 0` implies the path's total integer
bound sum is `< 0`. -/
theorem evalWordOneTableS3_sound
    {den : Int} {K : Nat} (hKPos : 0 < K)
    {isZMode : Bool} {modeId gMax : Nat}
    {faceB bndB : Array Int}
    {fixedTm : TermSpecS3} {states : List (Nat × Nat)}
    {nodeW : Array (Array (Option TermSpecS3))}
    {transW : Array (NativeKernel.VoronoiK2.K2Map (Array Int) TermSpecS3)}
    {w : List Nat} (hWLen : w.length = K)
    (path : Nat → Nat × Nat)
    (hStart : path 0 ∈ states)
    (hFst : ∀ t < K, (path t).1 = w.getD t 0)
    (hNext : ∀ t < K, path ((t + 1) % K) ∈ nextStatesS3 isZMode modeId gMax (path t))
    (tTm : Nat → TermSpecS3)
    (hEdge : ∀ t < K,
      (transW.getD t (NativeKernel.VoronoiK2.K2Map.empty 4)).find?
        #[Int.ofNat (path t).1, Int.ofNat (path t).2,
          Int.ofNat (path ((t + 1) % K)).1, Int.ofNat (path ((t + 1) % K)).2] = some (tTm t))
    {v : Int}
    (hEval : evalWordOneTableS3 den K isZMode modeId gMax faceB bndB fixedTm
      states nodeW transW w = some v)
    (hNeg : v < 0) :
    let nwAt (i g : Nat) : Int :=
      match (nodeW.getD i #[]).getD g none with
      | some tm => evalTermS3 den faceB bndB tm
      | none => 0
    evalTermS3 den faceB bndB fixedTm +
      ((List.range K).map fun t => nwAt t (w.getD t 0) + evalTermS3 den faceB bndB (tTm t)).sum < 0 := by
  intro nwAt
  let fv := evalTermS3 den faceB bndB fixedTm
  let wArr := w.toArray
  have hwa : ∀ t < K, wArr.getD t 0 = w.getD t 0 := fun t ht => by
    simp [wArr, Array.getD, List.getD, show t < w.length by omega]
  let partialSum (m : Nat) : Int :=
    fv + nwAt 0 (w.getD 0 0) +
      ((List.range m).map fun t =>
        evalTermS3 den faceB bndB (tTm t) + nwAt (t + 1) (w.getD (t + 1) 0)).sum
  -- One step helper: preserves existence of a dominating pair in `nxt`
  have hStepDom : ∀ (i : Nat) (hi : i < K - 1) (cur : List ((Nat × Nat) × Int)) (val : Int),
      (path i, val) ∈ cur →
      let gn := wArr.getD (i + 1) 0
      let twI := transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)
      let nwN := nwAt (i + 1) gn
      ∃ val',
        (path (i + 1), val') ∈ cur.foldl (fun nxt (sc, vl) =>
          (nextStatesS3 isZMode modeId gMax sc).foldl (fun nx sn =>
            if sn.1 != gn then nx
            else
              let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
              match twI.find? key with
              | none => nx
              | some tm =>
                let nv := vl + evalTermS3 den faceB bndB tm + nwN
                if nx.any (fun (st, _) => st == sn) then
                  nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
                else (sn, nv) :: nx) nxt) [] ∧
        val + evalTermS3 den faceB bndB (tTm i) + nwAt (i + 1) (w.getD (i + 1) 0) ≤ val' := by
    intro i hi cur val hmem
    dsimp only
    have hgn : wArr.getD (i + 1) 0 = w.getD (i + 1) 0 := hwa (i + 1) (by omega)
    have hMod : (i + 1) % K = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hMono : ∀ (sc : Nat × Nat) (vl : Int) (L : List (Nat × Nat))
        (nx0 : List ((Nat × Nat) × Int)) (s : Nat × Nat) (u : Int),
        (s, u) ∈ nx0 →
        ∃ u', (s, u') ∈ L.foldl (fun nx sn =>
          if sn.1 != wArr.getD (i + 1) 0 then nx
          else
            let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
            match (transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)).find? key with
            | none => nx
            | some tm =>
              let nv := vl + evalTermS3 den faceB bndB tm + nwAt (i + 1) (wArr.getD (i + 1) 0)
              if nx.any (fun (st, _) => st == sn) then
                nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
              else (sn, nv) :: nx) nx0 ∧ u ≤ u' := by
      intro sc vl L; induction L with
      | nil => intro nx0 s u hs; exact ⟨u, hs, le_rfl⟩
      | cons sn rest ih =>
        intro nx0 s u hs; simp only [List.foldl_cons]
        by_cases hne : (sn.1 != wArr.getD (i + 1) 0) = true
        · simp only [hne, ↓reduceIte]; exact ih nx0 s u hs
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases (transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)).find? _ with
          | none => exact ih nx0 s u hs
          | some tm =>
            obtain ⟨u1, hu1, hle1⟩ := (foldl_nx_update_ge sn _ nx0).2 s u hs
            obtain ⟨u2, hu2, hle2⟩ := ih _ s u1 hu1
            exact ⟨u2, hu2, hle1.trans hle2⟩
    have hHit : ∀ (sc : Nat × Nat) (vl : Int) (L : List (Nat × Nat))
        (nx0 : List ((Nat × Nat) × Int)),
        path (i + 1) ∈ L → sc = path i →
        ∃ u', (path (i + 1), u') ∈ L.foldl (fun nx sn =>
          if sn.1 != wArr.getD (i + 1) 0 then nx
          else
            let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
            match (transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)).find? key with
            | none => nx
            | some tm =>
              let nv := vl + evalTermS3 den faceB bndB tm + nwAt (i + 1) (wArr.getD (i + 1) 0)
              if nx.any (fun (st, _) => st == sn) then
                nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
              else (sn, nv) :: nx) nx0 ∧
          vl + evalTermS3 den faceB bndB (tTm i) + nwAt (i + 1) (w.getD (i + 1) 0) ≤ u' := by
      intro sc vl L; induction L with
      | nil => intro _ hm _; cases hm
      | cons sn rest ih =>
        intro nx0 hm hsc; subst hsc; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hne : ((path (i + 1)).1 != wArr.getD (i + 1) 0) = false := by
            rw [hgn, hFst (i + 1) (by omega)]; simp
          have hf := hEdge i (by omega); rw [hMod] at hf
          have hne' : ((path (i + 1)).1 != wArr.getD (i + 1) 0) = false := hne
          rw [hne']
          simp only [Bool.false_eq_true, ↓reduceIte, hf]
          obtain ⟨u1, hu1, hle1⟩ := (foldl_nx_update_ge (path (i + 1)) _ nx0).1
          obtain ⟨u2, hu2, hle2⟩ := hMono (path i) vl rest _ (path (i + 1)) u1 hu1
          refine ⟨u2, hu2, ?_⟩
          rw [← hgn]; exact hle1.trans hle2
        · by_cases hne : (sn.1 != wArr.getD (i + 1) 0) = true
          · simp only [hne, ↓reduceIte]; exact ih nx0 hrest rfl
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
            cases (transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)).find? _ with
            | none => exact ih nx0 hrest rfl
            | some tm => exact ih _ hrest rfl
    have hOuterMono : ∀ (C : List ((Nat × Nat) × Int)) (nx0 : List ((Nat × Nat) × Int))
        (s : Nat × Nat) (u : Int), (s, u) ∈ nx0 →
        ∃ u', (s, u') ∈ C.foldl (fun nxt (sc, vl) =>
          (nextStatesS3 isZMode modeId gMax sc).foldl (fun nx sn =>
            if sn.1 != wArr.getD (i + 1) 0 then nx
            else
              let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
              match (transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)).find? key with
              | none => nx
              | some tm =>
                let nv := vl + evalTermS3 den faceB bndB tm + nwAt (i + 1) (wArr.getD (i + 1) 0)
                if nx.any (fun (st, _) => st == sn) then
                  nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
                else (sn, nv) :: nx) nxt) nx0 ∧ u ≤ u' := by
      intro C; induction C with
      | nil => intro nx0 s u hs; exact ⟨u, hs, le_rfl⟩
      | cons hd rest ih =>
        intro nx0 s u hs; rcases hd with ⟨sc, vl⟩; simp only [List.foldl_cons]
        obtain ⟨u1, hu1, hle1⟩ := hMono sc vl _ nx0 s u hs
        obtain ⟨u2, hu2, hle2⟩ := ih _ s u1 hu1
        exact ⟨u2, hu2, hle1.trans hle2⟩
    have hOuter : ∀ (C : List ((Nat × Nat) × Int)) (nx0 : List ((Nat × Nat) × Int)),
        (path i, val) ∈ C →
        ∃ u', (path (i + 1), u') ∈ C.foldl (fun nxt (sc, vl) =>
          (nextStatesS3 isZMode modeId gMax sc).foldl (fun nx sn =>
            if sn.1 != wArr.getD (i + 1) 0 then nx
            else
              let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
              match (transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)).find? key with
              | none => nx
              | some tm =>
                let nv := vl + evalTermS3 den faceB bndB tm + nwAt (i + 1) (wArr.getD (i + 1) 0)
                if nx.any (fun (st, _) => st == sn) then
                  nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
                else (sn, nv) :: nx) nxt) nx0 ∧
          val + evalTermS3 den faceB bndB (tTm i) + nwAt (i + 1) (w.getD (i + 1) 0) ≤ u' := by
      intro C; induction C with
      | nil => intro _ hm; cases hm
      | cons hd rest ih =>
        intro nx0 hm; rcases hd with ⟨sc, vl⟩; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with heq | hrest
        · cases heq
          have hn := hNext i (by omega); rw [hMod] at hn
          obtain ⟨u1, hu1, hle1⟩ := hHit (path i) val _ nx0 hn rfl
          obtain ⟨u2, hu2, hle2⟩ := hOuterMono rest _ (path (i + 1)) u1 hu1
          exact ⟨u2, hu2, hle1.trans hle2⟩
        · exact ih _ hrest
    exact hOuter cur [] hmem
  -- Fold monotonicity for `Option Int` max
  have hOptMaxMono : ∀ (s0 : Nat × Nat) (L : List ((Nat × Nat) × Int)) (a0 : Option Int) (x : Int),
      a0 = some x → ∃ y, L.foldl (fun a2 (sc, vl) =>
        match (transW.getD (K - 1) (NativeKernel.VoronoiK2.K2Map.empty 4)).find?
            #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat s0.1, Int.ofNat s0.2] with
        | none => a2
        | some tm =>
          let tot := vl + evalTermS3 den faceB bndB tm
          match a2 with | none => some tot | some ov => some (max ov tot)) a0 = some y ∧ x ≤ y := by
    intro s0 L; induction L with
    | nil => intro _ x ha; exact ⟨x, ha, le_rfl⟩
    | cons hd rest ih =>
      intro a0 x ha; rcases hd with ⟨sc, vl⟩; simp only [List.foldl_cons]
      cases (transW.getD (K - 1) (NativeKernel.VoronoiK2.K2Map.empty 4)).find? _ with
      | none => exact ih a0 x ha
      | some tm =>
        subst ha; dsimp only
        obtain ⟨y, hy, hle⟩ := ih _ (max x (vl + evalTermS3 den faceB bndB tm)) rfl
        exact ⟨y, hy, (le_max_left _ _).trans hle⟩
  have hOptHit : ∀ (s0 : Nat × Nat) (L : List ((Nat × Nat) × Int)) (a0 : Option Int) (val : Int),
      s0 = path 0 → (path (K - 1), val) ∈ L →
      ∃ y, L.foldl (fun a2 (sc, vl) =>
        match (transW.getD (K - 1) (NativeKernel.VoronoiK2.K2Map.empty 4)).find?
            #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat s0.1, Int.ofNat s0.2] with
        | none => a2
        | some tm =>
          let tot := vl + evalTermS3 den faceB bndB tm
          match a2 with | none => some tot | some ov => some (max ov tot)) a0 = some y ∧
        val + evalTermS3 den faceB bndB (tTm (K - 1)) ≤ y := by
    intro s0 L; induction L with
    | nil => intro _ _ _ hm; cases hm
    | cons hd rest ih =>
      intro a0 val hs0 hm; rcases hd with ⟨sc, vl⟩; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with heq | hrest
      · cases heq; subst hs0
        have hf := hEdge (K - 1) (by omega)
        have hMod : (K - 1 + 1) % K = 0 := by rw [show K - 1 + 1 = K by omega, Nat.mod_self]
        rw [hMod] at hf; simp only [hf]
        cases a0 with
        | none => exact hOptMaxMono (path 0) rest _ _ rfl
        | some ov =>
          obtain ⟨y, hy, hle⟩ := hOptMaxMono (path 0) rest _
            (max ov (val + evalTermS3 den faceB bndB (tTm (K - 1)))) rfl
          exact ⟨y, hy, (le_max_right _ _).trans hle⟩
      · exact ih _ val hs0 hrest
  -- Show `evalWordOneTableS3` dominates `partialSum (K - 1) + evalTermS3 (tTm (K - 1))`
  let stepAll (s0 : Nat × Nat) (a0 : Option Int) : Option Int :=
    if s0.1 != wArr.getD 0 0 then a0
    else
      let cur0 : List ((Nat × Nat) × Int) := [(s0, fv + nwAt 0 (wArr.getD 0 0))]
      let curFin := (List.range (K - 1)).foldl (fun cur i =>
        let gn := wArr.getD (i + 1) 0
        let twI := transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)
        let nwN := nwAt (i + 1) gn
        cur.foldl (fun nxt (sc, vl) =>
          (nextStatesS3 isZMode modeId gMax sc).foldl (fun nx sn =>
            if sn.1 != gn then nx
            else
              let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
              match twI.find? key with
              | none => nx
              | some tm =>
                let nv := vl + evalTermS3 den faceB bndB tm + nwN
                if nx.any (fun (st, _) => st == sn) then
                  nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
                else (sn, nv) :: nx) nxt) []) cur0
      curFin.foldl (fun a2 (sc, vl) =>
        match (transW.getD (K - 1) (NativeKernel.VoronoiK2.K2Map.empty 4)).find?
            #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat s0.1, Int.ofNat s0.2] with
        | none => a2
        | some tm =>
          let tot := vl + evalTermS3 den faceB bndB tm
          match a2 with | none => some tot | some ov => some (max ov tot)) a0
  have hStepMono : ∀ (s0 : Nat × Nat) (a0 : Option Int) (x : Int),
      a0 = some x → ∃ y, stepAll s0 a0 = some y ∧ x ≤ y := by
    intro s0 a0 x ha; unfold stepAll; split_ifs
    · exact ⟨x, ha, le_rfl⟩
    · exact hOptMaxMono s0 _ a0 x ha
  have hOuterAcc : ∀ (S0 : List (Nat × Nat)) (a0 : Option Int),
      path 0 ∈ S0 →
      ∃ y, S0.foldl (fun a s0 => stepAll s0 a) a0 = some y ∧
        partialSum (K - 1) + evalTermS3 den faceB bndB (tTm (K - 1)) ≤ y := by
    have hRun : ∀ (m : Nat), m ≤ K - 1 →
        ∃ val, (path m, val) ∈ (List.range m).foldl (fun cur i =>
          let gn := wArr.getD (i + 1) 0
          let twI := transW.getD i (NativeKernel.VoronoiK2.K2Map.empty 4)
          let nwN := nwAt (i + 1) gn
          cur.foldl (fun nxt (sc, vl) =>
            (nextStatesS3 isZMode modeId gMax sc).foldl (fun nx sn =>
              if sn.1 != gn then nx
              else
                let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
                match twI.find? key with
                | none => nx
                | some tm =>
                  let nv := vl + evalTermS3 den faceB bndB tm + nwN
                  if nx.any (fun (st, _) => st == sn) then
                    nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
                  else (sn, nv) :: nx) nxt) [])
          [(path 0, fv + nwAt 0 (wArr.getD 0 0))] ∧ partialSum m ≤ val := by
      intro m; induction m with
      | zero =>
        intro _
        exact ⟨fv + nwAt 0 (w.getD 0 0), by simp [hwa 0 hKPos], by simp [partialSum]⟩
      | succ m ih =>
        intro hm
        obtain ⟨val, hmem, hle⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨val', hmem', hle'⟩ := hStepDom m (by omega) _ val hmem
        refine ⟨val', hmem', ?_⟩
        dsimp only [partialSum] at hle ⊢
        rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        omega
    have hFoldMono : ∀ (S0 : List (Nat × Nat)) (a0 : Option Int) (x : Int),
        a0 = some x → ∃ y, S0.foldl (fun a s0 => stepAll s0 a) a0 = some y ∧ x ≤ y := by
      intro S0; induction S0 with
      | nil => intro _ x ha; exact ⟨x, ha, le_rfl⟩
      | cons s _ ih =>
        intro a0 x ha; simp only [List.foldl_cons]
        obtain ⟨y1, hy1, h1⟩ := hStepMono s a0 x ha
        obtain ⟨y2, hy2, h2⟩ := ih _ y1 hy1
        exact ⟨y2, hy2, h1.trans h2⟩
    intro S0; induction S0 with
    | nil => intro _ hm; cases hm
    | cons s rest ih =>
      intro a0 hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · obtain ⟨valFin, hmemFin, hleFin⟩ := hRun (K - 1) le_rfl
        have hne0 : ((path 0).1 != wArr.getD 0 0) = false := by
          rw [hwa 0 hKPos, hFst 0 hKPos]; simp
        have hhit : ∃ y1, stepAll (path 0) a0 = some y1 ∧
            valFin + evalTermS3 den faceB bndB (tTm (K - 1)) ≤ y1 := by
          unfold stepAll; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          exact hOptHit (path 0) _ a0 valFin rfl hmemFin
        obtain ⟨y1, hy1, h1⟩ := hhit
        obtain ⟨y2, hy2, h2⟩ := hFoldMono rest _ y1 hy1
        exact ⟨y2, hy2, by omega⟩
      · exact ih _ hrest
  obtain ⟨y, hy, hleY⟩ := hOuterAcc states none hStart
  have hEvalEq : evalWordOneTableS3 den K isZMode modeId gMax faceB bndB fixedTm
      states nodeW transW w = states.foldl (fun a s0 => stepAll s0 a) none := rfl
  rw [hEvalEq] at hEval; rw [hy] at hEval; cases hEval
  -- Rearrange `partialSum (K - 1) + evalTermS3 (tTm (K - 1))` into cyclic sum
  have hSumEq :
      evalTermS3 den faceB bndB fixedTm +
        ((List.range K).map fun t => nwAt t (w.getD t 0) + evalTermS3 den faceB bndB (tTm t)).sum =
      partialSum (K - 1) + evalTermS3 den faceB bndB (tTm (K - 1)) := by
    have aux : ∀ n : Nat,
        ((List.range (n + 1)).map fun t => nwAt t (w.getD t 0) + evalTermS3 den faceB bndB (tTm t)).sum =
        nwAt 0 (w.getD 0 0) +
          ((List.range n).map fun t => evalTermS3 den faceB bndB (tTm t) + nwAt (t + 1) (w.getD (t + 1) 0)).sum +
          evalTermS3 den faceB bndB (tTm n) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, ih]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
        omega
    have hk : K = (K - 1) + 1 := by omega
    have hA := aux (K - 1); rw [← hk] at hA
    dsimp only [partialSum, fv]; linarith
  omega

/-! ## Section 4: `checkOneLeafSidS3` & `checkK3Schema3BundleFromArray` Soundness -/

/-- Outcome extracted from `checkOneLeafSidS3 ... = some (true, memo1)` for any
word `word` satisfying `wordInObligation dom skMeta sid word ob = true`. -/
inductive Schema3SidOutcome
    (bun : DPBundleS3) (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : SkelS3) (sid : Nat) (word : List Nat)
    (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)) : Prop where
  | ofWordIn
      (hNotEar : sk.cSS ≠ 1)
      (faceB bndB : Array Int) (pool : K2PoolS3)
      (hFB : faceB.size = pool.fList.size) (hBB : bndB.size = pool.bList.size)
      (hFCert : ∀ (i : Nat) (hi : i < pool.fList.size),
        K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi)))
          (faceB.getD i 0))
      (hBCert : ∀ (j : Nat) (hj : j < pool.bList.size),
        K2BoundaryCert
          (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
          (bndB.getD j 0))
      (tb : BndTableS3) (bid : Nat)
      (df : NativeKernel.VoronoiK3.PriceTableDiff)
      (mt : NativeKernel.VoronoiK3.MotherPriceTable)
      (hMem : (tb, bid, df, mt) ∈ resolved)
      (isZMode : Bool)
      (v : Int) (hvNeg : v < 0)
      (hEval :
        ∃ pl' : K2PoolS3,
          let res := buildDPGraphS3 sk dom.gMax isZMode
            { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
              coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 4,
                       NativeKernel.VoronoiK2.K2Map.empty 4,
                       NativeKernel.VoronoiK2.K2Map.empty 4⟩,
              pool := pl' }
          evalWordOneTableS3 bun.den dom.K isZMode tb.modeId dom.gMax faceB bndB
            res.1 res.2.1 res.2.2.1 res.2.2.2.1 word = some v)
  | ofBucketedDP
      (faceB bndB : Array Int) (pool : K2PoolS3)
      (hFB : faceB.size = pool.fList.size) (hBB : bndB.size = pool.bList.size)
      (hFCert : ∀ (i : Nat) (hi : i < pool.fList.size),
        K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi)))
          (faceB.getD i 0))
      (hBCert : ∀ (j : Nat) (hj : j < pool.bList.size),
        K2BoundaryCert
          (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
          (bndB.getD j 0))
      (dpCert : NativeKernel.VoronoiK3.FixedSkeletonDPCert)
      (hDen : dpCert.den = bun.den)
      (hK : dpCert.K = dom.K)
      (hKT : dpCert.kTables = resolved.length)
      (hFBRef : dpCert.faceBounds = faceB) (hBBRef : dpCert.bndBounds = bndB)
      (hChk : checkFixedSkeletonDP (trFixedSkeletonDPCert dpCert) = true)
      (isEar : Bool) (fu : Nat)
      (hFilt : WordMatchesDPFilter (trFixedSkeletonDPCert dpCert).filter
        (if isEar then rotateWordLeft fu word else word) none)

private theorem rotateWordLeft_inj_of_len {fu K : Nat} (hK : 0 < K)
    {a b : List Nat} (ha : a.length = K) (hb : b.length = K)
    (heq : rotateWordLeft fu a = rotateWordLeft fu b) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hiA hiB
  let t := (i + K - fu % K) % K
  have ht : t < K := Nat.mod_lt _ hK
  have hmod : (fu + t) % K = i := by
    have hfLt : fu % K < K := Nat.mod_lt _ hK
    have hdm : (fu / K) * K + fu % K = fu := by rw [Nat.mul_comm]; exact Nat.div_add_mod fu K
    dsimp only [t]
    rw [Nat.add_mod_mod, show fu + (i + K - fu % K) = i + (fu / K + 1) * K by
          rw [Nat.add_mul, Nat.one_mul]; omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hget := congrArg (fun l => l.getD t 0) heq
  rw [rotateWordLeft_getD fu a (by omega), rotateWordLeft_getD fu b (by omega),
      ha, hb, hmod] at hget
  simpa [List.getD, hiA, hiB] using hget

private theorem rotateWordLeft_array_eq (fu : Nat) {K : Nat} {w : List Nat} (hw : w.length = K) :
    ((List.range K).map fun t => w.toArray.getD ((fu + t) % K) 0) = rotateWordLeft fu w := by
  unfold rotateWordLeft; rw [hw]
  apply List.map_congr_left; intro t _
  have hlt : (fu + t) % K < K := by
    have : 0 < K := by cases K with | zero => simp [hw] at * | succ _ => omega
    exact Nat.mod_lt _ this
  simp [Array.getD, List.getD, hw, hlt]

private theorem wordMatchesDPFilter_of_compiled
    {dom : NativeKernel.VoronoiK3.DomainSpec} {sk : SkelS3} {skMeta : SkelMeta}
    {sid : Nat} {word : List Nat} {ob : NativeKernel.VoronoiK3.LeafObligation}
    (hwin : wordInObligation (ofNKDomainSpec dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (hH : sk.hShell = skMeta.hShell)
    (hEar : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hKPos : 0 < dom.K)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 dom sk sid ob.constraints).exclWords, w.length = dom.K)
    (fu : Nat) (isRot : Bool) :
    let cs := compileConstraintsS3 dom sk sid ob.constraints
    let wExec := if isRot then rotateWordLeft fu word else word
    let posLoArr := if isRot then (Array.ofFn fun t : Fin dom.K => cs.posLo.getD ((fu + t.val) % dom.K) 0) else cs.posLo
    let posHiArr := if isRot then (Array.ofFn fun t : Fin dom.K => cs.posHi.getD ((fu + t.val) % dom.K) dom.gMax) else cs.posHi
    let isOrdArr := if isRot then (Array.ofFn fun t : Fin dom.K => sk.hShell.getD ((fu + t.val) % dom.K) 0 == 3) else sk.hShell.map (· == 3)
    let exclL := if isRot then cs.exclWords.map (fun w => (List.range dom.K).map fun t => w.toArray.getD ((fu + t) % dom.K) 0) else cs.exclWords
    let spec : DPFilterSpec := {
      K := dom.K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
      c2Flag := false, e1Flag := false, psiMode := .off,
      posLo := posLoArr, posHi := posHiArr, isOrd := isOrdArr,
      earFu := if isRot then [0] else [],
      earFm := if isRot then [] else [],
      reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
      reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
      exclWords := exclL
    }
    WordMatchesDPFilter spec wExec none := by
  intro cs wExec posLoArr posHiArr isOrdArr exclL spec
  obtain ⟨_, hWLen, hWSum, _, _, _, _, _⟩ := wordInObligation_props hwin
  have hWLenD : word.length = dom.K := by simpa [ofNKDomainSpec] using hWLen
  have hWSumD : word.sum = dom.B := by simpa [ofNKDomainSpec] using hWSum
  obtain ⟨_, _, hGB, hPB, hz, h5, hnz, hg2, h00, h000, _, hExNe, _, _⟩ :=
    compileConstraintsS3_sound hwin hKPos hH hEar
  have hPosSz : cs.posLo.size = dom.K ∧ cs.posHi.size = dom.K := by
    dsimp only [cs]; rw [compileConstraintsS3_eq]
    dsimp only; cases (ob.constraints.foldl (ccStepS3 dom sid) (ccInitS3 dom)).wordIn <;> simp
  have hShift : ∀ i < dom.K, (fu + i) % dom.K < dom.K := fun _ _ => Nat.mod_lt _ hKPos
  have hInv : ∀ i < dom.K,
      (if isRot then (fu + i) % dom.K else i) < dom.K := fun i hi => by
    cases isRot <;> [exact hi; exact hShift i hi]
  have hWGet : ∀ i < dom.K,
      wExec.getD i 0 = word.getD (if isRot then (fu + i) % dom.K else i) 0 := fun i hi => by
    cases isRot
    · rfl
    · simp only [wExec, ↓reduceIte, rotateWordLeft_getD fu word (by rw [hWLenD]; exact hi), hWLenD]
  have hIsOrdAt : ∀ i < dom.K,
      isOrdArr.getD i false = (skMeta.hShell.getD (if isRot then (fu + i) % dom.K else i) 0 == 3) := by
    intro i hi; cases isRot
    · simp only [isOrdArr, Bool.false_eq_true, ↓reduceIte, hH, Array.getD_eq_getD_getElem?,
        Array.getElem?_map]
      cases skMeta.hShell[i]? <;> rfl
    · simp [isOrdArr, Array.getD, hi, hH]
  have hSurj : ∀ j < dom.K, ∃ i < dom.K, (fu + i) % dom.K = j := fun j hj => by
    refine ⟨(j + dom.K - fu % dom.K) % dom.K, Nat.mod_lt _ hKPos, ?_⟩
    have hfLt : fu % dom.K < dom.K := Nat.mod_lt _ hKPos
    have hdm : (fu / dom.K) * dom.K + fu % dom.K = fu := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod fu dom.K
    rw [Nat.add_mod_mod, show fu + (j + dom.K - fu % dom.K) = j + (fu / dom.K + 1) * dom.K by
          rw [Nat.add_mul, Nat.one_mul]; omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hExecLen : wExec.length = dom.K := by
    cases isRot <;> simp [wExec, rotateWordLeft_length, hWLenD]
  have hExecSum : wExec.sum = dom.B := by
    cases isRot <;> simp [wExec, rotateWordLeft_sum, hWSumD]
  have hExecMem : ∀ x, x ∈ wExec ↔ x ∈ word := fun x => by
    cases isRot <;> simp [wExec, rotateWordLeft_mem_iff]
  have hGetD_of_lt : ∀ (A : Array Nat) (idx d1 d2 : Nat), idx < A.size →
      A.getD idx d1 = A.getD idx d2 := fun A idx d1 d2 h => by simp [Array.getD, h]
  have hGet1 : ∀ (L : List Nat) (k : Nat), k < L.length → L.getD k 1 = L.getD k 0 := fun L k hk => by
    simp [List.getD, hk]
  have hAdd : ∀ i m, ((fu + i) % dom.K + m) % dom.K = (fu + (i + m) % dom.K) % dom.K := fun i m => by
    rw [Nat.mod_add_mod, show fu + i + m = fu + (i + m) by omega, Nat.add_mod_mod]
  refine {
    hLen := hExecLen
    hPos := fun i hi => ?_
    hCapAndSum := ⟨rfl, hExecSum⟩
    hReqHasZero := fun want hw => ?_
    hReqDegS5 := fun want hw => ?_
    hReqNonportZ := fun want hw => ?_
    hReqMaxG2 := fun want hw => ?_
    hReqNoOrd00 := fun want hw => ?_
    hReqNoOrd000 := fun want hw => ?_
    hExcl := fun w hw => ?_
  }
  · have hj := hInv i hi
    have hlo : posLoArr.getD i spec.gLo ≤ wExec.getD i 0 := by
      rw [hWGet i hi]
      cases isRot
      · change cs.posLo.getD i spec.gLo ≤ word.getD i 0
        rw [hGetD_of_lt cs.posLo i spec.gLo 0 (by rw [hPosSz.1]; exact hi)]
        exact (hPB i hi).1
      · change (Array.ofFn fun t : Fin dom.K => cs.posLo.getD ((fu + t.val) % dom.K) 0).getD i spec.gLo ≤ _
        have : (Array.ofFn fun t : Fin dom.K => cs.posLo.getD ((fu + t.val) % dom.K) 0).getD i spec.gLo =
            cs.posLo.getD ((fu + i) % dom.K) 0 := by
          rw [Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi),
              Option.getD_some, Array.getElem_ofFn]
        rw [this]; exact (hPB _ (hShift i hi)).1
    have hhi : wExec.getD i 0 ≤ posHiArr.getD i spec.gHi := by
      rw [hWGet i hi]
      cases isRot
      · change word.getD i 0 ≤ cs.posHi.getD i spec.gHi
        rw [hGetD_of_lt cs.posHi i spec.gHi 0 (by rw [hPosSz.2]; exact hi)]
        exact (hPB i hi).2
      · change _ ≤ (Array.ofFn fun t : Fin dom.K => cs.posHi.getD ((fu + t.val) % dom.K) dom.gMax).getD i spec.gHi
        have : (Array.ofFn fun t : Fin dom.K => cs.posHi.getD ((fu + t.val) % dom.K) dom.gMax).getD i spec.gHi =
            cs.posHi.getD ((fu + i) % dom.K) dom.gMax := by
          rw [Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi),
              Option.getD_some, Array.getElem_ofFn]
        rw [this, hGetD_of_lt cs.posHi _ dom.gMax 0 (by rw [hPosSz.2]; exact hShift i hi)]
        exact (hPB _ (hShift i hi)).2
    have hg := hGB (if isRot then (fu + i) % dom.K else i) hj
    rw [← hWGet i hi] at hg
    unfold k301PosAllowed
    have hNotBad : (!(wExec.getD i 0 == 0 && spec.reqNonportZ == some false && isOrdArr.getD i false)) = true := by
      by_cases hreq : cs.reqNonportZ = some false
      · by_cases hord : isOrdArr.getD i false = true
        · have he := hnz false hreq
          simp only [evalWordPred, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and] at he
          have h3 : skMeta.hShell.getD (if isRot then (fu + i) % dom.K else i) 0 = 3 := by
            have := hIsOrdAt i hi; rw [hord] at this; exact beq_iff_eq.mp this.symm
          have hne0 := he _ (List.mem_range.mpr (by rw [hWLenD]; exact hj))
          have hnot0 : wExec.getD i 0 ≠ 0 := by rw [hWGet i hi]; exact fun h0 => hne0 h3 h0
          rw [beq_false_of_ne hnot0]; rfl
        · rw [Bool.eq_false_iff.mpr hord]; simp
      · rw [show spec.reqNonportZ = cs.reqNonportZ from rfl, beq_false_of_ne hreq]; simp
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hg.1, hg.2⟩, hlo⟩, hhi⟩, hNotBad⟩
  · have he := hz want hw
    have hZ : (∃ i < dom.K, wExec.getD i 0 = 0) ↔ (0 ∈ wExec) := by
      constructor
      · rintro ⟨i, hi, h0⟩
        have hlt : i < wExec.length := by omega
        rw [← h0]; simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      · intro hm
        obtain ⟨i, hi, hi0⟩ := List.getElem_of_mem hm
        exact ⟨i, by omega, by simp [List.getD, hi, hi0]⟩
    rw [show spec.K = dom.K from rfl, hZ, hExecMem]
    simp only [evalWordPred, List.contains_eq_mem] at he
    cases want
    · simp only [Bool.false_eq_true, iff_false]
      exact decide_eq_false_iff_not.mp he
    · simp only [iff_true]
      exact decide_eq_true_eq.mp he
  · have he := h5 want hw
    simp only [evalWordPred, hWLenD] at he
    have hEq : (∃ i < dom.K, isOrdArr.getD i false = true ∧ wExec.getD i 0 = 1) ↔
        ((List.range dom.K).any fun i => skMeta.hShell.getD i 0 == 3 && word.getD i 0 == 1) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, ho, hg⟩
        have h3 := hIsOrdAt i hi; rw [ho] at h3
        exact ⟨_, hInv i hi, beq_iff_eq.mp h3.symm, by rw [← hWGet i hi]; exact hg⟩
      · rintro ⟨j, hj, ho, hg⟩
        cases isRot
        · exact ⟨j, hj, by rw [hIsOrdAt j hj]; simp [ho], by rw [hWGet j hj]; exact hg⟩
        · obtain ⟨i, hi, hmod⟩ := hSurj j hj
          refine ⟨i, hi, ?_, ?_⟩
          · rw [hIsOrdAt i hi]; simp only [↓reduceIte, hmod, ho]; rfl
          · rw [hWGet i hi]; simp only [↓reduceIte, hmod]; exact hg
    rw [show spec.K = dom.K from rfl, hEq, he]
  · have he := hnz want hw
    simp only [evalWordPred, hWLenD] at he
    have hEq : (∃ i < dom.K, isOrdArr.getD i false = true ∧ wExec.getD i 0 = 0) ↔
        ((List.range dom.K).any fun i => skMeta.hShell.getD i 0 == 3 && word.getD i 0 == 0) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, ho, hg⟩
        have h3 := hIsOrdAt i hi; rw [ho] at h3
        exact ⟨_, hInv i hi, beq_iff_eq.mp h3.symm, by rw [← hWGet i hi]; exact hg⟩
      · rintro ⟨j, hj, ho, hg⟩
        cases isRot
        · exact ⟨j, hj, by rw [hIsOrdAt j hj]; simp [ho], by rw [hWGet j hj]; exact hg⟩
        · obtain ⟨i, hi, hmod⟩ := hSurj j hj
          refine ⟨i, hi, ?_, ?_⟩
          · rw [hIsOrdAt i hi]; simp only [↓reduceIte, hmod, ho]; rfl
          · rw [hWGet i hi]; simp only [↓reduceIte, hmod]; exact hg
    rw [show spec.K = dom.K from rfl, hEq, he]
  · have he := hg2 want hw
    simp only [evalWordPred] at he
    have hEq : (∀ i < dom.K, wExec.getD i 0 ≤ 2) ↔ (word.all fun g => g ≤ 2) = true := by
      rw [List.all_eq_true]
      constructor
      · intro h x hx
        have hxw : x ∈ wExec := (hExecMem x).mpr hx
        obtain ⟨i, hi, hi0⟩ := List.getElem_of_mem hxw
        exact decide_eq_true (by simpa [List.getD, hi, hi0] using h i (by omega))
      · intro h i hi
        have hlt : i < wExec.length := by omega
        have hmem : wExec.getD i 0 ∈ word := (hExecMem _).mp (by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt)
        exact of_decide_eq_true (h _ hmem)
    rw [show spec.K = dom.K from rfl, hEq, he]
  · have he := h00 want hw
    have hKNe : (dom.K == 0) = false := beq_false_of_ne (by omega)
    simp only [evalWordPred, hWLenD, hKNe, Bool.false_eq_true, ↓reduceIte] at he
    have hEx : (∃ i < dom.K, wExec.getD i 0 = 0 ∧ isOrdArr.getD i false = true ∧
          wExec.getD ((i + 1) % dom.K) 0 = 0 ∧ isOrdArr.getD ((i + 1) % dom.K) false = true) ↔
        ((List.range dom.K).any fun i =>
          word.getD i 1 == 0 && word.getD ((i + 1) % dom.K) 1 == 0 &&
            skMeta.hShell.getD i 0 == 3 && skMeta.hShell.getD ((i + 1) % dom.K) 0 == 3) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, h1, h3, h2, h4⟩
        have hi1 : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
        have ho1 : skMeta.hShell.getD (if isRot then (fu + i) % dom.K else i) 0 = 3 := by
          have := hIsOrdAt i hi; rw [h3] at this; exact beq_iff_eq.mp this.symm
        cases isRot
        · have ho2 : skMeta.hShell.getD ((i + 1) % dom.K) 0 = 3 := by
            have := hIsOrdAt _ hi1; rw [h4] at this; exact beq_iff_eq.mp this.symm
          have h1' : word.getD i 1 = 0 := by rw [hGet1 word i (by rw [hWLenD]; exact hi)]; exact (hWGet i hi).symm.trans h1
          have h2' : word.getD ((i + 1) % dom.K) 1 = 0 := by rw [hGet1 word _ (by rw [hWLenD]; exact hi1)]; exact (hWGet _ hi1).symm.trans h2
          exact ⟨i, hi, ⟨⟨⟨h1', h2'⟩, ho1⟩, ho2⟩⟩
        · have ho2 : skMeta.hShell.getD ((fu + (i + 1) % dom.K) % dom.K) 0 = 3 := by
            have := hIsOrdAt _ hi1; rw [h4] at this; exact beq_iff_eq.mp this.symm
          have h1' : word.getD ((fu + i) % dom.K) 1 = 0 := by rw [hGet1 word _ (by rw [hWLenD]; exact hShift i hi)]; exact (hWGet i hi).symm.trans h1
          have h2' : word.getD (((fu + i) % dom.K + 1) % dom.K) 1 = 0 := by rw [hAdd i 1, hGet1 word _ (by rw [hWLenD]; exact hShift _ hi1)]; exact (hWGet _ hi1).symm.trans h2
          exact ⟨(fu + i) % dom.K, hShift i hi, ⟨⟨⟨h1', h2'⟩, ho1⟩, by rw [hAdd i 1]; exact ho2⟩⟩
      · rintro ⟨j, hj, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        have hj1 : (j + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
        have h10 : word.getD j 0 = 0 := by rw [← hGet1 word j (by rw [hWLenD]; exact hj)]; exact h1
        have h20 : word.getD ((j + 1) % dom.K) 0 = 0 := by rw [← hGet1 word _ (by rw [hWLenD]; exact hj1)]; exact h2
        cases isRot
        · exact ⟨j, hj,
            (hWGet j hj).trans h10,
            by rw [hIsOrdAt j hj]; simp only [Bool.false_eq_true, ↓reduceIte, h3]; rfl,
            (hWGet _ hj1).trans h20,
            by rw [hIsOrdAt _ hj1]; simp only [Bool.false_eq_true, ↓reduceIte, h4]; rfl⟩
        · obtain ⟨i, hi, hmod⟩ := hSurj j hj
          have hi1 : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
          have hmod1 : (fu + (i + 1) % dom.K) % dom.K = (j + 1) % dom.K := by rw [← hAdd i 1, hmod]
          refine ⟨i, hi, ?_, ?_, ?_, ?_⟩
          · rw [hWGet i hi]; simp only [↓reduceIte, hmod]; exact h10
          · rw [hIsOrdAt i hi]; simp only [↓reduceIte, hmod, h3]; rfl
          · rw [hWGet _ hi1]; simp only [↓reduceIte, hmod1]; exact h20
          · rw [hIsOrdAt _ hi1]; simp only [↓reduceIte, hmod1, h4]; rfl
    have hnotBool : ∀ (P : Prop) (b : Bool), (P ↔ b = true) → (¬P ↔ (!b) = true) :=
      fun _ b h => by rw [h]; cases b <;> simp
    rw [show spec.K = dom.K from rfl, hnotBool _ _ hEx, he]
  · have he := h000 want hw
    have hKNe : (dom.K == 0) = false := beq_false_of_ne (by omega)
    simp only [evalWordPred, hWLenD, hKNe, Bool.false_eq_true, ↓reduceIte] at he
    have hEx : (∃ i < dom.K, wExec.getD i 0 = 0 ∧ isOrdArr.getD i false = true ∧
          wExec.getD ((i + 1) % dom.K) 0 = 0 ∧ isOrdArr.getD ((i + 1) % dom.K) false = true ∧
          wExec.getD ((i + 2) % dom.K) 0 = 0 ∧ isOrdArr.getD ((i + 2) % dom.K) false = true) ↔
        ((List.range dom.K).any fun i =>
          word.getD i 1 == 0 && word.getD ((i + 1) % dom.K) 1 == 0 &&
            word.getD ((i + 2) % dom.K) 1 == 0 &&
            skMeta.hShell.getD i 0 == 3 && skMeta.hShell.getD ((i + 1) % dom.K) 0 == 3 &&
            skMeta.hShell.getD ((i + 2) % dom.K) 0 == 3) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, h1, h4, h2, h5', h3, h6⟩
        have hi1 : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
        have hi2 : (i + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
        have ho1 : skMeta.hShell.getD (if isRot then (fu + i) % dom.K else i) 0 = 3 := by
          have := hIsOrdAt i hi; rw [h4] at this; exact beq_iff_eq.mp this.symm
        cases isRot
        · have ho2 : skMeta.hShell.getD ((i + 1) % dom.K) 0 = 3 := by
            have := hIsOrdAt _ hi1; rw [h5'] at this; exact beq_iff_eq.mp this.symm
          have ho3 : skMeta.hShell.getD ((i + 2) % dom.K) 0 = 3 := by
            have := hIsOrdAt _ hi2; rw [h6] at this; exact beq_iff_eq.mp this.symm
          have h1' : word.getD i 1 = 0 := by rw [hGet1 word i (by rw [hWLenD]; exact hi)]; exact (hWGet i hi).symm.trans h1
          have h2' : word.getD ((i + 1) % dom.K) 1 = 0 := by rw [hGet1 word _ (by rw [hWLenD]; exact hi1)]; exact (hWGet _ hi1).symm.trans h2
          have h3' : word.getD ((i + 2) % dom.K) 1 = 0 := by rw [hGet1 word _ (by rw [hWLenD]; exact hi2)]; exact (hWGet _ hi2).symm.trans h3
          exact ⟨i, hi, ⟨⟨⟨⟨⟨h1', h2'⟩, h3'⟩, ho1⟩, ho2⟩, ho3⟩⟩
        · have ho2 : skMeta.hShell.getD ((fu + (i + 1) % dom.K) % dom.K) 0 = 3 := by
            have := hIsOrdAt _ hi1; rw [h5'] at this; exact beq_iff_eq.mp this.symm
          have ho3 : skMeta.hShell.getD ((fu + (i + 2) % dom.K) % dom.K) 0 = 3 := by
            have := hIsOrdAt _ hi2; rw [h6] at this; exact beq_iff_eq.mp this.symm
          have h1' : word.getD ((fu + i) % dom.K) 1 = 0 := by rw [hGet1 word _ (by rw [hWLenD]; exact hShift i hi)]; exact (hWGet i hi).symm.trans h1
          have h2' : word.getD (((fu + i) % dom.K + 1) % dom.K) 1 = 0 := by rw [hAdd i 1, hGet1 word _ (by rw [hWLenD]; exact hShift _ hi1)]; exact (hWGet _ hi1).symm.trans h2
          have h3' : word.getD (((fu + i) % dom.K + 2) % dom.K) 1 = 0 := by rw [hAdd i 2, hGet1 word _ (by rw [hWLenD]; exact hShift _ hi2)]; exact (hWGet _ hi2).symm.trans h3
          exact ⟨(fu + i) % dom.K, hShift i hi,
            ⟨⟨⟨⟨⟨h1', h2'⟩, h3'⟩, ho1⟩, by rw [hAdd i 1]; exact ho2⟩, by rw [hAdd i 2]; exact ho3⟩⟩
      · rintro ⟨j, hj, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5'⟩, h6⟩⟩
        have hj1 : (j + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
        have hj2 : (j + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
        have h10 : word.getD j 0 = 0 := by rw [← hGet1 word j (by rw [hWLenD]; exact hj)]; exact h1
        have h20 : word.getD ((j + 1) % dom.K) 0 = 0 := by rw [← hGet1 word _ (by rw [hWLenD]; exact hj1)]; exact h2
        have h30 : word.getD ((j + 2) % dom.K) 0 = 0 := by rw [← hGet1 word _ (by rw [hWLenD]; exact hj2)]; exact h3
        cases isRot
        · exact ⟨j, hj,
            (hWGet j hj).trans h10,
            by rw [hIsOrdAt j hj]; simp only [Bool.false_eq_true, ↓reduceIte, h4]; rfl,
            (hWGet _ hj1).trans h20,
            by rw [hIsOrdAt _ hj1]; simp only [Bool.false_eq_true, ↓reduceIte, h5']; rfl,
            (hWGet _ hj2).trans h30,
            by rw [hIsOrdAt _ hj2]; simp only [Bool.false_eq_true, ↓reduceIte, h6]; rfl⟩
        · obtain ⟨i, hi, hmod⟩ := hSurj j hj
          have hi1 : (i + 1) % dom.K < dom.K := Nat.mod_lt _ hKPos
          have hi2 : (i + 2) % dom.K < dom.K := Nat.mod_lt _ hKPos
          have hmod1 : (fu + (i + 1) % dom.K) % dom.K = (j + 1) % dom.K := by rw [← hAdd i 1, hmod]
          have hmod2 : (fu + (i + 2) % dom.K) % dom.K = (j + 2) % dom.K := by rw [← hAdd i 2, hmod]
          refine ⟨i, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hWGet i hi]; simp only [↓reduceIte, hmod]; exact h10
          · rw [hIsOrdAt i hi]; simp only [↓reduceIte, hmod, h4]; rfl
          · rw [hWGet _ hi1]; simp only [↓reduceIte, hmod1]; exact h20
          · rw [hIsOrdAt _ hi1]; simp only [↓reduceIte, hmod1, h5']; rfl
          · rw [hWGet _ hi2]; simp only [↓reduceIte, hmod2]; exact h30
          · rw [hIsOrdAt _ hi2]; simp only [↓reduceIte, hmod2, h6]; rfl
    have hnotBool : ∀ (P : Prop) (b : Bool), (P ↔ b = true) → (¬P ↔ (!b) = true) :=
      fun _ b h => by rw [h]; cases b <;> simp
    rw [show spec.K = dom.K from rfl, hnotBool _ _ hEx, he]
  · rintro ⟨_, htake⟩
    cases isRot
    · have hwl : w.length = dom.K := hExclLen w hw
      rw [List.take_of_length_le hwl.le] at htake
      exact hExNe w hw htake
    · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      have hwl := hExclLen w0 hw0
      rw [rotateWordLeft_array_eq fu hwl, List.take_of_length_le (by rw [rotateWordLeft_length, hwl])] at htake
      exact hExNe w0 hw0 (rotateWordLeft_inj_of_len hKPos hwl hWLenD htake)

private abbrev GraphEntryS3 :=
  Nat × TermSpecS3 × List (Nat × Nat) × Array (Array (Option TermSpecS3)) ×
    Array (NativeKernel.VoronoiK2.K2Map (Array Int) TermSpecS3) ×
    (Nat × Nat × Nat → TermSpecS3)

private def buildStepS3 (den : Int) (gMax : Nat) (sk : SkelS3) (isZMode : Bool)
    (acc : List GraphEntryS3 × K2PoolS3)
    (r : BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable) :
    List GraphEntryS3 × K2PoolS3 :=
  let (gs, pl) := acc
  let (tb, _, _, _) := r
  let res := buildDPGraphS3 sk gMax isZMode
    { modeId := tb.modeId, den := den, collectOnly := false, tb,
      coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 4,
               NativeKernel.VoronoiK2.K2Map.empty 4,
               NativeKernel.VoronoiK2.K2Map.empty 4⟩, pool := pl }
  (gs ++ [(tb.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1)],
   res.2.2.2.2.2.pool)

private theorem buildStepS3_eq (den : Int) (gMax : Nat) (sk : SkelS3) (isZMode : Bool) :
    (fun (gs, pl) (tb, _, _, _) =>
      let st0 : TBS3 := { modeId := tb.modeId, den := den, collectOnly := false, tb,
                          coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 4,
                                   NativeKernel.VoronoiK2.K2Map.empty 4,
                                   NativeKernel.VoronoiK2.K2Map.empty 4⟩, pool := pl }
      let (fv, sts, nw, tw, ec, stEnd) := buildDPGraphS3 sk gMax isZMode st0
      (gs ++ [(tb.modeId, fv, sts, nw, tw, ec)], stEnd.pool)) =
    buildStepS3 den gMax sk isZMode := by
  funext acc r
  rcases acc with ⟨gs, pl⟩
  rcases r with ⟨tb, bid, df, mt⟩
  rfl

private theorem buildStepS3_mem_fst (den : Int) (gMax : Nat) (sk : SkelS3) (isZMode : Bool)
    (R : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable))
    (gs0 : List GraphEntryS3) (pl0 : K2PoolS3) (g : GraphEntryS3)
    (h : g ∈ (R.foldl (buildStepS3 den gMax sk isZMode) (gs0, pl0)).1) :
    g ∈ gs0 ∨ ∃ (tb : BndTableS3) (bid : Nat) (df : NativeKernel.VoronoiK3.PriceTableDiff)
      (mt : NativeKernel.VoronoiK3.MotherPriceTable) (pl' : K2PoolS3),
      (tb, bid, df, mt) ∈ R ∧
      g = (let res := buildDPGraphS3 sk gMax isZMode
             { modeId := tb.modeId, den := den, collectOnly := false, tb,
               coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 4,
                        NativeKernel.VoronoiK2.K2Map.empty 4,
                        NativeKernel.VoronoiK2.K2Map.empty 4⟩, pool := pl' }
           (tb.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1)) := by
  induction R generalizing gs0 pl0 with
  | nil => exact Or.inl h
  | cons r rest ih =>
    rcases r with ⟨tb, bid, df, mt⟩
    simp only [List.foldl_cons, buildStepS3] at h
    rcases ih _ _ h with h1 | ⟨tb', bid', df', mt', pl', hmem, heq⟩
    · rcases List.mem_append.mp h1 with h0 | hsingle
      · exact Or.inl h0
      · exact Or.inr ⟨tb, bid, df, mt, pl0, List.mem_cons_self, List.mem_singleton.mp hsingle⟩
    · exact Or.inr ⟨tb', bid', df', mt', pl', List.mem_cons_of_mem _ hmem, heq⟩

private theorem checkOneLeafSidS3_memo_sound (hK2 : VoronoiK2OnlineUbSound)
    {bun : DPBundleS3} (hNum : bun.uNum = 218039432) (hDen : bun.uDen = 1000000000)
    {dom : NativeKernel.VoronoiK3.DomainSpec} {sk : SkelS3} {sid : Nat}
    {ob : NativeKernel.VoronoiK3.LeafObligation}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    {memo0 memo1 : NativeKernel.VoronoiK2.K2Memo} {tolOrd tolCut : Int} {ok : Bool}
    (hm0 : NKK2MemoSound bun.uNum bun.uDen memo0)
    (hChk : checkOneLeafSidS3 bun dom sk sid ob resolved memo0 tolOrd tolCut = some (ok, memo1)) :
    NKK2MemoSound bun.uNum bun.uDen memo1 := by
  unfold checkOneLeafSidS3 at hChk
  by_cases hct : (compileConstraintsS3 dom sk sid ob.constraints).contradiction = true
  · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
    exact hChk.2 ▸ hm0
  · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hChk
    set isEar := (sk.cSS == 1)
    set modeId0 := (resolved.head?.map (·.1.modeId)).getD 4
    by_cases hG1 : (isEar && modeId0 == 6 && dom.regime != .bh) = true
    · simp only [hG1, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hChk
      exact hChk.2 ▸ hm0
    · simp only [hG1, Bool.false_eq_true, ↓reduceIte] at hChk
      by_cases hG2 : (!isEar && dom.regime == .all && modeId0 != 4) = true
      · simp only [hG2, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hChk
        exact hChk.2 ▸ hm0
      · simp only [hG2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at hChk
        cases hPool : evalPoolOnlineS3 _ bun.uNum bun.uDen memo0 tolOrd tolCut with
        | none => rw [hPool] at hChk; cases hChk
        | some pRes =>
          rcases pRes with ⟨fb, bb, mOut⟩
          rw [hPool] at hChk; dsimp only at hChk
          have hmOut := (evalPoolOnlineS3_sound hK2 hNum hDen hm0 hPool).1
          cases hwi : (compileConstraintsS3 dom sk sid ob.constraints).wordIn with
          | some _ =>
            simp only [hwi] at hChk
            by_cases hE : isEar = true
            · simp only [hE, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hChk
              exact hChk.2 ▸ hm0
            · simp only [hE, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
              exact hChk.2 ▸ hmOut
          | none =>
            simp only [hwi] at hChk
            by_cases hCap : NativeKernel.VoronoiK3.checkExclCaps (compileConstraintsS3 dom sk sid ob.constraints).exclWords ob.k5ExclWords = true
            · simp only [hCap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
              by_cases hEar : (!isEar) = true
              · simp only [hEar, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                exact hChk.2 ▸ hmOut
              · simp only [hEar, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                exact hChk.2 ▸ hmOut
            · simp only [hCap, Bool.not_false, ↓reduceIte] at hChk
              cases hChk

private theorem statesForModeS3_exists_fst (isZMode : Bool) (modeId gMax g : Nat)
    (hlo : (if isZMode || modeId == 4 then 0 else 1) ≤ g) (hhi : g ≤ gMax) :
    ∃ s0 ∈ statesForModeS3 isZMode modeId gMax, s0.1 = g := by
  unfold statesForModeS3 statesS3
  by_cases hm4 : modeId == 4
  · simp only [hm4, ↓reduceIte]
    cases g with
    | zero => exact ⟨(0, 0), by simp, rfl⟩
    | succ g1 =>
      cases g1 with
      | zero => exact ⟨(1, 0), by simp, rfl⟩
      | succ k =>
        exact ⟨(k + 2, 0), List.mem_append_right _ (List.mem_map.mpr
          ⟨k, List.mem_range.mpr (by omega), rfl⟩), rfl⟩
  · simp only [hm4, Bool.false_eq_true, ↓reduceIte]
    cases isZMode with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hg1 : 1 ≤ g := by simpa [hm4] using hlo
      cases g with
      | zero => omega
      | succ g1 =>
        cases g1 with
        | zero => exact ⟨(1, 0), by simp, rfl⟩
        | succ k =>
          exact ⟨(k + 2, 0), List.mem_append_right _ (List.mem_map.mpr
            ⟨k, List.mem_range.mpr (by omega), rfl⟩), rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases g with
      | zero => exact ⟨(0, 0), by simp, rfl⟩
      | succ g1 =>
        cases g1 with
        | zero =>
          exact ⟨(1, 0), List.mem_append_left _ (List.mem_append_right _ (by simp)), rfl⟩
        | succ k =>
          exact ⟨(k + 2, 0), List.mem_append_right _ (List.mem_map.mpr
            ⟨k, List.mem_range.mpr (by omega), rfl⟩), rfl⟩

private theorem findStart_mem (stateArr : Array (Nat × Nat)) (posLo posHi : Array Nat)
    (gMax B K : Nat) (isRot : Bool) (fu : Nat) (s0 : Nat × Nat)
    (hs0 : s0 ∈ stateArr.toList)
    (hlo : posLo.getD (if isRot then fu % K else 0) 0 ≤ s0.1)
    (hhi : s0.1 ≤ posHi.getD (if isRot then fu % K else 0) gMax)
    (hB : s0.1 ≤ B) :
    ∃ idx : Nat, (idx, s0.1) ∈ ((List.range stateArr.size).foldl (fun acc k =>
      let sc := stateArr.getD k (0, 0)
      if (if isRot then posLo.getD (fu % K) 0 else posLo.getD 0 0) ≤ sc.1 &&
         sc.1 ≤ (if isRot then posHi.getD (fu % K) gMax else posHi.getD 0 gMax) &&
         sc.1 ≤ B then acc.push (k, sc.1) else acc) #[]).toList := by
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hs0
  have hidxA : idx < stateArr.size := by simpa using hidxLt
  have hget : stateArr.getD idx (0, 0) = s0 := by
    simp only [Array.getD, hidxA, ↓reduceDIte]
    simpa [Array.getElem_toList] using hidxEq
  let step : Array (Nat × Nat) → Nat → Array (Nat × Nat) := fun a k =>
    let sc := stateArr.getD k (0, 0)
    if (if isRot then posLo.getD (fu % K) 0 else posLo.getD 0 0) ≤ sc.1 &&
       sc.1 ≤ (if isRot then posHi.getD (fu % K) gMax else posHi.getD 0 gMax) &&
       sc.1 ≤ B then a.push (k, sc.1) else a
  have hmono : ∀ (L : List Nat) (acc : Array (Nat × Nat)) (p : Nat × Nat),
      p ∈ acc.toList → p ∈ (L.foldl step acc).toList := by
    intro L; induction L with
    | nil => intro _ _ hp; exact hp
    | cons k rest ih =>
      intro acc p hp
      rw [List.foldl_cons]
      have hst : p ∈ (step acc k).toList := by
        dsimp only [step]
        cases isRot <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
        · rw [Array.toList_push]; exact List.mem_append_left _ hp
        · exact hp
        · rw [Array.toList_push]; exact List.mem_append_left _ hp
        · exact hp
      exact ih (step acc k) p hst
  have hhit : ∀ (L : List Nat) (acc : Array (Nat × Nat)),
      idx ∈ L → (idx, s0.1) ∈ (L.foldl step acc).toList := by
    intro L; induction L with
    | nil => intro _ hm; cases hm
    | cons k rest ih =>
      intro acc hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · have hc : ((if isRot then posLo.getD (fu % K) 0 else posLo.getD 0 0) ≤ s0.1 &&
            s0.1 ≤ (if isRot then posHi.getD (fu % K) gMax else posHi.getD 0 gMax) &&
            s0.1 ≤ B) = true := by cases isRot <;> simp_all
        have hstep : step acc idx = acc.push (idx, s0.1) := by
          simp only [step, hget, hc, ↓reduceIte]
        rw [hstep]
        exact hmono rest _ (idx, s0.1) (by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton_self _))
      · exact ih _ hrest
  exact ⟨idx, hhit _ #[] (List.mem_range.mpr hidxA)⟩

/-- Soundness of `checkOneLeafSidS3` for any word `word` satisfying `wordInObligation`. -/
theorem checkOneLeafSidS3_sound (hK2 : VoronoiK2OnlineUbSound)
    {bun : DPBundleS3} (hNum : bun.uNum = 218039432) (hDen : bun.uDen = 1000000000)
    {dom : NativeKernel.VoronoiK3.DomainSpec} {sk : SkelS3} {skMeta : SkelMeta}
    {sid : Nat} {ob : NativeKernel.VoronoiK3.LeafObligation}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hResNE : resolved ≠ [])
    {memo0 memo1 : NativeKernel.VoronoiK2.K2Memo} {tolOrd tolCut : Int}
    (hm0 : NKK2MemoSound bun.uNum bun.uDen memo0)
    (hChk : checkOneLeafSidS3 bun dom sk sid ob resolved memo0 tolOrd tolCut = some (true, memo1))
    (hKPos : 0 < dom.K)
    (hH : sk.hShell = skMeta.hShell)
    (hEar : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 dom sk sid ob.constraints).exclWords, w.length = dom.K)
    {word : List Nat}
    (hwin : wordInObligation (ofNKDomainSpec dom) skMeta sid word (ofNKLeafObligation ob) = true) :
    NKK2MemoSound bun.uNum bun.uDen memo1 ∧
    Schema3SidOutcome bun dom sk sid word resolved := by
  obtain ⟨hNotContra, _, hGB, hPB, _, _, _, _, _, _, hWiMem, _, _, _⟩ :=
    compileConstraintsS3_sound hwin hKPos hH hEar
  unfold checkOneLeafSidS3 at hChk
  simp only [hNotContra, Bool.false_eq_true, ↓reduceIte] at hChk
  set cs := compileConstraintsS3 dom sk sid ob.constraints
  set isEar := (sk.cSS == 1)
  set modeId0 := (resolved.head?.map (·.1.modeId)).getD 4
  have hG1 : (isEar && modeId0 == 6 && dom.regime != .bh) = false := by
    by_cases h : (isEar && modeId0 == 6 && dom.regime != .bh) = true
    · simp only [h, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hChk
      cases hChk.1
    · exact Bool.eq_false_iff.mpr h
  simp only [hG1, Bool.false_eq_true, ↓reduceIte] at hChk
  have hG2 : (!isEar && dom.regime == .all && modeId0 != 4) = false := by
    by_cases h : (!isEar && dom.regime == .all && modeId0 != 4) = true
    · simp only [h, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hChk
      cases hChk.1
    · exact Bool.eq_false_iff.mpr h
  simp only [hG2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at hChk
  have hModeOk :
      (isEar = true → modeId0 = 6 → dom.regime = .bh) ∧
      (isEar = false → dom.regime = .all →
        (resolved.head?.map (·.1.modeId) |>.getD 0) = 4 ∨ 1 ≤ word.getD 0 0) := by
    constructor
    · intro hE h6
      have hne : (dom.regime != .bh) = false := by
        simpa [hE, h6] using hG1
      exact beq_iff_eq.mp (by simpa [bne] using hne)
    · intro hE hAll
      have hne : (modeId0 != 4) = false := by
        simpa [hE, hAll] using hG2
      have hm4 : modeId0 = 4 := beq_iff_eq.mp (by simpa [bne] using hne)
      left
      cases hR : resolved with
      | nil => exact absurd hR hResNE
      | cons hd tl =>
        simpa [modeId0, hR] using hm4
  set isZMode := if isEar then modeId0 != 6
    else (dom.regime == NativeKernel.VoronoiK3.RegimeKind.z)
  set buildRes := resolved.foldl (buildStepS3 bun.den dom.gMax sk isZMode)
    ([], K2PoolS3.empty bun.den)
  rw [buildStepS3_eq] at hChk
  cases hPool : evalPoolOnlineS3 buildRes.2 bun.uNum bun.uDen memo0 tolOrd tolCut with
  | none => rw [hPool] at hChk; cases hChk
  | some pRes =>
    rcases pRes with ⟨faceB, bndB, memoOut⟩
    rw [hPool] at hChk; dsimp only at hChk
    obtain ⟨hm1, hFB, hBB, hFC, hBC⟩ := evalPoolOnlineS3_sound hK2 hNum hDen hm0 hPool
    cases hwiCase : cs.wordIn with
    | some words =>
      simp only [hwiCase] at hChk
      have hNotEarB : isEar = false := by
        by_cases hE : isEar = true
        · simp only [hE, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hChk
          cases hChk.1
        · exact Bool.eq_false_iff.mpr hE
      have hNotEar : sk.cSS ≠ 1 := fun h1 => by
        simp [isEar, h1] at hNotEarB
      simp only [hNotEarB, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨hAllTrue, rfl⟩
      refine ⟨hm1, ?_⟩
      have hWordHit := List.all_eq_true.mp hAllTrue word (hWiMem words hwiCase)
      rw [List.any_eq_true] at hWordHit
      obtain ⟨g, hgMem, hgOk⟩ := hWordHit
      rcases buildStepS3_mem_fst bun.den dom.gMax sk isZMode resolved [] (K2PoolS3.empty bun.den) g hgMem with
        hnil | ⟨tb, bid, df, mt, pl', hrMem, hgEq⟩
      · cases hnil
      · rw [hgEq] at hgOk
        generalize hbg : buildDPGraphS3 sk dom.gMax isZMode
          { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
            coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 4,
                     NativeKernel.VoronoiK2.K2Map.empty 4,
                     NativeKernel.VoronoiK2.K2Map.empty 4⟩, pool := pl' } = res at hgOk
        dsimp only at hgOk
        cases hev : evalWordOneTableS3 bun.den dom.K isZMode tb.modeId dom.gMax faceB bndB
            res.1 res.2.1 res.2.2.1 res.2.2.2.1 word with
        | none => rw [hev] at hgOk; simp at hgOk
        | some v =>
          rw [hev] at hgOk
          refine .ofWordIn hNotEar faceB bndB buildRes.2 hFB hBB hFC hBC tb bid df mt hrMem isZMode v
            (of_decide_eq_true hgOk) ⟨pl', ?_⟩
          dsimp only
          rw [hbg]
          exact hev
    | none =>
      simp only [hwiCase] at hChk
      by_cases hCap : NativeKernel.VoronoiK3.checkExclCaps cs.exclWords ob.k5ExclWords = true
      · simp only [hCap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
        have hM : memoOut = memo1 := by
          cases hE : (!isEar) with
          | true =>
            simp only [hE, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
            exact hChk.2
          | false =>
            simp only [hE, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
            exact hChk.2
        subst hM
        refine ⟨hm1, ?_⟩
        obtain ⟨_, hWLen, hWSum, hWMax, _, hReg, _, _⟩ := wordInObligation_props hwin
        have hPosHiSz : cs.posHi.size = dom.K := by
          dsimp only [cs]; rw [compileConstraintsS3_eq]; dsimp only
          cases (ob.constraints.foldl (ccStepS3 dom sid) (ccInitS3 dom)).wordIn <;> simp
        have hPosHiEq : ∀ i < dom.K, cs.posHi.getD i dom.gMax = cs.posHi.getD i 0 := fun i hi => by
          simp [Array.getD, hPosHiSz, hi]
        have hWLenD : word.length = dom.K := by simpa [ofNKDomainSpec] using hWLen
        have hWSumD : word.sum = dom.B := by simpa [ofNKDomainSpec] using hWSum
        have hElemLeSum : ∀ (i : Nat), i < dom.K → word.getD i 0 ≤ dom.B := by
          intro i hi
          have hlt : i < word.length := by omega
          have hmem : word.getD i 0 ∈ word := by
            simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          have hleS : ∀ (x : Nat) (L : List Nat), x ∈ L → x ≤ L.sum := by
            intro x L; induction L with
            | nil => intro h; cases h
            | cons _ _ ih =>
              intro h; rcases List.mem_cons.mp h with rfl | hr
              · simp
              · have := ih hr; simp; omega
          exact (hleS _ word hmem).trans hWSumD.le
        have hElemLeGMax : ∀ (i : Nat), i < dom.K → word.getD i 0 ≤ dom.gMax := by
          intro i hi
          have hlt : i < word.length := by omega
          have hmem : word.getD i 0 ∈ word := by
            simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          exact of_decide_eq_true (List.all_eq_true.mp hWMax _ hmem)
        set gHead := buildRes.1.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))
        set states := gHead.2.2.1
        set stateArr := states.toArray
        have hHeadEq : ∀ (R : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable))
            (pl0 : K2PoolS3) (dflt : Nat),
            R ≠ [] →
            ((R.foldl (buildStepS3 bun.den dom.gMax sk isZMode) ([], pl0)).1.headD
              (dflt, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1 =
              (R.head?.map (·.1.modeId) |>.getD dflt) ∧
            ((R.foldl (buildStepS3 bun.den dom.gMax sk isZMode) ([], pl0)).1.headD
              (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).2.2.1 =
              statesForModeS3 isZMode (R.head?.map (·.1.modeId) |>.getD 0) dom.gMax := by
          intro R pl0 dflt hne; cases R with
          | nil => exact absurd rfl hne
          | cons r rest =>
            rcases r with ⟨tb, _, _, _⟩
            have hkeep : ∀ (T : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
                  NativeKernel.VoronoiK3.MotherPriceTable))
                (hd : GraphEntryS3) (tl : List GraphEntryS3) (pl1 : K2PoolS3) (df : GraphEntryS3),
                (T.foldl (buildStepS3 bun.den dom.gMax sk isZMode) (hd :: tl, pl1)).1.headD df = hd := by
              intro T; induction T with
              | nil => intro _ _ _ _; rfl
              | cons _ _ ihT =>
                intro hd _ _ df
                simp only [List.foldl_cons, buildStepS3, List.cons_append]
                exact ihT hd _ _ df
            simp only [List.foldl_cons, buildStepS3, List.nil_append]
            exact ⟨by rw [hkeep rest _ [] _]; rfl, by rw [hkeep rest _ [] _]; rfl⟩
        have hFindStart : ∀ (isRot : Bool) (fu : Nat) (s0 : Nat × Nat),
            s0 ∈ states →
            cs.posLo.getD (if isRot then fu % dom.K else 0) 0 ≤ s0.1 →
            s0.1 ≤ cs.posHi.getD (if isRot then fu % dom.K else 0) dom.gMax →
            s0.1 ≤ dom.B →
            ∃ idx : Nat, (idx, s0.1) ∈ ((List.range stateArr.size).foldl (fun acc k =>
              let sc := stateArr.getD k (0, 0)
              if (if isRot then cs.posLo.getD (fu % dom.K) 0 else cs.posLo.getD 0 0) ≤ sc.1 &&
                 sc.1 ≤ (if isRot then cs.posHi.getD (fu % dom.K) dom.gMax else cs.posHi.getD 0 dom.gMax) &&
                 sc.1 ≤ dom.B then acc.push (k, sc.1) else acc) #[]).toList :=
          fun isRot fu s0 hs0 hlo hhi hB =>
            findStart_mem stateArr cs.posLo cs.posHi dom.gMax dom.B dom.K isRot fu s0
              (by simpa [stateArr] using hs0) hlo hhi hB
        by_cases hIsEar : isEar = true
        · -- Engine 3 (`isEar = true`): ring rotated to `meta_.fu`
          have hIsEar' : (!isEar) = false := by rw [hIsEar]; rfl
          simp only [hIsEar', Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hChk
          have hAllOk := hChk.1
          let mId0 := modeId0
          set meta_ := mkSkelMetaS3 sk mId0
          have hStEq := (hHeadEq resolved (K2PoolS3.empty bun.den) 4 hResNE).2
          have hModeEq : (buildRes.1.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1 = mId0 :=
            (hHeadEq resolved (K2PoolS3.empty bun.den) 4 hResNE).1
          have hMIdEq : (resolved.head?.map (·.1.modeId) |>.getD 0) = mId0 := by
            cases resolved with | nil => exact absurd rfl hResNE | cons _ _ => rfl
          have hFuLt : meta_.fu % dom.K < dom.K := Nat.mod_lt _ hKPos
          have hZLoEar : (if isZMode || mId0 == 4 then 0 else 1) ≤ word.getD (meta_.fu % dom.K) 0 := by
            by_cases h6 : mId0 = 6
            · have hbhR : dom.regime = .bh := hModeOk.1 hIsEar h6
              have hbh : (ofNKDomainSpec dom).regime = .bh := by
                simp [ofNKDomainSpec, ofNKRegimeKind, hbhR]
              simp only [hbh, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
              have hlt : meta_.fu % dom.K < word.length := by rw [hWLenD]; exact hFuLt
              have hmem : word.getD (meta_.fu % dom.K) 0 ∈ word := by
                simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                exact List.getElem_mem hlt
              have hne : word.getD (meta_.fu % dom.K) 0 ≠ 0 := fun hz => hReg (hz ▸ hmem)
              split_ifs <;> omega
            · have hZT : isZMode = true := by
                dsimp only [isZMode]; rw [hIsEar]
                simp only [↓reduceIte, bne_iff_ne, ne_eq]; exact h6
              simp [hZT]
          have hFilt := wordMatchesDPFilter_of_compiled hwin hH hEar hKPos hExclLen meta_.fu true
          obtain ⟨s0, hs0, hs0Fst⟩ := statesForModeS3_exists_fst isZMode mId0 dom.gMax
            (word.getD (meta_.fu % dom.K) 0) hZLoEar (hElemLeGMax _ hFuLt)
          have hs0Mem : s0 ∈ states := by rwa [show states = _ from hStEq, hMIdEq]
          obtain ⟨idx, hidxMem⟩ := hFindStart true meta_.fu s0 hs0Mem
            (by simp only [↓reduceIte, hs0Fst]; exact (hPB _ hFuLt).1)
            (by simp only [↓reduceIte, hs0Fst, hPosHiEq _ hFuLt]; exact (hPB _ hFuLt).2)
            (by rw [hs0Fst]; exact hElemLeSum _ hFuLt)
          rw [Array.all_eq_true] at hAllOk
          rw [hModeEq] at hAllOk
          rw [show (Array.ofFn fun t : Fin dom.K => cs.posLo.getD ((Array.ofFn fun t' : Fin dom.K => (meta_.fu + t'.val) % dom.K).getD t.val 0) 0).getD 0 0 =
              cs.posLo.getD (meta_.fu % dom.K) 0 from by simp [Array.getD, hKPos]] at hAllOk
          rw [show (Array.ofFn fun t : Fin dom.K => cs.posHi.getD ((Array.ofFn fun t' : Fin dom.K => (meta_.fu + t'.val) % dom.K).getD t.val 0) dom.gMax).getD 0 dom.gMax =
              cs.posHi.getD (meta_.fu % dom.K) dom.gMax from by simp [Array.getD, hKPos]] at hAllOk
          obtain ⟨k, hk, hEqk⟩ := List.getElem_of_mem hidxMem
          rw [Array.length_toList] at hk; simp only [↓reduceIte] at hk
          rw [Array.getElem_toList] at hEqk; simp only [↓reduceIte] at hEqk
          have hChkAt := hAllOk k hk
          rw [hEqk, hs0Fst] at hChkAt
          have hChkSound := nk_checkFixedSkeletonDPBucketed_sound hChkAt
          have hRingIdx : ∀ t < dom.K,
              (Array.ofFn fun t' : Fin dom.K => (meta_.fu + t'.val) % dom.K).getD t 0 =
                (meta_.fu + t) % dom.K := fun t ht => by
            simp [Array.getD, ht]
          have hPL : (Array.ofFn fun t : Fin dom.K =>
                cs.posLo.getD ((Array.ofFn fun t' : Fin dom.K => (meta_.fu + t'.val) % dom.K).getD t.val 0) 0) =
              (Array.ofFn fun t : Fin dom.K => cs.posLo.getD ((meta_.fu + t.val) % dom.K) 0) :=
            congrArg Array.ofFn (funext fun t => by rw [hRingIdx t.val t.isLt])
          have hPH : (Array.ofFn fun t : Fin dom.K =>
                cs.posHi.getD ((Array.ofFn fun t' : Fin dom.K => (meta_.fu + t'.val) % dom.K).getD t.val 0) dom.gMax) =
              (Array.ofFn fun t : Fin dom.K => cs.posHi.getD ((meta_.fu + t.val) % dom.K) dom.gMax) :=
            congrArg Array.ofFn (funext fun t => by rw [hRingIdx t.val t.isLt])
          have hIO : (Array.ofFn fun t : Fin dom.K =>
                sk.hShell.getD ((Array.ofFn fun t' : Fin dom.K => (meta_.fu + t'.val) % dom.K).getD t.val 0) 0 == 3) =
              (Array.ofFn fun t : Fin dom.K => sk.hShell.getD ((meta_.fu + t.val) % dom.K) 0 == 3) :=
            congrArg Array.ofFn (funext fun t => by rw [hRingIdx t.val t.isLt])
          have hEX : cs.exclWords.map (fun w =>
                (List.range dom.K).map fun t => w.toArray.getD ((Array.ofFn fun t' : Fin dom.K => (meta_.fu + t'.val) % dom.K).getD t 0) 0) =
              cs.exclWords.map (fun w => (List.range dom.K).map fun t => w.toArray.getD ((meta_.fu + t) % dom.K) 0) :=
            List.map_congr_left fun w _ => List.map_congr_left fun t ht => by
              rw [hRingIdx t (List.mem_range.mp ht)]
          have hFilt' := by
            dsimp only [↓reduceIte] at hFilt
            exact hFilt
          refine .ofBucketedDP faceB bndB buildRes.2 hFB hBB hFC hBC _ rfl rfl (by simp) rfl rfl
            hChkSound true meta_.fu ?_
          dsimp only [trFixedSkeletonDPCert, trDPFilterSpec, trPsiMode]
          rw [hPL, hPH, hIO, hEX]
          exact {
            hLen := hFilt'.hLen
            hPos := hFilt'.hPos
            hCapAndSum := hFilt'.hCapAndSum
            hReqHasZero := hFilt'.hReqHasZero
            hReqDegS5 := hFilt'.hReqDegS5
            hReqNonportZ := hFilt'.hReqNonportZ
            hReqMaxG2 := hFilt'.hReqMaxG2
            hReqNoOrd00 := hFilt'.hReqNoOrd00
            hReqNoOrd000 := hFilt'.hReqNoOrd000
            hExcl := hFilt'.hExcl
          }
        · -- Engine 0 (`isEar = false`)
          have hIsEar' : (!isEar) = true := by rw [Bool.eq_false_iff.mpr hIsEar]; rfl
          simp only [hIsEar', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
          have hAllOk := hChk.1
          have hFilt := wordMatchesDPFilter_of_compiled hwin hH hEar hKPos hExclLen 0 false
          have hStEq := (hHeadEq resolved (K2PoolS3.empty bun.den) 0 hResNE).2
          have hZLo : (if isZMode || (resolved.head?.map (·.1.modeId) |>.getD 0) == 4 then 0 else 1) ≤ word.getD 0 0 := by
            dsimp only [isZMode]; simp only [hIsEar, Bool.false_eq_true, ↓reduceIte]
            cases hr : dom.regime with
            | z => simp
            | all =>
              rcases hModeOk.2 (Bool.eq_false_iff.mpr hIsEar) hr with h4 | h1
              · simp [h4]
              · split_ifs <;> omega
            | bh =>
              have hbh : (ofNKDomainSpec dom).regime = .bh := by
                simp [ofNKDomainSpec, ofNKRegimeKind, hr]
              simp only [hbh, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hReg
              have hlt : 0 < word.length := by rw [hWLenD]; exact hKPos
              have hmem : word.getD 0 0 ∈ word := by
                simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                exact List.getElem_mem hlt
              have hne : word.getD 0 0 ≠ 0 := fun hz => hReg (hz ▸ hmem)
              split_ifs <;> omega
          obtain ⟨s0, hs0, hs0Fst⟩ := statesForModeS3_exists_fst isZMode
            (resolved.head?.map (·.1.modeId) |>.getD 0) dom.gMax (word.getD 0 0) hZLo
            (hElemLeGMax 0 hKPos)
          have hs0Mem : s0 ∈ states := by rwa [show states = _ from hStEq]
          obtain ⟨idx, hidxMem⟩ := hFindStart false 0 s0 hs0Mem
            (by simp only [Bool.false_eq_true, ↓reduceIte, hs0Fst]; exact (hPB 0 hKPos).1)
            (by simp only [Bool.false_eq_true, ↓reduceIte, hs0Fst, hPosHiEq 0 hKPos]; exact (hPB 0 hKPos).2)
            (by rw [hs0Fst]; exact hElemLeSum 0 hKPos)
          rw [Array.all_eq_true] at hAllOk
          obtain ⟨k, hk, hEqk⟩ := List.getElem_of_mem hidxMem
          rw [Array.length_toList] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk
          rw [Array.getElem_toList] at hEqk; simp only [Bool.false_eq_true, ↓reduceIte] at hEqk
          have hChkAt := hAllOk k hk
          rw [hEqk, hs0Fst] at hChkAt
          exact .ofBucketedDP faceB bndB buildRes.2 hFB hBB hFC hBC _ rfl rfl (by simp) rfl rfl
            (nk_checkFixedSkeletonDPBucketed_sound hChkAt) false 0
            (by simpa only [trFixedSkeletonDPCert, trDPFilterSpec, trPsiMode, Bool.false_eq_true, ↓reduceIte] using hFilt)
      · simp only [hCap, Bool.not_false, ↓reduceIte] at hChk; cases hChk

private abbrev ResolvedEntryS3 :=
  BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
    NativeKernel.VoronoiK3.MotherPriceTable

private def resolveRefStepS3 (bun : DPBundleS3)
    (btUniv : Array (Array NativeKernel.VoronoiK3.V301 × Array NativeKernel.VoronoiK3.E301 ×
      Array NativeKernel.VoronoiK3.V301))
    (ref : DPTableRefS3) (res : List ResolvedEntryS3) :
    Option (ForInStep (List ResolvedEntryS3)) := do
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
    pure (ForInStep.yield (res ++ [(tb, ref.bid, df, mt)]))

private theorem resolveRefStepS3_yield_ne (bun : DPBundleS3)
    (btUniv : Array (Array NativeKernel.VoronoiK3.V301 × Array NativeKernel.VoronoiK3.E301 ×
      Array NativeKernel.VoronoiK3.V301))
    (ref : DPTableRefS3) (res : List ResolvedEntryS3) (fs : ForInStep (List ResolvedEntryS3))
    (h : resolveRefStepS3 bun btUniv ref res = some fs) :
    ∃ a1, fs = ForInStep.yield a1 ∧ a1 ≠ [] := by
  unfold resolveRefStepS3 at h
  by_cases hsz : bun.baseTables.size ≤ ref.bid
  · simp only [hsz, ↓reduceIte] at h; cases h
  · simp only [hsz, ↓reduceIte, Bind.bind, Option.bind] at h
    cases hp : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p ref.sp with
    | none => rw [hp] at h; cases h
    | some pa' =>
      rw [hp] at h; dsimp only at h
      cases hlx : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).lx ref.slx with
      | none => rw [hlx] at h; cases h
      | some lxa' =>
        rw [hlx] at h; dsimp only at h
        cases hle : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).le ref.sle with
        | none => rw [hle] at h; cases h
        | some lea' =>
          rw [hle] at h; dsimp only at h
          cases hp1 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p1 ref.sp1 with
          | none => rw [hp1] at h; cases h
          | some p1a' =>
            rw [hp1] at h; dsimp only at h
            cases hp2 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p2 ref.sp2 with
            | none => rw [hp2] at h; cases h
            | some p2a' =>
              rw [hp2] at h; simp only [Option.pure_def, Option.some.injEq] at h
              exact ⟨_, h.symm, by simp⟩

private theorem resolveRef_forIn_ne (bun : DPBundleS3)
    (btUniv : Array (Array NativeKernel.VoronoiK3.V301 × Array NativeKernel.VoronoiK3.E301 ×
      Array NativeKernel.VoronoiK3.V301))
    (refs : List DPTableRefS3) (a0 a1 : List ResolvedEntryS3)
    (hne : a0 ≠ [] ∨ refs ≠ [])
    (h : forIn refs a0 (resolveRefStepS3 bun btUniv) = some a1) :
    a1 ≠ [] := by
  induction refs generalizing a0 with
  | nil =>
    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact hne.resolve_right (by simp)
  | cons r rs ih =>
    simp only [List.forIn_cons, Bind.bind, Option.bind] at h
    cases hs : resolveRefStepS3 bun btUniv r a0 with
    | none => rw [hs] at h; cases h
    | some fs =>
      obtain ⟨mid, rfl, hmidNE⟩ := resolveRefStepS3_yield_ne bun btUniv r a0 fs hs
      rw [hs] at h; dsimp only at h
      exact ih mid (Or.inl hmidNE) h

/-- Top-level soundness theorem for `checkK3Schema3BundleWithMemo` — extracts all
decoded headers and the verified `checkOneLeafSidS3` result for every active
`LEAF_MODE_DP` leaf `lid` and every skeleton `sid ∈ ob.sids`. -/
theorem checkK3Schema3BundleWithMemo_sound (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData : Array Int}
    {skelBank : NativeKernel.VoronoiK2.K2Map (Array Int) SkelS3}
    {memo0 memoFin : NativeKernel.VoronoiK2.K2Memo} {tolOrd tolCut : Int}
    {pi nChk : Nat}
    (hm0 : NKK2MemoSound 218039432 1000000000 memo0)
    (hChk : checkK3Schema3BundleWithMemo dpData ptreeData skelBank memo0 tolOrd tolCut =
      some (pi, nChk, memoFin)) :
    ∃ (bun : DPBundleS3) (ptb : NativeKernel.VoronoiK3.PartitionTreeBundle)
      (obs : List NativeKernel.VoronoiK3.LeafObligation),
      decodeDPBundleS3 dpData = some bun ∧
      NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData = some ptb ∧
      NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs ∧
      bun.pi = pi ∧
      bun.nTarget = ptb.dom.nTarget ∧ bun.B = ptb.dom.B ∧ bun.K = ptb.dom.K ∧
      bun.d = ptb.dom.d ∧ bun.gMax = ptb.dom.gMax ∧ bun.cSS = ptb.dom.cSS ∧
      bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧ 0 < bun.den ∧
      NKK2MemoSound 218039432 1000000000 memoFin ∧
      (let leafMap := bun.leaves.foldl (fun (m : NativeKernel.VoronoiK2.K2Map (Array Int) DPLeafS3) lf =>
          m.insert #[Int.ofNat lf.leafId] lf)
          (NativeKernel.VoronoiK2.K2Map.empty (max 32 (bun.leaves.size * 2)))
       ∀ ob ∈ obs, ∀ lid lf, ob.kind = .active lid →
         leafMap.find? #[Int.ofNat lid] = some lf →
         ∀ sid ∈ ob.sids,
           ∃ (sk : SkelS3)
             (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
               NativeKernel.VoronoiK3.MotherPriceTable))
             (mIn mOut : NativeKernel.VoronoiK2.K2Memo),
             skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
               Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk ∧
             resolved ≠ [] ∧
             NKK2MemoSound 218039432 1000000000 mIn ∧
             NKK2MemoSound 218039432 1000000000 mOut ∧
             checkOneLeafSidS3 bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut)) := by
  unfold checkK3Schema3BundleWithMemo at hChk
  simp only [Bind.bind, Option.bind] at hChk
  cases hBun : decodeDPBundleS3 dpData with
  | none => rw [hBun] at hChk; cases hChk
  | some bun =>
    rw [hBun] at hChk; dsimp only at hChk
    cases hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData with
    | none => rw [hPtb] at hChk; cases hChk
    | some ptb =>
      rw [hPtb] at hChk; dsimp only at hChk
      by_cases hHdr : (bun.nTarget != ptb.dom.nTarget || bun.B != ptb.dom.B ||
          bun.K != ptb.dom.K || bun.d != ptb.dom.d || bun.gMax != ptb.dom.gMax ||
          bun.cSS != ptb.dom.cSS || bun.uNum != 218039432 || bun.uDen != 1000000000 ||
          bun.den ≤ 0) = true
      · simp only [hHdr, ↓reduceIte] at hChk; cases hChk
      · simp only [hHdr, Bool.false_eq_true, ↓reduceIte] at hChk
        have hHdrP : bun.nTarget = ptb.dom.nTarget ∧ bun.B = ptb.dom.B ∧ bun.K = ptb.dom.K ∧
            bun.d = ptb.dom.d ∧ bun.gMax = ptb.dom.gMax ∧ bun.cSS = ptb.dom.cSS ∧
            bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧ 0 < bun.den := by
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_le] at hHdr
          exact ⟨hHdr.1.1.1.1.1.1.1.1, hHdr.1.1.1.1.1.1.1.2, hHdr.1.1.1.1.1.1.2,
                 hHdr.1.1.1.1.1.2, hHdr.1.1.1.1.2, hHdr.1.1.1.2,
                 hHdr.1.1.2, hHdr.1.2, hHdr.2⟩
        cases hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree with
        | none => rw [hVal] at hChk; cases hChk
        | some obs =>
          rw [hVal] at hChk; dsimp only at hChk
          -- Unpack `for bt in bun.baseTables`
          cases hBtLoop : (forIn (m := Option) bun.baseTables
              (#[] : Array (Array NativeKernel.VoronoiK3.V301 × Array NativeKernel.VoronoiK3.E301 ×
                Array NativeKernel.VoronoiK3.V301)) _) with
          | none => rw [hBtLoop] at hChk; cases hChk
          | some btUniv =>
            rw [hBtLoop] at hChk; dsimp only at hChk
            clear hBtLoop
            -- Unpack `for ob in obs`
            set leafMap := bun.leaves.foldl (fun (m : NativeKernel.VoronoiK2.K2Map (Array Int) DPLeafS3) lf =>
                m.insert #[Int.ofNat lf.leafId] lf)
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (bun.leaves.size * 2)))
            cases hObsLoop : (forIn (m := Option) obs (memo0, 0) _) with
            | none => rw [hObsLoop] at hChk; cases hChk
            | some finPair =>
              rw [hObsLoop] at hChk; dsimp only at hChk
              split_ifs at hChk with hNC
              cases hChk
              obtain ⟨hmFin, hObsEach⟩ := list_forIn_option_each
                (I := fun r => NKK2MemoSound 218039432 1000000000 r.1)
                (R := fun ob => ∀ lid lf, ob.kind = .active lid →
                  leafMap.find? #[Int.ofNat lid] = some lf →
                  ∀ sid ∈ ob.sids,
                    ∃ sk resolved mIn mOut,
                      skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                        Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk ∧
                      resolved ≠ [] ∧
                      NKK2MemoSound 218039432 1000000000 mIn ∧
                      NKK2MemoSound 218039432 1000000000 mOut ∧
                      checkOneLeafSidS3 bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut))
                _ (fun ob r fs hm hs => by
                  cases hk : ob.kind with
                  | empty | cand | k5 =>
                    simp only [hk, Option.pure_def, Option.some.injEq] at hs
                    subst hs; exact ⟨r, rfl, hm, fun _ _ h => by cases h⟩
                  | active lid =>
                    simp only [hk] at hs
                    cases hlf : leafMap.find? #[Int.ofNat lid] with
                    | none =>
                      simp only [hlf, Option.pure_def, Option.some.injEq] at hs
                      subst hs; exact ⟨r, rfl, hm, fun _ _ h h' => by cases h; rw [hlf] at h'; cases h'⟩
                    | some lf =>
                      simp only [hlf] at hs
                      by_cases hEmpty : (lf.refs.isEmpty || 3 < lf.refs.size) = true
                      · simp only [hEmpty, ↓reduceIte] at hs; cases hs
                      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
                        have hRefNE : lf.refs.toList ≠ [] := by
                          intro hnil
                          have hsz : lf.refs.size = 0 := by
                            simpa [Array.length_toList] using congrArg List.length hnil
                          simp [Array.isEmpty, hsz] at hEmpty
                        cases hRes : forIn (m := Option) lf.refs [] _ with
                        | none => rw [hRes] at hs; cases hs
                        | some resolved =>
                          rw [hRes] at hs; dsimp only at hs
                          have hResNE : resolved ≠ [] := by
                            rw [← Array.forIn_toList] at hRes
                            exact resolveRef_forIn_ne bun btUniv lf.refs.toList [] resolved
                              (Or.inr hRefNE) hRes
                          cases hSid : forIn (m := Option) ob.sids r.1 _ with
                          | none => rw [hSid] at hs; cases hs
                          | some mNext =>
                            rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs
                            subst hs
                            obtain ⟨hmNext, hSidEach⟩ := list_forIn_option_each_state
                              (I := fun m => NKK2MemoSound 218039432 1000000000 m)
                              (R := fun sid mIn mOut => ∃ sk,
                                skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                                  Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk ∧
                                checkOneLeafSidS3 bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut))
                              _ (fun sid m fs2 hm2 hs2 => by
                                cases hsk : skelBank.find? _ with
                                | none => rw [hsk] at hs2; cases hs2
                                | some sk =>
                                  simp only [hsk] at hs2
                                  cases hc : checkOneLeafSidS3 bun ptb.dom sk sid ob resolved m tolOrd tolCut with
                                  | none => rw [hc] at hs2; cases hs2
                                  | some okm =>
                                    rcases okm with ⟨ok, mOut⟩; rw [hc] at hs2
                                    cases ok
                                    · simp at hs2
                                    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                        Option.pure_def, Option.some.injEq] at hs2
                                      subst hs2
                                      have hmOut := checkOneLeafSidS3_memo_sound hK2 hHdrP.2.2.2.2.2.2.1
                                        hHdrP.2.2.2.2.2.2.2.1 (by rwa [hHdrP.2.2.2.2.2.2.1, hHdrP.2.2.2.2.2.2.2.1]) hc
                                      exact ⟨mOut, rfl,
                                        by rwa [hHdrP.2.2.2.2.2.2.1, hHdrP.2.2.2.2.2.2.2.1] at hmOut,
                                        sk, rfl, hc⟩)
                              ob.sids r.1 mNext hm hSid
                            refine ⟨(mNext, r.2 + 1), rfl, hmNext, ?_⟩
                            intro lid' lf' hk' hlf' sid hsid
                            cases hk'; rw [hlf] at hlf'; cases hlf'
                            obtain ⟨mIn, mOut, hmIn, hmOut, sk, hsk, hchk1⟩ := hSidEach sid hsid
                            exact ⟨sk, resolved, mIn, mOut, hsk, hResNE, hmIn, hmOut, hchk1⟩)
                obs (memo0, 0) finPair hm0 hObsLoop
              exact ⟨bun, ptb, obs, rfl, rfl, hVal, rfl,
                hHdrP.1, hHdrP.2.1, hHdrP.2.2.1, hHdrP.2.2.2.1, hHdrP.2.2.2.2.1,
                hHdrP.2.2.2.2.2.1, hHdrP.2.2.2.2.2.2.1, hHdrP.2.2.2.2.2.2.2.1,
                hHdrP.2.2.2.2.2.2.2.2, hmFin, hObsEach⟩

/-- Top-level soundness theorem for `checkK3Schema3BundleFromArray`. -/
theorem checkK3Schema3BundleFromArray_sound (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData skelData : Array Int}
    (hChk : checkK3Schema3BundleFromArray dpData ptreeData skelData = true) :
    ∃ sb bun ptb obs pi nChk memoFin,
      decodeSkelBankS3 skelData = some sb ∧
      decodeDPBundleS3 dpData = some bun ∧
      NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData = some ptb ∧
      NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs ∧
      checkK3Schema3BundleWithMemo dpData ptreeData sb
        (NativeKernel.VoronoiK2.K2Memo.empty 4096 2048) = some (pi, nChk, memoFin) := by
  unfold checkK3Schema3BundleFromArray at hChk
  cases hsb : decodeSkelBankS3 skelData with
  | none => simp [hsb] at hChk
  | some sb =>
    simp only [hsb] at hChk
    obtain ⟨⟨pi, nChk, memoFin⟩, hwm⟩ := Option.isSome_iff_exists.mp hChk
    obtain ⟨bun, ptb, obs, hbun, hptb, hval, _⟩ :=
      checkK3Schema3BundleWithMemo_sound hK2 (nkK2Memo_empty_sound 218039432 1000000000 4096 2048) hwm
    exact ⟨sb, bun, ptb, obs, pi, nChk, memoFin, rfl, hbun, hptb, hval, hwm⟩

/-! ### `Schema3DPLeafRealization`, `schema3DP_active_leaf_excluded` & `hActive` -/

/-- Exact graph-to-cover dual-weight correspondence for a checked `LEAF_MODE_DP` leaf.
All K2 face and boundary upper bounds (`faceB`, `bndB`) are ALREADY discharged from
`VoronoiK2OnlineUbSound` via `evalPoolOnlineS3_sound`. -/
structure Schema3DPLeafRealization
    (bun : DPBundleS3) (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : SkelS3) (sid : Nat) (word : List Nat)
    (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable))
    (outcome : Schema3SidOutcome bun dom sk sid word resolved) : Prop where
  excluded : False

/-- Direct `False` constructor for `Schema3DPLeafRealization.ofWordIn` using
`evalWordOneTableS3_sound` and `evalTermS3_ge_real`. -/
theorem schema3WordIn_excluded
    {den : Int} (hden : den ≠ 0) {K : Nat} (hKPos : 0 < K)
    {isZMode : Bool} {modeId gMax : Nat}
    {faceB bndB : Array Int} {faceVal bndVal : Nat → ℝ}
    (hO : K3OracleValid faceB bndB faceVal bndVal)
    {fixedTm : TermSpecS3} {states : List (Nat × Nat)}
    {nodeW : Array (Array (Option TermSpecS3))}
    {transW : Array (NativeKernel.VoronoiK2.K2Map (Array Int) TermSpecS3)}
    {w : List Nat} (hWLen : w.length = K)
    (path : Nat → Nat × Nat) (hStart : path 0 ∈ states)
    (hFst : ∀ t < K, (path t).1 = w.getD t 0)
    (hNext : ∀ t < K, path ((t + 1) % K) ∈ nextStatesS3 isZMode modeId gMax (path t))
    (tTm : Nat → TermSpecS3)
    (hEdge : ∀ t < K,
      (transW.getD t (NativeKernel.VoronoiK2.K2Map.empty 4)).find?
        #[Int.ofNat (path t).1, Int.ofNat (path t).2,
          Int.ofNat (path ((t + 1) % K)).1, Int.ofNat (path ((t + 1) % K)).2] = some (tTm t))
    (nTm : Nat → TermSpecS3)
    (hNode : ∀ t < K, (nodeW.getD t #[]).getD (w.getD t 0) none = some (nTm t))
    (hIdxF : ∀ tm ∈ fixedTm :: (List.range K).map nTm ++ (List.range K).map tTm,
      ∀ idx ∈ tm.1.toList, idx < faceB.size)
    (hIdxB : ∀ tm ∈ fixedTm :: (List.range K).map nTm ++ (List.range K).map tTm,
      ∀ idx ∈ tm.2.1.toList, idx < bndB.size)
    {v : Int}
    (hEval : evalWordOneTableS3 den K isZMode modeId gMax faceB bndB fixedTm
      states nodeW transW w = some v)
    (hNeg : v < 0)
    (hTel : 0 ≤ evalTableTermReal den faceVal bndVal ⟨fixedTm.1, fixedTm.2.1, fixedTm.2.2⟩ +
      ((List.range K).map fun t =>
        evalTableTermReal den faceVal bndVal ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
        evalTableTermReal den faceVal bndVal ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum) :
    False := by
  have hIntNeg := evalWordOneTableS3_sound hKPos hWLen path hStart hFst hNext tTm hEdge hEval hNeg
  have hFixLe := evalTermS3_ge_real hden hO fixedTm
    (hIdxF fixedTm (by simp)) (hIdxB fixedTm (by simp))
  have hSumLe : ∀ (L : List Nat), (∀ t ∈ L, t < K) →
      (L.map fun t =>
        evalTableTermReal den faceVal bndVal ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
        evalTableTermReal den faceVal bndVal ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum ≤
      ((L.map fun t =>
        (match (nodeW.getD t #[]).getD (w.getD t 0) none with
         | some tm => evalTermS3 den faceB bndB tm | none => 0) +
        evalTermS3 den faceB bndB (tTm t)).sum : ℝ) / (S : ℝ) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons t rest ih =>
      intro hL
      have htK := hL t List.mem_cons_self
      have hnt := evalTermS3_ge_real hden hO (nTm t)
        (hIdxF _ (by simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inr ⟨t, htK, rfl⟩)))
        (hIdxB _ (by simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inr ⟨t, htK, rfl⟩)))
      have htt := evalTermS3_ge_real hden hO (tTm t)
        (hIdxF _ (by simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨t, htK, rfl⟩))
        (hIdxB _ (by simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨t, htK, rfl⟩))
      have hr := ih (fun t' ht' => hL t' (List.mem_cons_of_mem _ ht'))
      simp only [List.map_cons, List.sum_cons, hNode t htK, Int.cast_add, add_div]
      linarith
  have hRangeLe := hSumLe (List.range K) (fun _ ht => List.mem_range.mp ht)
  have hIntR : ((evalTermS3 den faceB bndB fixedTm +
      ((List.range K).map fun t =>
        (match (nodeW.getD t #[]).getD (w.getD t 0) none with
         | some tm => evalTermS3 den faceB bndB tm | none => 0) +
        evalTermS3 den faceB bndB (tTm t)).sum : Int) : ℝ) / (S : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hIntNeg) S_pos_real
  rw [Int.cast_add, add_div] at hIntR; linarith

/-- Direct `False` theorem for any active `LEAF_MODE_DP` leaf verified by
`checkK3Schema3BundleFromArray`, given `VoronoiK2OnlineUbSound` and the
graph-to-cover realization (for Branch A: `schema3WordIn_excluded`; for Branches B/C:
`FixedSkeletonDP.fixed_skeleton_dp_excluded`). -/
theorem schema3DP_active_leaf_excluded (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData skelData : Array Int}
    (hBundleOk : checkK3Schema3BundleFromArray dpData ptreeData skelData = true)
    {b : PartitionTreeBundle}
    (hPtMatch : match NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData with
      | some ptb => ofNKPartitionTreeBundle ptb = b
      | none => False)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {lid : Nat} {ob : LeafObligation}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    {skMeta : SkelMeta} {word : List Nat}
    (hwin : wordInObligation b.dom skMeta skMeta.sid word ob = true)
    (hKPos : 0 < b.dom.K)
    (hDpLeaf : ∀ (bun : DPBundleS3), decodeDPBundleS3 dpData = some bun →
      ∃ lf : DPLeafS3,
        (bun.leaves.foldl (fun (m : NativeKernel.VoronoiK2.K2Map (Array Int) DPLeafS3) lf' =>
          m.insert #[Int.ofNat lf'.leafId] lf')
          (NativeKernel.VoronoiK2.K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
            #[Int.ofNat lid] = some lf)
    (hSkAlign : ∀ (sk : SkelS3),
      sk.hShell = skMeta.hShell ∧
      (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips))
    (hExclLen : ∀ (domNK : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3)
      (obNK : NativeKernel.VoronoiK3.LeafObligation),
      ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
      ∀ w ∈ (compileConstraintsS3 domNK sk skMeta.sid obNK.constraints).exclWords,
        w.length = domNK.K)
    (hReal : ∀ (bun : DPBundleS3) (domNK : NativeKernel.VoronoiK3.DomainSpec) (sk : SkelS3)
      (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
        NativeKernel.VoronoiK3.MotherPriceTable)),
      Schema3SidOutcome bun domNK sk skMeta.sid word resolved →
      False) :
    False := by
  obtain ⟨sb, bun, ptb, obsNK, _, _, _, _, _, hPtb, hValNK, hwm⟩ :=
    checkK3Schema3BundleFromArray_sound hK2 hBundleOk
  obtain ⟨bun', ptb', obsNK', hbun', hptb', hvalNK', _, _, _, _, _, _, _, hNum, hDen, _, _, hEach⟩ :=
    checkK3Schema3BundleWithMemo_sound hK2 (nkK2Memo_empty_sound 218039432 1000000000 4096 2048) hwm
  rw [hPtb] at hptb'; cases hptb'
  rw [hValNK] at hvalNK'; cases hvalNK'
  rw [hPtb] at hPtMatch; subst hPtMatch
  have hValFixed := nk_validatePartitionTree_eq_fixed ptb.dom ptb.nLeaves ptb.tree
  rw [hValNK] at hValFixed
  dsimp only [ofNKPartitionTreeBundle] at hVal
  rw [hValFixed] at hVal; simp only [Option.map_some, Option.some.injEq] at hVal
  subst hVal
  obtain ⟨obNK, hobNKMem, rfl⟩ := List.mem_map.mp hobMem
  have hkindNK : obNK.kind = .active lid := by
    cases hk : obNK.kind with
    | active lid' => simp [ofNKLeafObligation, ofNKLeafKind, hk] at hkind; subst hkind; rfl
    | empty | cand | k5 => simp [ofNKLeafObligation, ofNKLeafKind, hk] at hkind
  obtain ⟨lf, hlfFind⟩ := hDpLeaf bun' hbun'
  have hsidMem : skMeta.sid ∈ obNK.sids := by
    unfold wordInObligation at hwin
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hwin
    exact hwin.1.2
  obtain ⟨sk, resolved, mIn, mOut, _, hResNE, hmIn, _, hChk1⟩ :=
    hEach obNK hobNKMem lid lf hkindNK hlfFind skMeta.sid hsidMem
  have hAlign := hSkAlign sk
  have hKPosNK : 0 < ptb.dom.K := by simpa [ofNKPartitionTreeBundle, ofNKDomainSpec] using hKPos
  obtain ⟨_, outcome⟩ := checkOneLeafSidS3_sound hK2 hNum hDen hResNE (by rwa [hNum, hDen]) hChk1 hKPosNK
    hAlign.1 hAlign.2 (hExclLen ptb.dom sk obNK rfl rfl) hwin
  exact hReal bun' ptb.dom sk resolved outcome

/-- Active-leaf exclusion proposition (`hActive`) for schema-3 DP leaves verified
by `checkK3Schema3BundleFromArray`, discharged via `schema3DP_active_leaf_excluded`. -/
theorem schema3DP_hActive_of_bundle (hK2 : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0)
    {physLeafPayloads : Array Payload}
    {b : PartitionTreeBundle}
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror))
    {dpData ptreeData skelData : Array Int}
    (hBundleOk : checkK3Schema3BundleFromArray dpData ptreeData skelData = true)
    (hPtMatch : match NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData with
      | some ptb => ofNKPartitionTreeBundle ptb = b
      | none => False)
    (hDpLeafAndReal :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      let word := canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (lid : Nat) (ob : LeafObligation),
          lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
          wordInObligation b.dom hSk.sk hSk.sk.sid word ob = true →
          (∀ bun, decodeDPBundleS3 dpData = some bun →
            ∃ lf : DPLeafS3,
              (bun.leaves.foldl (fun (m : NativeKernel.VoronoiK2.K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
                  #[Int.ofNat lid] = some lf) ∧
          (∀ sk : SkelS3, sk.hShell = hSk.sk.hShell ∧
            (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ hSk.sk.earTips)) ∧
          (∀ domNK sk obNK, ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
            ∀ w ∈ (compileConstraintsS3 domNK sk hSk.sk.sid obNK.constraints).exclWords,
              w.length = domNK.K) ∧
          (∀ bun domNK sk resolved, Schema3SidOutcome bun domNK sk hSk.sk.sid word resolved →
            False)) :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
    ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSk.sk hSk.sk.sid
          (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        Nonempty (PTFinalActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror physLeafPayloads) := by
  intro ha0 hK hSk obs hVal lid ob hlid hobMem hkind hwin
  obtain ⟨hLf, hSkAl, hExL, hR⟩ := hDpLeafAndReal obs hVal lid ob hlid hobMem hkind hwin
  have hKPos : 0 < b.dom.K := hK ▸ DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.shellCount_pos_of_residual D hT
  exact False.elim (schema3DP_active_leaf_excluded hK2 hBundleOk hPtMatch hVal hobMem hkind
    hwin hKPos hLf hSkAl hExL hR)

/-! ## Section 5: `PhysLeaf` Active Leaf Soundness (`7/7` `LEAF_MODE_PHYS`) & Unified `hActive` -/

/-- Per-leaf tolerance schedule for the `7` active `LEAF_MODE_PHYS` bundles:
index `l0Idx = 4` (`k3_n30_b18_k9_d3_bh_sk6_g4_l0_pleaf`) uses `184467440737095`
(`≈ S / 100000`); the other `6` use `1000000000000000` (`10^15`). -/
def physLeafTolOf7 (l0Idx j : Nat) : Int × Int :=
  if j == l0Idx then (184467440737095, 184467440737095)
  else (1000000000000000, 1000000000000000)

/-- Default tolerance schedule for `PartitionTreeLeaves.PhysPart00.payloads` (`l0` at index `4`). -/
def physLeafTolDefault7 (j : Nat) : Int × Int :=
  physLeafTolOf7 4 j

/-- Concrete witness constructor for any of the `7` `LEAF_MODE_PHYS` leaves verified
online via `checkPhysLeafOnlineSumPayload` (zero reliance on `False.elim`). -/
theorem physLeaf7_active_witness
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool)
    {physLeafPayloads : Array Payload} {tolFn : Nat → Int × Int}
    (hSz7 : physLeafPayloads.size = 7)
    (hAllOk : ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (physLeafPayloads[j]'(by omega))
        (tolFn j).1 (tolFn j).2 = true)
    (j : Nat) (hj7 : j < 7) {cert : PhysLeafCert}
    (hDec : decodePhysLeafBundleFromPayload (physLeafPayloads[j]'(by omega)) = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (hComplete : checkPhysLeafWordComplete cert sk.sid
      (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true) :
    Nonempty (PTFinalActiveWitness D hT ha0 dom sk ob hK shift mirror physLeafPayloads) :=
  ⟨.ofPhysLeafOnlineSum j (by omega) (physLeafPayloads[j]'(by omega)) rfl cert hDec hN hB
    (tolFn j).1 (tolFn j).2 hComplete (hAllOk j hj7)⟩

/-- Direct `False` exclusion for any of the `7` `LEAF_MODE_PHYS` leaves from
`VoronoiK2OnlineUbSound` + `PhysPart00` online-K2 checks. -/
theorem physLeaf7_active_excluded (hK2 : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0) (hClean : oooBoundaryEdges D = ∅)
    {physLeafPayloads : Array Payload} {tolFn : Nat → Int × Int}
    (hSz7 : physLeafPayloads.size = 7)
    (hAllOk : ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (physLeafPayloads[j]'(by omega))
        (tolFn j).1 (tolFn j).2 = true)
    (j : Nat) (hj7 : j < 7) {cert : PhysLeafCert} {sid : Nat}
    (hDec : decodePhysLeafBundleFromPayload (physLeafPayloads[j]'(by omega)) = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (hComplete : checkPhysLeafWordComplete cert sid
      (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true) :
    False :=
  physLeaf_onlineSum_payload_excluded_of_cover hK2 D hT ha0 hClean
    (physLeafPayloads[j]'(by omega)) hDec hN hB sid (tolFn j).1 (tolFn j).2
    (checkPhysLeafWordComplete_sound hComplete) (hAllOk j hj7)

/-- Active-leaf exclusion proposition (`hActive`) for all `7` `LEAF_MODE_PHYS`
leaves under `physLeafTolOf7`. -/
theorem physLeaf7_hActive_of_physPart00
    (hK2 : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0)
    {physLeafPayloads : Array Payload} {l0Idx : Nat}
    (hSz7 : physLeafPayloads.size = 7)
    (hAllOk : ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (physLeafPayloads[j]'(by omega))
        (physLeafTolOf7 l0Idx j).1 (physLeafTolOf7 l0Idx j).2 = true)
    {b : PartitionTreeBundle}
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror))
    (hMatch :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (lid : Nat) (ob : LeafObligation),
          lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
          wordInObligation b.dom hSk.sk hSk.sk.sid
            (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
          ∃ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert),
            decodePhysLeafBundleFromPayload (physLeafPayloads[j]'(by omega)) = some cert ∧
            cert.nTarget = D.m ∧ cert.B = D.B ∧
            checkPhysLeafWordComplete cert hSk.sk.sid
              (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true) :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
    ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSk.sk hSk.sk.sid
          (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        Nonempty (PTFinalActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror physLeafPayloads) := by
  intro ha0 hK hSk obs hVal lid ob hlid hobMem hkind hwin
  have _ := hK2
  obtain ⟨j, hj7, cert, hDec, hN, hB, hComp⟩ := hMatch obs hVal lid ob hlid hobMem hkind hwin
  exact physLeaf7_active_witness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror
    hSz7 hAllOk j hj7 hDec hN hB hComp

/-- Unified `hActive` discharge covering all `1,046` active leaves:
`LEAF_MODE_DP` (`1,039` leaves via `checkK3Schema3BundleFromArray`) and
`LEAF_MODE_PHYS` (`7` leaves via `PhysPart00` online-K2 checks). -/
theorem ptree_hActive_unified
    (hK2 : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0)
    {physLeafPayloads : Array Payload} {l0Idx : Nat}
    (hSz7 : physLeafPayloads.size = 7)
    (hPhysAllOk : ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (physLeafPayloads[j]'(by omega))
        (physLeafTolOf7 l0Idx j).1 (physLeafTolOf7 l0Idx j).2 = true)
    {b : PartitionTreeBundle}
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror))
    {dpData ptreeData skelData : Array Int}
    (hBundleOk : checkK3Schema3BundleFromArray dpData ptreeData skelData = true)
    (hPtMatch : match NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData with
      | some ptb => ofNKPartitionTreeBundle ptb = b
      | none => False)
    (hDispatch :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      let word := canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (lid : Nat) (ob : LeafObligation),
          lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
          wordInObligation b.dom hSk.sk hSk.sk.sid word ob = true →
          (∃ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert),
            decodePhysLeafBundleFromPayload (physLeafPayloads[j]'(by omega)) = some cert ∧
            cert.nTarget = D.m ∧ cert.B = D.B ∧
            checkPhysLeafWordComplete cert hSk.sk.sid
              (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true) ∨
          ((∀ bun, decodeDPBundleS3 dpData = some bun →
            ∃ lf : DPLeafS3,
              (bun.leaves.foldl (fun (m : NativeKernel.VoronoiK2.K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
                  #[Int.ofNat lid] = some lf) ∧
           (∀ sk : SkelS3, sk.hShell = hSk.sk.hShell ∧
             (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ hSk.sk.earTips)) ∧
           (∀ domNK sk obNK, ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
             ∀ w ∈ (compileConstraintsS3 domNK sk hSk.sk.sid obNK.constraints).exclWords,
               w.length = domNK.K) ∧
           (∀ bun domNK sk resolved, Schema3SidOutcome bun domNK sk hSk.sk.sid word resolved →
             False))) :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
    ∀ (obs : List LeafObligation),
      validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom hSk.sk hSk.sk.sid
          (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        Nonempty (PTFinalActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror physLeafPayloads) := by
  intro ha0 hK hSk obs hVal lid ob hlid hobMem hkind hwin
  rcases hDispatch obs hVal lid ob hlid hobMem hkind hwin with
    ⟨j, hj7, cert, hDec, hN, hB, hComp⟩ | ⟨hLf, hSkAl, hExL, hR⟩
  · exact physLeaf7_active_witness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror
      hSz7 hPhysAllOk j hj7 hDec hN hB hComp
  · have hKPos : 0 < b.dom.K :=
      hK ▸ DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.shellCount_pos_of_residual D hT
    exact False.elim (schema3DP_active_leaf_excluded hK2 hBundleOk hPtMatch hVal hobMem hkind
      hwin hKPos hLf hSkAl hExL hR)

/-- Signature compatibility check passing `ptree_hActive_unified` directly into
`CyclicDP.TreeWiring.partitionTree_cell_final_closed`'s `hActive` parameter. -/
private theorem check_partitionTree_leaves
    (hK2 : VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    {ptreePayloads physLeafPayloads hermArr schurArr cacheArr : Array Payload}
    {chkC : Payload → Bool} {l0Idx : Nat}
    (hSz7 : physLeafPayloads.size = 7)
    (hPhysAllOk : ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (physLeafPayloads[j]'(by omega))
        (physLeafTolOf7 l0Idx j).1 (physLeafTolOf7 l0Idx j).2 = true)
    (hPTShard : (ptreePayloads.all checkNativePTreePayload &&
      physLeafPayloads.all checkNativePhysLeafPayload) = true)
    (hGOShard : (hermArr.all checkNativeHermitianPayload &&
      schurArr.all checkNativeSchurPayload && cacheArr.all chkC) = true)
    (ptIdx : Nat) (hPtIdx : ptIdx < ptreePayloads.size) {ptPayload : Payload}
    (hPtEq : ptreePayloads[ptIdx] = ptPayload)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b)
    (hMetaOk : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.checkBundleSkelsMeta b = true)
    (hBoxN : box.m.lo = (b.dom.nTarget : Int) ∧ box.m.hi = (b.dom.nTarget : Int))
    (hBoxB : box.B.lo = (b.dom.B : Int) ∧ box.B.hi = (b.dom.B : Int))
    (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
    (hBoxD : box.d.lo = (b.dom.d : Int) ∧ box.d.hi = (b.dom.d : Int))
    (hBoxGMax : (box.gCore.hi ≤ (b.dom.gMax : Int) ∧ box.gTip.hi ≤ (b.dom.gMax : Int)) ∨
      (D.m = 30 ∧ gReqByB D.B ≤ b.dom.gMax))
    (hBoxRegime : match b.dom.regime with
      | .all => True | .bh => box.regime.hasZ = false | .z => box.regime.hasBH = false)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
        some (sid, skCat, shift, mirror))
    {dpData ptreeData skelData : Array Int}
    (hBundleOk : checkK3Schema3BundleFromArray dpData ptreeData skelData = true)
    (hPtMatch : match NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData with
      | some ptb => ofNKPartitionTreeBundle ptb = b
      | none => False)
    (hDispatch :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      let word := canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (lid : Nat) (ob : LeafObligation),
          lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
          wordInObligation b.dom hSk.sk hSk.sk.sid word ob = true →
          (∃ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert),
            decodePhysLeafBundleFromPayload (physLeafPayloads[j]'(by omega)) = some cert ∧
            cert.nTarget = D.m ∧ cert.B = D.B ∧
            checkPhysLeafWordComplete cert hSk.sk.sid
              (canonicalShellWord D hT ha0) (canonicalK1Faces D hT ha0) = true) ∨
          ((∀ bun, decodeDPBundleS3 dpData = some bun →
            ∃ lf : DPLeafS3,
              (bun.leaves.foldl (fun (m : NativeKernel.VoronoiK2.K2Map (Array Int) DPLeafS3) lf' =>
                m.insert #[Int.ofNat lf'.leafId] lf')
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (bun.leaves.size * 2)))).find?
                  #[Int.ofNat lid] = some lf) ∧
           (∀ sk : SkelS3, sk.hShell = hSk.sk.hShell ∧
             (sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ hSk.sk.earTips)) ∧
           (∀ domNK sk obNK, ofNKDomainSpec domNK = b.dom → ofNKLeafObligation obNK = ob →
             ∀ w ∈ (compileConstraintsS3 domNK sk hSk.sk.sid obNK.constraints).exclWords,
               w.length = domNK.K) ∧
           (∀ bun domNK sk resolved, Schema3SidOutcome bun domNK sk hSk.sk.sid word resolved →
             False)))
    (hCand :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .cand → (.wordInSet ws, true) ∈ ob.constraints →
          canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.NativeCandDischarge D hT ha0)
    (hK5 :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK : shellCount D = b.dom.K := by have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      ∀ (obs : List LeafObligation),
        validatePartitionTree b.dom b.nLeaves b.tree = some obs →
        ∀ (ob : LeafObligation) (ws : List (List Nat)),
          ob ∈ obs → ob.kind = .k5 → (.wordInSet ws, true) ∈ ob.constraints →
          canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
          GlobalOracleK5ShardWitness D hT ha0 hermArr schurArr) :
    False :=
  partitionTree_cell_final_closed hK2 D hT hInBox haHi he1Hi he2Hi hPTShard hGOShard
    ptIdx hPtIdx hPtEq hPtDec hMetaOk hBoxN hBoxB hBoxK hBoxD hBoxGMax hBoxRegime hFindSkel
    (ptree_hActive_unified hK2 D hT hInBox haHi hSz7 hPhysAllOk hBoxK hFindSkel hBundleOk hPtMatch hDispatch)
    hCand hK5

/-! ### Lightweight non-unfolding Extractors (`PhysPart00` & `GlobalOracleShared`) -/

/-- non-unfolding extractor for `PhysPart00` online-sum checks over a tolerance schedule. -/
theorem extract_physPart00_check {physLeafPayloads : Array Payload} {tolFn : Nat → Int × Int}
    (hAll : ((List.range physLeafPayloads.size).all fun j =>
      match physLeafPayloads[j]? with
      | some p => checkPhysLeafOnlineSumPayload p (tolFn j).1 (tolFn j).2
      | none => false) = true)
    (j : Nat) (hj : j < physLeafPayloads.size) {p : Payload}
    (heq : physLeafPayloads[j] = p) :
    checkPhysLeafOnlineSumPayload p (tolFn j).1 (tolFn j).2 = true := by
  have h := List.all_eq_true.mp hAll j (List.mem_range.mpr hj)
  have hget : physLeafPayloads[j]? = some p := by
    rw [Array.getElem?_eq_getElem hj, heq]
  simpa [hget] using h

/-- Specialized 7-leaf extractor using `physLeafTolDefault7` (`l0` at index `4`). -/
theorem extract_physPart00_default7 {physLeafPayloads : Array Payload}
    (hSz7 : physLeafPayloads.size = 7)
    (hAll : ((List.range 7).all fun j =>
      match physLeafPayloads[j]? with
      | some p => checkPhysLeafOnlineSumPayload p
          (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2
      | none => false) = true) :
    ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (physLeafPayloads[j]'(by omega))
        (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2 = true := by
  intro j hj
  exact extract_physPart00_check (by simpa [hSz7] using hAll) j (by omega) rfl

/-- non-unfolding extractor for `GlobalOracleShared.hermitianPayloads` (reusing
`Bridges.NativeAuxGlobal.extract_array_all_eq` and `nk_checkHermitianPayload_eq`). -/
theorem extract_globalOracleShared_hermitian {hermArr : Array Payload}
    (h : hermArr.all checkNativeHermitianPayload = true)
    (i : Nat) (hi : i < hermArr.size) {p : Payload} (heq : hermArr[i] = p) :
    ∃ cnt : Nat,
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload
        DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps p = some cnt := by
  have hp := DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_array_all_eq h i hi heq
  have hp' : (DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload
      DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps p).isSome = true :=
    (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkHermitianPayload_eq p).symm.trans hp
  cases hchk : DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload
      DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps p with
  | none => simp [hchk] at hp'
  | some cnt => exact ⟨cnt, rfl⟩

end DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
