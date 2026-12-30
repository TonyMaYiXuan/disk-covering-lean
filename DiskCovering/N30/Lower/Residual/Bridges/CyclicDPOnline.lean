module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
import Mathlib.Tactic

@[expose] public section

/-!
Kernel equivalence and soundness bridge for the online-K2 fixed-skeleton cyclic
DP verifier (`schema = 301`), parameterized universally over
`CompactStream.Payload` inputs and an abstract sound online K2 upper-bound
oracle (`OnlineK2Oracle`):

1. **Stream Primitives & Open-Addressing `K2Map` / `K2Memo` Soundness**:
   Exact equivalence of tail-recursive stream loops (`allIdx`, `anyIdx`,
   `allArray`, `sumBoundIdxsArr`) with list specifications; entrywise soundness
   (`K2MapEntrySound`) and unconditional linear-probing completeness
   (`K2MapFullWF`, with no capacity upper-bound assumptions) for `K2Map`;
   certified online K2 memoization (`K2Memo.getOrEvalFace`,
   `K2Memo.getOrEvalBndInt`); exact `S_3`-permutation and constant-angle
   gauge-shift lemmas; and direct construction of
   `Oracles.OracleAdapter.CertifiedK2Oracle`.
2. **Hash-Bucketed DP Equivalence & Weight-Domination Theorem**:
   Exact mirror of `checkFixedSkeletonDPBucketed` and a unified Pareto
   upward-domination theorem (`checkFixedSkeletonDP_of_bucketed_dominated`)
   proving both `checkFixedSkeletonDPBucketed cert = true →
   FixedSkeletonDP.checkFixedSkeletonDP cert = true` and exact transfer from
   max-weight deduplicated transition edges (`bestMap`) back to the full
   materialized transition graph (`rawCert`) including dead unreachable
   `earCarryG` branches.
3. **Exact Online-K2 `k301` Decoder, Graph Builder & Automaton Completeness**:
   Bit-for-bit mirror of the online `k301` decoder, skeleton metadata builder,
   6-move ring-DP state/transition generator (`d3States`, `d3NextStates`),
   `e1` boundary-phase sequence generator (`psiSeqTrans301`), 3-step single-`C6`
   cap generator (`buildCapEdges301`), and `checkK301FullWithMemo` /
   `checkK301FullFromArray` / `checkK301FullFromPayload`, together with exact
   proofs of 6-move step completeness, 3-step cap completeness, and
   `buildE1Moves6` reachability.
4. **Payload-Parameterized Materialization & Exclusion Theorems**:
   Proves `checkK301FullFromArray_sound` and `checkK301FullFromPayload_sound`,
   materializing for every skeleton in the decoded payload concrete
   `FixedSkeletonDPCert`s satisfying `FixedSkeletonDP.checkFixedSkeletonDP`,
   `K301OnlineTransitionComplete` (and literal
   `CyclicDP.AutomatonSpec.K301TransitionComplete` when `e1 = 0`), header/filter/mother
   alignment, and `Oracles.OracleAdapter.CertifiedK2Oracle`, and exports
   `CompactStream.Payload`-parameterized exclusion theorems combining directly
   with `CyclicDP.AutomatonSpec.fixed_skeleton_excluded_of_core_complete`,
   `fixed_skeleton_excluded_of_core_complete_k2`,
   `k301_cycle_witness_of_coreBlockCover_c2`, and `e1` excised-ear realization.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (Q0 ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (ShellSites oooBoundaryEdges)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceLinC faceQuadA faceQuadB faceObj)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 Q0_eq_u30_frac GlobalDualWeights dualFaceWeight dualBoundaryWeight ownerPrev)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (upperPiRat upperPiRat_ge sumBoundIdxs applySparseDelta applySparseDelta_inherit
   PsiMode MotherPriceTable PriceTableDiff PriceTable resolvePriceTable
   Schema301Mode RegimeKind DPSchemaMode validateGBounds validateGBoundsAux
   VecLe vecLe_refl vecLe_trans vecDom vecDom_sound vecAdd vecAdd_length vecAdd_getD vecAdd_mono
   vecHasNeg vecHasNeg_iff paretoInsert paretoPrune pareto_prune_upward_sound
   PsiPhase PsiMove edgeMoves6 edgeMoves2
   DPFilterSpec DPState TableTermSpec DPTransEdge FixedSkeletonDPCert
   evalTableTerm evalTableTermsVec evalTableTermsVec_length
   checkDPSchemaMode checkMotherTableDiffs validE1Step initDPState advanceDPState
   acceptFinalDPState Frontier DPTable insertDP pruneDP InDP
   inDP_insertDP_self inDP_insertDP_old insertDP_length pruneDP_upward_sound
   stepDPTable preweightStepEdges preweightStepEdges_sound
   runDPIntermediate preweightAllSteps preweightAllSteps_sound
   checkSingleStartDP checkFixedSkeletonDP)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (extractedShellWord PhysicalFaceBound PhysicalBndBound PhysicalTableTelescoping
   allTablePiAngleNum fixed_skeleton_physical_excluded)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData shellRing dihedralShellRing
   centralFaces fixed_skeleton_forward_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert CertifiedK2Oracle)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (K301LocalState k301LocalCode k301ValidState k301ValidStep k301ValidCapStep
   k301LocalAt k301LocalAt_fst k301LocalAt_valid k301LocalAt_step k301ValidCapStep_of_chain
   e1ProxAt e1PhaseAt e1MoveAt buildE1Moves6 e1MoveAt_mem_edgeMoves6
   validE1Transition validE1Step_eq_validE1Transition E1StepTrace buildE1StepTrace
   buildE1StepTrace_spec k301PosAllowed WordMatchesDPFilter expectedEarCarryG
   buildDPStates buildDPStates_length capStepMatch dp_trace_accepts_of_filter
   K301TransitionComplete K301TransitionCompleteCanonical stepEarCarryG
   buildK301CycleSteps buildK301CycleSteps_length K301CycleWitness
   coreStepFaces coreStepBnd
   k301_cycle_witness_of_coreBlockCover_c2
   fixed_skeleton_excluded_of_core_complete
   fixed_skeleton_excluded_of_core_complete_k2)

/-! ## Section 1: Pure `IntStream` Primitives & Loop Equivalences -/

/-- Tail-recursive index quantifier matching `(List.range n).all f`. -/
def allIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then allIdxAux n (i + 1) f else false
  else true
termination_by n - i

@[inline] def allIdx (n : Nat) (f : Nat → Bool) : Bool :=
  allIdxAux n 0 f

/-- Tail-recursive index existential matching `(List.range n).any f`. -/
def anyIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then true else anyIdxAux n (i + 1) f
  else false
termination_by n - i

@[inline] def anyIdx (n : Nat) (f : Nat → Bool) : Bool :=
  anyIdxAux n 0 f

/-- Tail-recursive array quantifier matching `a.toList.all f`. -/
def allArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then allArrayAux a (i + 1) f else false
  else true
termination_by a.size - i

@[inline] def allArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  allArrayAux a 0 f

/-- Tail-recursive array existential matching `a.toList.any f`. -/
def anyArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then true else anyArrayAux a (i + 1) f
  else false
termination_by a.size - i

@[inline] def anyArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  anyArrayAux a 0 f

/-- Sum of `bounds[idxs[i]]` for `i ∈ [pos, idxs.size)`, returning `none` if any index is OOB. -/
def sumBoundIdxsAux (bounds : Array Int) (idxs : Array Nat) (pos : Nat) (acc : Int) : Option Int :=
  if h : pos < idxs.size then
    let idx := idxs[pos]
    if bounds.size ≤ idx then none
    else sumBoundIdxsAux bounds idxs (pos + 1) (acc + bounds.getD idx 0)
  else some acc
termination_by idxs.size - pos

@[inline] def sumBoundIdxsArr (bounds : Array Int) (idxs : Array Nat) : Option Int :=
  sumBoundIdxsAux bounds idxs 0 0

@[inline] def readInt (data : Array Int) (pos : Nat) : Option (Int × Nat) :=
  if h : pos < data.size then some (data[pos], pos + 1) else none

@[inline] def readNat (data : Array Int) (pos : Nat) : Option (Nat × Nat) :=
  match readInt data pos with
  | none => none
  | some (x, p1) => if x < 0 then none else some (x.toNat, p1)

@[inline] def readBool (data : Array Int) (pos : Nat) : Option (Bool × Nat) :=
  match readInt data pos with
  | none => none
  | some (x, p1) =>
    if x == 0 then some (false, p1)
    else if x == 1 then some (true, p1)
    else none

@[inline] def readNatPair (data : Array Int) (pos : Nat) : Option ((Nat × Nat) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) => some ((a, b), p2)

@[inline] def readNatIntPair (data : Array Int) (pos : Nat) : Option ((Nat × Int) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readInt data p1 with
    | none => none
    | some (b, p2) => some ((a, b), p2)

@[inline] def readNatTriple (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) =>
      match readNat data p2 with
      | none => none
      | some (c, p3) => some ((a, b, c), p3)

def readArrayAux {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) : Nat → Nat → Array α → Option (Array α × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readElem data pos with
    | none => none
    | some (x, pos') => readArrayAux readElem data rem pos' (acc.push x)

def readArray {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) (pos : Nat) : Option (Array α × Nat) :=
  match readNat data pos with
  | none => none
  | some (n, p1) => readArrayAux readElem data n p1 (Array.emptyWithCapacity n)

def readList {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) (pos : Nat) : Option (List α × Nat) :=
  match readArray readElem data pos with
  | none => none
  | some (arr, p1) => some (arr.toList, p1)

def readIntArray (data : Array Int) (pos : Nat) : Option (Array Int × Nat) :=
  readArray readInt data pos

def readNatArray (data : Array Int) (pos : Nat) : Option (Array Nat × Nat) :=
  readArray readNat data pos

private theorem allIdxAux_iff (n i : Nat) (f : Nat → Bool) :
    allIdxAux n i f = true ↔ ∀ j, i ≤ j → j < n → f j = true := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    rw [allIdxAux]
    simp only [hge, ↓reduceIte, true_iff]
    intro j hij hjn; omega
  | succ k ih =>
    have hlt : i < n := by omega
    rw [allIdxAux]
    simp only [hlt, ↓reduceIte]
    cases hfi : f i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have := hall i le_rfl hlt
      rw [hfi] at this; cases this
    | true =>
      simp only [↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · intro hall j hij hjn
        by_cases heq : j = i
        · subst heq; exact hfi
        · exact hall j (by omega) hjn
      · intro hall j hij hjn
        exact hall j (by omega) hjn

theorem allIdx_iff (n : Nat) (f : Nat → Bool) :
    allIdx n f = true ↔ ∀ i < n, f i = true := by
  unfold allIdx
  rw [allIdxAux_iff]
  exact ⟨fun h i hi => h i (Nat.zero_le i) hi, fun h i _ hi => h i hi⟩

theorem allIdx_eq_range_all (n : Nat) (f : Nat → Bool) :
    allIdx n f = (List.range n).all f := by
  apply Bool.eq_iff_iff.mpr
  rw [allIdx_iff, List.all_eq_true]
  exact ⟨fun h i hi => h i (List.mem_range.mp hi), fun h i hi => h i (List.mem_range.mpr hi)⟩

private theorem allArrayAux_iff {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    allArrayAux a i f = true ↔ ∀ (j : Nat) (hj : j < a.size), i ≤ j → f a[j] = true := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬(i < a.size) := by omega
    rw [allArrayAux]
    simp only [hge, ↓reduceDIte, true_iff]
    intro j hj hij; omega
  | succ k ih =>
    have hlt : i < a.size := by omega
    rw [allArrayAux]
    simp only [hlt, ↓reduceDIte]
    cases hfi : f a[i] with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have := hall i hlt le_rfl
      rw [hfi] at this; cases this
    | true =>
      simp only [↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · intro hall j hj hij
        by_cases heq : j = i
        · subst heq; exact hfi
        · exact hall j hj (by omega)
      · intro hall j hj hij
        exact hall j hj (by omega)

theorem allArray_iff {α : Type} (a : Array α) (f : α → Bool) :
    allArray a f = true ↔ ∀ (j : Nat) (hj : j < a.size), f a[j] = true := by
  unfold allArray
  rw [allArrayAux_iff]
  exact ⟨fun h j hj => h j hj (Nat.zero_le j), fun h j hj _ => h j hj⟩

theorem allArray_eq_toList_all {α : Type} (a : Array α) (f : α → Bool) :
    allArray a f = a.toList.all f := by
  apply Bool.eq_iff_iff.mpr
  rw [allArray_iff, List.all_eq_true]
  constructor
  · intro h x hx
    rw [Array.mem_toList_iff] at hx
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    exact h j hj
  · intro h j hj
    exact h a[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hj))

private theorem sumBoundIdxsAux_eq (bounds : Array Int) (idxs : Array Nat) (pos : Nat) (acc : Int) :
    sumBoundIdxsAux bounds idxs pos acc =
      (sumBoundIdxs bounds (idxs.toList.drop pos)).map (acc + ·) := by
  induction hn : idxs.size - pos generalizing pos acc with
  | zero =>
    have hge : ¬(pos < idxs.size) := by omega
    rw [sumBoundIdxsAux]
    simp only [hge, ↓reduceDIte]
    have hdrop : idxs.toList.drop pos = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    simp [hdrop, sumBoundIdxs]
  | succ k ih =>
    have hlt : pos < idxs.size := by omega
    rw [sumBoundIdxsAux]
    simp only [hlt, ↓reduceDIte]
    have hdrop : idxs.toList.drop pos = idxs[pos] :: idxs.toList.drop (pos + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hdrop, sumBoundIdxs]
    by_cases hoob : bounds.size ≤ idxs[pos]
    · simp [hoob]
    · simp only [hoob, ↓reduceIte]
      rw [ih (pos + 1) (acc + bounds.getD idxs[pos] 0) (by omega)]
      cases hsub : sumBoundIdxs bounds (idxs.toList.drop (pos + 1)) with
      | none => rfl
      | some v =>
        simp only [Option.map_some, Option.some.injEq]
        omega

theorem sumBoundIdxsArr_eq_sumBoundIdxs (bounds : Array Int) (idxs : Array Nat) :
    sumBoundIdxsArr bounds idxs = sumBoundIdxs bounds idxs.toList := by
  unfold sumBoundIdxsArr
  rw [sumBoundIdxsAux_eq]
  simp only [List.drop_zero]
  cases sumBoundIdxs bounds idxs.toList <;> simp

theorem sumBoundIdxs_eq_some_of_lt (bounds : Array Int) :
    ∀ (idxs : List Nat), (∀ i ∈ idxs, i < bounds.size) →
      ∃ v, sumBoundIdxs bounds idxs = some v := by
  intro idxs
  induction idxs with
  | nil => intro _; exact ⟨0, rfl⟩
  | cons idx rest ih =>
    intro hlt
    have h0 : idx < bounds.size := hlt idx List.mem_cons_self
    obtain ⟨v, hv⟩ := ih (fun i hi => hlt i (List.mem_cons_of_mem _ hi))
    refine ⟨bounds.getD idx 0 + v, ?_⟩
    simp [sumBoundIdxs, Nat.not_le.mpr h0, hv]

theorem array_getD_eq_getElem {α : Type*} (a : Array α) {i : Nat} (hi : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

/-! ## Section 2: `K2Map`, `K2Memo`, Abstract `OnlineK2Oracle`, & Gauge-Shift Soundness -/

@[inline] def mix64 (x : UInt64) : UInt64 :=
  let x1 := (x ^^^ (x >>> (30 : UInt64))) * (0xbf58476d1ce4e5b9 : UInt64)
  let x2 := (x1 ^^^ (x1 >>> (27 : UInt64))) * (0x94d049bb133111eb : UInt64)
  x2 ^^^ (x2 >>> (31 : UInt64))

@[inline] def hashInt64Mix (h : UInt64) (z : Int) : UInt64 :=
  let tag : UInt64 := if 0 ≤ z then 0 else 1
  let mag : UInt64 := z.natAbs.toUInt64
  mix64 (h ^^^ (tag * 0x9e3779b97f4a7c15) ^^^ mag)

class K2Key (α : Type) where
  hashK : α → UInt64
  beqK : α → α → Bool

class LawfulK2Key (α : Type) [K2Key α] : Prop where
  beqK_iff : ∀ a b : α, K2Key.beqK a b = true ↔ a = b

structure K2Map (α β : Type) where
  buckets : Array (Option (α × β))
  size : Nat
  deriving Inhabited

def K2Map.empty {α β : Type} (cap : Nat := 1024) : K2Map α β :=
  let c := if cap < 16 then 16 else cap
  ⟨Array.replicate c none, 0⟩

def K2Map.findAux {α β : Type} [K2Key α] (bkts : Array (Option (α × β))) (k : α) :
    Nat → Nat → Option β
  | 0, _ => none
  | rem + 1, idx =>
    match bkts.getD idx none with
    | none => none
    | some (k', v) =>
      if K2Key.beqK k' k then some v
      else
        let nxt := if idx + 1 == bkts.size then 0 else idx + 1
        K2Map.findAux bkts k rem nxt

def K2Map.find? {α β : Type} [K2Key α] (m : K2Map α β) (k : α) : Option β :=
  if m.buckets.size == 0 then none
  else
    let idx := (K2Key.hashK k % m.buckets.size.toUInt64).toNat
    K2Map.findAux m.buckets k m.buckets.size idx

def K2Map.putRawAux {α β : Type} [K2Key α] (bkts : Array (Option (α × β))) (k : α) (v : β) :
    Nat → Nat → Array (Option (α × β)) × Bool
  | 0, _ => (bkts, false)
  | rem + 1, idx =>
    match bkts.getD idx none with
    | none => (bkts.set! idx (some (k, v)), true)
    | some (k', _) =>
      if K2Key.beqK k' k then (bkts.set! idx (some (k, v)), false)
      else
        let nxt := if idx + 1 == bkts.size then 0 else idx + 1
        K2Map.putRawAux bkts k v rem nxt

def K2Map.rehash {α β : Type} [K2Key α] (m : K2Map α β) (newCap : Nat) : K2Map α β :=
  let b0 : Array (Option (α × β)) := Array.replicate newCap none
  let (b1, sz) := m.buckets.foldl (fun (acc, cnt) ent =>
    match ent with
    | none => (acc, cnt)
    | some (k, v) =>
      let idx := (K2Key.hashK k % newCap.toUInt64).toNat
      let (acc', added) := K2Map.putRawAux acc k v newCap idx
      (acc', if added then cnt + 1 else cnt)) (b0, 0)
  ⟨b1, sz⟩

def K2Map.insert {α β : Type} [K2Key α] (m : K2Map α β) (k : α) (v : β) : K2Map α β :=
  let m' := if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m
  let cap := m'.buckets.size
  let idx := (K2Key.hashK k % cap.toUInt64).toNat
  let (b', added) := K2Map.putRawAux m'.buckets k v cap idx
  ⟨b', if added then m'.size + 1 else m'.size⟩

instance : K2Key Nat where
  hashK n := mix64 (n.toUInt64 ^^^ 0x9e3779b97f4a7c15)
  beqK a b := a == b

instance : LawfulK2Key Nat where
  beqK_iff a b := by simp [K2Key.beqK]

instance : K2Key (Array Int) where
  hashK a := a.foldl hashInt64Mix 14695981039346656037
  beqK a b := a.size == b.size && allIdx a.size fun i => a.getD i 0 == b.getD i 0

instance : LawfulK2Key (Array Int) where
  beqK_iff a b := by
    simp only [K2Key.beqK, Bool.and_eq_true, beq_iff_eq, allIdx_iff]
    constructor
    · rintro ⟨hsz, hall⟩
      apply Array.ext hsz
      intro i hi1 hi2
      have h := hall i hi1
      rwa [array_getD_eq_getElem a hi1, array_getD_eq_getElem b hi2] at h
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl⟩

structure FaceKey where
  den : Int
  p0 : Int
  l0 : Int
  m0 : Int
  p1 : Int
  l1 : Int
  m1 : Int
  p2 : Int
  l2 : Int
  m2 : Int
  deriving DecidableEq, Inhabited

instance : K2Key FaceKey where
  hashK k :=
    let h := hashInt64Mix 14695981039346656037 k.den
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p0) k.l0) k.m0
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p1) k.l1) k.m1
    hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p2) k.l2) k.m2
  beqK a b :=
    a.den == b.den && a.p0 == b.p0 && a.l0 == b.l0 && a.m0 == b.m0 &&
    a.p1 == b.p1 && a.l1 == b.l1 && a.m1 == b.m1 &&
    a.p2 == b.p2 && a.l2 == b.l2 && a.m2 == b.m2

instance : LawfulK2Key FaceKey where
  beqK_iff a b := by
    cases a; cases b
    simp [K2Key.beqK]
    tauto

structure BndKeyInt where
  den : Int
  L : Int
  pi : Int
  pj : Int
  lx : Int
  le : Int
  p1i : Int
  p1j : Int
  p2i : Int
  p2j : Int
  wi : Int
  wj : Int
  isCut : Bool
  deriving DecidableEq, Inhabited

instance : K2Key BndKeyInt where
  hashK k :=
    let h := hashInt64Mix 14695981039346656037 k.den
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.L) k.pi) k.pj
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.lx) k.le) k.p1i
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p1j) k.p2i) k.p2j
    let h := hashInt64Mix (hashInt64Mix h k.wi) k.wj
    mix64 (h ^^^ (if k.isCut then 1 else 0))
  beqK a b :=
    a.den == b.den && a.isCut == b.isCut && a.L == b.L && a.pi == b.pi && a.pj == b.pj &&
    a.lx == b.lx && a.le == b.le && a.p1i == b.p1i && a.p1j == b.p1j &&
    a.p2i == b.p2i && a.p2j == b.p2j && a.wi == b.wi && a.wj == b.wj

instance : LawfulK2Key BndKeyInt where
  beqK_iff a b := by
    cases a; cases b
    simp [K2Key.beqK]
    tauto

structure K2Stats where
  faceTot : Nat := 0
  faceMiss : Nat := 0
  ordTot : Nat := 0
  ordMiss : Nat := 0
  adjTot : Nat := 0
  adjMiss : Nat := 0
  cutTot : Nat := 0
  cutMiss : Nat := 0
  s64Fallbacks : Nat := 0
  deriving Inhabited

structure K2Memo where
  faces : K2Map FaceKey Int
  bndsInt : K2Map BndKeyInt Int
  stats : K2Stats
  deriving Inhabited

def K2Memo.empty (fCap : Nat := 4096) (bCap : Nat := 2048) : K2Memo :=
  ⟨K2Map.empty fCap, K2Map.empty bCap, {}⟩

@[inline] def faceSpecOfKey (k : FaceKey) : FaceSpec :=
  let d := k.den.toNat
  { p0 := mkRat k.p0 d, p1 := mkRat k.p1 d, p2 := mkRat k.p2 d
    l0 := mkRat k.l0 d, l1 := mkRat k.l1 d, l2 := mkRat k.l2 d
    m0 := mkRat k.m0 d, m1 := mkRat k.m1 d, m2 := mkRat k.m2 d
    ordered := false }

@[inline] def bndSpecOfIntKey (uNum uDen : Int) (k : BndKeyInt) : BoundarySpec :=
  let d := k.den.toNat
  { qNum := uDen, qDen := uNum
    L := mkRat k.L d, pi := mkRat k.pi d, pj := mkRat k.pj d
    lx := mkRat k.lx d, le := mkRat k.le d
    p1i := mkRat k.p1i d, p1j := mkRat k.p1j d
    p2i := mkRat k.p2i d, p2j := mkRat k.p2j d
    wi := mkRat k.wi d, wj := mkRat k.wj d
    enforceLo := !k.isCut
    cutMult := if k.isCut then 2 else 0
    lMaxSq := mkRat 4 1 }

/-- Abstract proved-sound online K2 upper-bound oracle at scale `S = 2^64`.
Any verified online solver (including `Iv48`/`S64` fast branch-and-bound)
instantiates this interface in one step. -/
structure OnlineK2Oracle where
  evalFaceUpper : FaceSpec → Int → Option (Int × Bool)
  evalBndUpper : BoundarySpec → Int → Option (Int × Bool)
  face_sound : ∀ (sp : FaceSpec) (tolRaw v : Int) (fb : Bool),
    evalFaceUpper sp tolRaw = some (v, fb) →
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
      faceObj sp ρ t0 t1 t2 ≤ (v : ℝ) / (S : ℝ)
  bnd_sound : ∀ (sp : BoundarySpec) (tolRaw v : Int) (fb : Bool),
    AtScaleU30 sp →
    evalBndUpper sp tolRaw = some (v, fb) →
    ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
      boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (v : ℝ) / (S : ℝ)

def K2Memo.getOrEvalFace (oracle : OnlineK2Oracle) (memo : K2Memo) (k : FaceKey)
    (tolRaw : Int) : Option (Int × K2Memo) :=
  let st0 := { memo.stats with faceTot := memo.stats.faceTot + 1 }
  match memo.faces.find? k with
  | some v => some (v, { memo with stats := st0 })
  | none =>
    match oracle.evalFaceUpper (faceSpecOfKey k) tolRaw with
    | none => none
    | some (v, fb) =>
      let st1 := { st0 with
        faceMiss := st0.faceMiss + 1,
        s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
      some (v, { memo with faces := memo.faces.insert k v, stats := st1 })

def K2Memo.getOrEvalBndInt (oracle : OnlineK2Oracle) (memo : K2Memo) (uNum uDen : Int)
    (k : BndKeyInt) (tolOrd tolCut : Int) : Option (Int × K2Memo) :=
  let isAdj := !k.isCut && (k.wi != 0 || k.wj != 0)
  let st0 :=
    if k.isCut then { memo.stats with cutTot := memo.stats.cutTot + 1 }
    else if isAdj then { memo.stats with adjTot := memo.stats.adjTot + 1 }
    else { memo.stats with ordTot := memo.stats.ordTot + 1 }
  match memo.bndsInt.find? k with
  | some v => some (v, { memo with stats := st0 })
  | none =>
    let tol := if k.isCut || isAdj then tolCut else tolOrd
    match oracle.evalBndUpper (bndSpecOfIntKey uNum uDen k) tol with
    | none => none
    | some (v, fb) =>
      let st1 :=
        if k.isCut then { st0 with cutMiss := st0.cutMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
        else if isAdj then { st0 with adjMiss := st0.adjMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
        else { st0 with ordMiss := st0.ordMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
      some (v, { memo with bndsInt := memo.bndsInt.insert k v, stats := st1 })

/-! ### 2A. Entrywise `K2Map` Soundness & `K2Memo` Soundness -/

/-- Entrywise invariant: every occupied bucket `(k, v)` satisfies `P k v`. -/
def K2MapEntrySound {α β : Type} (P : α → β → Prop) (bkts : Array (Option (α × β))) : Prop :=
  ∀ (i : Nat) (hi : i < bkts.size) (k : α) (v : β), bkts[i] = some (k, v) → P k v

theorem k2Map_empty_entrySound {α β : Type} (P : α → β → Prop) (cap : Nat) :
    K2MapEntrySound P (K2Map.empty (α := α) (β := β) cap).buckets := by
  intro i hi k v h
  simp only [K2Map.empty, Array.getElem_replicate] at h
  cases h

theorem k2Map_findAux_sound {α β : Type} [K2Key α] [LawfulK2Key α]
    {P : α → β → Prop} {bkts : Array (Option (α × β))}
    (hs : K2MapEntrySound P bkts) (k : α) :
    ∀ (rem idx : Nat) {v : β}, K2Map.findAux bkts k rem idx = some v → P k v := by
  intro rem
  induction rem with
  | zero => intro _ _ h; simp [K2Map.findAux] at h
  | succ r ih =>
    intro idx v h
    unfold K2Map.findAux at h
    cases hget : bkts.getD idx none with
    | none => simp [hget] at h
    | some kv =>
      rcases kv with ⟨k', v'⟩
      simp only [hget] at h
      by_cases hbeq : K2Key.beqK k' k = true
      · simp only [hbeq, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hkEq : k' = k := (LawfulK2Key.beqK_iff k' k).mp hbeq
        subst hkEq
        have hlt : idx < bkts.size := by
          by_contra hge
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        rw [array_getD_eq_getElem bkts hlt] at hget
        exact hs idx hlt k' v' hget
      · have hf : K2Key.beqK k' k = false := Bool.eq_false_iff.mpr hbeq
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        exact ih _ h

theorem k2Map_find?_sound {α β : Type} [K2Key α] [LawfulK2Key α]
    {P : α → β → Prop} {m : K2Map α β}
    (hs : K2MapEntrySound P m.buckets) {k : α} {v : β}
    (hf : m.find? k = some v) : P k v := by
  unfold K2Map.find? at hf
  split at hf
  · cases hf
  · exact k2Map_findAux_sound hs k _ _ hf

theorem k2Map_putRawAux_entrySound {α β : Type} [K2Key α]
    {P : α → β → Prop} (k : α) (v : β) (hkv : P k v) :
    ∀ (rem idx : Nat) (bkts : Array (Option (α × β))),
      K2MapEntrySound P bkts →
      K2MapEntrySound P (K2Map.putRawAux bkts k v rem idx).1 := by
  intro rem
  induction rem with
  | zero => intro _ _ hs; exact hs
  | succ r ih =>
    intro idx bkts hs
    unfold K2Map.putRawAux
    have hset : K2MapEntrySound P (bkts.set! idx (some (k, v))) := by
      intro i hi k0 v0 h0
      simp only [Array.set!_eq_setIfInBounds] at hi h0
      by_cases hij : idx = i
      · subst hij
        have hlt : idx < bkts.size := by simpa [Array.size_setIfInBounds] using hi
        rw [Array.getElem_setIfInBounds_self (by simpa using hlt)] at h0
        cases h0; exact hkv
      · have hlt : i < bkts.size := by simpa [Array.size_setIfInBounds] using hi
        rw [Array.getElem_setIfInBounds_ne (hj := hlt) hij] at h0
        exact hs i hlt k0 v0 h0
    cases hget : bkts.getD idx none with
    | none => simpa [hget] using hset
    | some kv =>
      rcases kv with ⟨k', v'⟩
      dsimp only
      by_cases hbeq : K2Key.beqK k' k = true
      · simpa [hbeq] using hset
      · have hf : K2Key.beqK k' k = false := Bool.eq_false_iff.mpr hbeq
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ih _ bkts hs

theorem k2Map_rehash_entrySound {α β : Type} [K2Key α]
    {P : α → β → Prop} {m : K2Map α β} (hs : K2MapEntrySound P m.buckets) (newCap : Nat) :
    K2MapEntrySound P (m.rehash newCap).buckets := by
  unfold K2Map.rehash
  dsimp only
  suffices hfold : ∀ (L : List (Option (α × β))) (acc : Array (Option (α × β))) (cnt : Nat),
      (∀ ent ∈ L, ∀ k v, ent = some (k, v) → P k v) →
      K2MapEntrySound P acc →
      K2MapEntrySound P (L.foldl (fun (a, c) ent =>
        match ent with
        | none => (a, c)
        | some (k, v) =>
          let idx := (K2Key.hashK k % newCap.toUInt64).toNat
          let (a', added) := K2Map.putRawAux a k v newCap idx
          (a', if added then c + 1 else c)) (acc, cnt)).1 by
    rw [← Array.foldl_toList]
    refine hfold m.buckets.toList (Array.replicate newCap none) 0 ?_ ?_
    · intro ent hent k v heq
      rw [Array.mem_toList_iff] at hent
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hent
      exact hs i hi k v heq
    · intro i hi k v h
      simp only [Array.getElem_replicate] at h
      cases h
  intro L
  induction L with
  | nil => intro acc cnt _ hacc; exact hacc
  | cons ent rest ih =>
    intro acc cnt hL hacc
    cases ent with
    | none =>
      exact ih acc cnt (fun e he => hL e (List.mem_cons_of_mem _ he)) hacc
    | some kv =>
      rcases kv with ⟨k, v⟩
      have hkv : P k v := hL (some (k, v)) List.mem_cons_self k v rfl
      have hacc' := k2Map_putRawAux_entrySound k v hkv newCap
        ((K2Key.hashK k % newCap.toUInt64).toNat) acc hacc
      exact ih _ _ (fun e he => hL e (List.mem_cons_of_mem _ he)) hacc'

theorem k2Map_insert_entrySound {α β : Type} [K2Key α]
    {P : α → β → Prop} {m : K2Map α β}
    (hs : K2MapEntrySound P m.buckets) {k : α} {v : β} (hkv : P k v) :
    K2MapEntrySound P (m.insert k v).buckets := by
  unfold K2Map.insert
  dsimp only
  have hm' : K2MapEntrySound P
      (if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m).buckets := by
    split_ifs
    · exact k2Map_rehash_entrySound hs _
    · exact hs
  exact k2Map_putRawAux_entrySound k v hkv _ _ _ hm'

/-- Soundness invariant for `K2Memo`: every cached face bound is a certified
`K2FaceCert`, and every cached boundary bound is a certified `K2BoundaryCert`. -/
structure K2MemoSound (uNum uDen : Int) (memo : K2Memo) : Prop where
  faces_sound : K2MapEntrySound (fun fk v => K2FaceCert (faceSpecOfKey fk) v) memo.faces.buckets
  bnds_sound : K2MapEntrySound
    (fun bk v => K2BoundaryCert (bndSpecOfIntKey uNum uDen bk) v) memo.bndsInt.buckets

theorem k2Memo_empty_sound (uNum uDen : Int) (fCap bCap : Nat) :
    K2MemoSound uNum uDen (K2Memo.empty fCap bCap) where
  faces_sound := k2Map_empty_entrySound _ fCap
  bnds_sound := k2Map_empty_entrySound _ bCap

theorem atScaleU30_bndSpecOfIntKey {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000) (bk : BndKeyInt) :
    AtScaleU30 (bndSpecOfIntKey uNum uDen bk) := by
  unfold AtScaleU30 bndSpecOfIntKey
  dsimp only
  rw [hNum, hDen]
  simpa using Q0_eq_u30_frac.symm

theorem getOrEvalFace_sound {oracle : OnlineK2Oracle} {uNum uDen : Int}
    {memo memo' : K2Memo} {fk : FaceKey} {tolRaw v : Int}
    (hm : K2MemoSound uNum uDen memo)
    (heval : memo.getOrEvalFace oracle fk tolRaw = some (v, memo')) :
    K2FaceCert (faceSpecOfKey fk) v ∧ K2MemoSound uNum uDen memo' := by
  unfold K2Memo.getOrEvalFace at heval
  dsimp only at heval
  cases hf : memo.faces.find? fk with
  | some v0 =>
    rw [hf] at heval
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.faces_sound hf, ⟨hm.faces_sound, hm.bnds_sound⟩⟩
  | none =>
    rw [hf] at heval
    cases ho : oracle.evalFaceUpper (faceSpecOfKey fk) tolRaw with
    | none => rw [ho] at heval; cases heval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [ho] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have hcert : K2FaceCert (faceSpecOfKey fk) v0 :=
        ⟨Or.inl rfl, fun hdom => oracle.face_sound _ _ _ _ ho hdom⟩
      exact ⟨hcert, ⟨k2Map_insert_entrySound hm.faces_sound hcert, hm.bnds_sound⟩⟩

theorem getOrEvalBndInt_sound {oracle : OnlineK2Oracle} {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    {memo memo' : K2Memo} {bk : BndKeyInt} {tolOrd tolCut v : Int}
    (hm : K2MemoSound uNum uDen memo)
    (heval : memo.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut = some (v, memo')) :
    K2BoundaryCert (bndSpecOfIntKey uNum uDen bk) v ∧ K2MemoSound uNum uDen memo' := by
  unfold K2Memo.getOrEvalBndInt at heval
  dsimp only at heval
  cases hf : memo.bndsInt.find? bk with
  | some v0 =>
    rw [hf] at heval
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.bnds_sound hf, ⟨hm.faces_sound, hm.bnds_sound⟩⟩
  | none =>
    rw [hf] at heval
    cases ho : oracle.evalBndUpper (bndSpecOfIntKey uNum uDen bk)
        (if bk.isCut || (!bk.isCut && (bk.wi != 0 || bk.wj != 0)) then tolCut else tolOrd) with
    | none => rw [ho] at heval; cases heval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [ho] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have hQ := atScaleU30_bndSpecOfIntKey hNum hDen bk
      have hcert : K2BoundaryCert (bndSpecOfIntKey uNum uDen bk) v0 :=
        ⟨hQ, fun hdom => oracle.bnd_sound _ _ _ _ hQ ho hdom⟩
      exact ⟨hcert, ⟨hm.faces_sound, k2Map_insert_entrySound hm.bnds_sound hcert⟩⟩

/-- Batch online face evaluation soundness over `fList: Array FaceKey`. -/
theorem evalFaceList_sound {oracle : OnlineK2Oracle} {uNum uDen : Int}
    {fList : Array FaceKey} {memo memo' : K2Memo} {tolOrd : Int} {faceBounds : Array Int}
    (hm : K2MemoSound uNum uDen memo)
    (heval : fList.foldlM (fun (arr, m) fk => do
      let (v, m') ← m.getOrEvalFace oracle fk tolOrd
      some (arr.push v, m')) (#[], memo) = some (faceBounds, memo')) :
    faceBounds.size = fList.size ∧
    (∀ idx < faceBounds.size,
      K2FaceCert (faceSpecOfKey (fList.getD idx default)) (faceBounds.getD idx 0)) ∧
    K2MemoSound uNum uDen memo' := by
  rw [← Array.foldlM_toList] at heval
  suffices hL : ∀ (L : List FaceKey) (acc : Array Int) (m0 m1 : K2Memo) (out : Array Int),
      K2MemoSound uNum uDen m0 →
      L.foldlM (fun (arr, m) fk => do
        let (v, m') ← m.getOrEvalFace oracle fk tolOrd
        some (arr.push v, m')) (acc, m0) = some (out, m1) →
      out.size = acc.size + L.length ∧
      (∀ i < acc.size, out.getD i 0 = acc.getD i 0) ∧
      (∀ j < L.length, K2FaceCert (faceSpecOfKey (L.getD j default)) (out.getD (acc.size + j) 0)) ∧
      K2MemoSound uNum uDen m1 by
    obtain ⟨hsz, _, hcert, hm'⟩ := hL fList.toList #[] memo memo' faceBounds hm heval
    refine ⟨by simpa using hsz, ?_, hm'⟩
    intro idx hidx
    have hlt : idx < fList.size := by simpa [hsz] using hidx
    have hc := hcert idx (by simpa using hlt)
    have hget : fList.toList.getD idx default = fList.getD idx default := by
      simp [Array.getD, List.getD, hlt]
    simpa [hget] using hc
  intro L
  induction L with
  | nil =>
    intro acc m0 m1 out hm0 h
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, fun _ _ => rfl, (fun _ hj => by cases hj), hm0⟩
  | cons fk rest ih =>
    intro acc m0 m1 out hm0 h
    rw [List.foldlM_cons] at h
    cases h1 : m0.getOrEvalFace oracle fk tolOrd with
    | none =>
      change ((m0.getOrEvalFace oracle fk tolOrd >>= fun (v, m') => some (acc.push v, m')) >>=
        fun x => rest.foldlM (fun (arr, m) fk => do
          let (v, m') ← m.getOrEvalFace oracle fk tolOrd
          some (arr.push v, m')) x) = some (out, m1) at h
      rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨v, mMid⟩
      change ((m0.getOrEvalFace oracle fk tolOrd >>= fun (v, m') => some (acc.push v, m')) >>=
        fun x => rest.foldlM (fun (arr, m) fk => do
          let (v, m') ← m.getOrEvalFace oracle fk tolOrd
          some (arr.push v, m')) x) = some (out, m1) at h
      rw [h1] at h
      change rest.foldlM (fun (arr, m) fk => do
        let (v, m') ← m.getOrEvalFace oracle fk tolOrd
        some (arr.push v, m')) (acc.push v, mMid) = some (out, m1) at h
      obtain ⟨hcert0, hmMid⟩ := getOrEvalFace_sound hm0 h1
      obtain ⟨hsz, hpref, hrest, hm1⟩ := ih (acc.push v) mMid m1 out hmMid h
      refine ⟨by simp [hsz]; omega, ?_, ?_, hm1⟩
      · intro i hi
        have h2 := hpref i (by simp; omega)
        rw [h2, array_getD_eq_getElem (acc.push v) (by simp; omega),
            Array.getElem_push_lt hi, array_getD_eq_getElem acc hi]
      · intro j hj
        cases j with
        | zero =>
          have h2 := hpref acc.size (by simp)
          have hget : (acc.push v).getD acc.size 0 = v := by
            rw [array_getD_eq_getElem (acc.push v) (by simp), Array.getElem_push_eq]
          simpa [h2, hget] using hcert0
        | succ j' =>
          have hc := hrest j' (Nat.lt_of_succ_lt_succ hj)
          have hidxEq : (acc.push v).size + j' = acc.size + (j' + 1) := by simp; omega
          rw [hidxEq] at hc
          simpa using hc

/-- Batch online boundary evaluation soundness over `bList: Array BndKeyInt`. -/
theorem evalBndList_sound {oracle : OnlineK2Oracle} {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    {bList : Array BndKeyInt} {memo memo' : K2Memo} {tolOrd tolCut : Int} {bndBounds : Array Int}
    (hm : K2MemoSound uNum uDen memo)
    (heval : bList.foldlM (fun (arr, m) bk => do
      let (v, m') ← m.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut
      some (arr.push v, m')) (#[], memo) = some (bndBounds, memo')) :
    bndBounds.size = bList.size ∧
    (∀ idx < bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey uNum uDen (bList.getD idx default)) (bndBounds.getD idx 0)) ∧
    K2MemoSound uNum uDen memo' := by
  rw [← Array.foldlM_toList] at heval
  suffices hL : ∀ (L : List BndKeyInt) (acc : Array Int) (m0 m1 : K2Memo) (out : Array Int),
      K2MemoSound uNum uDen m0 →
      L.foldlM (fun (arr, m) bk => do
        let (v, m') ← m.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut
        some (arr.push v, m')) (acc, m0) = some (out, m1) →
      out.size = acc.size + L.length ∧
      (∀ i < acc.size, out.getD i 0 = acc.getD i 0) ∧
      (∀ j < L.length,
        K2BoundaryCert (bndSpecOfIntKey uNum uDen (L.getD j default))
          (out.getD (acc.size + j) 0)) ∧
      K2MemoSound uNum uDen m1 by
    obtain ⟨hsz, _, hcert, hm'⟩ := hL bList.toList #[] memo memo' bndBounds hm heval
    refine ⟨by simpa using hsz, ?_, hm'⟩
    intro idx hidx
    have hlt : idx < bList.size := by simpa [hsz] using hidx
    have hc := hcert idx (by simpa using hlt)
    have hget : bList.toList.getD idx default = bList.getD idx default := by
      simp [Array.getD, List.getD, hlt]
    simpa [hget] using hc
  intro L
  induction L with
  | nil =>
    intro acc m0 m1 out hm0 h
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, fun _ _ => rfl, (fun _ hj => by cases hj), hm0⟩
  | cons bk rest ih =>
    intro acc m0 m1 out hm0 h
    rw [List.foldlM_cons] at h
    cases h1 : m0.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut with
    | none =>
      change ((m0.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut >>=
          fun (v, m') => some (acc.push v, m')) >>=
        fun x => rest.foldlM (fun (arr, m) bk => do
          let (v, m') ← m.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut
          some (arr.push v, m')) x) = some (out, m1) at h
      rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨v, mMid⟩
      change ((m0.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut >>=
          fun (v, m') => some (acc.push v, m')) >>=
        fun x => rest.foldlM (fun (arr, m) bk => do
          let (v, m') ← m.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut
          some (arr.push v, m')) x) = some (out, m1) at h
      rw [h1] at h
      change rest.foldlM (fun (arr, m) bk => do
        let (v, m') ← m.getOrEvalBndInt oracle uNum uDen bk tolOrd tolCut
        some (arr.push v, m')) (acc.push v, mMid) = some (out, m1) at h
      obtain ⟨hcert0, hmMid⟩ := getOrEvalBndInt_sound hNum hDen hm0 h1
      obtain ⟨hsz, hpref, hrest, hm1⟩ := ih (acc.push v) mMid m1 out hmMid h
      refine ⟨by simp [hsz]; omega, ?_, ?_, hm1⟩
      · intro i hi
        have h2 := hpref i (by simp; omega)
        rw [h2, array_getD_eq_getElem (acc.push v) (by simp; omega),
            Array.getElem_push_lt hi, array_getD_eq_getElem acc hi]
      · intro j hj
        cases j with
        | zero =>
          have h2 := hpref acc.size (by simp)
          have hget : (acc.push v).getD acc.size 0 = v := by
            rw [array_getD_eq_getElem (acc.push v) (by simp), Array.getElem_push_eq]
          simpa [h2, hget] using hcert0
        | succ j' =>
          have hc := hrest j' (Nat.lt_of_succ_lt_succ hj)
          have hidxEq : (acc.push v).size + j' = acc.size + (j' + 1) := by simp; omega
          rw [hidxEq] at hc
          simpa using hc

/-- Construct a `Oracles.OracleAdapter.CertifiedK2Oracle` directly from online-evaluated
`fList`, `bList`, `faceBounds`, and `bndBounds`. -/
noncomputable def certifiedK2Oracle_of_online
    {uNum uDen : Int} {fList : Array FaceKey} {bList : Array BndKeyInt}
    {faceBounds bndBounds : Array Int}
    (hF : ∀ idx < faceBounds.size,
      K2FaceCert (faceSpecOfKey (fList.getD idx default)) (faceBounds.getD idx 0))
    (hB : ∀ idx < bndBounds.size,
      K2BoundaryCert (bndSpecOfIntKey uNum uDen (bList.getD idx default)) (bndBounds.getD idx 0)) :
    CertifiedK2Oracle faceBounds bndBounds #[] where
  faceSpec idx := faceSpecOfKey (fList.getD idx default)
  faceCert idx hlt := hF idx hlt
  bndSpec idx := bndSpecOfIntKey uNum uDen (bList.getD idx default)
  bndCert idx hlt := hB idx hlt
  padParams _ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  padCert _ hlt := nomatch hlt

/-! ### 2B. Exact `S_3`-Permutation & Constant-Angle Gauge-Shift Soundness -/

def sortFace3 (a b c : Int × Int × Int) :
    Int × Int × Int × Int × Int × Int × Int × Int × Int :=
  let cmp3 (x y : Int × Int × Int) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))
  let (x0, x1) := if cmp3 a b then (a, b) else (b, a)
  let (x1, x2) := if cmp3 x1 c then (x1, c) else (c, x1)
  let (x0, x1) := if cmp3 x0 x1 then (x0, x1) else (x1, x0)
  (x0.1, x0.2.1, x0.2.2, x1.1, x1.2.1, x1.2.2, x2.1, x2.2.1, x2.2.2)

@[inline] def mkUnshiftedFaceSpec (den p0 l0 m0 p1 l1 m1 p2 l2 m2 : Int) : FaceSpec :=
  let dn := den.toNat
  { p0 := mkRat p0 dn, p1 := mkRat p1 dn, p2 := mkRat p2 dn,
    l0 := mkRat l0 dn, l1 := mkRat l1 dn, l2 := mkRat l2 dn,
    m0 := mkRat m0 dn, m1 := mkRat m1 dn, m2 := mkRat m2 dn,
    ordered := false }

@[inline] def mkUnshiftedBndSpec (uNum uDen den L pi pj lx le p1i p1j p2i p2j wi wj : Int)
    (isCut : Bool) : BoundarySpec :=
  let dn := den.toNat
  { qNum := uDen, qDen := uNum,
    L := mkRat L dn, pi := mkRat pi dn, pj := mkRat pj dn,
    lx := mkRat lx dn, le := mkRat le dn,
    p1i := mkRat p1i dn, p1j := mkRat p1j dn,
    p2i := mkRat p2i dn, p2j := mkRat p2j dn,
    wi := mkRat wi dn, wj := mkRat wj dn,
    enforceLo := !isCut, cutMult := if isCut then 2 else 0, lMaxSq := mkRat 4 1 }

private theorem mkRat_cast_real (n : Int) {d : Int} (hd : 0 < d) :
    ((mkRat n d.toNat : ℚ) : ℝ) = (n : ℝ) / (d : ℝ) := by
  have h1 : (mkRat n d.toNat : ℚ) = (n : ℚ) / (d.toNat : ℚ) := Rat.mkRat_eq_div n d.toNat
  rw [h1, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hd.le

private theorem faceObj_swap01 (sp : FaceSpec) (ρ t0 t1 t2 : ℝ) :
    faceObj sp ρ t0 t1 t2 =
      faceObj ⟨sp.p1, sp.p0, sp.p2, sp.l1, sp.l0, sp.l2, sp.m1, sp.m0, sp.m2, false⟩ ρ t1 t0 t2 := by
  unfold faceObj faceLinC faceQuadA faceQuadB; ring

private theorem faceObj_swap12 (sp : FaceSpec) (ρ t0 t1 t2 : ℝ) :
    faceObj sp ρ t0 t1 t2 =
      faceObj ⟨sp.p0, sp.p2, sp.p1, sp.l0, sp.l2, sp.l1, sp.m0, sp.m2, sp.m1, false⟩ ρ t0 t2 t1 := by
  unfold faceObj faceLinC faceQuadA faceQuadB; ring

private theorem faceDomain_swap01 {ρ t0 t1 t2 : ℝ} (h : FaceDomain false ρ t0 t1 t2) :
    FaceDomain false ρ t1 t0 t2 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h4, h3, h5, by linarith, fun hc => by cases hc⟩

private theorem faceDomain_swap12 {ρ t0 t1 t2 : ℝ} (h : FaceDomain false ρ t0 t1 t2) :
    FaceDomain false ρ t0 t2 t1 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h3, h5, h4, by linarith, fun hc => by cases hc⟩

/-- Exact `S_3`-permutation & constant-angle gauge-shift bound for `FaceKey`:
if `K2FaceCert (faceSpecOfKey fk) raw` holds for the shifted, `sortFace3`-sorted key `fk`,
then the unshifted `faceObj` is bounded by `raw / S + (c / den) * π`. -/
theorem faceKey_unshifted_le {den p0 l0 m0 p1 l1 m1 p2 l2 m2 c raw : Int}
    (hden : 0 < den)
    (hcert :
      let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
        sortFace3 (p0 - c, l0, m0) (p1 - c, l1, m1) (p2 - c, l2, m2)
      K2FaceCert (faceSpecOfKey ⟨den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩) raw)
    {ρ t0 t1 t2 : ℝ} (hdom : FaceDomain false ρ t0 t1 t2) :
    faceObj (mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2) ρ t0 t1 t2 ≤
      (raw : ℝ) / (S : ℝ) + ((c : ℝ) / (den : ℝ)) * Real.pi := by
  let spShift := mkUnshiftedFaceSpec den (p0 - c) l0 m0 (p1 - c) l1 m1 (p2 - c) l2 m2
  have hshiftEq :
      faceObj (mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2) ρ t0 t1 t2 =
      faceObj spShift ρ t0 t1 t2 + ((c : ℝ) / (den : ℝ)) * Real.pi := by
    dsimp only [spShift]
    unfold faceObj faceLinC faceQuadA faceQuadB mkUnshiftedFaceSpec
    dsimp only
    simp only [mkRat_cast_real _ hden, Int.cast_sub]
    have hsum : t0 + t1 + t2 = Real.pi := hdom.2.2.2.2.2.1
    rw [← hsum]; ring
  let a0 := (p0 - c, l0, m0)
  let b0 := (p1 - c, l1, m1)
  let c0 := (p2 - c, l2, m2)
  let cmp3 (x y : Int × Int × Int) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))
  let spOf (x y z : Int × Int × Int) : FaceSpec :=
    mkUnshiftedFaceSpec den x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2
  have hstep01 : ∀ x y z u0 u1 u2, FaceDomain false ρ u0 u1 u2 →
      ∃ v0 v1 v2, FaceDomain false ρ v0 v1 v2 ∧
        let (x', y') := if cmp3 x y then (x, y) else (y, x)
        faceObj (spOf x y z) ρ u0 u1 u2 = faceObj (spOf x' y' z) ρ v0 v1 v2 := by
    intro x y z u0 u1 u2 hd
    by_cases h : cmp3 x y = true
    · exact ⟨u0, u1, u2, hd, by simp [h]⟩
    · have hf : cmp3 x y = false := Bool.eq_false_iff.mpr h
      refine ⟨u1, u0, u2, faceDomain_swap01 hd, ?_⟩
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact faceObj_swap01 (spOf x y z) ρ u0 u1 u2
  have hstep12 : ∀ x y z u0 u1 u2, FaceDomain false ρ u0 u1 u2 →
      ∃ v0 v1 v2, FaceDomain false ρ v0 v1 v2 ∧
        let (y', z') := if cmp3 y z then (y, z) else (z, y)
        faceObj (spOf x y z) ρ u0 u1 u2 = faceObj (spOf x y' z') ρ v0 v1 v2 := by
    intro x y z u0 u1 u2 hd
    by_cases h : cmp3 y z = true
    · exact ⟨u0, u1, u2, hd, by simp [h]⟩
    · have hf : cmp3 y z = false := Bool.eq_false_iff.mpr h
      refine ⟨u0, u2, u1, faceDomain_swap12 hd, ?_⟩
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact faceObj_swap12 (spOf x y z) ρ u0 u1 u2
  obtain ⟨u0, u1, u2, hdu, heq1⟩ := hstep01 a0 b0 c0 t0 t1 t2 hdom
  set p1' := if cmp3 a0 b0 then (a0, b0) else (b0, a0)
  obtain ⟨v0, v1, v2, hdv, heq2⟩ := hstep12 p1'.1 p1'.2 c0 u0 u1 u2 hdu
  set p2' := if cmp3 p1'.2 c0 then (p1'.2, c0) else (c0, p1'.2)
  obtain ⟨w0, w1, w2, hdw, heq3⟩ := hstep01 p1'.1 p2'.1 p2'.2 v0 v1 v2 hdv
  set p3' := if cmp3 p1'.1 p2'.1 then (p1'.1, p2'.1) else (p2'.1, p1'.1)
  have hSortEq : sortFace3 a0 b0 c0 =
      (p3'.1.1, p3'.1.2.1, p3'.1.2.2, p3'.2.1, p3'.2.2.1, p3'.2.2.2,
       p2'.2.1, p2'.2.2.1, p2'.2.2.2) := rfl
  have hSpecEq : spOf p3'.1 p3'.2 p2'.2 =
      faceSpecOfKey ⟨den, p3'.1.1, p3'.1.2.1, p3'.1.2.2,
        p3'.2.1, p3'.2.2.1, p3'.2.2.2, p2'.2.1, p2'.2.2.1, p2'.2.2.2⟩ := rfl
  have hbound : faceObj (spOf p3'.1 p3'.2 p2'.2) ρ w0 w1 w2 ≤ (raw : ℝ) / (S : ℝ) := by
    rw [hSpecEq]
    dsimp only at hcert
    rw [hSortEq] at hcert
    exact hcert.hsound hdw
  have hfaceEq : faceObj spShift ρ t0 t1 t2 = faceObj (spOf p3'.1 p3'.2 p2'.2) ρ w0 w1 w2 :=
    heq1.trans (heq2.trans heq3)
  rw [hshiftEq, hfaceEq]
  linarith

/-- Exact constant-angle gauge-shift bound for `BndKeyInt`:
if `K2BoundaryCert (bndSpecOfIntKey uNum uDen bk) raw` holds for `(L + c, pi - c, pj - c)`,
then the unshifted `boundaryObj` is bounded by `raw / S + (-c / den) * π`. -/
theorem bndKey_unshifted_le {uNum uDen den L pi pj lx le p1i p1j p2i p2j wi wj c raw : Int}
    {isCut : Bool} (hden : 0 < den)
    (hcert : K2BoundaryCert
      (bndSpecOfIntKey uNum uDen ⟨den, L + c, pi - c, pj - c, lx, le, p1i, p1j, p2i, p2j, wi, wj, isCut⟩)
      raw)
    {si sj d etaI : ℝ}
    (hdom : BoundaryDomain (mkUnshiftedBndSpec uNum uDen den L pi pj lx le p1i p1j p2i p2j wi wj isCut)
      si sj d etaI) :
    boundaryObj (mkUnshiftedBndSpec uNum uDen den L pi pj lx le p1i p1j p2i p2j wi wj isCut)
      si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
      (raw : ℝ) / (S : ℝ) + (((-c : Int) : ℝ) / (den : ℝ)) * Real.pi := by
  let bk : BndKeyInt := ⟨den, L + c, pi - c, pj - c, lx, le, p1i, p1j, p2i, p2j, wi, wj, isCut⟩
  have hdom' : BoundaryDomain (bndSpecOfIntKey uNum uDen bk) si sj d etaI := hdom
  have hshiftEq :
      boundaryObj (mkUnshiftedBndSpec uNum uDen den L pi pj lx le p1i p1j p2i p2j wi wj isCut)
        si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI =
      boundaryObj (bndSpecOfIntKey uNum uDen bk) si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI +
        (((-c : Int) : ℝ) / (den : ℝ)) * Real.pi := by
    unfold boundaryObj mkUnshiftedBndSpec bndSpecOfIntKey bk
    dsimp only
    simp only [mkRat_cast_real _ hden, Int.cast_add, Int.cast_sub, Int.cast_neg]
    ring
  rw [hshiftEq]
  linarith [hcert.hsound hdom']

/-! ### 2C. Unconditional Linear-Probing Completeness for `K2Map` -/

/-- Canonical initial probe slot `< cap` for any positive `cap > 0` (no `2^64` cap bound needed!). -/
@[inline] def k2Slot0 {α : Type} [K2Key α] (cap : Nat) (k : α) : Nat :=
  (K2Key.hashK k % cap.toUInt64).toNat

theorem k2Slot0_lt {α : Type} [K2Key α] {cap : Nat} (hcap : 0 < cap) (k : α) :
    k2Slot0 cap k < cap := by
  unfold k2Slot0
  by_cases hlt : cap < UInt64.size
  · have hcToNat : cap.toUInt64.toNat = cap := by
      simp [Nat.mod_eq_of_lt hlt]
    have hmod : (K2Key.hashK k % cap.toUInt64).toNat = (K2Key.hashK k).toNat % cap := by
      rw [UInt64.toNat_mod, hcToNat]
    rw [hmod]
    exact Nat.mod_lt _ hcap
  · exact lt_of_lt_of_le (UInt64.toNat_lt_size _) (Nat.le_of_not_lt hlt)

/-- Count of occupied (`some`) slots in a bucket array. -/
def k2OccCount {α β : Type} (bkts : Array (Option (α × β))) : Nat :=
  (bkts.toList.filter Option.isSome).length

/-- Complete open-addressing linear-probing well-formedness invariant for `K2Map`. -/
structure K2MapFullWF {α β : Type} [K2Key α] (m : K2Map α β) : Prop where
  hCap : 16 ≤ m.buckets.size
  hSize : m.size = k2OccCount m.buckets
  hLt : m.size < m.buckets.size
  hNodup : ∀ (i j : Nat) (hi : i < m.buckets.size) (hj : j < m.buckets.size) k1 v1 k2 v2,
    m.buckets[i] = some (k1, v1) → m.buckets[j] = some (k2, v2) → k1 = k2 → i = j
  hChain : ∀ (i : Nat) (hi : i < m.buckets.size) k v,
    m.buckets[i] = some (k, v) →
    let cap := m.buckets.size
    let s0 := k2Slot0 cap k
    ∀ d < (i + cap - s0) % cap,
      (m.buckets[(s0 + d) % cap]'(Nat.mod_lt _ (by omega))).isSome = true

private theorem k2_nextIdx_eq {cap idx : Nat} (_hcap : 0 < cap) (hi : idx < cap) :
    (if idx + 1 == cap then 0 else idx + 1) = (idx + 1) % cap := by
  by_cases heq : idx + 1 = cap
  · simp [heq]
  · have hlt : idx + 1 < cap := by omega
    simp [beq_false_of_ne heq, Nat.mod_eq_of_lt hlt]

private theorem k2_dist_spec {cap s0 i : Nat} (hs : s0 < cap) (hi : i < cap) :
    (i + cap - s0) % cap < cap ∧ (s0 + (i + cap - s0) % cap) % cap = i := by
  have hpos : 0 < cap := by omega
  refine ⟨Nat.mod_lt _ hpos, ?_⟩
  rw [Nat.add_mod_mod]
  by_cases hle : s0 ≤ i
  · rw [show s0 + (i + cap - s0) = i + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [show s0 + (i + cap - s0) = i + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem k2_dist_add {cap s0 d : Nat} (hs : s0 < cap) (hd : d < cap) :
    ((s0 + d) % cap + cap - s0) % cap = d := by
  have hpos : 0 < cap := by omega
  by_cases hlt : s0 + d < cap
  · rw [Nat.mod_eq_of_lt hlt, show s0 + d + cap - s0 = d + cap by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hsub : (s0 + d) % cap = s0 + d - cap := by
      rw [← Nat.mod_eq_of_lt (show s0 + d - cap < cap by omega),
          ← Nat.add_mod_right (s0 + d - cap) cap,
          show s0 + d - cap + cap = s0 + d by omega]
    rw [hsub, show s0 + d - cap + cap - s0 = d by omega, Nat.mod_eq_of_lt hd]

private theorem k2_exists_none_of_occ_lt {α β : Type} (bkts : Array (Option (α × β)))
    (hlt : k2OccCount bkts < bkts.size) :
    ∃ (i : Nat) (hi : i < bkts.size), bkts[i] = none := by
  by_contra hall
  push Not at hall
  have hfilt : bkts.toList.filter Option.isSome = bkts.toList := by
    rw [List.filter_eq_self]
    intro x hx
    rw [Array.mem_toList_iff] at hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    cases hb : bkts[i] with
    | none => exact False.elim (hall i hi hb)
    | some _ => rfl
  have heq : k2OccCount bkts = bkts.size := by
    unfold k2OccCount; rw [hfilt]; exact Array.length_toList
  omega

private theorem k2_occCount_setIfInBounds {α β : Type} (bkts : Array (Option (α × β)))
    {i : Nat} (hi : i < bkts.size) (kv : α × β) :
    k2OccCount (bkts.setIfInBounds i (some kv)) =
      match bkts[i] with
      | none => k2OccCount bkts + 1
      | some _ => k2OccCount bkts := by
  unfold k2OccCount
  have hto : (bkts.setIfInBounds i (some kv)).toList = bkts.toList.set i (some kv) := by
    simp [Array.toList_setIfInBounds]
  rw [hto]
  suffices hL : ∀ (L : List (Option (α × β))) (idx : Nat) (hidx : idx < L.length),
      ((L.set idx (some kv)).filter Option.isSome).length =
        match L[idx] with
        | none => (L.filter Option.isSome).length + 1
        | some _ => (L.filter Option.isSome).length by
    have h := hL bkts.toList i (by simpa using hi)
    simpa only [Array.getElem_toList] using h
  intro L
  induction L with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro idx hidx
    cases idx with
    | zero =>
      cases x <;> simp
    | succ idx' =>
      have hrec := ih idx' (Nat.lt_of_succ_lt_succ hidx)
      cases x with
      | none =>
        simp only [List.set_cons_succ, List.filter_cons, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
        exact hrec
      | some _ =>
        simp only [List.set_cons_succ, List.filter_cons, Option.isSome_some,
          ↓reduceIte, List.length_cons, List.getElem_cons_succ]
        cases hgx : xs[idx']'(Nat.lt_of_succ_lt_succ hidx) with
        | none => rw [hgx] at hrec; dsimp only at hrec ⊢; rw [hrec]
        | some _ => rw [hgx] at hrec; dsimp only at hrec ⊢; rw [hrec]

private theorem k2_findAux_of_probe {α β : Type} [K2Key α] [LawfulK2Key α]
    (bkts : Array (Option (α × β))) (k : α) (v : β) :
    ∀ (rem start d : Nat) (hpos : 0 < bkts.size),
      start < bkts.size → d < rem →
      bkts[(start + d) % bkts.size]'(Nat.mod_lt _ hpos) = some (k, v) →
      (∀ d' < d, ∃ k' v', bkts[(start + d') % bkts.size]'(Nat.mod_lt _ hpos) = some (k', v') ∧ k' ≠ k) →
      K2Map.findAux bkts k rem start = some v := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hd _ _; omega
  | succ r ih =>
    intro start d hpos hst hd hhit hprev
    unfold K2Map.findAux
    rw [array_getD_eq_getElem bkts hst]
    cases d with
    | zero =>
      have hmod : (start + 0) % bkts.size = start := by simpa using Nat.mod_eq_of_lt hst
      simp only [hmod] at hhit
      rw [hhit]
      have hbeq : K2Key.beqK k k = true := (LawfulK2Key.beqK_iff k k).mpr rfl
      simp [hbeq]
    | succ d' =>
      obtain ⟨k', v', hcur, hne⟩ := hprev 0 (Nat.zero_lt_succ _)
      have hmod0 : (start + 0) % bkts.size = start := by simpa using Nat.mod_eq_of_lt hst
      simp only [hmod0] at hcur
      rw [hcur]
      have hbf : K2Key.beqK k' k = false :=
        Bool.eq_false_iff.mpr (fun h => hne ((LawfulK2Key.beqK_iff k' k).mp h))
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [k2_nextIdx_eq hpos hst]
      apply ih ((start + 1) % bkts.size) d' hpos (Nat.mod_lt _ hpos) (by omega)
      · have hstep : ((start + 1) % bkts.size + d') % bkts.size = (start + (d' + 1)) % bkts.size := by
          rw [Nat.mod_add_mod]; congr 1; omega
        simpa only [hstep] using hhit
      · intro j hj
        have hstep : ((start + 1) % bkts.size + j) % bkts.size = (start + (j + 1)) % bkts.size := by
          rw [Nat.mod_add_mod]; congr 1; omega
        simpa only [hstep] using hprev (j + 1) (Nat.succ_lt_succ hj)

private theorem k2_findAux_eq_some_exists {α β : Type} [K2Key α] [LawfulK2Key α]
    (bkts : Array (Option (α × β))) (k : α) :
    ∀ (rem start : Nat) {v : β},
      K2Map.findAux bkts k rem start = some v →
      ∃ (i : Nat) (hi : i < bkts.size), bkts[i] = some (k, v) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; simp [K2Map.findAux] at h
  | succ r ih =>
    intro start v h
    unfold K2Map.findAux at h
    cases hget : bkts.getD start none with
    | none => simp [hget] at h
    | some kv =>
      rcases kv with ⟨k', v'⟩
      simp only [hget] at h
      by_cases hbeq : K2Key.beqK k' k = true
      · simp only [hbeq, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hkEq : k' = k := (LawfulK2Key.beqK_iff k' k).mp hbeq
        subst hkEq
        have hlt : start < bkts.size := by
          by_contra hge
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        rw [array_getD_eq_getElem bkts hlt] at hget
        exact ⟨start, hlt, hget⟩
      · have hf : K2Key.beqK k' k = false := Bool.eq_false_iff.mpr hbeq
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        exact ih _ h

theorem k2Map_find?_eq_some_iff {α β : Type} [K2Key α] [LawfulK2Key α]
    {m : K2Map α β} (hwf : K2MapFullWF m) (k : α) (v : β) :
    m.find? k = some v ↔ ∃ (i : Nat) (hi : i < m.buckets.size), m.buckets[i] = some (k, v) := by
  have hpos : 0 < m.buckets.size := by have := hwf.hCap; omega
  have hne0 : (m.buckets.size == 0) = false := beq_false_of_ne (by omega)
  constructor
  · intro hf
    unfold K2Map.find? at hf
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hf
    exact k2_findAux_eq_some_exists m.buckets k m.buckets.size _ hf
  · rintro ⟨i, hi, hbi⟩
    unfold K2Map.find?
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    let cap := m.buckets.size
    let s0 := k2Slot0 cap k
    have hs0 : s0 < cap := k2Slot0_lt hpos k
    obtain ⟨hdLt, hdHit⟩ := k2_dist_spec hs0 hi
    change K2Map.findAux m.buckets k cap s0 = some v
    apply k2_findAux_of_probe m.buckets k v cap s0 ((i + cap - s0) % cap) hpos hs0 hdLt
    · have hdHit' : (s0 + (i + cap - s0) % cap) % m.buckets.size = i := hdHit
      simpa only [hdHit'] using hbi
    · intro d' hd'
      have his := hwf.hChain i hi k v hbi d' hd'
      cases hb' : m.buckets[(s0 + d') % cap]'(Nat.mod_lt _ hpos) with
      | none => rw [hb'] at his; cases his
      | some kv =>
        rcases kv with ⟨k', v'⟩
        refine ⟨k', v', rfl, ?_⟩
        intro hkEq
        have hiEq := hwf.hNodup ((s0 + d') % cap) i (Nat.mod_lt _ hpos) hi k' v' k v hb' hbi hkEq
        have hdEq : d' = (i + cap - s0) % cap := by
          rw [← k2_dist_add hs0 (show d' < cap by omega), hiEq]
        omega

theorem k2Map_empty_fullWF {α β : Type} [K2Key α] (cap : Nat) :
    K2MapFullWF (K2Map.empty (α := α) (β := β) cap) where
  hCap := by
    unfold K2Map.empty; dsimp only
    split_ifs <;> simp; omega
  hSize := by
    unfold K2Map.empty k2OccCount
    simp [Array.toList_replicate]
  hLt := by
    unfold K2Map.empty; dsimp only
    split_ifs <;> simp; omega
  hNodup i hi _ _ _ _ _ _ h := by
    simp only [K2Map.empty, Array.getElem_replicate] at h; cases h
  hChain i hi _ _ h := by
    simp only [K2Map.empty, Array.getElem_replicate] at h; cases h

private theorem k2_putRawAux_target {α β : Type} [K2Key α] [LawfulK2Key α]
    (bkts : Array (Option (α × β))) (k : α) (v : β) :
    ∀ (rem start d : Nat) (hpos : 0 < bkts.size),
      start < bkts.size → d < rem →
      (∀ d' < d, ∃ k' v', bkts[(start + d') % bkts.size]'(Nat.mod_lt _ hpos) = some (k', v') ∧ k' ≠ k) →
      (bkts[(start + d) % bkts.size]'(Nat.mod_lt _ hpos) = none ∨
        ∃ vOld, bkts[(start + d) % bkts.size]'(Nat.mod_lt _ hpos) = some (k, vOld)) →
      let pos := (start + d) % bkts.size
      K2Map.putRawAux bkts k v rem start =
        (bkts.set! pos (some (k, v)), (bkts[pos]'(Nat.mod_lt _ hpos)).isNone) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hd _ _; omega
  | succ r ih =>
    intro start d hpos hst hd hprev hstop
    dsimp only
    unfold K2Map.putRawAux
    rw [array_getD_eq_getElem bkts hst]
    cases d with
    | zero =>
      have hmod : (start + 0) % bkts.size = start := by simpa using Nat.mod_eq_of_lt hst
      simp only [hmod] at hstop ⊢
      rcases hstop with hnone | ⟨vOld, hsome⟩
      · simp [hnone]
      · have hbeq : K2Key.beqK k k = true := (LawfulK2Key.beqK_iff k k).mpr rfl
        simp [hsome, hbeq]
    | succ d' =>
      obtain ⟨k', v', hcur, hne⟩ := hprev 0 (Nat.zero_lt_succ _)
      have hmod0 : (start + 0) % bkts.size = start := by simpa using Nat.mod_eq_of_lt hst
      simp only [hmod0] at hcur
      rw [hcur]
      have hbf : K2Key.beqK k' k = false :=
        Bool.eq_false_iff.mpr (fun h => hne ((LawfulK2Key.beqK_iff k' k).mp h))
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [k2_nextIdx_eq hpos hst]
      have hstep : ((start + 1) % bkts.size + d') % bkts.size = (start + (d' + 1)) % bkts.size := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hrec := ih ((start + 1) % bkts.size) d' hpos (Nat.mod_lt _ hpos) (by omega)
        (fun j hj => by
          have hs : ((start + 1) % bkts.size + j) % bkts.size = (start + (j + 1)) % bkts.size := by
            rw [Nat.mod_add_mod]; congr 1; omega
          simpa only [hs] using hprev (j + 1) (Nat.succ_lt_succ hj))
        (by simpa only [hstep] using hstop)
      simpa only [hstep] using hrec

private theorem k2_putRaw_step_wf {α β : Type} [K2Key α] [LawfulK2Key α]
    (bkts : Array (Option (α × β))) (sz : Nat) (k : α) (v : β)
    (hCap : 16 ≤ bkts.size) (hSize : sz = k2OccCount bkts) (hLt : sz < bkts.size)
    (hNodup : ∀ (i j : Nat) (hi : i < bkts.size) (hj : j < bkts.size) k1 v1 k2 v2,
      bkts[i] = some (k1, v1) → bkts[j] = some (k2, v2) → k1 = k2 → i = j)
    (hChain : ∀ (i : Nat) (hi : i < bkts.size) k0 v0,
      bkts[i] = some (k0, v0) →
      ∀ d < (i + bkts.size - k2Slot0 bkts.size k0) % bkts.size,
        (bkts[(k2Slot0 bkts.size k0 + d) % bkts.size]'(Nat.mod_lt _ (by omega))).isSome = true) :
    let cap := bkts.size
    let s0 := k2Slot0 cap k
    let res := K2Map.putRawAux bkts k v cap s0
    res.1.size = cap ∧
    (if res.2 then sz + 1 else sz) = k2OccCount res.1 ∧
    (∀ (i j : Nat) (hi : i < res.1.size) (hj : j < res.1.size) k1 v1 k2 v2,
      res.1[i] = some (k1, v1) → res.1[j] = some (k2, v2) → k1 = k2 → i = j) ∧
    (∀ (i : Nat) (hi : i < res.1.size) k0 v0,
      res.1[i] = some (k0, v0) →
      ∀ d < (i + res.1.size - k2Slot0 res.1.size k0) % res.1.size,
        (res.1[(k2Slot0 res.1.size k0 + d) % res.1.size]'(Nat.mod_lt _ (by omega))).isSome = true) ∧
    (∃ (i : Nat) (hi : i < res.1.size), res.1[i] = some (k, v)) ∧
    (∀ k' v', k' ≠ k →
      ((∃ (i : Nat) (hi : i < res.1.size), res.1[i] = some (k', v')) ↔
       (∃ (i : Nat) (hi : i < bkts.size), bkts[i] = some (k', v')))) := by
  have hpos : 0 < bkts.size := by omega
  let cap := bkts.size
  let s0 := k2Slot0 cap k
  have hs0 : s0 < cap := k2Slot0_lt hpos k
  -- Locate the exact stopping distance `d < cap`
  have hExistsStop : ∃ d < cap,
      (∀ d' < d, ∃ k' v', bkts[(s0 + d') % cap]'(Nat.mod_lt _ hpos) = some (k', v') ∧ k' ≠ k) ∧
      (bkts[(s0 + d) % cap]'(Nat.mod_lt _ hpos) = none ∨
        ∃ vOld, bkts[(s0 + d) % cap]'(Nat.mod_lt _ hpos) = some (k, vOld)) := by
    -- Pick the smallest `d < cap` where `bkts[(s0 + d) % cap]` is `none` or `some (k, _)`
    let pred : Nat → Prop := fun d =>
      d < cap ∧ (bkts[(s0 + d) % cap]'(Nat.mod_lt _ hpos) = none ∨
        ∃ vOld, bkts[(s0 + d) % cap]'(Nat.mod_lt _ hpos) = some (k, vOld))
    have hEx : ∃ d, pred d := by
      obtain ⟨iN, hiN, hN⟩ := k2_exists_none_of_occ_lt bkts (hSize ▸ hLt)
      obtain ⟨hdLt, hdHit⟩ := k2_dist_spec hs0 hiN
      exact ⟨(iN + cap - s0) % cap, hdLt, Or.inl (by simpa only [hdHit] using hN)⟩
    classical
    let dMin := Nat.find hEx
    have hdMin : pred dMin := Nat.find_spec hEx
    refine ⟨dMin, hdMin.1, ?_, hdMin.2⟩
    intro d' hd'
    have hnot : ¬ pred d' := Nat.find_min hEx hd'
    have hd'Lt : d' < cap := lt_trans hd' hdMin.1
    cases hb : bkts[(s0 + d') % cap]'(Nat.mod_lt _ hpos) with
    | none => exact False.elim (hnot ⟨hd'Lt, Or.inl hb⟩)
    | some kv =>
      rcases kv with ⟨k', v'⟩
      refine ⟨k', v', rfl, ?_⟩
      intro hkEq; subst hkEq
      exact hnot ⟨hd'Lt, Or.inr ⟨v', hb⟩⟩
  obtain ⟨d, hdLt, hprev, hstop⟩ := hExistsStop
  let pos := (s0 + d) % cap
  have hposLt : pos < cap := Nat.mod_lt _ hpos
  have hputEq := k2_putRawAux_target bkts k v cap s0 d hpos hs0 hdLt hprev hstop
  dsimp only at hputEq ⊢
  suffices hGoal :
      ∀ (res : Array (Option (α × β)) × Bool),
        res = (bkts.set! pos (some (k, v)), (bkts[pos]'hposLt).isNone) →
        res.1.size = cap ∧
        (if res.2 then sz + 1 else sz) = k2OccCount res.1 ∧
        (∀ (i j : Nat) (hi : i < res.1.size) (hj : j < res.1.size) k1 v1 k2 v2,
          res.1[i] = some (k1, v1) → res.1[j] = some (k2, v2) → k1 = k2 → i = j) ∧
        (∀ (i : Nat) (hi : i < res.1.size) k0 v0,
          res.1[i] = some (k0, v0) →
          ∀ d < (i + res.1.size - k2Slot0 res.1.size k0) % res.1.size,
            (res.1[(k2Slot0 res.1.size k0 + d) % res.1.size]'(Nat.mod_lt _ (by omega))).isSome = true) ∧
        (∃ (i : Nat) (hi : i < res.1.size), res.1[i] = some (k, v)) ∧
        (∀ k' v', k' ≠ k →
          ((∃ (i : Nat) (hi : i < res.1.size), res.1[i] = some (k', v')) ↔
           (∃ (i : Nat) (hi : i < bkts.size), bkts[i] = some (k', v')))) by
    exact hGoal _ hputEq
  intro res hres
  subst hres
  dsimp only
  have hszEq : (bkts.set! pos (some (k, v))).size = cap := by
    simp [Array.set!_eq_setIfInBounds, cap]
  have hOccEq : (if (bkts[pos]'hposLt).isNone then sz + 1 else sz) =
      k2OccCount (bkts.set! pos (some (k, v))) := by
    rw [Array.set!_eq_setIfInBounds, k2_occCount_setIfInBounds bkts hposLt (k, v), hSize]
    cases hb : bkts[pos]'hposLt <;> simp
  have hNoOtherK : ∀ (j : Nat) (hj : j < cap) (v0 : β), bkts[j] = some (k, v0) → j = pos := by
    intro j hj v0 hbj
    obtain ⟨djLt, djHit⟩ := k2_dist_spec hs0 hj
    have hdj_eq : (j + cap - s0) % cap = d := by
      rcases lt_trichotomy ((j + cap - s0) % cap) d with hlt | heq | hgt
      · obtain ⟨k', v', hb', hne⟩ := hprev _ hlt
        simp only [djHit] at hb'
        rw [hbj] at hb'; cases hb'; exact False.elim (hne rfl)
      · exact heq
      · have his := hChain j hj k v0 hbj d hgt
        rcases hstop with hnone | ⟨vOld, hsome⟩
        · rw [hnone] at his; cases his
        · have heq := hNodup pos j hposLt hj k vOld k v0 hsome hbj rfl
          dsimp only [pos] at heq
          rw [← k2_dist_add hs0 hdLt, heq] at hgt
          omega
    rw [← djHit, hdj_eq]
  refine ⟨hszEq, hOccEq, ?_, ?_, ?_, ?_⟩
  · -- hNodup
    intro i j hi hj k1 v1 k2 v2 hb1 hb2 hk12
    have hi' : i < cap := hszEq ▸ hi
    have hj' : j < cap := hszEq ▸ hj
    simp only [Array.set!_eq_setIfInBounds] at hi hj hb1 hb2
    by_cases hip : pos = i <;> by_cases hjp : pos = j
    · omega
    · subst hip
      rw [Array.getElem_setIfInBounds_self (by simpa using hposLt)] at hb1
      rw [Array.getElem_setIfInBounds_ne (hj := hj') hjp] at hb2
      cases hb1; subst hk12
      exact (hNoOtherK j hj' v2 hb2).symm
    · subst hjp
      rw [Array.getElem_setIfInBounds_ne (hj := hi') hip] at hb1
      rw [Array.getElem_setIfInBounds_self (by simpa using hposLt)] at hb2
      cases hb2; subst hk12
      exact hNoOtherK i hi' v1 hb1
    · rw [Array.getElem_setIfInBounds_ne (hj := hi') hip] at hb1
      rw [Array.getElem_setIfInBounds_ne (hj := hj') hjp] at hb2
      exact hNodup i j hi' hj' k1 v1 k2 v2 hb1 hb2 hk12
  · -- hChain
    intro i hi k0 v0 hbi d' hd'
    have hi' : i < cap := hszEq ▸ hi
    have hslot_isSome : ∀ (idx : Nat) (hidx : idx < cap),
        (bkts[idx]'hidx).isSome = true →
        ((bkts.set! pos (some (k, v)))[idx]'(hszEq.symm ▸ hidx)).isSome = true := by
      intro idx hidx hwas
      simp only [Array.set!_eq_setIfInBounds]
      by_cases hpi : pos = idx
      · subst hpi; simp [Array.getElem_setIfInBounds_self (by simpa using hposLt)]
      · rw [Array.getElem_setIfInBounds_ne (hj := hidx) hpi]; exact hwas
    simp only [hszEq] at hd' ⊢
    simp only [Array.set!_eq_setIfInBounds] at hi hbi
    by_cases hip : pos = i
    · subst hip
      rw [Array.getElem_setIfInBounds_self (by simpa using hposLt)] at hbi
      cases hbi
      have hdEq : (pos + cap - s0) % cap = d := k2_dist_add hs0 hdLt
      rw [hdEq] at hd'
      obtain ⟨k', v', hb', _⟩ := hprev d' hd'
      exact hslot_isSome _ (Nat.mod_lt _ hpos) (by rw [hb']; rfl)
    · rw [Array.getElem_setIfInBounds_ne (hj := hi') hip] at hbi
      exact hslot_isSome _ (Nat.mod_lt _ hpos) (hChain i hi' k0 v0 hbi d' hd')
  · -- (k, v) is at `pos`
    refine ⟨pos, hszEq.symm ▸ hposLt, ?_⟩
    have hsetEq : bkts.set! pos (some (k, v)) = bkts.setIfInBounds pos (some (k, v)) :=
      Array.set!_eq_setIfInBounds
    have hget := Array.getElem_setIfInBounds_self (xs := bkts) (i := pos) (a := some (k, v))
      (by simpa using hposLt)
    simpa only [hsetEq] using hget
  · -- all `k' ≠ k` preserved
    intro k' v' hne
    constructor
    · rintro ⟨i, hi, hbi⟩
      have hi' : i < cap := hszEq ▸ hi
      simp only [Array.set!_eq_setIfInBounds] at hi hbi
      by_cases hip : pos = i
      · subst hip
        rw [Array.getElem_setIfInBounds_self (by simpa using hposLt)] at hbi
        cases hbi; exact False.elim (hne rfl)
      · rw [Array.getElem_setIfInBounds_ne (hj := hi') hip] at hbi
        exact ⟨i, hi', hbi⟩
    · rintro ⟨i, hi, hbi⟩
      have hip : pos ≠ i := by
        intro heq; subst heq
        rcases hstop with hnone | ⟨vOld, hsome⟩
        · rw [hnone] at hbi; cases hbi
        · rw [hsome] at hbi; cases hbi; exact hne rfl
      refine ⟨i, hszEq.symm ▸ hi, ?_⟩
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne (hj := hi) hip]
      exact hbi

theorem k2Map_rehash_fullWF {α β : Type} [K2Key α] [LawfulK2Key α]
    {m : K2Map α β} (hwf : K2MapFullWF m) {newCap : Nat}
    (hCap : 16 ≤ newCap) (hGt : m.size < newCap) :
    K2MapFullWF (m.rehash newCap) ∧
    (m.rehash newCap).size = m.size ∧
    (m.rehash newCap).buckets.size = newCap ∧
    (∀ k, (m.rehash newCap).find? k = m.find? k) := by
  unfold K2Map.rehash
  dsimp only
  -- Induct over `m.buckets.toList`, tracking `occ = cnt` and exact stored entries
  let step : Array (Option (α × β)) × Nat → Option (α × β) → Array (Option (α × β)) × Nat :=
    fun (acc, cnt) ent =>
      match ent with
      | none => (acc, cnt)
      | some (k, v) =>
        let idx := (K2Key.hashK k % newCap.toUInt64).toNat
        let (acc', added) := K2Map.putRawAux acc k v newCap idx
        (acc', if added then cnt + 1 else cnt)
  suffices hL : ∀ (L : List (Option (α × β))) (acc : Array (Option (α × β))) (cnt : Nat),
      acc.size = newCap →
      cnt = k2OccCount acc →
      cnt + (L.filter Option.isSome).length < newCap →
      (∀ (i j : Nat) (hi : i < acc.size) (hj : j < acc.size) k1 v1 k2 v2,
        acc[i] = some (k1, v1) → acc[j] = some (k2, v2) → k1 = k2 → i = j) →
      (∀ (i : Nat) (hi : i < acc.size) k0 v0, acc[i] = some (k0, v0) →
        ∀ d < (i + acc.size - k2Slot0 acc.size k0) % acc.size,
          (acc[(k2Slot0 acc.size k0 + d) % acc.size]'(Nat.mod_lt _ (by omega))).isSome = true) →
      (∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length) k1 v1 k2 v2,
        L[i] = some (k1, v1) → L[j] = some (k2, v2) → k1 = k2 → i = j) →
      (∀ k v, some (k, v) ∈ L → ∀ (i : Nat) (hi : i < acc.size) v0, acc[i] ≠ some (k, v0)) →
      let res := L.foldl step (acc, cnt)
      res.1.size = newCap ∧
      res.2 = cnt + (L.filter Option.isSome).length ∧
      res.2 = k2OccCount res.1 ∧
      (∀ (i j : Nat) (hi : i < res.1.size) (hj : j < res.1.size) k1 v1 k2 v2,
        res.1[i] = some (k1, v1) → res.1[j] = some (k2, v2) → k1 = k2 → i = j) ∧
      (∀ (i : Nat) (hi : i < res.1.size) k0 v0, res.1[i] = some (k0, v0) →
        ∀ d < (i + res.1.size - k2Slot0 res.1.size k0) % res.1.size,
          (res.1[(k2Slot0 res.1.size k0 + d) % res.1.size]'(Nat.mod_lt _ (by omega))).isSome = true) ∧
      (∀ k v, (∃ (i : Nat) (hi : i < res.1.size), res.1[i] = some (k, v)) ↔
        (∃ (i : Nat) (hi : i < acc.size), acc[i] = some (k, v)) ∨ some (k, v) ∈ L) by
    have hb0Sz : (Array.replicate newCap (none : Option (α × β))).size = newCap := by simp
    have hb0Occ : (0 : Nat) = k2OccCount (Array.replicate newCap (none : Option (α × β))) := by
      unfold k2OccCount; simp [Array.toList_replicate]
    have hNodupL : ∀ (i j : Nat) (hi : i < m.buckets.toList.length) (hj : j < m.buckets.toList.length)
        k1 v1 k2 v2,
        m.buckets.toList[i] = some (k1, v1) → m.buckets.toList[j] = some (k2, v2) →
        k1 = k2 → i = j := by
      intro i j hi hj k1 v1 k2 v2 h1 h2 hk
      have hi' : i < m.buckets.size := by simpa using hi
      have hj' : j < m.buckets.size := by simpa using hj
      rw [Array.getElem_toList] at h1 h2
      exact hwf.hNodup i j hi' hj' k1 v1 k2 v2 h1 h2 hk
    have hRes := hL m.buckets.toList (Array.replicate newCap none) 0 hb0Sz hb0Occ
      (by have := hwf.hSize; unfold k2OccCount at this; omega)
      (fun i hi _ _ _ _ _ _ h => by simp at h)
      (fun i hi _ _ h => by simp at h)
      hNodupL
      (fun _ _ _ i hi _ h => by simp at h)
    rw [← Array.foldl_toList]
    change let res := m.buckets.toList.foldl step (Array.replicate newCap none, 0)
      K2MapFullWF ⟨res.1, res.2⟩ ∧ res.2 = m.size ∧ res.1.size = newCap ∧
      ∀ k, (⟨res.1, res.2⟩ : K2Map α β).find? k = m.find? k
    dsimp only at hRes ⊢
    obtain ⟨hRsz, hRcnt, hRocc, hRNodup, hRChain, hRMem⟩ := hRes
    have hSzEq : (m.buckets.toList.foldl step (Array.replicate newCap none, 0)).2 = m.size := by
      rw [hRcnt, Nat.zero_add, hwf.hSize]; rfl
    have hWF' : K2MapFullWF ⟨(m.buckets.toList.foldl step (Array.replicate newCap none, 0)).1,
        (m.buckets.toList.foldl step (Array.replicate newCap none, 0)).2⟩ :=
      { hCap := by dsimp only; omega
        hSize := hRocc
        hLt := by dsimp only; omega
        hNodup := hRNodup
        hChain := hRChain }
    refine ⟨hWF', hSzEq, hRsz, fun k => ?_⟩
    cases hm : m.find? k with
    | some v =>
      have h1 := (k2Map_find?_eq_some_iff hwf k v).mp hm
      have hmemL : some (k, v) ∈ m.buckets.toList := by
        obtain ⟨i, hi, hbi⟩ := h1
        rw [Array.mem_toList_iff, ← hbi]
        exact Array.getElem_mem hi
      exact (k2Map_find?_eq_some_iff hWF' k v).mpr ((hRMem k v).mpr (Or.inr hmemL))
    | none =>
      cases hnew : (⟨(m.buckets.toList.foldl step (Array.replicate newCap none, 0)).1,
          (m.buckets.toList.foldl step (Array.replicate newCap none, 0)).2⟩ : K2Map α β).find? k with
      | none => rfl
      | some v =>
        exfalso
        have h1 := (k2Map_find?_eq_some_iff hWF' k v).mp hnew
        rcases (hRMem k v).mp h1 with ⟨i, hi, hbi⟩ | hmemL
        · simp at hbi
        · rw [Array.mem_toList_iff] at hmemL
          obtain ⟨i, hi, hbi⟩ := Array.mem_iff_getElem.mp hmemL
          have h2 := (k2Map_find?_eq_some_iff hwf k v).mpr ⟨i, hi, hbi⟩
          rw [hm] at h2; cases h2
  intro L
  induction L with
  | nil =>
    intro acc cnt hsz hocc _ hnd hch _ _
    refine ⟨hsz, by simp, hocc, hnd, hch, fun k v => by simp⟩
  | cons ent rest ih =>
    intro acc cnt hsz hocc hlt hnd hch hndL hdisj
    cases ent with
    | none =>
      have hndRest : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length) k1 v1 k2 v2,
          rest[i] = some (k1, v1) → rest[j] = some (k2, v2) → k1 = k2 → i = j := by
        intro i j hi hj k1 v1 k2 v2 h1 h2 hk
        have := hndL (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) k1 v1 k2 v2 h1 h2 hk
        omega
      have hrec := ih acc cnt hsz hocc (by simpa [List.filter_cons] using hlt) hnd hch hndRest
        (fun k v hm => hdisj k v (List.mem_cons_of_mem _ hm))
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrec
      refine ⟨r1, by simpa [List.filter_cons] using r2, r3, r4, r5, fun k v => ?_⟩
      change (∃ i, ∃ (hi : i < (rest.foldl step (acc, cnt)).1.size),
          (rest.foldl step (acc, cnt)).1[i] = some (k, v)) ↔ _
      rw [r6 k v]; simp
    | some kv =>
      rcases kv with ⟨k, v⟩
      have hstep := k2_putRaw_step_wf acc cnt k v (by omega) hocc (by simp at hlt; omega) hnd hch
      dsimp only at hstep
      have hputEq : K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k) =
          K2Map.putRawAux acc k v newCap (k2Slot0 newCap k) := by rw [hsz]
      have hMain :
          ∀ (resA : Array (Option (α × β)) × Bool),
            resA = K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k) →
            let res := rest.foldl step (resA.1, if resA.2 then cnt + 1 else cnt)
            res.1.size = newCap ∧
            res.2 = cnt + ((some (k, v) :: rest).filter Option.isSome).length ∧
            res.2 = k2OccCount res.1 ∧
            (∀ (i j : Nat) (hi : i < res.1.size) (hj : j < res.1.size) k1 v1 k2 v2,
              res.1[i] = some (k1, v1) → res.1[j] = some (k2, v2) → k1 = k2 → i = j) ∧
            (∀ (i : Nat) (hi : i < res.1.size) k0 v0, res.1[i] = some (k0, v0) →
              ∀ d < (i + res.1.size - k2Slot0 res.1.size k0) % res.1.size,
                (res.1[(k2Slot0 res.1.size k0 + d) % res.1.size]'(Nat.mod_lt _ (by omega))).isSome = true) ∧
            (∀ k' v', (∃ (i : Nat) (hi : i < res.1.size), res.1[i] = some (k', v')) ↔
              (∃ (i : Nat) (hi : i < acc.size), acc[i] = some (k', v')) ∨
              some (k', v') ∈ some (k, v) :: rest) := by
        intro resA hresA
        subst hresA
        obtain ⟨hs1, hoccR, hndR, hchR, hmemSelfR, hpresR⟩ := hstep
        have hszR : (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1.size = newCap :=
          hs1.trans hsz
        have hAdded : (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).2 = true := by
          by_contra hf
          have hbf : (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).2 = false :=
            Bool.eq_false_iff.mpr hf
          rw [hbf] at hoccR
          let oldKeys : Finset (Fin acc.size) :=
            Finset.univ.filter fun i => (acc[i.val]'i.isLt).isSome
          let newKeys : Finset (Fin (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1.size) :=
            Finset.univ.filter fun i =>
              ((K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1[i.val]'i.isLt).isSome
          have hcardEq : ∀ (a : Array (Option (α × β))),
              (Finset.univ.filter fun i : Fin a.size => (a[i.val]'i.isLt).isSome).card = k2OccCount a := by
            intro a
            unfold k2OccCount
            have hto : a.toList = List.ofFn (fun i : Fin a.size => a[i.val]'i.isLt) := by
              apply List.ext_getElem (by simp)
              intro i h1 h2; simp
            rw [hto, List.ofFn_eq_map, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            have hfinRange : (Finset.univ : Finset (Fin a.size)).val =
                (List.finRange a.size : Multiset (Fin a.size)) := rfl
            rw [Finset.sum_eq_multiset_sum, hfinRange, Multiset.map_coe, Multiset.sum_coe]
            induction (List.finRange a.size) with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.countP_cons, List.map_cons, List.sum_cons, Function.comp_apply]
              by_cases hx : (a[x.val]'x.isLt).isSome = true
              · simp only [hx, ↓reduceIte]; omega
              · have hxf : (a[x.val]'x.isLt).isSome = false := Bool.eq_false_iff.mpr hx
                simp only [hxf, Bool.false_eq_true, ↓reduceIte]; omega
          obtain ⟨p, hp, hbp⟩ := hmemSelfR
          have hMap : ∀ i : Fin acc.size, i ∈ oldKeys →
              ∃ j : Fin (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1.size,
                j ∈ newKeys ∧ j.val ≠ p ∧
                (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1[j.val]'j.isLt = acc[i.val]'i.isLt := by
            intro i hi
            have his : (acc[i.val]'i.isLt).isSome = true := (Finset.mem_filter.mp hi).2
            cases hbi : acc[i.val]'i.isLt with
            | none => rw [hbi] at his; cases his
            | some kv' =>
              rcases kv' with ⟨k', v'⟩
              have hne : k' ≠ k := fun heq => by
                subst heq; exact hdisj k' v List.mem_cons_self i.val i.isLt v' hbi
              obtain ⟨j, hj, hbj⟩ := (hpresR k' v' hne).mpr ⟨i.val, i.isLt, hbi⟩
              refine ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hbj]⟩, ?_, hbj⟩
              intro hjp; subst hjp; rw [hbp] at hbj; cases hbj; exact hne rfl
          classical
          let f : Fin acc.size → Fin (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1.size :=
            fun i => if h : i ∈ oldKeys then (hMap i h).choose else ⟨p, hp⟩
          have hfMem : ∀ i ∈ oldKeys, f i ∈ newKeys.erase ⟨p, hp⟩ := by
            intro i hi
            simp only [f, hi, ↓reduceDIte]
            have hs := (hMap i hi).choose_spec
            exact Finset.mem_erase.mpr ⟨fun h => hs.2.1 (congrArg Fin.val h), hs.1⟩
          have hfInj : Set.InjOn f oldKeys := by
            intro i1 hi1 i2 hi2 heq
            have hi1' : i1 ∈ oldKeys := Finset.mem_coe.mp hi1
            have hi2' : i2 ∈ oldKeys := Finset.mem_coe.mp hi2
            have h1 : f i1 = (hMap i1 hi1').choose := by simp only [f, hi1', ↓reduceDIte]
            have h2 : f i2 = (hMap i2 hi2').choose := by simp only [f, hi2', ↓reduceDIte]
            rw [h1, h2] at heq
            have s1 := (hMap i1 hi1').choose_spec.2.2
            have s2 := (hMap i2 hi2').choose_spec.2.2
            rw [heq] at s1
            have hEqAcc : acc[i1.val]'i1.isLt = acc[i2.val]'i2.isLt := s1.symm.trans s2
            cases hb1 : acc[i1.val]'i1.isLt with
            | none =>
              have his := (Finset.mem_filter.mp hi1').2; rw [hb1] at his; cases his
            | some kv1 =>
              rcases kv1 with ⟨k1, v1⟩
              have hb2 : acc[i2.val]'i2.isLt = some (k1, v1) := hEqAcc.symm.trans hb1
              exact Fin.ext (hnd i1.val i2.val i1.isLt i2.isLt k1 v1 k1 v1 hb1 hb2 rfl)
          have hCardLe : oldKeys.card ≤ (newKeys.erase ⟨p, hp⟩).card :=
            Finset.card_le_card_of_injOn f hfMem hfInj
          have hpMem : ⟨p, hp⟩ ∈ newKeys := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hbp]⟩
          have hEraseCard : (newKeys.erase ⟨p, hp⟩).card + 1 = newKeys.card :=
            Finset.card_erase_add_one hpMem
          rw [hcardEq acc] at hCardLe
          rw [hcardEq _] at hEraseCard
          simp only [Bool.false_eq_true, ↓reduceIte] at hoccR
          omega
        suffices hByBool : ∀ (b : Bool), b = true →
            let res := rest.foldl step
              ((K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1, if b then cnt + 1 else cnt)
            res.1.size = newCap ∧
            res.2 = cnt + ((some (k, v) :: rest).filter Option.isSome).length ∧
            res.2 = k2OccCount res.1 ∧
            (∀ (i j : Nat) (hi : i < res.1.size) (hj : j < res.1.size) k1 v1 k2 v2,
              res.1[i] = some (k1, v1) → res.1[j] = some (k2, v2) → k1 = k2 → i = j) ∧
            (∀ (i : Nat) (hi : i < res.1.size) k0 v0, res.1[i] = some (k0, v0) →
              ∀ d < (i + res.1.size - k2Slot0 res.1.size k0) % res.1.size,
                (res.1[(k2Slot0 res.1.size k0 + d) % res.1.size]'(Nat.mod_lt _ (by omega))).isSome = true) ∧
            (∀ k' v', (∃ (i : Nat) (hi : i < res.1.size), res.1[i] = some (k', v')) ↔
              (∃ (i : Nat) (hi : i < acc.size), acc[i] = some (k', v')) ∨
              some (k', v') ∈ some (k, v) :: rest) by
          exact hByBool _ hAdded
        intro b hb
        subst hb
        dsimp only
        rw [hAdded] at hoccR
        simp only [↓reduceIte] at hoccR
        have hndRest : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length) k1 v1 k2 v2,
            rest[i] = some (k1, v1) → rest[j] = some (k2, v2) → k1 = k2 → i = j := by
          intro i j hi hj k1 v1 k2 v2 h1 h2 hk
          have := hndL (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) k1 v1 k2 v2 h1 h2 hk
          omega
        have hdisj' : ∀ k' v', some (k', v') ∈ rest →
            ∀ (i : Nat) (hi : i < (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1.size) v0,
              (K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1[i] ≠ some (k', v0) := by
          intro k' v' hm i hi v0 hbi
          have hne : k' ≠ k := by
            intro hkEq; subst hkEq
            obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hm
            have := hndL 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) k' v k' v' rfl hjEq rfl
            omega
          obtain ⟨i0, hi0, hbi0⟩ := (hpresR k' v0 hne).mp ⟨i, hi, hbi⟩
          exact hdisj k' v' (List.mem_cons_of_mem _ hm) i0 hi0 v0 hbi0
        have hrec := ih _ (cnt + 1) hszR hoccR
          (by simp at hlt; omega) hndR hchR hndRest hdisj'
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrec
        refine ⟨r1, by simp [r2]; omega, r3, r4, r5, fun k' v' => ?_⟩
        change (∃ i, ∃ (hi : i < (rest.foldl step
            ((K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1, cnt + 1)).1.size),
            (rest.foldl step ((K2Map.putRawAux acc k v acc.size (k2Slot0 acc.size k)).1,
              cnt + 1)).1[i] = some (k', v')) ↔ _
        rw [r6 k' v']
        by_cases hkk : k' = k
        · subst hkk
          constructor
          · rintro (⟨i, hi, hbi⟩ | hm)
            · obtain ⟨p, hp, hbp⟩ := hmemSelfR
              have hip := hndR i p hi hp k' v' k' v hbi hbp rfl
              subst hip; rw [hbp] at hbi; cases hbi
              exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ hm)
          · rintro (⟨i, hi, hbi⟩ | hm)
            · exact False.elim (hdisj k' v List.mem_cons_self i hi v' hbi)
            · simp only [List.mem_cons, Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩ | hrm
              · exact Or.inl hmemSelfR
              · exact Or.inr hrm
        · rw [hpresR k' v' hkk]
          simp [hkk]
      exact hMain _ hputEq.symm

theorem k2Map_insert_fullWF {α β : Type} [K2Key α] [LawfulK2Key α]
    {m : K2Map α β} (hwf : K2MapFullWF m) (k : α) (v : β) :
    K2MapFullWF (m.insert k v) ∧
    (m.insert k v).find? k = some v ∧
    (∀ k', k' ≠ k → (m.insert k v).find? k' = m.find? k') := by
  unfold K2Map.insert
  dsimp only
  -- First establish `m'` satisfies `K2MapFullWF` AND `m'.size + 1 < m'.buckets.size`.
  let m' := if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m
  have hm' : K2MapFullWF m' ∧ m'.size + 1 < m'.buckets.size ∧ ∀ k0, m'.find? k0 = m.find? k0 := by
    dsimp only [m']
    split_ifs with hre
    · have hCapNew : 16 ≤ max 32 (m.buckets.size * 2) := by omega
      have hGtNew : m.size < max 32 (m.buckets.size * 2) := by have := hwf.hLt; omega
      obtain ⟨hwfR, hszR, hcapR, hfindR⟩ := k2Map_rehash_fullWF hwf hCapNew hGtNew
      refine ⟨hwfR, ?_, hfindR⟩
      have h16 := hwf.hCap
      have hlt := hwf.hLt
      omega
    · refine ⟨hwf, ?_, fun _ => rfl⟩
      omega
  obtain ⟨hwf', hlt1, hfind'⟩ := hm'
  have hstep := k2_putRaw_step_wf m'.buckets m'.size k v hwf'.hCap hwf'.hSize hwf'.hLt
    hwf'.hNodup hwf'.hChain
  dsimp only at hstep
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := hstep
  set mOut : K2Map α β :=
      ⟨(K2Map.putRawAux m'.buckets k v m'.buckets.size (k2Slot0 m'.buckets.size k)).1,
       if (K2Map.putRawAux m'.buckets k v m'.buckets.size (k2Slot0 m'.buckets.size k)).2
       then m'.size + 1 else m'.size⟩
  have hWFOut : K2MapFullWF mOut :=
    { hCap := by dsimp only [mOut]; have := hwf'.hCap; omega
      hSize := hs2
      hLt := by dsimp only [mOut]; split_ifs <;> omega
      hNodup := hs3
      hChain := hs4 }
  change K2MapFullWF mOut ∧ mOut.find? k = some v ∧ ∀ k', k' ≠ k → mOut.find? k' = m.find? k'
  refine ⟨hWFOut, ?_, ?_⟩
  · exact (k2Map_find?_eq_some_iff hWFOut k v).mpr hs5
  · intro k' hne
    rw [← hfind' k']
    cases hold : m'.find? k' with
    | some v' =>
      have h1 := (k2Map_find?_eq_some_iff hwf' k' v').mp hold
      exact (k2Map_find?_eq_some_iff hWFOut k' v').mpr ((hs6 k' v' hne).mpr h1)
    | none =>
      cases hnew : mOut.find? k' with
      | none => rfl
      | some v' =>
        exfalso
        have h1 := (k2Map_find?_eq_some_iff hWFOut k' v').mp hnew
        have h2 := (k2Map_find?_eq_some_iff hwf' k' v').mpr ((hs6 k' v' hne).mp h1)
        rw [hold] at h2; cases h2

/-! ## Section 3: Hash-Bucketed DP Equivalence & Weight-Domination Theorem -/

def dpBucketCount : Nat := 256

@[inline] def boolBit (b : Bool) : Nat := if b then 1 else 0

@[inline] def hashDPState (st : DPState) : Nat :=
  let h0 := st.localState * 131 + st.bSum * 17 + st.e1Prox * 7 + st.earCarryG * 29
  let h1 := h0 + st.ordRun * 53 + st.leadOrdRun * 19 + st.exclMask * 37
  let flags :=
    boolBit st.e1Used + 2 * boolBit st.capUsed + 4 * boolBit st.hasZero +
    8 * boolBit st.hasDegS5 + 16 * boolBit st.hasNonportZ + 32 * boolBit st.hasGGe3 +
    64 * boolBit st.allOrdZero + 128 * boolBit st.hasOrd00 + 256 * boolBit st.hasOrd000
  (h1 * 31 + flags) % dpBucketCount

theorem hashDPState_lt (st : DPState) : hashDPState st < dpBucketCount :=
  Nat.mod_lt _ (by decide)

abbrev BucketDPTable := Array DPTable

def emptyBucketDP : BucketDPTable := Array.replicate dpBucketCount []

def insertDPBucketed (bt : BucketDPTable) (q : DPState) (v : List Int) : BucketDPTable :=
  let b := hashDPState q
  let cur := bt.getD b []
  let bt' := bt.set! b []
  bt'.set! b (insertDP q v cur)

def pruneDPBucketed (bt : BucketDPTable) : BucketDPTable :=
  bt.map pruneDP

def stepDPBucketedAux (spec : DPFilterSpec) (t : Nat)
    (wEdges : List (DPTransEdge × List Int)) (bt : BucketDPTable)
    (i : Nat) (acc : BucketDPTable) : BucketDPTable :=
  if h : i < bt.size then
    let acc' := bt[i].foldl (fun a (st, vs) =>
      wEdges.foldl (fun a2 (tr, wv) =>
        match advanceDPState spec t st tr with
        | none => a2
        | some st' =>
          vs.foldl (fun a3 v => insertDPBucketed a3 st' (vecAdd v wv)) a2) a) acc
    stepDPBucketedAux spec t wEdges bt (i + 1) acc'
  else acc
termination_by bt.size - i

def stepDPBucketed (spec : DPFilterSpec) (t : Nat)
    (wEdges : List (DPTransEdge × List Int)) (bt : BucketDPTable) : BucketDPTable :=
  pruneDPBucketed (stepDPBucketedAux spec t wEdges bt 0 emptyBucketDP)

def runDPIntermediateBucketed (cert : FixedSkeletonDPCert)
    (allWEdges : Array (List (DPTransEdge × List Int))) :
    Nat → BucketDPTable → BucketDPTable
  | 0, bt => bt
  | steps + 1, bt =>
    let prev := runDPIntermediateBucketed cert allWEdges steps bt
    stepDPBucketed cert.filter steps (allWEdges.getD steps []) prev

def checkSingleStartDPBucketed (cert : FixedSkeletonDPCert) (fixedVec : List Int)
    (allWEdges : Array (List (DPTransEdge × List Int)))
    (s0Local g0 e1Prox0 : Nat) : Bool :=
  match initDPState cert.filter s0Local g0 e1Prox0 with
  | none => true
  | some st0 =>
    let initBt := insertDPBucketed emptyBucketDP st0 fixedVec
    let btLast := runDPIntermediateBucketed cert allWEdges (cert.K - 1) initBt
    let lastEdges := allWEdges.getD (cert.K - 1) []
    allArray btLast fun bucket =>
      bucket.all fun (st, vs) =>
        lastEdges.all fun (tr, wv) =>
          if acceptFinalDPState cert.filter s0Local g0 e1Prox0 st tr then
            vs.all fun v => vecHasNeg (vecAdd v wv)
          else true

/-- Exact mirror of `VoronoiK3.evalTableTerm` using `sumBoundIdxsArr`. -/
def evalTableTermArr (den : Int) (faceBounds bndBounds : Array Int)
    (ts : TableTermSpec) : Option Int :=
  match sumBoundIdxsArr faceBounds ts.faceIdxs,
        sumBoundIdxsArr bndBounds ts.bndIdxs with
  | some fSum, some bSum =>
    let ang := if ts.piAngleNum == 0 then 0 else upperPiRat ts.piAngleNum den
    some (fSum + bSum + ang)
  | _, _ => none

theorem evalTableTermArr_eq (den : Int) (faceBounds bndBounds : Array Int) (ts : TableTermSpec) :
    evalTableTermArr den faceBounds bndBounds ts = evalTableTerm den faceBounds bndBounds ts := by
  unfold evalTableTermArr evalTableTerm
  rw [sumBoundIdxsArr_eq_sumBoundIdxs, sumBoundIdxsArr_eq_sumBoundIdxs]
  cases sumBoundIdxs faceBounds ts.faceIdxs.toList <;> cases sumBoundIdxs bndBounds ts.bndIdxs.toList <;> rfl

def evalTableTermsVecArr (den : Int) (kTables : Nat) (faceBounds bndBounds : Array Int)
    (terms : List TableTermSpec) : Option (List Int) :=
  if terms.length != kTables then none
  else
    let rec go : List TableTermSpec → Option (List Int)
      | [] => some []
      | ts :: rest =>
        match evalTableTermArr den faceBounds bndBounds ts, go rest with
        | some v, some vs => some (v :: vs)
        | _, _ => none
    go terms

theorem evalTableTermsVecArr_eq (den : Int) (kTables : Nat) (faceBounds bndBounds : Array Int)
    (terms : List TableTermSpec) :
    evalTableTermsVecArr den kTables faceBounds bndBounds terms =
      evalTableTermsVec den kTables faceBounds bndBounds terms := by
  unfold evalTableTermsVecArr evalTableTermsVec
  split_ifs
  · rfl
  · suffices hgo : ∀ L, evalTableTermsVecArr.go den faceBounds bndBounds L =
        evalTableTermsVec.go den faceBounds bndBounds L from hgo terms
    intro L
    induction L with
    | nil => rfl
    | cons ts rest ih =>
      unfold evalTableTermsVecArr.go evalTableTermsVec.go
      rw [evalTableTermArr_eq, ih]
      cases evalTableTerm den faceBounds bndBounds ts <;>
        cases evalTableTermsVec.go den faceBounds bndBounds rest <;> rfl

def preweightStepEdgesArr (cert : FixedSkeletonDPCert) (t : Nat) :
    Option (List (DPTransEdge × List Int)) :=
  let rec go : List DPTransEdge → Option (List (DPTransEdge × List Int))
    | [] => some []
    | tr :: rest =>
      match evalTableTermsVecArr cert.den cert.kTables cert.faceBounds cert.bndBounds
              tr.tableTerms.toList,
            go rest with
      | some wv, some pairs => some ((tr, wv) :: pairs)
      | _, _ => none
  go (cert.stepEdges.getD t #[]).toList

theorem preweightStepEdgesArr_eq (cert : FixedSkeletonDPCert) (t : Nat) :
    preweightStepEdgesArr cert t = preweightStepEdges cert t := by
  unfold preweightStepEdgesArr preweightStepEdges
  suffices hgo : ∀ L, preweightStepEdgesArr.go cert L = preweightStepEdges.go cert L from hgo _
  intro L
  induction L with
  | nil => rfl
  | cons tr rest ih =>
    unfold preweightStepEdgesArr.go preweightStepEdges.go
    rw [evalTableTermsVecArr_eq, ih]
    cases evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds tr.tableTerms.toList <;>
      cases preweightStepEdges.go cert rest <;> rfl

def preweightAllStepsArr (cert : FixedSkeletonDPCert) :
    Option (Array (List (DPTransEdge × List Int))) :=
  let rec go (t : Nat) : Option (List (List (DPTransEdge × List Int))) :=
    match t with
    | 0 => some []
    | t' + 1 =>
      match go t', preweightStepEdgesArr cert t' with
      | some acc, some cur => some (acc ++ [cur])
      | _, _ => none
  (go cert.K).map List.toArray

theorem preweightAllStepsArr_eq (cert : FixedSkeletonDPCert) :
    preweightAllStepsArr cert = preweightAllSteps cert := by
  unfold preweightAllStepsArr preweightAllSteps
  suffices hgo : ∀ t, preweightAllStepsArr.go cert t = preweightAllSteps.go cert t by
    rw [hgo]
  intro t
  induction t with
  | zero => rfl
  | succ t' ih =>
    unfold preweightAllStepsArr.go preweightAllSteps.go
    rw [ih, preweightStepEdgesArr_eq]
    cases preweightAllSteps.go cert t' <;> cases preweightStepEdges cert t' <;> rfl

def checkMotherTableDiffsArr (cert : FixedSkeletonDPCert) : Bool :=
  allArray cert.tableDiffs fun (mid, diff) =>
    mid < cert.motherTables.size &&
    match resolvePriceTable cert.filter.psiMode
        (cert.motherTables.getD mid ⟨0, #[], #[], #[], #[], #[], #[]⟩) diff with
    | some _ => true
    | none => false

theorem checkMotherTableDiffsArr_eq (cert : FixedSkeletonDPCert) :
    checkMotherTableDiffsArr cert = checkMotherTableDiffs cert :=
  allArray_eq_toList_all _ _

/-- Hash-bucketed (`256`-way) fixed-skeleton cyclic DP verifier mirroring
`VoronoiK3.checkFixedSkeletonDPBucketed`. -/
def checkFixedSkeletonDPBucketed (cert : FixedSkeletonDPCert) : Bool :=
  checkDPSchemaMode cert &&
  checkMotherTableDiffsArr cert &&
  match evalTableTermsVecArr cert.den cert.kTables cert.faceBounds cert.bndBounds
          cert.fixedTerms.toList,
        preweightAllStepsArr cert with
  | some fixedVec, some allWEdges =>
    let proxOpts : List Nat :=
      if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]
    allArray cert.startStates fun (s0Local, g0) =>
      proxOpts.all fun p0 =>
        checkSingleStartDPBucketed cert fixedVec allWEdges s0Local g0 p0
  | _, _ => false

/-- Two transition edges share identical automaton metadata (differing only in `tableTerms`). -/
def SameTransMeta (tr1 tr2 : DPTransEdge) : Prop :=
  tr1.srcLocal = tr2.srcLocal ∧
  tr1.dstLocal = tr2.dstLocal ∧
  tr1.gCur = tr2.gCur ∧
  tr1.gNext = tr2.gNext ∧
  tr1.srcE1Used = tr2.srcE1Used ∧
  tr1.srcE1Prox = tr2.srcE1Prox ∧
  tr1.dstE1Used = tr2.dstE1Used ∧
  tr1.dstE1Prox = tr2.dstE1Prox ∧
  tr1.isCutStep = tr2.isCutStep ∧
  tr1.isCapStep = tr2.isCapStep ∧
  tr1.capBAdd = tr2.capBAdd ∧
  tr1.earCarryG = tr2.earCarryG

theorem validE1Step_congr_meta {e1Flag : Bool} {psiMode : PsiMode} {tr1 tr2 : DPTransEdge}
    (hm : SameTransMeta tr1 tr2) :
    validE1Step e1Flag psiMode tr1 = validE1Step e1Flag psiMode tr2 := by
  rcases hm with ⟨_, _, _, _, h5, h6, h7, h8, h9, _, _, _⟩
  unfold validE1Step
  rw [h5, h6, h7, h8, h9]

theorem advanceDPState_congr_meta {spec : DPFilterSpec} {t : Nat} {st : DPState}
    {tr1 tr2 : DPTransEdge} (hm : SameTransMeta tr1 tr2) :
    advanceDPState spec t st tr1 = advanceDPState spec t st tr2 := by
  have he1 := validE1Step_congr_meta (e1Flag := spec.e1Flag) (psiMode := spec.psiMode) hm
  rcases hm with ⟨h1, h2, _, h4, h5, h6, h7, h8, _, h10, h11, h12⟩
  unfold advanceDPState
  rw [he1, h1, h2, h4, h5, h6, h7, h8, h10, h11, h12]

theorem acceptFinalDPState_congr_meta {spec : DPFilterSpec} {s0Local g0 e1Prox0 : Nat}
    {st : DPState} {tr1 tr2 : DPTransEdge} (hm : SameTransMeta tr1 tr2) :
    acceptFinalDPState spec s0Local g0 e1Prox0 st tr1 =
      acceptFinalDPState spec s0Local g0 e1Prox0 st tr2 := by
  have he1 := validE1Step_congr_meta (e1Flag := spec.e1Flag) (psiMode := spec.psiMode) hm
  rcases hm with ⟨h1, h2, _, h4, h5, h6, h7, h8, _, h10, h11, h12⟩
  unfold acceptFinalDPState
  rw [he1, h1, h2, h4, h5, h6, h7, h8, h10, h11, h12]

private theorem vecAdd_mono_both {k : Nat} {x1 x2 y1 y2 : List Int}
    (hx : VecLe k x1 x2) (hy : VecLe k y1 y2) :
    VecLe k (vecAdd x1 y1) (vecAdd x2 y2) := by
  have h1 : (vecAdd x1 y1).length = k := (vecAdd_length x1 y1 (hx.1.trans hy.1.symm)).trans hx.1
  have h2 : (vecAdd x2 y2).length = k := (vecAdd_length x2 y2 (hx.2.1.trans hy.2.1.symm)).trans hx.2.1
  refine ⟨h1, h2, fun j hj => ?_⟩
  rw [vecAdd_getD x1 y1 j (hx.1.trans hy.1.symm) (hx.1.symm ▸ hj),
      vecAdd_getD x2 y2 j (hx.2.1.trans hy.2.1.symm) (hx.2.1.symm ▸ hj)]
  linarith [hx.2.2 j hj, hy.2.2 j hj]

private theorem vecHasNeg_of_vecLe {k : Nat} {x y : List Int}
    (hle : VecLe k x y) (hy : vecHasNeg y = true) : vecHasNeg x = true := by
  rw [vecHasNeg_iff] at hy ⊢
  obtain ⟨j, hj, hlt⟩ := hy
  have hjk : j < k := hle.2.1 ▸ hj
  exact ⟨j, hle.1.symm ▸ hjk, lt_of_le_of_lt (hle.2.2 j hjk) hlt⟩

private theorem paretoInsert_subset (x : List Int) (acc : List (List Int)) :
    ∀ y ∈ paretoInsert x acc, y = x ∨ y ∈ acc := by
  intro y hy
  unfold paretoInsert at hy
  split_ifs at hy
  · exact Or.inr hy
  · simp only [List.mem_cons, List.mem_filter] at hy
    rcases hy with rfl | ⟨hm, _⟩
    · exact Or.inl rfl
    · exact Or.inr hm

theorem paretoPrune_subset (S : List (List Int)) : ∀ y ∈ paretoPrune S, y ∈ S := by
  suffices hfold : ∀ (L acc : List (List Int)) (y : List Int),
      y ∈ L.foldl (fun a x => paretoInsert x a) acc → y ∈ L ∨ y ∈ acc by
    intro y hy
    rcases hfold S [] y hy with hm | hnil
    · exact hm
    · cases hnil
  intro L
  induction L with
  | nil => intro acc y hy; exact Or.inr hy
  | cons x rest ih =>
    intro acc y hy
    rcases ih (paretoInsert x acc) y hy with hrm | hins
    · exact Or.inl (List.mem_cons_of_mem _ hrm)
    · rcases paretoInsert_subset x acc y hins with rfl | hacc
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hacc

theorem inDP_insertDP_iff (q : DPState) (v : List Int) (tbl : DPTable) (q' : DPState) (w : List Int) :
    InDP (insertDP q v tbl) q' w ↔ (q' = q ∧ w = v) ∨ InDP tbl q' w := by
  constructor
  · intro h
    induction tbl with
    | nil =>
      rcases h with ⟨ws, hm, hw⟩
      simp only [insertDP, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      simp only [List.mem_singleton] at hw
      exact Or.inl ⟨rfl, hw⟩
    | cons kv rest ih =>
      rcases kv with ⟨k, vs⟩
      unfold insertDP at h
      by_cases hkq : k = q
      · subst hkq
        simp only [beq_self_eq_true, ↓reduceIte] at h
        rcases h with ⟨ws, hm, hw⟩
        simp only [List.mem_cons] at hm
        rcases hm with heq | hrest
        · cases heq
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hvs
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨vs, List.mem_cons_self, hvs⟩
        · exact Or.inr ⟨ws, List.mem_cons_of_mem _ hrest, hw⟩
      · have hf : (k == q) = false := beq_false_of_ne hkq
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        rcases h with ⟨ws, hm, hw⟩
        simp only [List.mem_cons] at hm
        rcases hm with heq | hrest
        · cases heq; exact Or.inr ⟨vs, List.mem_cons_self, hw⟩
        · rcases ih ⟨ws, hrest, hw⟩ with hself | ⟨ws', hm', hw'⟩
          · exact Or.inl hself
          · exact Or.inr ⟨ws', List.mem_cons_of_mem _ hm', hw'⟩
  · rintro (⟨rfl, rfl⟩ | hold)
    · exact inDP_insertDP_self q' w tbl
    · exact inDP_insertDP_old q v tbl hold

/-- Membership predicate in a 256-bucket `BucketDPTable`. -/
def InBucketDP (bt : BucketDPTable) (q : DPState) (v : List Int) : Prop :=
  InDP (bt.getD (hashDPState q) []) q v

/-- Structural well-formedness of a `BucketDPTable`. -/
structure BucketDPWF (k : Nat) (bt : BucketDPTable) : Prop where
  hSize : bt.size = dpBucketCount
  hLen : ∀ b < dpBucketCount, ∀ q v, InDP (bt.getD b []) q v → v.length = k

theorem emptyBucketDP_wf (k : Nat) : BucketDPWF k emptyBucketDP where
  hSize := by simp [emptyBucketDP]
  hLen b hb _ _ h := by
    have hget : emptyBucketDP.getD b [] = [] := by
      rw [array_getD_eq_getElem emptyBucketDP (by simpa [emptyBucketDP] using hb)]
      simp [emptyBucketDP]
    rw [hget] at h
    rcases h with ⟨_, hm, _⟩; cases hm

theorem insertDPBucketed_spec {k : Nat} {bt : BucketDPTable} {q : DPState} {v : List Int}
    (hwf : BucketDPWF k bt) (hv : v.length = k) :
    BucketDPWF k (insertDPBucketed bt q v) ∧
    InBucketDP (insertDPBucketed bt q v) q v ∧
    (∀ q' w, InBucketDP bt q' w → InBucketDP (insertDPBucketed bt q v) q' w) := by
  have hbLt : hashDPState q < bt.size := by rw [hwf.hSize]; exact hashDPState_lt q
  have hgetEq : ∀ b, (insertDPBucketed bt q v).getD b [] =
      if b = hashDPState q then insertDP q v (bt.getD (hashDPState q) []) else bt.getD b [] := by
    intro b
    unfold insertDPBucketed
    dsimp only
    rw [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.array_set!_getD_eq, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.array_set!_getD_eq]
    by_cases hbq : hashDPState q = b
    · subst hbq; simp [hbLt]
    · have hne : b ≠ hashDPState q := fun h => hbq h.symm
      simp [hbq, hne]
  have hSzOut : (insertDPBucketed bt q v).size = dpBucketCount := by
    unfold insertDPBucketed; simp [hwf.hSize]
  refine ⟨⟨hSzOut, fun b hb q' w hw => ?_⟩, ?_, ?_⟩
  · rw [hgetEq b] at hw
    by_cases hbq : b = hashDPState q
    · subst hbq; simp only [↓reduceIte] at hw
      exact insertDP_length hv (hwf.hLen (hashDPState q) (hashDPState_lt q)) q' w hw
    · simp only [hbq, ↓reduceIte] at hw
      exact hwf.hLen b hb q' w hw
  · unfold InBucketDP
    rw [hgetEq (hashDPState q), ite_eq_left rfl]
    exact inDP_insertDP_self q v _
  · intro q' w hw
    unfold InBucketDP at hw ⊢
    rw [hgetEq (hashDPState q')]
    by_cases hbq : hashDPState q' = hashDPState q
    · simp only [hbq, ↓reduceIte]
      exact inDP_insertDP_old q v _ (hbq ▸ hw)
    · simp only [hbq, ↓reduceIte]
      exact hw

theorem pruneDPBucketed_upward_sound {k : Nat} {bt : BucketDPTable}
    (hwf : BucketDPWF k bt) :
    BucketDPWF k (pruneDPBucketed bt) ∧
    (∀ q x, InBucketDP bt q x → ∃ y, InBucketDP (pruneDPBucketed bt) q y ∧ VecLe k x y) := by
  have hSz : (pruneDPBucketed bt).size = dpBucketCount := by
    unfold pruneDPBucketed; simp [hwf.hSize]
  have hGet : ∀ b < dpBucketCount, (pruneDPBucketed bt).getD b [] = pruneDP (bt.getD b []) := by
    intro b hb
    have hb1 : b < bt.size := by rw [hwf.hSize]; exact hb
    have hb2 : b < (pruneDPBucketed bt).size := by rw [hSz]; exact hb
    rw [array_getD_eq_getElem (pruneDPBucketed bt) hb2, array_getD_eq_getElem bt hb1]
    simp [pruneDPBucketed]
  refine ⟨⟨hSz, fun b hb q y hy => ?_⟩, fun q x hx => ?_⟩
  · rw [hGet b hb] at hy
    exact (pruneDP_upward_sound (hwf.hLen b hb)).1 q y hy
  · unfold InBucketDP at hx ⊢
    rw [hGet (hashDPState q) (hashDPState_lt q)]
    exact (pruneDP_upward_sound (hwf.hLen (hashDPState q) (hashDPState_lt q))).2 q x hx

theorem stepDPBucketed_upward_sound {spec : DPFilterSpec} {t k : Nat}
    {wEdges : List (DPTransEdge × List Int)} {bt : BucketDPTable}
    (hwf : BucketDPWF k bt)
    (hEdgeLen : ∀ ew ∈ wEdges, ew.2.length = k) :
    BucketDPWF k (stepDPBucketed spec t wEdges bt) ∧
    (∀ {st st' : DPState} {tr : DPTransEdge} {wv x : List Int},
      InBucketDP bt st x →
      (tr, wv) ∈ wEdges →
      advanceDPState spec t st tr = some st' →
      ∃ y, InBucketDP (stepDPBucketed spec t wEdges bt) st' y ∧ VecLe k (vecAdd x wv) y) := by
  have hInsList : ∀ (vs : List (List Int)) (st' : DPState) (wv : List Int) (init : BucketDPTable),
      (∀ v ∈ vs, v.length = k) → wv.length = k → BucketDPWF k init →
      let out := vs.foldl (fun acc v => insertDPBucketed acc st' (vecAdd v wv)) init
      BucketDPWF k out ∧
      (∀ q w, InBucketDP init q w → InBucketDP out q w) ∧
      (∀ v ∈ vs, InBucketDP out st' (vecAdd v wv)) := by
    intro vs st' wv
    induction vs with
    | nil => intro init _ _ hinit; exact ⟨hinit, fun _ _ h => h, fun _ h => nomatch h⟩
    | cons v rest ih =>
      intro init hvs hwv hinit
      have hvLen : (vecAdd v wv).length = k :=
        (vecAdd_length v wv ((hvs v List.mem_cons_self).trans hwv.symm)).trans
          (hvs v List.mem_cons_self)
      obtain ⟨h1WF, h1Self, h1Old⟩ := insertDPBucketed_spec hinit hvLen
      obtain ⟨h2WF, h2Old, h2Rest⟩ := ih (insertDPBucketed init st' (vecAdd v wv))
        (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) hwv h1WF
      refine ⟨h2WF, fun q w hw => h2Old q w (h1Old q w hw), fun u hu => ?_⟩
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hr
      · exact h2Old st' _ h1Self
      · exact h2Rest u hr
  have hEdgeFold : ∀ (E : List (DPTransEdge × List Int)) (st : DPState)
      (vs : List (List Int)) (init : BucketDPTable),
      (∀ ew ∈ E, ew.2.length = k) → (∀ v ∈ vs, v.length = k) → BucketDPWF k init →
      let out := E.foldl (fun acc2 (tr, wv) =>
        match advanceDPState spec t st tr with
        | none => acc2
        | some st' => vs.foldl (fun acc3 v => insertDPBucketed acc3 st' (vecAdd v wv)) acc2) init
      BucketDPWF k out ∧
      (∀ q w, InBucketDP init q w → InBucketDP out q w) ∧
      (∀ {tr wv st' v}, (tr, wv) ∈ E → advanceDPState spec t st tr = some st' → v ∈ vs →
        InBucketDP out st' (vecAdd v wv)) := by
    intro E st vs
    induction E with
    | nil => intro init _ _ hinit; exact ⟨hinit, fun _ _ h => h, fun h => nomatch h⟩
    | cons ew rest ih =>
      intro init hE hvs hinit
      rcases ew with ⟨tr0, wv0⟩
      have hwv0 : wv0.length = k := hE (tr0, wv0) List.mem_cons_self
      have hrestE : ∀ e ∈ rest, e.2.length = k := fun e he => hE e (List.mem_cons_of_mem _ he)
      cases hadv : advanceDPState spec t st tr0 with
      | none =>
        simp only [List.foldl_cons, hadv]
        obtain ⟨hL, hO, hC⟩ := ih init hrestE hvs hinit
        refine ⟨hL, hO, fun hmem hadv' hv => ?_⟩
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hrm
        · cases heq; rw [hadv] at hadv'; cases hadv'
        · exact hC hrm hadv' hv
      | some st0 =>
        simp only [List.foldl_cons, hadv]
        obtain ⟨hL1, hO1, hC1⟩ := hInsList vs st0 wv0 init hvs hwv0 hinit
        obtain ⟨hL2, hO2, hC2⟩ := ih _ hrestE hvs hL1
        refine ⟨hL2, fun q w hw => hO2 q w (hO1 q w hw), fun {tr wv st' v} hmem hadv' hv => ?_⟩
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hrm
        · cases heq; rw [hadv] at hadv'; cases hadv'
          exact hO2 st0 _ (hC1 v hv)
        · exact hC2 hrm hadv' hv
  have hBktFold : ∀ (T : DPTable) (init : BucketDPTable),
      (∀ q w, InDP T q w → w.length = k) → BucketDPWF k init →
      let out := T.foldl (fun a (st, vs) =>
        wEdges.foldl (fun a2 (tr, wv) =>
          match advanceDPState spec t st tr with
          | none => a2
          | some st' => vs.foldl (fun a3 v => insertDPBucketed a3 st' (vecAdd v wv)) a2) a) init
      BucketDPWF k out ∧
      (∀ q w, InBucketDP init q w → InBucketDP out q w) ∧
      (∀ {st st' tr wv x}, InDP T st x → (tr, wv) ∈ wEdges →
        advanceDPState spec t st tr = some st' → InBucketDP out st' (vecAdd x wv)) := by
    intro T
    induction T with
    | nil => intro init _ hinit; exact ⟨hinit, fun _ _ h => h, fun ⟨_, hm, _⟩ => nomatch hm⟩
    | cons sv rest ih =>
      intro init hT hinit
      rcases sv with ⟨st0, vs0⟩
      have hvs0 : ∀ v ∈ vs0, v.length = k := fun v hv => hT st0 v ⟨vs0, List.mem_cons_self, hv⟩
      have hrestT : ∀ q w, InDP rest q w → w.length = k :=
        fun q w ⟨ws, hm, hw⟩ => hT q w ⟨ws, List.mem_cons_of_mem _ hm, hw⟩
      obtain ⟨hL1, hO1, hC1⟩ := hEdgeFold wEdges st0 vs0 init hEdgeLen hvs0 hinit
      obtain ⟨hL2, hO2, hC2⟩ := ih _ hrestT hL1
      refine ⟨hL2, fun q w hw => hO2 q w (hO1 q w hw), fun {st st' tr wv x} hx htr hadv => ?_⟩
      rcases hx with ⟨ws, hm, hxw⟩
      simp only [List.mem_cons] at hm
      rcases hm with heq | hrm
      · cases heq; exact hO2 _ _ (hC1 htr hadv hxw)
      · exact hC2 ⟨ws, hrm, hxw⟩ htr hadv
  have hAux : ∀ (i : Nat) (acc : BucketDPTable), BucketDPWF k acc →
      let out := stepDPBucketedAux spec t wEdges bt i acc
      BucketDPWF k out ∧
      (∀ q w, InBucketDP acc q w → InBucketDP out q w) ∧
      (∀ (b : Nat) (hb : b < bt.size), i ≤ b →
        ∀ {st st' tr wv x}, InDP bt[b] st x → (tr, wv) ∈ wEdges →
          advanceDPState spec t st tr = some st' → InBucketDP out st' (vecAdd x wv)) := by
    intro i
    induction hn : bt.size - i generalizing i with
    | zero =>
      intro acc hacc
      have hge : ¬(i < bt.size) := by omega
      rw [stepDPBucketedAux]
      simp only [hge, ↓reduceDIte]
      exact ⟨hacc, fun _ _ h => h, fun b hb hib => by omega⟩
    | succ r ih =>
      intro acc hacc
      have hlt : i < bt.size := by omega
      rw [stepDPBucketedAux]
      simp only [hlt, ↓reduceDIte]
      have hiLen : ∀ q w, InDP bt[i] q w → w.length = k := by
        have hiB : i < dpBucketCount := hwf.hSize ▸ hlt
        simpa [array_getD_eq_getElem bt hlt] using hwf.hLen i hiB
      obtain ⟨h1WF, h1Old, h1Cur⟩ := hBktFold bt[i] acc hiLen hacc
      obtain ⟨h2WF, h2Old, h2Rest⟩ := ih (i + 1) (by omega) _ h1WF
      refine ⟨h2WF, fun q w hw => h2Old q w (h1Old q w hw), fun b hb hib {st st' tr wv x} hx htr hadv => ?_⟩
      by_cases hbi : b = i
      · subst hbi; exact h2Old _ _ (h1Cur hx htr hadv)
      · exact h2Rest b hb (by omega) hx htr hadv
  obtain ⟨hRawWF, _, hRawCov⟩ := hAux 0 emptyBucketDP (emptyBucketDP_wf k)
  obtain ⟨hPrWF, hPrCov⟩ := pruneDPBucketed_upward_sound hRawWF
  refine ⟨hPrWF, fun {st st' tr wv x} hx htr hadv => ?_⟩
  have hbLt : hashDPState st < bt.size := hwf.hSize.symm ▸ hashDPState_lt st
  have hx' : InDP bt[hashDPState st] st x := by
    simpa [InBucketDP, array_getD_eq_getElem bt hbLt] using hx
  exact hPrCov st' (vecAdd x wv) (hRawCov (hashDPState st) hbLt (Nat.zero_le _) hx' htr hadv)

/-- Eliminate membership from `stepDPTable`: every vector in `stepDPTable` comes from
an existing `(st, x)` in `tbl` advanced along an edge `(tr, wv) ∈ wEdges`. -/
theorem inDP_stepDPTable_elim {spec : DPFilterSpec} {t : Nat}
    {wEdges : List (DPTransEdge × List Int)} {tbl : DPTable}
    {st' : DPState} {x' : List Int}
    (hmem : InDP (stepDPTable spec t wEdges tbl) st' x') :
    ∃ st x tr wv, InDP tbl st x ∧ (tr, wv) ∈ wEdges ∧
      advanceDPState spec t st tr = some st' ∧ x' = vecAdd x wv := by
  unfold stepDPTable at hmem
  rcases hmem with ⟨ws, hws, hx'⟩
  obtain ⟨⟨q0, vs0⟩, hq0, heq⟩ := List.mem_map.mp hws
  cases heq
  have hraw : InDP (tbl.foldl (fun acc (st, vs) =>
      wEdges.foldl (fun acc2 (tr, wv) =>
        match advanceDPState spec t st tr with
        | none => acc2
        | some st1 => vs.foldl (fun acc3 v => insertDP st1 (vecAdd v wv) acc3) acc2) acc) [])
      st' x' :=
    ⟨vs0, hq0, paretoPrune_subset vs0 x' hx'⟩
  have hInsElim : ∀ (vs : List (List Int)) (st1 : DPState) (wv : List Int) (init : DPTable),
      InDP (vs.foldl (fun acc v => insertDP st1 (vecAdd v wv) acc) init) st' x' →
      InDP init st' x' ∨ (st' = st1 ∧ ∃ v ∈ vs, x' = vecAdd v wv) := by
    intro vs st1 wv
    induction vs with
    | nil => intro init h; exact Or.inl h
    | cons v rest ih =>
      intro init h
      rcases ih (insertDP st1 (vecAdd v wv) init) h with h1 | ⟨hst, u, hu, hxu⟩
      · rcases (inDP_insertDP_iff st1 (vecAdd v wv) init st' x').mp h1 with ⟨rfl, rfl⟩ | h0
        · exact Or.inr ⟨rfl, v, List.mem_cons_self, rfl⟩
        · exact Or.inl h0
      · exact Or.inr ⟨hst, u, List.mem_cons_of_mem _ hu, hxu⟩
  have hEdgeElim : ∀ (E : List (DPTransEdge × List Int)) (st : DPState) (vs : List (List Int))
      (init : DPTable),
      InDP (E.foldl (fun acc2 (tr, wv) =>
        match advanceDPState spec t st tr with
        | none => acc2
        | some st1 => vs.foldl (fun acc3 v => insertDP st1 (vecAdd v wv) acc3) acc2) init) st' x' →
      InDP init st' x' ∨
      ∃ tr wv v, (tr, wv) ∈ E ∧ advanceDPState spec t st tr = some st' ∧ v ∈ vs ∧ x' = vecAdd v wv := by
    intro E st vs
    induction E with
    | nil => intro init h; exact Or.inl h
    | cons ew rest ih =>
      intro init h
      rcases ew with ⟨tr0, wv0⟩
      simp only [List.foldl_cons] at h
      cases hadv : advanceDPState spec t st tr0 with
      | none =>
        simp only [hadv] at h
        rcases ih init h with h0 | ⟨tr, wv, v, hm, ha, hv, hx⟩
        · exact Or.inl h0
        · exact Or.inr ⟨tr, wv, v, List.mem_cons_of_mem _ hm, ha, hv, hx⟩
      | some st1 =>
        simp only [hadv] at h
        rcases ih _ h with h1 | ⟨tr, wv, v, hm, ha, hv, hx⟩
        · rcases hInsElim vs st1 wv0 init h1 with h0 | ⟨rfl, v, hv, hx⟩
          · exact Or.inl h0
          · exact Or.inr ⟨tr0, wv0, v, List.mem_cons_self, hadv, hv, hx⟩
        · exact Or.inr ⟨tr, wv, v, List.mem_cons_of_mem _ hm, ha, hv, hx⟩
  have hTblElim : ∀ (T init : DPTable),
      InDP (T.foldl (fun acc (st, vs) =>
        wEdges.foldl (fun acc2 (tr, wv) =>
          match advanceDPState spec t st tr with
          | none => acc2
          | some st1 => vs.foldl (fun acc3 v => insertDP st1 (vecAdd v wv) acc3) acc2) acc) init)
        st' x' →
      InDP init st' x' ∨
      ∃ st x tr wv, InDP T st x ∧ (tr, wv) ∈ wEdges ∧
        advanceDPState spec t st tr = some st' ∧ x' = vecAdd x wv := by
    intro T
    induction T with
    | nil => intro init h; exact Or.inl h
    | cons sv rest ih =>
      intro init h
      rcases sv with ⟨st0, vs0⟩
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨st, x, tr, wv, ⟨ws, hm, hxw⟩, htr, ha, hx⟩
      · rcases hEdgeElim wEdges st0 vs0 init h1 with h0 | ⟨tr, wv, v, htr, ha, hv, hx⟩
        · exact Or.inl h0
        · exact Or.inr ⟨st0, v, tr, wv, ⟨vs0, List.mem_cons_self, hv⟩, htr, ha, hx⟩
      · exact Or.inr ⟨st, x, tr, wv, ⟨ws, List.mem_cons_of_mem _ hm, hxw⟩, htr, ha, hx⟩
  rcases hTblElim tbl [] hraw with ⟨_, hm, _⟩ | hex
  · cases hm
  · exact hex

/-- Reachability invariant for `st.earCarryG` at DP step `s`:
if `s ∈ earFu`, `st.earCarryG` satisfies `posLo[s] ≤ _ ≤ posHi[s]`;
otherwise if `0 < s` and `s - 1 ∈ earFu`, `st.earCarryG` satisfies `posLo[s-1] ≤ _ ≤ posHi[s-1]`. -/
def ReachableEarCarry (spec : DPFilterSpec) (s : Nat) (st : DPState) : Prop :=
  if spec.earFu.contains s then
    spec.posLo.getD s spec.gLo ≤ st.earCarryG ∧ st.earCarryG ≤ spec.posHi.getD s spec.gHi
  else if 0 < s && spec.earFu.contains (s - 1) then
    spec.posLo.getD (s - 1) spec.gLo ≤ st.earCarryG ∧ st.earCarryG ≤ spec.posHi.getD (s - 1) spec.gHi
  else True

private theorem initDPState_reachableEarCarry {spec : DPFilterSpec} {s0 g0 p0 : Nat} {st0 : DPState}
    (h : initDPState spec s0 g0 p0 = some st0) :
    ReachableEarCarry spec 0 st0 := by
  unfold initDPState at h
  dsimp only at h
  split at h
  · cases h
  · next h1 =>
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
      unfold ReachableEarCarry
      dsimp only
      by_cases hfu : spec.earFu.contains 0 = true
      · simp only [hfu, ↓reduceIte]
        exact ⟨h1.1.1, h1.1.2⟩
      · have hfuf : spec.earFu.contains 0 = false := Bool.eq_false_iff.mpr hfu
        simp only [hfuf, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.false_and]

private theorem ite_none_elim {α : Type*} {c : Prop} [Decidable c] {t : Option α} {x : α}
    (h : (if c then none else t) = some x) : ¬ c ∧ t = some x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem advanceDPState_earCarry_eq {spec : DPFilterSpec} {s : Nat}
    {st st' : DPState} {tr : DPTransEdge}
    (hadv : advanceDPState spec s st tr = some st')
    (hfm : spec.earFm.contains s = true) :
    st.earCarryG = tr.earCarryG := by
  unfold advanceDPState at hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨h6, _⟩ := ite_none_elim hadv
  by_contra hne
  apply h6
  have hbne : (tr.earCarryG != st.earCarryG) = true := bne_iff_ne.mpr (Ne.symm hne)
  rw [hfm, hbne]; rfl

private theorem advanceDPState_reachableEarCarry {spec : DPFilterSpec} {s : Nat}
    {st st' : DPState} {tr : DPTransEdge}
    (hprev : ReachableEarCarry spec s st)
    (hadv : advanceDPState spec s st tr = some st') :
    ReachableEarCarry spec (s + 1) st' := by
  unfold advanceDPState at hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨h7, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  have ⟨_, hadv⟩ := ite_none_elim hadv
  simp only [Option.some.injEq] at hadv
  subst hadv
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h7
  unfold ReachableEarCarry at hprev ⊢
  dsimp only
  simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel]
  by_cases hfuN : spec.earFu.contains (s + 1) = true
  · simp only [hfuN, ↓reduceIte]
    exact ⟨h7.1, h7.2⟩
  · have hfuNf : spec.earFu.contains (s + 1) = false := Bool.eq_false_iff.mpr hfuN
    simp only [hfuNf, Bool.false_eq_true, ↓reduceIte]
    by_cases hfuS : spec.earFu.contains s = true
    · simp only [hfuS, ↓reduceIte] at hprev ⊢
      exact hprev
    · have hfuSf : spec.earFu.contains s = false := Bool.eq_false_iff.mpr hfuS
      simp only [hfuSf, Bool.false_eq_true, ↓reduceIte]

/-- **Master Hash-Bucketed & Edge-Domination Soundness Theorem**:
if `checkFixedSkeletonDPBucketed cert2 = true`, and `cert1` agrees with `cert2` on
schema/filter/fixed/bounds while every reachable step edge `tr1` of `cert1` is
metadata-matched and componentwise weight-dominated by some edge `tr2` of `cert2`
(allowing both `bestMap` expansion and dead unreachable `earCarryG` branches),
then `FixedSkeletonDP.checkFixedSkeletonDP cert1 = true`. -/
theorem checkFixedSkeletonDP_of_bucketed_dominated
    (cert1 cert2 : FixedSkeletonDPCert)
    (hSchema1 : checkDPSchemaMode cert1 = true)
    (hMothers1 : checkMotherTableDiffs cert1 = true)
    (hK : cert1.K = cert2.K)
    (hDen : cert1.den = cert2.den)
    (hKT : cert1.kTables = cert2.kTables)
    (hFilt : cert1.filter = cert2.filter)
    (hFB : cert1.faceBounds = cert2.faceBounds)
    (hBB : cert1.bndBounds = cert2.bndBounds)
    (hFix : cert1.fixedTerms = cert2.fixedTerms)
    (hStarts : ∀ s0 g0, (s0, g0) ∈ cert1.startStates.toList → g0 ≤ cert1.filter.B0 →
      (s0, g0) ∈ cert2.startStates.toList)
    (hPre1 : ∃ w1, preweightAllSteps cert1 = some w1)
    (hDom : ∀ (t : Nat) (_ht : t < cert1.K) (tr1 : DPTransEdge) (wv1 : List Int),
      tr1 ∈ (cert1.stepEdges.getD t #[]).toList →
      evalTableTermsVec cert1.den cert1.kTables cert1.faceBounds cert1.bndBounds
        tr1.tableTerms.toList = some wv1 →
      (cert1.filter.earFm.contains t = true →
        (∃ st : DPState, ReachableEarCarry cert1.filter t st ∧ st.earCarryG = tr1.earCarryG)) →
      ∃ tr2 wv2,
        tr2 ∈ (cert2.stepEdges.getD t #[]).toList ∧
        evalTableTermsVec cert2.den cert2.kTables cert2.faceBounds cert2.bndBounds
          tr2.tableTerms.toList = some wv2 ∧
        SameTransMeta tr1 tr2 ∧
        VecLe cert1.kTables wv1 wv2)
    (hChk2 : checkFixedSkeletonDPBucketed cert2 = true) :
    checkFixedSkeletonDP cert1 = true := by
  unfold checkFixedSkeletonDPBucketed at hChk2
  simp only [Bool.and_eq_true, checkMotherTableDiffsArr_eq, evalTableTermsVecArr_eq,
    preweightAllStepsArr_eq] at hChk2
  obtain ⟨⟨_hSch2, _hM2⟩, hBody2⟩ := hChk2
  cases hFixEv : evalTableTermsVec cert2.den cert2.kTables cert2.faceBounds cert2.bndBounds
      cert2.fixedTerms.toList with
  | none => simp [hFixEv] at hBody2
  | some fixedVec =>
    cases hAll2 : preweightAllSteps cert2 with
    | none => simp [hFixEv, hAll2] at hBody2
    | some allW2 =>
      simp only [hFixEv, hAll2] at hBody2
      rw [allArray_eq_toList_all] at hBody2
      obtain ⟨allW1, hAll1⟩ := hPre1
      have hFixEv1 : evalTableTermsVec cert1.den cert1.kTables cert1.faceBounds cert1.bndBounds
          cert1.fixedTerms.toList = some fixedVec := by
        simpa [hDen, hKT, hFB, hBB, hFix] using hFixEv
      have hFixLen : fixedVec.length = cert1.kTables := evalTableTermsVec_length hFixEv1
      obtain ⟨_, hPre1Step⟩ := preweightAllSteps_sound hAll1
      obtain ⟨_, hPre2Step⟩ := preweightAllSteps_sound hAll2
      -- Step-edge domination translated directly onto preweighted lists `allW1`, `allW2`
      have hEdgeDom : ∀ (t : Nat) (_ht : t < cert1.K) (tr1 : DPTransEdge) (wv1 : List Int),
          (tr1, wv1) ∈ allW1.getD t [] →
          (cert1.filter.earFm.contains t = true →
            ∃ st : DPState, ReachableEarCarry cert1.filter t st ∧ st.earCarryG = tr1.earCarryG) →
          ∃ tr2 wv2, (tr2, wv2) ∈ allW2.getD t [] ∧ SameTransMeta tr1 tr2 ∧
            VecLe cert1.kTables wv1 wv2 := by
        intro t ht tr1 wv1 hmem1 hreach
        have hp1 := hPre1Step t ht
        -- Recover `tr1 ∈ cert1.stepEdges[t]` and `evalTableTermsVec ... tr1 = some wv1`
        have hrec1 : ∀ (L : List DPTransEdge) (out : List (DPTransEdge × List Int)),
            preweightStepEdges.go cert1 L = some out →
            (tr1, wv1) ∈ out →
            tr1 ∈ L ∧ evalTableTermsVec cert1.den cert1.kTables cert1.faceBounds cert1.bndBounds
              tr1.tableTerms.toList = some wv1 := by
          intro L
          induction L with
          | nil => intro out ho hm; simp [preweightStepEdges.go] at ho; subst ho; cases hm
          | cons e es ih =>
            intro out ho hm
            simp only [preweightStepEdges.go] at ho
            cases he : evalTableTermsVec cert1.den cert1.kTables cert1.faceBounds cert1.bndBounds
                e.tableTerms.toList with
            | none => simp [he] at ho
            | some w =>
              cases hr : preweightStepEdges.go cert1 es with
              | none => simp [he, hr] at ho
              | some ps =>
                simp only [he, hr, Option.some.injEq] at ho
                subst ho
                simp only [List.mem_cons, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩ | hrm
                · exact ⟨List.mem_cons_self, he⟩
                · obtain ⟨h1, h2⟩ := ih ps hr hrm
                  exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        obtain ⟨htr1Mem, htr1Ev⟩ := hrec1 _ _ hp1 hmem1
        obtain ⟨tr2, wv2, htr2Mem, htr2Ev, hmeta, hle⟩ := hDom t ht tr1 wv1 htr1Mem htr1Ev hreach
        obtain ⟨_, hCov2⟩ := preweightStepEdges_sound (hPre2Step t (hK ▸ ht))
        obtain ⟨wv2', hmem2, hev2'⟩ := hCov2 tr2 htr2Mem
        rw [htr2Ev] at hev2'; cases hev2'
        exact ⟨tr2, wv2, hmem2, hmeta, hle⟩
      -- Unfold `checkFixedSkeletonDP cert1`
      unfold checkFixedSkeletonDP
      simp only [hSchema1, hMothers1, Bool.true_and, hFixEv1, hAll1, List.all_eq_true]
      intro sg hsg p0 hp0
      rcases sg with ⟨s0, g0⟩
      unfold checkSingleStartDP
      cases hInit1 : initDPState cert1.filter s0 g0 p0 with
      | none => rfl
      | some st0 =>
        have hg0Le : g0 ≤ cert1.filter.B0 := by
          unfold initDPState at hInit1
          dsimp only at hInit1
          split at hInit1
          · cases hInit1
          · next h1 =>
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
            exact h1.2
        have hsg2 : (s0, g0) ∈ cert2.startStates.toList := hStarts s0 g0 hsg hg0Le
        have hSingle2 : checkSingleStartDPBucketed cert2 fixedVec allW2 s0 g0 p0 = true := by
          have hall := List.all_eq_true.mp hBody2 (s0, g0) hsg2
          exact List.all_eq_true.mp hall p0 (by simpa [hFilt] using hp0)
        unfold checkSingleStartDPBucketed at hSingle2
        have hInit2 : initDPState cert2.filter s0 g0 p0 = some st0 := by rwa [← hFilt]
        simp only [hInit2] at hSingle2
        -- Inductive domination across steps `s ≤ cert1.K - 1`
        have hRunDom : ∀ (s : Nat), s ≤ cert1.K - 1 →
            let tbl1 := runDPIntermediate cert1 allW1 s [(st0, [fixedVec])]
            let bt2 := runDPIntermediateBucketed cert2 allW2 s
              (insertDPBucketed emptyBucketDP st0 fixedVec)
            BucketDPWF cert1.kTables bt2 ∧
            (∀ q x, InDP tbl1 q x →
              x.length = cert1.kTables ∧
              ReachableEarCarry cert1.filter s q ∧
              ∃ y, InBucketDP bt2 q y ∧ VecLe cert1.kTables x y) := by
          intro s
          induction s with
          | zero =>
            intro _
            obtain ⟨hWF0, hSelf0, _⟩ := insertDPBucketed_spec (emptyBucketDP_wf cert1.kTables) hFixLen
            refine ⟨hWF0, fun q x hx => ?_⟩
            rcases hx with ⟨ws, hm, hxw⟩
            simp only [runDPIntermediate, List.mem_singleton, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [List.mem_singleton] at hxw
            rw [hxw]
            exact ⟨hFixLen, initDPState_reachableEarCarry hInit1, fixedVec, hSelf0, vecLe_refl hFixLen⟩
          | succ s' ih =>
            intro hs
            have hK3 : 3 ≤ cert1.K := by
              unfold checkDPSchemaMode at hSchema1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema1
              exact hSchema1.1.1.1.1.1.1.1.2
            have hsLt : s' < cert1.K := by omega
            obtain ⟨hPrevWF, hPrevDom⟩ := ih (by omega)
            have hW2Len : ∀ ew ∈ allW2.getD s' [], ew.2.length = cert1.kTables := by
              intro ew hew
              rw [hKT]
              exact (preweightStepEdges_sound (hPre2Step s' (hK ▸ hsLt))).1 ew hew
            obtain ⟨hNextWF, hNextCov⟩ := stepDPBucketed_upward_sound hPrevWF hW2Len
            refine ⟨hNextWF, fun q' x' hx' => ?_⟩
            obtain ⟨st, x, tr1, wv1, hIn1, hMem1, hAdv1, rfl⟩ := inDP_stepDPTable_elim hx'
            obtain ⟨hxLen, hRecSt, y, hIn2, hxy⟩ := hPrevDom st x hIn1
            have hReach1 : cert1.filter.earFm.contains s' = true →
                ∃ stR : DPState, ReachableEarCarry cert1.filter s' stR ∧ stR.earCarryG = tr1.earCarryG := by
              intro hfm
              exact ⟨st, hRecSt, advanceDPState_earCarry_eq hAdv1 hfm⟩
            obtain ⟨tr2, wv2, hMem2, hMeta, hwLe⟩ := hEdgeDom s' hsLt tr1 wv1 hMem1 hReach1
            have hAdv2 : advanceDPState cert2.filter s' st tr2 = some q' := by
              rw [← hFilt, ← advanceDPState_congr_meta hMeta]
              exact hAdv1
            obtain ⟨y', hy'In, hy'Le⟩ := hNextCov hIn2 hMem2 hAdv2
            have haddLe := vecAdd_mono_both hxy hwLe
            exact ⟨haddLe.1, advanceDPState_reachableEarCarry hRecSt hAdv1, y', hy'In,
              vecLe_trans haddLe hy'Le⟩
        have hK3 : 3 ≤ cert1.K := by
          unfold checkDPSchemaMode at hSchema1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema1
          exact hSchema1.1.1.1.1.1.1.1.2
        have hLastLt : cert1.K - 1 < cert1.K := by omega
        obtain ⟨hLastWF, hLastDom⟩ := hRunDom (cert1.K - 1) le_rfl
        rw [List.all_eq_true]
        intro sv hsv
        rcases sv with ⟨st, vs⟩
        rw [List.all_eq_true]
        intro ew hew
        rcases ew with ⟨tr1, wv1⟩
        by_cases hAcc1 : acceptFinalDPState cert1.filter s0 g0 p0 st tr1 = true
        · simp only [hAcc1, ↓reduceIte, List.all_eq_true]
          intro v hv
          obtain ⟨_, hRecSt, y, hyIn, hvy⟩ := hLastDom st v ⟨vs, hsv, hv⟩
          have hReachLast : cert1.filter.earFm.contains (cert1.K - 1) = true →
              ∃ stR : DPState, ReachableEarCarry cert1.filter (cert1.K - 1) stR ∧
                stR.earCarryG = tr1.earCarryG := by
            intro hfm
            refine ⟨st, hRecSt, ?_⟩
            unfold acceptFinalDPState at hAcc1
            have hF : cert1.filter.K = cert1.K := by
              unfold checkDPSchemaMode at hSchema1
              simp only [Bool.and_eq_true, beq_iff_eq] at hSchema1
              exact hSchema1.1.1.1.1.1.1.2
            simp only [hF, hfm, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAcc1
            exact hAcc1.1.1.1.1.1.1.1.2.symm
          obtain ⟨tr2, wv2, hMem2, hMeta, hwLe⟩ :=
            hEdgeDom (cert1.K - 1) hLastLt tr1 wv1 hew hReachLast
          have hAcc2 : acceptFinalDPState cert2.filter s0 g0 p0 st tr2 = true := by
            rw [← hFilt, ← acceptFinalDPState_congr_meta hMeta]
            exact hAcc1
          -- Extract `vecHasNeg (vecAdd y wv2) = true` from `hSingle2`
          rw [allArray_iff] at hSingle2
          set btLast := runDPIntermediateBucketed cert2 allW2 (cert2.K - 1)
            (insertDPBucketed emptyBucketDP st0 fixedVec)
          have hbLt : hashDPState st < btLast.size := by
            dsimp only [btLast]
            rw [← hK, hLastWF.hSize]
            exact hashDPState_lt st
          have hBktAll := hSingle2 (hashDPState st) hbLt
          have hyIn2 : InDP btLast[hashDPState st] st y := by
            have hget := array_getD_eq_getElem btLast hbLt []
            simpa [btLast, InBucketDP, hK, hget] using hyIn
          rcases hyIn2 with ⟨ws, hwsMem, hyMem⟩
          have hStAll := List.all_eq_true.mp hBktAll (st, ws) hwsMem
          have hEdAll := List.all_eq_true.mp hStAll (tr2, wv2) (by simpa [hK] using hMem2)
          simp only [hAcc2, ↓reduceIte, List.all_eq_true] at hEdAll
          have hNegY : vecHasNeg (vecAdd y wv2) = true := hEdAll y hyMem
          exact vecHasNeg_of_vecLe (vecAdd_mono_both hvy hwLe) hNegY
        · simp [Bool.eq_false_iff.mpr hAcc1]

/-- Exact soundness corollary: `checkFixedSkeletonDPBucketed cert = true` unconditionally
implies `FixedSkeletonDP.checkFixedSkeletonDP cert = true`. -/
theorem checkFixedSkeletonDPBucketed_sound {cert : FixedSkeletonDPCert}
    (h : checkFixedSkeletonDPBucketed cert = true) :
    checkFixedSkeletonDP cert = true := by
  have hCopy := h
  unfold checkFixedSkeletonDPBucketed at hCopy
  simp only [Bool.and_eq_true, checkMotherTableDiffsArr_eq, evalTableTermsVecArr_eq,
    preweightAllStepsArr_eq] at hCopy
  obtain ⟨⟨hSch, hM⟩, hBody⟩ := hCopy
  cases hFix : evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
      cert.fixedTerms.toList with
  | none => simp [hFix] at hBody
  | some _ =>
    cases hAll : preweightAllSteps cert with
    | none => simp [hFix, hAll] at hBody
    | some w =>
      refine checkFixedSkeletonDP_of_bucketed_dominated cert cert hSch hM
        rfl rfl rfl rfl rfl rfl rfl (fun _ _ hm _ => hm) ⟨w, hAll⟩ ?_ h
      intro _ _ tr1 wv1 hm1 hev1 _
      exact ⟨tr1, wv1, hm1, hev1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        vecLe_refl (evalTableTermsVec_length hev1)⟩

/-! ## Section 4: Exact `VoronoiK3` Online-K2 `k301` Decoder & Verifier Mirror -/

/-- Role-key matching canonical tuple sort order for cyclic DP:
`0="Ct", 1="D", 2="O", 3="S", 4="Se", 5="St"`. -/
structure V301 where
  tag : Nat
  a : List Int
  deriving DecidableEq, Inhabited

def cmpIntList : List Int → List Int → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpIntList xs ys
    | o => o

def V301.cmp (u v : V301) : Ordering :=
  match compare u.tag v.tag with
  | .eq => cmpIntList u.a v.a
  | o => o

instance : Ord V301 := ⟨V301.cmp⟩

def hashV301 (h : UInt64) (v : V301) : UInt64 :=
  v.a.foldl hashInt64Mix (hashInt64Mix h (Int.ofNat v.tag))

instance : K2Key V301 where
  hashK v := hashV301 14695981039346656037 v
  beqK a b := a == b

instance : LawfulK2Key V301 where
  beqK_iff a b := by simp [K2Key.beqK]

/-- Edge role-key matching canonical tuple sort order for cyclic DP. -/
structure E301 where
  tag : Nat
  wi : Int
  wj : Int
  ft0 : Nat
  ft1 : Nat
  vu : V301
  vv : V301
  deriving DecidableEq, Inhabited

def E301.cmp (x y : E301) : Ordering :=
  match compare x.tag y.tag with
  | .eq =>
    match x.tag with
    | 1 =>
      match compare x.wi y.wi, compare x.wj y.wj, compare x.ft0 y.ft0, V301.cmp x.vu y.vu with
      | .eq, .eq, .eq, .eq => V301.cmp x.vv y.vv
      | .eq, .eq, .eq, o => o
      | .eq, .eq, o, _ => o
      | .eq, o, _, _ => o
      | o, _, _, _ => o
    | 4 =>
      match compare x.ft0 y.ft0, compare x.ft1 y.ft1, V301.cmp x.vu y.vu with
      | .eq, .eq, .eq => V301.cmp x.vv y.vv
      | .eq, .eq, o => o
      | .eq, o, _ => o
      | o, _, _ => o
    | _ =>
      match compare x.ft0 y.ft0, V301.cmp x.vu y.vu with
      | .eq, .eq => V301.cmp x.vv y.vv
      | .eq, o => o
      | o, _ => o
  | o => o

instance : Ord E301 := ⟨E301.cmp⟩

instance : K2Key E301 where
  hashK e :=
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat e.tag)) e.wi) e.wj
    let h := hashInt64Mix (hashInt64Mix h (Int.ofNat e.ft0)) (Int.ofNat e.ft1)
    hashV301 (hashV301 h e.vu) e.vv
  beqK a b := a == b

instance : LawfulK2Key E301 where
  beqK_iff a b := by simp [K2Key.beqK]

def ftCodeOfExport (c : Nat) : Nat :=
  match c with
  | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 6 | 4 => 5 | 5 => 4 | _ => 0

def coarsenV301 (modeId ftS ftO : Nat) (v : V301) : V301 :=
  if ftS == 0 || ftO == 0 then v
  else if modeId == 0 || modeId == 3 then v
  else if (ftS == 2 || ftS == 3 || ftS == 6) && (ftO == 2 || ftO == 3 || ftO == 6) then
    if v.tag == 3 then
      match v.a with
      | g :: rest => ⟨3, min g 2 :: rest⟩
      | [] => v
    else if v.tag == 5 then
      match v.a with
      | g :: _ => ⟨5, [min g 2]⟩
      | [] => v
    else if v.tag == 0 then
      match v.a with
      | sd :: g :: _ => ⟨0, [sd, min g 2]⟩
      | _ => v
    else v
  else v

def d3EdgeTag (modeId psiMode ftS ftO : Nat) (vu vv : V301)
    (od : Int := 0) (isCut : Bool := false) (wi wj : Int := 0) : Option E301 × Int :=
  if ftO == 0 then
    if isCut then
      let (a, b) := if V301.cmp vu vv != .gt then (vu, vv) else (vv, vu)
      (some ⟨2, 0, 0, ftS, 0, a, b⟩, 1)
    else if psiMode == 3 && (wi != 0 || wj != 0) then
      (some ⟨1, wi, wj, ftS, 0, vu, vv⟩, 1)
    else if psiMode == 3 then
      (some ⟨3, 0, 0, ftS, 0, vu, vv⟩, 1)
    else
      let (a, b) := if V301.cmp vu vv != .gt then (vu, vv) else (vv, vu)
      (some ⟨0, 0, 0, ftS, 0, a, b⟩, 1)
  else
    let eu := coarsenV301 modeId ftS ftO vu
    let ev := coarsenV301 modeId ftS ftO vv
    let (ep0, ep1) := if V301.cmp eu ev != .gt then (eu, ev) else (ev, eu)
    if ftS != ftO then
      if ftS < ftO then (some ⟨4, 0, 0, ftS, ftO, ep0, ep1⟩, 1)
      else (some ⟨4, 0, 0, ftO, ftS, ep0, ep1⟩, -1)
    else if ftS == 2 && od != 0 then
      (some ⟨6, 0, 0, 2, 0, ep0, ep1⟩, od)
    else if eu == ev then
      (none, 0)
    else
      (some ⟨5, 0, 0, ftS, 0, ep0, ep1⟩, if V301.cmp eu ev == .lt then 1 else -1)

@[inline] def oWithCut301 (psiMode : Nat) (o : V301) (cv : Int) : V301 :=
  if psiMode == 3 then ⟨o.tag, o.a ++ [cv]⟩ else o

@[inline] def cutVOf301 (prox : Nat) : Int :=
  if prox == 1 || prox == 2 then 1 else 0

structure Skel301 where
  K : Nat
  Kp : Nat
  cSS : Nat
  d : Nat
  i2f : Array Nat
  isTip : Array Bool
  ears : Array (Nat × Nat)
  degD : Array Nat
  hShell : Array Nat
  portType : Array Nat
  shellAdjDeep : Array (Array Nat)
  dddEdgeNbrs : Array (Nat × Nat × Nat × Nat × Nat × Nat)
  sddEdgeNbrs : Array (Array (Nat × Nat × Nat × Nat × Nat))
  dssDeep : Array Nat
  dssLeftIsSdd : Array Bool
  dssRightIsSdd : Array Bool
  deriving Inhabited

structure K301FullMother where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  p1 : Array Int
  p2 : Array Int
  psi : Array Int
  deriving Inhabited

structure K301FullItem where
  skIdx : Nat
  mid : Nat
  dL : Int
  dp : List (Nat × Int)
  dlx : List (Nat × Int)
  dle : List (Nat × Int)
  dp1 : List (Nat × Int)
  dp2 : List (Nat × Int)
  dpsi : List (Nat × Int)
  deriving Inhabited

structure K301FullCert where
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  uNum : Int
  uDen : Int
  den : Int
  gmc : Nat
  gmt : Nat
  cSS : Nat
  c2Flag : Nat
  e1Flag : Nat
  psiMode : Nat
  modeId : Nat
  noOrd00 : Nat
  gBounds : List (Nat × Nat × Nat)
  skels : Array Skel301
  mothers : Array K301FullMother
  items : Array K301FullItem
  deriving Inhabited

def decodeSkel301 (data : Array Int) (pos : Nat) : Option (Skel301 × Nat) := do
  let (K, p) ← readNat data pos
  let (Kp, p) ← readNat data p
  let (cSS, p) ← readNat data p
  let (d, p) ← readNat data p
  let (i2f, p) ← readNatArray data p
  let (isTip, p) ← readArray readBool data p
  let (ears, p) ← readArray readNatPair data p
  let (degD, p) ← readNatArray data p
  let (hShell, p) ← readNatArray data p
  let (portType, p) ← readNatArray data p
  let (shellAdjDeep, p) ← readArray readNatArray data p
  let readDdd := fun (dt : Array Int) (q : Nat) => do
    let (d0, q) ← readNat dt q; let (d1, q) ← readNat dt q; let (d2, q) ← readNat dt q
    let (f12, q) ← readNat dt q; let (f20, q) ← readNat dt q; let (f01, q) ← readNat dt q
    some ((d0, d1, d2, ftCodeOfExport f12, ftCodeOfExport f20, ftCodeOfExport f01), q)
  let (dddEdgeNbrs, p) ← readArray readDdd data p
  let readSdd := fun (dt : Array Int) (q : Nat) => do
    let (du, q) ← readNat dt q; let (dv, q) ← readNat dt q
    let (fd, q) ← readNat dt q; let (fsv, q) ← readNat dt q; let (fsu, q) ← readNat dt q
    some ((du, dv, ftCodeOfExport fd, ftCodeOfExport fsv, ftCodeOfExport fsu), q)
  let (sddEdgeNbrs, p) ← readArray (readArray readSdd) data p
  let (dssDeep, p) ← readNatArray data p
  let (dssLeftIsSdd, p) ← readArray readBool data p
  let (dssRightIsSdd, p) ← readArray readBool data p
  some ({ K, Kp, cSS, d, i2f, isTip, ears, degD, hShell, portType, shellAdjDeep,
          dddEdgeNbrs, sddEdgeNbrs, dssDeep, dssLeftIsSdd, dssRightIsSdd }, p)

def decodeK301FullMother (data : Array Int) (pos : Nat) : Option (K301FullMother × Nat) := do
  let (L, p) ← readInt data pos
  let (pv, p) ← readIntArray data p
  let (lx, p) ← readIntArray data p
  let (le, p) ← readIntArray data p
  let (p1, p) ← readIntArray data p
  let (p2, p) ← readIntArray data p
  let (psi, p) ← readIntArray data p
  some ({ L, p := pv, lx, le, p1, p2, psi }, p)

def decodeK301FullItem (data : Array Int) (pos : Nat) : Option (K301FullItem × Nat) := do
  let (skIdx, p) ← readNat data pos
  let (mid, p) ← readNat data p
  let (dL, p) ← readInt data p
  let (dp, p) ← readList readNatIntPair data p
  let (dlx, p) ← readList readNatIntPair data p
  let (dle, p) ← readList readNatIntPair data p
  let (dp1, p) ← readList readNatIntPair data p
  let (dp2, p) ← readList readNatIntPair data p
  let (dpsi, p) ← readList readNatIntPair data p
  some ({ skIdx, mid, dL, dp, dlx, dle, dp1, dp2, dpsi }, p)

def decodeK301FullHdr (data : Array Int) :
    Option ((Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) × Nat) := do
  let (tag, p) ← readNat data 0
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (uNum, p) ← readInt data p
  let (uDen, p) ← readInt data p
  let (den, p) ← readInt data p
  let (gmc, p) ← readNat data p
  let (gmt, p) ← readNat data p
  let (cSS, p) ← readNat data p
  let (c2Flag, p) ← readNat data p
  let (e1Flag, p) ← readNat data p
  let (psiMode, p) ← readNat data p
  let (modeId, p) ← readNat data p
  let (noOrd00, p) ← readNat data p
  some ((tag, nTarget, B, K, d, uNum, uDen, den, gmc, gmt, cSS, c2Flag, e1Flag, psiMode, modeId, noOrd00), p)

def decodeK301FullCert (data : Array Int) : Option K301FullCert := do
  let ((tag, nTarget, B, K, d, uNum, uDen, den, gmc, gmt, cSS, c2Flag, e1Flag, psiMode, modeId, noOrd00), p) ← decodeK301FullHdr data
  if tag != 301 then none
  else
    let (gBounds, p) ← readList readNatTriple data p
    let (skels, p) ← readArray decodeSkel301 data p
    let (mothers, p) ← readArray decodeK301FullMother data p
    let (items, p) ← readArray decodeK301FullItem data p
    if p == data.size then
      some { nTarget, B, K, d, uNum, uDen, den, gmc, gmt, cSS, c2Flag, e1Flag,
             psiMode, modeId, noOrd00, gBounds, skels, mothers, items }
    else none

@[inline] def pump6_301 (phL phR : Nat) : Int :=
  if phL == 0 && phR == 0 then 0
  else if phL == 0 then 1
  else if phR == 0 then 2
  else if phL == 1 && phR == 2 then 3
  else if phL == 1 then 4
  else if phR == 2 then 5
  else 6

structure SkelMeta301 where
  K : Nat
  Kp : Nat
  ears : Array (Nat × Nat × Nat × Nat)
  earFu : List Nat
  earFm : List Nat
  earFv : List Nat
  dv : Array V301
  phFull : Array Nat
  pmpR : Array Int
  sDt : Array Int
  usePos : Bool
  usePortRef : Bool
  modeId : Nat
  ssoInnerFt : Array Nat
  dssOdR : Array Int
  dssOdL : Array Int
  dssAtFull : Array (Option Nat)
  pt : Array Nat
  deriving Inhabited

def mkSkelMeta301 (sk : Skel301) (modeId : Nat) : SkelMeta301 :=
  let K := sk.K
  let Kp := sk.Kp
  let ears := sk.ears.map fun (rep, fm) =>
    let fu := sk.i2f.getD rep 0
    let fv := sk.i2f.getD ((rep + 1) % Kp) 0
    (rep, fu, fm, fv)
  let earFu := ears.toList.map fun (_, fu, _, _) => fu
  let earFm := ears.toList.map fun (_, _, fm, _) => fm
  let earFv := ears.toList.map fun (_, _, _, fv) => fv
  let usePos := modeId == 3
  let usePortRef := modeId == 1
  let dv := Array.ofFn fun j : Fin sk.d =>
    if usePos then ⟨1, [Int.ofNat j.val]⟩
    else ⟨1, [Int.ofNat (max 4 (min (sk.degD.getD j.val 4) 9))]⟩
  let zpIn := Array.ofFn fun u : Fin Kp =>
    if sk.portType.getD (sk.i2f.getD u.val 0) 0 ≥ 1 then (1 : Int) else 0
  let isPFull : Array Bool := Array.ofFn fun i : Fin K =>
    decide (sk.portType.getD i.val 0 ≥ 1)
  let phFull := Array.ofFn fun i : Fin K =>
    if isPFull.getD i.val false || sk.isTip.getD i.val false then 0
    else
      let pl := isPFull.getD ((i.val + K - 1) % K) false
      let pr := isPFull.getD ((i.val + 1) % K) false
      if pl && pr then 3 else if pl then 1 else if pr then 2 else 4
  let pmpR := Array.ofFn fun i : Fin K =>
    pump6_301 (phFull.getD i.val 0) (phFull.getD ((i.val + 1) % K) 0)
  let sDt := Array.ofFn fun i : Fin K =>
    if !usePortRef || sk.isTip.getD i.val false then 0
    else
      let dn := (sk.shellAdjDeep.getD i.val #[]).toList.map (fun dj => sk.degD.getD dj 4)
      match dn with
      | [] => 0
      | d0 :: rest =>
        let mn := rest.foldl min d0
        let mx := rest.foldl max d0
        (if mn ≤ 5 then (1 : Int) else 0) + (if mx ≥ 7 then (2 : Int) else 0)
  let ssoInnerFt := Array.ofFn fun i : Fin K =>
    if earFu.contains i.val || earFm.contains i.val then 6 else 2
  let dssOdR := Array.ofFn fun u : Fin Kp =>
    if sk.dssRightIsSdd.getD u.val false then (0 : Int)
    else zpIn.getD u.val 0 - zpIn.getD ((u.val + 2) % Kp) 0
  let dssOdL := Array.ofFn fun u : Fin Kp =>
    if sk.dssLeftIsSdd.getD u.val false then (0 : Int)
    else zpIn.getD ((u.val + 1) % Kp) 0 - zpIn.getD ((u.val + Kp - 1) % Kp) 0
  let dssAtFull := (List.range Kp).foldl (fun (acc : Array (Option Nat)) u =>
    acc.set! (sk.i2f.getD u 0) (some u)) (Array.replicate K none)
  { K, Kp, ears, earFu, earFm, earFv, dv, phFull, pmpR, sDt, usePos, usePortRef,
    modeId, ssoInnerFt, dssOdR, dssOdL, dssAtFull, pt := sk.portType }

def SkelMeta301.sv (m : SkelMeta301) (i g : Nat) : V301 :=
  let g4 : Int := Int.ofNat (min g 4)
  if m.usePos then
    if m.earFm.contains i then ⟨5, [Int.ofNat i, g4]⟩ else ⟨3, [Int.ofNat i, g4]⟩
  else if m.earFm.contains i then ⟨5, [g4]⟩
  else
    let inU := m.earFu.contains i
    let inV := m.earFv.contains i
    let pc : Int := Int.ofNat (min (m.pt.getD i 0) 2)
    if inU || inV then
      let ke : Int := if inU && inV then 3 else if inU then 1 else 2
      if m.usePortRef then ⟨4, [ke, g4, pc, m.sDt.getD i 0]⟩ else ⟨4, [ke, g4, pc]⟩
    else if m.usePortRef then
      let p4 : Int := if m.phFull.getD i 0 == 4 then 1 else 0
      if pc == 0 then ⟨3, [g4, pc, p4, m.sDt.getD i 0]⟩ else ⟨3, [g4, pc, m.sDt.getD i 0]⟩
    else ⟨3, [g4, pc]⟩

def SkelMeta301.svCap (m : SkelMeta301) (side g diag : Nat) : V301 :=
  let g4 : Int := Int.ofNat (min g 4)
  if m.usePos then ⟨0, [Int.ofNat side, g4, Int.ofNat diag]⟩
  else ⟨0, [Int.ofNat side, g4]⟩

def SkelMeta301.oWide (m : SkelMeta301) (p3 n3 : Int) : V301 :=
  if m.modeId == 0 then ⟨2, [5]⟩ else ⟨2, [5, 2 * p3 + n3]⟩

def SkelMeta301.o4 (m : SkelMeta301) (i : Nat) (u v : Int)
    (isCap : Bool := false) (capPos : Int := 0) : V301 :=
  if m.usePos then
    if isCap then ⟨2, [4, -(if capPos != 0 then capPos else 1), u, v]⟩
    else ⟨2, [4, Int.ofNat i, u, v]⟩
  else if m.modeId == 0 then ⟨2, [4, 2 * u + v]⟩
  else ⟨2, [4, if isCap then 0 else m.pmpR.getD i 0, u, v]⟩

def SkelMeta301.o3 (m : SkelMeta301) (i : Nat) (p3 n3 : Int)
    (isCap : Bool := false) (capSide : Int := 0) : V301 :=
  if m.usePos then
    if isCap then ⟨2, [3, -(if capSide != 0 then capSide else 1), p3, n3]⟩
    else ⟨2, [3, Int.ofNat i, p3, n3]⟩
  else if m.modeId == 0 then ⟨2, [3, 2 * p3 + n3]⟩
  else
    let code : Int :=
      if p3 != 0 || n3 != 0 then
        if p3 != 0 && n3 != 0 then 4 else if n3 != 0 then 5 else 6
      else if isCap || m.phFull.getD i 0 == 0 then 0 else Int.ofNat (m.phFull.getD i 0)
    ⟨2, [3, code, if isCap then 0 else m.sDt.getD i 0]⟩

def d3States (modeId gMaxAll : Nat) : List (Nat × Nat) :=
  if modeId == 2 then
    [(1, 0), (1, 1)] ++ (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))
  else if modeId == 0 then
    [(0, 0), (1, 0), (1, 1), (1, 2)] ++ (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))
  else
    (List.range 4).map (fun c => (0, c)) ++
    (List.range 4).map (fun c => (1, c)) ++
    (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))

def d3NextStates (modeId gMaxAll : Nat) (sc : Nat × Nat) : List (Nat × Nat) :=
  let all := d3States modeId gMaxAll
  let (gi, ti) := sc
  if modeId == 2 then
    all.filter fun (gn, tn) => if gn == 1 then tn == (if gi == 1 then 0 else 1) else tn == 0
  else if modeId == 0 then
    [(0, 0), (1, if gi == 0 then 2 else if gi == 1 then 0 else 1)] ++
    (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))
  else
    if gi == 0 then
      let p3 := (ti >>> 1) &&& 1
      let n3 := ti &&& 1
      all.filter fun (gn, tn) =>
        (gn == 0 && tn == ti) || (gn == 1 && n3 == 0 && tn == 2 + p3) || (gn ≥ 2 && n3 == 1 && tn == 0)
    else
      let p3f := if gi ≥ 2 then 1 else 0
      all.filter fun (gn, tn) =>
        (gn == 0 && ((tn >>> 1) &&& 1) == p3f) || (gn == 1 && tn == p3f) || (gn ≥ 2 && tn == 0)

def psiMoves301 (psiMode : Nat) (used : Bool) (prox : Nat) : List (Bool × Int × Int × Bool × Nat) :=
  if psiMode == 0 then
    match used, prox with
    | false, 0 => [(false, 0, 0, false, 0), (true, 0, 0, true, 0)]
    | true, 0 => [(false, 0, 0, true, 0)]
    | _, _ => []
  else
    match used, prox with
    | false, 0 => [(false, 0, 0, false, 0), (false, 0, -1, false, 1)]
    | false, 1 => [(true, 1, 1, true, 2)]
    | false, 2 => [(false, -1, 0, false, 0)]
    | true, 0 => [(false, 0, 0, true, 0), (false, 0, -1, true, 1)]
    | true, 2 => [(false, -1, 0, true, 0)]
    | _, _ => []

def psiExp301 (psiMode : Nat) (ps0 : Bool × Nat) :
    Nat → List ((Bool × Nat) × List (Bool × Int × Int))
  | 0 => [(ps0, [])]
  | n + 1 =>
    (psiMoves301 psiMode ps0.1 ps0.2).flatMap fun (ic, wi, wj, u1, p1) =>
      (psiExp301 psiMode (u1, p1) n).map fun (psEnd, rest) =>
        (psEnd, (ic, wi, wj) :: rest)

def psiSeqTrans301 (nBef nAft e1Flag psiMode : Nat) :
    List ((Bool × Nat) × (Bool × Nat) × (Bool × Nat) × List (Bool × Int × Int) × List (Bool × Int × Int)) :=
  if e1Flag == 0 then
    [((false, 0), (false, 0), (false, 0),
      List.replicate nBef (false, 0, 0), List.replicate nAft (false, 0, 0))]
  else
    let pStates : List (Bool × Nat) :=
      if psiMode == 0 then [(false, 0), (true, 0)]
      else [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]
    pStates.flatMap fun psIn =>
      (psiExp301 psiMode psIn nBef).flatMap fun (psOr, mBef) =>
        (psiExp301 psiMode psOr nAft).map fun (psOut, mAft) =>
          (psIn, psOr, psOut, mBef, mAft)

def vertexCutFlags301 (psiMode : Nat) (psIn : Bool × Nat) (moves : List (Bool × Int × Int)) : List Int :=
  if psiMode != 3 then List.replicate (moves.length + 1) 0
  else
    let rec go (cur : Bool × Nat) : List (Bool × Int × Int) → List Int
      | [] => [cutVOf301 cur.2]
      | (ic, wi, wj) :: rest =>
        let nxt := (psiMoves301 psiMode cur.1 cur.2).find? (fun (ic2, wi2, wj2, _, _) =>
          ic2 == ic && wi2 == wi && wj2 == wj)
        match nxt with
        | some (_, _, _, u1, p1) => cutVOf301 cur.2 :: go (u1, p1) rest
        | none => [cutVOf301 cur.2]
    go psIn moves

def mergeOrdAux {α : Type} [Ord α] : Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => acc.reverse ++ xs ++ ys
  | _ + 1, [], ys, acc => acc.reverse ++ ys
  | _ + 1, xs, [], acc => acc.reverse ++ xs
  | f + 1, x :: xs, y :: ys, acc =>
    match compare x y with
    | .lt => mergeOrdAux f xs (y :: ys) (x :: acc)
    | .gt => mergeOrdAux f (x :: xs) ys (y :: acc)
    | .eq => mergeOrdAux f xs ys (x :: acc)

def sortDedupAux {α : Type} [Ord α] : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | f + 1, xs =>
    let half := xs.length / 2
    let l := sortDedupAux f (xs.take half)
    let r := sortDedupAux f (xs.drop half)
    mergeOrdAux (l.length + r.length + 1) l r []

def sortDedupOrd {α : Type} [Ord α] (xs : List α) : Array α :=
  (sortDedupAux (xs.length + 1) xs).toArray

def allowedG301 (gBounds : List (Nat × Nat × Nat)) (earFm : List Nat)
    (gLo gmc gmt i g : Nat) : Bool :=
  let gbOk := match gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, lo, hi) => lo ≤ g && g ≤ hi
    | none => true
  gbOk && (if earFm.contains i then 1 ≤ g && g ≤ gmt else gLo ≤ g && g ≤ gmc)

structure BndTable301 where
  den : Int
  L : Int
  modeId : Nat
  psiMode : Nat
  pMap : K2Map V301 Int
  lxMap : K2Map E301 Int
  leMap : K2Map E301 Int
  p1Map : K2Map V301 Int
  p2Map : K2Map V301 Int
  psiMap : K2Map V301 Int
  deriving Inhabited

def BndTable301.pv (tb : BndTable301) (v : V301) : Int :=
  (tb.pMap.find? v).getD 0

def BndTable301.eLxLe (tb : BndTable301) (ftS ftO : Nat) (vu vv : V301)
    (od : Int := 0) (isCut : Bool := false) (wi wj : Int := 0) : Int × Int :=
  match d3EdgeTag tb.modeId tb.psiMode ftS ftO vu vv od isCut wi wj with
  | (some ek, sb) => (sb * (tb.lxMap.find? ek).getD 0, sb * (tb.leMap.find? ek).getD 0)
  | (none, _) => (0, 0)

structure Collect301Acc where
  vs : K2Map V301 Unit
  es : K2Map E301 Unit
  os : K2Map V301 Unit
  deriving Inhabited

def Collect301Acc.addV (acc : Collect301Acc) (v : V301) : Collect301Acc :=
  match acc.vs.find? v with
  | some _ => acc
  | none => { acc with vs := acc.vs.insert v () }

def Collect301Acc.addO (acc : Collect301Acc) (o : V301) : Collect301Acc :=
  match acc.os.find? o with
  | some _ => acc
  | none => { acc with os := acc.os.insert o () }

def Collect301Acc.addE (acc : Collect301Acc) (modeId psiMode ftS ftO : Nat) (vu vv : V301)
    (od : Int) (isCut : Bool) (wi wj : Int) : Collect301Acc :=
  match d3EdgeTag modeId psiMode ftS ftO vu vv od isCut wi wj with
  | (some ek, _) =>
    match acc.es.find? ek with
    | some _ => acc
    | none => { acc with es := acc.es.insert ek () }
  | (none, _) => acc

structure TermBuilder301 where
  modeId : Nat
  psiMode : Nat
  e1Flag : Nat
  den : Int
  collectOnly : Bool
  tb : BndTable301
  coll : Collect301Acc
  fIdxMap : K2Map FaceKey Nat
  fList : Array FaceKey
  bIdxMap : K2Map BndKeyInt Nat
  bList : Array BndKeyInt
  deriving Inhabited

def TermBuilder301.regFace (st : TermBuilder301)
    (v0 v1 v2 : V301) (e0 e1 e2 : Int × Int) : Nat × Int × TermBuilder301 :=
  if st.collectOnly then (0, 0, st)
  else
    let p0 := st.tb.pv v0; let p1 := st.tb.pv v1; let p2 := st.tb.pv v2
    let c := min p0 (min p1 p2)
    let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
      sortFace3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
    let fk : FaceKey := ⟨st.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
    match st.fIdxMap.find? fk with
    | some idx => (idx, c, st)
    | none =>
      let idx := st.fList.size
      (idx, c, { st with fIdxMap := st.fIdxMap.insert fk idx, fList := st.fList.push fk })

def TermBuilder301.evalF (st : TermBuilder301)
    (v0 v1 v2 : V301)
    (ft0S ft0O : Nat) (e0u e0v : V301) (od0 : Int) (isCut0 : Bool) (w0i w0j : Int)
    (ft1S ft1O : Nat) (e1u e1v : V301) (od1 : Int)
    (ft2S ft2O : Nat) (e2u e2v : V301) (od2 : Int) :
    (Array Nat × Array Nat × Int) × TermBuilder301 :=
  if st.collectOnly then
    let c0 := st.coll.addV v0 |>.addV v1 |>.addV v2
    let c1 := c0.addE st.modeId st.psiMode ft0S ft0O e0u e0v od0 isCut0 w0i w0j
    let c2 := c1.addE st.modeId st.psiMode ft1S ft1O e1u e1v od1 false 0 0
    let c3 := c2.addE st.modeId st.psiMode ft2S ft2O e2u e2v od2 false 0 0
    ((#[], #[], 0), { st with coll := c3 })
  else
    let e0 := st.tb.eLxLe ft0S ft0O e0u e0v od0 isCut0 w0i w0j
    let e1 := st.tb.eLxLe ft1S ft1O e1u e1v od1
    let e2 := st.tb.eLxLe ft2S ft2O e2u e2v od2
    let (fi, ci, st') := st.regFace v0 v1 v2 e0 e1 e2
    ((#[fi], #[], ci), st')

def TermBuilder301.evalB (st : TermBuilder301) (oa ob : V301) (isCut : Bool) (wi wj : Int) :
    (Array Nat × Array Nat × Int) × TermBuilder301 :=
  if st.collectOnly then
    let c0 := st.coll.addV oa |>.addV ob |>.addO oa |>.addO ob
    let c1 := c0.addE st.modeId st.psiMode 4 0 oa ob 0 isCut wi wj
    ((#[], #[], 0), { st with coll := c1 })
  else
    let pi := st.tb.pv oa; let pj := st.tb.pv ob
    let (lx, le) := st.tb.eLxLe 4 0 oa ob 0 isCut wi wj
    let c := min pi pj
    let wpi : Int := if st.e1Flag != 0 then wi * (st.tb.psiMap.find? oa).getD 0 else 0
    let wpj : Int := if st.e1Flag != 0 then wj * (st.tb.psiMap.find? ob).getD 0 else 0
    let bk : BndKeyInt :=
      ⟨st.den, st.tb.L + c, pi - c, pj - c, lx, le,
       (st.tb.p1Map.find? oa).getD 0, (st.tb.p1Map.find? ob).getD 0,
       (st.tb.p2Map.find? oa).getD 0, (st.tb.p2Map.find? ob).getD 0,
       wpi, wpj, isCut⟩
    match st.bIdxMap.find? bk with
    | some idx => ((#[], #[idx], -c), st)
    | none =>
      let idx := st.bList.size
      ((#[], #[idx], -c), { st with bIdxMap := st.bIdxMap.insert bk idx, bList := st.bList.push bk })

@[inline] def mergeTerm (a b : Array Nat × Array Nat × Int) : Array Nat × Array Nat × Int :=
  (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 + b.2.2)

def evalLinkStep301 (meta_ : SkelMeta301) (tb : TermBuilder301) (e1Flag psiMode gMode : Nat)
    (iPrev iCur iNxt : Nat) (vsi vsn : V301) (sc sn : Nat × Nat) (ftIn : Nat)
    (isCapPrev isCapCur isCapNxt : Bool) (capOLPos capORPos capSideCur capSideNxt : Int)
    (hasPrev hasCur hasNxt : Bool) :
    List ((Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int)) × TermBuilder301 :=
  let (gi, ti) := sc
  let (gn, tn) := sn
  let rIsCap := (isCapCur || isCapNxt) && !(isCapCur && !isCapNxt && gn == 1)
  let oRB :=
    if gi == 0 then meta_.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
    else if gn == 0 then meta_.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
    else meta_.o4 (if hasCur then iCur else 0) (if gi ≥ 2 then 1 else 0) (if gn ≥ 2 then 1 else 0) rIsCap capORPos
  let befDesc : List (V301 × V301 × V301 × Nat × Nat) :=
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
  let aftDesc : List (V301 × V301 × V301 × Nat × Nat) :=
    if gn ≥ 2 then
      let o3f := meta_.o3 (if hasNxt then iNxt else 0) 0 (if gn ≥ 3 then 1 else 0) isCapNxt capSideNxt
      [(vsn, oRB, o3f, 4, 5)]
    else []
  let seqs := psiSeqTrans301 befDesc.length aftDesc.length e1Flag psiMode
  seqs.foldl (fun (acc, st) (psIn, psOr, psOut, mBef, mAft) =>
    let cvBef := vertexCutFlags301 psiMode psIn mBef
    let cvAft := vertexCutFlags301 psiMode psOr mAft
    let oR := oWithCut301 psiMode oRB (cutVOf301 psOr.2)
    let (tf0, st1) := st.evalF vsi oR vsn
      5 (if gn ≥ 1 then 4 else 5) oR vsn 0 false 0 0
      5 ftIn vsn vsi 0
      5 (if gi ≥ 1 then 4 else 5) vsi oR 0
    let (tBef, st2) := (List.zip befDesc mBef).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
      let oak := oWithCut301 psiMode oaB (cvBef.getD idx 0)
      let obk := oWithCut301 psiMode obB (cvBef.getD (idx + 1) 0)
      let (tb1, s1) := s.evalB oak obk ic wi wj
      let (tf1, s2) := s1.evalF vsk oak obk
        4 0 oak obk 0 ic wi wj
        4 ftr obk vsk 0
        4 ftl vsk oak 0
      (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tf0, st1)
    let (tAft, st3) := (List.zip aftDesc mAft).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
      let oak := oWithCut301 psiMode oaB (cvAft.getD idx 0)
      let obk := oWithCut301 psiMode obB (cvAft.getD (idx + 1) 0)
      let (tb1, s1) := s.evalB oak obk ic wi wj
      let (tf1, s2) := s1.evalF vsk oak obk
        4 0 oak obk 0 ic wi wj
        4 ftr obk vsk 0
        4 ftl vsk oak 0
      (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tBef, st2)
    ((psIn, psOut, tAft) :: acc, st3)) ([], tb)

def collectSkelUniv301 (cert : K301FullCert) (sk : Skel301) (st0 : TermBuilder301) : TermBuilder301 :=
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let gMaxAll := max cert.gmc cert.gmt
  let states := d3States cert.modeId gMaxAll
  let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let st1 := (List.range sk.d).foldl (fun s dj =>
    let c := s.coll.addV (meta_.dv.getD dj default)
    { s with coll := c }) st0
  let st2 := sk.dddEdgeNbrs.foldl (fun s (d0, d1, d2, f12, f20, f01) =>
    let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
    (s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0).2) st1
  let st3 := (List.range K).foldl (fun s i =>
    let iprev := (i + K - 1) % K; let inext := (i + 1) % K
    let isEar := meta_.earFu.contains i || meta_.earFm.contains i
    states.foldl (fun sA sc =>
      if !allow i sc.1 then sA
      else
        let vsi := meta_.sv i sc.1
        let sB := { sA with coll := sA.coll.addV vsi }
        let sC := (sk.sddEdgeNbrs.getD i #[]).foldl (fun sX (du, dvi, fd, fsv, fsu) =>
          let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
          (sX.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0).2) sB
        (d3NextStates cert.modeId gMaxAll sc).foldl (fun sD sn =>
          if !allow inext sn.1 then sD
          else
            let vsn := meta_.sv inext sn.1
            let sE :=
              if isEar then sD
              else match meta_.dssAtFull.getD i none with
                | none => sD
                | some u =>
                  let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                  let rs := sk.dssRightIsSdd.getD u false
                  let ls := sk.dssLeftIsSdd.getD u false
                  (sD.evalF vsi vsn dvj
                    2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                    2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                    2 5 vsi vsn 0).2
            (evalLinkStep301 meta_ sE cert.e1Flag cert.psiMode cert.modeId iprev i inext vsi vsn sc sn
              (meta_.ssoInnerFt.getD i 2) false false false 0 0 0 0 true true true).2) sC) s) st2
  let st4 := meta_.ears.foldl (fun s (rep, fu, fm, fv) =>
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    (List.range (cert.gmc + 1)).foldl (fun s1 gf =>
      if gf < gLo || !allow fu gf then s1
      else
        let vsu := meta_.sv fu gf
        (List.range cert.gmt).foldl (fun s2 gm0 =>
          let gm := gm0 + 1
          if !allow fm gm then s2
          else
            let vsm := meta_.sv fm gm
            (List.range (cert.gmc + 1)).foldl (fun s3 gv =>
              if gv < gLo || !allow fv gv then s3
              else
                let vsv := meta_.sv fv gv
                let s4 := (s3.evalF vsu vsv dvj
                  2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
                  2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
                  2 6 vsu vsv 0).2
                (s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0).2) s2) s1) s) st3
  if cert.c2Flag == 0 then st4
  else
    (List.range K).foldl (fun s i =>
      let iprev := (i + K - 1) % K; let inext := (i + 1) % K
      let dvj := meta_.dv.getD (sk.dssDeep.getD i 0) default
      let rs := sk.dssRightIsSdd.getD i false
      let ls := sk.dssLeftIsSdd.getD i false
      states.foldl (fun sA sc =>
        if !allow i sc.1 then sA
        else
          let vsi := meta_.sv i sc.1
          [0, 1].foldl (fun sB diag =>
            (d3NextStates cert.modeId gMaxAll sc).foldl (fun sC sA_ =>
              let gA := sA_.1
              if gA < gLo || cert.gmt < gA then sC
              else
                let vA := meta_.svCap 1 gA diag
                let sC1 := (evalLinkStep301 meta_ sC 0 0 cert.modeId iprev i 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false).2
                (d3NextStates cert.modeId gMaxAll sA_).foldl (fun sD sB_ =>
                  let gB := sB_.1
                  if gB < gLo || cert.gmt < gB then sD
                  else
                    let vB := meta_.svCap 2 gB diag
                    let sD1 := (evalLinkStep301 meta_ sD 0 0 cert.modeId i 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false).2
                    let sD2 := { sD1 with coll := sD1.coll.addV vA |>.addV vB }
                    (d3NextStates cert.modeId gMaxAll sB_).foldl (fun sE sn =>
                      if !allow inext sn.1 then sE
                      else
                        let vsn := meta_.sv inext sn.1
                        let sE1 := (evalLinkStep301 meta_ sE 0 0 cert.modeId 0 i inext vB vsn sB_ sn 6 true true false 2 3 2 0 false true true).2
                        let sE2 := (sE1.evalF vsi vsn dvj
                          2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD i 0) false 0 0
                          2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD i 0)
                          2 6 vsi vsn 0).2
                        if diag == 0 then
                          let sE3 := (sE2.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0).2
                          (sE3.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0).2
                        else
                          let sE3 := (sE2.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0).2
                          (sE3.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0).2) sD2) sC1) sB) sA) s) st4

def collectKeys301 {α : Type} (m : K2Map α Unit) : List α :=
  m.buckets.foldl (fun acc ent =>
    match ent with
    | some (k, _) => k :: acc
    | none => acc) []

abbrev RawEdge301 :=
  Nat × Nat × Nat × Nat × Bool × Nat × Bool × Nat × Bool × Bool × Nat × Nat × (Array Nat × Array Nat × Int)

@[inline] def rawEdgeToDPTransEdge (e : RawEdge301) : DPTransEdge :=
  let (sl, dl, gc, gn, su, sp, du, dp, ic, icp, cba, ecg, tm) := e
  { srcLocal := sl, dstLocal := dl, gCur := gc, gNext := gn,
    srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
    isCutStep := ic, isCapStep := icp, capBAdd := cba, earCarryG := ecg,
    tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }

def capSnStep (cert : K301FullCert) (meta_ : SkelMeta301) (allow : Nat → Nat → Bool)
    (scIdx : Nat × Nat → Nat) (pCur pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (vsi dvj : V301) (rs ls : Bool) (diag : Nat) (sA_ sB_ : Nat × Nat) (vA vB : V301)
    (l1Tm l2Tm : Array Nat × Array Nat × Int) (vAbPay : Int) :
    List RawEdge301 × TermBuilder301 → Nat × Nat → List RawEdge301 × TermBuilder301 :=
  fun (ec3, s5) sn =>
    if !allow pNxt sn.1 then (ec3, s5)
    else
      let vsn := meta_.sv pNxt sn.1
      let (l3s, s6) := evalLinkStep301 meta_ s5 0 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6 true true false 2 3 2 0 false true true
      let l3Tm := match l3s.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
      let (dssC, s7) := s6.evalF vsi vsn dvj
        2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD pCur 0) false 0 0
        2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD pCur 0)
        2 6 vsi vsn 0
      let (s12, s8) :=
        if diag == 0 then
          let (t1, sa) := s7.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0
          let (t2, sb) := sa.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0
          (mergeTerm t1 t2, sb)
        else
          let (t1, sa) := s7.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0
          let (t2, sb) := sa.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0
          (mergeTerm t1 t2, sb)
      let tot := mergeTerm (mergeTerm (mergeTerm baseSdd dssC) s12)
                   (mergeTerm (mergeTerm l1Tm l2Tm) (mergeTerm l3Tm (#[], #[], vAbPay)))
      ((scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) :: ec3, s8)

def capSBStep (cert : K301FullCert) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pCur pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (vsi dvj : V301) (rs ls : Bool) (diag : Nat) (sA_ : Nat × Nat) (vA : V301)
    (l1Tm : Array Nat × Array Nat × Int) :
    List RawEdge301 × TermBuilder301 → Nat × Nat → List RawEdge301 × TermBuilder301 :=
  fun (ec2, s3) sB_ =>
    let gB := sB_.1
    if gB < gLo || cert.gmt < gB then (ec2, s3)
    else
      let vB := meta_.svCap 2 gB diag
      let (l2s, s4) := evalLinkStep301 meta_ s3 0 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false
      let l2Tm := match l2s.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
      let vAbPay : Int := -2 * tb.pv vA - 2 * tb.pv vB
      (d3NextStates cert.modeId gMaxAll sB_).foldl
        (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay)
        (ec2, s4)

def capSAStep (cert : K301FullCert) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pCur pPrev pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (vsi dvj : V301) (rs ls : Bool) (diag : Nat) :
    List RawEdge301 × TermBuilder301 → Nat × Nat → List RawEdge301 × TermBuilder301 :=
  fun (ec1, s1) sA_ =>
    let gA := sA_.1
    if gA < gLo || cert.gmt < gA then (ec1, s1)
    else
      let vA := meta_.svCap 1 gA diag
      let (l1s, s2) := evalLinkStep301 meta_ s1 0 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false
      let l1Tm := match l1s.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
      (d3NextStates cert.modeId gMaxAll sA_).foldl
        (capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm)
        (ec1, s2)

def buildCapEdges301 (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo : Nat) (gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pCur pPrev pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (esIn : List RawEdge301) (sIn : TermBuilder301) : List RawEdge301 × TermBuilder301 :=
  let vsi := meta_.sv pCur sc.1
  let dvj := meta_.dv.getD (sk.dssDeep.getD pCur 0) default
  let rs := sk.dssRightIsSdd.getD pCur false
  let ls := sk.dssLeftIsSdd.getD pCur false
  [0, 1].foldl (fun (ec, sC) diag =>
    (d3NextStates cert.modeId gMaxAll sc).foldl
      (capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd vsi dvj rs ls diag)
      (ec, sC)) (esIn, sIn)

def dddStep301 (meta_ : SkelMeta301) :
    (Array Nat × Array Nat × Int) × TermBuilder301 →
    Nat × Nat × Nat × Nat × Nat × Nat →
    (Array Nat × Array Nat × Int) × TermBuilder301 :=
  fun (tm, s) (d0, d1, d2, f12, f20, f01) =>
    let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
    let (tf, s') := s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0
    (mergeTerm tm tf, s')

def sddFaceStep301 (meta_ : SkelMeta301) (vsi : V301) :
    (Array Nat × Array Nat × Int) × TermBuilder301 →
    Nat × Nat × Nat × Nat × Nat →
    (Array Nat × Array Nat × Int) × TermBuilder301 :=
  fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
    let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
    let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0
    (mergeTerm t0 tf, sr')

def nodeSddInnerStep (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo : Nat) (allow : Nat → Nat → Bool) (i : Nat) :
    Array (Option (Array Nat × Array Nat × Int)) × TermBuilder301 → Nat →
    Array (Option (Array Nat × Array Nat × Int)) × TermBuilder301 :=
  fun (rw, sx) g =>
    if g < gLo || !allow i g then (rw.push none, sx)
    else
      let vsi := meta_.sv i g
      let (tm, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (sddFaceStep301 meta_ vsi) ((#[], #[], -2 * tb.pv vsi), sx)
      (rw.push (some tm), sy)

def nodeSddOuterStep (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) :
    Array (Array (Option (Array Nat × Array Nat × Int))) × TermBuilder301 → Nat →
    Array (Array (Option (Array Nat × Array Nat × Int))) × TermBuilder301 :=
  fun (arr, s) i =>
    let (row, s') := (List.range (gMaxAll + 1)).foldl (nodeSddInnerStep sk meta_ tb gLo allow i) (#[], s)
    (arr.push row, s')

def earGvStep (meta_ : SkelMeta301) (gLo : Nat) (allow : Nat → Nat → Bool)
    (rep fv : Nat) (dvj : V301) (rs ls : Bool) (gf gm : Nat) (vsu vsm : V301) :
    List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × TermBuilder301 → Nat →
    List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × TermBuilder301 :=
  fun (e3, s3) gv =>
    if gv < gLo || !allow fv gv then (e3, s3)
    else
      let vsv := meta_.sv fv gv
      let (t1, s4) := s3.evalF vsu vsv dvj
        2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
        2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
        2 6 vsu vsv 0
      let (t2, s5) := s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
      ((gf, gm, gv, mergeTerm t1 t2) :: e3, s5)

def earGmStep (cert : K301FullCert) (meta_ : SkelMeta301) (gLo : Nat)
    (allow : Nat → Nat → Bool) (rep fm fv : Nat) (dvj : V301) (rs ls : Bool) (gf : Nat) (vsu : V301) :
    List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × TermBuilder301 → Nat →
    List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × TermBuilder301 :=
  fun (e2, s2) gm0 =>
    let gm := gm0 + 1
    if !allow fm gm then (e2, s2)
    else
      let vsm := meta_.sv fm gm
      (List.range (cert.gmc + 1)).foldl (earGvStep meta_ gLo allow rep fv dvj rs ls gf gm vsu vsm) (e2, s2)

def earGfStep (cert : K301FullCert) (meta_ : SkelMeta301) (gLo : Nat)
    (allow : Nat → Nat → Bool) (rep fu fm fv : Nat) (dvj : V301) (rs ls : Bool) :
    List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × TermBuilder301 → Nat →
    List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × TermBuilder301 :=
  fun (e1, s1) gf =>
    if gf < gLo || !allow fu gf then (e1, s1)
    else
      let vsu := meta_.sv fu gf
      (List.range cert.gmt).foldl (earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf vsu) (e1, s1)

def earOuterStep (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (gLo : Nat) (allow : Nat → Nat → Bool) :
    Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) × TermBuilder301 →
    Nat × Nat × Nat × Nat →
    Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) × TermBuilder301 :=
  fun (tbl, s) (rep, fu, fm, fv) =>
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    let (entries, s') := (List.range (cert.gmc + 1)).foldl
      (earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls) ([], s)
    (tbl.set! fm entries, s')

def rawLinksEmit (scIdx : Nat × Nat → Nat) (sc sn : Nat × Nat)
    (baseV : Array Nat × Array Nat × Int) (isFm : Bool)
    (earList : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) :
    List RawEdge301 → (Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int) → List RawEdge301 :=
  fun acc (psIn, psOut, lv) =>
    let tm0 := mergeTerm baseV lv
    let isCut := !psIn.1 && psOut.1
    if isFm then
      earList.foldl (fun a2 (gf, gm, gv, ect) =>
        if gm == sc.1 && gv == sn.1 then
          (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, gf, mergeTerm tm0 ect) :: a2
        else a2) acc
    else
      (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, 0, tm0) :: acc

def rawSnStep (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (earCoreByFm : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))))
    (pCur pPrev pNxt : Nat) (isEarStep isFm : Bool) (sc : Nat × Nat)
    (vsi : V301) (baseSdd : Array Nat × Array Nat × Int) :
    List RawEdge301 × TermBuilder301 → Nat × Nat → List RawEdge301 × TermBuilder301 :=
  fun (e1, s1) sn =>
    if !allow pNxt sn.1 then (e1, s1)
    else
      let vsn := meta_.sv pNxt sn.1
      let (baseV, s2) :=
        if isEarStep then (baseSdd, s1)
        else match meta_.dssAtFull.getD pCur none with
          | none => (baseSdd, s1)
          | some u =>
            let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
            let rs := sk.dssRightIsSdd.getD u false
            let ls := sk.dssLeftIsSdd.getD u false
            let (tf, s2') := s1.evalF vsi vsn dvj
              2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
              2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
              2 5 vsi vsn 0
            (mergeTerm baseSdd tf, s2')
      let (links, s3) := evalLinkStep301 meta_ s2 cert.e1Flag cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
        (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true
      let e2 := links.foldl (rawLinksEmit scIdx sc sn baseV isFm (earCoreByFm.getD pCur [])) e1
      (e2, s3)

def rawScStep (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (nodeSdd : Array (Array (Option (Array Nat × Array Nat × Int))))
    (earCoreByFm : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))))
    (pCur pPrev pNxt : Nat) (isEarStep isFm : Bool) :
    List RawEdge301 × TermBuilder301 → Nat × Nat → List RawEdge301 × TermBuilder301 :=
  fun (es, sA) sc =>
    if !allow pCur sc.1 then (es, sA)
    else
      let vsi := meta_.sv pCur sc.1
      let baseSdd := ((nodeSdd.getD pCur #[]).getD sc.1 none).getD (#[], #[], 0)
      let (es1, sB) := (d3NextStates cert.modeId gMaxAll sc).foldl
        (rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd) (es, sA)
      if cert.c2Flag == 0 then (es1, sB)
      else buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd es1 sB

def rawStepT (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (ring : Array Nat)
    (nodeSdd : Array (Array (Option (Array Nat × Array Nat × Int))))
    (earCoreByFm : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)))) :
    Array (Array RawEdge301) × TermBuilder301 → Nat → Array (Array RawEdge301) × TermBuilder301 :=
  fun (stepsArr, s) t =>
    let K := sk.K
    let pCur := ring.getD t 0
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let isEarStep := meta_.earFu.contains pCur || meta_.earFm.contains pCur
    let isFm := meta_.earFm.contains pCur
    let (edgesT, s') := (d3States cert.modeId gMaxAll).foldl
      (rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm)
      ([], s)
    (stepsArr.push edgesT.toArray, s')

/-- Pure graph-building phase of `buildAndCheckItem301`, producing `(fixedTerm, rawSteps, st4)`. -/
def buildItem301RawGraph (cert : K301FullCert) (sk : Skel301) (tb : BndTable301) :
    (Array Nat × Array Nat × Int) × Array (Array RawEdge301) × TermBuilder301 :=
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let gMaxAll := max cert.gmc cert.gmt
  let states := d3States cert.modeId gMaxAll
  let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  let st0 : TermBuilder301 :=
    { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
      collectOnly := false, tb, coll := ⟨K2Map.empty 16, K2Map.empty 16, K2Map.empty 16⟩,
      fIdxMap := K2Map.empty 1024, fList := #[], bIdxMap := K2Map.empty 512, bList := #[] }
  let fixedPi0 : Int := -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0
  let (fixedTerm, st1) := sk.dddEdgeNbrs.foldl (dddStep301 meta_) ((#[], #[], fixedPi0), st0)
  let (nodeSdd, st2) := (List.range K).foldl (nodeSddOuterStep sk meta_ tb gLo gMaxAll allow) (#[], st1)
  let scIdx (sc : Nat × Nat) : Nat :=
    match states.findIdx? (· == sc) with | some k => k | none => 0
  let (earCoreByFm, st3) := meta_.ears.foldl (earOuterStep cert sk meta_ gLo allow) (Array.replicate K [], st2)
  let (rawSteps, st4) := (List.range K).foldl
    (rawStepT cert sk meta_ tb gLo gMaxAll allow scIdx ring nodeSdd earCoreByFm) (#[], st3)
  (fixedTerm, rawSteps, st4)

/-- Max-weight per-transition-key deduplication helper matching `buildAndCheckItem301`. -/
def dedupStepEdges301 (den : Int) (faceBounds bndBounds : Array Int)
    (arr : Array RawEdge301) : Array DPTransEdge :=
  let evalW (tm : Array Nat × Array Nat × Int) : Int :=
    let fs := (sumBoundIdxsArr faceBounds tm.1).getD 0
    let bs := (sumBoundIdxsArr bndBounds tm.2.1).getD 0
    fs + bs + (if tm.2.2 == 0 then 0 else upperPiRat tm.2.2 den)
  let bestMap := arr.foldl (fun (mp : K2Map (Array Int) (Int × DPTransEdge)) e =>
    let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, tm) := e
    let key : Array Int := #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
                             if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0,
                             Int.ofNat cba, Int.ofNat ecg]
    let w := evalW tm
    match mp.find? key with
    | some (oldW, _) => if w > oldW then mp.insert key (w, rawEdgeToDPTransEdge e) else mp
    | none => mp.insert key (w, rawEdgeToDPTransEdge e)) (K2Map.empty (max 64 arr.size))
  bestMap.buckets.foldl (fun acc ent =>
    match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]

/-- Construct the materialized `FixedSkeletonDPCert` built inside `buildAndCheckItem301`. -/
def mkItem301DPCert (cert : K301FullCert) (sk : Skel301)
    (mother : K301FullMother) (item : K301FullItem)
    (fixedTerm : Array Nat × Array Nat × Int) (rawSteps : Array (Array RawEdge301))
    (faceBounds bndBounds : Array Int) : FixedSkeletonDPCert :=
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let gMaxAll := max cert.gmc cert.gmt
  let states := d3States cert.modeId gMaxAll
  let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  let stateArr := states.toArray
  let stepEdges := rawSteps.map (dedupStepEdges301 cert.den faceBounds bndBounds)
  let B0 := cert.B - (if cert.e1Flag != 0 then 1 else 0)
  let startStates := (List.range stateArr.size).foldl (fun acc idx =>
    let sc := stateArr.getD idx (0, 0)
    if gLo ≤ sc.1 && sc.1 ≤ cert.gmc && sc.1 ≤ B0 && allow ring[0]! sc.1 then
      acc.push (idx, sc.1)
    else acc) #[]
  let posLo := Array.ofFn fun t : Fin K =>
    let i := ring.getD t.val 0
    match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, lo, _) => lo
    | none => if meta_.earFm.contains i then max 1 gLo else gLo
  let posHi := Array.ofFn fun t : Fin K =>
    let i := ring.getD t.val 0
    match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, _, hi) => hi
    | none => if meta_.earFm.contains i then cert.gmt else cert.gmc
  let isOrd := Array.ofFn fun t : Fin K => sk.hShell.getD (ring.getD t.val 0) 0 == 3
  let rotEarFu := (List.range K).filter fun t => meta_.earFu.contains (ring.getD t 0)
  let rotEarFm := (List.range K).filter fun t => meta_.earFm.contains (ring.getD t 0)
  let rotGBounds := cert.gBounds.filterMap fun (idx, lo, hi) =>
    (List.range K).find? (fun t => ring.getD t 0 == idx) |>.map fun t => (t, lo, hi)
  let s301Mode : Schema301Mode := if cert.modeId == 3 then .pos else .oPort
  let psiM : PsiMode := if cert.psiMode == 0 then .off else .cutEp
  { schemaMode := .schema301 s301Mode cert.cSS (cert.c2Flag != 0) (cert.e1Flag != 0) psiM (cert.noOrd00 != 0) rotGBounds
    nTarget := cert.nTarget, BFull := cert.B, K, d := cert.d, den := cert.den, kTables := 1
    filter := {
      K, B0, gLo, gHi := cert.gmc, gMaxTip := cert.gmt,
      c2Flag := cert.c2Flag != 0, e1Flag := cert.e1Flag != 0, psiMode := psiM,
      posLo, posHi, isOrd, earFu := rotEarFu, earFm := rotEarFm,
      reqHasZero := none, reqDegS5 := none, reqNonportZ := none, reqMaxG2 := none,
      reqNoOrd00 := if cert.noOrd00 != 0 then some true else none,
      reqNoOrd000 := none, exclWords := []
    }
    startStates
    motherTables := #[⟨mother.L, mother.p, mother.lx, mother.le, mother.p1, mother.p2, mother.psi⟩]
    tableDiffs := #[(0, ⟨item.dL, item.dp, item.dlx, item.dle, item.dp1, item.dp2, item.dpsi⟩)]
    faceBounds, bndBounds
    fixedTerms := #[⟨fixedTerm.1, fixedTerm.2.1, fixedTerm.2.2⟩]
    stepEdges }

/-- Build and check one online-K2 cyclic DP item (exact mirror of `VoronoiK3.buildAndCheckItem301`). -/
def buildAndCheckItem301 (oracle : OnlineK2Oracle) (cert : K301FullCert) (sk : Skel301)
    (tb : BndTable301) (mother : K301FullMother) (item : K301FullItem)
    (memo : K2Memo) (tolOrd tolCut : Int) : Option (Bool × K2Memo) := do
  let (fixedTerm, rawSteps, st4) := buildItem301RawGraph cert sk tb
  let (faceBounds, memo1) ← st4.fList.foldlM (fun (arr, m) fk => do
    let (v, m') ← m.getOrEvalFace oracle fk tolOrd
    some (arr.push v, m')) (#[], memo)
  let (bndBounds, memo2) ← st4.bList.foldlM (fun (arr, m) bk => do
    let (v, m') ← m.getOrEvalBndInt oracle cert.uNum cert.uDen bk tolOrd tolCut
    some (arr.push v, m')) (#[], memo1)
  let dpCert := mkItem301DPCert cert sk mother item fixedTerm rawSteps faceBounds bndBounds
  let ok := checkFixedSkeletonDPBucketed dpCert
  some (ok, memo2)

/-- First pass of `checkK301FullWithMemo`: validate skeleton/mother indices, check skeleton
index uniqueness, and group skeleton indices by mother id. -/
def checkK301FullLoop1 (cert : K301FullCert) : Option (Array Bool × Array (List Nat)) := do
  let mut seenSk := Array.replicate cert.skels.size false
  let mut byMother := Array.replicate cert.mothers.size ([] : List Nat)
  for it in cert.items do
    if it.skIdx ≥ cert.skels.size || seenSk.getD it.skIdx true || it.mid ≥ cert.mothers.size then
      none
    seenSk := seenSk.set! it.skIdx true
    byMother := byMother.set! it.mid (it.skIdx :: byMother.getD it.mid [])
  some (seenSk, byMother)

/-- Second pass of `checkK301FullWithMemo`: collect canonical sorted `(V_u, E_u, O_u)` per mother
and check mother table slot dimensions. -/
def checkK301FullLoop2 (cert : K301FullCert) (byMother : Array (List Nat)) :
    Option (Array (Array V301 × Array E301 × Array V301)) := do
  let mut motherUniv : Array (Array V301 × Array E301 × Array V301) := #[]
  for mid in [0:cert.mothers.size] do
    let skIdxs := byMother.getD mid []
    let initSt : TermBuilder301 :=
      { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
        collectOnly := true,
        tb := ⟨cert.den, 0, cert.modeId, cert.psiMode, K2Map.empty 16, K2Map.empty 16, K2Map.empty 16,
               K2Map.empty 16, K2Map.empty 16, K2Map.empty 16⟩,
        coll := ⟨K2Map.empty 256, K2Map.empty 512, K2Map.empty 256⟩,
        fIdxMap := K2Map.empty 16, fList := #[], bIdxMap := K2Map.empty 16, bList := #[] }
    let finSt := skIdxs.foldl (fun s ski => collectSkelUniv301 cert (cert.skels.getD ski default) s) initSt
    let Vu := sortDedupOrd (collectKeys301 finSt.coll.vs)
    let Eu := sortDedupOrd (collectKeys301 finSt.coll.es)
    let Ou := sortDedupOrd (collectKeys301 finSt.coll.os)
    let mt := cert.mothers.getD mid default
    let expPsi := if cert.psiMode == 0 then 0 else Ou.size
    if mt.p.size != Vu.size || mt.lx.size != Eu.size || mt.le.size != Eu.size ||
       mt.p1.size != Ou.size || mt.p2.size != Ou.size || mt.psi.size != expPsi then
      none
    motherUniv := motherUniv.push (Vu, Eu, Ou)
  some motherUniv

/-- Third pass of `checkK301FullWithMemo`: resolve sparse mother-table deltas and run
`buildAndCheckItem301` with shared online-K2 memoization across every item. -/
def checkK301FullLoop3 (oracle : OnlineK2Oracle) (cert : K301FullCert)
    (motherUniv : Array (Array V301 × Array E301 × Array V301))
    (memo0 : K2Memo) (tolOrd tolCut : Int) : Option K2Memo := do
  let mut memo := memo0
  for it in cert.items do
    let mt := cert.mothers.getD it.mid default
    let (Vu, Eu, Ou) := motherUniv.getD it.mid (#[], #[], #[])
    let p' ← applySparseDelta mt.p it.dp
    let lx' ← applySparseDelta mt.lx it.dlx
    let le' ← applySparseDelta mt.le it.dle
    let p1' ← applySparseDelta mt.p1 it.dp1
    let p2' ← applySparseDelta mt.p2 it.dp2
    let psi' ← applySparseDelta mt.psi it.dpsi
    let fillV (ks : Array V301) (vs : Array Int) : K2Map V301 Int :=
      (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0)) (K2Map.empty (max 32 ks.size))
    let fillE (ks : Array E301) (vs : Array Int) : K2Map E301 Int :=
      (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0)) (K2Map.empty (max 32 ks.size))
    let tb : BndTable301 :=
      { den := cert.den, L := mt.L + it.dL, modeId := cert.modeId, psiMode := cert.psiMode,
        pMap := fillV Vu p', lxMap := fillE Eu lx', leMap := fillE Eu le',
        p1Map := fillV Ou p1', p2Map := fillV Ou p2',
        psiMap := if cert.psiMode == 0 then K2Map.empty 16 else fillV Ou psi' }
    let (ok, memo') ← buildAndCheckItem301 oracle cert (cert.skels.getD it.skIdx default) tb mt it memo tolOrd tolCut
    if !ok then none
    memo := memo'
  some memo

/-- Complete online-K2 cyclic DP bundle verifier (exact mirror of `VoronoiK3.checkK301FullWithMemo`). -/
def checkK301FullWithMemo (oracle : OnlineK2Oracle) (data : Array Int) (memo0 : K2Memo)
    (tolOrd : Int := S / 50000) (tolCut : Int := S / 1000) : Option (Nat × Nat × K2Memo) := do
  let cert ← decodeK301FullCert data
  if cert.d != 3 || cert.nTarget != cert.B + cert.K + cert.d || cert.den ≤ 0 then none
  else if cert.uNum != 218039432 || cert.uDen != 1000000000 then none
  else if cert.cSS > 2 || cert.c2Flag > 1 || cert.e1Flag > 1 || cert.noOrd00 > 1 then none
  else if cert.c2Flag != 0 && (cert.cSS > 0 || cert.e1Flag > 0) then none
  else if cert.e1Flag != 0 && cert.cSS > 1 then none
  else if cert.psiMode != 0 && cert.psiMode != 3 then none
  else if cert.e1Flag == 0 && cert.psiMode != 0 then none
  else if cert.modeId != 1 && cert.modeId != 3 then none
  else if cert.noOrd00 != 0 && (cert.cSS > 0 || cert.c2Flag > 0) then none
  else if cert.skels.isEmpty || cert.items.size != cert.skels.size then none
  else if !cert.gBounds.isEmpty && cert.c2Flag != 0 then none
  else
    let (_, byMother) ← checkK301FullLoop1 cert
    let motherUniv ← checkK301FullLoop2 cert byMother
    let memo ← checkK301FullLoop3 oracle cert motherUniv memo0 tolOrd tolCut
    some (cert.mothers.size, cert.items.size, memo)

/-- Decoded-`Array Int` online-K2 cyclic DP entrypoint mirroring `VoronoiK3.checkK301FullFromArray`. -/
def checkK301FullFromArray (oracle : OnlineK2Oracle) (data : Array Int) : Bool :=
  (checkK301FullWithMemo oracle data (K2Memo.empty 4096 2048)).isSome

/-- `CompactStream.Payload`-parameterized online-K2 cyclic DP entrypoint. -/
def checkK301FullFromPayload (oracle : OnlineK2Oracle) (payload : Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkK301FullFromArray oracle data

/-! ## Section 5: `TermBuilder301`, 6-Move Ring Automaton, `e1`/`c2` Completeness & `bestMap` Domination -/

/-! ### 5A. `TermBuilder301` Index-Bounds & Append-Only Monotonicity -/

/-- Well-formedness of `TermBuilder301`: every cached index in `fIdxMap` / `bIdxMap`
points within `fList` / `bList` to the exact stored key. -/
structure TermBuilderWF (st : TermBuilder301) : Prop where
  fMap_wf : K2MapEntrySound (fun fk idx => idx < st.fList.size ∧ st.fList.getD idx default = fk) st.fIdxMap.buckets
  bMap_wf : K2MapEntrySound (fun bk idx => idx < st.bList.size ∧ st.bList.getD idx default = bk) st.bIdxMap.buckets

/-- Monotonicity relation `TermBuilderExtends st1 st2`: `fList` and `bList` only grow by appending. -/
structure TermBuilderExtends (st1 st2 : TermBuilder301) : Prop where
  fLe : st1.fList.size ≤ st2.fList.size
  bLe : st1.bList.size ≤ st2.bList.size
  fEq : ∀ i < st1.fList.size, st2.fList.getD i default = st1.fList.getD i default
  bEq : ∀ i < st1.bList.size, st2.bList.getD i default = st1.bList.getD i default

theorem termBuilderExtends_refl (st : TermBuilder301) : TermBuilderExtends st st :=
  ⟨le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem termBuilderExtends_trans {s1 s2 s3 : TermBuilder301}
    (h12 : TermBuilderExtends s1 s2) (h23 : TermBuilderExtends s2 s3) :
    TermBuilderExtends s1 s3 :=
  ⟨le_trans h12.fLe h23.fLe, le_trans h12.bLe h23.bLe,
   fun i hi => (h23.fEq i (lt_of_lt_of_le hi h12.fLe)).trans (h12.fEq i hi),
   fun i hi => (h23.bEq i (lt_of_lt_of_le hi h12.bLe)).trans (h12.bEq i hi)⟩

/-- All face and boundary slot indices in term `tm` lie within `st.fList.size` / `st.bList.size`. -/
def TermIdxsInBounds (st : TermBuilder301) (tm : Array Nat × Array Nat × Int) : Prop :=
  (∀ fi ∈ tm.1.toList, fi < st.fList.size) ∧
  (∀ bi ∈ tm.2.1.toList, bi < st.bList.size)

theorem termIdxsInBounds_empty (st : TermBuilder301) (piNum : Int) :
    TermIdxsInBounds st (#[], #[], piNum) :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem termIdxsInBounds_mono {s1 s2 : TermBuilder301} {tm : Array Nat × Array Nat × Int}
    (hext : TermBuilderExtends s1 s2) (hb : TermIdxsInBounds s1 tm) :
    TermIdxsInBounds s2 tm :=
  ⟨fun fi hfi => lt_of_lt_of_le (hb.1 fi hfi) hext.fLe,
   fun bi hbi => lt_of_lt_of_le (hb.2 bi hbi) hext.bLe⟩

theorem termIdxsInBounds_merge {st : TermBuilder301} {a b : Array Nat × Array Nat × Int}
    (ha : TermIdxsInBounds st a) (hb : TermIdxsInBounds st b) :
    TermIdxsInBounds st (mergeTerm a b) := by
  refine ⟨fun fi hfi => ?_, fun bi hbi => ?_⟩
  · simp only [mergeTerm, Array.toList_append, List.mem_append] at hfi
    exact hfi.elim (ha.1 fi) (hb.1 fi)
  · simp only [mergeTerm, Array.toList_append, List.mem_append] at hbi
    exact hbi.elim (ha.2 bi) (hb.2 bi)

private theorem array_push_getD_lt {α : Type*} (a : Array α) (x d : α)
    {i : Nat} (hi : i < a.size) : (a.push x).getD i d = a.getD i d := by
  rw [array_getD_eq_getElem (a.push x) (by simp; omega), Array.getElem_push_lt hi,
      array_getD_eq_getElem a hi]

private theorem array_push_getD_eq {α : Type*} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  rw [array_getD_eq_getElem (a.push x) (by simp), Array.getElem_push_eq]

private theorem array_set!_getD_self {α : Type*} (a : Array α) (i : Nat) (v d : α)
    (hi : i < a.size) : (a.set! i v).getD i d = v := by
  change (a.setIfInBounds i v).getD i d = v
  rw [array_getD_eq_getElem _ (by simp; exact hi), Array.getElem_setIfInBounds_self (h := by simp; exact hi)]

private theorem array_set!_getD_ne {α : Type*} (a : Array α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (a.set! i v).getD j d = a.getD j d := by
  change (a.setIfInBounds i v).getD j d = a.getD j d
  by_cases hj : j < a.size
  · rw [array_getD_eq_getElem _ (by simp; exact hj), Array.getElem_setIfInBounds_ne (hj := hj) (Ne.symm hne),
        array_getD_eq_getElem a hj]
  · simp [Array.getD, hj]

theorem regFace_wf {st : TermBuilder301} (hwf : TermBuilderWF st)
    (v0 v1 v2 : V301) (e0 e1 e2 : Int × Int) :
    let res := st.regFace v0 v1 v2 e0 e1 e2
    TermBuilderWF res.2.2 ∧
    TermBuilderExtends st res.2.2 ∧
    (st.collectOnly = false → res.1 < res.2.2.fList.size) := by
  unfold TermBuilder301.regFace
  by_cases hco : st.collectOnly = true
  · simp only [hco, ↓reduceIte]
    exact ⟨hwf, termBuilderExtends_refl st, fun h => Bool.noConfusion h⟩
  · have hcof : st.collectOnly = false := Bool.eq_false_iff.mpr hco
    simp only [hcof, Bool.false_eq_true, ↓reduceIte]
    set p0 := st.tb.pv v0
    set p1 := st.tb.pv v1
    set p2 := st.tb.pv v2
    set c := min p0 (min p1 p2)
    set s3 := sortFace3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
    set fk : FaceKey := ⟨st.den, s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.1, s3.2.2.2.2.1,
      s3.2.2.2.2.2.1, s3.2.2.2.2.2.2.1, s3.2.2.2.2.2.2.2.1, s3.2.2.2.2.2.2.2.2⟩
    cases hf : st.fIdxMap.find? fk with
    | some idx =>
      have hidx := k2Map_find?_sound hwf.fMap_wf hf
      exact ⟨hwf, termBuilderExtends_refl st, fun _ => hidx.1⟩
    | none =>
      have hfMapExt : K2MapEntrySound
          (fun fk0 idx0 => idx0 < (st.fList.push fk).size ∧ (st.fList.push fk).getD idx0 default = fk0)
          st.fIdxMap.buckets := by
        intro i hi k0 v0 h0
        obtain ⟨h1, h2⟩ := hwf.fMap_wf i hi k0 v0 h0
        exact ⟨by simp; omega, (array_push_getD_lt st.fList fk default h1).trans h2⟩
      have hnewEntry : st.fList.size < (st.fList.push fk).size ∧
          (st.fList.push fk).getD st.fList.size default = fk :=
        ⟨by simp, array_push_getD_eq st.fList fk default⟩
      refine ⟨⟨k2Map_insert_entrySound hfMapExt hnewEntry, hwf.bMap_wf⟩,
        ⟨by simp, le_rfl, fun i hi => array_push_getD_lt st.fList fk default hi, fun _ _ => rfl⟩,
        fun _ => by simp⟩

theorem evalF_wf {st : TermBuilder301} (hwf : TermBuilderWF st)
    (v0 v1 v2 : V301)
    (ft0S ft0O : Nat) (e0u e0v : V301) (od0 : Int) (isCut0 : Bool) (w0i w0j : Int)
    (ft1S ft1O : Nat) (e1u e1v : V301) (od1 : Int)
    (ft2S ft2O : Nat) (e2u e2v : V301) (od2 : Int) :
    let res := st.evalF v0 v1 v2 ft0S ft0O e0u e0v od0 isCut0 w0i w0j ft1S ft1O e1u e1v od1 ft2S ft2O e2u e2v od2
    TermBuilderWF res.2 ∧
    TermBuilderExtends st res.2 ∧
    res.2.collectOnly = st.collectOnly ∧
    TermIdxsInBounds res.2 res.1 := by
  unfold TermBuilder301.evalF
  by_cases hco : st.collectOnly = true
  · simp only [hco, ↓reduceIte]
    exact ⟨⟨hwf.fMap_wf, hwf.bMap_wf⟩, ⟨le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      trivial, termIdxsInBounds_empty _ 0⟩
  · have hcof : st.collectOnly = false := Bool.eq_false_iff.mpr hco
    simp only [hcof, Bool.false_eq_true, ↓reduceIte]
    have hrf := regFace_wf hwf v0 v1 v2
      (st.tb.eLxLe ft0S ft0O e0u e0v od0 isCut0 w0i w0j)
      (st.tb.eLxLe ft1S ft1O e1u e1v od1)
      (st.tb.eLxLe ft2S ft2O e2u e2v od2)
    have hcoEq : (st.regFace v0 v1 v2
      (st.tb.eLxLe ft0S ft0O e0u e0v od0 isCut0 w0i w0j)
      (st.tb.eLxLe ft1S ft1O e1u e1v od1)
      (st.tb.eLxLe ft2S ft2O e2u e2v od2)).2.2.collectOnly = false := by
      unfold TermBuilder301.regFace
      simp only [hcof, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hcof
      · rfl
    refine ⟨hrf.1, hrf.2.1, hcoEq, ?_, fun _ h => by simp at h⟩
    intro fi hfi
    simp only [List.mem_singleton] at hfi
    subst hfi
    exact hrf.2.2 hcof

theorem evalB_wf {st : TermBuilder301} (hwf : TermBuilderWF st)
    (oa ob : V301) (isCut : Bool) (wi wj : Int) :
    let res := st.evalB oa ob isCut wi wj
    TermBuilderWF res.2 ∧
    TermBuilderExtends st res.2 ∧
    res.2.collectOnly = st.collectOnly ∧
    TermIdxsInBounds res.2 res.1 := by
  unfold TermBuilder301.evalB
  by_cases hco : st.collectOnly = true
  · simp only [hco, ↓reduceIte]
    exact ⟨⟨hwf.fMap_wf, hwf.bMap_wf⟩, ⟨le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      trivial, termIdxsInBounds_empty _ 0⟩
  · have hcof : st.collectOnly = false := Bool.eq_false_iff.mpr hco
    simp only [hcof, Bool.false_eq_true, ↓reduceIte]
    set pi := st.tb.pv oa
    set pj := st.tb.pv ob
    set el := st.tb.eLxLe 4 0 oa ob 0 isCut wi wj
    set c := min pi pj
    set wpi : Int := if st.e1Flag != 0 then wi * (st.tb.psiMap.find? oa).getD 0 else 0
    set wpj : Int := if st.e1Flag != 0 then wj * (st.tb.psiMap.find? ob).getD 0 else 0
    set bk : BndKeyInt :=
      ⟨st.den, st.tb.L + c, pi - c, pj - c, el.1, el.2,
       (st.tb.p1Map.find? oa).getD 0, (st.tb.p1Map.find? ob).getD 0,
       (st.tb.p2Map.find? oa).getD 0, (st.tb.p2Map.find? ob).getD 0,
       wpi, wpj, isCut⟩
    cases hb : st.bIdxMap.find? bk with
    | some idx =>
      have hidx := k2Map_find?_sound hwf.bMap_wf hb
      refine ⟨hwf, termBuilderExtends_refl st, hcof, fun _ h => by simp at h, fun bi hbi => ?_⟩
      simp only [List.mem_singleton] at hbi
      subst hbi; exact hidx.1
    | none =>
      have hbMapExt : K2MapEntrySound
          (fun bk0 idx0 => idx0 < (st.bList.push bk).size ∧ (st.bList.push bk).getD idx0 default = bk0)
          st.bIdxMap.buckets := by
        intro i hi k0 v0 h0
        obtain ⟨h1, h2⟩ := hwf.bMap_wf i hi k0 v0 h0
        exact ⟨by simp; omega, (array_push_getD_lt st.bList bk default h1).trans h2⟩
      have hnewEntry : st.bList.size < (st.bList.push bk).size ∧
          (st.bList.push bk).getD st.bList.size default = bk :=
        ⟨by simp, array_push_getD_eq st.bList bk default⟩
      refine ⟨⟨hwf.fMap_wf, k2Map_insert_entrySound hbMapExt hnewEntry⟩,
        ⟨le_rfl, by simp, fun _ _ => rfl, fun i hi => array_push_getD_lt st.bList bk default hi⟩,
        rfl, fun _ h => by simp at h, fun bi hbi => ?_⟩
      simp only [List.mem_singleton] at hbi
      subst hbi; simp

private theorem evalLinkStep301_loop_wf (psiMode : Nat) (cv : List Int) :
    ∀ (L : List (((V301 × V301 × V301 × Nat × Nat) × (Bool × Int × Int)) × Nat))
      (tm0 : Array Nat × Array Nat × Int) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermIdxsInBounds s0 tm0 →
      let res := L.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
        let oak := oWithCut301 psiMode oaB (cv.getD idx 0)
        let obk := oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
        let (tb1, s1) := s.evalB oak obk ic wi wj
        let (tf1, s2) := s1.evalF vsk oak obk
          4 0 oak obk 0 ic wi wj
          4 ftr obk vsk 0
          4 ftl vsk oak 0
        (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tm0, s0)
      TermBuilderWF res.2 ∧ TermBuilderExtends s0 res.2 ∧ TermIdxsInBounds res.2 res.1 := by
  intro L
  induction L with
  | nil => intro tm0 s0 hwf htm; exact ⟨hwf, termBuilderExtends_refl s0, htm⟩
  | cons entry rest ih =>
    intro tm0 s0 hwf htm
    rcases entry with ⟨⟨⟨vsk, oaB, obB, ftr, ftl⟩, ⟨ic, wi, wj⟩⟩, idx⟩
    dsimp only [List.foldl_cons]
    have hb := evalB_wf hwf (oWithCut301 psiMode oaB (cv.getD idx 0))
      (oWithCut301 psiMode obB (cv.getD (idx + 1) 0)) ic wi wj
    have hf := evalF_wf hb.1 vsk (oWithCut301 psiMode oaB (cv.getD idx 0))
      (oWithCut301 psiMode obB (cv.getD (idx + 1) 0))
      4 0 (oWithCut301 psiMode oaB (cv.getD idx 0)) (oWithCut301 psiMode obB (cv.getD (idx + 1) 0)) 0 ic wi wj
      4 ftr (oWithCut301 psiMode obB (cv.getD (idx + 1) 0)) vsk 0
      4 ftl vsk (oWithCut301 psiMode oaB (cv.getD idx 0)) 0
    have hext12 := termBuilderExtends_trans hb.2.1 hf.2.1
    have htm' := termIdxsInBounds_merge (termIdxsInBounds_mono hext12 htm)
      (termIdxsInBounds_merge (termIdxsInBounds_mono hf.2.1 hb.2.2.2) hf.2.2.2)
    have hrec := ih _ _ hf.1 htm'
    exact ⟨hrec.1, termBuilderExtends_trans hext12 hrec.2.1, hrec.2.2⟩

/-- Number of boundary edges in `befDesc` / `aftDesc` of `evalLinkStep301`. -/
@[inline] def befEdgeCount (gi : Nat) : Nat :=
  if gi == 1 then 1 else if gi ≥ 2 then gi - 1 else 0

@[inline] def aftEdgeCount (gn : Nat) : Nat :=
  if gn ≥ 2 then 1 else 0

@[inline] def stepBndEdgeCount (gi gn : Nat) : Nat :=
  befEdgeCount gi + aftEdgeCount gn

/-- Every `evalLinkStep301` call preserves `TermBuilderWF`, extends `fList`/`bList`,
emits only in-bounds slot indices, and produces exactly one link entry per element of
`psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) e1Flag psiMode`. -/
theorem evalLinkStep301_wf_and_seqs (meta_ : SkelMeta301) (tb : TermBuilder301)
    (e1Flag psiMode gMode iPrev iCur iNxt : Nat) (vsi vsn : V301) (sc sn : Nat × Nat)
    (ftIn : Nat) (isCapPrev isCapCur isCapNxt : Bool) (capOLPos capORPos capSideCur capSideNxt : Int)
    (hasPrev hasCur hasNxt : Bool) (hwf : TermBuilderWF tb) :
    let res := evalLinkStep301 meta_ tb e1Flag psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
      isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt
    TermBuilderWF res.2 ∧
    TermBuilderExtends tb res.2 ∧
    (∀ entry ∈ res.1, TermIdxsInBounds res.2 entry.2.2) ∧
    (∀ psIn psOr psOut mBef mAft,
      (psIn, psOr, psOut, mBef, mAft) ∈
        psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) e1Flag psiMode →
      ∃ tm, (psIn, psOut, tm) ∈ res.1) := by
  unfold evalLinkStep301
  rcases sc with ⟨gi, ti⟩
  rcases sn with ⟨gn, tn⟩
  dsimp only
  -- Verify `befDesc.length = befEdgeCount gi` and `aftDesc.length = aftEdgeCount gn`
  set rIsCap := (isCapCur || isCapNxt) && !(isCapCur && !isCapNxt && gn == 1)
  set oRB :=
    if gi == 0 then meta_.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
    else if gn == 0 then meta_.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
    else meta_.o4 (if hasCur then iCur else 0) (if gi ≥ 2 then 1 else 0) (if gn ≥ 2 then 1 else 0) rIsCap capORPos
  set befDesc : List (V301 × V301 × V301 × Nat × Nat) :=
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
  set aftDesc : List (V301 × V301 × V301 × Nat × Nat) :=
    if gn ≥ 2 then
      let o3f := meta_.o3 (if hasNxt then iNxt else 0) 0 (if gn ≥ 3 then 1 else 0) isCapNxt capSideNxt
      [(vsn, oRB, o3f, 4, 5)]
    else []
  have hBefLen : befDesc.length = befEdgeCount gi := by
    dsimp only [befDesc, befEdgeCount]
    by_cases h1 : gi = 1
    · subst h1; rfl
    · have hb1 : (gi == 1) = false := beq_false_of_ne h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 2 ≤ gi
      · simp only [h2, ↓reduceIte, List.length_append, List.length_map, List.length_range,
          List.length_singleton]
        omega
      · simp [h2]
  have hAftLen : aftDesc.length = aftEdgeCount gn := by
    dsimp only [aftDesc, aftEdgeCount]
    split_ifs <;> simp
  suffices hFold : ∀ (L : List ((Bool × Nat) × (Bool × Nat) × (Bool × Nat) × List (Bool × Int × Int) × List (Bool × Int × Int)))
      (acc : List ((Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int))) (st : TermBuilder301),
      TermBuilderWF st →
      (∀ entry ∈ acc, TermIdxsInBounds st entry.2.2) →
      let out := L.foldl (fun (acc, st) (psIn, psOr, psOut, mBef, mAft) =>
        let cvBef := vertexCutFlags301 psiMode psIn mBef
        let cvAft := vertexCutFlags301 psiMode psOr mAft
        let oR := oWithCut301 psiMode oRB (cutVOf301 psOr.2)
        let (tf0, st1) := st.evalF vsi oR vsn
          5 (if gn ≥ 1 then 4 else 5) oR vsn 0 false 0 0
          5 ftIn vsn vsi 0
          5 (if gi ≥ 1 then 4 else 5) vsi oR 0
        let (tBef, st2) := (List.zip befDesc mBef).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
          let oak := oWithCut301 psiMode oaB (cvBef.getD idx 0)
          let obk := oWithCut301 psiMode obB (cvBef.getD (idx + 1) 0)
          let (tb1, s1) := s.evalB oak obk ic wi wj
          let (tf1, s2) := s1.evalF vsk oak obk
            4 0 oak obk 0 ic wi wj
            4 ftr obk vsk 0
            4 ftl vsk oak 0
          (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tf0, st1)
        let (tAft, st3) := (List.zip aftDesc mAft).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
          let oak := oWithCut301 psiMode oaB (cvAft.getD idx 0)
          let obk := oWithCut301 psiMode obB (cvAft.getD (idx + 1) 0)
          let (tb1, s1) := s.evalB oak obk ic wi wj
          let (tf1, s2) := s1.evalF vsk oak obk
            4 0 oak obk 0 ic wi wj
            4 ftr obk vsk 0
            4 ftl vsk oak 0
          (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tBef, st2)
        ((psIn, psOut, tAft) :: acc, st3)) (acc, st)
      TermBuilderWF out.2 ∧ TermBuilderExtends st out.2 ∧
      (∀ entry ∈ out.1, TermIdxsInBounds out.2 entry.2.2) ∧
      (∀ entry ∈ acc, entry ∈ out.1) ∧
      (∀ psIn psOr psOut mBef mAft, (psIn, psOr, psOut, mBef, mAft) ∈ L →
        ∃ tm, (psIn, psOut, tm) ∈ out.1) by
    have h := hFold (psiSeqTrans301 befDesc.length aftDesc.length e1Flag psiMode) [] tb hwf
      (fun _ h => by cases h)
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro psIn psOr psOut mBef mAft hmem
    rw [← hBefLen, ← hAftLen] at hmem
    exact h.2.2.2.2 psIn psOr psOut mBef mAft hmem
  intro L
  induction L with
  | nil =>
    intro acc st hst hacc
    exact ⟨hst, termBuilderExtends_refl st, hacc, fun _ h => h, fun _ _ _ _ _ h => by cases h⟩
  | cons seq rest ih =>
    intro acc st hst hacc
    rcases seq with ⟨psIn, psOr, psOut, mBef, mAft⟩
    dsimp only [List.foldl_cons]
    set res0 := st.evalF vsi (oWithCut301 psiMode oRB (cutVOf301 psOr.2)) vsn
      5 (if gn ≥ 1 then 4 else 5) (oWithCut301 psiMode oRB (cutVOf301 psOr.2)) vsn 0 false 0 0
      5 ftIn vsn vsi 0
      5 (if gi ≥ 1 then 4 else 5) vsi (oWithCut301 psiMode oRB (cutVOf301 psOr.2)) 0
    have hf0 := evalF_wf hst vsi (oWithCut301 psiMode oRB (cutVOf301 psOr.2)) vsn
      5 (if gn ≥ 1 then 4 else 5) (oWithCut301 psiMode oRB (cutVOf301 psOr.2)) vsn 0 false 0 0
      5 ftIn vsn vsi 0
      5 (if gi ≥ 1 then 4 else 5) vsi (oWithCut301 psiMode oRB (cutVOf301 psOr.2)) 0
    set resBef := (List.zip befDesc mBef).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
      let oak := oWithCut301 psiMode oaB ((vertexCutFlags301 psiMode psIn mBef).getD idx 0)
      let obk := oWithCut301 psiMode obB ((vertexCutFlags301 psiMode psIn mBef).getD (idx + 1) 0)
      let (tb1, s1) := s.evalB oak obk ic wi wj
      let (tf1, s2) := s1.evalF vsk oak obk 4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
      (mergeTerm tm (mergeTerm tb1 tf1), s2)) (res0.1, res0.2)
    have hBef := evalLinkStep301_loop_wf psiMode (vertexCutFlags301 psiMode psIn mBef)
      (List.zip befDesc mBef).zipIdx res0.1 res0.2 hf0.1 hf0.2.2.2
    set resAft := (List.zip aftDesc mAft).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
      let oak := oWithCut301 psiMode oaB ((vertexCutFlags301 psiMode psOr mAft).getD idx 0)
      let obk := oWithCut301 psiMode obB ((vertexCutFlags301 psiMode psOr mAft).getD (idx + 1) 0)
      let (tb1, s1) := s.evalB oak obk ic wi wj
      let (tf1, s2) := s1.evalF vsk oak obk 4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
      (mergeTerm tm (mergeTerm tb1 tf1), s2)) (resBef.1, resBef.2)
    have hAft := evalLinkStep301_loop_wf psiMode (vertexCutFlags301 psiMode psOr mAft)
      (List.zip aftDesc mAft).zipIdx resBef.1 resBef.2 hBef.1 hBef.2.2
    have hext := termBuilderExtends_trans hf0.2.1 (termBuilderExtends_trans hBef.2.1 hAft.2.1)
    have hacc' : ∀ entry ∈ ((psIn, psOut, resAft.1) :: acc), TermIdxsInBounds resAft.2 entry.2.2 := by
      intro entry hent
      simp only [List.mem_cons] at hent
      rcases hent with rfl | hrest
      · exact hAft.2.2
      · exact termIdxsInBounds_mono hext (hacc entry hrest)
    have hrec := ih ((psIn, psOut, resAft.1) :: acc) resAft.2 hAft.1 hacc'
    refine ⟨hrec.1, termBuilderExtends_trans hext hrec.2.1, hrec.2.2.1,
      fun e he => hrec.2.2.2.1 e (List.mem_cons_of_mem _ he), ?_⟩
    intro pI pO pU mB mA hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩ | hrm
    · exact ⟨_, hrec.2.2.2.1 _ List.mem_cons_self⟩
    · exact hrec.2.2.2.2 pI pO pU mB mA hrm

/-! ### 5B. Exact 6-Move Ring Automaton (`d3States`, `d3NextStates`, `scIdx`, `allowedG301`) -/

theorem d3States_mem_iff {modeId gMaxAll : Nat} (hm : modeId = 1 ∨ modeId = 3)
    (hg1 : 1 ≤ gMaxAll) (s : K301LocalState) :
    s ∈ d3States modeId gMaxAll ↔ k301ValidState gMaxAll s = true := by
  have hm2 : (modeId == 2) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  have hm0 : (modeId == 0) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  unfold d3States k301ValidState
  simp only [hm2, hm0, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  rcases s with ⟨g, t⟩
  constructor
  · rintro ((⟨c, hc, hEq⟩ | ⟨c, hc, hEq⟩) | ⟨k, hk, hEq⟩)
    · cases hEq; exact ⟨Nat.zero_le _, by simp [hc]⟩
    · cases hEq
      have h10 : ((1 : Nat) == 0) = false := rfl
      exact ⟨hg1, by simp [h10, hc]⟩
    · cases hEq
      have hb0 : ((k + 2) == 0) = false := beq_false_of_ne (by omega)
      have hb1 : ((k + 2) == 1) = false := beq_false_of_ne (by omega)
      exact ⟨by omega, by simp [hb0, hb1]⟩
  · rintro ⟨hle, ht⟩
    by_cases hg0 : g = 0
    · subst hg0; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at ht
      exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · by_cases hg1' : g = 1
      · subst hg1'
        have h10 : ((1 : Nat) == 0) = false := rfl
        simp only [h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq] at ht
        exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
      · have hb0 : (g == 0) = false := beq_false_of_ne hg0
        have hb1 : (g == 1) = false := beq_false_of_ne hg1'
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at ht
        subst ht
        exact Or.inr ⟨g - 2, by omega, by ext <;> dsimp; omega⟩

/-- Unconditional backward direction (works even when `gMaxAll = 0`):
every valid 6-move state `s` with `s.1 ≤ gMaxAll` lies in `d3States modeId gMaxAll`
at exact index `k301LocalCode s`. -/
theorem d3States_getElem_k301LocalCode {modeId gMaxAll : Nat} (hm : modeId = 1 ∨ modeId = 3)
    {s : K301LocalState} (hval : k301ValidState gMaxAll s = true) :
    k301LocalCode s < (d3States modeId gMaxAll).length ∧
    (d3States modeId gMaxAll)[k301LocalCode s]'(by
      have hm2 : (modeId == 2) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
      have hm0 : (modeId == 0) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
      unfold d3States k301LocalCode; simp only [hm2, hm0, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_map, List.length_range]
      unfold k301ValidState at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      rcases s with ⟨g, t⟩
      by_cases hg0 : g = 0
      · subst hg0; simp at hval ⊢; omega
      · by_cases hg1 : g = 1
        · subst hg1; simp at hval ⊢; omega
        · have hb0 : (g == 0) = false := beq_false_of_ne hg0
          have hb1 : (g == 1) = false := beq_false_of_ne hg1
          simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hval ⊢
          omega) = s := by
  have hm2 : (modeId == 2) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  have hm0 : (modeId == 0) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  unfold k301ValidState at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases s with ⟨g, t⟩
  have hLen : (d3States modeId gMaxAll).length = 4 + 4 + (gMaxAll - 1) := by
    unfold d3States; simp only [hm2, hm0, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_map, List.length_range]
  have hd3Eq : d3States modeId gMaxAll =
      (List.range 4).map (fun c => (0, c)) ++
      (List.range 4).map (fun c => (1, c)) ++
      (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0)) := by
    unfold d3States; simp [hm2, hm0]
  by_cases hg0 : g = 0
  · subst hg0
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hval
    have hcode : k301LocalCode (0, t) = t := by simp [k301LocalCode]
    refine ⟨by omega, ?_⟩
    simp only [hcode, hd3Eq]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · by_cases hg1 : g = 1
    · subst hg1
      have h10 : ((1 : Nat) == 0) = false := rfl
      simp only [h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq] at hval
      have hcode : k301LocalCode (1, t) = 4 + t := by simp [k301LocalCode, h10]
      refine ⟨by omega, ?_⟩
      simp only [hcode, hd3Eq]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      simp
    · have hb0 : (g == 0) = false := beq_false_of_ne hg0
      have hb1 : (g == 1) = false := beq_false_of_ne hg1
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hval
      rcases hval with ⟨hle, rfl⟩
      have hcode : k301LocalCode (g, 0) = 6 + g := by simp [k301LocalCode, hb0, hb1]
      refine ⟨by omega, ?_⟩
      simp only [hcode, hd3Eq]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range]
      ext <;> dsimp
      omega

theorem d3States_nodup {modeId gMaxAll : Nat} (hm : modeId = 1 ∨ modeId = 3) :
    (d3States modeId gMaxAll).Nodup := by
  have hm2 : (modeId == 2) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  have hm0 : (modeId == 0) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  unfold d3States
  simp only [hm2, hm0, Bool.false_eq_true, ↓reduceIte]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨List.nodup_range.map (fun _ _ h => by cases h; rfl),
           List.nodup_range.map (fun _ _ h => by cases h; rfl),
           fun a ha b hb => by
             simp only [List.mem_map, List.mem_range] at ha hb
             rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩; intro h; cases h⟩,
          List.nodup_range.map (fun _ _ h => by cases h; omega),
          fun a ha b hb => by
            simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
            rcases hb with ⟨_, _, rfl⟩
            rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h⟩

theorem scIdx_eq_k301LocalCode {modeId gMaxAll : Nat} (hm : modeId = 1 ∨ modeId = 3)
    {s : K301LocalState} (hval : k301ValidState gMaxAll s = true) :
    (match (d3States modeId gMaxAll).findIdx? (· == s) with | some k => k | none => 0) =
      k301LocalCode s := by
  obtain ⟨hlt, hget⟩ := d3States_getElem_k301LocalCode hm hval
  have hnd := d3States_nodup (gMaxAll := gMaxAll) hm
  have hfind : (d3States modeId gMaxAll).findIdx? (· == s) = some (k301LocalCode s) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hlt, by simp [hget], fun j hj => ?_⟩
    rw [beq_iff_eq]
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k301LocalCode s, hlt⟩)
      (heq.trans hget.symm)
    have : j = k301LocalCode s := congrArg Fin.val hinj
    omega
  rw [hfind]

theorem d3States_mem_of_valid {modeId gMaxAll : Nat} (hm : modeId = 1 ∨ modeId = 3)
    {s : K301LocalState} (hval : k301ValidState gMaxAll s = true) :
    s ∈ d3States modeId gMaxAll := by
  obtain ⟨hlt, hget⟩ := d3States_getElem_k301LocalCode hm hval
  rw [← hget]
  exact List.getElem_mem hlt

theorem d3NextStates_mem_of_valid {modeId gMaxAll : Nat} (hm : modeId = 1 ∨ modeId = 3)
    {sc sn : K301LocalState} (hval : k301ValidState gMaxAll sn = true)
    (hstep : k301ValidStep sc sn = true) :
    sn ∈ d3NextStates modeId gMaxAll sc := by
  have hm2 : (modeId == 2) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  have hm0 : (modeId == 0) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  unfold d3NextStates
  simp only [hm2, hm0, Bool.false_eq_true, ↓reduceIte]
  rcases sc with ⟨gi, ti⟩
  rcases sn with ⟨gn, tn⟩
  have hmem := d3States_mem_of_valid hm hval
  have hsh : ∀ n : Nat, (n >>> 1) &&& 1 = (n / 2) % 2 := fun n => by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.and_one_is_mod]
  have hand : ∀ n : Nat, n &&& 1 = n % 2 := fun n => Nat.and_one_is_mod n
  unfold k301ValidStep at hstep
  dsimp only at hstep ⊢
  by_cases hgi0 : gi = 0
  · subst hgi0
    simp only [beq_self_eq_true, ↓reduceIte] at hstep ⊢
    rw [List.mem_filter]
    refine ⟨hmem, ?_⟩
    simpa only [hsh, hand] using hstep
  · have hb0 : (gi == 0) = false := beq_false_of_ne hgi0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    rw [List.mem_filter]
    refine ⟨hmem, ?_⟩
    simp only [hsh, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep ⊢
    rcases hstep with (⟨⟨rfl, h1⟩, _⟩ | ⟨rfl, h2⟩) | ⟨h3, rfl⟩
    · exact Or.inl (Or.inl ⟨rfl, h1⟩)
    · exact Or.inl (Or.inr ⟨rfl, h2⟩)
    · exact Or.inr ⟨h3, rfl⟩

/-! ### 5C. `psiSeqTrans301` Reachability & `buildE1Moves6` Completeness -/

/-- Step-level `e1` phase reachability predicate matching `psiSeqTrans301`:
`(u0, p0) → (u1, p1)` is reachable in `nBef + nAft` moves of `psiMoves301`
with cut indicator `isCut = (!u0 && u1)`. -/
def psiSeqReachable (e1Flag : Bool) (psiMode : PsiMode) (nBef nAft : Nat)
    (u0 : Bool) (p0 : Nat) (u1 : Bool) (p1 : Nat) (isCut : Bool) : Prop :=
  if !e1Flag then
    u0 = false ∧ p0 = 0 ∧ u1 = false ∧ p1 = 0 ∧ isCut = false
  else
    let pm : Nat := match psiMode with | .off => 0 | .cutEp => 3
    isCut = (!u0 && u1) ∧
    ∃ psOr mBef mAft,
      ((u0, p0), psOr, (u1, p1), mBef, mAft) ∈ psiSeqTrans301 nBef nAft 1 pm

private theorem psiExp301_append (psiMode : Nat) :
    ∀ (n1 n2 : Nat) (ps0 psMid psEnd : Bool × Nat) (m1 m2 : List (Bool × Int × Int)),
      (psMid, m1) ∈ psiExp301 psiMode ps0 n1 →
      (psEnd, m2) ∈ psiExp301 psiMode psMid n2 →
      (psEnd, m1 ++ m2) ∈ psiExp301 psiMode ps0 (n1 + n2) := by
  intro n1
  induction n1 with
  | zero =>
    intro n2 ps0 psMid psEnd m1 m2 h1 h2
    simp only [psiExp301, List.mem_singleton, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | succ k ih =>
    intro n2 ps0 psMid psEnd m1 m2 h1 h2
    simp only [psiExp301, List.mem_flatMap, List.mem_map] at h1
    rcases h1 with ⟨⟨ic, wi, wj, u1, p1⟩, hmv, ⟨psM, rest⟩, hrest, hEq⟩
    cases hEq
    have hrec := ih n2 (u1, p1) psM psEnd rest m2 hrest h2
    rw [show k + 1 + n2 = (k + n2) + 1 by omega]
    simp only [psiExp301, List.mem_flatMap, List.mem_map]
    exact ⟨(ic, wi, wj, u1, p1), hmv, (psEnd, rest ++ m2), hrec, rfl⟩

private theorem psiExp301_split (psiMode : Nat) :
    ∀ (n1 n2 : Nat) (ps0 psEnd : Bool × Nat) (m : List (Bool × Int × Int)),
      (psEnd, m) ∈ psiExp301 psiMode ps0 (n1 + n2) →
      ∃ psMid m1 m2,
        (psMid, m1) ∈ psiExp301 psiMode ps0 n1 ∧
        (psEnd, m2) ∈ psiExp301 psiMode psMid n2 ∧
        m = m1 ++ m2 := by
  intro n1
  induction n1 with
  | zero =>
    intro n2 ps0 psEnd m hm
    exact ⟨ps0, [], m, by simp [psiExp301], by simpa using hm, rfl⟩
  | succ k ih =>
    intro n2 ps0 psEnd m hm
    rw [show k + 1 + n2 = (k + n2) + 1 by omega] at hm
    simp only [psiExp301, List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨⟨ic, wi, wj, u1, p1⟩, hmv, ⟨psE, rest⟩, hrest, hEq⟩
    cases hEq
    obtain ⟨psMid, m1, m2, h1, h2, rfl⟩ := ih n2 (u1, p1) psE rest hrest
    refine ⟨psMid, (ic, wi, wj) :: m1, m2, ?_, h2, rfl⟩
    simp only [psiExp301, List.mem_flatMap, List.mem_map]
    exact ⟨(ic, wi, wj, u1, p1), hmv, (psMid, m1), h1, rfl⟩

theorem psiSeqTrans301_of_psiExp301 {nBef nAft psiMode : Nat}
    {psIn psOut : Bool × Nat} {moves : List (Bool × Int × Int)}
    (hpIn : psIn ∈ (if psiMode == 0 then [(false, 0), (true, 0)]
      else [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]))
    (hexp : (psOut, moves) ∈ psiExp301 psiMode psIn (nBef + nAft)) :
    ∃ psOr mBef mAft, (psIn, psOr, psOut, mBef, mAft) ∈ psiSeqTrans301 nBef nAft 1 psiMode := by
  obtain ⟨psOr, mBef, mAft, h1, h2, _⟩ := psiExp301_split psiMode nBef nAft psIn psOut moves hexp
  refine ⟨psOr, mBef, mAft, ?_⟩
  unfold psiSeqTrans301
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    List.mem_flatMap, List.mem_map]
  exact ⟨psIn, hpIn, (psOr, mBef), h1, (psOut, mAft), h2, rfl⟩

/-- Exact equivalence between `edgeMoves6` (`CyclicDP.AutomatonSpec`) and `psiMoves301 3`. -/
private theorem edgeMoves6_mem_psiMoves301 {ps : PsiPhase} {m : PsiMove}
    (hm : m ∈ edgeMoves6 ps) :
    (m.isCut, m.wi, m.wj, m.next.used, m.next.prox) ∈ psiMoves301 3 ps.used ps.prox := by
  rcases ps with ⟨u, p⟩
  cases u with
  | false =>
    match p with
    | 0 => simp [edgeMoves6] at hm; rcases hm with rfl | rfl <;> (unfold psiMoves301; decide)
    | 1 => simp [edgeMoves6] at hm; subst hm; unfold psiMoves301; decide
    | 2 => simp [edgeMoves6] at hm; subst hm; unfold psiMoves301; decide
    | _ + 3 => simp [edgeMoves6] at hm
  | true =>
    match p with
    | 0 => simp [edgeMoves6] at hm; rcases hm with rfl | rfl <;> (unfold psiMoves301; decide)
    | 1 => simp [edgeMoves6] at hm
    | 2 => simp [edgeMoves6] at hm; subst hm; unfold psiMoves301; decide
    | _ + 3 => simp [edgeMoves6] at hm

/-- **Exact `buildE1StepTrace` Reachability Theorem**:
for ANY surviving boundary length `B0 ≥ 3`, ANY cut position `cutPos < B0`, and ANY
step edge-count partition `stepEdgeCounts` summing to `B0` with
`stepEdgeCounts[t] = nBef + nAft`, the deterministic `buildE1StepTrace` transition
at step `t` is ALWAYS `psiSeqReachable` (i.e. present in `psiSeqTrans301`). -/
theorem buildE1StepTrace_psiSeqReachable {psiMode : PsiMode} {B0 cutPos K : Nat}
    {stepEdgeCounts : List Nat}
    (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (hSum : stepEdgeCounts.sum = B0)
    (hLen : stepEdgeCounts.length = K) {t nBef nAft : Nat} (ht : t < K)
    (hCnt : stepEdgeCounts.getD t 0 = nBef + nAft) :
    let tr := buildE1StepTrace true psiMode B0 cutPos stepEdgeCounts
    psiSeqReachable true psiMode nBef nAft
      (tr.srcUsed t) (tr.srcProx t) (tr.dstUsed t) (tr.dstProx t) (tr.isCut t) := by
  dsimp only [psiSeqReachable]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set pref0 := (stepEdgeCounts.take t).sum
  set pref1 := (stepEdgeCounts.take (t + 1)).sum
  have hPrefStep : pref1 = pref0 + (nBef + nAft) := by
    dsimp only [pref0, pref1]
    have htL : t < stepEdgeCounts.length := hLen.symm ▸ ht
    rw [List.take_succ_eq_append_getElem htL, List.sum_append]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hget : stepEdgeCounts[t]'htL = stepEdgeCounts.getD t 0 := by
      simp [List.getD, List.getElem?_eq_getElem htL]
    rw [hget, hCnt]
  have hPref1Le : pref1 ≤ B0 := by
    rw [← hSum]
    have hsp := List.take_append_drop (t + 1) stepEdgeCounts
    have hsumSp : (stepEdgeCounts.take (t + 1)).sum + (stepEdgeCounts.drop (t + 1)).sum =
        stepEdgeCounts.sum := by rw [← List.sum_append, hsp]
    omega
  have hCutEq : decide (pref0 ≤ cutPos ∧ cutPos < pref1) =
      (!decide (cutPos < pref0) && decide (cutPos < pref1)) := by
    by_cases h1 : cutPos < pref0
    · simp [h1, show ¬(pref0 ≤ cutPos) by omega]
    · by_cases h2 : cutPos < pref1
      · simp [h1, h2, show pref0 ≤ cutPos by omega]
      · simp [h1, h2]
  cases psiMode with
  | off =>
    dsimp only [buildE1StepTrace]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hCutEq, ?_⟩
    -- Build an explicit `(nBef + nAft)`-step path in `psiExp301 0`
    have hpath : ∀ (len e : Nat),
        ∃ moves, ((decide (cutPos < e + len), 0), moves) ∈
          psiExp301 0 (decide (cutPos < e), 0) len := by
      intro len
      induction len with
      | zero => intro e; exact ⟨[], by simp [psiExp301]⟩
      | succ l ih =>
        intro e
        obtain ⟨ms, hms⟩ := ih (e + 1)
        have hstep1 : ∃ ic wi wj, (ic, wi, wj, decide (cutPos < e + 1), 0) ∈
            psiMoves301 0 (decide (cutPos < e)) 0 := by
          by_cases h1 : cutPos < e
          · have h2 : cutPos < e + 1 := by omega
            refine ⟨false, 0, 0, ?_⟩
            simp only [h1, h2, decide_true]; unfold psiMoves301; decide
          · by_cases h2 : cutPos < e + 1
            · refine ⟨true, 0, 0, ?_⟩
              simp only [h1, h2, decide_false, decide_true]; unfold psiMoves301; decide
            · refine ⟨false, 0, 0, ?_⟩
              simp only [h1, h2, decide_false]; unfold psiMoves301; decide
        obtain ⟨ic, wi, wj, hmv⟩ := hstep1
        refine ⟨(ic, wi, wj) :: ms, ?_⟩
        simp only [psiExp301, List.mem_flatMap, List.mem_map]
        refine ⟨(ic, wi, wj, decide (cutPos < e + 1), 0), hmv,
          ((decide (cutPos < e + 1 + l), 0), ms), hms, ?_⟩
        have ha : e + 1 + l = e + (l + 1) := by omega
        simp [ha]
    obtain ⟨moves, hmoves⟩ := hpath (nBef + nAft) pref0
    have hpIn : (decide (cutPos < pref0), 0) ∈
        (if (0 : Nat) == 0 then [(false, 0), (true, 0)]
         else [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]) := by
      cases decide (cutPos < pref0) <;> simp
    have htr := psiSeqTrans301_of_psiExp301 (nBef := nBef) (nAft := nAft) (psiMode := 0) hpIn hmoves
    rw [← hPrefStep] at htr
    exact htr
  | cutEp =>
    dsimp only [buildE1StepTrace]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hCutEq, ?_⟩
    have hpath : ∀ (len e : Nat), e + len ≤ B0 →
        ∃ moves, ((decide (cutPos < e + len), e1ProxAt B0 cutPos (e + len)), moves) ∈
          psiExp301 3 (decide (cutPos < e), e1ProxAt B0 cutPos e) len := by
      intro len
      induction len with
      | zero => intro e _; exact ⟨[], by simp [psiExp301]⟩
      | succ l ih =>
        intro e hle
        obtain ⟨ms, hms⟩ := ih (e + 1) (by omega)
        have hmv6 := e1MoveAt_mem_edgeMoves6 hB3 hCut (show e < B0 by omega)
        have hmv3 := edgeMoves6_mem_psiMoves301 hmv6
        have hnextEq : (e1MoveAt B0 cutPos e).next = e1PhaseAt B0 cutPos (e + 1) := by
          unfold e1MoveAt; split_ifs <;> rfl
        rw [hnextEq] at hmv3
        refine ⟨((e1MoveAt B0 cutPos e).isCut, (e1MoveAt B0 cutPos e).wi,
          (e1MoveAt B0 cutPos e).wj) :: ms, ?_⟩
        simp only [psiExp301, List.mem_flatMap, List.mem_map]
        refine ⟨_, hmv3, ((decide (cutPos < e + 1 + l), e1ProxAt B0 cutPos (e + 1 + l)), ms),
          hms, ?_⟩
        have ha : e + 1 + l = e + (l + 1) := by omega
        simp [ha]
    obtain ⟨moves, hmoves⟩ := hpath (nBef + nAft) pref0 (by omega)
    have hpIn : (decide (cutPos < pref0), e1ProxAt B0 cutPos pref0) ∈
        (if (3 : Nat) == 0 then [(false, 0), (true, 0)]
         else [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]) := by
      have hlt3 := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.e1ProxAt_lt_three B0 cutPos pref0
      cases decide (cutPos < pref0) <;>
        match hp : e1ProxAt B0 cutPos pref0 with
        | 0 => simp | 1 => simp | 2 => simp | _ + 3 => omega
    have htr := psiSeqTrans301_of_psiExp301 (nBef := nBef) (nAft := nAft) (psiMode := 3) hpIn hmoves
    rw [← hPrefStep] at htr
    exact htr

/-- Exact cyclic sum identity: summing `stepBndEdgeCount (word[t]) (word[(t+1)%K])`
over all `t < K` equals `word.sum` identically. -/
theorem stepBndEdgeCounts_sum_eq_word_sum (word : List Nat) (hPos : 0 < word.length) :
    ((List.range word.length).map fun t =>
      stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % word.length) 0)).sum = word.sum := by
  have hsplit : ∀ (L : List Nat) (f g : Nat → Nat),
      (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
    intro L f g
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  rw [show (fun t => stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % word.length) 0)) =
      (fun t => befEdgeCount (word.getD t 0) + aftEdgeCount (word.getD ((t + 1) % word.length) 0)) from rfl,
      hsplit]
  -- Cyclic shift invariance of `List.range K`
  have hrot : ((List.range word.length).map fun t => aftEdgeCount (word.getD ((t + 1) % word.length) 0)).sum =
      ((List.range word.length).map fun t => aftEdgeCount (word.getD t 0)).sum := by
    have hperm : ((List.range word.length).map fun t => (t + 1) % word.length).Perm
        (List.range word.length) := by
      have hK : word.length = (word.length - 1) + 1 := by omega
      have h1 : List.range word.length = List.range (word.length - 1) ++ [word.length - 1] := by
        conv_lhs => rw [hK]
        exact List.range_succ
      have h2 : List.range word.length = 0 :: (List.range (word.length - 1)).map (· + 1) := by
        conv_lhs => rw [hK]
        exact List.range_succ_eq_map
      have hmap : ((List.range (word.length - 1) ++ [word.length - 1]).map fun t => (t + 1) % word.length) =
          ((List.range (word.length - 1)).map (· + 1)) ++ [0] := by
        rw [List.map_append]
        congr 1
        · apply List.map_congr_left
          intro x hx
          have hxLt : x < word.length - 1 := List.mem_range.mp hx
          exact Nat.mod_eq_of_lt (by omega)
        · simp [show word.length - 1 + 1 = word.length by omega]
      rw [h1, hmap]
      rw [← h1, h2]
      exact List.perm_append_singleton 0 _
    have hmap2 := (hperm.map (fun idx => aftEdgeCount (word.getD idx 0))).sum_eq
    rw [List.map_map] at hmap2
    exact hmap2
  rw [hrot, ← hsplit]
  have hpoint : ∀ g : Nat, befEdgeCount g + aftEdgeCount g = g := by
    intro g; unfold befEdgeCount aftEdgeCount
    by_cases h1 : g = 1
    · subst h1; decide
    · have hb1 : (g == 1) = false := beq_false_of_ne h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 2 ≤ g <;> simp [h2] <;> omega
  have hmapEq : ((List.range word.length).map fun t =>
      befEdgeCount (word.getD t 0) + aftEdgeCount (word.getD t 0)) = word := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, hpoint, List.getD, List.getElem?_eq_getElem h2,
      Option.getD_some]
  rw [hmapEq]

/-! ### 5D. `bestMap` (`dedupStepEdges301`) Exact Domination Theorem -/

/-- Transition key used by `dedupStepEdges301` (`bestMap`). -/
@[inline] def rawEdgeKey (e : RawEdge301) : Array Int :=
  let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, _) := e
  #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
    if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0,
    Int.ofNat cba, Int.ofNat ecg]

/-- Consistency property of raw edges emitted by `buildItem301RawGraph`:
`gCur`/`gNext` are determined by `srcLocal`/`dstLocal` (via `states`), `isCut` equals
`(!srcE1Used && dstE1Used)`, and all slot indices lie within `faceBounds`/`bndBounds`. -/
def RawEdgeConsistent (states : List (Nat × Nat)) (fSize bSize : Nat) (e : RawEdge301) : Prop :=
  let (sl, dl, gc, gn, su, _, du, _, ic, _, _, _, tm) := e
  gc = (states.getD sl (0, 0)).1 ∧
  gn = (states.getD dl (0, 0)).1 ∧
  ic = (!su && du) ∧
  (∀ fi ∈ tm.1.toList, fi < fSize) ∧
  (∀ bi ∈ tm.2.1.toList, bi < bSize)

private theorem rawEdgeKey_eq_imp_sameTransMeta {states : List (Nat × Nat)} {fSize bSize : Nat}
    {e1 e2 : RawEdge301}
    (hc1 : RawEdgeConsistent states fSize bSize e1)
    (hc2 : RawEdgeConsistent states fSize bSize e2)
    (hkey : rawEdgeKey e1 = rawEdgeKey e2) :
    SameTransMeta (rawEdgeToDPTransEdge e1) (rawEdgeToDPTransEdge e2) := by
  rcases e1 with ⟨sl1, dl1, gc1, gn1, su1, sp1, du1, dp1, ic1, icp1, cba1, ecg1, tm1⟩
  rcases e2 with ⟨sl2, dl2, gc2, gn2, su2, sp2, du2, dp2, ic2, icp2, cba2, ecg2, tm2⟩
  have hget : ∀ i (hi : i < 9), (rawEdgeKey (sl1, dl1, gc1, gn1, su1, sp1, du1, dp1, ic1, icp1, cba1, ecg1, tm1))[i]'(by simp [rawEdgeKey]; omega) =
      (rawEdgeKey (sl2, dl2, gc2, gn2, su2, sp2, du2, dp2, ic2, icp2, cba2, ecg2, tm2))[i]'(by simp [rawEdgeKey]; omega) := by
    intro i hi; simp [hkey]
  have hsl : sl1 = sl2 := by have h := hget 0 (by omega); simp [rawEdgeKey] at h; exact h
  have hdl : dl1 = dl2 := by have h := hget 1 (by omega); simp [rawEdgeKey] at h; exact h
  have hsu : su1 = su2 := by
    have h := hget 2 (by omega); simp [rawEdgeKey] at h
    cases su1 <;> cases su2 <;> simp at h ⊢
  have hsp : sp1 = sp2 := by have h := hget 3 (by omega); simp [rawEdgeKey] at h; exact h
  have hdu : du1 = du2 := by
    have h := hget 4 (by omega); simp [rawEdgeKey] at h
    cases du1 <;> cases du2 <;> simp at h ⊢
  have hdp : dp1 = dp2 := by have h := hget 5 (by omega); simp [rawEdgeKey] at h; exact h
  have hicp : icp1 = icp2 := by
    have h := hget 6 (by omega); simp [rawEdgeKey] at h
    cases icp1 <;> cases icp2 <;> simp at h ⊢
  have hcba : cba1 = cba2 := by have h := hget 7 (by omega); simp [rawEdgeKey] at h; exact h
  have hecg : ecg1 = ecg2 := by have h := hget 8 (by omega); simp [rawEdgeKey] at h; exact h
  rcases hc1 with ⟨hgc1, hgn1, hic1, _, _⟩
  rcases hc2 with ⟨hgc2, hgn2, hic2, _, _⟩
  refine ⟨hsl, hdl, by dsimp [rawEdgeToDPTransEdge]; rw [hgc1, hgc2, hsl],
    by dsimp [rawEdgeToDPTransEdge]; rw [hgn1, hgn2, hdl],
    hsu, hsp, hdu, hdp, by dsimp [rawEdgeToDPTransEdge]; rw [hic1, hic2, hsu, hdu],
    hicp, hcba, hecg⟩

private theorem evalW_eq_evalTableTerm {den : Int} {faceBounds bndBounds : Array Int}
    {tm : Array Nat × Array Nat × Int}
    (hf : ∀ fi ∈ tm.1.toList, fi < faceBounds.size)
    (hb : ∀ bi ∈ tm.2.1.toList, bi < bndBounds.size) :
    evalTableTerm den faceBounds bndBounds ⟨tm.1, tm.2.1, tm.2.2⟩ =
      some ((sumBoundIdxsArr faceBounds tm.1).getD 0 +
            (sumBoundIdxsArr bndBounds tm.2.1).getD 0 +
            (if tm.2.2 == 0 then 0 else upperPiRat tm.2.2 den)) := by
  obtain ⟨fs, hfs⟩ := sumBoundIdxs_eq_some_of_lt faceBounds tm.1.toList hf
  obtain ⟨bs, hbs⟩ := sumBoundIdxs_eq_some_of_lt bndBounds tm.2.1.toList hb
  unfold evalTableTerm
  rw [sumBoundIdxsArr_eq_sumBoundIdxs, sumBoundIdxsArr_eq_sumBoundIdxs, hfs, hbs]
  rfl

/-- **Exact `bestMap` (`dedupStepEdges301`) Domination Theorem**:
every raw edge `e ∈ arr` has a dominating edge `ed ∈ dedupStepEdges301 den faceBounds bndBounds arr`
with identical transition metadata (`SameTransMeta`) and `evalTableTermsVec ... e ≤ evalTableTermsVec ... ed`. -/
theorem dedupStepEdges301_dominates {states : List (Nat × Nat)} {den : Int}
    {faceBounds bndBounds : Array Int} {arr : Array RawEdge301}
    (hCons : ∀ e ∈ arr.toList, RawEdgeConsistent states faceBounds.size bndBounds.size e) :
    ∀ e ∈ arr.toList,
      ∃ ed ∈ (dedupStepEdges301 den faceBounds bndBounds arr).toList,
        SameTransMeta (rawEdgeToDPTransEdge e) ed ∧
        ∃ w1 w2,
          evalTableTermsVec den 1 faceBounds bndBounds (rawEdgeToDPTransEdge e).tableTerms.toList = some [w1] ∧
          evalTableTermsVec den 1 faceBounds bndBounds ed.tableTerms.toList = some [w2] ∧
          w1 ≤ w2 := by
  unfold dedupStepEdges301
  dsimp only
  let evalW (tm : Array Nat × Array Nat × Int) : Int :=
    let fs := (sumBoundIdxsArr faceBounds tm.1).getD 0
    let bs := (sumBoundIdxsArr bndBounds tm.2.1).getD 0
    fs + bs + (if tm.2.2 == 0 then 0 else upperPiRat tm.2.2 den)
  let stepFn : K2Map (Array Int) (Int × DPTransEdge) → RawEdge301 → K2Map (Array Int) (Int × DPTransEdge) :=
    fun mp e =>
      let key := rawEdgeKey e
      let w := evalW e.2.2.2.2.2.2.2.2.2.2.2.2
      match mp.find? key with
      | some (oldW, _) => if w > oldW then mp.insert key (w, rawEdgeToDPTransEdge e) else mp
      | none => mp.insert key (w, rawEdgeToDPTransEdge e)
  -- Track `K2MapFullWF`, entry consistency, and domination across `arr.toList.foldl stepFn`
  have hFold : ∀ (L : List RawEdge301) (mp0 : K2Map (Array Int) (Int × DPTransEdge)),
      (∀ e ∈ L, RawEdgeConsistent states faceBounds.size bndBounds.size e) →
      K2MapFullWF mp0 →
      (∀ k w ed, mp0.find? k = some (w, ed) →
        ∃ e0, RawEdgeConsistent states faceBounds.size bndBounds.size e0 ∧
          rawEdgeKey e0 = k ∧ ed = rawEdgeToDPTransEdge e0 ∧ w = evalW e0.2.2.2.2.2.2.2.2.2.2.2.2) →
      let mp1 := L.foldl stepFn mp0
      K2MapFullWF mp1 ∧
      (∀ k w ed, mp1.find? k = some (w, ed) →
        ∃ e0, RawEdgeConsistent states faceBounds.size bndBounds.size e0 ∧
          rawEdgeKey e0 = k ∧ ed = rawEdgeToDPTransEdge e0 ∧ w = evalW e0.2.2.2.2.2.2.2.2.2.2.2.2) ∧
      (∀ k w0 ed0, mp0.find? k = some (w0, ed0) →
        ∃ w1 ed1, mp1.find? k = some (w1, ed1) ∧ w0 ≤ w1) ∧
      (∀ e ∈ L, ∃ w1 ed1, mp1.find? (rawEdgeKey e) = some (w1, ed1) ∧
        evalW e.2.2.2.2.2.2.2.2.2.2.2.2 ≤ w1) := by
    intro L
    induction L with
    | nil =>
      intro mp0 _ hwf hEnt
      exact ⟨hwf, hEnt, fun k w0 ed0 h => ⟨w0, ed0, h, le_rfl⟩, fun _ h => by cases h⟩
    | cons e rest ih =>
      intro mp0 hL hwf hEnt
      have heC := hL e List.mem_cons_self
      have hrestC : ∀ x ∈ rest, RawEdgeConsistent states faceBounds.size bndBounds.size x :=
        fun x hx => hL x (List.mem_cons_of_mem _ hx)
      let mpMid := stepFn mp0 e
      have hMid : K2MapFullWF mpMid ∧
          (∀ k w ed, mpMid.find? k = some (w, ed) →
            ∃ e0, RawEdgeConsistent states faceBounds.size bndBounds.size e0 ∧
              rawEdgeKey e0 = k ∧ ed = rawEdgeToDPTransEdge e0 ∧ w = evalW e0.2.2.2.2.2.2.2.2.2.2.2.2) ∧
          (∀ k w0 ed0, mp0.find? k = some (w0, ed0) →
            ∃ w1 ed1, mpMid.find? k = some (w1, ed1) ∧ w0 ≤ w1) ∧
          (∃ w1 ed1, mpMid.find? (rawEdgeKey e) = some (w1, ed1) ∧
            evalW e.2.2.2.2.2.2.2.2.2.2.2.2 ≤ w1) := by
        dsimp only [mpMid, stepFn]
        cases hfind : mp0.find? (rawEdgeKey e) with
        | none =>
          obtain ⟨hwf1, hself, hne⟩ := k2Map_insert_fullWF hwf (rawEdgeKey e)
            (evalW e.2.2.2.2.2.2.2.2.2.2.2.2, rawEdgeToDPTransEdge e)
          refine ⟨hwf1, ?_, ?_, ⟨_, _, hself, le_rfl⟩⟩
          · intro k w ed hf
            by_cases hk : k = rawEdgeKey e
            · subst hk; rw [hself] at hf; cases hf; exact ⟨e, heC, rfl, rfl, rfl⟩
            · rw [hne k hk] at hf; exact hEnt k w ed hf
          · intro k w0 ed0 hf0
            by_cases hk : k = rawEdgeKey e
            · subst hk; rw [hfind] at hf0; cases hf0
            · exact ⟨w0, ed0, by rw [hne k hk]; exact hf0, le_rfl⟩
        | some old =>
          rcases old with ⟨oldW, oldEd⟩
          by_cases hgt : evalW e.2.2.2.2.2.2.2.2.2.2.2.2 > oldW
          · simp only [hgt, ↓reduceIte]
            obtain ⟨hwf1, hself, hne⟩ := k2Map_insert_fullWF hwf (rawEdgeKey e)
              (evalW e.2.2.2.2.2.2.2.2.2.2.2.2, rawEdgeToDPTransEdge e)
            refine ⟨hwf1, ?_, ?_, ⟨_, _, hself, le_rfl⟩⟩
            · intro k w ed hf
              by_cases hk : k = rawEdgeKey e
              · subst hk; rw [hself] at hf; cases hf; exact ⟨e, heC, rfl, rfl, rfl⟩
              · rw [hne k hk] at hf; exact hEnt k w ed hf
            · intro k w0 ed0 hf0
              by_cases hk : k = rawEdgeKey e
              · subst hk; rw [hfind] at hf0; cases hf0
                exact ⟨_, _, hself, le_of_lt hgt⟩
              · exact ⟨w0, ed0, by rw [hne k hk]; exact hf0, le_rfl⟩
          · simp only [hgt, ↓reduceIte]
            exact ⟨hwf, hEnt, fun k w0 ed0 hf0 => ⟨w0, ed0, hf0, le_rfl⟩,
              ⟨oldW, oldEd, hfind, by omega⟩⟩
      obtain ⟨h1WF, h1Ent, h1Mono, h1Self⟩ := hMid
      obtain ⟨h2WF, h2Ent, h2Mono, h2Rest⟩ := ih mpMid hrestC h1WF h1Ent
      refine ⟨h2WF, h2Ent, ?_, ?_⟩
      · intro k w0 ed0 hf0
        obtain ⟨wm, edm, hfm, h0m⟩ := h1Mono k w0 ed0 hf0
        obtain ⟨w2, ed2, hf2, hm2⟩ := h2Mono k wm edm hfm
        exact ⟨w2, ed2, hf2, le_trans h0m hm2⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hrm
        · obtain ⟨wm, edm, hfm, hle1⟩ := h1Self
          obtain ⟨w2, ed2, hf2, hle2⟩ := h2Mono (rawEdgeKey x) wm edm hfm
          exact ⟨w2, ed2, hf2, le_trans hle1 hle2⟩
        · exact h2Rest x hrm
  -- Extract bucket membership into the output array
  have hBktCollect : ∀ (L : List (Option (Array Int × (Int × DPTransEdge))))
      (acc : Array DPTransEdge),
      ∀ k w ed, some (k, (w, ed)) ∈ L →
        ed ∈ (L.foldl (fun a ent => match ent with | some (_, (_, e)) => a.push e | none => a) acc).toList := by
    intro L
    have hPres : ∀ (L' : List (Option (Array Int × (Int × DPTransEdge))))
        (acc' : Array DPTransEdge) (x : DPTransEdge),
        x ∈ acc'.toList →
        x ∈ (L'.foldl (fun a ent => match ent with | some (_, (_, e)) => a.push e | none => a) acc').toList := by
      intro L'
      induction L' with
      | nil => intro _ _ hx; exact hx
      | cons ent rs ihr =>
        intro acc' x hx
        cases ent with
        | none => exact ihr acc' x hx
        | some kv =>
          rcases kv with ⟨_, _, e⟩
          exact ihr (acc'.push e) x (by simp [hx])
    induction L with
    | nil => intro _ _ _ _ h; cases h
    | cons ent rest ih =>
      intro acc k w ed hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hrm
      · exact hPres rest (acc.push ed) ed (by simp)
      · cases ent with
        | none => exact ih acc k w ed hrm
        | some kv => rcases kv with ⟨_, _, e⟩; exact ih (acc.push e) k w ed hrm
  have hEmptyEnt : ∀ k w ed,
      (K2Map.empty (α := Array Int) (β := Int × DPTransEdge) (max 64 arr.size)).find? k = some (w, ed) →
      ∃ e0, RawEdgeConsistent states faceBounds.size bndBounds.size e0 ∧
        rawEdgeKey e0 = k ∧ ed = rawEdgeToDPTransEdge e0 ∧ w = evalW e0.2.2.2.2.2.2.2.2.2.2.2.2 := by
    intro k w ed hf
    have h := (k2Map_find?_eq_some_iff (k2Map_empty_fullWF (max 64 arr.size)) k (w, ed)).mp hf
    rcases h with ⟨i, hi, hbi⟩
    simp only [K2Map.empty, Array.getElem_replicate] at hbi; cases hbi
  obtain ⟨hFinalWF, hFinalEnt, _, hFinalDom⟩ :=
    hFold arr.toList (K2Map.empty (max 64 arr.size)) hCons (k2Map_empty_fullWF _) hEmptyEnt
  intro e he
  have hfoldEq : arr.foldl (fun (mp : K2Map (Array Int) (Int × DPTransEdge)) e =>
      let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, tm) := e
      let key : Array Int := #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
                               if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0,
                               Int.ofNat cba, Int.ofNat ecg]
      let w := (sumBoundIdxsArr faceBounds tm.1).getD 0 +
               (sumBoundIdxsArr bndBounds tm.2.1).getD 0 +
               (if tm.2.2 == 0 then 0 else upperPiRat tm.2.2 den)
      match mp.find? key with
      | some (oldW, _) => if w > oldW then mp.insert key (w, rawEdgeToDPTransEdge e) else mp
      | none => mp.insert key (w, rawEdgeToDPTransEdge e)) (K2Map.empty (max 64 arr.size)) =
    arr.toList.foldl stepFn (K2Map.empty (max 64 arr.size)) := by
    rw [← Array.foldl_toList]; rfl
  obtain ⟨w2, ed2, hfind2, hle⟩ := hFinalDom e he
  obtain ⟨e0, he0C, hkeyEq, rfl, rfl⟩ := hFinalEnt (rawEdgeKey e) w2 ed2 hfind2
  obtain ⟨bi, hbiLt, hbiEq⟩ := (k2Map_find?_eq_some_iff hFinalWF (rawEdgeKey e) _).mp hfind2
  have hmemOut : rawEdgeToDPTransEdge e0 ∈
      ((arr.toList.foldl stepFn (K2Map.empty (max 64 arr.size))).buckets.foldl
        (fun acc ent => match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]).toList := by
    rw [← Array.foldl_toList]
    have hmemL : some (rawEdgeKey e, (evalW e0.2.2.2.2.2.2.2.2.2.2.2.2, rawEdgeToDPTransEdge e0)) ∈
        (arr.toList.foldl stepFn (K2Map.empty (max 64 arr.size))).buckets.toList := by
      rw [Array.mem_toList_iff, ← hbiEq]
      exact Array.getElem_mem hbiLt
    exact hBktCollect _ #[] _ _ _ hmemL
  refine ⟨rawEdgeToDPTransEdge e0, by rw [hfoldEq]; exact hmemOut,
    rawEdgeKey_eq_imp_sameTransMeta (hCons e he) he0C hkeyEq.symm,
    evalW e.2.2.2.2.2.2.2.2.2.2.2.2, evalW e0.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_, hle⟩
  · have hev := evalW_eq_evalTableTerm (den := den) (hCons e he).2.2.2.1 (hCons e he).2.2.2.2
    simp [evalTableTermsVec, evalTableTermsVec.go, rawEdgeToDPTransEdge, evalW, hev]
  · have hev := evalW_eq_evalTableTerm (den := den) he0C.2.2.2.1 he0C.2.2.2.2
    simp [evalTableTermsVec, evalTableTermsVec.go, rawEdgeToDPTransEdge, evalW, hev]

/-! ## Section 6: Raw Graph Completeness, Materialized `FixedSkeletonDPCert` & Payload Exclusion -/

/-! ### 6A. Skeleton Ear Well-Formedness & `buildItem301RawGraph` Consistency + Completeness -/

/-- Computable duplicate-free check on a `List Nat`. -/
def listNoDupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNoDupBool xs

theorem listNoDupBool_iff : ∀ L : List Nat, listNoDupBool L = true ↔ L.Nodup
  | [] => by simp [listNoDupBool]
  | x :: xs => by
    simp only [listNoDupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.nodup_cons]
    exact and_congr Iff.rfl (listNoDupBool_iff xs)

/-- Computable structural well-formedness of `sk.ears` with respect to `cert`:
every ear `(rep, fu, fm, fv)` has `fm < sk.K`, `fu = (fm + K - 1) % K`, `fv = (fm + 1) % K`,
distinct `fm`s, `fu, fv ∉ earFm`, and `cert.c2Flag = 0` whenever `sk.ears` is non-empty.
Automatically `true` whenever `sk.ears.isEmpty` (`cSS = 0` and all `c2 = 1` items). -/
def skel301WellFormed (cert : K301FullCert) (sk : Skel301) : Bool :=
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  (cert.c2Flag == 0 || sk.ears.isEmpty) &&
  listNoDupBool meta_.earFm &&
  meta_.ears.all fun (_, fu, fm, fv) =>
    fm < K &&
    fu == (fm + K - 1) % K &&
    fv == (fm + 1) % K &&
    !meta_.earFm.contains fu &&
    !meta_.earFm.contains fv

theorem skel301WellFormed_of_noEars (cert : K301FullCert) (sk : Skel301)
    (h : sk.ears.isEmpty = true) : skel301WellFormed cert sk = true := by
  have hem : sk.ears = #[] := Array.isEmpty_iff.mp h
  unfold skel301WellFormed mkSkelMeta301
  simp [hem, listNoDupBool]

/-- Exact characterization of `k301ValidCapStep`: equivalent to a valid 3-step chain
`sc → sA → sB → sn` through tip states `sA, sB` with `gLo ≤ sA.1, sB.1 ≤ gMaxTip`. -/
theorem k301ValidCapStep_iff {gLo gMaxTip : Nat} {sc sn : K301LocalState} {capBAdd : Nat} :
    k301ValidCapStep gLo gMaxTip sc sn capBAdd = true ↔
      ∃ sA sB : K301LocalState,
        gLo ≤ sA.1 ∧ k301ValidState gMaxTip sA = true ∧
        gLo ≤ sB.1 ∧ k301ValidState gMaxTip sB = true ∧
        sA.1 + sB.1 = capBAdd ∧
        k301ValidStep sc sA = true ∧ k301ValidStep sA sB = true ∧ k301ValidStep sB sn = true := by
  let allTips : List K301LocalState :=
    (List.range (gMaxTip + 1)).flatMap fun g =>
      if g < gLo then []
      else if g == 0 || g == 1 then (List.range 4).map fun t => (g, t)
      else [(g, 0)]
  have hTipMem : ∀ s : K301LocalState, s ∈ allTips ↔ gLo ≤ s.1 ∧ k301ValidState gMaxTip s = true := by
    intro s
    rcases s with ⟨g, t⟩
    dsimp only [allTips, k301ValidState]
    simp only [List.mem_flatMap, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨g', hg', hmem⟩
      by_cases hlt : g' < gLo
      · simp [hlt] at hmem
      · simp only [hlt, ↓reduceIte] at hmem
        by_cases h01 : (g' == 0 || g' == 1) = true
        · simp only [h01, ↓reduceIte, List.mem_map, List.mem_range, Prod.mk.injEq] at hmem
          rcases hmem with ⟨t', ht', rfl, rfl⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at h01
          rcases h01 with rfl | rfl
          · exact ⟨by omega, Nat.zero_le _, by simp [ht']⟩
          · exact ⟨by omega, by omega, by simp [ht']⟩
        · have h01f : (g' == 0 || g' == 1) = false := Bool.eq_false_iff.mpr h01
          simp only [h01f, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          simp only [Bool.or_eq_false_iff] at h01f
          exact ⟨by omega, by omega, by simp [h01f.1, h01f.2]⟩
    · rintro ⟨hlo, hhi, htag⟩
      refine ⟨g, by omega, ?_⟩
      simp only [show ¬(g < gLo) by omega, ↓reduceIte]
      by_cases hg0 : g = 0
      · subst hg0
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.mem_map, List.mem_range,
          Prod.mk.injEq, true_and]
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at htag
        exact ⟨t, htag, rfl⟩
      · by_cases hg1 : g = 1
        · subst hg1
          have h10 : ((1 : Nat) == 0) = false := rfl
          simp only [h10, beq_self_eq_true, Bool.false_or, ↓reduceIte, List.mem_map, List.mem_range,
            Prod.mk.injEq, true_and]
          simp only [h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq] at htag
          exact ⟨t, htag, rfl⟩
        · have hb0 : (g == 0) = false := beq_false_of_ne hg0
          have hb1 : (g == 1) = false := beq_false_of_ne hg1
          simp only [hb0, hb1, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
            Prod.mk.injEq, true_and]
          simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at htag
          exact htag
  unfold k301ValidCapStep
  change (allTips.any fun sA => k301ValidStep sc sA &&
    allTips.any fun sB => sA.1 + sB.1 == capBAdd && k301ValidStep sA sB && k301ValidStep sB sn) = true ↔ _
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, hTipMem]
  constructor
  · rintro ⟨sA, ⟨h1, h2⟩, hscA, sB, ⟨h3, h4⟩, ⟨hsum, hAB⟩, hBn⟩
    exact ⟨sA, sB, h1, h2, h3, h4, hsum, hscA, hAB, hBn⟩
  · rintro ⟨sA, sB, h1, h2, h3, h4, hsum, hscA, hAB, hBn⟩
    exact ⟨sA, ⟨h1, h2⟩, hscA, sB, ⟨h3, h4⟩, ⟨hsum, hAB⟩, hBn⟩

private theorem k301ValidState_mono {g1 g2 : Nat} {s : K301LocalState} (hle : g1 ≤ g2)
    (h : k301ValidState g1 s = true) : k301ValidState g2 s = true := by
  unfold k301ValidState at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨le_trans h.1 hle, h.2⟩

private theorem rawEdgeConsistent_mono {states : List (Nat × Nat)} {f1 f2 b1 b2 : Nat}
    {e : RawEdge301} (hf : f1 ≤ f2) (hb : b1 ≤ b2)
    (hc : RawEdgeConsistent states f1 b1 e) : RawEdgeConsistent states f2 b2 e :=
  ⟨hc.1, hc.2.1, hc.2.2.1,
   fun fi hfi => lt_of_lt_of_le (hc.2.2.2.1 fi hfi) hf,
   fun bi hbi => lt_of_lt_of_le (hc.2.2.2.2 bi hbi) hb⟩

private theorem scIdx_getD_states {modeId gMaxAll : Nat}
    {s : K301LocalState} (hmem : s ∈ d3States modeId gMaxAll) :
    let idx := match (d3States modeId gMaxAll).findIdx? (· == s) with | some k => k | none => 0
    ((d3States modeId gMaxAll).getD idx (0, 0)).1 = s.1 := by
  have hex : ∃ idx, (d3States modeId gMaxAll).findIdx? (· == s) = some idx := by
    cases hf : (d3States modeId gMaxAll).findIdx? (· == s) with
    | some k => exact ⟨k, rfl⟩
    | none =>
      exfalso
      have hnone := List.findIdx?_eq_none_iff.mp hf s hmem
      simp at hnone
  obtain ⟨idx, hidx⟩ := hex
  obtain ⟨hlt, hget, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  have hEq : (d3States modeId gMaxAll)[idx]'hlt = s := by simpa using hget
  dsimp only
  rw [hidx, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, hEq]

private theorem d3NextStates_sub {modeId gMaxAll : Nat} (hm : modeId = 1 ∨ modeId = 3)
    {sc sn : K301LocalState} (hmem : sn ∈ d3NextStates modeId gMaxAll sc) :
    sn ∈ d3States modeId gMaxAll := by
  have hm2 : (modeId == 2) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  have hm0 : (modeId == 0) = false := beq_false_of_ne (by rcases hm with rfl | rfl <;> omega)
  unfold d3NextStates at hmem
  simp only [hm2, hm0, Bool.false_eq_true, ↓reduceIte] at hmem
  split at hmem <;> exact (List.mem_filter.mp hmem).1

/-! Step lemmas for `buildCapEdges301` and `buildItem301RawGraph`. -/

private theorem capSnStep_one (cert : K301FullCert) (meta_ : SkelMeta301) (allow : Nat → Nat → Bool)
    (pCur pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (vsi dvj : V301) (rs ls : Bool) (diag : Nat) (sA_ sB_ : Nat × Nat) (vA vB : V301)
    (l1Tm l2Tm : Array Nat × Array Nat × Int) (vAbPay : Int)
    (gMaxAll : Nat) (hscMem : sc ∈ d3States cert.modeId gMaxAll)
    (sn : Nat × Nat) (hsnMem : sn ∈ d3States cert.modeId gMaxAll) (hall : allow pNxt sn.1 = true)
    (ec0 : List RawEdge301) (s0 : TermBuilder301)
    (h0 : TermBuilderWF s0) (hb : TermIdxsInBounds s0 baseSdd)
    (hl1 : TermIdxsInBounds s0 l1Tm) (hl2 : TermIdxsInBounds s0 l2Tm)
    (hec : ∀ e ∈ ec0, RawEdgeConsistent (d3States cert.modeId gMaxAll) s0.fList.size s0.bList.size e) :
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    let mid := capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn
    TermBuilderWF mid.2 ∧ TermBuilderExtends s0 mid.2 ∧
    (∀ e ∈ ec0, e ∈ mid.1) ∧
    (∀ e ∈ mid.1, RawEdgeConsistent states mid.2.fList.size mid.2.bList.size e) ∧
    ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ mid.1 := by
  intro states scIdx
  unfold capSnStep
  simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set vsn := meta_.sv pNxt sn.1
  set res6 := evalLinkStep301 meta_ s0 0 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6 true true false 2 3 2 0 false true true
  have h6 := evalLinkStep301_wf_and_seqs meta_ s0 0 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6 true true false 2 3 2 0 false true true h0
  set l3Tm := match res6.1.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
  have hl3 : TermIdxsInBounds res6.2 l3Tm := by
    dsimp only [l3Tm]
    cases hhd : res6.1 with
    | nil => exact termIdxsInBounds_empty _ 0
    | cons e _ => exact h6.2.2.1 e (by rw [hhd]; exact List.mem_cons_self)
  set res7 := res6.2.evalF vsi vsn dvj
    2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD pCur 0) false 0 0
    2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD pCur 0)
    2 6 vsi vsn 0
  have h7 := evalF_wf h6.1 vsi vsn dvj
    2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD pCur 0) false 0 0
    2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD pCur 0)
    2 6 vsi vsn 0
  set res8 : (Array Nat × Array Nat × Int) × TermBuilder301 :=
    if diag == 0 then
      let (t1, sa) := res7.2.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0
      let (t2, sb) := sa.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0
      (mergeTerm t1 t2, sb)
    else
      let (t1, sa) := res7.2.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0
      let (t2, sb) := sa.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0
      (mergeTerm t1 t2, sb)
  have h8 : TermBuilderWF res8.2 ∧ TermBuilderExtends res7.2 res8.2 ∧ TermIdxsInBounds res8.2 res8.1 := by
    dsimp only [res8]
    by_cases hd0 : (diag == 0) = true
    · simp only [hd0, ↓reduceIte]
      have ha := evalF_wf h7.1 vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0
      have hb' := evalF_wf ha.1 vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0
      exact ⟨hb'.1, termBuilderExtends_trans ha.2.1 hb'.2.1,
        termIdxsInBounds_merge (termIdxsInBounds_mono hb'.2.1 ha.2.2.2) hb'.2.2.2⟩
    · have hd0f : (diag == 0) = false := Bool.eq_false_iff.mpr hd0
      simp only [hd0f, Bool.false_eq_true, ↓reduceIte]
      have ha := evalF_wf h7.1 vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0
      have hb' := evalF_wf ha.1 vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0
      exact ⟨hb'.1, termBuilderExtends_trans ha.2.1 hb'.2.1,
        termIdxsInBounds_merge (termIdxsInBounds_mono hb'.2.1 ha.2.2.2) hb'.2.2.2⟩
  have hext67 := termBuilderExtends_trans h6.2.1 h7.2.1
  have hext08 := termBuilderExtends_trans hext67 h8.2.1
  have hext68 := termBuilderExtends_trans h7.2.1 h8.2.1
  set tot := mergeTerm (mergeTerm (mergeTerm baseSdd res7.1) res8.1)
    (mergeTerm (mergeTerm l1Tm l2Tm) (mergeTerm l3Tm (#[], #[], vAbPay)))
  have htot : TermIdxsInBounds res8.2 tot :=
    termIdxsInBounds_merge
      (termIdxsInBounds_merge
        (termIdxsInBounds_merge (termIdxsInBounds_mono hext08 hb) (termIdxsInBounds_mono h8.2.1 h7.2.2.2))
        h8.2.2)
      (termIdxsInBounds_merge
        (termIdxsInBounds_merge (termIdxsInBounds_mono hext08 hl1) (termIdxsInBounds_mono hext08 hl2))
        (termIdxsInBounds_merge (termIdxsInBounds_mono hext68 hl3) (termIdxsInBounds_empty _ _)))
  have hnewC : RawEdgeConsistent states res8.2.fList.size res8.2.bList.size
      (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) :=
    ⟨(scIdx_getD_states hscMem).symm, (scIdx_getD_states hsnMem).symm, rfl, htot.1, htot.2⟩
  refine ⟨h8.1, hext08, fun e he => List.mem_cons_of_mem _ he, ?_, ⟨tot, List.mem_cons_self⟩⟩
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl | hr
  · exact hnewC
  · exact rawEdgeConsistent_mono hext08.fLe hext08.bLe (hec e hr)

private theorem capSnStep_wf (cert : K301FullCert) (meta_ : SkelMeta301) (allow : Nat → Nat → Bool)
    (pCur pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (vsi dvj : V301) (rs ls : Bool) (diag : Nat) (sA_ sB_ : Nat × Nat) (vA vB : V301)
    (l1Tm l2Tm : Array Nat × Array Nat × Int) (vAbPay : Int)
    (gMaxAll : Nat) (hscMem : sc ∈ d3States cert.modeId gMaxAll) :
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    ∀ (Lsn : List (Nat × Nat)) (ec0 : List RawEdge301) (s0 : TermBuilder301),
      (∀ sn ∈ Lsn, sn ∈ states) → TermBuilderWF s0 →
      TermIdxsInBounds s0 baseSdd → TermIdxsInBounds s0 l1Tm → TermIdxsInBounds s0 l2Tm →
      (∀ e ∈ ec0, RawEdgeConsistent states s0.fList.size s0.bList.size e) →
      let out := Lsn.foldl (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay) (ec0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ e ∈ ec0, e ∈ out.1) ∧
      (∀ e ∈ out.1, RawEdgeConsistent states out.2.fList.size out.2.bList.size e) ∧
      (∀ sn ∈ Lsn, allow pNxt sn.1 = true →
        ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1) := by
  intro states scIdx Lsn
  induction Lsn with
  | nil =>
    intro ec0 s0 _ h0 _ _ _ hec
    exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, hec, fun _ h => by cases h⟩
  | cons sn rest ih =>
    intro ec0 s0 hL h0 hb hl1 hl2 hec
    have hsnMem := hL sn List.mem_cons_self
    have hrestL : ∀ x ∈ rest, x ∈ states := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    dsimp only [List.foldl_cons]
    by_cases hall : allow pNxt sn.1 = true
    · have hmid := capSnStep_one cert meta_ allow pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm
        vAbPay gMaxAll hscMem sn hsnMem hall ec0 s0 h0 hb hl1 hl2 hec
      change TermBuilderWF (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn).2 ∧
        TermBuilderExtends s0 (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn).2 ∧
        (∀ e ∈ ec0, e ∈ (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn).1) ∧
        (∀ e ∈ (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn).1,
          RawEdgeConsistent states (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn).2.fList.size
            (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn).2.bList.size e) ∧
        ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈
          (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn).1 at hmid
      generalize hMidEq : capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn = mid at hmid ⊢
      rcases mid with ⟨ecMid, sMid⟩
      have hrec := ih ecMid sMid hrestL hmid.1 (termIdxsInBounds_mono hmid.2.1 hb)
        (termIdxsInBounds_mono hmid.2.1 hl1) (termIdxsInBounds_mono hmid.2.1 hl2) hmid.2.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hmid.2.1 hrec.2.1,
        fun e he => hrec.2.2.1 e (hmid.2.2.1 e he), hrec.2.2.2.1, ?_⟩
      intro sn' hsn' ha'
      simp only [List.mem_cons] at hsn'
      rcases hsn' with rfl | hrm
      · obtain ⟨tot, htot⟩ := hmid.2.2.2.2
        exact ⟨tot, hrec.2.2.1 _ htot⟩
      · exact hrec.2.2.2.2 sn' hrm ha'
    · have hallf : allow pNxt sn.1 = false := Bool.eq_false_iff.mpr hall
      have hstep : capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm vAbPay (ec0, s0) sn = (ec0, s0) := by
        unfold capSnStep; simp only [hallf, Bool.not_false, ↓reduceIte]
      rw [hstep]
      have hrec := ih ec0 s0 hrestL h0 hb hl1 hl2 hec
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro sn' hsn' ha'
      simp only [List.mem_cons] at hsn'
      rcases hsn' with rfl | hrm
      · rw [hallf] at ha'; exact Bool.noConfusion ha'
      · exact hrec.2.2.2.2 sn' hrm ha'

private theorem capSBStep_wf (cert : K301FullCert) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool)
    (pCur pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (vsi dvj : V301) (rs ls : Bool) (diag : Nat) (sA_ : Nat × Nat) (vA : V301)
    (l1Tm : Array Nat × Array Nat × Int)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) (hscMem : sc ∈ d3States cert.modeId gMaxAll) :
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    ∀ (LsB : List (Nat × Nat)) (ec0 : List RawEdge301) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermIdxsInBounds s0 baseSdd → TermIdxsInBounds s0 l1Tm →
      (∀ e ∈ ec0, RawEdgeConsistent states s0.fList.size s0.bList.size e) →
      let out := LsB.foldl (capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm) (ec0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ e ∈ ec0, e ∈ out.1) ∧
      (∀ e ∈ out.1, RawEdgeConsistent states out.2.fList.size out.2.bList.size e) ∧
      (∀ sB_ ∈ LsB, gLo ≤ sB_.1 → sB_.1 ≤ cert.gmt →
        ∀ sn ∈ d3NextStates cert.modeId gMaxAll sB_, allow pNxt sn.1 = true →
          ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1) := by
  intro states scIdx LsB
  induction LsB with
  | nil =>
    intro ec0 s0 h0 _ _ hec
    exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, hec, fun _ h => by cases h⟩
  | cons sB_ rest ih =>
    intro ec0 s0 h0 hb hl1 hec
    simp only [List.foldl_cons]
    by_cases hbad : (decide (sB_.1 < gLo) || decide (cert.gmt < sB_.1)) = true
    · have hstep : capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm (ec0, s0) sB_ = (ec0, s0) := by
        unfold capSBStep; simp only [hbad, ↓reduceIte]
      rw [hstep]
      have hrec := ih ec0 s0 h0 hb hl1 hec
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro sB' hsB' hlo hhi sn hsn hall
      simp only [List.mem_cons] at hsB'
      rcases hsB' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      · exact hrec.2.2.2.2 sB' hrm hlo hhi sn hsn hall
    · have hbadf : (decide (sB_.1 < gLo) || decide (cert.gmt < sB_.1)) = false := Bool.eq_false_iff.mpr hbad
      set vB := meta_.svCap 2 sB_.1 diag
      set res4 := evalLinkStep301 meta_ s0 0 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false
      set l2Tm := match res4.1.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
      have hstep : capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm (ec0, s0) sB_ =
          (d3NextStates cert.modeId gMaxAll sB_).foldl
            (capSnStep cert meta_ allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm (-2 * tb.pv vA - 2 * tb.pv vB))
            (ec0, res4.2) := by
        unfold capSBStep; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hstep]
      have h4 := evalLinkStep301_wf_and_seqs meta_ s0 0 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false h0
      have hl2 : TermIdxsInBounds res4.2 l2Tm := by
        dsimp only [l2Tm]
        cases hhd : res4.1 with
        | nil => exact termIdxsInBounds_empty _ 0
        | cons e _ => exact h4.2.2.1 e (by rw [hhd]; exact List.mem_cons_self)
      have hSn := capSnStep_wf cert meta_ allow pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ sB_ vA vB l1Tm l2Tm
        (-2 * tb.pv vA - 2 * tb.pv vB) gMaxAll hscMem
        (d3NextStates cert.modeId gMaxAll sB_) ec0 res4.2 (fun sn hsn => d3NextStates_sub hm hsn)
        h4.1 (termIdxsInBounds_mono h4.2.1 hb) (termIdxsInBounds_mono h4.2.1 hl1) hl2
        (fun e he => rawEdgeConsistent_mono h4.2.1.fLe h4.2.1.bLe (hec e he))
      have hextMid := termBuilderExtends_trans h4.2.1 hSn.2.1
      have hrec := ih _ _ hSn.1 (termIdxsInBounds_mono hextMid hb)
        (termIdxsInBounds_mono hextMid hl1) hSn.2.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hextMid hrec.2.1,
        fun e he => hrec.2.2.1 e (hSn.2.2.1 e he), hrec.2.2.2.1, ?_⟩
      intro sB' hsB' hlo hhi sn hsn hall
      simp only [List.mem_cons] at hsB'
      rcases hsB' with rfl | hrm
      · obtain ⟨tot, htot⟩ := hSn.2.2.2.2 sn hsn hall
        exact ⟨tot, hrec.2.2.1 _ htot⟩
      · exact hrec.2.2.2.2 sB' hrm hlo hhi sn hsn hall

private theorem capSAStep_wf (cert : K301FullCert) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool)
    (pCur pPrev pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (vsi dvj : V301) (rs ls : Bool) (diag : Nat)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) (hscMem : sc ∈ d3States cert.modeId gMaxAll) :
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    ∀ (LsA : List (Nat × Nat)) (ec0 : List RawEdge301) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermIdxsInBounds s0 baseSdd →
      (∀ e ∈ ec0, RawEdgeConsistent states s0.fList.size s0.bList.size e) →
      let out := LsA.foldl (capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd vsi dvj rs ls diag) (ec0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ e ∈ ec0, e ∈ out.1) ∧
      (∀ e ∈ out.1, RawEdgeConsistent states out.2.fList.size out.2.bList.size e) ∧
      (∀ sA_ ∈ LsA, gLo ≤ sA_.1 → sA_.1 ≤ cert.gmt →
        ∀ sB_ ∈ d3NextStates cert.modeId gMaxAll sA_, gLo ≤ sB_.1 → sB_.1 ≤ cert.gmt →
          ∀ sn ∈ d3NextStates cert.modeId gMaxAll sB_, allow pNxt sn.1 = true →
            ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA_.1 + sB_.1, 0, tot) ∈ out.1) := by
  intro states scIdx LsA
  induction LsA with
  | nil =>
    intro ec0 s0 h0 _ hec
    exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, hec, fun _ h => by cases h⟩
  | cons sA_ rest ih =>
    intro ec0 s0 h0 hb hec
    simp only [List.foldl_cons]
    by_cases hbad : (decide (sA_.1 < gLo) || decide (cert.gmt < sA_.1)) = true
    · have hstep : capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd vsi dvj rs ls diag (ec0, s0) sA_ = (ec0, s0) := by
        unfold capSAStep; simp only [hbad, ↓reduceIte]
      rw [hstep]
      have hrec := ih ec0 s0 h0 hb hec
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro sA' hsA' hlo hhi sB' hsB' hloB hhiB sn hsn hall
      simp only [List.mem_cons] at hsA'
      rcases hsA' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      · exact hrec.2.2.2.2 sA' hrm hlo hhi sB' hsB' hloB hhiB sn hsn hall
    · have hbadf : (decide (sA_.1 < gLo) || decide (cert.gmt < sA_.1)) = false := Bool.eq_false_iff.mpr hbad
      set vA := meta_.svCap 1 sA_.1 diag
      set res2 := evalLinkStep301 meta_ s0 0 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false
      set l1Tm := match res2.1.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
      have hstep : capSAStep cert meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd vsi dvj rs ls diag (ec0, s0) sA_ =
          (d3NextStates cert.modeId gMaxAll sA_).foldl
            (capSBStep cert meta_ tb gLo gMaxAll allow scIdx pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm)
            (ec0, res2.2) := by
        unfold capSAStep; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hstep]
      have h2 := evalLinkStep301_wf_and_seqs meta_ s0 0 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false h0
      have hl1 : TermIdxsInBounds res2.2 l1Tm := by
        dsimp only [l1Tm]
        cases hhd : res2.1 with
        | nil => exact termIdxsInBounds_empty _ 0
        | cons e _ => exact h2.2.2.1 e (by rw [hhd]; exact List.mem_cons_self)
      have hSB := capSBStep_wf cert meta_ tb gLo gMaxAll allow pCur pNxt sc baseSdd vsi dvj rs ls diag sA_ vA l1Tm
        hm hscMem (d3NextStates cert.modeId gMaxAll sA_) ec0 res2.2
        h2.1 (termIdxsInBounds_mono h2.2.1 hb) hl1
        (fun e he => rawEdgeConsistent_mono h2.2.1.fLe h2.2.1.bLe (hec e he))
      have hextMid := termBuilderExtends_trans h2.2.1 hSB.2.1
      have hrec := ih _ _ hSB.1 (termIdxsInBounds_mono hextMid hb) hSB.2.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hextMid hrec.2.1,
        fun e he => hrec.2.2.1 e (hSB.2.2.1 e he), hrec.2.2.2.1, ?_⟩
      intro sA' hsA' hlo hhi sB' hsB' hloB hhiB sn hsn hall
      simp only [List.mem_cons] at hsA'
      rcases hsA' with rfl | hrm
      · obtain ⟨tot, htot⟩ := hSB.2.2.2.2 sB' hsB' hloB hhiB sn hsn hall
        exact ⟨tot, hrec.2.2.1 _ htot⟩
      · exact hrec.2.2.2.2 sA' hrm hlo hhi sB' hsB' hloB hhiB sn hsn hall

/-- Consistency & completeness of `buildCapEdges301`:
preserves `TermBuilderWF`, `TermBuilderExtends`, `RawEdgeConsistent`, preserves all
existing edges, and emits a cap edge for every valid `(diag, sA, sB, sn)` triple. -/
theorem buildCapEdges301_wf_and_complete
    (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo : Nat) (allow : Nat → Nat → Bool)
    (pCur pPrev pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (esIn : List RawEdge301) (sIn : TermBuilder301)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3)
    (hscMem : sc ∈ d3States cert.modeId (max cert.gmc cert.gmt))
    (hwf : TermBuilderWF sIn) (hbase : TermIdxsInBounds sIn baseSdd)
    (hesIn : ∀ e ∈ esIn, RawEdgeConsistent (d3States cert.modeId (max cert.gmc cert.gmt))
      sIn.fList.size sIn.bList.size e) :
    let gMaxAll := max cert.gmc cert.gmt
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    let res := buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd esIn sIn
    TermBuilderWF res.2 ∧
    TermBuilderExtends sIn res.2 ∧
    (∀ e ∈ esIn, e ∈ res.1) ∧
    (∀ e ∈ res.1, RawEdgeConsistent states res.2.fList.size res.2.bList.size e) ∧
    (∀ diag sA sB sn,
      diag ∈ ([0, 1] : List Nat) →
      sA ∈ d3NextStates cert.modeId gMaxAll sc →
      gLo ≤ sA.1 → sA.1 ≤ cert.gmt →
      sB ∈ d3NextStates cert.modeId gMaxAll sA →
      gLo ≤ sB.1 → sB.1 ≤ cert.gmt →
      sn ∈ d3NextStates cert.modeId gMaxAll sB →
      allow pNxt sn.1 = true →
      ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA.1 + sB.1, 0, tot) ∈ res.1) := by
  set gMaxAll := max cert.gmc cert.gmt
  set states := d3States cert.modeId gMaxAll
  set scIdx : Nat × Nat → Nat := fun s => match states.findIdx? (· == s) with | some k => k | none => 0
  set vsi := meta_.sv pCur sc.1
  set dvj := meta_.dv.getD (sk.dssDeep.getD pCur 0) default
  set rs := sk.dssRightIsSdd.getD pCur false
  set ls := sk.dssLeftIsSdd.getD pCur false
  unfold buildCapEdges301
  dsimp only [List.foldl_cons, List.foldl_nil]
  have hD0 := capSAStep_wf cert meta_ tb gLo gMaxAll allow pCur pPrev pNxt sc baseSdd vsi dvj rs ls 0
    hm hscMem (d3NextStates cert.modeId gMaxAll sc) esIn sIn hwf hbase hesIn
  have hD1 := capSAStep_wf cert meta_ tb gLo gMaxAll allow pCur pPrev pNxt sc baseSdd vsi dvj rs ls 1
    hm hscMem (d3NextStates cert.modeId gMaxAll sc) _ _ hD0.1
    (termIdxsInBounds_mono hD0.2.1 hbase) hD0.2.2.2.1
  refine ⟨hD1.1, termBuilderExtends_trans hD0.2.1 hD1.2.1,
    fun e he => hD1.2.2.1 e (hD0.2.2.1 e he), hD1.2.2.2.1, ?_⟩
  intro diag sA sB sn hdiag hsA hloA hhiA hsB hloB hhiB hsn hall
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdiag
  rcases hdiag with rfl | rfl
  · obtain ⟨tot, htot⟩ := hD0.2.2.2.2 sA hsA hloA hhiA sB hsB hloB hhiB sn hsn hall
    exact ⟨tot, hD1.2.2.1 _ htot⟩
  · exact hD1.2.2.2.2 sA hsA hloA hhiA sB hsB hloB hhiB sn hsn hall

private theorem dddStep301_wf (meta_ : SkelMeta301) :
    ∀ (L : List (Nat × Nat × Nat × Nat × Nat × Nat))
      (tm0 : Array Nat × Array Nat × Int) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermIdxsInBounds s0 tm0 →
      let out := L.foldl (dddStep301 meta_) (tm0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermIdxsInBounds out.2 out.1 := by
  intro L
  induction L with
  | nil => intro tm0 s0 h0 htm; exact ⟨h0, termBuilderExtends_refl s0, htm⟩
  | cons x rest ih =>
    intro tm0 s0 h0 htm
    rcases x with ⟨d0, d1, d2, f12, f20, f01⟩
    simp only [List.foldl_cons, dddStep301]
    have hf := evalF_wf h0 (meta_.dv.getD d0 default) (meta_.dv.getD d1 default) (meta_.dv.getD d2 default)
      1 f12 (meta_.dv.getD d1 default) (meta_.dv.getD d2 default) 0 false 0 0
      1 f20 (meta_.dv.getD d2 default) (meta_.dv.getD d0 default) 0
      1 f01 (meta_.dv.getD d0 default) (meta_.dv.getD d1 default) 0
    have htm' := termIdxsInBounds_merge (termIdxsInBounds_mono hf.2.1 htm) hf.2.2.2
    have hrec := ih _ _ hf.1 htm'
    exact ⟨hrec.1, termBuilderExtends_trans hf.2.1 hrec.2.1, hrec.2.2⟩

private theorem sddFaceStep301_wf (meta_ : SkelMeta301) (vsi : V301) :
    ∀ (L : List (Nat × Nat × Nat × Nat × Nat))
      (tm0 : Array Nat × Array Nat × Int) (s0 : TermBuilder301),
      TermBuilderWF s0 → TermIdxsInBounds s0 tm0 →
      let out := L.foldl (sddFaceStep301 meta_ vsi) (tm0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧ TermIdxsInBounds out.2 out.1 := by
  intro L
  induction L with
  | nil => intro tm0 s0 h0 htm; exact ⟨h0, termBuilderExtends_refl s0, htm⟩
  | cons x rest ih =>
    intro tm0 s0 h0 htm
    rcases x with ⟨du, dvi, fd, fsv, fsu⟩
    simp only [List.foldl_cons, sddFaceStep301]
    have hf := evalF_wf h0 vsi (meta_.dv.getD du default) (meta_.dv.getD dvi default)
      3 fd (meta_.dv.getD du default) (meta_.dv.getD dvi default) 0 false 0 0
      3 fsv (meta_.dv.getD dvi default) vsi 0
      3 fsu vsi (meta_.dv.getD du default) 0
    have htm' := termIdxsInBounds_merge (termIdxsInBounds_mono hf.2.1 htm) hf.2.2.2
    have hrec := ih _ _ hf.1 htm'
    exact ⟨hrec.1, termBuilderExtends_trans hf.2.1 hrec.2.1, hrec.2.2⟩

private theorem nodeSddInnerStep_wf (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo : Nat) (allow : Nat → Nat → Bool) (i : Nat) :
    ∀ (L : List Nat) (rw0 : Array (Option (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 →
      (∀ opt ∈ rw0.toList, ∀ tm, opt = some tm → TermIdxsInBounds s0 tm) →
      let out := L.foldl (nodeSddInnerStep sk meta_ tb gLo allow i) (rw0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ opt ∈ out.1.toList, ∀ tm, opt = some tm → TermIdxsInBounds out.2 tm) := by
  intro L
  induction L with
  | nil => intro rw0 s0 h0 hrw; exact ⟨h0, termBuilderExtends_refl s0, hrw⟩
  | cons g rest ih =>
    intro rw0 s0 h0 hrw
    simp only [List.foldl_cons]
    by_cases hskip : (decide (g < gLo) || !allow i g) = true
    · have hst : nodeSddInnerStep sk meta_ tb gLo allow i (rw0, s0) g = (rw0.push none, s0) := by
        unfold nodeSddInnerStep; simp only [hskip, ↓reduceIte]
      rw [hst]
      apply ih (rw0.push none) s0 h0
      intro opt hopt tm htm
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hopt
      rcases hopt with h1 | rfl
      · exact hrw opt h1 tm htm
      · cases htm
    · have hskipf : (decide (g < gLo) || !allow i g) = false := Bool.eq_false_iff.mpr hskip
      set vsi := meta_.sv i g
      set sub := (sk.sddEdgeNbrs.getD i #[]).foldl (sddFaceStep301 meta_ vsi) ((#[], #[], -2 * tb.pv vsi), s0)
      have hst : nodeSddInnerStep sk meta_ tb gLo allow i (rw0, s0) g = (rw0.push (some sub.1), sub.2) := by
        unfold nodeSddInnerStep; simp only [hskipf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have hsub : TermBuilderWF sub.2 ∧ TermBuilderExtends s0 sub.2 ∧ TermIdxsInBounds sub.2 sub.1 := by
        dsimp only [sub]; rw [← Array.foldl_toList]
        exact sddFaceStep301_wf meta_ vsi _ _ _ h0 (termIdxsInBounds_empty _ _)
      have hrw' : ∀ opt ∈ (rw0.push (some sub.1)).toList, ∀ tm, opt = some tm → TermIdxsInBounds sub.2 tm := by
        intro opt hopt tm htm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hopt
        rcases hopt with h1 | rfl
        · exact termIdxsInBounds_mono hsub.2.1 (hrw opt h1 tm htm)
        · cases htm; exact hsub.2.2
      have hrec := ih _ _ hsub.1 hrw'
      exact ⟨hrec.1, termBuilderExtends_trans hsub.2.1 hrec.2.1, hrec.2.2⟩

private theorem nodeSddOuterStep_wf (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) :
    ∀ (L : List Nat) (arr0 : Array (Array (Option (Array Nat × Array Nat × Int)))) (s0 : TermBuilder301),
      TermBuilderWF s0 →
      (∀ row ∈ arr0.toList, ∀ opt ∈ row.toList, ∀ tm, opt = some tm → TermIdxsInBounds s0 tm) →
      let out := L.foldl (nodeSddOuterStep sk meta_ tb gLo gMaxAll allow) (arr0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ row ∈ out.1.toList, ∀ opt ∈ row.toList, ∀ tm, opt = some tm → TermIdxsInBounds out.2 tm) := by
  intro L
  induction L with
  | nil => intro arr0 s0 h0 harr; exact ⟨h0, termBuilderExtends_refl s0, harr⟩
  | cons i rest ih =>
    intro arr0 s0 h0 harr
    simp only [List.foldl_cons, nodeSddOuterStep]
    set rowRes := (List.range (gMaxAll + 1)).foldl (nodeSddInnerStep sk meta_ tb gLo allow i) (#[], s0)
    have hrow := nodeSddInnerStep_wf sk meta_ tb gLo allow i (List.range (gMaxAll + 1)) #[] s0 h0
      (fun _ h => by simp at h)
    have harr' : ∀ row ∈ (arr0.push rowRes.1).toList, ∀ opt ∈ row.toList, ∀ tm, opt = some tm → TermIdxsInBounds rowRes.2 tm := by
      intro row hrowM opt hopt tm htm
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hrowM
      rcases hrowM with h1 | rfl
      · exact termIdxsInBounds_mono hrow.2.1 (harr row h1 opt hopt tm htm)
      · exact hrow.2.2 opt hopt tm htm
    have hrec := ih (arr0.push rowRes.1) rowRes.2 hrow.1 harr'
    exact ⟨hrec.1, termBuilderExtends_trans hrow.2.1 hrec.2.1, hrec.2.2⟩

private theorem earGvStep_wf (meta_ : SkelMeta301) (gLo : Nat) (allow : Nat → Nat → Bool)
    (rep fv : Nat) (dvj : V301) (rs ls : Bool) (gf gm : Nat) (vsu vsm : V301) :
    ∀ (L : List Nat) (e0 : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 → (∀ x ∈ e0, TermIdxsInBounds s0 x.2.2.2) →
      let out := L.foldl (earGvStep meta_ gLo allow rep fv dvj rs ls gf gm vsu vsm) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ x ∈ e0, x ∈ out.1) ∧
      (∀ x ∈ out.1, TermIdxsInBounds out.2 x.2.2.2) ∧
      (∀ gv ∈ L, gLo ≤ gv → allow fv gv = true → ∃ ect, (gf, gm, gv, ect) ∈ out.1) := by
  intro L
  induction L with
  | nil => intro e0 s0 h0 he0; exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, he0, fun _ h => by cases h⟩
  | cons gv rest ih =>
    intro e0 s0 h0 he0
    simp only [List.foldl_cons]
    by_cases hbad : (decide (gv < gLo) || !allow fv gv) = true
    · have hst : earGvStep meta_ gLo allow rep fv dvj rs ls gf gm vsu vsm (e0, s0) gv = (e0, s0) := by
        unfold earGvStep; simp only [hbad, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 h0 he0
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro gv' hgv' hlo hall
      simp only [List.mem_cons] at hgv'
      rcases hgv' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hall] at hbad
        rcases hbad with hlt | hfl
        · omega
        · exact Bool.noConfusion hfl
      · exact hrec.2.2.2.2 gv' hrm hlo hall
    · have hbadf : (decide (gv < gLo) || !allow fv gv) = false := Bool.eq_false_iff.mpr hbad
      set vsv := meta_.sv fv gv
      set r1 := s0.evalF vsu vsv dvj
        2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
        2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
        2 6 vsu vsv 0
      set r2 := r1.2.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
      have hst : earGvStep meta_ gLo allow rep fv dvj rs ls gf gm vsu vsm (e0, s0) gv =
          ((gf, gm, gv, mergeTerm r1.1 r2.1) :: e0, r2.2) := by
        unfold earGvStep; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have h1 := evalF_wf h0 vsu vsv dvj
        2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
        2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
        2 6 vsu vsv 0
      have h2 := evalF_wf h1.1 vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
      have hext := termBuilderExtends_trans h1.2.1 h2.2.1
      have hmt := termIdxsInBounds_merge (termIdxsInBounds_mono h2.2.1 h1.2.2.2) h2.2.2.2
      have he' : ∀ x ∈ ((gf, gm, gv, mergeTerm r1.1 r2.1) :: e0), TermIdxsInBounds r2.2 x.2.2.2 := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hr
        · exact hmt
        · exact termIdxsInBounds_mono hext (he0 x hr)
      have hrec := ih _ r2.2 h2.1 he'
      refine ⟨hrec.1, termBuilderExtends_trans hext hrec.2.1,
        fun x hx => hrec.2.2.1 x (List.mem_cons_of_mem _ hx), hrec.2.2.2.1, ?_⟩
      intro gv' hgv' hlo hall
      simp only [List.mem_cons] at hgv'
      rcases hgv' with rfl | hrm
      · exact ⟨mergeTerm r1.1 r2.1, hrec.2.2.1 _ List.mem_cons_self⟩
      · exact hrec.2.2.2.2 gv' hrm hlo hall

private theorem earGmStep_wf (cert : K301FullCert) (meta_ : SkelMeta301) (gLo : Nat)
    (allow : Nat → Nat → Bool) (rep fm fv : Nat) (dvj : V301) (rs ls : Bool) (gf : Nat) (vsu : V301) :
    ∀ (L : List Nat) (e0 : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 → (∀ x ∈ e0, TermIdxsInBounds s0 x.2.2.2) →
      let out := L.foldl (earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf vsu) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ x ∈ e0, x ∈ out.1) ∧
      (∀ x ∈ out.1, TermIdxsInBounds out.2 x.2.2.2) ∧
      (∀ gm0 ∈ L, allow fm (gm0 + 1) = true →
        ∀ gv, gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
          ∃ ect, (gf, gm0 + 1, gv, ect) ∈ out.1) := by
  intro L
  induction L with
  | nil => intro e0 s0 h0 he0; exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, he0, fun _ h => by cases h⟩
  | cons gm0 rest ih =>
    intro e0 s0 h0 he0
    simp only [List.foldl_cons]
    by_cases hskip : allow fm (gm0 + 1) = true
    · have hst : earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf vsu (e0, s0) gm0 =
          (List.range (cert.gmc + 1)).foldl
            (earGvStep meta_ gLo allow rep fv dvj rs ls gf (gm0 + 1) vsu (meta_.sv fm (gm0 + 1))) (e0, s0) := by
        unfold earGmStep; simp only [hskip, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hst]
      have hgv := earGvStep_wf meta_ gLo allow rep fv dvj rs ls gf (gm0 + 1) vsu (meta_.sv fm (gm0 + 1))
        (List.range (cert.gmc + 1)) e0 s0 h0 he0
      have hrec := ih _ _ hgv.1 hgv.2.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hgv.2.1 hrec.2.1,
        fun x hx => hrec.2.2.1 x (hgv.2.2.1 x hx), hrec.2.2.2.1, ?_⟩
      intro gm' hgm' hall gv hlo hhi hallv
      simp only [List.mem_cons] at hgm'
      rcases hgm' with rfl | hrm
      · obtain ⟨ect, hect⟩ := hgv.2.2.2.2 gv (List.mem_range.mpr (by omega)) hlo hallv
        exact ⟨ect, hrec.2.2.1 _ hect⟩
      · exact hrec.2.2.2.2 gm' hrm hall gv hlo hhi hallv
    · have hskipf : allow fm (gm0 + 1) = false := Bool.eq_false_iff.mpr hskip
      have hst : earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf vsu (e0, s0) gm0 = (e0, s0) := by
        unfold earGmStep; simp only [hskipf, Bool.not_false, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 h0 he0
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro gm' hgm' hall gv hlo hhi hallv
      simp only [List.mem_cons] at hgm'
      rcases hgm' with rfl | hrm
      · rw [hskipf] at hall; exact Bool.noConfusion hall
      · exact hrec.2.2.2.2 gm' hrm hall gv hlo hhi hallv

private theorem earGfStep_wf (cert : K301FullCert) (meta_ : SkelMeta301) (gLo : Nat)
    (allow : Nat → Nat → Bool) (rep fu fm fv : Nat) (dvj : V301) (rs ls : Bool) :
    ∀ (L : List Nat) (e0 : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (s0 : TermBuilder301),
      TermBuilderWF s0 → (∀ x ∈ e0, TermIdxsInBounds s0 x.2.2.2) →
      let out := L.foldl (earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ x ∈ e0, x ∈ out.1) ∧
      (∀ x ∈ out.1, TermIdxsInBounds out.2 x.2.2.2) ∧
      (∀ gf ∈ L, gLo ≤ gf → allow fu gf = true →
        ∀ gm, 1 ≤ gm → gm ≤ cert.gmt → allow fm gm = true →
          ∀ gv, gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
            ∃ ect, (gf, gm, gv, ect) ∈ out.1) := by
  intro L
  induction L with
  | nil => intro e0 s0 h0 he0; exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, he0, fun _ h => by cases h⟩
  | cons gf rest ih =>
    intro e0 s0 h0 he0
    simp only [List.foldl_cons]
    by_cases hbad : (decide (gf < gLo) || !allow fu gf) = true
    · have hst : earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls (e0, s0) gf = (e0, s0) := by
        unfold earGfStep; simp only [hbad, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 h0 he0
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro gf' hgf' hlo hall gm h1 hhi hallm gv hlov hhiv hallv
      simp only [List.mem_cons] at hgf'
      rcases hgf' with rfl | hrm
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hall] at hbad
        rcases hbad with hlt | hfl
        · omega
        · exact Bool.noConfusion hfl
      · exact hrec.2.2.2.2 gf' hrm hlo hall gm h1 hhi hallm gv hlov hhiv hallv
    · have hbadf : (decide (gf < gLo) || !allow fu gf) = false := Bool.eq_false_iff.mpr hbad
      have hst : earGfStep cert meta_ gLo allow rep fu fm fv dvj rs ls (e0, s0) gf =
          (List.range cert.gmt).foldl
            (earGmStep cert meta_ gLo allow rep fm fv dvj rs ls gf (meta_.sv fu gf)) (e0, s0) := by
        unfold earGfStep; simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
      rw [hst]
      have hgm := earGmStep_wf cert meta_ gLo allow rep fm fv dvj rs ls gf (meta_.sv fu gf)
        (List.range cert.gmt) e0 s0 h0 he0
      have hrec := ih _ _ hgm.1 hgm.2.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hgm.2.1 hrec.2.1,
        fun x hx => hrec.2.2.1 x (hgm.2.2.1 x hx), hrec.2.2.2.1, ?_⟩
      intro gf' hgf' hlo hall gm h1 hhi hallm gv hlov hhiv hallv
      simp only [List.mem_cons] at hgf'
      rcases hgf' with rfl | hrm
      · have hgmEq : gm - 1 + 1 = gm := by omega
        obtain ⟨ect, hect⟩ := hgm.2.2.2.2 (gm - 1) (List.mem_range.mpr (by omega))
          (by rwa [hgmEq]) gv hlov hhiv hallv
        rw [hgmEq] at hect
        exact ⟨ect, hrec.2.2.1 _ hect⟩
      · exact hrec.2.2.2.2 gf' hrm hlo hall gm h1 hhi hallm gv hlov hhiv hallv

private theorem earOuterStep_wf (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (gLo : Nat) (allow : Nat → Nat → Bool) :
    ∀ (L : List (Nat × Nat × Nat × Nat))
      (tbl0 : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)))) (s0 : TermBuilder301),
      TermBuilderWF s0 →
      (∀ k, ∀ x ∈ tbl0.getD k [], TermIdxsInBounds s0 x.2.2.2) →
      let out := L.foldl (earOuterStep cert sk meta_ gLo allow) (tbl0, s0)
      out.1.size = tbl0.size ∧ TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ k, ∀ x ∈ out.1.getD k [], TermIdxsInBounds out.2 x.2.2.2) ∧
      ((L.map (fun (_, _, fm, _) => fm)).Nodup →
        (∀ e ∈ L, e.2.2.1 < tbl0.size) →
        ∀ rep fu fm fv, (rep, fu, fm, fv) ∈ L →
          ∀ gf gm gv,
            gLo ≤ gf → gf ≤ cert.gmc → allow fu gf = true →
            1 ≤ gm → gm ≤ cert.gmt → allow fm gm = true →
            gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
            ∃ ect, (gf, gm, gv, ect) ∈ out.1.getD fm []) ∧
      (∀ k, k ∉ L.map (fun (_, _, fm, _) => fm) → out.1.getD k [] = tbl0.getD k []) := by
  intro L
  induction L with
  | nil =>
    intro tbl0 s0 h0 htbl
    exact ⟨rfl, h0, termBuilderExtends_refl s0, htbl, (fun _ _ _ _ _ _ h => by cases h), (fun _ _ => rfl)⟩
  | cons ear rest ih =>
    intro tbl0 s0 h0 htbl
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
    have hsub := earGfStep_wf cert meta_ gLo allow rep fu fm fv dvj rs ls
      (List.range (cert.gmc + 1)) [] s0 h0 (fun _ h => by cases h)
    have hsetSz : (tbl0.set! fm sub.1).size = tbl0.size := by
      change (tbl0.setIfInBounds fm sub.1).size = tbl0.size; simp
    have htbl' : ∀ k, ∀ x ∈ (tbl0.set! fm sub.1).getD k [], TermIdxsInBounds sub.2 x.2.2.2 := by
      intro k x hx
      by_cases hk : k < tbl0.size
      · by_cases hkf : k = fm
        · subst hkf
          rw [array_set!_getD_self tbl0 k sub.1 [] hk] at hx
          exact hsub.2.2.2.1 x hx
        · rw [array_set!_getD_ne tbl0 fm k sub.1 [] hkf] at hx
          exact termIdxsInBounds_mono hsub.2.1 (htbl k x hx)
      · rw [Array.getD] at hx
        simp only [hsetSz, hk, ↓reduceDIte] at hx; cases hx
    have hrec := ih (tbl0.set! fm sub.1) sub.2 hsub.1 htbl'
    refine ⟨hrec.1.trans hsetSz, hrec.2.1, termBuilderExtends_trans hsub.2.1 hrec.2.2.1,
      hrec.2.2.2.1, ?_, ?_⟩
    · intro hnd hltAll r' fu' fm' fv' hmem gf gm gv hloF hhiF hallF h1M hhiM hallM hloV hhiV hallV
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | hrm
      · have hfmLt : fm' < tbl0.size := hltAll _ List.mem_cons_self
        have hkeep := hrec.2.2.2.2.2 fm' hnd.1
        rw [hkeep, array_set!_getD_self tbl0 fm' sub.1 [] hfmLt]
        exact hsub.2.2.2.2 gf (List.mem_range.mpr (by omega)) hloF hallF gm h1M hhiM hallM gv hloV hhiV hallV
      · exact hrec.2.2.2.2.1 hnd.2 (fun e he => by rw [hsetSz]; exact hltAll e (List.mem_cons_of_mem _ he))
          r' fu' fm' fv' hrm gf gm gv hloF hhiF hallF h1M hhiM hallM hloV hhiV hallV
    · intro k hk
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      rw [hrec.2.2.2.2.2 k hk.2, array_set!_getD_ne tbl0 fm k sub.1 [] hk.1]

private theorem rawLinksEmit_wf (states : List (Nat × Nat))
    (scIdx : Nat × Nat → Nat) (sc sn : Nat × Nat)
    (hscGet : (states.getD (scIdx sc) (0, 0)).1 = sc.1)
    (hsnGet : (states.getD (scIdx sn) (0, 0)).1 = sn.1)
    (baseV : Array Nat × Array Nat × Int) (isFm : Bool)
    (earList : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)))
    (st : TermBuilder301) (hbaseV : TermIdxsInBounds st baseV)
    (hear : ∀ x ∈ earList, TermIdxsInBounds st x.2.2.2) :
    ∀ (L : List ((Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int)))
      (acc0 : List RawEdge301),
      (∀ entry ∈ L, TermIdxsInBounds st entry.2.2) →
      (∀ e ∈ acc0, RawEdgeConsistent states st.fList.size st.bList.size e) →
      let out := L.foldl (rawLinksEmit scIdx sc sn baseV isFm earList) acc0
      (∀ e ∈ acc0, e ∈ out) ∧
      (∀ e ∈ out, RawEdgeConsistent states st.fList.size st.bList.size e) ∧
      (∀ psIn psOut lv, (psIn, psOut, lv) ∈ L →
        if isFm then
          ∀ gf ect, (gf, sc.1, sn.1, ect) ∈ earList →
            (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
              !psIn.1 && psOut.1, false, 0, gf, mergeTerm (mergeTerm baseV lv) ect) ∈ out
        else
          (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, 0, mergeTerm baseV lv) ∈ out) := by
  -- Helper for inner `earList.foldl`
  have hEarLoop : ∀ (psIn psOut : Bool × Nat) (tm0 : Array Nat × Array Nat × Int)
      (htm0 : TermIdxsInBounds st tm0)
      (E : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) (a0 : List RawEdge301),
      (∀ x ∈ E, TermIdxsInBounds st x.2.2.2) →
      (∀ e ∈ a0, RawEdgeConsistent states st.fList.size st.bList.size e) →
      let out := E.foldl (fun a2 (gf, gm, gv, ect) =>
        if gm == sc.1 && gv == sn.1 then
          (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect) :: a2
        else a2) a0
      (∀ e ∈ a0, e ∈ out) ∧
      (∀ e ∈ out, RawEdgeConsistent states st.fList.size st.bList.size e) ∧
      (∀ gf ect, (gf, sc.1, sn.1, ect) ∈ E →
        (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
          !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect) ∈ out) := by
    intro psIn psOut tm0 htm0 E
    induction E with
    | nil => intro a0 _ ha0; exact ⟨fun _ h => h, ha0, fun _ _ h => by cases h⟩
    | cons x rest ih =>
      intro a0 hE ha0
      rcases x with ⟨gf, gm, gv, ect⟩
      simp only [List.foldl_cons]
      have hxB := hE _ List.mem_cons_self
      have hrestE : ∀ y ∈ rest, TermIdxsInBounds st y.2.2.2 := fun y hy => hE y (List.mem_cons_of_mem _ hy)
      by_cases hm : (gm == sc.1 && gv == sn.1) = true
      · simp only [hm, ↓reduceIte]
        have hmt := termIdxsInBounds_merge htm0 hxB
        have hnewC : RawEdgeConsistent states st.fList.size st.bList.size
            (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
              !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect) :=
          ⟨hscGet.symm, hsnGet.symm, rfl, hmt.1, hmt.2⟩
        have ha' : ∀ e ∈ ((scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, gf, mergeTerm tm0 ect) :: a0),
            RawEdgeConsistent states st.fList.size st.bList.size e := by
          intro e he; simp only [List.mem_cons] at he; rcases he with rfl | hr; exact hnewC; exact ha0 e hr
        have hrec := ih _ hrestE ha'
        refine ⟨fun e he => hrec.1 e (List.mem_cons_of_mem _ he), hrec.2.1, ?_⟩
        intro gf' ect' hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | hrm
        · exact hrec.1 _ List.mem_cons_self
        · exact hrec.2.2 gf' ect' hrm
      · have hmf : (gm == sc.1 && gv == sn.1) = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih a0 hrestE ha0
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        intro gf' ect' hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | hrm
        · simp at hmf
        · exact hrec.2.2 gf' ect' hrm
  intro L
  induction L with
  | nil =>
    intro acc0 _ hacc
    exact ⟨fun _ h => h, hacc, fun _ _ _ h => by cases h⟩
  | cons entry rest ih =>
    intro acc0 hL hacc
    rcases entry with ⟨psIn, psOut, lv⟩
    simp only [List.foldl_cons]
    have hlv := hL _ List.mem_cons_self
    have hrestL : ∀ e ∈ rest, TermIdxsInBounds st e.2.2 := fun e he => hL e (List.mem_cons_of_mem _ he)
    have htm0 := termIdxsInBounds_merge hbaseV hlv
    cases isFm with
    | false =>
      have hst : rawLinksEmit scIdx sc sn baseV false earList acc0 (psIn, psOut, lv) =
          (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, 0, mergeTerm baseV lv) :: acc0 := rfl
      rw [hst]
      have hnewC : RawEdgeConsistent states st.fList.size st.bList.size
          (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
            !psIn.1 && psOut.1, false, 0, 0, mergeTerm baseV lv) :=
        ⟨hscGet.symm, hsnGet.symm, rfl, htm0.1, htm0.2⟩
      have ha' : ∀ e ∈ ((scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
          !psIn.1 && psOut.1, false, 0, 0, mergeTerm baseV lv) :: acc0),
          RawEdgeConsistent states st.fList.size st.bList.size e := by
        intro e he; simp only [List.mem_cons] at he; rcases he with rfl | hr; exact hnewC; exact hacc e hr
      have hrec := ih _ hrestL ha'
      refine ⟨fun e he => hrec.1 e (List.mem_cons_of_mem _ he), hrec.2.1, ?_⟩
      intro pI pO l' hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | hrm
      · exact hrec.1 _ List.mem_cons_self
      · exact hrec.2.2 pI pO l' hrm
    | true =>
      have hst : rawLinksEmit scIdx sc sn baseV true earList acc0 (psIn, psOut, lv) =
          earList.foldl (fun a2 (gf, gm, gv, ect) =>
            if gm == sc.1 && gv == sn.1 then
              (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, gf, mergeTerm (mergeTerm baseV lv) ect) :: a2
            else a2) acc0 := rfl
      rw [hst]
      have hE := hEarLoop psIn psOut (mergeTerm baseV lv) htm0 earList acc0 hear hacc
      have hrec := ih _ hrestL hE.2.1
      refine ⟨fun e he => hrec.1 e (hE.1 e he), hrec.2.1, ?_⟩
      intro pI pO l' hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | hrm
      · intro gf ect hect; exact hrec.1 _ (hE.2.2 gf ect hect)
      · exact hrec.2.2 pI pO l' hrm

private theorem rawSnStep_wf (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301)
    (allow : Nat → Nat → Bool)
    (earCoreByFm : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))))
    (pCur pPrev pNxt : Nat) (isEarStep isFm : Bool) (sc : Nat × Nat)
    (vsi : V301) (baseSdd : Array Nat × Array Nat × Int)
    (gMaxAll : Nat) (hscMem : sc ∈ d3States cert.modeId gMaxAll) :
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    ∀ (Lsn : List (Nat × Nat)) (e0 : List RawEdge301) (s0 : TermBuilder301),
      (∀ sn ∈ Lsn, sn ∈ states) → TermBuilderWF s0 →
      TermIdxsInBounds s0 baseSdd →
      (∀ x ∈ earCoreByFm.getD pCur [], TermIdxsInBounds s0 x.2.2.2) →
      (∀ e ∈ e0, RawEdgeConsistent states s0.fList.size s0.bList.size e) →
      let out := Lsn.foldl (rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd) (e0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ e ∈ e0, e ∈ out.1) ∧
      (∀ e ∈ out.1, RawEdgeConsistent states out.2.fList.size out.2.bList.size e) ∧
      (∀ sn ∈ Lsn, allow pNxt sn.1 = true →
        ∀ psIn psOr psOut mBef mAft,
          (psIn, psOr, psOut, mBef, mAft) ∈
            psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
          if isFm then
            ∀ gf ect, (gf, sc.1, sn.1, ect) ∈ earCoreByFm.getD pCur [] →
              ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, gf, tm) ∈ out.1
          else
            ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
              !psIn.1 && psOut.1, false, 0, 0, tm) ∈ out.1) := by
  intro states scIdx Lsn
  induction Lsn with
  | nil =>
    intro e0 s0 _ h0 _ _ he0
    exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, he0, fun _ h => by cases h⟩
  | cons sn rest ih =>
    intro e0 s0 hL h0 hb hear he0
    simp only [List.foldl_cons]
    have hsnMem := hL sn List.mem_cons_self
    have hrestL : ∀ x ∈ rest, x ∈ states := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    by_cases hall : allow pNxt sn.1 = true
    · set vsn := meta_.sv pNxt sn.1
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
      have h2 : TermBuilderWF res2.2 ∧ TermBuilderExtends s0 res2.2 ∧ TermIdxsInBounds res2.2 res2.1 := by
        dsimp only [res2]
        by_cases he : isEarStep = true
        · simp only [he, ↓reduceIte]; exact ⟨h0, termBuilderExtends_refl s0, hb⟩
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]
          cases hd : meta_.dssAtFull.getD pCur none with
          | none => exact ⟨h0, termBuilderExtends_refl s0, hb⟩
          | some u =>
            have hf := evalF_wf h0 vsi vsn (meta_.dv.getD (sk.dssDeep.getD u 0) default)
              2 (if sk.dssRightIsSdd.getD u false then 3 else 2) vsn (meta_.dv.getD (sk.dssDeep.getD u 0) default)
                (meta_.dssOdR.getD u 0) false 0 0
              2 (if sk.dssLeftIsSdd.getD u false then 3 else 2) (meta_.dv.getD (sk.dssDeep.getD u 0) default) vsi
                (meta_.dssOdL.getD u 0)
              2 5 vsi vsn 0
            exact ⟨hf.1, hf.2.1, termIdxsInBounds_merge (termIdxsInBounds_mono hf.2.1 hb) hf.2.2.2⟩
      set res3 := evalLinkStep301 meta_ res2.2 cert.e1Flag cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
        (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true
      have h3 := evalLinkStep301_wf_and_seqs meta_ res2.2 cert.e1Flag cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
        (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true h2.1
      have hext03 := termBuilderExtends_trans h2.2.1 h3.2.1
      have hst : rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd (e0, s0) sn =
          (res3.1.foldl (rawLinksEmit scIdx sc sn res2.1 isFm (earCoreByFm.getD pCur [])) e0, res3.2) := by
        unfold rawSnStep; simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have hEmit := rawLinksEmit_wf states scIdx sc sn (scIdx_getD_states hscMem) (scIdx_getD_states hsnMem)
        res2.1 isFm (earCoreByFm.getD pCur []) res3.2 (termIdxsInBounds_mono h3.2.1 h2.2.2)
        (fun x hx => termIdxsInBounds_mono hext03 (hear x hx))
        res3.1 e0 h3.2.2.1 (fun e he => rawEdgeConsistent_mono hext03.fLe hext03.bLe (he0 e he))
      have hrec := ih _ res3.2 hrestL h3.1 (termIdxsInBounds_mono hext03 hb)
        (fun x hx => termIdxsInBounds_mono hext03 (hear x hx)) hEmit.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hext03 hrec.2.1,
        fun e he => hrec.2.2.1 e (hEmit.1 e he), hrec.2.2.2.1, ?_⟩
      intro sn' hsn' ha' psIn psOr psOut mBef mAft hseq
      simp only [List.mem_cons] at hsn'
      rcases hsn' with rfl | hrm
      · obtain ⟨lv, hlv⟩ := h3.2.2.2 psIn psOr psOut mBef mAft hseq
        have hEm := hEmit.2.2 psIn psOut lv hlv
        cases isFm with
        | false => exact ⟨mergeTerm res2.1 lv, hrec.2.2.1 _ hEm⟩
        | true => intro gf ect hect; exact ⟨mergeTerm (mergeTerm res2.1 lv) ect, hrec.2.2.1 _ (hEm gf ect hect)⟩
      · exact hrec.2.2.2.2 sn' hrm ha' psIn psOr psOut mBef mAft hseq
    · have hallf : allow pNxt sn.1 = false := Bool.eq_false_iff.mpr hall
      have hst : rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd (e0, s0) sn = (e0, s0) := by
        unfold rawSnStep; simp only [hallf, Bool.not_false, ↓reduceIte]
      rw [hst]
      have hrec := ih e0 s0 hrestL h0 hb hear he0
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      intro sn' hsn' ha'
      simp only [List.mem_cons] at hsn'
      rcases hsn' with rfl | hrm
      · rw [hallf] at ha'; exact Bool.noConfusion ha'
      · exact hrec.2.2.2.2 sn' hrm ha'

private theorem rawScStep_wf (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo : Nat) (allow : Nat → Nat → Bool)
    (nodeSdd : Array (Array (Option (Array Nat × Array Nat × Int))))
    (earCoreByFm : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))))
    (pCur pPrev pNxt : Nat) (isEarStep isFm : Bool)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) :
    let gMaxAll := max cert.gmc cert.gmt
    let states := d3States cert.modeId gMaxAll
    let scIdx := fun s : Nat × Nat => match states.findIdx? (· == s) with | some k => k | none => 0
    ∀ (Lsc : List (Nat × Nat)) (es0 : List RawEdge301) (s0 : TermBuilder301),
      (∀ sc ∈ Lsc, sc ∈ states) → TermBuilderWF s0 →
      (∀ row ∈ nodeSdd.toList, ∀ opt ∈ row.toList, ∀ tm, opt = some tm → TermIdxsInBounds s0 tm) →
      (∀ x ∈ earCoreByFm.getD pCur [], TermIdxsInBounds s0 x.2.2.2) →
      (∀ e ∈ es0, RawEdgeConsistent states s0.fList.size s0.bList.size e) →
      let out := Lsc.foldl (rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm) (es0, s0)
      TermBuilderWF out.2 ∧ TermBuilderExtends s0 out.2 ∧
      (∀ e ∈ es0, e ∈ out.1) ∧
      (∀ e ∈ out.1, RawEdgeConsistent states out.2.fList.size out.2.bList.size e) ∧
      (∀ sc ∈ Lsc, allow pCur sc.1 = true →
        ∀ sn ∈ d3NextStates cert.modeId gMaxAll sc, allow pNxt sn.1 = true →
          ∀ psIn psOr psOut mBef mAft,
            (psIn, psOr, psOut, mBef, mAft) ∈
              psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
            if isFm then
              ∀ gf ect, (gf, sc.1, sn.1, ect) ∈ earCoreByFm.getD pCur [] →
                ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                  !psIn.1 && psOut.1, false, 0, gf, tm) ∈ out.1
            else
              ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, 0, tm) ∈ out.1) ∧
      (cert.c2Flag ≠ 0 →
        ∀ sc ∈ Lsc, allow pCur sc.1 = true →
          ∀ diag sA sB sn,
            diag ∈ ([0, 1] : List Nat) →
            sA ∈ d3NextStates cert.modeId gMaxAll sc → gLo ≤ sA.1 → sA.1 ≤ cert.gmt →
            sB ∈ d3NextStates cert.modeId gMaxAll sA → gLo ≤ sB.1 → sB.1 ≤ cert.gmt →
            sn ∈ d3NextStates cert.modeId gMaxAll sB → allow pNxt sn.1 = true →
            ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA.1 + sB.1, 0, tot) ∈ out.1) := by
  intro gMaxAll states scIdx Lsc
  induction Lsc with
  | nil =>
    intro es0 s0 _ h0 _ _ hes0
    exact ⟨h0, termBuilderExtends_refl s0, fun _ h => h, hes0,
      (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons sc rest ih =>
    intro es0 s0 hL h0 hnode hear hes0
    simp only [List.foldl_cons]
    have hscMem := hL sc List.mem_cons_self
    have hrestL : ∀ x ∈ rest, x ∈ states := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    by_cases hall : allow pCur sc.1 = true
    · set vsi := meta_.sv pCur sc.1
      set baseSdd := ((nodeSdd.getD pCur #[]).getD sc.1 none).getD (#[], #[], 0)
      have hbase : TermIdxsInBounds s0 baseSdd := by
        dsimp only [baseSdd]
        by_cases hp : pCur < nodeSdd.size
        · rw [array_getD_eq_getElem nodeSdd hp]
          have hrowMem : nodeSdd[pCur] ∈ nodeSdd.toList := by rw [Array.mem_toList_iff]; exact Array.getElem_mem hp
          by_cases hg : sc.1 < nodeSdd[pCur].size
          · rw [array_getD_eq_getElem nodeSdd[pCur] hg]
            have hoptMem : nodeSdd[pCur][sc.1] ∈ nodeSdd[pCur].toList := by
              rw [Array.mem_toList_iff]; exact Array.getElem_mem hg
            cases hopt : nodeSdd[pCur][sc.1] with
            | none => exact termIdxsInBounds_empty _ 0
            | some tm => exact hnode _ hrowMem _ hoptMem tm hopt
          · simp only [Array.getD, dite_eq_right hg, Option.getD_none]; exact termIdxsInBounds_empty _ 0
        · simp only [Array.getD, dite_eq_right hp]; exact termIdxsInBounds_empty _ 0
      set resOrd := (d3NextStates cert.modeId gMaxAll sc).foldl
        (rawSnStep cert sk meta_ allow scIdx earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd) (es0, s0)
      have hOrd := rawSnStep_wf cert sk meta_ allow earCoreByFm pCur pPrev pNxt isEarStep isFm sc vsi baseSdd
        gMaxAll hscMem (d3NextStates cert.modeId gMaxAll sc) es0 s0
        (fun sn hsn => d3NextStates_sub hm hsn) h0 hbase hear hes0
      set mid : List RawEdge301 × TermBuilder301 :=
        if cert.c2Flag == 0 then resOrd
        else buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd resOrd.1 resOrd.2
      have hst : rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm (es0, s0) sc = mid := by
        unfold rawScStep; simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hst]
      have hMid : TermBuilderWF mid.2 ∧ TermBuilderExtends s0 mid.2 ∧
          (∀ e ∈ resOrd.1, e ∈ mid.1) ∧
          (∀ e ∈ mid.1, RawEdgeConsistent states mid.2.fList.size mid.2.bList.size e) ∧
          (cert.c2Flag ≠ 0 →
            ∀ diag sA sB sn,
              diag ∈ ([0, 1] : List Nat) →
              sA ∈ d3NextStates cert.modeId gMaxAll sc → gLo ≤ sA.1 → sA.1 ≤ cert.gmt →
              sB ∈ d3NextStates cert.modeId gMaxAll sA → gLo ≤ sB.1 → sB.1 ≤ cert.gmt →
              sn ∈ d3NextStates cert.modeId gMaxAll sB → allow pNxt sn.1 = true →
              ∃ tot, (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA.1 + sB.1, 0, tot) ∈ mid.1) := by
        dsimp only [mid]
        by_cases hc2 : (cert.c2Flag == 0) = true
        · simp only [hc2, ↓reduceIte]
          exact ⟨hOrd.1, hOrd.2.1, fun _ h => h, hOrd.2.2.2.1, fun hne => absurd (beq_iff_eq.mp hc2) hne⟩
        · have hc2f : (cert.c2Flag == 0) = false := Bool.eq_false_iff.mpr hc2
          simp only [hc2f, Bool.false_eq_true, ↓reduceIte]
          have hCap := buildCapEdges301_wf_and_complete cert sk meta_ tb gLo allow pCur pPrev pNxt sc baseSdd
            resOrd.1 resOrd.2 hm hscMem hOrd.1 (termIdxsInBounds_mono hOrd.2.1 hbase) hOrd.2.2.2.1
          exact ⟨hCap.1, termBuilderExtends_trans hOrd.2.1 hCap.2.1, hCap.2.2.1, hCap.2.2.2.1,
            fun _ => hCap.2.2.2.2⟩
      have hrec := ih mid.1 mid.2 hrestL hMid.1
        (fun row hr opt ho tm ht => termIdxsInBounds_mono hMid.2.1 (hnode row hr opt ho tm ht))
        (fun x hx => termIdxsInBounds_mono hMid.2.1 (hear x hx)) hMid.2.2.2.1
      refine ⟨hrec.1, termBuilderExtends_trans hMid.2.1 hrec.2.1,
        fun e he => hrec.2.2.1 e (hMid.2.2.1 e (hOrd.2.2.1 e he)), hrec.2.2.2.1, ?_, ?_⟩
      · intro sc' hsc' hall' sn hsn halln psIn psOr psOut mBef mAft hseq
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · have hO := hOrd.2.2.2.2 sn hsn halln psIn psOr psOut mBef mAft hseq
          cases isFm with
          | false => obtain ⟨tm, htm⟩ := hO; exact ⟨tm, hrec.2.2.1 _ (hMid.2.2.1 _ htm)⟩
          | true => intro gf ect hect; obtain ⟨tm, htm⟩ := hO gf ect hect; exact ⟨tm, hrec.2.2.1 _ (hMid.2.2.1 _ htm)⟩
        · exact hrec.2.2.2.2.1 sc' hrm hall' sn hsn halln psIn psOr psOut mBef mAft hseq
      · intro hc2ne sc' hsc' hall' diag sA sB sn hdiag hsA hloA hhiA hsB hloB hhiB hsn halln
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · obtain ⟨tot, htot⟩ := hMid.2.2.2.2 hc2ne diag sA sB sn hdiag hsA hloA hhiA hsB hloB hhiB hsn halln
          exact ⟨tot, hrec.2.2.1 _ htot⟩
        · exact hrec.2.2.2.2.2 hc2ne sc' hrm hall' diag sA sB sn hdiag hsA hloA hhiA hsB hloB hhiB hsn halln
    · have hallf : allow pCur sc.1 = false := Bool.eq_false_iff.mpr hall
      have hst : rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx nodeSdd earCoreByFm pCur pPrev pNxt isEarStep isFm (es0, s0) sc = (es0, s0) := by
        unfold rawScStep; simp only [hallf, Bool.not_false, ↓reduceIte]
      rw [hst]
      have hrec := ih es0 s0 hrestL h0 hnode hear hes0
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
      · intro sc' hsc' hall'
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · rw [hallf] at hall'; exact Bool.noConfusion hall'
        · exact hrec.2.2.2.2.1 sc' hrm hall'
      · intro hc2ne sc' hsc' hall'
        simp only [List.mem_cons] at hsc'
        rcases hsc' with rfl | hrm
        · rw [hallf] at hall'; exact Bool.noConfusion hall'
        · exact hrec.2.2.2.2.2 hc2ne sc' hrm hall'

/-- **Master `buildItem301RawGraph` Consistency & Completeness Theorem**:
proves `rawSteps.size = sk.K`, `TermBuilderWF st4`, `TermIdxsInBounds st4 fixedTerm`,
`RawEdgeConsistent` on every emitted raw edge, AND complete enumeration of every valid
ordinary step (including ear-core triples when `skel301WellFormed`) and every valid
single-`C6` cap step (`c2Flag ≠ 0`, both `diag = 0, 1`). -/
theorem buildItem301RawGraph_wf_and_complete
    (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3) (_hKPos : 0 < sk.K) :
    let meta_ := mkSkelMeta301 sk cert.modeId
    let K := sk.K
    let gLo := if cert.modeId == 2 then 1 else 0
    let gMaxAll := max cert.gmc cert.gmt
    let states := d3States cert.modeId gMaxAll
    let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
    let res := buildItem301RawGraph cert sk tb
    let fixedTerm := res.1
    let rawSteps := res.2.1
    let st4 := res.2.2
    rawSteps.size = K ∧
    TermBuilderWF st4 ∧
    TermIdxsInBounds st4 fixedTerm ∧
    (∀ t < K, ∀ e ∈ (rawSteps.getD t #[]).toList,
      RawEdgeConsistent states st4.fList.size st4.bList.size e) ∧
    (∀ t < K,
      let pCur := ring.getD t 0
      let pPrev := (pCur + K - 1) % K
      let pNxt := (pCur + 1) % K
      ∀ sc sn : K301LocalState,
        k301ValidState gMaxAll sc = true →
        k301ValidState gMaxAll sn = true →
        k301ValidStep sc sn = true →
        allow pCur sc.1 = true →
        allow pNxt sn.1 = true →
        ∀ psIn psOr psOut mBef mAft,
          (psIn, psOr, psOut, mBef, mAft) ∈
            psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
          if meta_.earFm.contains pCur then
            skel301WellFormed cert sk = true →
            1 ≤ sc.1 → sc.1 ≤ cert.gmt →
            gLo ≤ sn.1 → sn.1 ≤ cert.gmc →
            ∀ gf, gLo ≤ gf → gf ≤ cert.gmc → allow pPrev gf = true →
              ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
                psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, gf, tm) ∈
                (rawSteps.getD t #[]).toList
          else
            ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, 0, tm) ∈
              (rawSteps.getD t #[]).toList) ∧
    (cert.c2Flag ≠ 0 →
      ∀ t < K,
        let pCur := ring.getD t 0
        let pNxt := (pCur + 1) % K
        ∀ sc sn : K301LocalState,
          k301ValidState gMaxAll sc = true →
          k301ValidState gMaxAll sn = true →
          allow pCur sc.1 = true →
          allow pNxt sn.1 = true →
          ∀ capBAdd, k301ValidCapStep gLo cert.gmt sc sn capBAdd = true →
            ∃ tot, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              false, 0, false, 0, false, true, capBAdd, 0, tot) ∈
              (rawSteps.getD t #[]).toList) := by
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
  have hst0WF : TermBuilderWF st0 :=
    ⟨k2Map_empty_entrySound _ 1024, k2Map_empty_entrySound _ 512⟩
  have hr1 : TermBuilderWF r1.2 ∧ TermBuilderExtends st0 r1.2 ∧ TermIdxsInBounds r1.2 r1.1 := by
    dsimp only [r1]; rw [← Array.foldl_toList]
    exact dddStep301_wf meta_ _ _ _ hst0WF (termIdxsInBounds_empty _ _)
  have hr2 := nodeSddOuterStep_wf sk meta_ tb gLo gMaxAll allow (List.range K) #[] r1.2 hr1.1
    (fun _ h => by simp at h)
  have hr3 : r3.1.size = K ∧ TermBuilderWF r3.2 ∧ TermBuilderExtends r2.2 r3.2 ∧
      (∀ k, ∀ x ∈ r3.1.getD k [], TermIdxsInBounds r3.2 x.2.2.2) ∧
      ((meta_.ears.toList.map (fun (_, _, fm, _) => fm)).Nodup →
        (∀ e ∈ meta_.ears.toList, e.2.2.1 < K) →
        ∀ rep fu fm fv, (rep, fu, fm, fv) ∈ meta_.ears.toList →
          ∀ gf gm gv,
            gLo ≤ gf → gf ≤ cert.gmc → allow fu gf = true →
            1 ≤ gm → gm ≤ cert.gmt → allow fm gm = true →
            gLo ≤ gv → gv ≤ cert.gmc → allow fv gv = true →
            ∃ ect, (gf, gm, gv, ect) ∈ r3.1.getD fm []) := by
    dsimp only [r3]; rw [← Array.foldl_toList]
    have h := earOuterStep_wf cert sk meta_ gLo allow meta_.ears.toList (Array.replicate K []) r2.2 hr2.1
      (fun k x hx => by
        by_cases hk : k < K
        · rw [array_getD_eq_getElem (Array.replicate K []) (by simp; exact hk), Array.getElem_replicate] at hx
          cases hx
        · rw [Array.getD] at hx; simp only [Array.size_replicate, hk, ↓reduceDIte] at hx; cases hx)
    refine ⟨by simpa using h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    intro hnd hlt
    exact h.2.2.2.2.1 hnd (fun e he => by simp; exact hlt e he)
  -- Induct over `List.range K` for `r4`
  have hStepLoop : ∀ (n : Nat) (hn : n ≤ K),
      let out := (List.range n).foldl (rawStepT cert sk meta_ tb gLo gMaxAll allow scIdx ring r2.1 r3.1) (#[], r3.2)
      out.1.size = n ∧ TermBuilderWF out.2 ∧ TermBuilderExtends r3.2 out.2 ∧
      (∀ t < n, ∀ e ∈ (out.1.getD t #[]).toList,
        RawEdgeConsistent states out.2.fList.size out.2.bList.size e) ∧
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
              ∀ gf ect, (gf, sc.1, sn.1, ect) ∈ r3.1.getD pCur [] →
                ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
                  psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, gf, tm) ∈
                  (out.1.getD t #[]).toList
            else
              ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
                psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, 0, tm) ∈
                (out.1.getD t #[]).toList) ∧
      (cert.c2Flag ≠ 0 → ∀ t < n,
        let pCur := ring.getD t 0
        let pNxt := (pCur + 1) % K
        ∀ sc sn : K301LocalState,
          k301ValidState gMaxAll sc = true → k301ValidState gMaxAll sn = true →
          allow pCur sc.1 = true → allow pNxt sn.1 = true →
          ∀ capBAdd, k301ValidCapStep gLo cert.gmt sc sn capBAdd = true →
            ∃ tot, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
              false, 0, false, 0, false, true, capBAdd, 0, tot) ∈
              (out.1.getD t #[]).toList) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨rfl, hr3.2.1, termBuilderExtends_refl _, fun _ h => by omega,
        fun _ h => by omega, fun _ _ h => by omega⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hszP, hwfP, hextP, hconsP, hordP, hcapP⟩ := ih (by omega)
      generalize hPrevEq : (List.range k).foldl (rawStepT cert sk meta_ tb gLo gMaxAll allow scIdx ring r2.1 r3.1) (#[], r3.2) = prev at hszP hwfP hextP hconsP hordP hcapP ⊢
      rcases prev with ⟨prevArr, prevSt⟩
      set pCur := ring.getD k 0
      set pPrev := (pCur + K - 1) % K
      set pNxt := (pCur + 1) % K
      set isEarStep := meta_.earFu.contains pCur || meta_.earFm.contains pCur
      set isFm := meta_.earFm.contains pCur
      have hext2P := termBuilderExtends_trans hr3.2.2.1 hextP
      have hSc := rawScStep_wf cert sk meta_ tb gLo allow r2.1 r3.1 pCur pPrev pNxt isEarStep isFm hm
        states [] prevSt (fun _ h => h) hwfP
        (fun row hr opt ho tm ht => termIdxsInBounds_mono hext2P (hr2.2.2 row hr opt ho tm ht))
        (fun x hx => termIdxsInBounds_mono hextP (hr3.2.2.2.1 pCur x hx))
        (fun _ h => by cases h)
      unfold rawStepT
      dsimp only
      generalize hStepEq : states.foldl
        (rawScStep cert sk meta_ tb gLo gMaxAll allow scIdx r2.1 r3.1 pCur pPrev pNxt isEarStep isFm)
        ([], prevSt) = stepRes at hSc ⊢
      rcases stepRes with ⟨edgesT, sNext⟩
      refine ⟨by simp [hszP], hSc.1, termBuilderExtends_trans hextP hSc.2.1, ?_, ?_, ?_⟩
      · intro t ht e he
        by_cases htk : t < k
        · rw [array_push_getD_lt prevArr _ #[] (by rw [hszP]; exact htk)] at he
          exact rawEdgeConsistent_mono hSc.2.1.fLe hSc.2.1.bLe (hconsP t htk e he)
        · have heq : t = k := by omega
          subst heq
          have hgetEq : (prevArr.push edgesT.toArray).getD t #[] = edgesT.toArray := by
            rw [← hszP]; exact array_push_getD_eq prevArr _ #[]
          rw [hgetEq] at he
          exact hSc.2.2.2.1 e he
      · intro t ht
        by_cases htk : t < k
        · rw [array_push_getD_lt prevArr _ #[] (by rw [hszP]; exact htk)]
          exact hordP t htk
        · have heq : t = k := by omega
          subst heq
          dsimp only
          have hgetEq : (prevArr.push edgesT.toArray).getD t #[] = edgesT.toArray := by
            rw [← hszP]; exact array_push_getD_eq prevArr _ #[]
          rw [hgetEq]
          intro sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
          have hscM := d3States_mem_of_valid hm hscV
          have hsnM := d3NextStates_mem_of_valid hm hsnV hstepV
          have hidxC := scIdx_eq_k301LocalCode hm hscV
          have hidxN := scIdx_eq_k301LocalCode hm hsnV
          have hO := hSc.2.2.2.2.1 sc hscM hallC sn hsnM hallN psIn psOr psOut mBef mAft hseq
          cases hfm : meta_.earFm.contains (ring.getD t 0) with
          | false =>
            have hO' : ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, 0, tm) ∈ edgesT := by
              simpa only [isFm, pCur, hfm, Bool.false_eq_true, ↓reduceIte] using hO
            obtain ⟨tm, htm⟩ := hO'
            exact ⟨tm, by simpa only [scIdx, states, hidxC, hidxN] using htm⟩
          | true =>
            intro gf ect hect
            have hO' : ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                !psIn.1 && psOut.1, false, 0, gf, tm) ∈ edgesT := by
              have hO'' : ∀ gf ect, (gf, sc.1, sn.1, ect) ∈ r3.1.getD pCur [] →
                  ∃ tm, (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2,
                    !psIn.1 && psOut.1, false, 0, gf, tm) ∈ edgesT := by
                simpa only [isFm, pCur, hfm, ↓reduceIte] using hO
              exact hO'' gf ect hect
            obtain ⟨tm, htm⟩ := hO'
            exact ⟨tm, by simpa only [scIdx, states, hidxC, hidxN] using htm⟩
      · intro hc2ne t ht
        by_cases htk : t < k
        · rw [array_push_getD_lt prevArr _ #[] (by rw [hszP]; exact htk)]
          exact hcapP hc2ne t htk
        · have heq : t = k := by omega
          subst heq
          dsimp only
          have hgetEq : (prevArr.push edgesT.toArray).getD t #[] = edgesT.toArray := by
            rw [← hszP]; exact array_push_getD_eq prevArr _ #[]
          rw [hgetEq]
          intro sc sn hscV hsnV hallC hallN capBAdd hcapV
          obtain ⟨sA, sB, hloA, hsAV, hloB, hsBV, hsum, h1, h2, h3⟩ := k301ValidCapStep_iff.mp hcapV
          have hhiA : sA.1 ≤ cert.gmt := by
            unfold k301ValidState at hsAV; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsAV; exact hsAV.1
          have hhiB : sB.1 ≤ cert.gmt := by
            unfold k301ValidState at hsBV; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsBV; exact hsBV.1
          have hsAVM := k301ValidState_mono (le_max_right cert.gmc cert.gmt) hsAV
          have hsBVM := k301ValidState_mono (le_max_right cert.gmc cert.gmt) hsBV
          have hscM := d3States_mem_of_valid hm hscV
          have hsAM := d3NextStates_mem_of_valid hm hsAVM h1
          have hsBM := d3NextStates_mem_of_valid hm hsBVM h2
          have hsnM := d3NextStates_mem_of_valid hm hsnV h3
          obtain ⟨tot, htot⟩ := hSc.2.2.2.2.2 hc2ne sc hscM hallC 0 sA sB sn (by simp)
            hsAM hloA hhiA hsBM hloB hhiB hsnM hallN
          have hidxC := scIdx_eq_k301LocalCode hm hscV
          have hidxN := scIdx_eq_k301LocalCode hm hsnV
          refine ⟨tot, ?_⟩
          have htot' : (scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, sA.1 + sB.1, 0, tot) ∈ edgesT := htot
          rw [← hsum]
          simpa only [scIdx, states, hidxC, hidxN] using htot'
  obtain ⟨h4Sz, h4WF, h4Ext, h4Cons, h4Ord, h4Cap⟩ := hStepLoop K le_rfl
  have hext14 := termBuilderExtends_trans hr2.2.1 (termBuilderExtends_trans hr3.2.2.1 h4Ext)
  refine ⟨h4Sz, h4WF, termIdxsInBounds_mono hext14 hr1.2.2, h4Cons, ?_, h4Cap⟩
  intro t ht sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
  have hO := h4Ord t ht sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq
  cases hfm : meta_.earFm.contains (ring.getD t 0) with
  | false =>
    change ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
      psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, 0, tm) ∈
      (r4.1.getD t #[]).toList
    simpa only [hfm, Bool.false_eq_true, ↓reduceIte] using hO
  | true =>
    intro hwfSk h1Sc hhiSc hloSn hhiSn gf hloGf hhiGf hallPrev
    unfold skel301WellFormed at hwfSk
    simp only [Bool.and_eq_true] at hwfSk
    have hndFm : meta_.earFm.Nodup := (listNoDupBool_iff _).mp hwfSk.1.2
    have hAllEar := Array.all_eq_true.mp hwfSk.2
    have hfmMem : ring.getD t 0 ∈ meta_.earFm := by simpa [List.contains_eq_mem] using hfm
    have hearFmDef : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
      unfold meta_ mkSkelMeta301; simp [Array.toList_map]
    rw [hearFmDef, List.mem_map] at hfmMem
    obtain ⟨⟨rep, fu, fm, fv⟩, hearMem, hfmEq⟩ := hfmMem
    dsimp only at hfmEq
    have hEarP : fm < K ∧ fu = (fm + K - 1) % K ∧ fv = (fm + 1) % K := by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hearMem
      have hiA : idx < meta_.ears.size := by simpa using hidx
      have hp := hAllEar idx hiA
      rw [← Array.getElem_toList, hget] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2⟩
    have hAllLt : ∀ e ∈ meta_.ears.toList, e.2.2.1 < K := by
      intro e he
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
      have hiA : idx < meta_.ears.size := by simpa using hidx
      have hp := hAllEar idx hiA
      rw [← Array.getElem_toList, hget] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1.1.1
    obtain ⟨ect, hect⟩ := hr3.2.2.2.2 (hearFmDef ▸ hndFm) hAllLt rep fu fm fv hearMem
      gf sc.1 sn.1 hloGf hhiGf (by rw [hEarP.2.1, hfmEq]; exact hallPrev)
      h1Sc hhiSc (by rw [hfmEq]; exact hallC) hloSn hhiSn (by rw [hEarP.2.2, hfmEq]; exact hallN)
    rw [hfmEq] at hect
    have hO' : ∀ gf ect, (gf, sc.1, sn.1, ect) ∈ r3.1.getD (ring.getD t 0) [] →
        ∃ tm, (k301LocalCode sc, k301LocalCode sn, sc.1, sn.1,
          psIn.1, psIn.2, psOut.1, psOut.2, !psIn.1 && psOut.1, false, 0, gf, tm) ∈
          (r4.1.getD t #[]).toList := by
      simpa only [hfm, ↓reduceIte] using hO
    exact hO' gf ect hect

/-! ### 6B. `dpFilter_posAllowed_props`, `mkItem301RawCert`, `K301OnlineTransitionComplete` & `buildAndCheckItem301_sound` -/

private theorem validateGBoundsAux_mem {K gLo gmc gmt : Nat} {earTips : List Nat} :
    ∀ (L : List (Nat × Nat × Nat)) (seen : List Nat),
      validateGBoundsAux K gLo gmc gmt earTips seen L = true →
      ∀ idx lo hi, (idx, lo, hi) ∈ L →
        idx < K ∧
        (if earTips.contains idx then max 1 gLo else gLo) ≤ lo ∧
        lo ≤ hi ∧
        hi ≤ (if earTips.contains idx then gmt else gmc) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ h; cases h
  | cons x rest ih =>
    intro seen hv idx lo hi hm
    rcases x with ⟨i0, l0, h0⟩
    unfold validateGBoundsAux at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | hrm
    · exact ⟨hv.1.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2⟩
    · exact ih (i0 :: seen) hv.2 idx lo hi hrm

/-- Exact correspondence between rotated `dpCert.filter` position bounds (`posLo`/`posHi`),
`rotEarFm`/`rotEarFu`, and `allowedG301` on `ring.getD t 0` (derived directly from
`checkDPSchemaMode dpCert = true`). -/
theorem dpFilter_posAllowed_props
    (cert : K301FullCert) (sk : Skel301) (mother : K301FullMother) (item : K301FullItem)
    (fixedTerm : Array Nat × Array Nat × Int) (rawSteps : Array (Array RawEdge301))
    (faceBounds bndBounds : Array Int)
    (hSchema : checkDPSchemaMode (mkItem301DPCert cert sk mother item fixedTerm rawSteps faceBounds bndBounds) = true) :
    let dp := mkItem301DPCert cert sk mother item fixedTerm rawSteps faceBounds bndBounds
    let meta_ := mkSkelMeta301 sk cert.modeId
    let K := sk.K
    let gLo := if cert.modeId == 2 then 1 else 0
    let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
    3 ≤ K ∧
    (∀ t < K, ring.getD ((t + 1) % K) 0 = (ring.getD t 0 + 1) % K) ∧
    (∀ t < K, 0 < t → ring.getD (t - 1) 0 = (ring.getD t 0 + K - 1) % K) ∧
    (∀ t < K, dp.filter.earFm.contains t = meta_.earFm.contains (ring.getD t 0)) ∧
    (∀ t < K, dp.filter.earFu.contains t = meta_.earFu.contains (ring.getD t 0)) ∧
    (∀ t < K, ∀ g,
      dp.filter.posLo.getD t gLo ≤ g → g ≤ dp.filter.posHi.getD t cert.gmc →
      allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt (ring.getD t 0) g = true ∧
      (if meta_.earFm.contains (ring.getD t 0) then max 1 gLo ≤ g ∧ g ≤ cert.gmt
       else gLo ≤ g ∧ g ≤ cert.gmc)) := by
  set dp := mkItem301DPCert cert sk mother item fixedTerm rawSteps faceBounds bndBounds
  set meta_ := mkSkelMeta301 sk cert.modeId
  set K := sk.K
  set gLo := if cert.modeId == 2 then 1 else 0
  set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  set ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  have hSch := hSchema
  unfold checkDPSchemaMode at hSch
  dsimp only [dp, mkItem301DPCert] at hSch
  simp only [Bool.and_eq_true] at hSch
  have hK3 : 3 ≤ K := of_decide_eq_true hSch.1.1.1.1.1.1.1.2
  have hValGB : validateGBounds K gLo cert.gmc cert.gmt dp.filter.earFm
      (cert.gBounds.filterMap fun (idx, lo, hi) =>
        (List.range K).find? (fun t => ring.getD t 0 == idx) |>.map fun t => (t, lo, hi)) = true :=
    hSch.2.2
  have hRingGet (t : Nat) (ht : t < K) : ring.getD t 0 = (fu0 + t) % K := by
    rw [array_getD_eq_getElem ring (by simp [ring]; exact ht)]
    simp [ring]
  have hRingNext (t : Nat) (ht : t < K) : ring.getD ((t + 1) % K) 0 = (ring.getD t 0 + 1) % K := by
    rw [hRingGet ((t + 1) % K) (Nat.mod_lt _ (by omega)), hRingGet t ht]
    rw [Nat.add_mod fu0, Nat.mod_mod_of_dvd _ (dvd_refl K), ← Nat.add_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hRingPrev (t : Nat) (ht : t < K) (hpos : 0 < t) :
      ring.getD (t - 1) 0 = (ring.getD t 0 + K - 1) % K := by
    rw [hRingGet (t - 1) (by omega), hRingGet t ht]
    have hlt : (fu0 + t) % K < K := Nat.mod_lt _ (by omega)
    have h1 : (fu0 + t) % K + K - 1 = (fu0 + t) % K + (K - 1) := by omega
    rw [h1, Nat.mod_add_mod, show fu0 + t + (K - 1) = (fu0 + (t - 1)) + K by omega, Nat.add_mod_right]
  have hEarFmEq (t : Nat) (ht : t < K) : dp.filter.earFm.contains t = meta_.earFm.contains (ring.getD t 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [dp, mkItem301DPCert, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ht, h⟩⟩
  have hEarFuEq (t : Nat) (ht : t < K) : dp.filter.earFu.contains t = meta_.earFu.contains (ring.getD t 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [dp, mkItem301DPCert, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ht, h⟩⟩
  have hRingInj : ∀ t1 t2, t1 < K → t2 < K → ring.getD t1 0 = ring.getD t2 0 → t1 = t2 := by
    intro t1 t2 ht1 ht2 heq
    rw [hRingGet t1 ht1, hRingGet t2 ht2] at heq
    have h1 : (fu0 % K + t1) % K = (fu0 % K + t2) % K := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
    have hmod : fu0 % K < K := Nat.mod_lt _ (by omega)
    set r := fu0 % K
    by_cases ha : r + t1 < K <;> by_cases hb : r + t2 < K
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
    · rw [Nat.mod_eq_of_lt ha,
          show r + t2 = (r + t2 - K) + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt hb,
          show r + t1 = (r + t1 - K) + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [show r + t1 = (r + t1 - K) + K by omega, Nat.add_mod_right,
          show r + t2 = (r + t2 - K) + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hFindRing (t : Nat) (ht : t < K) :
      (List.range K).find? (fun u => ring.getD u 0 == ring.getD t 0) = some t := by
    have hex : ∃ u, (List.range K).find? (fun x => ring.getD x 0 == ring.getD t 0) = some u := by
      cases hf : (List.range K).find? (fun x => ring.getD x 0 == ring.getD t 0) with
      | some u => exact ⟨u, rfl⟩
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
        simp at hnone
    obtain ⟨u, hu⟩ := hex
    have huMem := List.mem_of_find?_eq_some hu
    have huEq := List.find?_some hu
    simp only [List.mem_range] at huMem
    simp only [beq_iff_eq] at huEq
    have htu := hRingInj u t huMem ht huEq
    subst htu; exact hu
  refine ⟨hK3, hRingNext, hRingPrev, hEarFmEq, hEarFuEq, ?_⟩
  intro t ht g hlo hhi
  have hPosLo : dp.filter.posLo.getD t gLo =
      match cert.gBounds.find? (fun (idx, _, _) => idx == ring.getD t 0) with
      | some (_, lo, _) => lo
      | none => if meta_.earFm.contains (ring.getD t 0) then max 1 gLo else gLo := by
    dsimp only [dp, mkItem301DPCert]
    rw [array_getD_eq_getElem _ (by simp; exact ht), Array.getElem_ofFn]
  have hPosHi : dp.filter.posHi.getD t cert.gmc =
      match cert.gBounds.find? (fun (idx, _, _) => idx == ring.getD t 0) with
      | some (_, _, hi) => hi
      | none => if meta_.earFm.contains (ring.getD t 0) then cert.gmt else cert.gmc := by
    dsimp only [dp, mkItem301DPCert]
    rw [array_getD_eq_getElem _ (by simp; exact ht), Array.getElem_ofFn]
  rw [hPosLo] at hlo; rw [hPosHi] at hhi
  unfold allowedG301
  cases hfg : cert.gBounds.find? (fun (idx, _, _) => idx == ring.getD t 0) with
  | none =>
    simp only [hfg] at hlo hhi ⊢
    cases hfm : meta_.earFm.contains (ring.getD t 0) <;>
      simp only [hfm, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hlo hhi ⊢
    · exact ⟨⟨hlo, hhi⟩, hlo, hhi⟩
    · exact ⟨⟨by omega, hhi⟩, hlo, hhi⟩
  | some triple =>
    rcases triple with ⟨idx, lo, hi⟩
    simp only [hfg] at hlo hhi ⊢
    have hMemGB := List.mem_of_find?_eq_some hfg
    have hIdxEq : idx = ring.getD t 0 := by simpa using List.find?_some hfg
    subst hIdxEq
    have hInRot : (t, lo, hi) ∈
        (cert.gBounds.filterMap fun (idx', lo', hi') =>
          (List.range K).find? (fun u => ring.getD u 0 == idx') |>.map fun u => (u, lo', hi')) := by
      rw [List.mem_filterMap]
      refine ⟨(ring.getD t 0, lo, hi), hMemGB, ?_⟩
      dsimp only
      rw [hFindRing t ht]; rfl
    have hV := validateGBoundsAux_mem _ [] hValGB t lo hi hInRot
    rw [hEarFmEq t ht] at hV
    cases hfm : meta_.earFm.contains (ring.getD t 0) <;>
      simp only [hfm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hV ⊢
    · exact ⟨⟨⟨hlo, hhi⟩, by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨⟨⟨hlo, hhi⟩, by omega, by omega⟩, by omega, by omega⟩

/-! ### 6B. Full-Edge Materialized `rawCert`, `K301OnlineTransitionComplete` & `buildAndCheckItem301_sound` -/

/-- Unreachable dead `earCarryG` dummy edges for ear-tip steps `t ∈ rotEarFm` where
`!(gLo ≤ cg && allow pPrev cg)` (never reached under `ReachableEarCarry`, and ensuring
total `carryG ≤ gHi` coverage in `CyclicDP.AutomatonSpec.K301TransitionComplete`). -/
def mkDeadEarEdges301 (cert : K301FullCert) (sk : Skel301) (t : Nat) : Array DPTransEdge :=
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let gMaxAll := max cert.gmc cert.gmt
  let states := d3States cert.modeId gMaxAll
  let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun u : Fin K => (fu0 + u.val) % K
  let pCur := ring.getD t 0
  let pPrev := (pCur + K - 1) % K
  let pNxt := (pCur + 1) % K
  let scIdx (sc : Nat × Nat) : Nat :=
    match states.findIdx? (· == sc) with | some k => k | none => 0
  if !meta_.earFm.contains pCur then #[]
  else
    let dummyTerm : Array TableTermSpec := #[⟨#[], #[], 0⟩]
    let es : List DPTransEdge :=
      states.flatMap fun sc =>
        if !allow pCur sc.1 then []
        else
          (d3NextStates cert.modeId gMaxAll sc).flatMap fun sn =>
            if !allow pNxt sn.1 then []
            else
              (psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode).flatMap
                fun (psIn, _, psOut, _, _) =>
                  let isCut := !psIn.1 && psOut.1
                  (List.range (cert.gmc + 1)).filterMap fun cg =>
                    if !(gLo ≤ cg && allow pPrev cg) then
                      some { srcLocal := scIdx sc, dstLocal := scIdx sn,
                             gCur := sc.1, gNext := sn.1,
                             srcE1Used := psIn.1, srcE1Prox := psIn.2,
                             dstE1Used := psOut.1, dstE1Prox := psOut.2,
                             isCutStep := isCut, isCapStep := false, capBAdd := 0,
                             earCarryG := cg, tableTerms := dummyTerm }
                    else none
    es.toArray

/-- Materialized full-edge `FixedSkeletonDPCert` preserving ALL uncollapsed raw edges from
`buildItem301RawGraph` (both cap diagonals `diag = 0, 1`, all `(sA, sB)` pairs, and all `e1`
move sequences) plus unreachable dead `earCarryG` edges and widened `startStates`. -/
def mkItem301RawCert (cert : K301FullCert) (sk : Skel301)
    (mother : K301FullMother) (item : K301FullItem)
    (fixedTerm : Array Nat × Array Nat × Int) (rawSteps : Array (Array RawEdge301))
    (faceBounds bndBounds : Array Int) : FixedSkeletonDPCert :=
  let dp := mkItem301DPCert cert sk mother item fixedTerm rawSteps faceBounds bndBounds
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let gMaxAll := max cert.gmc cert.gmt
  let states := d3States cert.modeId gMaxAll
  let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  let stateArr := states.toArray
  let rawStartStates := (List.range stateArr.size).foldl (fun acc idx =>
    let sc := stateArr.getD idx (0, 0)
    if gLo ≤ sc.1 && sc.1 ≤ cert.gmc && allow ring[0]! sc.1 then
      acc.push (idx, sc.1)
    else acc) #[]
  let rawStepEdges := Array.ofFn fun t : Fin K =>
    ((rawSteps.getD t.val #[]).map rawEdgeToDPTransEdge) ++ mkDeadEarEdges301 cert sk t.val
  { dp with startStates := rawStartStates, stepEdges := rawStepEdges }

private theorem foldl_range_filterPush_mem {α : Type*} (f : Nat → α) (p : Nat → Bool) :
    ∀ (L : List Nat) (acc : Array α) (x : α),
      x ∈ (L.foldl (fun a idx => if p idx then a.push (f idx) else a) acc).toList ↔
        x ∈ acc.toList ∨ ∃ idx ∈ L, p idx = true ∧ x = f idx := by
  intro L
  induction L with
  | nil => intro acc x; simp
  | cons idx rest ih =>
    intro acc x
    simp only [List.foldl_cons]
    by_cases hp : p idx = true
    · simp only [hp, ↓reduceIte, ih, Array.toList_push, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ((ha | rfl) | ⟨j, hj, hpj, rfl⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨idx, Or.inl rfl, hp, rfl⟩
        · exact Or.inr ⟨j, Or.inr hj, hpj, rfl⟩
      · rintro (ha | ⟨j, rfl | hj, hpj, rfl⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨j, hj, hpj, rfl⟩
    · have hpf : p idx = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro (ha | ⟨j, hj, hpj, rfl⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨j, Or.inr hj, hpj, rfl⟩
      · rintro (ha | ⟨j, rfl | hj, hpj, rfl⟩)
        · exact Or.inl ha
        · rw [hpf] at hpj; exact Bool.noConfusion hpj
        · exact Or.inr ⟨j, hj, hpj, rfl⟩

private theorem mkDeadEarEdges301_props (cert : K301FullCert) (sk : Skel301) (t : Nat) :
    let meta_ := mkSkelMeta301 sk cert.modeId
    let K := sk.K
    let gLo := if cert.modeId == 2 then 1 else 0
    let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    let ring := Array.ofFn fun u : Fin K => (fu0 + u.val) % K
    let pCur := ring.getD t 0
    let pPrev := (pCur + K - 1) % K
    (∀ tr ∈ (mkDeadEarEdges301 cert sk t).toList,
      meta_.earFm.contains pCur = true ∧
      ¬(gLo ≤ tr.earCarryG ∧ allow pPrev tr.earCarryG = true) ∧
      tr.tableTerms = #[⟨#[], #[], 0⟩]) ∧
    (cert.modeId = 1 ∨ cert.modeId = 3 →
      meta_.earFm.contains pCur = true →
      ∀ sc sn : K301LocalState,
        k301ValidState (max cert.gmc cert.gmt) sc = true →
        k301ValidState (max cert.gmc cert.gmt) sn = true →
        k301ValidStep sc sn = true →
        allow pCur sc.1 = true →
        allow ((pCur + 1) % K) sn.1 = true →
        ∀ psIn psOr psOut mBef mAft,
          (psIn, psOr, psOut, mBef, mAft) ∈
            psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode →
          ∀ cg ≤ cert.gmc, ¬(gLo ≤ cg ∧ allow pPrev cg = true) →
            { srcLocal := k301LocalCode sc, dstLocal := k301LocalCode sn,
              gCur := sc.1, gNext := sn.1,
              srcE1Used := psIn.1, srcE1Prox := psIn.2,
              dstE1Used := psOut.1, dstE1Prox := psOut.2,
              isCutStep := !psIn.1 && psOut.1, isCapStep := false, capBAdd := 0,
              earCarryG := cg, tableTerms := #[⟨#[], #[], 0⟩] } ∈
              (mkDeadEarEdges301 cert sk t).toList) := by
  unfold mkDeadEarEdges301
  dsimp only
  set meta_ := mkSkelMeta301 sk cert.modeId
  set K := sk.K
  set gLo := if cert.modeId == 2 then 1 else 0
  set gMaxAll := max cert.gmc cert.gmt
  set states := d3States cert.modeId gMaxAll
  set allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  set ring := Array.ofFn fun u : Fin K => (fu0 + u.val) % K
  set pCur := ring.getD t 0
  set pPrev := (pCur + K - 1) % K
  set pNxt := (pCur + 1) % K
  constructor
  · intro tr htr
    by_cases hfm : meta_.earFm.contains pCur = true
    · simp only [hfm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htr
      change tr ∈ states.flatMap _ at htr
      rw [List.mem_flatMap] at htr
      obtain ⟨sc, _, htr⟩ := htr
      split at htr
      · cases htr
      · rw [List.mem_flatMap] at htr
        obtain ⟨sn, _, htr⟩ := htr
        split at htr
        · cases htr
        · rw [List.mem_flatMap] at htr
          obtain ⟨⟨psIn, _, psOut, _, _⟩, _, htr⟩ := htr
          rw [List.mem_filterMap] at htr
          obtain ⟨cg, _, hopt⟩ := htr
          split at hopt
          · next hnot =>
            simp only [Option.some.injEq] at hopt
            subst hopt
            refine ⟨hfm, ?_, rfl⟩
            rintro ⟨h1, h2⟩
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
            rcases hnot with hlt | hf
            · exact hlt h1
            · rw [h2] at hf; exact Bool.noConfusion hf
          · cases hopt
    · simp only [Bool.eq_false_iff.mpr hfm, Bool.not_false, ↓reduceIte] at htr
      simp at htr
  · intro hm hfm sc sn hscV hsnV hstepV hallC hallN psIn psOr psOut mBef mAft hseq cg hcg hnot
    simp only [hfm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_flatMap]
    refine ⟨sc, d3States_mem_of_valid hm hscV, ?_⟩
    simp only [hallC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨sn, d3NextStates_mem_of_valid hm hsnV hstepV, ?_⟩
    simp only [hallN, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    refine ⟨(psIn, psOr, psOut, mBef, mAft), hseq, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨cg, List.mem_range.mpr (by omega), ?_⟩
    have hcond : (!(decide (gLo ≤ cg) && allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt pPrev cg)) = true := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : gLo ≤ cg
      · right; exact Bool.eq_false_iff.mpr (fun h2 => hnot ⟨h1, h2⟩)
      · left; exact h1
    dsimp only
    rw [hcond]
    simp only [↓reduceIte, Option.some.injEq]
    have hidxC := scIdx_eq_k301LocalCode hm hscV
    have hidxN := scIdx_eq_k301LocalCode hm hsnV
    simp only [states, hidxC, hidxN]

private theorem preweightStepEdges_go_some_of_eval {cert : FixedSkeletonDPCert} :
    ∀ (L : List DPTransEdge),
      (∀ e ∈ L, ∃ w, evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
        e.tableTerms.toList = some w) →
      ∃ out, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightStepEdges.go cert L = some out := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons e rest ih =>
    intro hL
    obtain ⟨w, hw⟩ := hL e List.mem_cons_self
    obtain ⟨out, hout⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    exact ⟨(e, w) :: out, by simp [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightStepEdges.go, hw, hout]⟩

private theorem preweightAllSteps_some_of_eval {cert : FixedSkeletonDPCert} :
    (∀ t < cert.K, ∀ e ∈ (cert.stepEdges.getD t #[]).toList,
      ∃ w, evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
        e.tableTerms.toList = some w) →
    ∃ out, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightAllSteps cert = some out := by
  intro hAll
  suffices hgo : ∀ n ≤ cert.K, ∃ out, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightAllSteps.go cert n = some out by
    obtain ⟨out, hout⟩ := hgo cert.K le_rfl
    exact ⟨out.toArray, by unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightAllSteps; rw [hout]; rfl⟩
  intro n
  induction n with
  | zero => intro _; exact ⟨[], rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨acc, hacc⟩ := ih (by omega)
    obtain ⟨cur, hcur⟩ := preweightStepEdges_go_some_of_eval (cert := cert)
      (cert.stepEdges.getD k #[]).toList (hAll k (by omega))
    exact ⟨acc ++ [cur], by
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightAllSteps.go DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightStepEdges
      rw [hacc, hcur]⟩

/-- **Soundness of Full-Edge `rawCert`**:
if the online checker's bucketed DP passes on `dpCert` (`checkFixedSkeletonDPBucketed dpCert = true`),
then the full-edge materialized certificate `rawCert` (retaining ALL uncollapsed `rawSteps` edges
plus unreachable dead `earCarryG` edges) satisfies `FixedSkeletonDP.checkFixedSkeletonDP rawCert = true`. -/
theorem mkItem301RawCert_check
    (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (mother : K301FullMother) (item : K301FullItem)
    (faceBounds bndBounds : Array Int)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3)
    (hwfSk : skel301WellFormed cert sk = true)
    (hfbSz : faceBounds.size = (buildItem301RawGraph cert sk tb).2.2.fList.size)
    (hbbSz : bndBounds.size = (buildItem301RawGraph cert sk tb).2.2.bList.size)
    (hChk : checkFixedSkeletonDPBucketed
      (mkItem301DPCert cert sk mother item
        (buildItem301RawGraph cert sk tb).1 (buildItem301RawGraph cert sk tb).2.1
        faceBounds bndBounds) = true) :
    checkFixedSkeletonDP
      (mkItem301RawCert cert sk mother item
        (buildItem301RawGraph cert sk tb).1 (buildItem301RawGraph cert sk tb).2.1
        faceBounds bndBounds) = true := by
  set res := buildItem301RawGraph cert sk tb
  set dp := mkItem301DPCert cert sk mother item res.1 res.2.1 faceBounds bndBounds
  set raw := mkItem301RawCert cert sk mother item res.1 res.2.1 faceBounds bndBounds
  have hChkCopy := hChk
  unfold checkFixedSkeletonDPBucketed at hChkCopy
  simp only [Bool.and_eq_true, checkMotherTableDiffsArr_eq] at hChkCopy
  have hSchDP : checkDPSchemaMode dp = true := hChkCopy.1.1
  have hMDP : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkMotherTableDiffs dp = true := hChkCopy.1.2
  have hProps := dpFilter_posAllowed_props cert sk mother item res.1 res.2.1 faceBounds bndBounds hSchDP
  have hK3 : 3 ≤ sk.K := hProps.1
  have hRawG := buildItem301RawGraph_wf_and_complete cert sk tb hm (by omega)
  have hSchRaw : checkDPSchemaMode raw = true := by
    have hSzDP : dp.stepEdges.size = sk.K := by
      dsimp only [dp, mkItem301DPCert]
      rw [Array.size_map]; exact hRawG.1
    have hSzRaw : raw.stepEdges.size = sk.K := by
      simp [raw, mkItem301RawCert]
    have hEq : checkDPSchemaMode raw = checkDPSchemaMode dp := by
      unfold checkDPSchemaMode
      simp only [show raw.den = dp.den from rfl, show raw.kTables = dp.kTables from rfl,
        show raw.K = dp.K from rfl, show raw.filter = dp.filter from rfl,
        show raw.fixedTerms = dp.fixedTerms from rfl, show raw.schemaMode = dp.schemaMode from rfl,
        show raw.d = dp.d from rfl, show raw.nTarget = dp.nTarget from rfl,
        show raw.BFull = dp.BFull from rfl, hSzRaw, hSzDP]
    rw [hEq]; exact hSchDP
  have hMRaw : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkMotherTableDiffs raw = true := hMDP
  have hStarts : ∀ s0 g0, (s0, g0) ∈ raw.startStates.toList → g0 ≤ raw.filter.B0 →
      (s0, g0) ∈ dp.startStates.toList := by
    intro s0 g0 hm0 hgLe
    set meta_ := mkSkelMeta301 sk cert.modeId
    set gLo := if cert.modeId == 2 then 1 else 0
    set states := d3States cert.modeId (max cert.gmc cert.gmt)
    set stateArr := states.toArray
    set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    set ring := Array.ofFn fun t : Fin sk.K => (fu0 + t.val) % sk.K
    set allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    have h1 := (foldl_range_filterPush_mem
      (fun idx => (idx, (stateArr.getD idx (0, 0)).1))
      (fun idx => let sc := stateArr.getD idx (0, 0); gLo ≤ sc.1 && sc.1 ≤ cert.gmc && allow ring[0]! sc.1)
      (List.range stateArr.size) #[] (s0, g0)).mp hm0
    rcases h1 with hnil | ⟨idx, hidx, hcond, hpair⟩
    · simp at hnil
    · cases hpair
      dsimp only [dp, mkItem301DPCert]
      rw [foldl_range_filterPush_mem
        (fun idx => (idx, (stateArr.getD idx (0, 0)).1))
        (fun idx => let sc := stateArr.getD idx (0, 0); gLo ≤ sc.1 && sc.1 ≤ cert.gmc && sc.1 ≤ (cert.B - if cert.e1Flag != 0 then 1 else 0) && allow ring[0]! sc.1)]
      right
      refine ⟨s0, hidx, ?_, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
      exact ⟨⟨⟨hcond.1.1, hcond.1.2⟩, hgLe⟩, hcond.2⟩
  have hPre1 : ∃ w1, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.preweightAllSteps raw = some w1 := by
    apply preweightAllSteps_some_of_eval
    intro t ht e he
    have htK : t < sk.K := ht
    have hStepT : raw.stepEdges.getD t #[] =
        ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge) ++ mkDeadEarEdges301 cert sk t := by
      dsimp only [raw, mkItem301RawCert]
      rw [array_getD_eq_getElem _ (by simp; exact htK), Array.getElem_ofFn]
    rw [hStepT, Array.toList_append, List.mem_append] at he
    rcases he with hlive | hdead
    · rw [Array.toList_map, List.mem_map] at hlive
      obtain ⟨re, hre, rfl⟩ := hlive
      have hC := hRawG.2.2.2.1 t htK re hre
      have hev := evalW_eq_evalTableTerm (den := cert.den)
        (faceBounds := faceBounds) (bndBounds := bndBounds)
        (fun fi hfi => hfbSz ▸ hC.2.2.2.1 fi hfi) (fun bi hbi => hbbSz ▸ hC.2.2.2.2 bi hbi)
      exact ⟨[_], by
        change evalTableTermsVec cert.den 1 faceBounds bndBounds [⟨re.2.2.2.2.2.2.2.2.2.2.2.2.1, re.2.2.2.2.2.2.2.2.2.2.2.2.2.1, re.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩] = some [_]
        unfold evalTableTermsVec evalTableTermsVec.go
        simp only [List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hev]
        rfl⟩
    · have hd := (mkDeadEarEdges301_props cert sk t).1 e hdead
      exact ⟨[0], by simp [evalTableTermsVec, evalTableTermsVec.go, evalTableTerm, sumBoundIdxs,
        hd.2.2, raw, mkItem301RawCert, mkItem301DPCert]⟩
  refine checkFixedSkeletonDP_of_bucketed_dominated raw dp hSchRaw hMRaw
    rfl rfl rfl rfl rfl rfl rfl hStarts hPre1 ?_ hChk
  intro t ht tr1 wv1 htr1 hev1 hreach
  have htK : t < sk.K := ht
  have hResSz : res.2.1.size = sk.K := hRawG.1
  have hStepRaw : raw.stepEdges.getD t #[] =
      ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge) ++ mkDeadEarEdges301 cert sk t := by
    dsimp only [raw, mkItem301RawCert]
    rw [array_getD_eq_getElem _ (by simp; exact htK), Array.getElem_ofFn]
  have hStepDP : dp.stepEdges.getD t #[] =
      dedupStepEdges301 cert.den faceBounds bndBounds (res.2.1.getD t #[]) := by
    dsimp only [dp, mkItem301DPCert]
    rw [array_getD_eq_getElem _ (by rw [Array.size_map, hResSz]; exact htK), Array.getElem_map,
        ← array_getD_eq_getElem res.2.1 (by rw [hResSz]; exact htK) #[]]
  rw [hStepRaw, Array.toList_append, List.mem_append] at htr1
  rcases htr1 with hlive | hdead
  · rw [Array.toList_map, List.mem_map] at hlive
    obtain ⟨re, hre, rfl⟩ := hlive
    have hConsT : ∀ e ∈ (res.2.1.getD t #[]).toList,
        RawEdgeConsistent (d3States cert.modeId (max cert.gmc cert.gmt)) faceBounds.size bndBounds.size e := by
      intro e he
      have hc := hRawG.2.2.2.1 t htK e he
      rw [← hfbSz, ← hbbSz] at hc; exact hc
    obtain ⟨ed, hedMem, hmeta, w1, w2, hw1, hw2, hle⟩ :=
      dedupStepEdges301_dominates (den := cert.den) (faceBounds := faceBounds) (bndBounds := bndBounds) hConsT re hre
    have hev1' : evalTableTermsVec cert.den 1 faceBounds bndBounds (rawEdgeToDPTransEdge re).tableTerms.toList = some wv1 := hev1
    rw [hw1] at hev1'; cases hev1'
    refine ⟨ed, [w2], by rw [hStepDP]; exact hedMem, hw2, hmeta, ?_⟩
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst hj0; exact hle
  · -- Dead unreachable `earCarryG` edge: derive contradiction from `ReachableEarCarry`.
    exfalso
    set meta_ := mkSkelMeta301 sk cert.modeId
    set gLo := if cert.modeId == 2 then 1 else 0
    set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
    set ring := Array.ofFn fun u : Fin sk.K => (fu0 + u.val) % sk.K
    set allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
    obtain ⟨hfmCur, hnotAllow, _⟩ := (mkDeadEarEdges301_props cert sk t).1 tr1 hdead
    have hfmRot : raw.filter.earFm.contains t = true := (hProps.2.2.2.1 t htK).trans hfmCur
    obtain ⟨st, hRecSt, hCgEq⟩ := hreach hfmRot
    -- Extract ear properties from `skel301WellFormed`
    unfold skel301WellFormed at hwfSk
    simp only [Bool.and_eq_true] at hwfSk
    have hAllEar := Array.all_eq_true.mp hwfSk.2
    have hEarProp : ∀ e ∈ meta_.ears.toList,
        e.2.2.1 < sk.K ∧ e.2.1 = (e.2.2.1 + sk.K - 1) % sk.K ∧
        e.2.2.2 = (e.2.2.1 + 1) % sk.K ∧
        meta_.earFm.contains e.2.1 = false ∧ meta_.earFm.contains e.2.2.2 = false := by
      intro e he
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
      have hiA : idx < meta_.ears.size := by simpa using hidx
      have hp := hAllEar idx hiA
      rw [← Array.getElem_toList, hget] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hp
      exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩
    have hearFmDef : meta_.earFm = meta_.ears.toList.map (fun (_, _, fm, _) => fm) := by
      unfold meta_ mkSkelMeta301; simp [Array.toList_map]
    have hearFuDef : meta_.earFu = meta_.ears.toList.map (fun (_, fu, _, _) => fu) := by
      unfold meta_ mkSkelMeta301; simp [Array.toList_map]
    have hfmMem : ring.getD t 0 ∈ meta_.earFm := by simpa [List.contains_eq_mem] using hfmCur
    rw [hearFmDef, List.mem_map] at hfmMem
    obtain ⟨⟨rep, fu, fm, fv⟩, hearMem, hfmEq⟩ := hfmMem
    dsimp only at hfmEq
    -- `t ∉ rotEarFu` because `earFu ∩ earFm = ∅`
    have hNotFuT : raw.filter.earFu.contains t = false := by
      rw [show raw.filter.earFu = dp.filter.earFu from rfl, hProps.2.2.2.2.1 t htK]
      by_contra hc
      have hft := Bool.eq_true_of_not_eq_false hc
      have hfuMem : ring.getD t 0 ∈ meta_.earFu := by simpa [List.contains_eq_mem] using hft
      rw [hearFuDef, List.mem_map] at hfuMem
      obtain ⟨⟨r', fu', fm', fv'⟩, he', he'Eq⟩ := hfuMem
      dsimp only at he'Eq
      have hnot := (hEarProp _ he').2.2.2.1
      rw [he'Eq, hfmCur] at hnot; exact Bool.noConfusion hnot
    -- `0 < t` because `meta_.ears` is nonempty, so `ring[0] = fu0 ∉ earFm`
    have htPos : 0 < t := by
      by_contra ht0
      have htEq : t = 0 := by omega
      subst htEq
      have hszPos : 0 < meta_.ears.size := by
        have hlen : 0 < meta_.ears.toList.length := List.length_pos_of_mem hearMem
        simpa using hlen
      have h0some : meta_.ears[0]? = some (meta_.ears[0]'hszPos) := by
        rw [Array.getElem?_eq_getElem hszPos]
      have hfu0Eq : fu0 = (meta_.ears[0]'hszPos).2.1 := by simp [fu0, h0some]
      have h0mem : meta_.ears[0]'hszPos ∈ meta_.ears.toList := by
        rw [Array.mem_toList_iff]; exact Array.getElem_mem hszPos
      have h0p := hEarProp _ h0mem
      have hfu0Lt : fu0 < sk.K := by
        rw [hfu0Eq, h0p.2.1]; exact Nat.mod_lt _ (by omega)
      have hr0 : ring.getD 0 0 = fu0 := by
        rw [array_getD_eq_getElem ring (by simp [ring]; omega)]
        simp [ring, Nat.mod_eq_of_lt hfu0Lt]
      rw [hr0, hfu0Eq] at hfmCur
      rw [h0p.2.2.2.1] at hfmCur; exact Bool.noConfusion hfmCur
    -- `t - 1 ∈ rotEarFu` because `ring[t - 1] = (fm + K - 1) % K = fu`
    have hPrevEq : ring.getD (t - 1) 0 = fu := by
      rw [hProps.2.2.1 t htK htPos, ← hfmEq, ← (hEarProp _ hearMem).2.1]
    have hFuPrev : raw.filter.earFu.contains (t - 1) = true := by
      rw [show raw.filter.earFu = dp.filter.earFu from rfl, hProps.2.2.2.2.1 (t - 1) (by omega), hPrevEq]
      rw [List.contains_eq_mem, decide_eq_true_eq, hearFuDef, List.mem_map]
      exact ⟨(rep, fu, fm, fv), hearMem, rfl⟩
    -- Extract `posLo[t - 1] ≤ st.earCarryG ≤ posHi[t - 1]` from `ReachableEarCarry`
    unfold ReachableEarCarry at hRecSt
    simp only [hNotFuT, Bool.false_eq_true, ↓reduceIte, htPos, decide_true, hFuPrev, Bool.and_self] at hRecSt
    have hPPrev := hProps.2.2.2.2.2 (t - 1) (by omega) st.earCarryG hRecSt.1 hRecSt.2
    have hNotFmPrev : meta_.earFm.contains (ring.getD (t - 1) 0) = false := by
      rw [hPrevEq]; exact (hEarProp _ hearMem).2.2.2.1
    rw [hNotFmPrev] at hPPrev
    simp only [Bool.false_eq_true, ↓reduceIte] at hPPrev
    rw [hProps.2.2.1 t htK htPos] at hPPrev
    rw [hCgEq] at hPPrev
    exact hnotAllow ⟨hPPrev.2.1, hPPrev.1⟩

/-- Online-K2 transition completeness predicate covering BOTH `e1Flag = false` and `e1Flag = true`
(using exact `psiSeqReachable` reachability in `ord_step_complete`). When `e1Flag = false`,
this coincides identically with `CyclicDP.AutomatonSpec.K301TransitionComplete`. -/
structure K301OnlineTransitionComplete (cert : FixedSkeletonDPCert)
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
      psiSeqReachable cert.filter.e1Flag cert.filter.psiMode
        (befEdgeCount sc.1) (aftEdgeCount sn.1) u0 p0 u1 p1 isCut →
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

/-- Exact equivalence: whenever `cert.filter.e1Flag = false`, `K301OnlineTransitionComplete`
implies the literal `CyclicDP.AutomatonSpec.K301TransitionComplete`. -/
theorem K301OnlineTransitionComplete.toK301TransitionComplete {cert : FixedSkeletonDPCert}
    {localCode : K301LocalState → Nat}
    {termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec}
    (hE1False : cert.filter.e1Flag = false)
    (h : K301OnlineTransitionComplete cert localCode termSpec) :
    K301TransitionComplete cert localCode termSpec where
  start_complete := h.start_complete
  ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hv hcg := by
    have hreach : psiSeqReachable cert.filter.e1Flag cert.filter.psiMode
        (befEdgeCount sc.1) (aftEdgeCount sn.1) u0 p0 u1 p1 isCut := by
      unfold psiSeqReachable
      unfold validE1Transition at hv
      simp only [hE1False, Bool.not_false, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hv ⊢
      exact ⟨hv.1.1.1.1, hv.1.1.2, hv.1.1.1.2, hv.1.2, hv.2⟩
    exact h.ord_step_complete t ht sc sn u0 p0 u1 p1 isCut carryG hsc hsn hst hp1 hp2 hreach hcg
  cap_step_complete := h.cap_step_complete

/-- Computable transition-metadata predicate for selecting a concrete matching edge in `rawCert`. -/
def dpEdgeMatchesMeta (sl dl gc gn : Nat) (u0 : Bool) (p0 : Nat) (u1 : Bool) (p1 : Nat)
    (isCut isCap : Bool) (capBAdd cg : Nat) (e : DPTransEdge) : Bool :=
  e.srcLocal == sl && e.dstLocal == dl && e.gCur == gc && e.gNext == gn &&
  e.srcE1Used == u0 && e.srcE1Prox == p0 && e.dstE1Used == u1 && e.dstE1Prox == p1 &&
  e.isCutStep == isCut && e.isCapStep == isCap && e.capBAdd == capBAdd && e.earCarryG == cg

/-- Computable default term-selector extracting the `tableTerms` of the first edge in
`rawCert.stepEdges[t]` matching the transition metadata. -/
def selectRawTermSpec (rawCert : FixedSkeletonDPCert) :
    Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec :=
  fun t sc sn u0 p0 u1 p1 isCut isCap capBAdd cg =>
    match (rawCert.stepEdges.getD t #[]).toList.find?
      (dpEdgeMatchesMeta (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1
        u0 p0 u1 p1 isCut isCap capBAdd cg) with
    | some e => e.tableTerms
    | none => #[]

private theorem selectRawTermSpec_mem_of_exists (rawCert : FixedSkeletonDPCert)
    (t : Nat) (sc sn : K301LocalState)
    (u0 : Bool) (p0 : Nat) (u1 : Bool) (p1 : Nat) (isCut isCap : Bool) (capBAdd cg : Nat)
    (hex : ∃ ts : Array TableTermSpec,
      { srcLocal := k301LocalCode sc, dstLocal := k301LocalCode sn,
        gCur := sc.1, gNext := sn.1,
        srcE1Used := u0, srcE1Prox := p0, dstE1Used := u1, dstE1Prox := p1,
        isCutStep := isCut, isCapStep := isCap, capBAdd := capBAdd, earCarryG := cg,
        tableTerms := ts } ∈ (rawCert.stepEdges.getD t #[]).toList) :
    { srcLocal := k301LocalCode sc, dstLocal := k301LocalCode sn,
      gCur := sc.1, gNext := sn.1,
      srcE1Used := u0, srcE1Prox := p0, dstE1Used := u1, dstE1Prox := p1,
      isCutStep := isCut, isCapStep := isCap, capBAdd := capBAdd, earCarryG := cg,
      tableTerms := selectRawTermSpec rawCert t sc sn u0 p0 u1 p1 isCut isCap capBAdd cg } ∈
      (rawCert.stepEdges.getD t #[]).toList := by
  obtain ⟨ts, hmem⟩ := hex
  let p := dpEdgeMatchesMeta (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1
    u0 p0 u1 p1 isCut isCap capBAdd cg
  unfold selectRawTermSpec
  cases hf : (rawCert.stepEdges.getD t #[]).toList.find? p with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf _ hmem
    simp [p, dpEdgeMatchesMeta] at hnone
  | some e =>
    have heMem := List.mem_of_find?_eq_some hf
    have heP := List.find?_some hf
    simp only [p, dpEdgeMatchesMeta, Bool.and_eq_true, beq_iff_eq] at heP
    rcases e with ⟨sl, dl, gc, gn, su, sp, du, dp', ic, icp, cba, ecg, tt⟩
    rcases heP with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact heMem

/-- **Master Online-K2 Automaton Completeness Theorem for `rawCert`**:
proves `K301OnlineTransitionComplete rawCert k301LocalCode (selectRawTermSpec rawCert)`
(and hence literal `CyclicDP.AutomatonSpec.K301TransitionComplete` whenever `cert.e1Flag = 0`). -/
theorem mkItem301RawCert_online_complete
    (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (mother : K301FullMother) (item : K301FullItem)
    (faceBounds bndBounds : Array Int)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3)
    (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hE1 : cert.e1Flag = 0 ∨ cert.e1Flag = 1)
    (hwfSk : skel301WellFormed cert sk = true)
    (hSchema : checkDPSchemaMode
      (mkItem301DPCert cert sk mother item
        (buildItem301RawGraph cert sk tb).1 (buildItem301RawGraph cert sk tb).2.1
        faceBounds bndBounds) = true) :
    let res := buildItem301RawGraph cert sk tb
    let raw := mkItem301RawCert cert sk mother item res.1 res.2.1 faceBounds bndBounds
    K301OnlineTransitionComplete raw k301LocalCode (selectRawTermSpec raw) := by
  set res := buildItem301RawGraph cert sk tb
  set dp := mkItem301DPCert cert sk mother item res.1 res.2.1 faceBounds bndBounds
  set raw := mkItem301RawCert cert sk mother item res.1 res.2.1 faceBounds bndBounds
  set meta_ := mkSkelMeta301 sk cert.modeId
  set gLo := if cert.modeId == 2 then 1 else 0
  set gMaxAll := max cert.gmc cert.gmt
  set states := d3States cert.modeId gMaxAll
  set allow : Nat → Nat → Bool := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  set ring := Array.ofFn fun t : Fin sk.K => (fu0 + t.val) % sk.K
  have hProps := dpFilter_posAllowed_props cert sk mother item res.1 res.2.1 faceBounds bndBounds hSchema
  have hK3 : 3 ≤ sk.K := hProps.1
  have hRawG := buildItem301RawGraph_wf_and_complete cert sk tb hm (by omega)
  have hPosExtract (t : Nat) (ht : t < sk.K) (g : Nat)
      (hp : k301PosAllowed raw.filter t g = true) :
      gLo ≤ g ∧ g ≤ cert.gmc ∧ allow (ring.getD t 0) g = true ∧
      (if meta_.earFm.contains (ring.getD t 0) then max 1 gLo ≤ g ∧ g ≤ cert.gmt
       else gLo ≤ g ∧ g ≤ cert.gmc) := by
    unfold k301PosAllowed at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hP := hProps.2.2.2.2.2 t ht g hp.1.1.2 hp.1.2
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hP.1, hP.2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `start_complete`
    intro s0 hs0V hp0
    obtain ⟨hlo0, hhi0, hall0, _⟩ := hPosExtract 0 (by omega) s0.1 hp0
    have hs0VM := k301ValidState_mono (le_max_left cert.gmc cert.gmt) hs0V
    obtain ⟨hlt, hget⟩ := d3States_getElem_k301LocalCode hm hs0VM
    have hring0 : ring[0]! = ring.getD 0 0 := by
      rw [getElem!_pos ring 0 (by simp [ring]; omega),
          array_getD_eq_getElem ring (by simp [ring]; omega)]
    change (k301LocalCode s0, s0.1) ∈ ((List.range states.toArray.size).foldl
      (fun acc idx =>
        let sc := states.toArray.getD idx (0, 0)
        if gLo ≤ sc.1 && sc.1 ≤ cert.gmc && allow ring[0]! sc.1 then
          acc.push (idx, sc.1)
        else acc) #[]).toList
    rw [foldl_range_filterPush_mem
      (fun idx => (idx, (states.toArray.getD idx (0, 0)).1))
      (fun idx => let sc := states.toArray.getD idx (0, 0); gLo ≤ sc.1 && sc.1 ≤ cert.gmc && allow ring[0]! sc.1)]
    right
    refine ⟨k301LocalCode s0, List.mem_range.mpr (by simpa [states] using hlt), ?_, ?_⟩
    · have hstGet : states.toArray.getD (k301LocalCode s0) (0, 0) = s0 := by
        rw [array_getD_eq_getElem states.toArray (by simpa using hlt)]
        exact hget
      simp only [hstGet, hring0, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hlo0, hhi0⟩, hall0⟩
    · have hstGet : states.toArray.getD (k301LocalCode s0) (0, 0) = s0 := by
        rw [array_getD_eq_getElem states.toArray (by simpa using hlt)]
        exact hget
      rw [hstGet]
  · -- 2. `ord_step_complete`
    intro t ht sc sn u0 p0 u1 p1 isCut carryG hscV hsnV hstepV hpC hpN hreach hcgLe
    have htK : t < sk.K := ht
    have htn : (t + 1) % sk.K < sk.K := Nat.mod_lt _ (by omega)
    obtain ⟨hloC, hhiC, hallC, hDomC⟩ := hPosExtract t htK sc.1 hpC
    obtain ⟨hloN, hhiN, hallN, _⟩ := hPosExtract ((t + 1) % sk.K) htn sn.1 hpN
    rw [hProps.2.1 t htK] at hallN
    have hscVM := k301ValidState_mono (le_max_left cert.gmc cert.gmt) hscV
    have hsnVM := k301ValidState_mono (le_max_left cert.gmc cert.gmt) hsnV
    -- Extract a concrete `(psIn, psOr, psOut, mBef, mAft) ∈ psiSeqTrans301` from `hreach`
    have hSeqEx : isCut = (!u0 && u1) ∧
        ∃ psOr mBef mAft,
          ((u0, p0), psOr, (u1, p1), mBef, mAft) ∈
            psiSeqTrans301 (befEdgeCount sc.1) (aftEdgeCount sn.1) cert.e1Flag cert.psiMode := by
      change psiSeqReachable (cert.e1Flag != 0) (if cert.psiMode == 0 then .off else .cutEp)
        (befEdgeCount sc.1) (aftEdgeCount sn.1) u0 p0 u1 p1 isCut at hreach
      unfold psiSeqReachable at hreach
      rcases hE1 with he0 | he1
      · simp only [he0, bne_self_eq_false, Bool.not_false, ↓reduceIte] at hreach
        rcases hreach with ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, (false, 0), List.replicate (befEdgeCount sc.1) (false, 0, 0),
          List.replicate (aftEdgeCount sn.1) (false, 0, 0), ?_⟩
        simp [psiSeqTrans301, he0]
      · simp only [he1] at hreach ⊢
        rcases hPsi with hp0 | hp3
        · simp only [hp0] at hreach ⊢; exact hreach
        · simp only [hp3] at hreach ⊢; exact hreach
    obtain ⟨hCutEq, psOr, mBef, mAft, hseq⟩ := hSeqEx
    have hStepRaw : raw.stepEdges.getD t #[] =
        ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge) ++ mkDeadEarEdges301 cert sk t := by
      dsimp only [raw, mkItem301RawCert]
      rw [array_getD_eq_getElem _ (by simp; exact htK), Array.getElem_ofFn]
    have hO := hRawG.2.2.2.2.1 t htK sc sn hscVM hsnVM hstepV hallC hallN
      (u0, p0) psOr (u1, p1) mBef mAft hseq
    have hfmEq : raw.filter.earFm.contains t = meta_.earFm.contains (ring.getD t 0) :=
      hProps.2.2.2.1 t htK
    cases hfm : meta_.earFm.contains (ring.getD t 0) with
    | false =>
      have hfmR : raw.filter.earFm.contains t = false := hfmEq.trans hfm
      dsimp only
      change DPTransEdge.mk (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1 u0 p0 u1 p1 isCut false 0
        (if raw.filter.earFm.contains t then carryG else 0)
        (selectRawTermSpec raw t sc sn u0 p0 u1 p1 isCut false 0
          (if raw.filter.earFm.contains t then carryG else 0)) ∈ (raw.stepEdges.getD t #[]).toList
      rw [hfmR]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply selectRawTermSpec_mem_of_exists
      have hfm0 : (mkSkelMeta301 sk cert.modeId).earFm.contains
          ((Array.ofFn fun u : Fin sk.K =>
            ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
              | some (_, fu, _, _) => fu | none => 0) + u.val) % sk.K).getD t 0) = false := hfm
      simp only [hfm0, Bool.false_eq_true, ↓reduceIte] at hO
      obtain ⟨tm, htm⟩ := hO
      refine ⟨#[⟨tm.1, tm.2.1, tm.2.2⟩], ?_⟩
      rw [hStepRaw, Array.toList_append, List.mem_append]; left
      rw [Array.toList_map, List.mem_map]
      exact ⟨_, htm, by simp [rawEdgeToDPTransEdge, hCutEq]⟩
    | true =>
      have hfmR : raw.filter.earFm.contains t = true := hfmEq.trans hfm
      dsimp only
      change DPTransEdge.mk (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1 u0 p0 u1 p1 isCut false 0
        (if raw.filter.earFm.contains t then carryG else 0)
        (selectRawTermSpec raw t sc sn u0 p0 u1 p1 isCut false 0
          (if raw.filter.earFm.contains t then carryG else 0)) ∈ (raw.stepEdges.getD t #[]).toList
      rw [hfmR]
      simp only [↓reduceIte]
      apply selectRawTermSpec_mem_of_exists
      have hfm0 : (mkSkelMeta301 sk cert.modeId).earFm.contains
          ((Array.ofFn fun u : Fin sk.K =>
            ((match (mkSkelMeta301 sk cert.modeId).ears[0]? with
              | some (_, fu, _, _) => fu | none => 0) + u.val) % sk.K).getD t 0) = true := hfm
      simp only [hfm, ↓reduceIte] at hDomC
      simp only [hfm0, ↓reduceIte] at hO
      have hcgHi : carryG ≤ cert.gmc := hcgLe hfmR
      by_cases hAllowPrev : gLo ≤ carryG ∧ allow ((ring.getD t 0 + sk.K - 1) % sk.K) carryG = true
      · obtain ⟨tm, htm⟩ := hO hwfSk (by omega) hDomC.2 hloN hhiN carryG hAllowPrev.1 hcgHi hAllowPrev.2
        refine ⟨#[⟨tm.1, tm.2.1, tm.2.2⟩], ?_⟩
        rw [hStepRaw, Array.toList_append, List.mem_append]; left
        rw [Array.toList_map, List.mem_map]
        exact ⟨_, htm, by simp [rawEdgeToDPTransEdge, hCutEq]⟩
      · have hDead := (mkDeadEarEdges301_props cert sk t).2 hm hfm sc sn hscVM hsnVM hstepV
          hallC hallN (u0, p0) psOr (u1, p1) mBef mAft hseq carryG hcgHi hAllowPrev
        refine ⟨#[⟨#[], #[], 0⟩], ?_⟩
        rw [hStepRaw, Array.toList_append, List.mem_append]; right
        simpa [hCutEq] using hDead
  · -- 3. `cap_step_complete`
    intro hc2True t ht sc sn capBAdd carryG hscV hsnV hcapV _ hpC hpN _
    have htK : t < sk.K := ht
    have htn : (t + 1) % sk.K < sk.K := Nat.mod_lt _ (by omega)
    have hc2Ne : cert.c2Flag ≠ 0 := by
      intro h0; simp [mkItem301RawCert, mkItem301DPCert, h0] at hc2True
    have hNoEars : sk.ears = #[] := by
      unfold skel301WellFormed at hwfSk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwfSk
      rcases hwfSk.1.1 with h0 | hem
      · exact absurd h0 hc2Ne
      · exact Array.isEmpty_iff.mp hem
    have hEarFmEmpty : raw.filter.earFm.contains t = false := by
      rw [show raw.filter.earFm = dp.filter.earFm from rfl, hProps.2.2.2.1 t htK]
      simp [mkSkelMeta301, hNoEars]
    dsimp only
    change DPTransEdge.mk (k301LocalCode sc) (k301LocalCode sn) sc.1 sn.1 false 0 false 0 false true capBAdd
      (if raw.filter.earFm.contains t then carryG else 0)
      (selectRawTermSpec raw t sc sn false 0 false 0 false true capBAdd
        (if raw.filter.earFm.contains t then carryG else 0)) ∈ (raw.stepEdges.getD t #[]).toList
    rw [hEarFmEmpty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, _, hallC, _⟩ := hPosExtract t htK sc.1 hpC
    obtain ⟨_, _, hallN, _⟩ := hPosExtract ((t + 1) % sk.K) htn sn.1 hpN
    rw [hProps.2.1 t htK] at hallN
    have hscVM := k301ValidState_mono (le_max_left cert.gmc cert.gmt) hscV
    have hsnVM := k301ValidState_mono (le_max_left cert.gmc cert.gmt) hsnV
    have hStepRaw : raw.stepEdges.getD t #[] =
        ((res.2.1.getD t #[]).map rawEdgeToDPTransEdge) ++ mkDeadEarEdges301 cert sk t := by
      dsimp only [raw, mkItem301RawCert]
      rw [array_getD_eq_getElem _ (by simp; exact htK), Array.getElem_ofFn]
    apply selectRawTermSpec_mem_of_exists
    obtain ⟨tot, htot⟩ := hRawG.2.2.2.2.2 hc2Ne t htK sc sn hscVM hsnVM hallC hallN capBAdd hcapV
    refine ⟨#[⟨tot.1, tot.2.1, tot.2.2⟩], ?_⟩
    rw [hStepRaw, Array.toList_append, List.mem_append]; left
    rw [Array.toList_map, List.mem_map]
    exact ⟨_, htot, rfl⟩

/-- Pure filter specification built from `(cert, sk)` alone; definitionally equal to
`(mkItem301DPCert cert sk ...).filter` and `(mkItem301RawCert cert sk ...).filter`. -/
def mkItem301Filter (cert : K301FullCert) (sk : Skel301) : DPFilterSpec :=
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  let B0 := cert.B - (if cert.e1Flag != 0 then 1 else 0)
  let posLo := Array.ofFn fun t : Fin K =>
    let i := ring.getD t.val 0
    match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, lo, _) => lo
    | none => if meta_.earFm.contains i then max 1 gLo else gLo
  let posHi := Array.ofFn fun t : Fin K =>
    let i := ring.getD t.val 0
    match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, _, hi) => hi
    | none => if meta_.earFm.contains i then cert.gmt else cert.gmc
  let isOrd := Array.ofFn fun t : Fin K => sk.hShell.getD (ring.getD t.val 0) 0 == 3
  let rotEarFu := (List.range K).filter fun t => meta_.earFu.contains (ring.getD t 0)
  let rotEarFm := (List.range K).filter fun t => meta_.earFm.contains (ring.getD t 0)
  let psiM : PsiMode := if cert.psiMode == 0 then .off else .cutEp
  { K, B0, gLo, gHi := cert.gmc, gMaxTip := cert.gmt,
    c2Flag := cert.c2Flag != 0, e1Flag := cert.e1Flag != 0, psiMode := psiM,
    posLo, posHi, isOrd, earFu := rotEarFu, earFm := rotEarFm,
    reqHasZero := none, reqDegS5 := none, reqNonportZ := none, reqMaxG2 := none,
    reqNoOrd00 := if cert.noOrd00 != 0 then some true else none,
    reqNoOrd000 := none, exclWords := [] }

/-- Concrete materialized certificate data produced for one verified `k301` item. -/
structure K301ItemCertData where
  tb : BndTable301
  resolvedTable : PriceTable
  fKeys : Array FaceKey
  bKeys : Array BndKeyInt
  dpCert : FixedSkeletonDPCert
  rawCert : FixedSkeletonDPCert

/-- Full soundness invariant bundling bucketed & flat DP validity, exact online-K2 bounds
(`K2FaceCert`, `K2BoundaryCert`), exact header/filter/mother/domain parameter equalities,
and automaton completeness (`K301OnlineTransitionComplete` + literal `K301TransitionComplete`
when `cert.e1Flag = 0`) for one verified `k301` item. -/
structure K301ItemValid (cert : K301FullCert) (sk : Skel301) (mt : K301FullMother)
    (it : K301FullItem) (dat : K301ItemCertData) : Prop where
  hResolve : resolvePriceTable (if cert.psiMode == 0 then .off else .cutEp)
    ⟨mt.L, mt.p, mt.lx, mt.le, mt.p1, mt.p2, mt.psi⟩
    ⟨it.dL, it.dp, it.dlx, it.dle, it.dp1, it.dp2, it.dpsi⟩ = some dat.resolvedTable
  hCheckBucketed : checkFixedSkeletonDPBucketed dat.dpCert = true
  hCheckDP : checkFixedSkeletonDP dat.dpCert = true
  hCheckRaw : skel301WellFormed cert sk = true → checkFixedSkeletonDP dat.rawCert = true
  hOnlineComplete : skel301WellFormed cert sk = true →
    K301OnlineTransitionComplete dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
  hCoreComplete : cert.e1Flag = 0 → skel301WellFormed cert sk = true →
    K301TransitionComplete dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
  hFaceSz : dat.rawCert.faceBounds.size = dat.fKeys.size
  hBndSz : dat.rawCert.bndBounds.size = dat.bKeys.size
  hFaceK2 : ∀ idx < dat.rawCert.faceBounds.size,
    K2FaceCert (faceSpecOfKey (dat.fKeys.getD idx default)) (dat.rawCert.faceBounds.getD idx 0)
  hBndK2 : ∀ idx < dat.rawCert.bndBounds.size,
    K2BoundaryCert (bndSpecOfIntKey cert.uNum cert.uDen (dat.bKeys.getD idx default))
      (dat.rawCert.bndBounds.getD idx 0)
  hN : dat.rawCert.nTarget = cert.nTarget
  hB : dat.rawCert.BFull = cert.B
  hK : dat.rawCert.K = sk.K
  hD : dat.rawCert.d = cert.d
  hDen : dat.rawCert.den = cert.den
  hKTables : dat.rawCert.kTables = 1
  hFilterEq : dat.rawCert.filter = mkItem301Filter cert sk
  hFilterK : dat.rawCert.filter.K = sk.K
  hFilterB0 : dat.rawCert.filter.B0 = cert.B - (if cert.e1Flag != 0 then 1 else 0)
  hFilterGLo : dat.rawCert.filter.gLo = if cert.modeId == 2 then 1 else 0
  hFilterGHi : dat.rawCert.filter.gHi = cert.gmc
  hFilterGMaxTip : dat.rawCert.filter.gMaxTip = cert.gmt
  hFilterC2 : dat.rawCert.filter.c2Flag = (cert.c2Flag != 0)
  hFilterE1 : dat.rawCert.filter.e1Flag = (cert.e1Flag != 0)
  hFilterPsi : dat.rawCert.filter.psiMode = (if cert.psiMode == 0 then .off else .cutEp)
  hBoundsEq : dat.rawCert.faceBounds = dat.dpCert.faceBounds ∧
              dat.rawCert.bndBounds = dat.dpCert.bndBounds

/-- Extract a concrete `Oracles.OracleAdapter.CertifiedK2Oracle` directly from `K301ItemValid`. -/
noncomputable def K301ItemValid.certifiedK2Oracle {cert : K301FullCert} {sk : Skel301}
    {mt : K301FullMother} {it : K301FullItem} {dat : K301ItemCertData}
    (hv : K301ItemValid cert sk mt it dat) :
    CertifiedK2Oracle dat.rawCert.faceBounds dat.rawCert.bndBounds #[] :=
  certifiedK2Oracle_of_online hv.hFaceK2 hv.hBndK2

/-- **Single-Item Online-K2 Soundness Theorem**:
if `buildAndCheckItem301` returns `some (true, memo')` from a sound `K2Memo`, then `memo'`
remains sound AND a concrete `dat: K301ItemCertData` exists satisfying `K301ItemValid`. -/
theorem buildAndCheckItem301_sound {oracle : OnlineK2Oracle} {cert : K301FullCert}
    {sk : Skel301} {tb : BndTable301} {mt : K301FullMother} {it : K301FullItem}
    {memo memo' : K2Memo} {tolOrd tolCut : Int}
    (hNum : cert.uNum = 218039432) (hDen : cert.uDen = 1000000000)
    (hm : cert.modeId = 1 ∨ cert.modeId = 3)
    (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hE1 : cert.e1Flag = 0 ∨ cert.e1Flag = 1)
    (hmemo : K2MemoSound cert.uNum cert.uDen memo)
    (hrun : buildAndCheckItem301 oracle cert sk tb mt it memo tolOrd tolCut = some (true, memo')) :
    K2MemoSound cert.uNum cert.uDen memo' ∧
    ∃ dat : K301ItemCertData, K301ItemValid cert sk mt it dat := by
  unfold buildAndCheckItem301 at hrun
  set res := buildItem301RawGraph cert sk tb
  dsimp only at hrun
  simp only [Bind.bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨⟨faceBounds, memo1⟩, hF, ⟨bndBounds, memo2⟩, hB, hrun⟩ := hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  rcases hrun with ⟨hChkBkt, rfl⟩
  obtain ⟨hFSz, hFCerts, hmemo1⟩ := evalFaceList_sound hmemo hF
  obtain ⟨hBSz, hBCerts, hmemo2⟩ := evalBndList_sound hNum hDen hmemo1 hB
  set dpCert := mkItem301DPCert cert sk mt it res.1 res.2.1 faceBounds bndBounds
  set rawCert := mkItem301RawCert cert sk mt it res.1 res.2.1 faceBounds bndBounds
  have hChkCopy := hChkBkt
  unfold checkFixedSkeletonDPBucketed at hChkCopy
  simp only [Bool.and_eq_true, checkMotherTableDiffsArr_eq] at hChkCopy
  have hSch : checkDPSchemaMode dpCert = true := hChkCopy.1.1
  have hMDiffs : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkMotherTableDiffs dpCert = true := hChkCopy.1.2
  have hResEx : ∃ rtb, resolvePriceTable (if cert.psiMode == 0 then .off else .cutEp)
      ⟨mt.L, mt.p, mt.lx, mt.le, mt.p1, mt.p2, mt.psi⟩
      ⟨it.dL, it.dp, it.dlx, it.dle, it.dp1, it.dp2, it.dpsi⟩ = some rtb := by
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkMotherTableDiffs at hMDiffs
    dsimp only [dpCert, mkItem301DPCert] at hMDiffs
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hMDiffs
    cases hr : resolvePriceTable (if cert.psiMode == 0 then .off else .cutEp)
        ⟨mt.L, mt.p, mt.lx, mt.le, mt.p1, mt.p2, mt.psi⟩
        ⟨it.dL, it.dp, it.dlx, it.dle, it.dp1, it.dp2, it.dpsi⟩ with
    | none =>
      have h2 := hMDiffs.2
      have hget : (#[MotherPriceTable.mk mt.L mt.p mt.lx mt.le mt.p1 mt.p2 mt.psi]).getD 0
          ⟨0, #[], #[], #[], #[], #[], #[]⟩ =
          MotherPriceTable.mk mt.L mt.p mt.lx mt.le mt.p1 mt.p2 mt.psi := rfl
      rw [hget, hr] at h2
      exact Bool.noConfusion h2
    | some rtb => exact ⟨rtb, rfl⟩
  obtain ⟨resolvedTable, hResolve⟩ := hResEx
  refine ⟨hmemo2, ⟨tb, resolvedTable, res.2.2.fList, res.2.2.bList, dpCert, rawCert⟩, ?_⟩
  refine
    { hResolve := hResolve
      hCheckBucketed := hChkBkt
      hCheckDP := checkFixedSkeletonDPBucketed_sound hChkBkt
      hCheckRaw := fun hwfSk =>
        mkItem301RawCert_check cert sk tb mt it faceBounds bndBounds hm hwfSk hFSz hBSz hChkBkt
      hOnlineComplete := fun hwfSk =>
        mkItem301RawCert_online_complete cert sk tb mt it faceBounds bndBounds hm hPsi hE1 hwfSk hSch
      hCoreComplete := fun he0 hwfSk =>
        (mkItem301RawCert_online_complete cert sk tb mt it faceBounds bndBounds hm hPsi hE1 hwfSk hSch).toK301TransitionComplete
          (by simp [rawCert, mkItem301RawCert, mkItem301DPCert, he0])
      hFaceSz := hFSz
      hBndSz := hBSz
      hFaceK2 := hFCerts
      hBndK2 := hBCerts
      hN := rfl, hB := rfl, hK := rfl, hD := rfl, hDen := rfl, hKTables := rfl,
      hFilterEq := rfl, hFilterK := rfl, hFilterB0 := rfl, hFilterGLo := rfl, hFilterGHi := rfl,
      hFilterGMaxTip := rfl, hFilterC2 := rfl, hFilterE1 := rfl, hFilterPsi := rfl,
      hBoundsEq := ⟨rfl, rfl⟩ }

/-! ### 6C. Bundle-Level Online-K2 Soundness (`checkK301FullWithMemo` / `FromArray` / `FromPayload`) -/

private theorem option_forIn_list_inv {α β : Type} (P : List α → β → Prop)
    (body : α → β → Option (ForInStep β))
    (hStep : ∀ seen a s s', P seen s → body a s = some (.yield s') → P (seen ++ [a]) s')
    (hDone : ∀ seen a s s', P seen s → body a s = some (.done s') → False)
    (L : List α) (seen : List α) (init res : β)
    (hInit : P seen init)
    (hRun : forIn L init body = some res) :
    P (seen ++ L) res := by
  induction L generalizing seen init with
  | nil =>
    rw [List.forIn_nil] at hRun
    simp only [pure, Option.some.injEq] at hRun
    subst hRun
    simpa using hInit
  | cons a rest ih =>
    rw [List.forIn_cons] at hRun
    simp only [Bind.bind, Option.bind_eq_some_iff] at hRun
    obtain ⟨step, hbody, hcont⟩ := hRun
    cases step with
    | done s' => exact absurd hbody (hDone seen a init s' hInit)
    | yield s' =>
      have hP' := hStep seen a init s' hInit hbody
      have hRes := ih (seen ++ [a]) s' hP' hcont
      simpa [List.append_assoc] using hRes

private theorem option_forIn_array_inv {α β : Type} (P : List α → β → Prop)
    (body : α → β → Option (ForInStep β))
    (hStep : ∀ seen a s s', P seen s → body a s = some (.yield s') → P (seen ++ [a]) s')
    (hDone : ∀ seen a s s', P seen s → body a s = some (.done s') → False)
    (arr : Array α) (init res : β)
    (hInit : P [] init)
    (hRun : forIn arr init body = some res) :
    P arr.toList res := by
  rw [← Array.forIn_toList] at hRun
  simpa using option_forIn_list_inv P body hStep hDone arr.toList [] init res hInit hRun

private theorem skel_bijection_of_nodup {n : Nat} {items : Array K301FullItem}
    (hEqSz : items.size = n)
    (hInBnd : ∀ it ∈ items.toList, it.skIdx < n)
    (hNodup : (items.toList.map (·.skIdx)).Nodup) :
    ∀ skIdx < n, ∃! i : Fin items.size, items[i].skIdx = skIdx := by
  let f : Fin items.size → Fin n := fun i =>
    ⟨items[i].skIdx, hInBnd items[i] (Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt))⟩
  have hInj : Function.Injective f := by
    intro i j hij
    have hval : items[i].skIdx = items[j].skIdx := congrArg Fin.val hij
    have hiL : i.val < (items.toList.map (·.skIdx)).length := by simp
    have hjL : j.val < (items.toList.map (·.skIdx)).length := by simp
    have hgetEq : (items.toList.map (·.skIdx))[i.val]'hiL =
        (items.toList.map (·.skIdx))[j.val]'hjL := by
      simpa using hval
    have hijVal : i.val = j.val := (List.Nodup.getElem_inj_iff hNodup).mp hgetEq
    exact Fin.ext hijVal
  have hBij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hInj, by simp [hEqSz]⟩
  intro skIdx hSkLt
  obtain ⟨i, hi⟩ := hBij.2 ⟨skIdx, hSkLt⟩
  refine ⟨i, congrArg Fin.val hi, fun j hj => ?_⟩
  exact hInj (Fin.ext (hj.trans (congrArg Fin.val hi).symm))

/-- Full bundle-level soundness invariant for a decoded online-K2 cyclic DP (`schema = 301`)
certificate: header compatibility, exact skeleton-item bijection, and concrete materialized
`K301ItemCertData` satisfying `K301ItemValid` for every item. -/
structure K301BundleValid (cert : K301FullCert) : Prop where
  hD : cert.d = 3
  hN : cert.nTarget = cert.B + cert.K + cert.d
  hDenPos : 0 < cert.den
  hUNum : cert.uNum = 218039432
  hUDen : cert.uDen = 1000000000
  hCSS : cert.cSS ≤ 2
  hC2 : cert.c2Flag = 0 ∨ cert.c2Flag = 1
  hE1 : cert.e1Flag = 0 ∨ cert.e1Flag = 1
  hNoOrd00 : cert.noOrd00 = 0 ∨ cert.noOrd00 = 1
  hC2Compat : cert.c2Flag ≠ 0 → cert.cSS = 0 ∧ cert.e1Flag = 0 ∧ cert.gBounds = []
  hE1Compat : cert.e1Flag ≠ 0 → cert.cSS ≤ 1
  hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3
  hE1ZeroPsi : cert.e1Flag = 0 → cert.psiMode = 0
  hMode : cert.modeId = 1 ∨ cert.modeId = 3
  hNoOrdCompat : cert.noOrd00 ≠ 0 → cert.cSS = 0 ∧ cert.c2Flag = 0
  hSkelsPos : 0 < cert.skels.size
  hItemsEqSkels : cert.items.size = cert.skels.size
  hItemBounds : ∀ it ∈ cert.items.toList, it.skIdx < cert.skels.size ∧ it.mid < cert.mothers.size
  hSkelBijection : ∀ skIdx < cert.skels.size, ∃! i : Fin cert.items.size, cert.items[i].skIdx = skIdx
  hItemsValid : ∀ it ∈ cert.items.toList, ∃ dat : K301ItemCertData,
    K301ItemValid cert (cert.skels.getD it.skIdx default) (cert.mothers.getD it.mid default) it dat

/-- Extract the unique matching item and materialized `K301ItemCertData` for any skeleton
index `skIdx < cert.skels.size` in a validated bundle. -/
theorem K301BundleValid.validForSkel {cert : K301FullCert} (hb : K301BundleValid cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size) :
    ∃ (i : Fin cert.items.size) (dat : K301ItemCertData),
      cert.items[i].skIdx = skIdx ∧
      cert.items[i].mid < cert.mothers.size ∧
      K301ItemValid cert (cert.skels.getD skIdx default)
        (cert.mothers.getD cert.items[i].mid default) cert.items[i] dat := by
  obtain ⟨i, hiSk, _⟩ := hb.hSkelBijection skIdx hSkLt
  have hmem : cert.items[i] ∈ cert.items.toList := Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt)
  have hmid : cert.items[i].mid < cert.mothers.size := (hb.hItemBounds cert.items[i] hmem).2
  obtain ⟨dat, hdat⟩ := hb.hItemsValid cert.items[i] hmem
  rw [hiSk] at hdat
  exact ⟨i, dat, hiSk, hmid, hdat⟩

private theorem checkK301FullLoop1_sound {cert : K301FullCert} {seenSk : Array Bool}
    {byMother : Array (List Nat)}
    (hLoop1 : checkK301FullLoop1 cert = some (seenSk, byMother)) :
    (∀ it ∈ cert.items.toList, it.skIdx < cert.skels.size ∧ it.mid < cert.mothers.size) ∧
    (cert.items.toList.map (·.skIdx)).Nodup := by
  unfold checkK301FullLoop1 at hLoop1
  simp only [Bind.bind, Option.bind_eq_some_iff] at hLoop1
  obtain ⟨⟨sFin, bFin⟩, hFor, hRet⟩ := hLoop1
  simp only [Option.some.injEq, Prod.mk.injEq] at hRet
  rcases hRet with ⟨rfl, rfl⟩
  let P1 : List K301FullItem → Array Bool × Array (List Nat) → Prop := fun seen st =>
    st.1.size = cert.skels.size ∧
    (∀ it ∈ seen, it.skIdx < cert.skels.size ∧ it.mid < cert.mothers.size) ∧
    (seen.map (·.skIdx)).Nodup ∧
    (∀ k < cert.skels.size, st.1.getD k false = true ↔ k ∈ seen.map (·.skIdx))
  have hP1Init : P1 [] (Array.replicate cert.skels.size false, Array.replicate cert.mothers.size []) := by
    refine ⟨Array.size_replicate, (fun _ h => by cases h), List.nodup_nil, fun k hk => ?_⟩
    rw [array_getD_eq_getElem _ (by simp; exact hk), Array.getElem_replicate]
    simp
  have hP1Fin := option_forIn_array_inv P1 _
    (fun seen it st st' hP hbody => by
      simp only [Option.bind_none, pure] at hbody
      split_ifs at hbody with hbad
      simp only [Option.some.injEq, ForInStep.yield.injEq] at hbody
      subst hbody
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hSkLt : it.skIdx < cert.skels.size := hbad.1.1
      have hNotSeenT : st.1.getD it.skIdx true = false := by
        cases hb : st.1.getD it.skIdx true with
        | false => rfl
        | true => exact absurd hb hbad.1.2
      have hMidLt : it.mid < cert.mothers.size := hbad.2
      have hNotSeenF : st.1.getD it.skIdx false = false := by
        rw [array_getD_eq_getElem st.1 (by rw [hP.1]; exact hSkLt)]
        rw [array_getD_eq_getElem st.1 (by rw [hP.1]; exact hSkLt)] at hNotSeenT
        exact hNotSeenT
      have hNotMem : it.skIdx ∉ seen.map (·.skIdx) := by
        intro hmem
        have hT := (hP.2.2.2 it.skIdx hSkLt).mpr hmem
        rw [hNotSeenF] at hT
        exact Bool.noConfusion hT
      refine ⟨by simp [hP.1], ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hP.2.1 x hx
        · exact ⟨hSkLt, hMidLt⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hP.2.2.1, List.nodup_singleton _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        intro heq; subst heq; exact hNotMem ha
      · intro k hk
        rw [List.map_append, List.map_singleton]
        by_cases hkeq : k = it.skIdx
        · subst hkeq
          rw [array_set!_getD_self st.1 it.skIdx true false (by rw [hP.1]; exact hk)]
          simp
        · rw [array_set!_getD_ne st.1 it.skIdx k true false hkeq, hP.2.2.2 k hk]
          simp [hkeq])
    (fun _ it st _ _ hbody => by
      simp only [Option.bind_none, pure] at hbody
      split_ifs at hbody; simp at hbody)
    cert.items _ _ hP1Init hFor
  exact ⟨hP1Fin.2.1, hP1Fin.2.2.1⟩

private theorem checkK301FullLoop3_sound {oracle : OnlineK2Oracle} {cert : K301FullCert}
    {motherUniv : Array (Array V301 × Array E301 × Array V301)}
    {memo0 memoFin : K2Memo} {tolOrd tolCut : Int}
    (hUNum : cert.uNum = 218039432) (hUDen : cert.uDen = 1000000000)
    (hMode : cert.modeId = 1 ∨ cert.modeId = 3)
    (hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3)
    (hE1 : cert.e1Flag = 0 ∨ cert.e1Flag = 1)
    (hmemo0 : K2MemoSound cert.uNum cert.uDen memo0)
    (hLoop3 : checkK301FullLoop3 oracle cert motherUniv memo0 tolOrd tolCut = some memoFin) :
    K2MemoSound cert.uNum cert.uDen memoFin ∧
    ∀ it ∈ cert.items.toList, ∃ dat : K301ItemCertData,
      K301ItemValid cert (cert.skels.getD it.skIdx default) (cert.mothers.getD it.mid default) it dat := by
  unfold checkK301FullLoop3 at hLoop3
  simp only [Bind.bind, Option.bind_eq_some_iff] at hLoop3
  obtain ⟨mRes, hFor, hRet⟩ := hLoop3
  simp only [Option.some.injEq] at hRet
  subst hRet
  let P3 : List K301FullItem → K2Memo → Prop := fun seen m =>
    K2MemoSound cert.uNum cert.uDen m ∧
    ∀ it ∈ seen, ∃ dat : K301ItemCertData,
      K301ItemValid cert (cert.skels.getD it.skIdx default) (cert.mothers.getD it.mid default) it dat
  exact option_forIn_array_inv P3 _
    (fun seen it m m' hP hbody => by
      simp only [Option.bind_eq_some_iff] at hbody
      obtain ⟨p', _, lx', _, le', _, p1', _, p2', _, psi', _, ⟨ok, mMid⟩, hBuild, hFin⟩ := hbody
      cases ok with
      | false => simp at hFin
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
          ForInStep.yield.injEq] at hFin
        subst hFin
        obtain ⟨hmMid, dat, hdat⟩ := buildAndCheckItem301_sound hUNum hUDen hMode hPsi hE1 hP.1 hBuild
        refine ⟨hmMid, fun x hx => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hP.2 x hx
        · exact ⟨dat, hdat⟩)
    (fun _ it m _ _ hbody => by
      simp only [Option.bind_eq_some_iff] at hbody
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨ok, _⟩, _, hFin⟩ := hbody
      cases ok <;> simp [pure] at hFin)
    cert.items memo0 mRes ⟨hmemo0, (fun _ h => by cases h)⟩ hFor

/-- **Online-K2 Bundle Soundness with Shared Memo**:
if `checkK301FullWithMemo oracle data memo0 tolOrd tolCut = some (nM, nI, memo')` from a
sound memo `memo0`, then `data` decodes to a `cert: K301FullCert` with `nM = cert.mothers.size`,
`nI = cert.items.size`, `K2MemoSound 218039432 1000000000 memo'`, and full `K301BundleValid cert`. -/
theorem checkK301FullWithMemo_sound {oracle : OnlineK2Oracle} {data : Array Int}
    {memo0 memo' : K2Memo} {tolOrd tolCut : Int} {nM nI : Nat}
    (hmemo0 : K2MemoSound 218039432 1000000000 memo0)
    (hrun : checkK301FullWithMemo oracle data memo0 tolOrd tolCut = some (nM, nI, memo')) :
    ∃ cert : K301FullCert,
      decodeK301FullCert data = some cert ∧
      nM = cert.mothers.size ∧
      nI = cert.items.size ∧
      K2MemoSound 218039432 1000000000 memo' ∧
      K301BundleValid cert := by
  unfold checkK301FullWithMemo at hrun
  simp only [Bind.bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨cert, hDec, hrun⟩ := hrun
  cases h1 : (cert.d != 3 || cert.nTarget != cert.B + cert.K + cert.d || decide (cert.den ≤ 0)) <;>
    simp only [h1, ↓reduceIte, Bool.false_eq_true] at hrun
  · cases h2 : (cert.uNum != 218039432 || cert.uDen != 1000000000) <;>
      simp only [h2, ↓reduceIte, Bool.false_eq_true] at hrun
    · cases h3 : (decide (cert.cSS > 2) || decide (cert.c2Flag > 1) || decide (cert.e1Flag > 1) || decide (cert.noOrd00 > 1)) <;>
        simp only [h3, ↓reduceIte, Bool.false_eq_true] at hrun
      · cases h4 : (cert.c2Flag != 0 && (decide (cert.cSS > 0) || decide (cert.e1Flag > 0))) <;>
          simp only [h4, ↓reduceIte, Bool.false_eq_true] at hrun
        · cases h5 : (cert.e1Flag != 0 && decide (cert.cSS > 1)) <;>
            simp only [h5, ↓reduceIte, Bool.false_eq_true] at hrun
          · cases h6 : (cert.psiMode != 0 && cert.psiMode != 3) <;>
              simp only [h6, ↓reduceIte, Bool.false_eq_true] at hrun
            · cases h7 : (cert.e1Flag == 0 && cert.psiMode != 0) <;>
                simp only [h7, ↓reduceIte, Bool.false_eq_true] at hrun
              · cases h8 : (cert.modeId != 1 && cert.modeId != 3) <;>
                  simp only [h8, ↓reduceIte, Bool.false_eq_true] at hrun
                · cases h9 : (cert.noOrd00 != 0 && (decide (cert.cSS > 0) || decide (cert.c2Flag > 0))) <;>
                    simp only [h9, ↓reduceIte, Bool.false_eq_true] at hrun
                  · cases h10 : (cert.skels.isEmpty || cert.items.size != cert.skels.size) <;>
                      simp only [h10, ↓reduceIte, Bool.false_eq_true] at hrun
                    · cases h11 : (!cert.gBounds.isEmpty && cert.c2Flag != 0) <;>
                        simp only [h11, ↓reduceIte, Bool.false_eq_true] at hrun
                      · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
                          bne_eq_false_iff_eq, beq_eq_false_iff_ne, decide_eq_false_iff_not,
                          not_lt, not_le, List.isEmpty_iff] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                        have hD : cert.d = 3 := h1.1.1
                        have hN : cert.nTarget = cert.B + cert.K + cert.d := h1.1.2
                        have hDenPos : 0 < cert.den := by omega
                        have hUNum : cert.uNum = 218039432 := h2.1
                        have hUDen : cert.uDen = 1000000000 := h2.2
                        have hCSS : cert.cSS ≤ 2 := by omega
                        have hC2 : cert.c2Flag = 0 ∨ cert.c2Flag = 1 := by omega
                        have hE1 : cert.e1Flag = 0 ∨ cert.e1Flag = 1 := by omega
                        have hNoOrd00 : cert.noOrd00 = 0 ∨ cert.noOrd00 = 1 := by omega
                        have hC2Compat : cert.c2Flag ≠ 0 → cert.cSS = 0 ∧ cert.e1Flag = 0 ∧ cert.gBounds = [] := by
                          intro hc2
                          have h4' : cert.cSS = 0 ∧ cert.e1Flag = 0 := by
                            rcases h4 with h0 | h0
                            · exact absurd h0 hc2
                            · omega
                          have h11' : cert.gBounds = [] := by
                            rcases h11 with hnil | h0
                            · exact hnil
                            · exact absurd h0 hc2
                          exact ⟨h4'.1, h4'.2, h11'⟩
                        have hE1Compat : cert.e1Flag ≠ 0 → cert.cSS ≤ 1 := fun he1 => by
                          rcases h5 with h0 | hle
                          · exact absurd h0 he1
                          · exact hle
                        have hPsi : cert.psiMode = 0 ∨ cert.psiMode = 3 := h6
                        have hE1ZeroPsi : cert.e1Flag = 0 → cert.psiMode = 0 := fun he0 => by
                          rcases h7 with hne | hp0
                          · exact absurd he0 hne
                          · exact hp0
                        have hMode : cert.modeId = 1 ∨ cert.modeId = 3 := h8
                        have hNoOrdCompat : cert.noOrd00 ≠ 0 → cert.cSS = 0 ∧ cert.c2Flag = 0 := fun hn0 => by
                          rcases h9 with h0 | hle
                          · exact absurd h0 hn0
                          · omega
                        have hSkelsPos : 0 < cert.skels.size := by
                          have hne : cert.skels.size ≠ 0 := by
                            intro h0; have h10a := h10.1
                            simp [Array.isEmpty, h0] at h10a
                          omega
                        have hItemsEqSkels : cert.items.size = cert.skels.size := h10.2
                        simp only [Option.bind_eq_some_iff] at hrun
                        obtain ⟨⟨seenSk, byMother⟩, hLoop1, motherUniv, _hLoop2, memoFin, hLoop3, hRet⟩ := hrun
                        simp only [Option.some.injEq, Prod.mk.injEq] at hRet
                        rcases hRet with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hBounds, hNodup⟩ := checkK301FullLoop1_sound hLoop1
                        have hBijection := skel_bijection_of_nodup hItemsEqSkels (fun it hit => (hBounds it hit).1) hNodup
                        obtain ⟨hmemoFin, hItemsValid⟩ := checkK301FullLoop3_sound hUNum hUDen hMode hPsi hE1
                          (by simpa [hUNum, hUDen] using hmemo0) hLoop3
                        refine ⟨cert, hDec, rfl, rfl, by simpa [hUNum, hUDen] using hmemoFin, ?_⟩
                        exact
                          { hD, hN, hDenPos, hUNum, hUDen, hCSS, hC2, hE1, hNoOrd00, hC2Compat, hE1Compat,
                            hPsi, hE1ZeroPsi, hMode, hNoOrdCompat, hSkelsPos, hItemsEqSkels,
                            hItemBounds := hBounds, hSkelBijection := hBijection, hItemsValid }
                      · cases hrun
                    · cases hrun
                  · cases hrun
                · cases hrun
              · cases hrun
            · cases hrun
          · cases hrun
        · cases hrun
      · cases hrun
    · cases hrun
  · cases hrun

/-- **Decoded-Array Online-K2 Soundness Theorem**:
if `checkK301FullFromArray oracle data = true`, then `data` decodes to a `cert: K301FullCert`
satisfying `K301BundleValid cert`. -/
theorem checkK301FullFromArray_sound {oracle : OnlineK2Oracle} {data : Array Int}
    (hOk : checkK301FullFromArray oracle data = true) :
    ∃ cert : K301FullCert,
      decodeK301FullCert data = some cert ∧
      K301BundleValid cert := by
  unfold checkK301FullFromArray at hOk
  cases hrun : checkK301FullWithMemo oracle data (K2Memo.empty 4096 2048) with
  | none => simp [hrun] at hOk
  | some res =>
    rcases res with ⟨nM, nI, memo'⟩
    obtain ⟨cert, hDec, _, _, _, hValid⟩ :=
      checkK301FullWithMemo_sound (k2Memo_empty_sound 218039432 1000000000 4096 2048) hrun
    exact ⟨cert, hDec, hValid⟩

/-- **`CompactStream.Payload`-Parameterized Online-K2 Soundness Theorem**:
universally over ANY `payload: CompactStream.Payload`, if
`checkK301FullFromPayload oracle payload = true`, then `payload` decodes to an array `data`
and a `cert: K301FullCert` satisfying `K301BundleValid cert` (materializing concrete
`FixedSkeletonDPCert`s with `checkFixedSkeletonDP = true`, automaton completeness, and
`Oracles.OracleAdapter.CertifiedK2Oracle` bounds for every skeleton in the bundle). -/
theorem checkK301FullFromPayload_sound {oracle : OnlineK2Oracle} {payload : Payload}
    (hOk : checkK301FullFromPayload oracle payload = true) :
    ∃ (data : Array Int) (cert : K301FullCert),
      payload.decode = some data ∧
      decodeK301FullCert data = some cert ∧
      K301BundleValid cert := by
  unfold checkK301FullFromPayload at hOk
  cases hDec : payload.decode with
  | none => simp [hDec] at hOk
  | some data =>
    simp only [hDec] at hOk
    obtain ⟨cert, hCert, hValid⟩ := checkK301FullFromArray_sound hOk
    exact ⟨data, cert, rfl, hCert, hValid⟩

/-! ### 6D. Excised-Ear Online Witness Bridge & `CompactStream.Payload` Exclusion Theorems -/

/-- **Online-Automaton Excised Single-Ear (`e1 = true`) Cycle Witness Constructor**:
constructs `K301CycleWitness D cert` from `K301OnlineTransitionComplete` (the exact
`psiSeqTrans301` sequence relation generated by the online verifier) whenever `3 ≤ B0`,
`cutPos < B0`, and `stepEdgeCounts` matches `stepBndEdgeCount (word[t]) (word[(t+1)%K])`
summing to `B0`. -/
noncomputable def k301_cycle_witness_of_online_complete_e1
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : FixedSkeletonDPCert)
    (hFilterK : cert.filter.K = cert.K)
    (hK3 : 3 ≤ cert.K)
    (hE1True : cert.filter.e1Flag = true)
    (shift : Nat) (mirror : Bool)
    (word : List Nat) (hWordLen : word.length = cert.K) (hWordSumPos : 0 < word.sum)
    (B0 cutPos : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0)
    (stepEdgeCounts : List Nat) (hSecLen : stepEdgeCounts.length = cert.K)
    (hSecSum : stepEdgeCounts.sum = B0)
    (hStepCnt : ∀ t < cert.K, stepEdgeCounts.getD t 0 =
      stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % cert.K) 0))
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301OnlineTransitionComplete cert localCode termSpec)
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
    have hreach : psiSeqReachable cert.filter.e1Flag cert.filter.psiMode
        (befEdgeCount (stOf t).1) (aftEdgeCount (stOf ((t + 1) % cert.K)).1)
        (e1Tr.srcUsed t) (e1Tr.srcProx t) (e1Tr.dstUsed t) (e1Tr.dstProx t) (e1Tr.isCut t) := by
      rw [hE1True]
      exact buildE1StepTrace_psiSeqReachable hB3 hCut hSecSum hSecLen ht
        (by simpa [stOf, k301LocalAt_fst, stepBndEdgeCount] using hStepCnt t ht)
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
      hreach (fun _ => hcg)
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

/-- **Online-Automaton Excised Single-Ear (`e1 = true`) Exclusion Theorem**:
combines `k301_cycle_witness_of_online_complete_e1` with
`Frontend.SkeletonForward.fixed_skeleton_forward_excluded_of_cover`. -/
theorem fixed_skeleton_excluded_of_online_complete_e1
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (cert : FixedSkeletonDPCert)
    (hchk : checkFixedSkeletonDP cert = true)
    (hK : shellCount D = cert.K)
    (hE1True : cert.filter.e1Flag = true)
    (shift : Nat) (mirror : Bool)
    (word : List Nat) (hWordLen : word.length = cert.K) (hWordSumPos : 0 < word.sum)
    (B0 cutPos : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0)
    (stepEdgeCounts : List Nat) (hSecLen : stepEdgeCounts.length = cert.K)
    (hSecSum : stepEdgeCounts.sum = B0)
    (hStepCnt : ∀ t < cert.K, stepEdgeCounts.getD t 0 =
      stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % cert.K) 0))
    (localCode : K301LocalState → Nat)
    (termSpec : Nat → K301LocalState → K301LocalState →
      Bool → Nat → Bool → Nat → Bool → Bool → Nat → Nat → Array TableTermSpec)
    (hComplete : K301OnlineTransitionComplete cert localCode termSpec)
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
  let w := k301_cycle_witness_of_online_complete_e1 D cert hFilterK hK3
    hE1True shift mirror word hWordLen hWordSumPos B0 cutPos hB3 hCut stepEdgeCounts
    hSecLen hSecSum hStepCnt localCode termSpec hComplete hFilt
  exact fixed_skeleton_forward_excluded_of_cover D hT hCore hchk hK w.hKPos
    w.shift w.mirror w.s0Local w.g0 w.e1Prox0 w.hStartMem w.hProxMem
    w.cycleSteps w.hLen w.hStepMem w.states w.hStatesLen
    w.hInit w.hAdvance w.hAccept tableProofs

/-- Direct item-level exclusion for ordinary clean-boundary (`e1 = 0`) configurations,
combining `K301ItemValid` with `CyclicDP.AutomatonSpec.fixed_skeleton_excluded_of_core_complete`. -/
theorem K301ItemValid.excluded_of_core
    {cert : K301FullCert} {sk : Skel301} {mt : K301FullMother}
    {it : K301FullItem} {dat : K301ItemCertData}
    (hv : K301ItemValid cert sk mt it dat)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert sk = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = dat.rawCert.K)
    (shift : Nat) (mirror : Bool)
    (hFilt : WordMatchesDPFilter dat.rawCert.filter
      (extractedShellWord D
        (dihedralShellRing D
          (by
            have hSchema := (Bool.and_eq_true _ _).mp
              ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
            unfold checkDPSchemaMode at hSchema
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
            omega)
          (fun t : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
          shift mirror)) none)
    (tableProofs : ∀ j < dat.rawCert.kTables,
      PhysicalTableTelescoping D dat.rawCert
        (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
          (fun t => k301LocalAt
            (extractedShellWord D
              (dihedralShellRing D
                (by
                  have hSchema := (Bool.and_eq_true _ _).mp
                    ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
                  unfold checkDPSchemaMode at hSchema
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
                  omega)
                (fun t : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
                shift mirror)) t)
          (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) j) :
    False :=
  fixed_skeleton_excluded_of_core_complete D hT hCore hClean dat.rawCert
    (hv.hCheckRaw hWfSk) hK (by rw [hv.hFilterE1, hE1Zero]; rfl) shift mirror
    k301LocalCode (selectRawTermSpec dat.rawCert) (hv.hCoreComplete hE1Zero hWfSk) hFilt tableProofs

/-- Direct item-level K2-oracle exclusion for ordinary clean-boundary (`e1 = 0`) configurations,
combining `K301ItemValid` with `CyclicDP.AutomatonSpec.fixed_skeleton_excluded_of_core_complete_k2`. -/
theorem K301ItemValid.excluded_of_core_k2
    {cert : K301FullCert} {sk : Skel301} {mt : K301FullMother}
    {it : K301FullItem} {dat : K301ItemCertData}
    (hv : K301ItemValid cert sk mt it dat)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert sk = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = dat.rawCert.K)
    (shift : Nat) (mirror : Bool)
    (hFilt : WordMatchesDPFilter dat.rawCert.filter
      (extractedShellWord D
        (dihedralShellRing D
          (by
            have hSchema := (Bool.and_eq_true _ _).mp
              ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
            unfold checkDPSchemaMode at hSchema
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
            omega)
          (fun t : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hK.symm))
          shift mirror)) none)
    (W : Fin dat.rawCert.kTables → GlobalDualWeights D)
    (hpsi : ∀ (j : Fin dat.rawCert.kTables) (k : Fin D.B), (W j).wL k + (W j).wR (ownerPrev D k) ≤ 0)
    (faceSlot : Fin dat.rawCert.kTables → D.Face → Nat)
    (bndSlot : Fin dat.rawCert.kTables → Fin D.B → Nat)
    (hFaceBound : ∀ (j : Fin dat.rawCert.kTables) (f : D.Face),
      PhysicalFaceBound D (dat.rawCert.faceBounds.getD (faceSlot j f) 0) (dualFaceWeight (W j) f))
    (hBndBound : ∀ (j : Fin dat.rawCert.kTables) (k : Fin D.B),
      PhysicalBndBound D (dat.rawCert.bndBounds.getD (bndSlot j k) 0) (dualBoundaryWeight (W j) k))
    (hFaceFixPerm : ∀ j : Fin dat.rawCert.kTables,
      ((centralFaces D).toList.map (faceSlot j)).Perm
        (dat.rawCert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).faceIdxs.toList)
    (hBndFixEmpty : ∀ j : Fin dat.rawCert.kTables,
      (dat.rawCert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).bndIdxs.toList = [])
    (hStepPerm : ∀ (j : Fin dat.rawCert.kTables) (t : Fin dat.rawCert.K),
      let hKPos : 0 < dat.rawCert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun u : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (u.cast hK.symm))
        shift mirror
      let word := extractedShellWord D ring
      let sc := k301LocalAt word t.val
      let sn := k301LocalAt word ((t.val + 1) % dat.rawCert.K)
      let cg := stepEarCarryG dat.rawCert.filter (k301LocalAt word) t.val
      let ts := (selectRawTermSpec dat.rawCert t.val sc sn false 0 false 0 false false 0 cg).getD j.val ⟨#[], #[], 0⟩
      ((coreStepFaces D hT hCore hK hKPos shift mirror t).toList.map (faceSlot j)).Perm ts.faceIdxs.toList ∧
      ((coreStepBnd D hT hCore hK hKPos shift mirror t).toList.map (bndSlot j)).Perm ts.bndIdxs.toList)
    (hPiMatch : ∀ j : Fin dat.rawCert.kTables,
      let hKPos : 0 < dat.rawCert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun u : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (u.cast hK.symm))
        shift mirror
      let cycleSteps := buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
        (fun t => k301LocalAt (extractedShellWord D ring) t)
        (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none;
      -(2 * (W j).L + 2 * (∑ v ∈ D.interiorSites, (W j).p v)) ≤
        (allTablePiAngleNum dat.rawCert cycleSteps j.val : ℝ) / (dat.rawCert.den : ℝ)) :
    False :=
  fixed_skeleton_excluded_of_core_complete_k2 D hT hCore hClean dat.rawCert
    (hv.hCheckRaw hWfSk) hK (by rw [hv.hFilterE1, hE1Zero]; rfl) shift mirror
    k301LocalCode (selectRawTermSpec dat.rawCert) (hv.hCoreComplete hE1Zero hWfSk) hFilt
    W hpsi faceSlot bndSlot hFaceBound hBndBound hFaceFixPerm hBndFixEmpty hStepPerm hPiMatch

/-- Direct item-level exclusion for single-`C6` cap (`c2 = 1, e1 = 0`) configurations,
combining `K301ItemValid` with `CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover_c2`
and `Frontend.SkeletonRealization.fixed_skeleton_physical_excluded`. -/
theorem K301ItemValid.excluded_of_core_c2
    {cert : K301FullCert} {sk : Skel301} {mt : K301FullMother}
    {it : K301FullItem} {dat : K301ItemCertData}
    (hv : K301ItemValid cert sk mt it dat)
    (hE1Zero : cert.e1Flag = 0)
    (hC2Ne : cert.c2Flag ≠ 0)
    (hWfSk : skel301WellFormed cert sk = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (ring : Fin dat.rawCert.K → Fin D.m)
    (ring_shell : ∀ t : Fin dat.rawCert.K, ring t ∈ ShellSites D)
    (ring_inj : Function.Injective ring)
    (shift : Nat) (mirror : Bool)
    (fullWord : List Nat) (hFullLen : fullWord.length = dat.rawCert.K + 2)
    (hFullSumPos : 0 < fullWord.sum)
    (capIdx : Nat) (hCapLt : capIdx < dat.rawCert.K)
    (hTipA : dat.rawCert.filter.gLo ≤ fullWord.getD (capIdx + 1) 0 ∧
      fullWord.getD (capIdx + 1) 0 ≤ dat.rawCert.filter.gMaxTip)
    (hTipB : dat.rawCert.filter.gLo ≤ fullWord.getD (capIdx + 2) 0 ∧
      fullWord.getD (capIdx + 2) 0 ≤ dat.rawCert.filter.gMaxTip)
    (hFilt : WordMatchesDPFilter dat.rawCert.filter
      ((List.range dat.rawCert.K).map fun t => fullWord.getD (if t ≤ capIdx then t else t + 2) 0)
      (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0)))
    (tableProofs : ∀ j < dat.rawCert.kTables,
      PhysicalTableTelescoping D dat.rawCert
        (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
          (fun t => k301LocalAt fullWord (if t ≤ capIdx then t else t + 2))
          ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
          (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))) j) :
    False := by
  have hchk := hv.hCheckRaw hWfSk
  have hSchema : checkDPSchemaMode dat.rawCert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hK3 : 3 ≤ dat.rawCert.K := hSchema.1.1.1.1.1.1.1.2
  have hFilterK : dat.rawCert.filter.K = dat.rawCert.K := hSchema.1.1.1.1.1.1.2
  have hC2True : dat.rawCert.filter.c2Flag = true := by
    rw [hv.hFilterC2]; exact bne_iff_ne.mpr hC2Ne
  have hE1False : dat.rawCert.filter.e1Flag = false := by
    rw [hv.hFilterE1, hE1Zero]; rfl
  let w := k301_cycle_witness_of_coreBlockCover_c2 D dat.rawCert hFilterK hK3
    hE1False hC2True shift mirror fullWord hFullLen hFullSumPos capIdx hCapLt
    hTipA hTipB k301LocalCode (selectRawTermSpec dat.rawCert)
    (hv.hCoreComplete hE1Zero hWfSk) hFilt
  exact fixed_skeleton_physical_excluded hchk
    ⟨hT, ring, ring_shell, ring_inj, w.s0Local, w.g0, w.e1Prox0, w.hStartMem, w.hProxMem,
      w.cycleSteps, w.hKPos, w.hLen, w.hStepMem, w.states, w.hStatesLen,
      w.hInit, w.hAdvance, w.hAccept, tableProofs⟩

/-- Direct item-level exclusion for excised single-ear (`e1 = 1`) configurations,
combining `K301ItemValid` with `fixed_skeleton_excluded_of_online_complete_e1` and
canonical boundary edge counts `stepBndEdgeCount`. -/
theorem K301ItemValid.excluded_of_core_e1
    {cert : K301FullCert} {sk : Skel301} {mt : K301FullMother}
    {it : K301FullItem} {dat : K301ItemCertData}
    (hv : K301ItemValid cert sk mt it dat)
    (hE1Ne : cert.e1Flag ≠ 0)
    (hWfSk : skel301WellFormed cert sk = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hK : shellCount D = dat.rawCert.K)
    (shift : Nat) (mirror : Bool)
    (word : List Nat) (hWordLen : word.length = dat.rawCert.K)
    (B0 cutPos : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (hWordSum : word.sum = B0)
    (hFilt : WordMatchesDPFilter dat.rawCert.filter word none)
    (tableProofs : ∀ j < dat.rawCert.kTables,
      PhysicalTableTelescoping D dat.rawCert
        (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
          (k301LocalAt word)
          (buildE1StepTrace true dat.rawCert.filter.psiMode B0 cutPos
            ((List.range dat.rawCert.K).map fun t =>
              stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0))) none) j) :
    False := by
  have hchk := hv.hCheckRaw hWfSk
  have hSchema : checkDPSchemaMode dat.rawCert = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hchk).1).1
  unfold checkDPSchemaMode at hSchema
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSchema
  have hKPos : 0 < dat.rawCert.K := by omega
  let stepEdgeCounts := (List.range dat.rawCert.K).map fun t =>
    stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0)
  have hSecLen : stepEdgeCounts.length = dat.rawCert.K := by simp [stepEdgeCounts]
  have hSecSum : stepEdgeCounts.sum = B0 := by
    dsimp only [stepEdgeCounts]
    rw [← hWordLen]
    exact (stepBndEdgeCounts_sum_eq_word_sum word (by omega)).trans hWordSum
  have hStepCnt : ∀ t < dat.rawCert.K, stepEdgeCounts.getD t 0 =
      stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0) := by
    intro t ht
    simp [stepEdgeCounts, List.getD, ht]
  exact fixed_skeleton_excluded_of_online_complete_e1 D hT hCore dat.rawCert hchk hK
    (by rw [hv.hFilterE1]; exact bne_iff_ne.mpr hE1Ne) shift mirror word hWordLen (by omega)
    B0 cutPos hB3 hCut stepEdgeCounts hSecLen hSecSum hStepCnt
    k301LocalCode (selectRawTermSpec dat.rawCert) (hv.hOnlineComplete hWfSk) hFilt tableProofs

/-- **`CompactStream.Payload`-Parameterized Exclusion Theorem (Ordinary `e1 = 0`)**:
universally over ANY `payload: CompactStream.Payload`, if
`checkK301FullFromPayload oracle payload = true` and `D` matches skeleton `skIdx` of the
decoded bundle (`e1Flag = 0`, `skel301WellFormed = true`), then `False` — combining
directly with `CyclicDP.AutomatonSpec.fixed_skeleton_excluded_of_core_complete`. -/
theorem cyclicDP_payload_excluded
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK301FullFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (hMatch : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
      (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
      it.skIdx = skIdx →
      have hKRaw : shellCount D = dat.rawCert.K := hK.trans hv.hK.symm
      have hKPos : 0 < dat.rawCert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun t : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hKRaw.symm))
        shift mirror
      WordMatchesDPFilter dat.rawCert.filter (extractedShellWord D ring) none ∧
      ∀ j < dat.rawCert.kTables,
        PhysicalTableTelescoping D dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt (extractedShellWord D ring) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) j) :
    False := by
  obtain ⟨data', cert', hDec', hCert', hValid⟩ := checkK301FullFromPayload_sound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  obtain ⟨i, dat, hiSk, _, hv⟩ := hValid.validForSkel hSkLt
  have ⟨hFilt, hTables⟩ := hMatch (cert.mothers.getD cert.items[i].mid default) cert.items[i] dat hv hiSk
  exact hv.excluded_of_core hE1Zero hWfSk D hT hCore hClean (hK.trans hv.hK.symm) shift mirror hFilt hTables

/-- **`CompactStream.Payload`-Parameterized Direct K2-Oracle Exclusion Theorem (`e1 = 0`)**:
universally over ANY `payload: CompactStream.Payload`, delivers the certified online-K2
oracle `hv.certifiedK2Oracle` together with `dat.rawCert` straight into
`CyclicDP.AutomatonSpec.fixed_skeleton_excluded_of_core_complete_k2`. -/
theorem cyclicDP_payload_excluded_k2
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK301FullFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (hMatch : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
      (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
      it.skIdx = skIdx →
      have hKRaw : shellCount D = dat.rawCert.K := hK.trans hv.hK.symm
      have hKPos : 0 < dat.rawCert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun t : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hKRaw.symm))
        shift mirror
      WordMatchesDPFilter dat.rawCert.filter (extractedShellWord D ring) none ∧
      ∃ (W : Fin dat.rawCert.kTables → GlobalDualWeights D)
        (faceSlot : Fin dat.rawCert.kTables → D.Face → Nat)
        (bndSlot : Fin dat.rawCert.kTables → Fin D.B → Nat),
        (∀ (j : Fin dat.rawCert.kTables) (k : Fin D.B), (W j).wL k + (W j).wR (ownerPrev D k) ≤ 0) ∧
        (∀ (j : Fin dat.rawCert.kTables) (f : D.Face),
          PhysicalFaceBound D (dat.rawCert.faceBounds.getD (faceSlot j f) 0) (dualFaceWeight (W j) f)) ∧
        (∀ (j : Fin dat.rawCert.kTables) (k : Fin D.B),
          PhysicalBndBound D (dat.rawCert.bndBounds.getD (bndSlot j k) 0) (dualBoundaryWeight (W j) k)) ∧
        (∀ j : Fin dat.rawCert.kTables,
          ((centralFaces D).toList.map (faceSlot j)).Perm
            (dat.rawCert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).faceIdxs.toList) ∧
        (∀ j : Fin dat.rawCert.kTables,
          (dat.rawCert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).bndIdxs.toList = []) ∧
        (∀ (j : Fin dat.rawCert.kTables) (t : Fin dat.rawCert.K),
          let word := extractedShellWord D ring
          let sc := k301LocalAt word t.val
          let sn := k301LocalAt word ((t.val + 1) % dat.rawCert.K)
          let cg := stepEarCarryG dat.rawCert.filter (k301LocalAt word) t.val
          let ts := (selectRawTermSpec dat.rawCert t.val sc sn false 0 false 0 false false 0 cg).getD j.val ⟨#[], #[], 0⟩
          ((coreStepFaces D hT hCore hKRaw hKPos shift mirror t).toList.map (faceSlot j)).Perm ts.faceIdxs.toList ∧
          ((coreStepBnd D hT hCore hKRaw hKPos shift mirror t).toList.map (bndSlot j)).Perm ts.bndIdxs.toList) ∧
        (∀ j : Fin dat.rawCert.kTables,
          let cycleSteps := buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt (extractedShellWord D ring) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none;
          -(2 * (W j).L + 2 * (∑ v ∈ D.interiorSites, (W j).p v)) ≤
            (allTablePiAngleNum dat.rawCert cycleSteps j.val : ℝ) / (dat.rawCert.den : ℝ))) :
    False := by
  obtain ⟨data', cert', hDec', hCert', hValid⟩ := checkK301FullFromPayload_sound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  obtain ⟨i, dat, hiSk, _, hv⟩ := hValid.validForSkel hSkLt
  obtain ⟨hFilt, W, faceSlot, bndSlot, hpsi, hFB, hBB, hFFP, hBFE, hSP, hPi⟩ :=
    hMatch (cert.mothers.getD cert.items[i].mid default) cert.items[i] dat hv hiSk
  exact hv.excluded_of_core_k2 hE1Zero hWfSk D hT hCore hClean (hK.trans hv.hK.symm) shift mirror
    hFilt W hpsi faceSlot bndSlot hFB hBB hFFP hBFE hSP hPi

/-- **`CompactStream.Payload`-Parameterized Single-`C6` Cap Exclusion Theorem (`c2 = 1, e1 = 0`)**:
universally over ANY `payload: CompactStream.Payload`, combines `checkK301FullFromPayload_sound`
with `CyclicDP.AutomatonSpec.k301_cycle_witness_of_coreBlockCover_c2` and
`Frontend.SkeletonRealization.fixed_skeleton_physical_excluded`. -/
theorem cyclicDP_payload_excluded_c2
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK301FullFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hC2Ne : cert.c2Flag ≠ 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (ring : Fin (cert.skels.getD skIdx default).K → Fin D.m)
    (ring_shell : ∀ t : Fin (cert.skels.getD skIdx default).K, ring t ∈ ShellSites D)
    (ring_inj : Function.Injective ring)
    (shift : Nat) (mirror : Bool)
    (fullWord : List Nat) (hFullLen : fullWord.length = (cert.skels.getD skIdx default).K + 2)
    (hFullSumPos : 0 < fullWord.sum)
    (capIdx : Nat) (hCapLt : capIdx < (cert.skels.getD skIdx default).K)
    (hTipA : (mkItem301Filter cert (cert.skels.getD skIdx default)).gLo ≤ fullWord.getD (capIdx + 1) 0 ∧
      fullWord.getD (capIdx + 1) 0 ≤ (mkItem301Filter cert (cert.skels.getD skIdx default)).gMaxTip)
    (hTipB : (mkItem301Filter cert (cert.skels.getD skIdx default)).gLo ≤ fullWord.getD (capIdx + 2) 0 ∧
      fullWord.getD (capIdx + 2) 0 ≤ (mkItem301Filter cert (cert.skels.getD skIdx default)).gMaxTip)
    (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default))
      ((List.range (cert.skels.getD skIdx default).K).map fun t => fullWord.getD (if t ≤ capIdx then t else t + 2) 0)
      (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0)))
    (hTables : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
      it.skIdx = skIdx → K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
      ∀ j < dat.rawCert.kTables,
        PhysicalTableTelescoping D dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt fullWord (if t ≤ capIdx then t else t + 2))
            ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
            (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))) j) :
    False := by
  obtain ⟨data', cert', hDec', hCert', hValid⟩ := checkK301FullFromPayload_sound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  have hE1Zero : cert.e1Flag = 0 := (hValid.hC2Compat hC2Ne).2.1
  obtain ⟨i, dat, hiSk, _, hv⟩ := hValid.validForSkel hSkLt
  have hKRaw := hv.hK
  exact hv.excluded_of_core_c2 hE1Zero hC2Ne hWfSk D hT
    (fun t => ring (t.cast hKRaw))
    (fun t => ring_shell (t.cast hKRaw))
    (fun a b h => Fin.ext (by
      have h' := congrArg Fin.val (ring_inj h)
      simpa using h'))
    shift mirror fullWord (by rw [hKRaw]; exact hFullLen) hFullSumPos
    capIdx (by rw [hKRaw]; exact hCapLt)
    (by rw [hv.hFilterEq]; exact hTipA)
    (by rw [hv.hFilterEq]; exact hTipB)
    (by rw [hv.hFilterEq, hKRaw]; exact hFilt)
    (hTables _ _ dat hiSk hv)

/-- **`CompactStream.Payload`-Parameterized Excised Single-Ear Exclusion Theorem (`e1 = 1`)**:
universally over ANY `payload: CompactStream.Payload`, combines `checkK301FullFromPayload_sound`
with `fixed_skeleton_excluded_of_online_complete_e1` and `stepBndEdgeCounts_sum_eq_word_sum`. -/
theorem cyclicDP_payload_excluded_e1
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK301FullFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Ne : cert.e1Flag ≠ 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (word : List Nat) (hWordLen : word.length = (cert.skels.getD skIdx default).K)
    (B0 cutPos : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (hWordSum : word.sum = B0)
    (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default)) word none)
    (hTables : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
      it.skIdx = skIdx → K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
      ∀ j < dat.rawCert.kTables,
        PhysicalTableTelescoping D dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (k301LocalAt word)
            (buildE1StepTrace true dat.rawCert.filter.psiMode B0 cutPos
              ((List.range dat.rawCert.K).map fun t =>
                stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0))) none) j) :
    False := by
  obtain ⟨data', cert', hDec', hCert', hValid⟩ := checkK301FullFromPayload_sound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  obtain ⟨i, dat, hiSk, _, hv⟩ := hValid.validForSkel hSkLt
  exact hv.excluded_of_core_e1 hE1Ne hWfSk D hT hCore (hK.trans hv.hK.symm) shift mirror
    word (hWordLen.trans hv.hK.symm) B0 cutPos hB3 hCut hWordSum
    (by rw [hv.hFilterEq]; exact hFilt)
    (hTables _ _ dat hiSk hv)

end DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
