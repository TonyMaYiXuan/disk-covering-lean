module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.N30.Lower.Energy.FlowDuality
public import DiskCovering.N30.Lower.Residual.FlowDuality.Realization
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
import Mathlib.Tactic

@[expose] public section

/-!
Kernel equivalence bridge for the online streaming flow-duality verifier and
quantized K2-hint cache, parameterized over `CompactStream.Payload` inputs and
an abstract sound K2 evaluator triple `(evalFace, evalBnd, evalPad)`:

1. **Zero-Allocation Loop & Open-Addressing `FastMap` Soundness**:
   Exact equivalence of tail-recursive `allIdx`/`allArray` quantifiers with
   `List.all`, exact bit-shift floor/ceiling division at scale `S = 2^64`, and
   unconditional lookup soundness for power-of-two linear-probing `FastMap`
   tables built by `buildSortedMap`.

2. **Quantized K2-Hint Cache & Exact Gauge-Shift Soundness**:
   Soundness of `sh`-quantized (`sh ≤ 48`) upper-bound hints `h * 2^sh`
   independently certified by any proved-sound `K2EvaluatorSpec` (instantiable
   in one line by fast K2 evaluators or classic `BoxTree`/`autoCheck`),
   exact `S_3`-permutation and constant-angle gauge-shift lemmas for both
   `FaceSpec` (`+ upperPiRat c den`) and `BoundarySpec` (`+ upperPiRat (-c) den`),
   and unconditional construction of `Oracles.OracleAdapter.CertifiedK2Oracle` (and
   `CertifiedK2BoxOracle` when backed by `BoxTree`/`autoCheck`).

3. **Online Streaming Verifier Mirror & Factored-`C6` / `Psi` Materialization**:
   Exact pure-computable mirror of the online flow-duality decoders
   (`decodeK4RawBundle`, `decodeK4Pot`, `decodeK2HintTable`, `expandK4Pi02`),
   zero-Floyd-Warshall `Psi` block reconstruction (`reconstructK4PsiBlock`),
   forward DAG `fc6` Bellman DP (`evalK4Fc6OutMax`) with full layer-witness
   materialization (`materializeFc6Cert`), and the eight-phase streaming online
   slice verifier.

4. **Streaming-to-Materialized Equivalence & `Payload`-Parameterized Theorems**:
   Proves that whenever the streaming online verifier accepts a
   `CompactStream.Payload`-decoded `(bundle, pot, k2Hints)` shard/bundle/slice,
   every slice materializes to a concrete `(cert: K4SliceCert, S: K4AutomatonSchema,
   O: CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds)` satisfying:
   - `FlowDuality.checkK4Slice cert = true` (including exact `B = BFull` /
     `B + 1 = BFull` kind guards),
   - all ten clauses of scoped `K4OnlineTransitionComplete cert S p`,
   - exact domain-box parameter equality (`checkRawSliceMatchesBox`), and
   - certified K2 face, boundary (`AtScaleU30`), and virtual-pad oracles.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline

open DiskCovering.Exact.Certificate.CompactStream
open DiskCovering.N30.Lower.Residual.Interface (Q0)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS alphaMax chordSq halfChord
   autoCheckBoundary autoCheckBoundary_sound)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceLinC faceQuadA faceQuadB faceObj
   PadSpec PadDomain padObj
   autoCheckFace autoCheckFace_sound autoCheckPad autoCheckPad_sound)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 Q0_eq_u30_frac)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4Kind IntCoreTuple upperPiRat upperPiRat_ge n23Bounds evalN23Term
   sumBoundIdxs matGet isSquareMat
   K4PsiBlock checkK4PsiBlock K4FactoredC6Cert checkK4FactoredC6
   K4CondB K4CondC K4DeepSpec K4IntCoreRow K4EdgeKind K4TransEdge K4SliceCert
   checkK4CondB checkK4CondC evalK4DeepSpecs checkK4IntCoreRow
   evalK4EdgeWeight checkK4Edge evalK4BudgetHi checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (PadParams)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (DomainBox IntInterval)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (checkK4SliceMatchesBox)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2FaceBoxCert K2BoundaryCert K2BoundaryBoxCert K2PadCert K2PadBoxCert
   CertifiedK2Oracle CertifiedK2BoxOracle)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4CutKind K4CutPair K4ShellSig K4Layer K4NodeKey K4Ear2Orient
   mAlphaCost a1ExtraConst a2Xb1ExtraConst a3ExtraConst a3EarExtraConst
   a3Ear2UnfactoredExtraConst a3Ear2FactoredExtraConst fc6StateIdx
   K4AutomatonSchema OPCoreGraph opCoreCatalog)

/-! ## Section 1: Pure Stream Helpers, Bit-Shift Arithmetic & `FastMap` Soundness -/

/-- Tail-recursive index quantifier matching `(List.range n).all f`. -/
def allIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then allIdxAux n (i + 1) f else false
  else true
termination_by n - i

@[inline] def allIdx (n : Nat) (f : Nat → Bool) : Bool :=
  allIdxAux n 0 f

/-- Tail-recursive array quantifier matching `a.toList.all f`. -/
def allArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then allArrayAux a (i + 1) f else false
  else true
termination_by a.size - i

@[inline] def allArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  allArrayAux a 0 f

theorem allIdxAux_iff (n i : Nat) (f : Nat → Bool) :
    allIdxAux n i f = true ↔ ∀ j, i ≤ j → j < n → f j = true := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    unfold allIdxAux
    simp only [hge, ↓reduceIte, true_iff]
    intro j hij hjn; omega
  | succ k ih =>
    have hlt : i < n := by omega
    unfold allIdxAux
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
  constructor
  · intro h i hi; exact h i (List.mem_range.mp hi)
  · intro h i hi; exact h i (List.mem_range.mpr hi)

theorem allArrayAux_iff {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    allArrayAux a i f = true ↔ ∀ (j : Nat) (hj : j < a.size), i ≤ j → f a[j] = true := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬(i < a.size) := by omega
    unfold allArrayAux
    simp only [hge, ↓reduceDIte, true_iff]
    intro j hj hij; omega
  | succ k ih =>
    have hlt : i < a.size := by omega
    unfold allArrayAux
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

/-- Fast exact floor division `⌊a / 2^64⌋` matching the native kernel. -/
@[inline] def fdivS (a : Int) : Int :=
  if 0 ≤ a then Int.ofNat (a.toNat >>> 64)
  else -Int.ofNat ((((-a).toNat - 1) >>> 64) + 1)

/-- Fast exact ceiling division `⌈a / 2^64⌉` matching the native kernel. -/
@[inline] def cdivS (a : Int) : Int :=
  -fdivS (-a)

theorem S_eq_pow64 : S = (2 : Int) ^ 64 := by decide

theorem fdivS_eq_fdivPos (a : Int) : fdivS a = fdivPos a S := by
  unfold fdivS fdivPos
  have hS : S = Int.ofNat (2 ^ 64) := by decide
  rw [hS]
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    simp only [Int.toNat_natCast]
    exact (Int.natCast_ediv n (2 ^ 64)).symm
  · simp only [ha, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hneg : 0 < -a := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hneg.le
    have ha_eq : a = -(m : Int) := by omega
    rw [ha_eq]
    have htoNat : (-(-(m : Int))).toNat = m := by simp
    rw [htoNat]
    have hm_pos : 0 < m := by omega
    have hq := Nat.div_add_mod (m - 1) (2 ^ 64)
    have hr := Nat.mod_lt (m - 1) (show 0 < 2 ^ 64 by positivity)
    have hdiv : (-(m : Int)) / ((2 ^ 64 : Nat) : Int) = -(((m - 1) / 2 ^ 64 + 1 : Nat) : Int) := by
      omega
    exact hdiv.symm

theorem cdivS_eq_cdivPos (a : Int) : cdivS a = cdivPos a S := by
  unfold cdivS cdivPos
  rw [fdivS_eq_fdivPos]
  rfl

theorem upperPiRat_zero {den : Int} (hden : 0 < den) : upperPiRat 0 den = 0 := by
  unfold upperPiRat FixedIv.ofFrac FixedIv.mul fdivPos cdivPos
  simp only [hden, ↓reduceIte, zero_mul, Int.zero_ediv, neg_zero, max_self]

theorem upperPiRat_ite_eq {num den : Int} (hden : 0 < den) :
    (if num == 0 then 0 else upperPiRat num den) = upperPiRat num den := by
  by_cases h : num = 0
  · subst h; simp [upperPiRat_zero hden]
  · simp [h]

theorem int_shiftLeft_one_eq_pow (sh : Nat) :
    Int.ofNat (Nat.shiftLeft 1 sh) = (2 : Int) ^ sh := by
  change ((1 <<< sh : Nat) : Int) = (2 : Int) ^ sh
  rw [Nat.shiftLeft_eq, one_mul]
  norm_cast

theorem int_shiftLeft_one_pos (sh : Nat) :
    (0 : Int) < Int.ofNat (Nat.shiftLeft 1 sh) := by
  rw [int_shiftLeft_one_eq_pow]
  positivity

/-- Stream cursor readers matching the native kernel. -/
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

def readIntArray (data : Array Int) (pos : Nat) : Option (Array Int × Nat) :=
  readArray readInt data pos

def readNatArray (data : Array Int) (pos : Nat) : Option (Array Nat × Nat) :=
  readArray readNat data pos

/-- Open-addressing hash map mirroring the native online verifier. -/
structure FastMap (K : Type) where
  keys : Array (Option K)
  vals : Array Int
  mask : Nat
  count : Nat

def nextPow2Aux : Nat → Nat → Nat → Nat
  | 0, _, cur => cur
  | fuel + 1, target, cur => if target ≤ cur then cur else nextPow2Aux fuel target (cur * 2)

@[inline] def nextPow2 (target : Nat) : Nat :=
  let t := if target < 8 then 8 else target
  nextPow2Aux 64 t 8

theorem nextPow2Aux_spec (fuel target p : Nat) (ht : target ≤ 2 ^ (p + fuel)) :
    ∃ q, nextPow2Aux fuel target (2 ^ p) = 2 ^ q ∧ target ≤ 2 ^ q ∧ p ≤ q := by
  induction fuel generalizing p with
  | zero =>
    exact ⟨p, rfl, by simpa using ht, le_rfl⟩
  | succ k ih =>
    unfold nextPow2Aux
    by_cases hle : target ≤ 2 ^ p
    · exact ⟨p, by simp [hle], hle, le_rfl⟩
    · simp only [hle, ↓reduceIte]
      have hpow : 2 ^ p * 2 = 2 ^ (p + 1) := by rw [Nat.pow_succ]
      rw [hpow]
      have ht' : target ≤ 2 ^ ((p + 1) + k) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
      obtain ⟨q, hq1, hq2, hq3⟩ := ih (p + 1) ht'
      exact ⟨q, hq1, hq2, by omega⟩

theorem nextPow2_spec {target : Nat} (ht : target ≤ 2 ^ 67) :
    ∃ q, nextPow2 target = 2 ^ q ∧ target ≤ 2 ^ q ∧ 8 ≤ 2 ^ q := by
  unfold nextPow2
  set t := if target < 8 then 8 else target
  have ht2 : t ≤ 2 ^ (3 + 64) := by
    dsimp only [t]
    split_ifs <;> omega
  obtain ⟨q, hq1, hq2, hq3⟩ := nextPow2Aux_spec 64 t 3 ht2
  have h8 : 8 ≤ 2 ^ q := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq3
  refine ⟨q, by simpa using hq1, ?_, h8⟩
  dsimp only [t] at hq2
  split_ifs at hq2 <;> omega

def FastMap.empty {K : Type} (expected : Nat) : FastMap K :=
  let cap := nextPow2 (expected * 2 + 8)
  { keys := Array.replicate cap none, vals := Array.replicate cap 0, mask := cap - 1, count := 0 }

@[inline] def probeSlotAux {K : Type} [BEq K] (keys : Array (Option K)) (mask : Nat) (k : K) :
    Nat → Nat → Nat
  | 0, slot => slot
  | fuel + 1, slot =>
    match keys.getD slot none with
    | none => slot
    | some k' =>
      if k' == k then slot
      else probeSlotAux keys mask k fuel ((slot + 1) &&& mask)

@[inline] def FastMap.getOpt {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) : Option Int :=
  let slot0 := (hash k).toNat &&& m.mask
  let slot := probeSlotAux m.keys m.mask k m.keys.size slot0
  match m.keys.getD slot none with
  | none => none
  | some _ => some (m.vals.getD slot 0)

@[inline] def FastMap.contains {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) : Bool :=
  (m.getOpt k).isSome

def FastMap.insertRaw {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) (v : Int) : FastMap K :=
  let slot0 := (hash k).toNat &&& m.mask
  let slot := probeSlotAux m.keys m.mask k m.keys.size slot0
  match m.keys.getD slot none with
  | none =>
    { m with keys := m.keys.set! slot (some k), vals := m.vals.set! slot v, count := m.count + 1 }
  | some _ =>
    { m with vals := m.vals.set! slot v }

def FastMap.rehash {K : Type} [BEq K] [Hashable K] (m : FastMap K) (newCap : Nat) : FastMap K :=
  let init : FastMap K := {
    keys := Array.replicate newCap none, vals := Array.replicate newCap 0,
    mask := newCap - 1, count := 0 }
  let rec go (i : Nat) (acc : FastMap K) : FastMap K :=
    if h : i < m.keys.size then
      match m.keys[i] with
      | none => go (i + 1) acc
      | some k => go (i + 1) (acc.insertRaw k (m.vals.getD i 0))
    else acc
  termination_by m.keys.size - i
  go 0 init

def FastMap.insert {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) (v : Int) : FastMap K :=
  let m' := if (m.count + 1) * 2 > m.keys.size then m.rehash (m.keys.size * 2) else m
  m'.insertRaw k v

structure FastSet (K : Type) where
  map : FastMap K
  items : Array K

def FastSet.empty {K : Type} (expected : Nat) : FastSet K :=
  { map := FastMap.empty expected, items := Array.emptyWithCapacity expected }

def FastSet.add {K : Type} [BEq K] [Hashable K] (s : FastSet K) (k : K) : FastSet K :=
  let m := if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map
  let slot0 := (hash k).toNat &&& m.mask
  let slot := probeSlotAux m.keys m.mask k m.keys.size slot0
  match m.keys.getD slot none with
  | some _ => { s with map := m }
  | none =>
    { map := { m with keys := m.keys.set! slot (some k), count := m.count + 1 }
      items := s.items.push k }

def FastSet.toSorted {K : Type} (s : FastSet K) (cmp : K → K → Ordering) : Array K :=
  s.items.mergeSort (fun a b => cmp a b == .lt)

def buildSortedMap {K : Type} [BEq K] [Hashable K] [Inhabited K]
    (sortedKeys : Array K) (vals : Array Int) : Option (FastMap K) :=
  if sortedKeys.size != vals.size then none
  else
    let m0 : FastMap K := FastMap.empty sortedKeys.size
    let m := (List.range sortedKeys.size).foldl (init := m0) fun acc i =>
      acc.insertRaw (sortedKeys.getD i default) (vals.getD i 0)
    some m

/-! ### Open-Addressing `FastMap` Soundness Proofs -/

private theorem nat_and_pow2_sub_one (x p : Nat) :
    x &&& (2 ^ p - 1) = x % 2 ^ p := by
  simp

private theorem array_getD_set!_self {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) (v d : α) :
    (a.set! i v).getD i d = v := by
  have hi' : i < (a.set! i v).size := by simp [hi]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  simp [Array.set!_eq_setIfInBounds]

private theorem array_getD_set!_ne {α : Type} (a : Array α) {i j : Nat} (hne : j ≠ i) (v d : α) :
    (a.set! i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    simp [Ne.symm hne]
    exact hj
  · have hj' : ¬(j < (a.set! i v).size) := by simp [hj]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj'),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]

/-- Number of occupied slots in `keys`. -/
def occupiedCount {K : Type} (keys : Array (Option K)) : Nat :=
  (List.range keys.size).countP fun i => (keys.getD i none).isSome

private theorem exists_none_of_occupiedCount_lt {K : Type} (keys : Array (Option K))
    (hlt : occupiedCount keys < keys.size) :
    ∃ j < keys.size, keys.getD j none = none := by
  by_contra hall
  push Not at hall
  have hcp : occupiedCount keys = keys.size := by
    unfold occupiedCount
    have hallSome : ∀ i ∈ List.range keys.size, (keys.getD i none).isSome = true := by
      intro i hi
      have hne := hall i (List.mem_range.mp hi)
      cases hget : keys.getD i none with
      | none => exact (hne hget).elim
      | some _ => rfl
    rw [List.countP_eq_length.mpr hallSome, List.length_range]
  omega

private theorem probeSlotAux_hits {K : Type} [BEq K] [LawfulBEq K]
    (keys : Array (Option K)) (p : Nat) (_hsz : keys.size = 2 ^ p)
    (k : K) :
    ∀ (d fuel slot : Nat), d < fuel → slot < 2 ^ p →
      keys.getD ((slot + d) % 2 ^ p) none = none →
      let res := probeSlotAux keys (2 ^ p - 1) k fuel slot
      res < 2 ^ p ∧ (keys.getD res none = none ∨ keys.getD res none = some k) := by
  intro d
  induction d with
  | zero =>
    intro fuel slot hlt hslot hnone
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at hnone
      dsimp only
      rw [probeSlotAux, hnone]
      exact ⟨hslot, Or.inl hnone⟩
  | succ d ih =>
    intro fuel slot hlt hslot hnone
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only
      rw [probeSlotAux]
      cases hcur : keys.getD slot none with
      | none => exact ⟨hslot, Or.inl hcur⟩
      | some k' =>
        by_cases heq : (k' == k) = true
        · simp only [heq, ↓reduceIte]
          have hkk : k' = k := eq_of_beq heq
          subst hkk
          exact ⟨hslot, Or.inr hcur⟩
        · have hne : (k' == k) = false := Bool.eq_false_iff.mpr heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hnext : (slot + 1) &&& (2 ^ p - 1) = (slot + 1) % 2 ^ p :=
            nat_and_pow2_sub_one (slot + 1) p
          rw [hnext]
          have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
          have hmodLt : (slot + 1) % 2 ^ p < 2 ^ p := Nat.mod_lt _ hpos
          have hmodEq : ((slot + 1) % 2 ^ p + d) % 2 ^ p = (slot + (d + 1)) % 2 ^ p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show slot + 1 + d = slot + (d + 1) by omega]
          rw [← hmodEq] at hnone
          exact ih f ((slot + 1) % 2 ^ p) (by omega) hmodLt hnone

/-- Well-formedness invariant for a `FastMap K` certifying that every stored
`(k, v)` pair satisfies predicate `P k v` and the table has at least one empty
slot so linear probing terminates cleanly. -/
structure FastMapWF {K : Type} (P : K → Int → Prop) (m : FastMap K) : Prop where
  vals_size : m.vals.size = m.keys.size
  pow2 : ∃ p, m.keys.size = 2 ^ p ∧ m.mask = 2 ^ p - 1
  count_eq : m.count = occupiedCount m.keys
  has_space : m.count < m.keys.size
  entry_valid : ∀ i, i < m.keys.size → ∀ k, m.keys.getD i none = some k → P k (m.vals.getD i 0)

theorem FastMapWF.getOpt_sound {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {P : K → Int → Prop} {m : FastMap K} (hwf : FastMapWF P m) {k : K} {v : Int}
    (hget : m.getOpt k = some v) : P k v := by
  obtain ⟨p, hsz, hmask⟩ := hwf.pow2
  have hocc : occupiedCount m.keys < m.keys.size := by rw [← hwf.count_eq]; exact hwf.has_space
  obtain ⟨j, hjLt, hjNone⟩ := exists_none_of_occupiedCount_lt m.keys hocc
  have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  let slot0 := (hash k).toNat &&& m.mask
  have hslot0_eq : slot0 = (hash k).toNat % 2 ^ p := by
    dsimp only [slot0]; rw [hmask]; exact nat_and_pow2_sub_one _ p
  have hslot0_lt : slot0 < 2 ^ p := by rw [hslot0_eq]; exact Nat.mod_lt _ hpos
  let d := (j + 2 ^ p - slot0) % 2 ^ p
  have hd_lt : d < 2 ^ p := Nat.mod_lt _ hpos
  have hd_hit : (slot0 + d) % 2 ^ p = j := by
    have hjP : j < 2 ^ p := by omega
    have h1 : (slot0 + (j + 2 ^ p - slot0) % 2 ^ p) % 2 ^ p =
        (slot0 + (j + 2 ^ p - slot0)) % 2 ^ p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show slot0 + (j + 2 ^ p - slot0) = j + 2 ^ p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hjP]
  have hjNone' : m.keys.getD ((slot0 + d) % 2 ^ p) none = none := by rw [hd_hit]; exact hjNone
  have hres := probeSlotAux_hits m.keys p hsz k d m.keys.size slot0 (by omega) hslot0_lt hjNone'
  let res := probeSlotAux m.keys m.mask k m.keys.size slot0
  have hresEq : res = probeSlotAux m.keys (2 ^ p - 1) k m.keys.size slot0 := by
    dsimp only [res]; rw [hmask]
  have hres2 : res < 2 ^ p ∧ (m.keys.getD res none = none ∨ m.keys.getD res none = some k) := by
    rw [hresEq]; exact hres
  have hget' : (match m.keys.getD res none with
      | none => none
      | some _ => some (m.vals.getD res 0)) = some v := hget
  rcases hres2.2 with hnone | hsome
  · rw [hnone] at hget'; cases hget'
  · rw [hsome] at hget'
    cases hget'
    exact hwf.entry_valid res (by omega) k hsome

private theorem occupiedCount_set_none_to_some {K : Type} (keys : Array (Option K))
    {idx : Nat} (hidx : idx < keys.size) (hnone : keys.getD idx none = none) (k : K) :
    occupiedCount (keys.set! idx (some k)) = occupiedCount keys + 1 := by
  unfold occupiedCount
  have hsz : (keys.set! idx (some k)).size = keys.size := by simp
  rw [hsz]
  have hstep : ∀ n (hn : n ≤ keys.size),
      (List.range n).countP (fun i => ((keys.set! idx (some k)).getD i none).isSome) =
      (List.range n).countP (fun i => (keys.getD i none).isSome) + (if idx < n then 1 else 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.countP_append, List.countP_append, ih (by omega)]
      simp only [List.countP_cons, List.countP_nil]
      by_cases hmi : m = idx
      · subst hmi
        rw [array_getD_set!_self keys hidx (some k) none, hnone]
        simp
      · rw [array_getD_set!_ne keys hmi (some k) none]
        by_cases hlt : idx < m
        · have hlt' : idx < m + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte]
          omega
        · have hlt' : ¬(idx < m + 1) := by omega
          simp only [hlt, hlt', ↓reduceIte]
          omega
  simpa [hidx] using hstep keys.size le_rfl

theorem FastMapWF.insertRaw_wf {K : Type} [BEq K] [LawfulBEq K] [Hashable K]
    {P : K → Int → Prop} {m : FastMap K} (hwf : FastMapWF P m)
    {k : K} {v : Int} (hP : P k v) (hcap : m.count + 1 < m.keys.size) :
    FastMapWF P (m.insertRaw k v) ∧ (m.insertRaw k v).count ≤ m.count + 1 := by
  obtain ⟨p, hsz, hmask⟩ := hwf.pow2
  have hocc : occupiedCount m.keys < m.keys.size := by rw [← hwf.count_eq]; exact hwf.has_space
  obtain ⟨j, hjLt, hjNone⟩ := exists_none_of_occupiedCount_lt m.keys hocc
  have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
  let slot0 := (hash k).toNat &&& m.mask
  have hslot0_eq : slot0 = (hash k).toNat % 2 ^ p := by
    dsimp only [slot0]; rw [hmask]; exact nat_and_pow2_sub_one _ p
  have hslot0_lt : slot0 < 2 ^ p := by rw [hslot0_eq]; exact Nat.mod_lt _ hpos
  let d := (j + 2 ^ p - slot0) % 2 ^ p
  have hd_lt : d < 2 ^ p := Nat.mod_lt _ hpos
  have hd_hit : (slot0 + d) % 2 ^ p = j := by
    have hjP : j < 2 ^ p := by omega
    have h1 : (slot0 + (j + 2 ^ p - slot0) % 2 ^ p) % 2 ^ p =
        (slot0 + (j + 2 ^ p - slot0)) % 2 ^ p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show slot0 + (j + 2 ^ p - slot0) = j + 2 ^ p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hjP]
  have hjNone' : m.keys.getD ((slot0 + d) % 2 ^ p) none = none := by rw [hd_hit]; exact hjNone
  have hres := probeSlotAux_hits m.keys p hsz k d m.keys.size slot0 (by omega) hslot0_lt hjNone'
  let res := probeSlotAux m.keys m.mask k m.keys.size slot0
  have hresEq : res = probeSlotAux m.keys (2 ^ p - 1) k m.keys.size slot0 := by
    dsimp only [res]; rw [hmask]
  have hres2 : res < 2 ^ p ∧ (m.keys.getD res none = none ∨ m.keys.getD res none = some k) := by
    rw [hresEq]; exact hres
  have hresLt : res < m.keys.size := by omega
  have hresValLt : res < m.vals.size := by rw [hwf.vals_size]; exact hresLt
  have hinsEq : m.insertRaw k v =
      match m.keys.getD res none with
      | none => { m with keys := m.keys.set! res (some k), vals := m.vals.set! res v, count := m.count + 1 }
      | some _ => { m with vals := m.vals.set! res v } := rfl
  rw [hinsEq]
  rcases hres2.2 with hnone | hsome
  · rw [hnone]
    refine ⟨?_, le_rfl⟩
    refine
      { vals_size := by simp [hwf.vals_size]
        pow2 := ⟨p, by simp [hsz], hmask⟩
        count_eq := by
          rw [occupiedCount_set_none_to_some m.keys hresLt hnone k, hwf.count_eq]
        has_space := by simpa using hcap
        entry_valid := ?_ }
    intro i hi k' hk'
    have hi0 : i < m.keys.size := by simpa using hi
    by_cases heq : i = res
    · subst heq
      rw [array_getD_set!_self m.keys hresLt (some k) none] at hk'
      cases hk'
      rw [array_getD_set!_self m.vals hresValLt v 0]
      exact hP
    · rw [array_getD_set!_ne m.keys heq (some k) none] at hk'
      rw [array_getD_set!_ne m.vals heq v 0]
      exact hwf.entry_valid i hi0 k' hk'
  · rw [hsome]
    refine ⟨?_, Nat.le_succ _⟩
    refine
      { vals_size := by simp [hwf.vals_size]
        pow2 := ⟨p, hsz, hmask⟩
        count_eq := hwf.count_eq
        has_space := hwf.has_space
        entry_valid := ?_ }
    intro i hi k' hk'
    by_cases heq : i = res
    · subst heq
      rw [hsome] at hk'
      cases hk'
      rw [array_getD_set!_self m.vals hresValLt v 0]
      exact hP
    · rw [array_getD_set!_ne m.vals heq v 0]
      exact hwf.entry_valid i hi k' hk'

theorem FastMap.insertRaw_keys_size {K : Type} [BEq K] [Hashable K]
    (m : FastMap K) (k : K) (v : Int) :
    (m.insertRaw k v).keys.size = m.keys.size := by
  unfold FastMap.insertRaw
  dsimp only
  split <;> simp

theorem FastMapWF.empty_wf {K : Type} (P : K → Int → Prop) {expected : Nat}
    (hexp : expected < 2 ^ 65) :
    FastMapWF P (FastMap.empty (K := K) expected) ∧
    expected < (FastMap.empty (K := K) expected).keys.size := by
  have ht : expected * 2 + 8 ≤ 2 ^ 67 := by omega
  obtain ⟨q, hq1, hq2, hq8⟩ := nextPow2_spec ht
  unfold FastMap.empty
  dsimp only
  rw [hq1]
  have hocc0 : occupiedCount (Array.replicate (2 ^ q) (none : Option K)) = 0 := by
    unfold occupiedCount
    rw [List.countP_eq_zero]
    intro i _
    simp [Array.getD]
  refine ⟨?_, by simp; omega⟩
  exact
    { vals_size := by simp
      pow2 := ⟨q, by simp, rfl⟩
      count_eq := by simpa using hocc0.symm
      has_space := by simp
      entry_valid := fun i _ k hk => by
        simp [Array.getD] at hk }

theorem buildSortedMap_wf {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    {P : K → Int → Prop} {sortedKeys : Array K} {vals : Array Int} {m : FastMap K}
    (hCap : sortedKeys.size < 2 ^ 65)
    (hValid : ∀ i (hi : i < sortedKeys.size), P sortedKeys[i] (vals.getD i 0))
    (hBuild : buildSortedMap sortedKeys vals = some m) :
    FastMapWF P m := by
  unfold buildSortedMap at hBuild
  by_cases hsz : sortedKeys.size ≠ vals.size
  · simp [hsz] at hBuild
  · push Not at hsz
    have hneqF : (sortedKeys.size != vals.size) = false := by simp [hsz]
    rw [hneqF] at hBuild
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBuild
    subst hBuild
    have hempty := FastMapWF.empty_wf (K := K) P hCap
    have hfold : ∀ (n : Nat) (hn : n ≤ sortedKeys.size),
        let acc := (List.range n).foldl (init := FastMap.empty (K := K) sortedKeys.size) fun acc i =>
          acc.insertRaw (sortedKeys.getD i default) (vals.getD i 0)
        FastMapWF P acc ∧ acc.count ≤ n ∧
          acc.keys.size = (FastMap.empty (K := K) sortedKeys.size).keys.size := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨hempty.1, Nat.zero_le _, rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨hwfK, hcntK, hszK⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have hkLt : k < sortedKeys.size := by omega
        have hP : P (sortedKeys.getD k default) (vals.getD k 0) := by
          simpa [Array.getD, hkLt] using hValid k hkLt
        have hcapK :
            ((List.range k).foldl (init := FastMap.empty (K := K) sortedKeys.size) fun acc i =>
              acc.insertRaw (sortedKeys.getD i default) (vals.getD i 0)).count + 1 <
            ((List.range k).foldl (init := FastMap.empty (K := K) sortedKeys.size) fun acc i =>
              acc.insertRaw (sortedKeys.getD i default) (vals.getD i 0)).keys.size := by
          rw [hszK]
          have h2 : sortedKeys.size * 2 + 8 ≤ (FastMap.empty (K := K) sortedKeys.size).keys.size := by
            obtain ⟨q, hq1, hq2, _⟩ := nextPow2_spec (target := sortedKeys.size * 2 + 8) (by omega)
            simp [FastMap.empty, hq1, hq2]
          omega
        obtain ⟨hwf', hcnt'⟩ := hwfK.insertRaw_wf hP hcapK
        exact ⟨hwf', by omega, by rw [FastMap.insertRaw_keys_size, hszK]⟩
    exact (hfold sortedKeys.size le_rfl).1

theorem buildSortedMap_getOpt_sound {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    {P : K → Int → Prop} {sortedKeys : Array K} {vals : Array Int} {m : FastMap K}
    (hCap : sortedKeys.size < 2 ^ 65)
    (hValid : ∀ i (hi : i < sortedKeys.size), P sortedKeys[i] (vals.getD i 0))
    (hBuild : buildSortedMap sortedKeys vals = some m)
    {k : K} {v : Int} (hget : m.getOpt k = some v) : P k v :=
  (buildSortedMap_wf hCap hValid hBuild).getOpt_sound hget

theorem buildSortedMap_index_sound {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    {arr : Array K} {m : FastMap K}
    (hCap : arr.size < 2 ^ 65)
    (hBuild : buildSortedMap arr ((List.range arr.size).toArray.map Int.ofNat) = some m)
    {k : K} {v : Int} (hget : m.getOpt k = some v) :
    ∃ hi : v.toNat < arr.size, arr[v.toNat]'hi = k ∧ v = Int.ofNat v.toNat := by
  have hP := buildSortedMap_getOpt_sound
    (P := fun x idx => ∃ hi : idx.toNat < arr.size, arr[idx.toNat]'hi = x ∧ idx = Int.ofNat idx.toNat)
    hCap
    (fun i hi => by
      have hval : (((List.range arr.size).toArray.map Int.ofNat).getD i 0) = Int.ofNat i := by
        simp [Array.getD, hi]
      rw [hval]
      exact ⟨by simpa using hi, by simp, rfl⟩)
    hBuild hget
  exact hP

/-! ## Section 2: Quantized K2-Hint Cache & Exact Gauge-Shift Soundness -/

/-- Abstract K2 evaluator contract parameterized over any proved-sound face,
boundary, and virtual-pad checkers at fixed-point scale `S = 2^64`.
Instantiated in one line by fast K2 evaluators or classic `autoCheck` oracles. -/
structure K2EvaluatorSpec where
  evalFace : FaceSpec → Int → Bool
  evalBnd : BoundarySpec → Int → Bool
  evalPad : PadSpec → Int → Bool
  face_sound : ∀ sp b, evalFace sp b = true →
    ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
      faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ)
  bnd_sound : ∀ sp b, AtScaleU30 sp → evalBnd sp b = true →
    ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
      boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤ (b : ℝ) / (S : ℝ)
  pad_sound : ∀ sp b, evalPad sp b = true →
    ∀ {u v th thA : ℝ}, PadDomain u v th thA →
      padObj sp u v th thA ≤ (b : ℝ) / (S : ℝ)

/-- Two-tier evaluator combinator (primary fast check with retry fallback),
mirroring the online native kernel's two-budget K2 verification loop. -/
def K2EvaluatorSpec.twoTier (primary fallback : K2EvaluatorSpec) : K2EvaluatorSpec where
  evalFace sp b := primary.evalFace sp b || fallback.evalFace sp b
  evalBnd sp b := primary.evalBnd sp b || fallback.evalBnd sp b
  evalPad sp b := primary.evalPad sp b || fallback.evalPad sp b
  face_sound sp b h := by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact primary.face_sound sp b h1
    · exact fallback.face_sound sp b h2
  bnd_sound sp b hQ h := by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact primary.bnd_sound sp b hQ h1
    · exact fallback.bnd_sound sp b hQ h2
  pad_sound sp b h := by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact primary.pad_sound sp b h1
    · exact fallback.pad_sound sp b h2

/-- Classic `autoCheck` instantiation of `K2EvaluatorSpec`, also producing
`CertifiedK2BoxOracle` witnesses directly. -/
def K2EvaluatorSpec.classicAutoCheck (dFace dBnd dPad : Nat) : K2EvaluatorSpec where
  evalFace sp b := autoCheckFace sp b dFace
  evalBnd sp b := autoCheckBoundary sp b dBnd
  evalPad sp b := autoCheckPad sp b dPad
  face_sound _ _ h := fun hdom => autoCheckFace_sound h hdom
  bnd_sound sp _ hQ h := fun hdom => by
    have hb := autoCheckBoundary_sound h hdom
    have hQs : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0 := hQ
    dsimp only at hb
    rwa [hQs] at hb
  pad_sound _ _ h := fun hdom => autoCheckPad_sound h hdom

@[inline] def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

@[inline] def cmpInt (a b : Int) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

@[inline] def cmpThen (o1 o2 : Ordering) : Ordering :=
  match o1 with | .eq => o2 | _ => o1

/-- Canonical deduplicated K2 face query key (gauge-shifted & corner-sorted). -/
structure K2FaceKey where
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
  deriving DecidableEq, Hashable, Inhabited

def cmpK2FaceKey (a b : K2FaceKey) : Ordering :=
  cmpThen (cmpInt a.den b.den) <|
  cmpThen (cmpInt a.p0 b.p0) <| cmpThen (cmpInt a.l0 b.l0) <| cmpThen (cmpInt a.m0 b.m0) <|
  cmpThen (cmpInt a.p1 b.p1) <| cmpThen (cmpInt a.l1 b.l1) <| cmpThen (cmpInt a.m1 b.m1) <|
  cmpThen (cmpInt a.p2 b.p2) <| cmpThen (cmpInt a.l2 b.l2) (cmpInt a.m2 b.m2)

/-- Canonical deduplicated K2 virtual leaf-pad query key. -/
structure K2PadKey where
  den : Int
  p0 : Int
  p1 : Int
  p2 : Int
  lx0 : Int
  lx1 : Int
  lx2 : Int
  le0 : Int
  le1 : Int
  le2 : Int
  deriving DecidableEq, Hashable, Inhabited

def cmpK2PadKey (a b : K2PadKey) : Ordering :=
  cmpThen (cmpInt a.den b.den) <|
  cmpThen (cmpInt a.p0 b.p0) <| cmpThen (cmpInt a.p1 b.p1) <| cmpThen (cmpInt a.p2 b.p2) <|
  cmpThen (cmpInt a.lx0 b.lx0) <| cmpThen (cmpInt a.lx1 b.lx1) <| cmpThen (cmpInt a.lx2 b.lx2) <|
  cmpThen (cmpInt a.le0 b.le0) <| cmpThen (cmpInt a.le1 b.le1) (cmpInt a.le2 b.le2)

/-- Canonical deduplicated K2 boundary/cut/quad/leaf query key (gauge-shifted). -/
structure K2BndKey where
  uNum : Int
  uDen : Int
  den : Int
  flag : Nat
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
  deriving DecidableEq, Hashable, Inhabited

def cmpK2BndKey (a b : K2BndKey) : Ordering :=
  cmpThen (cmpInt a.uNum b.uNum) <| cmpThen (cmpInt a.uDen b.uDen) <|
  cmpThen (cmpInt a.den b.den) <| cmpThen (cmpNat a.flag b.flag) <|
  cmpThen (cmpInt a.L b.L) <| cmpThen (cmpInt a.pi b.pi) <| cmpThen (cmpInt a.pj b.pj) <|
  cmpThen (cmpInt a.lx b.lx) <| cmpThen (cmpInt a.le b.le) <|
  cmpThen (cmpInt a.p1i b.p1i) <| cmpThen (cmpInt a.p1j b.p1j) <|
  cmpThen (cmpInt a.p2i b.p2i) <| cmpThen (cmpInt a.p2j b.p2j) <|
  cmpThen (cmpInt a.wi b.wi) (cmpInt a.wj b.wj)

/-- Decoded quantized K2 upper-bound hint table (`shift ∈ {0..48}`, exact bound `h * 2^shift`). -/
structure K2HintTable where
  shift : Nat
  faceHints : Array Int
  padHints : Array Int
  bndHints : Array Int
  deriving Inhabited

def decodeK2HintTable (data : Array Int) : Option K2HintTable := do
  let (sh, p0) ← readNat data 0
  if sh > 48 then none else
  let (fH, p1) ← readIntArray data p0
  let (pH, p2) ← readIntArray data p1
  let (bH, p3) ← readIntArray data p2
  if p3 != data.size then none else
  some { shift := sh, faceHints := fH, padHints := pH, bndHints := bH }

/-- Verified K2 upper-bound cache at exact fixed-point scale `S = 2^64`. -/
structure K2VerifiedCache where
  faceMap : FastMap K2FaceKey
  padMap : FastMap K2PadKey
  bndMap : FastMap K2BndKey
  shift : Nat := 0

@[inline] def sort3Key (a b c : Int × Int × Int) :
    (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) :=
  let le (x y : Int × Int × Int) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))
  let (a, b) := if le a b then (a, b) else (b, a)
  let (b, c) := if le b c then (b, c) else (c, b)
  let (a, b) := if le a b then (a, b) else (b, a)
  (a, b, c)

@[inline] def toFaceSpec (k : K2FaceKey) : FaceSpec :=
  let dn := k.den.toNat
  { p0 := mkRat k.p0 dn, p1 := mkRat k.p1 dn, p2 := mkRat k.p2 dn,
    l0 := mkRat k.l0 dn, l1 := mkRat k.l1 dn, l2 := mkRat k.l2 dn,
    m0 := mkRat k.m0 dn, m1 := mkRat k.m1 dn, m2 := mkRat k.m2 dn,
    ordered := false }

@[inline] def toPadParams (k : K2PadKey) : PadParams :=
  let dn := k.den.toNat
  { pP := mkRat k.p0 dn, pA := mkRat k.p1 dn, pD := mkRat k.p2 dn,
    lxAD := mkRat k.lx0 dn, leAD := mkRat k.le0 dn,
    lxD := mkRat k.lx1 dn, leD := mkRat k.le1 dn,
    lxA := mkRat k.lx2 dn, leA := mkRat k.le2 dn }

@[inline] def toPadSpec (k : K2PadKey) (ccw : Bool) : PadSpec :=
  (toPadParams k).toSpec ccw

@[inline] def toBoundarySpec (k : K2BndKey) : BoundarySpec :=
  let dn := k.den.toNat
  let (enf, cm, lm2) :=
    if k.flag == 4 then (false, 4, 16)
    else if k.flag == 3 then (false, 2, 16)
    else if k.flag == 2 then (false, 4, 4)
    else if k.flag == 1 then (false, 2, 4)
    else (true, 0, 4)
  { qNum := k.uDen, qDen := k.uNum,
    L := mkRat k.L dn, pi := mkRat k.pi dn, pj := mkRat k.pj dn,
    lx := mkRat k.lx dn, le := mkRat k.le dn,
    p1i := mkRat k.p1i dn, p1j := mkRat k.p1j dn,
    p2i := mkRat k.p2i dn, p2j := mkRat k.p2j dn,
    wi := mkRat k.wi dn, wj := mkRat k.wj dn,
    enforceLo := enf, cutMult := cm, lMaxSq := mkRat lm2 1 }

/-- Unshifted `FaceSpec` before subtracting `c = min p0 (min p1 p2)` and sorting corners. -/
@[inline] def mkUnshiftedFaceSpec (den p0 l0 m0 p1 l1 m1 p2 l2 m2 : Int) : FaceSpec :=
  let dn := den.toNat
  { p0 := mkRat p0 dn, p1 := mkRat p1 dn, p2 := mkRat p2 dn,
    l0 := mkRat l0 dn, l1 := mkRat l1 dn, l2 := mkRat l2 dn,
    m0 := mkRat m0 dn, m1 := mkRat m1 dn, m2 := mkRat m2 dn,
    ordered := false }

/-- Unshifted `BoundarySpec` before shifting `(L, pi, pj) ↦ (L + c, pi - c, pj - c)`. -/
@[inline] def mkUnshiftedBoundarySpec (uNum uDen den : Int) (flag : Nat)
    (L pi pj lx le p1i p1j p2i p2j wi wj : Int) : BoundarySpec :=
  let dn := den.toNat
  let (enf, cm, lm2) :=
    if flag == 4 then (false, 4, 16)
    else if flag == 3 then (false, 2, 16)
    else if flag == 2 then (false, 4, 4)
    else if flag == 1 then (false, 2, 4)
    else (true, 0, 4)
  { qNum := uDen, qDen := uNum,
    L := mkRat L dn, pi := mkRat pi dn, pj := mkRat pj dn,
    lx := mkRat lx dn, le := mkRat le dn,
    p1i := mkRat p1i dn, p1j := mkRat p1j dn,
    p2i := mkRat p2i dn, p2j := mkRat p2j dn,
    wi := mkRat wi dn, wj := mkRat wj dn,
    enforceLo := enf, cutMult := cm, lMaxSq := mkRat lm2 1 }

/-! ### Exact `FaceSpec` & `BoundarySpec` Gauge-Shift and `S_3`-Permutation Soundness -/

private theorem mkRat_cast_real (n : Int) {d : Int} (hd : 0 < d) :
    ((mkRat n d.toNat : ℚ) : ℝ) = (n : ℝ) / (d : ℝ) := by
  have hdNat : d.toNat ≠ 0 := by omega
  have h1 : (mkRat n d.toNat : ℚ) = (n : ℚ) / (d.toNat : ℚ) := by
    rw [Rat.mkRat_eq_div]
  rw [h1, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hd.le

private theorem faceObj_swap01 (sp : FaceSpec) (ρ t0 t1 t2 : ℝ) :
    faceObj sp ρ t0 t1 t2 =
      faceObj ⟨sp.p1, sp.p0, sp.p2, sp.l1, sp.l0, sp.l2, sp.m1, sp.m0, sp.m2, false⟩ ρ t1 t0 t2 := by
  unfold faceObj faceLinC faceQuadA faceQuadB
  ring

private theorem faceObj_swap12 (sp : FaceSpec) (ρ t0 t1 t2 : ℝ) :
    faceObj sp ρ t0 t1 t2 =
      faceObj ⟨sp.p0, sp.p2, sp.p1, sp.l0, sp.l2, sp.l1, sp.m0, sp.m2, sp.m1, false⟩ ρ t0 t2 t1 := by
  unfold faceObj faceLinC faceQuadA faceQuadB
  ring

private theorem faceDomain_swap01 {ρ t0 t1 t2 : ℝ} (h : FaceDomain false ρ t0 t1 t2) :
    FaceDomain false ρ t1 t0 t2 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h4, h3, h5, by linarith, fun hc => by cases hc⟩

private theorem faceDomain_swap12 {ρ t0 t1 t2 : ℝ} (h : FaceDomain false ρ t0 t1 t2) :
    FaceDomain false ρ t0 t2 t1 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h3, h5, h4, by linarith, fun hc => by cases hc⟩

/-- Exact `S_3`-permutation & constant-angle gauge-shift soundness for `H_f`:
certifying the shifted, corner-sorted `toFaceSpec k` at `raw` yields an exact
`K2FaceCert` for the unshifted `FaceSpec` at `raw + upperPiRat c den`. -/
theorem k2FaceCert_unshifted_of_shifted {den p0 l0 m0 p1 l1 m1 p2 l2 m2 c raw : Int}
    (hden : 0 < den)
    (hcert :
      let (t0, t1, t2) := sort3Key (p0 - c, l0, m0) (p1 - c, l1, m1) (p2 - c, l2, m2)
      let k : K2FaceKey := {
        den, p0 := t0.1, l0 := t0.2.1, m0 := t0.2.2,
        p1 := t1.1, l1 := t1.2.1, m1 := t1.2.2,
        p2 := t2.1, l2 := t2.2.1, m2 := t2.2.2 }
      K2FaceCert (toFaceSpec k) raw) :
    K2FaceCert (mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2)
      (raw + upperPiRat c den) := by
  refine ⟨Or.inl rfl, fun {ρ t0 t1 t2} hdom => ?_⟩
  let spShift : FaceSpec :=
    mkUnshiftedFaceSpec den (p0 - c) l0 m0 (p1 - c) l1 m1 (p2 - c) l2 m2
  have hshiftEq :
      faceObj (mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2) ρ t0 t1 t2 =
      faceObj spShift ρ t0 t1 t2 + ((c : ℝ) / (den : ℝ)) * Real.pi := by
    dsimp only [spShift]
    unfold faceObj faceLinC faceQuadA faceQuadB mkUnshiftedFaceSpec
    dsimp only
    simp only [mkRat_cast_real _ hden, Int.cast_sub]
    have hsum : t0 + t1 + t2 = Real.pi := hdom.2.2.2.2.2.1
    rw [← hsum]
    ring
  -- Track the 3 compare-and-swap steps of `sort3Key` preserving `FaceDomain false` and `faceObj`
  let a0 := (p0 - c, l0, m0)
  let b0 := (p1 - c, l1, m1)
  let c0 := (p2 - c, l2, m2)
  let leKey (x y : Int × Int × Int) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))
  let spOf (x y z : Int × Int × Int) : FaceSpec :=
    mkUnshiftedFaceSpec den x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2
  have hstep01 : ∀ x y z u0 u1 u2, FaceDomain false ρ u0 u1 u2 →
      ∃ v0 v1 v2, FaceDomain false ρ v0 v1 v2 ∧
        let (x', y') := if leKey x y then (x, y) else (y, x)
        faceObj (spOf x y z) ρ u0 u1 u2 = faceObj (spOf x' y' z) ρ v0 v1 v2 := by
    intro x y z u0 u1 u2 hd
    by_cases h : leKey x y = true
    · exact ⟨u0, u1, u2, hd, by simp [h]⟩
    · have hf : leKey x y = false := Bool.eq_false_iff.mpr h
      refine ⟨u1, u0, u2, faceDomain_swap01 hd, ?_⟩
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact faceObj_swap01 (spOf x y z) ρ u0 u1 u2
  have hstep12 : ∀ x y z u0 u1 u2, FaceDomain false ρ u0 u1 u2 →
      ∃ v0 v1 v2, FaceDomain false ρ v0 v1 v2 ∧
        let (y', z') := if leKey y z then (y, z) else (z, y)
        faceObj (spOf x y z) ρ u0 u1 u2 = faceObj (spOf x y' z') ρ v0 v1 v2 := by
    intro x y z u0 u1 u2 hd
    by_cases h : leKey y z = true
    · exact ⟨u0, u1, u2, hd, by simp [h]⟩
    · have hf : leKey y z = false := Bool.eq_false_iff.mpr h
      refine ⟨u0, u2, u1, faceDomain_swap12 hd, ?_⟩
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact faceObj_swap12 (spOf x y z) ρ u0 u1 u2
  obtain ⟨u0, u1, u2, hdu, heq1⟩ := hstep01 a0 b0 c0 t0 t1 t2 hdom
  set p1' := if leKey a0 b0 then (a0, b0) else (b0, a0)
  obtain ⟨v0, v1, v2, hdv, heq2⟩ := hstep12 p1'.1 p1'.2 c0 u0 u1 u2 hdu
  set p2' := if leKey p1'.2 c0 then (p1'.2, c0) else (c0, p1'.2)
  obtain ⟨w0, w1, w2, hdw, heq3⟩ := hstep01 p1'.1 p2'.1 p2'.2 v0 v1 v2 hdv
  set p3' := if leKey p1'.1 p2'.1 then (p1'.1, p2'.1) else (p2'.1, p1'.1)
  have hSortEq : sort3Key a0 b0 c0 = (p3'.1, p3'.2, p2'.2) := rfl
  have hSpecEq : spOf p3'.1 p3'.2 p2'.2 =
      toFaceSpec {
        den, p0 := p3'.1.1, l0 := p3'.1.2.1, m0 := p3'.1.2.2,
        p1 := p3'.2.1, l1 := p3'.2.2.1, m1 := p3'.2.2.2,
        p2 := p2'.2.1, l2 := p2'.2.2.1, m2 := p2'.2.2.2 } := rfl
  have hbound : faceObj (spOf p3'.1 p3'.2 p2'.2) ρ w0 w1 w2 ≤ (raw : ℝ) / (S : ℝ) := by
    rw [hSpecEq]
    dsimp only at hcert
    rw [hSortEq] at hcert
    exact hcert.hsound hdw
  have hpi : ((c : ℝ) / (den : ℝ)) * Real.pi ≤ (upperPiRat c den : ℝ) / (S : ℝ) :=
    upperPiRat_ge (ne_of_gt hden)
  have hfaceEq : faceObj spShift ρ t0 t1 t2 = faceObj (spOf p3'.1 p3'.2 p2'.2) ρ w0 w1 w2 := by
    calc faceObj spShift ρ t0 t1 t2
        = faceObj (spOf a0 b0 c0) ρ t0 t1 t2 := rfl
      _ = faceObj (spOf p1'.1 p1'.2 c0) ρ u0 u1 u2 := heq1
      _ = faceObj (spOf p1'.1 p2'.1 p2'.2) ρ v0 v1 v2 := heq2
      _ = faceObj (spOf p3'.1 p3'.2 p2'.2) ρ w0 w1 w2 := heq3
  rw [hshiftEq, hfaceEq]
  simp only [Int.cast_add, add_div]
  linarith

/-- Exact constant-angle gauge-shift soundness for `BoundaryObj`:
shifting `(L, pi, pj) ↦ (L + c, pi - c, pj - c)` increases `boundaryObj` by
exact `c / den * π` on every point `(si, sj, bi, bj, d, etaI)`, so certifying
the shifted `toBoundarySpec k` at `raw` yields an exact `K2BoundaryCert` for the
unshifted `BoundarySpec` at `raw + upperPiRat (-c) den`. -/
theorem k2BoundaryCert_unshifted_of_shifted
    {uNum uDen den : Int} {flag : Nat}
    {L pi pj lx le p1i p1j p2i p2j wi wj c raw : Int}
    (hden : 0 < den)
    (hcert : K2BoundaryCert
      (toBoundarySpec {
        uNum, uDen, den, flag,
        L := L + c, pi := pi - c, pj := pj - c,
        lx, le, p1i, p1j, p2i, p2j, wi, wj }) raw) :
    K2BoundaryCert
      (mkUnshiftedBoundarySpec uNum uDen den flag L pi pj lx le p1i p1j p2i p2j wi wj)
      (raw + upperPiRat (-c) den) := by
  let spUn := mkUnshiftedBoundarySpec uNum uDen den flag L pi pj lx le p1i p1j p2i p2j wi wj
  let k : K2BndKey := {
    uNum, uDen, den, flag,
    L := L + c, pi := pi - c, pj := pj - c,
    lx, le, p1i, p1j, p2i, p2j, wi, wj }
  have hQ : AtScaleU30 spUn := hcert.hQ
  refine ⟨hQ, fun {si sj d etaI} hdom => ?_⟩
  have hdom' : BoundaryDomain (toBoundarySpec k) si sj d etaI := hdom
  have hshiftEq :
      boundaryObj spUn si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI =
      boundaryObj (toBoundarySpec k) si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI +
        (((-c : Int) : ℝ) / (den : ℝ)) * Real.pi := by
    unfold boundaryObj spUn mkUnshiftedBoundarySpec toBoundarySpec k
    dsimp only
    simp only [mkRat_cast_real _ hden, Int.cast_add, Int.cast_sub, Int.cast_neg]
    ring
  have hbound := hcert.hsound hdom'
  have hpi : (((-c : Int) : ℝ) / (den : ℝ)) * Real.pi ≤ (upperPiRat (-c) den : ℝ) / (S : ℝ) :=
    upperPiRat_ge (ne_of_gt hden)
  rw [hshiftEq]
  simp only [Int.cast_add, add_div]
  linarith

theorem atScaleU30_of_n30_frac {uNum uDen : Int} (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    (sp : BoundarySpec) (hq1 : sp.qNum = uDen) (hq2 : sp.qDen = uNum) :
    AtScaleU30 sp := by
  unfold AtScaleU30
  rw [hq1, hq2, hNum, hDen]
  simpa using Q0_eq_u30_frac.symm

/-- Pure computable quantized-hint verification over canonical sorted K2 keys
parameterized by ANY `K2EvaluatorSpec`, computing `raw = hint * 2^sh` (`sh ≤ 48`)
and verifying every single face, pad (both CCW & CW), and boundary query. -/
def verifyK2HintsArr (eval : K2EvaluatorSpec) (sh : Nat)
    (fKeys : Array K2FaceKey) (pKeys : Array K2PadKey) (bKeys : Array K2BndKey)
    (hints : K2HintTable) : Option K2VerifiedCache :=
  if sh > 48 || sh != hints.shift ||
     fKeys.size != hints.faceHints.size ||
     pKeys.size != hints.padHints.size ||
     bKeys.size != hints.bndHints.size then
    none
  else
    let mult : Int := Int.ofNat (Nat.shiftLeft 1 sh)
    let fVals := Array.ofFn fun i : Fin fKeys.size => hints.faceHints.getD i.val 0 * mult
    let pVals := Array.ofFn fun i : Fin pKeys.size => hints.padHints.getD i.val 0 * mult
    let bVals := Array.ofFn fun i : Fin bKeys.size => hints.bndHints.getD i.val 0 * mult
    let fOk := allIdx fKeys.size fun i =>
      eval.evalFace (toFaceSpec (fKeys.getD i default)) (fVals.getD i 0)
    let pOk := allIdx pKeys.size fun i =>
      let kp := pKeys.getD i default
      let raw := pVals.getD i 0
      eval.evalPad (toPadSpec kp true) raw && eval.evalPad (toPadSpec kp false) raw
    let bOk := allIdx bKeys.size fun i =>
      eval.evalBnd (toBoundarySpec (bKeys.getD i default)) (bVals.getD i 0)
    if !(fOk && pOk && bOk) then none
    else
      match buildSortedMap fKeys fVals, buildSortedMap pKeys pVals, buildSortedMap bKeys bVals with
      | some faceMap, some padMap, some bndMap =>
        some { faceMap, padMap, bndMap, shift := sh }
      | _, _, _ => none

/-- Well-formed verified K2 cache certificate: every stored entry in `faceMap`,
`padMap`, and `bndMap` is certified by `eval` at exact scale `S = 2^64`. -/
structure K2CacheVerified (eval : K2EvaluatorSpec) (cache : K2VerifiedCache) : Prop where
  face_wf : FastMapWF (fun k raw => eval.evalFace (toFaceSpec k) raw = true) cache.faceMap
  pad_wf : FastMapWF (fun k raw =>
    eval.evalPad (toPadSpec k true) raw = true ∧
    eval.evalPad (toPadSpec k false) raw = true) cache.padMap
  bnd_wf : FastMapWF (fun k raw => eval.evalBnd (toBoundarySpec k) raw = true) cache.bndMap

/-- **Quantized K2-Hint Cache Soundness Theorem**:
if `verifyK2HintsArr eval sh fKeys pKeys bKeys hints = some cache` (with table
sizes `< 2^65`), then EVERY entry stored in `cache` (at exact shifted value
`hint * 2^sh` at scale `S = 2^64`) is independently certified by `eval`, with
zero trust in `hints` or `sh`. -/
theorem verifyK2HintsArr_sound (eval : K2EvaluatorSpec) {sh : Nat}
    {fKeys : Array K2FaceKey} {pKeys : Array K2PadKey} {bKeys : Array K2BndKey}
    {hints : K2HintTable} {cache : K2VerifiedCache}
    (hfCap : fKeys.size < 2 ^ 65) (hpCap : pKeys.size < 2 ^ 65) (hbCap : bKeys.size < 2 ^ 65)
    (hver : verifyK2HintsArr eval sh fKeys pKeys bKeys hints = some cache) :
    K2CacheVerified eval cache := by
  unfold verifyK2HintsArr at hver
  by_cases hbad :
      (sh > 48 || sh != hints.shift ||
       fKeys.size != hints.faceHints.size ||
       pKeys.size != hints.padHints.size ||
       bKeys.size != hints.bndHints.size) = true
  · simp [hbad] at hver
  · have hbadF :
        (sh > 48 || sh != hints.shift ||
         fKeys.size != hints.faceHints.size ||
         pKeys.size != hints.padHints.size ||
         bKeys.size != hints.bndHints.size) = false := Bool.eq_false_iff.mpr hbad
    simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hver
    set fVals := Array.ofFn fun i : Fin fKeys.size =>
      hints.faceHints.getD i.val 0 * Int.ofNat (Nat.shiftLeft 1 sh)
    set pVals := Array.ofFn fun i : Fin pKeys.size =>
      hints.padHints.getD i.val 0 * Int.ofNat (Nat.shiftLeft 1 sh)
    set bVals := Array.ofFn fun i : Fin bKeys.size =>
      hints.bndHints.getD i.val 0 * Int.ofNat (Nat.shiftLeft 1 sh)
    set fOk := allIdx fKeys.size fun i =>
      eval.evalFace (toFaceSpec (fKeys.getD i default)) (fVals.getD i 0)
    set pOk := allIdx pKeys.size fun i =>
      let kp := pKeys.getD i default
      let raw := pVals.getD i 0
      eval.evalPad (toPadSpec kp true) raw && eval.evalPad (toPadSpec kp false) raw
    set bOk := allIdx bKeys.size fun i =>
      eval.evalBnd (toBoundarySpec (bKeys.getD i default)) (bVals.getD i 0)
    by_cases hfail : (!(fOk && pOk && bOk)) = true
    · simp [hfail] at hver
    · have hfailF : (!(fOk && pOk && bOk)) = false := Bool.eq_false_iff.mpr hfail
      simp only [hfailF, Bool.false_eq_true, ↓reduceIte] at hver
      have hAllOk : (fOk && pOk && bOk) = true := by
        cases h : (fOk && pOk && bOk) <;> simp [h] at hfailF ⊢
      simp only [Bool.and_eq_true] at hAllOk
      rcases hAllOk with ⟨⟨hfOk, hpOk⟩, hbOk⟩
      cases hmF : buildSortedMap fKeys fVals with
      | none => simp [hmF] at hver
      | some faceMap =>
        cases hmP : buildSortedMap pKeys pVals with
        | none => simp [hmF, hmP] at hver
        | some padMap =>
          cases hmB : buildSortedMap bKeys bVals with
          | none => simp [hmF, hmP, hmB] at hver
          | some bndMap =>
            simp only [hmF, hmP, hmB, Option.some.injEq] at hver
            subst hver
            refine ⟨?_, ?_, ?_⟩
            · refine buildSortedMap_wf hfCap (fun i hi => ?_) hmF
              have h1 := (allIdx_iff _ _).mp hfOk i hi
              simpa [Array.getD, hi] using h1
            · refine buildSortedMap_wf hpCap (fun i hi => ?_) hmP
              have h1 := (allIdx_iff _ _).mp hpOk i hi
              simp only [Bool.and_eq_true] at h1
              simpa [Array.getD, hi] using h1
            · refine buildSortedMap_wf hbCap (fun i hi => ?_) hmB
              have h1 := (allIdx_iff _ _).mp hbOk i hi
              simpa [Array.getD, hi] using h1

theorem K2CacheVerified.face_cert {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hc : K2CacheVerified eval cache) {k : K2FaceKey} {raw : Int}
    (hget : cache.faceMap.getOpt k = some raw) :
    K2FaceCert (toFaceSpec k) raw :=
  K2FaceCert.ofFastEval (fun sp b h => eval.face_sound sp b h) (Or.inl rfl)
    (hc.face_wf.getOpt_sound hget)

theorem K2CacheVerified.pad_cert {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hc : K2CacheVerified eval cache) {k : K2PadKey} {raw : Int}
    (hget : cache.padMap.getOpt k = some raw) :
    K2PadCert (toPadParams k) raw :=
  let hp := hc.pad_wf.getOpt_sound hget
  K2PadCert.ofFastEval (fun sp b h => eval.pad_sound sp b h) hp.1 hp.2

theorem K2CacheVerified.bnd_cert {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hc : K2CacheVerified eval cache) {k : K2BndKey} {raw : Int}
    (hQ : AtScaleU30 (toBoundarySpec k))
    (hget : cache.bndMap.getOpt k = some raw) :
    K2BoundaryCert (toBoundarySpec k) raw :=
  K2BoundaryCert.ofFastEval (fun sp b hq h => eval.bnd_sound sp b hq h) hQ
    (hc.bnd_wf.getOpt_sound hget)

/-- Build `CertifiedK2BoxOracle` directly when `eval` is `K2EvaluatorSpec.classicAutoCheck`
and every slice entry is backed by `K2CacheVerified` (unshifted gauge bounds require
a direct check or `CertifiedK2Oracle`, whereas shifted canonical keys give `BoxOracle`
directly!). -/
def certifiedK2BoxOracle_of_canonical_cache {dFace dBnd dPad : Nat}
    {cache : K2VerifiedCache}
    (hc : K2CacheVerified (K2EvaluatorSpec.classicAutoCheck dFace dBnd dPad) cache)
    (fKeys : Array K2FaceKey) (fBounds : Array Int)
    (hf : ∀ i, i < fBounds.size →
      cache.faceMap.getOpt (fKeys.getD i default) = some (fBounds.getD i 0))
    (bKeys : Array K2BndKey) (bBounds : Array Int)
    (hbQ : ∀ i, i < bBounds.size → AtScaleU30 (toBoundarySpec (bKeys.getD i default)))
    (hb : ∀ i, i < bBounds.size →
      cache.bndMap.getOpt (bKeys.getD i default) = some (bBounds.getD i 0))
    (pKeys : Array K2PadKey) (pBounds : Array Int)
    (hp : ∀ i, i < pBounds.size →
      cache.padMap.getOpt (pKeys.getD i default) = some (pBounds.getD i 0)) :
    CertifiedK2BoxOracle fBounds bBounds pBounds where
  faceSpec i := toFaceSpec (fKeys.getD i default)
  faceCert i hi := ⟨Or.inl rfl, Or.inr ⟨dFace, hc.face_wf.getOpt_sound (hf i hi)⟩⟩
  bndSpec i := toBoundarySpec (bKeys.getD i default)
  bndCert i hi := ⟨hbQ i hi, Or.inr ⟨dBnd, hc.bnd_wf.getOpt_sound (hb i hi)⟩⟩
  padParams i := toPadParams (pKeys.getD i default)
  padCert i hi :=
    let h := hc.pad_wf.getOpt_sound (hp i hi)
    ⟨Or.inr ⟨dPad, h.1, h.2⟩⟩

/-! ## Section 3: Decoders, `Pi`/`Psi`/`fc6` Materialization & Online Automaton Tables -/

/-- Decoded quantized K4 potential slice (`Pi` layers 0 & 2, `Psi` off-diagonal `M`). -/
structure K4PotSlice where
  sid : Nat
  nPB : Nat
  nQ : Nat
  nT : Nat
  nBlk : Nat
  gBits : Nat
  sent : Int
  pi02 : Array Int
  psiMnd : Array Int
  deriving Inhabited

def decodeK4PotAux (a : Array Int) : Nat → Nat → Array K4PotSlice → Option (Array K4PotSlice)
  | 0, p, out => if p == a.size then some out else none
  | rem + 1, p, out =>
    if p + 7 > a.size then none
    else
      match readNat a p, readNat a (p + 1), readNat a (p + 2),
            readNat a (p + 3), readNat a (p + 4), readNat a (p + 5),
            readInt a (p + 6) with
      | some (sid, _), some (nPB, _), some (nQ, _), some (nT, _),
        some (nBlk, _), some (gBits, _), some (sent, pData) =>
        let piLen := nPB * 2 * nQ
        let mLen := if nT > 1 then nBlk * nT * (nT - 1) else 0
        if pData + piLen + mLen > a.size then none
        else
          let pi02 := a.extract pData (pData + piLen)
          let psiMnd := a.extract (pData + piLen) (pData + piLen + mLen)
          decodeK4PotAux a rem (pData + piLen + mLen)
            (out.push ⟨sid, nPB, nQ, nT, nBlk, gBits, sent, pi02, psiMnd⟩)
      | _, _, _, _, _, _, _ => none

def decodeK4Pot (a : Array Int) : Option (Array K4PotSlice) :=
  match readNat a 0 with
  | none => none
  | some (ns, p) => decodeK4PotAux a ns p (Array.emptyWithCapacity ns)

@[inline] def gScaleOfBits (gBits : Nat) : Int :=
  Int.ofNat (Nat.shiftLeft 1 gBits)

def scalePi02Aux (pi02 : Array Int) (gScale : Int) (nPB nQ pb q : Nat)
    (pi0 pi2 : Array Int) : Array Int × Array Int :=
  if pb < nPB then
    if q < nQ then
      let off := pb * 2 * nQ
      let v0 := pi02.getD (off + q) 0 * gScale
      let v2 := pi02.getD (off + nQ + q) 0 * gScale
      let dst := pb * nQ + q
      scalePi02Aux pi02 gScale nPB nQ pb (q + 1) (pi0.set! dst v0) (pi2.set! dst v2)
    else
      scalePi02Aux pi02 gScale nPB nQ (pb + 1) 0 pi0 pi2
  else (pi0, pi2)
termination_by (nPB - pb, nQ - q)

def expandK4Pi02 (s : K4PotSlice) : Option (Array Int × Array Int) :=
  let nPQ := s.nPB * s.nQ
  if s.pi02.size != nPQ * 2 then none
  else
    let gScale := gScaleOfBits s.gBits
    some (scalePi02Aux s.pi02 gScale s.nPB s.nQ 0 0
      (Array.replicate nPQ 0) (Array.replicate nPQ 0))

theorem scalePi02Aux_size (pi02 : Array Int) (gScale : Int) (nPB nQ pb q : Nat)
    (pi0 pi2 : Array Int) :
    (scalePi02Aux pi02 gScale nPB nQ pb q pi0 pi2).1.size = pi0.size ∧
    (scalePi02Aux pi02 gScale nPB nQ pb q pi0 pi2).2.size = pi2.size := by
  unfold scalePi02Aux
  by_cases hpb : pb < nPB
  · simp only [hpb, ↓reduceIte]
    by_cases hq : q < nQ
    · simp only [hq, ↓reduceIte]
      have hrec := scalePi02Aux_size pi02 gScale nPB nQ pb (q + 1)
        (pi0.set! (pb * nQ + q) (pi02.getD (pb * 2 * nQ + q) 0 * gScale))
        (pi2.set! (pb * nQ + q) (pi02.getD (pb * 2 * nQ + nQ + q) 0 * gScale))
      simpa using hrec
    · simp only [hq, ↓reduceIte]
      exact scalePi02Aux_size pi02 gScale nPB nQ (pb + 1) 0 pi0 pi2
  · simp [hpb]
termination_by (nPB - pb, nQ - q)

theorem expandK4Pi02_size {s : K4PotSlice} {pi0 pi2 : Array Int}
    (hexp : expandK4Pi02 s = some (pi0, pi2)) :
    pi0.size = s.nPB * s.nQ ∧ pi2.size = s.nPB * s.nQ := by
  unfold expandK4Pi02 at hexp
  by_cases hne : (s.pi02.size != s.nPB * s.nQ * 2) = true
  · simp [hne] at hexp
  · have hneF : (s.pi02.size != s.nPB * s.nQ * 2) = false := Bool.eq_false_iff.mpr hne
    simp only [hneF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexp
    have hsz := scalePi02Aux_size s.pi02 (gScaleOfBits s.gBits) s.nPB s.nQ 0 0
      (Array.replicate (s.nPB * s.nQ) 0) (Array.replicate (s.nPB * s.nQ) 0)
    rw [hexp] at hsz
    simpa using hsz

/-- Pack `(pi0, pi1, pi2)` into flat `piPotentials[(pb * 3 + layer) * nQ + q]` layout. -/
def packPiLayersFlat (nPB nQ : Nat) (pi0 pi1 pi2 : Array Int) : Array Int :=
  Array.ofFn fun idx : Fin (nPB * 3 * nQ) =>
    if nQ == 0 then 0
    else
      let q := idx.val % nQ
      let blk := idx.val / nQ
      let lay := blk % 3
      let pb := blk / 3
      if lay == 0 then pi0.getD (pb * nQ + q) 0
      else if lay == 1 then pi1.getD (pb * nQ + q) 0
      else pi2.getD (pb * nQ + q) 0

theorem packPiLayersFlat_size (nPB nQ : Nat) (pi0 pi1 pi2 : Array Int) :
    (packPiLayersFlat nPB nQ pi0 pi1 pi2).size = nPB * 3 * nQ := by
  simp [packPiLayersFlat]

theorem packPiLayersFlat_getD {nPB nQ pb lay q : Nat}
    (hpb : pb < nPB) (hlay : lay < 3) (hq : q < nQ)
    (pi0 pi1 pi2 : Array Int) :
    let idx := (pb * 3 + lay) * nQ + q
    idx < (packPiLayersFlat nPB nQ pi0 pi1 pi2).size ∧
    (packPiLayersFlat nPB nQ pi0 pi1 pi2).getD idx 0 =
      if lay = 0 then pi0.getD (pb * nQ + q) 0
      else if lay = 1 then pi1.getD (pb * nQ + q) 0
      else pi2.getD (pb * nQ + q) 0 := by
  have hnQ : 0 < nQ := by omega
  have hlt : (pb * 3 + lay) * nQ + q < nPB * 3 * nQ := by
    have h1 : pb * 3 + lay + 1 ≤ nPB * 3 := by omega
    have h2 : (pb * 3 + lay + 1) * nQ ≤ nPB * 3 * nQ := Nat.mul_le_mul_right nQ h1
    nlinarith
  refine ⟨by rw [packPiLayersFlat_size]; exact hlt, ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [packPiLayersFlat_size]; exact hlt),
    Option.getD_some]
  unfold packPiLayersFlat
  rw [Array.getElem_ofFn]
  have hne0 : (nQ == 0) = false := by simp [Nat.ne_of_gt hnQ]
  have hmodQ : ((pb * 3 + lay) * nQ + q) % nQ = q := by
    rw [Nat.mul_add_mod_of_lt hq]
  have hdivQ : ((pb * 3 + lay) * nQ + q) / nQ = pb * 3 + lay := by
    rw [Nat.mul_comm (pb * 3 + lay) nQ, Nat.mul_add_div hnQ, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hmod3 : (pb * 3 + lay) % 3 = lay := by
    rw [Nat.mul_add_mod_of_lt hlay]
  have hdiv3 : (pb * 3 + lay) / 3 = pb := by
    rw [Nat.mul_comm pb 3, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlay, Nat.add_zero]
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, hmodQ, hdivQ, hmod3, hdiv3]
  by_cases h0 : lay = 0
  · simp [h0]
  · by_cases h1 : lay = 1
    · simp [h1]
    · simp [h0, h1]

/-! ### Zero-FW `Psi` Block Reconstruction & Native-to-`FlowDuality` Check Parity -/

def unpackPsiMRowAux (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i j off : Nat) (row : Array Int) : Array Int × Nat :=
  if j < nT then
    if i == j then
      unpackPsiMRowAux nT negInf sent gScale mnd i (j + 1) off (row.push 0)
    else
      let raw := mnd.getD off sent
      let v := if raw == sent then negInf else raw * gScale
      unpackPsiMRowAux nT negInf sent gScale mnd i (j + 1) (off + 1) (row.push v)
  else (row, off)
termination_by nT - j

def unpackPsiMAux (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i off : Nat) (mat : Array (Array Int)) : Array (Array Int) :=
  if i < nT then
    let (row, off') := unpackPsiMRowAux nT negInf sent gScale mnd i 0 off (Array.emptyWithCapacity nT)
    unpackPsiMAux nT negInf sent gScale mnd (i + 1) off' (mat.push row)
  else mat
termination_by nT - i

def buildPsiFMInnerAux (nT : Nat) (halfNeg : Int) (rowM : Array Int)
    (w : Int) (v : Nat) (rowFM : Array Int) : Array Int :=
  if v < nT then
    let muv := rowM.getD v (halfNeg * 2)
    let rowFM' :=
      if halfNeg < muv then
        let nv := w + muv
        let cur := rowFM.getD v (halfNeg * 2)
        if cur ≤ halfNeg || cur < nv then rowFM.set! v nv else rowFM
      else rowFM
    buildPsiFMInnerAux nT halfNeg rowM w (v + 1) rowFM'
  else rowFM
termination_by nT - v

def buildPsiFMAux (nT : Nat) (halfNeg : Int) (matM : Array (Array Int))
    (firstEdges : Array (Nat × Nat × Int)) (i : Nat) (matFM : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if h : i < firstEdges.size then
    let (a, u, w) := firstEdges[i]
    if nT ≤ a || nT ≤ u then none
    else
      let rowM := matM.getD u #[]
      let rowFM := matFM.getD a #[]
      let rowFM' := buildPsiFMInnerAux nT halfNeg rowM w 0 rowFM
      buildPsiFMAux nT halfNeg matM firstEdges (i + 1) (matFM.set! a rowFM')
  else some matFM
termination_by firstEdges.size - i

def buildPsiDInnerAux (nT : Nat) (halfNeg : Int) (v b : Nat) (w : Int)
    (a : Nat) (matFM matD : Array (Array Int)) : Array (Array Int) :=
  if a < nT then
    let fav := matGet matFM a v (halfNeg * 2)
    let matD' :=
      if halfNeg < fav then
        let nv := fav + w
        let rowD := matD.getD a #[]
        let cur := rowD.getD b (halfNeg * 2)
        if cur ≤ halfNeg || cur < nv then matD.set! a (rowD.set! b nv) else matD
      else matD
    buildPsiDInnerAux nT halfNeg v b w (a + 1) matFM matD'
  else matD
termination_by nT - a

def buildPsiDAux (nT : Nat) (halfNeg : Int) (matFM : Array (Array Int))
    (lastEdges : Array (Nat × Nat × Int)) (i : Nat) (matD : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if h : i < lastEdges.size then
    let (v, b, w) := lastEdges[i]
    if nT ≤ v || nT ≤ b then none
    else
      let matD' := buildPsiDInnerAux nT halfNeg v b w 0 matFM matD
      buildPsiDAux nT halfNeg matFM lastEdges (i + 1) matD'
  else some matD
termination_by lastEdges.size - i

def reconstructK4PsiBlock (nT : Nat) (halfNeg sent gScale : Int)
    (mnd : Array Int) (mndOff : Nat)
    (firstEdges midEdges lastEdges : Array (Nat × Nat × Int)) : Option K4PsiBlock :=
  let mLen := if nT > 1 then nT * (nT - 1) else 0
  if halfNeg ≥ 0 || mndOff + mLen > mnd.size then none
  else
    let negInf := halfNeg * 2
    let matM := unpackPsiMAux nT negInf sent gScale mnd 0 mndOff (Array.emptyWithCapacity nT)
    let emptyMat := Array.replicate nT (Array.replicate nT negInf)
    match buildPsiFMAux nT halfNeg matM firstEdges 0 emptyMat with
    | none => none
    | some matFM =>
      match buildPsiDAux nT halfNeg matFM lastEdges 0 emptyMat with
      | none => none
      | some matD =>
        some { nT, halfNeg, firstEdges, midEdges, lastEdges, matM, matFM, matD }

/-- Zero-allocation native mirror of `FlowDuality.checkK4PsiBlock`. -/
def checkK4PsiBlockFast (blk : K4PsiBlock) : Bool :=
  blk.halfNeg < 0 &&
  (blk.matM.size == blk.nT && allArray blk.matM (fun r => r.size == blk.nT)) &&
  (blk.matFM.size == blk.nT && allArray blk.matFM (fun r => r.size == blk.nT)) &&
  (blk.matD.size == blk.nT && allArray blk.matD (fun r => r.size == blk.nT)) &&
  allIdx blk.nT (fun i => matGet blk.matM i i blk.halfNeg == 0) &&
  allArray blk.midEdges (fun (u, v, w) =>
    u < blk.nT && v < blk.nT &&
    allIdx blk.nT fun i =>
      let miu := matGet blk.matM i u blk.halfNeg
      if blk.halfNeg < miu then
        let miv := matGet blk.matM i v blk.halfNeg
        blk.halfNeg < miv && miu + w ≤ miv
      else true) &&
  allArray blk.firstEdges (fun (a, u, w) =>
    a < blk.nT && u < blk.nT &&
    allIdx blk.nT fun v =>
      let muv := matGet blk.matM u v blk.halfNeg
      if blk.halfNeg < muv then
        let fav := matGet blk.matFM a v blk.halfNeg
        blk.halfNeg < fav && w + muv ≤ fav
      else true) &&
  allArray blk.lastEdges (fun (v, b, w) =>
    v < blk.nT && b < blk.nT &&
    allIdx blk.nT fun a =>
      let fav := matGet blk.matFM a v blk.halfNeg
      if blk.halfNeg < fav then
        let dab := matGet blk.matD a b blk.halfNeg
        blk.halfNeg < dab && fav + w ≤ dab
      else true)

theorem checkK4PsiBlockFast_eq (blk : K4PsiBlock) :
    checkK4PsiBlockFast blk = checkK4PsiBlock blk := by
  unfold checkK4PsiBlockFast checkK4PsiBlock isSquareMat
  simp only [allIdx_eq_range_all, allArray_eq_toList_all]

/-! ### Factored-`C6` Online Forward DAG DP & Complete Bellman-Layer Materialization -/

@[inline] def fc6Idx (C1 C2 bp bc c1 c2 : Nat) : Nat :=
  ((bp * 2 + bc) * C1 + c1) * C2 + c2

theorem fc6Idx_eq_fc6StateIdx (e1Max e2Flag : Nat) (bp bc : Bool) (c1 c2 : Nat) :
    fc6Idx (e1Max + 1) (e2Flag + 1) (if bp then 1 else 0) (if bc then 1 else 0) c1 c2 =
      fc6StateIdx e1Max e2Flag bp bc c1 c2 := rfl

theorem fc6Idx_lt {C1 C2 bp bc c1 c2 : Nat}
    (hbp : bp < 2) (hbc : bc < 2) (hc1 : c1 < C1) (hc2 : c2 < C2) :
    fc6Idx C1 C2 bp bc c1 c2 < 4 * C1 * C2 := by
  unfold fc6Idx
  have h1 : bp * 2 + bc < 4 := by omega
  have h2 : (bp * 2 + bc) * C1 + c1 < 4 * C1 := by
    have : (bp * 2 + bc + 1) * C1 ≤ 4 * C1 := Nat.mul_le_mul_right C1 (by omega)
    nlinarith
  have h3 : ((bp * 2 + bc) * C1 + c1 + 1) * C2 ≤ 4 * C1 * C2 :=
    Nat.mul_le_mul_right C2 (by omega)
  nlinarith

@[inline] def fc6GetW (edgeW : Array (Array (Array (Array Int))))
    (i kd bp bn : Nat) (negInf : Int) : Int :=
  (((edgeW.getD i #[]).getD kd #[]).getD bp #[]).getD bn negInf

@[inline] def fc6RelaxMax (arr : Array Int) (idx : Nat) (halfNeg nv : Int) : Array Int :=
  let cur := arr.getD idx (halfNeg * 2)
  if cur ≤ halfNeg || cur < nv then arr.set! idx nv else arr

theorem fc6RelaxMax_size (arr : Array Int) (idx : Nat) (halfNeg nv : Int) :
    (fc6RelaxMax arr idx halfNeg nv).size = arr.size := by
  unfold fc6RelaxMax
  dsimp only
  split_ifs <;> simp

/-- Lower-bound invariant preserved by `fc6RelaxMax` whenever `nv ≥ floorVal > halfNeg`:
entries only increase above `halfNeg`, never drop below `floorVal`, and `idx` reaches `≥ nv`. -/
theorem fc6RelaxMax_spec (arr : Array Int) {idx : Nat} {halfNeg floorVal nv : Int}
    (hidx : idx < arr.size) (hfl : halfNeg < floorVal) (hnv : floorVal ≤ nv)
    (hinv : ∀ s < arr.size, arr.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ arr.getD s (halfNeg * 2)) :
    let arr' := fc6RelaxMax arr idx halfNeg nv
    (∀ s < arr.size, arr'.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ arr'.getD s (halfNeg * 2)) ∧
    (∀ s < arr.size, halfNeg < arr.getD s (halfNeg * 2) →
      halfNeg < arr'.getD s (halfNeg * 2) ∧ arr.getD s (halfNeg * 2) ≤ arr'.getD s (halfNeg * 2)) ∧
    halfNeg < arr'.getD idx (halfNeg * 2) ∧
    nv ≤ arr'.getD idx (halfNeg * 2) := by
  dsimp only [fc6RelaxMax]
  set cur := arr.getD idx (halfNeg * 2)
  by_cases hcond : (cur ≤ halfNeg || cur < nv) = true
  · simp only [hcond, ↓reduceIte]
    refine ⟨fun s hs => ?_, fun s hs hpos => ?_, ?_, ?_⟩
    · by_cases heq : s = idx
      · subst heq
        rw [array_getD_set!_self arr hidx nv (halfNeg * 2)]
        exact Or.inr hnv
      · rw [array_getD_set!_ne arr heq nv (halfNeg * 2)]
        exact hinv s hs
    · by_cases heq : s = idx
      · subst heq
        rw [array_getD_set!_self arr hidx nv (halfNeg * 2)]
        have hcurLt : cur < nv := by
          rcases Bool.or_eq_true_iff.mp hcond with hle | hlt
          · exfalso; have := of_decide_eq_true hle; omega
          · exact of_decide_eq_true hlt
        exact ⟨by omega, by omega⟩
      · rw [array_getD_set!_ne arr heq nv (halfNeg * 2)]
        exact ⟨hpos, le_rfl⟩
    · rw [array_getD_set!_self arr hidx nv (halfNeg * 2)]; omega
    · rw [array_getD_set!_self arr hidx nv (halfNeg * 2)]
  · have hcondF : (cur ≤ halfNeg || cur < nv) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    have hnotLe : ¬(cur ≤ halfNeg) := by
      intro h; have : (cur ≤ halfNeg || cur < nv) = true := by simp [h]
      rw [hcondF] at this; cases this
    have hnotLt : ¬(cur < nv) := by
      intro h; have : (cur ≤ halfNeg || cur < nv) = true := by simp [h]
      rw [hcondF] at this; cases this
    exact ⟨hinv, fun _ _ hp => ⟨hp, le_rfl⟩, by omega, by omega⟩

/-- Safe per-edge lower bound `wMin` ensuring `g * wMin > halfNeg` so multi-step
Bellman DP additions never underflow `halfNeg`. -/
@[inline] def fc6StepFloor (g : Nat) (halfNeg : Int) : Int :=
  halfNeg / ((g : Int) + 1) + 1

theorem fc6StepFloor_mul_gt {g : Nat} {halfNeg : Int}
    (hg : 1 ≤ g) (hneg : halfNeg ≤ -((g : Int) + 1)) :
    fc6StepFloor g halfNeg ≤ 0 ∧
    halfNeg < (g : Int) * fc6StepFloor g halfNeg := by
  unfold fc6StepFloor
  set d : Int := (g : Int) + 1
  have hd_pos : 0 < d := by omega
  have hmod : halfNeg % d < d := Int.emod_lt_of_pos halfNeg hd_pos
  have hnn : 0 ≤ halfNeg % d := Int.emod_nonneg halfNeg (ne_of_gt hd_pos)
  have hdivMod : halfNeg % d + d * (halfNeg / d) = halfNeg := Int.emod_add_mul_ediv halfNeg d
  have hq_le : halfNeg / d ≤ -1 := by
    by_contra h
    push Not at h
    have hge0 : 0 ≤ halfNeg / d := by omega
    nlinarith
  have hfl_nonpos : halfNeg / d + 1 ≤ 0 := by omega
  refine ⟨hfl_nonpos, ?_⟩
  have h1 : halfNeg < d * (halfNeg / d + 1) := by nlinarith
  have h2 : d * (halfNeg / d + 1) ≤ (g : Int) * (halfNeg / d + 1) := by nlinarith
  linarith

/-- Check that every active entry of `edgeW` lies above `fc6StepFloor g halfNeg`. -/
def fc6EdgeWNoUnderflow (g : Nat) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) : Bool :=
  let wMin := fc6StepFloor g halfNeg
  halfNeg ≤ -((g : Int) + 1) &&
  allIdx g fun i =>
    allIdx 3 fun kd =>
      allIdx 2 fun bp =>
        allIdx 2 fun bn =>
          let w := fc6GetW edgeW i kd bp bn (halfNeg * 2)
          w ≤ halfNeg || wMin ≤ w

/-- Skip predicate for `(kd, c1, c2)` in factored-`C6` init and step transitions. -/
@[inline] def fc6SkipKd (e1Max e2Flag bPrev bc c1 c2 kd : Nat) (singleMode : Bool) : Bool :=
  let bkd := if 0 < kd then 1 else 0
  let nc1 := c1 + (if kd == 1 then 1 else 0)
  let nc2 := c2 + (if kd == 2 then 1 else 0)
  bkd != bc || e1Max < nc1 || e2Flag < nc2 ||
  (singleMode && bPrev == 1 && 1 ≤ nc1 + nc2)

/-- Skip predicate for next cut-bit `bn` at init step `0`. -/
@[inline] def fc6SkipInitBn (g bPrev b0 kd0 bn : Nat) (singleMode : Bool) : Bool :=
  let dc1 := if kd0 == 1 then 1 else 0
  let dc2 := if kd0 == 2 then 1 else 0
  (singleMode && ((b0 == 1 && bn == 1) || (bPrev == 1 && bn == 1))) ||
  (g == 1 && singleMode && bn == 1 && 1 ≤ dc1 + dc2)

/-- Skip predicate for next cut-bit `bn` at step `stepIdx ≥ 1`. -/
@[inline] def fc6SkipStepBn (bPrev bc c1 c2 kd bn : Nat) (singleMode isLast : Bool) : Bool :=
  let nc1 := c1 + (if kd == 1 then 1 else 0)
  let nc2 := c2 + (if kd == 2 then 1 else 0)
  (singleMode && bc == 1 && bn == 1) ||
  (isLast && singleMode && bn == 1 && (bPrev == 1 || 1 ≤ nc1 + nc2))

/-- Exact legal `(kd0, bn)` init transitions at step `t = 0`. -/
def fc6InitEdges (g e1Max e2Flag C1 C2 bPrev b0 : Nat)
    (singleMode : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int)))) :
    List (Nat × Int) :=
  (List.range 3).flatMap fun kd0 =>
    let dc1 := if kd0 == 1 then 1 else 0
    let dc2 := if kd0 == 2 then 1 else 0
    if fc6SkipKd e1Max e2Flag bPrev b0 0 0 kd0 singleMode then []
    else
      (List.range 2).filterMap fun bn =>
        if fc6SkipInitBn g bPrev b0 kd0 bn singleMode then none
        else
          let w0 := fc6GetW edgeW 0 kd0 bPrev bn (halfNeg * 2)
          if halfNeg < w0 then some (fc6Idx C1 C2 b0 bn dc1 dc2, w0) else none

/-- Exact legal `(u, v, wi)` transitions at step `stepIdx ∈ [1, g)`. -/
def fc6StepEdges (e1Max e2Flag C1 C2 bPrev stepIdx : Nat)
    (singleMode isLast : Bool) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) : List (Nat × Nat × Int) :=
  (List.range 2).flatMap fun bp =>
    (List.range 2).flatMap fun bc =>
      (List.range C1).flatMap fun c1 =>
        (List.range C2).flatMap fun c2 =>
          let u := fc6Idx C1 C2 bp bc c1 c2
          (List.range 3).flatMap fun kd =>
            let nc1 := c1 + (if kd == 1 then 1 else 0)
            let nc2 := c2 + (if kd == 2 then 1 else 0)
            if fc6SkipKd e1Max e2Flag bPrev bc c1 c2 kd singleMode then []
            else
              (List.range 2).filterMap fun bn =>
                if fc6SkipStepBn bPrev bc c1 c2 kd bn singleMode isLast then none
                else
                  let wi := fc6GetW edgeW stepIdx kd bp bn (halfNeg * 2)
                  if halfNeg < wi then some (u, fc6Idx C1 C2 bc bn nc1 nc2, wi) else none

/-- Target state mask at the final layer for right cut-pair `(bgm1, bNext)`. -/
def fc6IsTargetState (C1 C2 bPrev bgm1 bNext : Nat) (singleMode : Bool) (s : Nat) : Bool :=
  if singleMode && bgm1 == 1 && bNext == 1 then false
  else
    let c2 := s % C2
    let r1 := s / C2
    let c1 := r1 % C1
    let r2 := r1 / C1
    let bc := r2 % 2
    let bp := r2 / 2
    bp == bgm1 && bc == bNext && c1 < C1 && c2 < C2 &&
    !(singleMode && bPrev == 1 && 1 ≤ c1 + c2) &&
    !(singleMode && bNext == 1 && (bPrev == 1 || 1 ≤ c1 + c2))

/-- Run one step of the forward Bellman relaxation over a list of `(u, v, w)` edges. -/
def fc6RelaxInitList (halfNeg : Int) (edges : List (Nat × Int)) (init : Array Int) : Array Int :=
  edges.foldl (init := init) fun cur (s, w0) => fc6RelaxMax cur s halfNeg w0

def fc6RelaxStepList (halfNeg : Int) (prev : Array Int) (edges : List (Nat × Nat × Int))
    (init : Array Int) : Array Int :=
  edges.foldl (init := init) fun nxt (u, v, wi) =>
    let pv := prev.getD u (halfNeg * 2)
    if halfNeg < pv then fc6RelaxMax nxt v halfNeg (pv + wi) else nxt

/-- Build ALL `g` Bellman DP layer tables for `(bPrev, b0)`. -/
def fc6BuildLayersAux (g e1Max e2Flag C1 C2 dpSz bPrev : Nat)
    (singleMode : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (i : Nat) (cur : Array Int) (acc : Array (Array Int)) : Array (Array Int) :=
  if i < g then
    let isLast := i == g - 1
    let edges := fc6StepEdges e1Max e2Flag C1 C2 bPrev i singleMode isLast halfNeg edgeW
    let nxt := fc6RelaxStepList halfNeg cur edges (Array.replicate dpSz (halfNeg * 2))
    fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW (i + 1) nxt (acc.push nxt)
  else acc
termination_by g - i

def fc6ExtractMax (C1 C2 bPrev bgm1 bNext : Nat) (singleMode : Bool)
    (halfNeg : Int) (cur : Array Int) : Int :=
  if singleMode && bgm1 == 1 && bNext == 1 then halfNeg * 2
  else
    (List.range C1).foldl (init := halfNeg * 2) fun b1 c1 =>
      (List.range C2).foldl (init := b1) fun best c2 =>
        let skip :=
          (singleMode && bPrev == 1 && 1 ≤ c1 + c2) ||
          (singleMode && bNext == 1 && (bPrev == 1 || 1 ≤ c1 + c2))
        if skip then best
        else
          let v := cur.getD (fc6Idx C1 C2 bgm1 bNext c1 c2) (halfNeg * 2)
          if best < v then v else best

/-- Online forward DAG DP computing the `nP × nP` port-to-port upper-bound matrix. -/
def evalK4Fc6OutMax (g e1Max e2Flag : Nat) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) : Array (Array Int) :=
  let singleMode := e1Max + e2Flag == 1
  let nP := if singleMode then 3 else 4
  let negInf := halfNeg * 2
  if g == 0 then
    Array.ofFn fun i : Fin nP =>
      Array.ofFn fun j : Fin nP => if i.val == j.val then 0 else negInf
  else
    let C1 := e1Max + 1
    let C2 := e2Flag + 1
    let dpSz := 4 * C1 * C2
    Array.ofFn fun pL : Fin nP =>
      let bPrev := pL.val / 2
      let b0 := pL.val % 2
      if singleMode && bPrev == 1 && b0 == 1 then
        Array.replicate nP negInf
      else
        let initE := fc6InitEdges g e1Max e2Flag C1 C2 bPrev b0 singleMode halfNeg edgeW
        let cur0 := fc6RelaxInitList halfNeg initE (Array.replicate dpSz negInf)
        let layers := fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW 1 cur0 #[cur0]
        let curF := layers.getD (layers.size - 1) cur0
        Array.ofFn fun pR : Fin nP =>
          fc6ExtractMax C1 C2 bPrev (pR.val / 2) (pR.val % 2) singleMode halfNeg curF

/-- Materialize a full `FlowDuality.K4FactoredC6Cert` witness for `(pL, pR)` directly
from the online DP layers (for `1 ≤ g`), masking the final layer to target port `pR`. -/
def materializeFc6Cert (g e1Max e2Flag : Nat) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) (pL pR : Nat) : K4FactoredC6Cert :=
  let singleMode := e1Max + e2Flag == 1
  let C1 := e1Max + 1
  let C2 := e2Flag + 1
  let dpSz := 4 * C1 * C2
  let negInf := halfNeg * 2
  let bPrev := pL / 2
  let b0 := pL % 2
  let bgm1 := pR / 2
  let bNext := pR % 2
  let isTgt := fc6IsTargetState C1 C2 bPrev bgm1 bNext singleMode
  let rawInit := fc6InitEdges g e1Max e2Flag C1 C2 bPrev b0 singleMode halfNeg edgeW
  let cur0 := fc6RelaxInitList halfNeg rawInit (Array.replicate dpSz negInf)
  let rawLayers := fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW 1 cur0 #[cur0]
  let curF := rawLayers.getD (rawLayers.size - 1) cur0
  let maskedLast := Array.ofFn fun s : Fin dpSz =>
    if isTgt s.val then curF.getD s.val negInf else negInf
  let outMax := fc6ExtractMax C1 C2 bPrev bgm1 bNext singleMode halfNeg curF
  let initWeights :=
    if g == 1 then (rawInit.filter fun (s, _) => isTgt s).toArray
    else rawInit.toArray
  let stepLayers := Array.ofFn fun t : Fin (g - 1) =>
    let stepIdx := t.val + 1
    let isLast := stepIdx == g - 1
    let rawE := fc6StepEdges e1Max e2Flag C1 C2 bPrev stepIdx singleMode isLast halfNeg edgeW
    if isLast then (rawE.filter fun (_, v, _) => isTgt v).toArray
    else rawE.toArray
  let layerTables :=
    if g == 1 then #[maskedLast]
    else (rawLayers.extract 0 (g - 1)).push maskedLast
  { nStates := dpSz, halfNeg, initWeights, stepLayers, layerTables, outMax }

private theorem fc6RelaxInitList_spec (halfNeg floorVal : Int) (dpSz : Nat)
    (hfl : halfNeg < floorVal) :
    ∀ (edges : List (Nat × Int)) (arr : Array Int),
      arr.size = dpSz →
      (∀ s < dpSz, arr.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ arr.getD s (halfNeg * 2)) →
      (∀ e ∈ edges, e.1 < dpSz ∧ floorVal ≤ e.2) →
      let out := fc6RelaxInitList halfNeg edges arr
      out.size = dpSz ∧
      (∀ s < dpSz, out.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ out.getD s (halfNeg * 2)) ∧
      (∀ s < dpSz, halfNeg < arr.getD s (halfNeg * 2) →
        halfNeg < out.getD s (halfNeg * 2) ∧ arr.getD s (halfNeg * 2) ≤ out.getD s (halfNeg * 2)) ∧
      (∀ e ∈ edges, halfNeg < out.getD e.1 (halfNeg * 2) ∧ e.2 ≤ out.getD e.1 (halfNeg * 2)) := by
  intro edges
  induction edges with
  | nil =>
    intro arr hsz hinv _
    exact ⟨hsz, hinv, fun _ _ hp => ⟨hp, le_rfl⟩, fun _ hm => by cases hm⟩
  | cons e rest ih =>
    intro arr hsz hinv he
    have he0 := he e List.mem_cons_self
    have hstep := fc6RelaxMax_spec arr (idx := e.1) (hsz ▸ he0.1) hfl he0.2 (by simpa [hsz] using hinv)
    have hsz1 : (fc6RelaxMax arr e.1 halfNeg e.2).size = dpSz := by
      rw [fc6RelaxMax_size, hsz]
    have hrec := ih (fc6RelaxMax arr e.1 halfNeg e.2) hsz1
      (by simpa [hsz] using hstep.1)
      (fun x hx => he x (List.mem_cons_of_mem _ hx))
    refine ⟨hrec.1, hrec.2.1, fun s hs hpos => ?_, fun x hx => ?_⟩
    · have h1 := hstep.2.1 s (by omega) hpos
      have h2 := hrec.2.2.1 s hs h1.1
      exact ⟨h2.1, h1.2.trans h2.2⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · have h2 := hrec.2.2.1 x.1 he0.1 hstep.2.2.1
        exact ⟨h2.1, hstep.2.2.2.trans h2.2⟩
      · exact hrec.2.2.2 x hmem

private theorem fc6RelaxStepList_spec (halfNeg floorVal : Int) (dpSz : Nat)
    (prev : Array Int) (hfl : halfNeg < floorVal) :
    ∀ (edges : List (Nat × Nat × Int)) (arr : Array Int),
      arr.size = dpSz →
      (∀ s < dpSz, arr.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ arr.getD s (halfNeg * 2)) →
      (∀ e ∈ edges, e.1 < dpSz ∧ e.2.1 < dpSz ∧
        (halfNeg < prev.getD e.1 (halfNeg * 2) → floorVal ≤ prev.getD e.1 (halfNeg * 2) + e.2.2)) →
      let out := fc6RelaxStepList halfNeg prev edges arr
      out.size = dpSz ∧
      (∀ s < dpSz, out.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ out.getD s (halfNeg * 2)) ∧
      (∀ s < dpSz, halfNeg < arr.getD s (halfNeg * 2) →
        halfNeg < out.getD s (halfNeg * 2) ∧ arr.getD s (halfNeg * 2) ≤ out.getD s (halfNeg * 2)) ∧
      (∀ e ∈ edges, halfNeg < prev.getD e.1 (halfNeg * 2) →
        halfNeg < out.getD e.2.1 (halfNeg * 2) ∧
        prev.getD e.1 (halfNeg * 2) + e.2.2 ≤ out.getD e.2.1 (halfNeg * 2)) := by
  intro edges
  induction edges with
  | nil =>
    intro arr hsz hinv _
    exact ⟨hsz, hinv, fun _ _ hp => ⟨hp, le_rfl⟩, fun _ hm => by cases hm⟩
  | cons e rest ih =>
    intro arr hsz hinv he
    have he0 := he e List.mem_cons_self
    dsimp only [fc6RelaxStepList, List.foldl_cons]
    by_cases hpu : halfNeg < prev.getD e.1 (halfNeg * 2)
    · simp only [hpu, ↓reduceIte]
      have hstep := fc6RelaxMax_spec arr (idx := e.2.1) (hsz ▸ he0.2.1) hfl (he0.2.2 hpu)
        (by simpa [hsz] using hinv)
      have hsz1 : (fc6RelaxMax arr e.2.1 halfNeg (prev.getD e.1 (halfNeg * 2) + e.2.2)).size = dpSz := by
        rw [fc6RelaxMax_size, hsz]
      have hrec := ih _ hsz1 (by simpa [hsz] using hstep.1)
        (fun x hx => he x (List.mem_cons_of_mem _ hx))
      refine ⟨hrec.1, hrec.2.1, fun s hs hpos => ?_, fun x hx hpx => ?_⟩
      · have h1 := hstep.2.1 s (by omega) hpos
        have h2 := hrec.2.2.1 s hs h1.1
        exact ⟨h2.1, h1.2.trans h2.2⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · have h2 := hrec.2.2.1 x.2.1 he0.2.1 hstep.2.2.1
          exact ⟨h2.1, hstep.2.2.2.trans h2.2⟩
        · exact hrec.2.2.2 x hmem hpx
    · simp only [hpu, ↓reduceIte]
      have hrec := ih arr hsz hinv (fun x hx => he x (List.mem_cons_of_mem _ hx))
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun x hx hpx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (hpu hpx).elim
      · exact hrec.2.2.2 x hmem hpx

private theorem fc6ExtractMax_ge {C1 C2 bPrev bgm1 bNext : Nat} {singleMode : Bool}
    {halfNeg : Int} {cur : Array Int} {s : Nat}
    (hs : s < 4 * C1 * C2) (htgt : fc6IsTargetState C1 C2 bPrev bgm1 bNext singleMode s = true) :
    cur.getD s (halfNeg * 2) ≤ fc6ExtractMax C1 C2 bPrev bgm1 bNext singleMode halfNeg cur := by
  have hC1 : 0 < C1 := by
    by_contra h; have h0 : C1 = 0 := by omega
    subst h0; simp at hs
  have hC2 : 0 < C2 := by
    by_contra h; have h0 : C2 = 0 := by omega
    subst h0; simp at hs
  unfold fc6IsTargetState at htgt
  by_cases hskip0 : (singleMode && bgm1 == 1 && bNext == 1) = true
  · simp [hskip0] at htgt
  · have hskip0F : (singleMode && bgm1 == 1 && bNext == 1) = false := Bool.eq_false_iff.mpr hskip0
    simp only [hskip0F, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.not_eq_true'] at htgt
    rcases htgt with ⟨⟨⟨⟨⟨hbp, hbc⟩, hc1⟩, hc2⟩, hns1⟩, hns2⟩
    let c2 := s % C2
    let r1 := s / C2
    let c1 := r1 % C1
    have hsEq : s = fc6Idx C1 C2 bgm1 bNext c1 c2 := by
      unfold fc6Idx
      have h1 : s = r1 * C2 + c2 := by
        dsimp only [r1, c2]; rw [Nat.mul_comm]; exact (Nat.div_add_mod s C2).symm
      have h2 : r1 = (r1 / C1) * C1 + c1 := by
        dsimp only [c1]; rw [Nat.mul_comm]; exact (Nat.div_add_mod r1 C1).symm
      have h3 : r1 / C1 = (r1 / C1 / 2) * 2 + (r1 / C1) % 2 := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod (r1 / C1) 2).symm
      rw [hbp, hbc] at h3
      rw [h1, h2, h3]
    unfold fc6ExtractMax
    simp only [hskip0F, Bool.false_eq_true, ↓reduceIte]
    have hfold_mono : ∀ (l : List Nat) (f : Int → Nat → Int) (init : Int),
        (∀ b x, b ≤ f b x) → init ≤ l.foldl f init := by
      intro l f init hmono
      induction l generalizing init with
      | nil => exact le_rfl
      | cons a rest ih => exact (hmono init a).trans (ih (f init a))
    have hfold_mem : ∀ (l : List Nat) (f : Int → Nat → Int) (init : Int) (x : Nat) (val : Int),
        (∀ b y, b ≤ f b y) → (∀ b, val ≤ f b x) → x ∈ l → val ≤ l.foldl f init := by
      intro l f init x val hmono hhit hx
      induction l generalizing init with
      | nil => cases hx
      | cons a rest ih =>
        rcases List.mem_cons.mp hx with rfl | hm
        · exact (hhit init).trans (hfold_mono rest f _ hmono)
        · exact ih (f init a) hm
    let inner (c1' : Nat) (b1 : Int) : Int :=
      (List.range C2).foldl (init := b1) fun best c2' =>
        let skip :=
          (singleMode && bPrev == 1 && 1 ≤ c1' + c2') ||
          (singleMode && bNext == 1 && (bPrev == 1 || 1 ≤ c1' + c2'))
        if skip then best
        else
          let v := cur.getD (fc6Idx C1 C2 bgm1 bNext c1' c2') (halfNeg * 2)
          if best < v then v else best
    have hinner_mono : ∀ c1' b, b ≤ inner c1' b := fun c1' b =>
      hfold_mono (List.range C2) _ b fun best c2' => by
        dsimp only
        split_ifs <;> omega
    have hinner_hit : ∀ b, cur.getD s (halfNeg * 2) ≤ inner c1 b := by
      intro b
      refine hfold_mem (List.range C2) _ b c2 _ (fun best c2' => by dsimp only; split_ifs <;> omega)
        (fun best => ?_) (List.mem_range.mpr hc2)
      dsimp only
      have hskipF : ((singleMode && bPrev == 1 && decide (1 ≤ c1 + c2)) ||
          (singleMode && bNext == 1 && (bPrev == 1 || decide (1 ≤ c1 + c2)))) = false := by
        dsimp only [c1, c2, r1]
        rw [hns1, hns2]; rfl
      simp only [hskipF, Bool.false_eq_true, ↓reduceIte, ← hsEq]
      split_ifs <;> omega
    exact hfold_mem (List.range C1) (fun b1 c1' => inner c1' b1) (halfNeg * 2) c1
      (cur.getD s (halfNeg * 2)) (fun b c1' => hinner_mono c1' b) hinner_hit (List.mem_range.mpr hc1)

private theorem fc6BuildLayersAux_spec {g e1Max e2Flag bPrev : Nat}
    {singleMode : Bool} {halfNeg wMin : Int}
    {edgeW : Array (Array (Array (Array Int)))}
    (hflNeg : wMin ≤ 0) (hflGt : halfNeg < (g : Int) * wMin)
    (hwBound : ∀ i < g, ∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
      let w := fc6GetW edgeW i kd bp bn (halfNeg * 2)
      halfNeg < w → wMin ≤ w) :
    let C1 := e1Max + 1
    let C2 := e2Flag + 1
    let dpSz := 4 * C1 * C2
    ∀ (i : Nat), 1 ≤ i → i ≤ g → ∀ (cur : Array Int) (acc : Array (Array Int)),
      acc.size = i →
      acc.getD (i - 1) #[] = cur →
      cur.size = dpSz →
      (∀ s < dpSz, cur.getD s (halfNeg * 2) ≤ halfNeg ∨ (i : Int) * wMin ≤ cur.getD s (halfNeg * 2)) →
      (∀ t < acc.size, (acc.getD t #[]).size = dpSz) →
      (∀ t < i - 1,
        let prev := acc.getD t #[]
        let nxt := acc.getD (t + 1) #[]
        ∀ e ∈ fc6StepEdges e1Max e2Flag C1 C2 bPrev (t + 1) singleMode (t + 1 == g - 1) halfNeg edgeW,
          e.1 < dpSz ∧ e.2.1 < dpSz ∧
          (halfNeg < prev.getD e.1 (halfNeg * 2) → halfNeg < e.2.2 →
            halfNeg < nxt.getD e.2.1 (halfNeg * 2) ∧
            prev.getD e.1 (halfNeg * 2) + e.2.2 ≤ nxt.getD e.2.1 (halfNeg * 2))) →
      let out := fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW i cur acc
      out.size = g ∧
      (∀ t < g, (out.getD t #[]).size = dpSz) ∧
      (∀ t < i, out.getD t #[] = acc.getD t #[]) ∧
      (∀ t < g - 1,
        let prev := out.getD t #[]
        let nxt := out.getD (t + 1) #[]
        ∀ e ∈ fc6StepEdges e1Max e2Flag C1 C2 bPrev (t + 1) singleMode (t + 1 == g - 1) halfNeg edgeW,
          e.1 < dpSz ∧ e.2.1 < dpSz ∧
          (halfNeg < prev.getD e.1 (halfNeg * 2) → halfNeg < e.2.2 →
            halfNeg < nxt.getD e.2.1 (halfNeg * 2) ∧
            prev.getD e.1 (halfNeg * 2) + e.2.2 ≤ nxt.getD e.2.1 (halfNeg * 2))) := by
  intro C1 C2 dpSz i
  induction hrem : g - i generalizing i with
  | zero =>
    intro hi hle cur acc haccSz _ _ _ haccTblSz hsteps
    have hig : i = g := by omega
    subst hig
    unfold fc6BuildLayersAux
    rw [ite_eq_right (fun h => (lt_irrefl _ h).elim)]
    exact ⟨haccSz, fun t ht => haccTblSz t (by omega), fun _ _ => rfl, hsteps⟩
  | succ rem ih =>
    intro hi hle cur acc haccSz haccLast hcurSz hcurInv haccTblSz hsteps
    have hilt : i < g := by omega
    unfold fc6BuildLayersAux
    simp only [hilt, ↓reduceIte]
    set isLast := (i == g - 1)
    set edges := fc6StepEdges e1Max e2Flag C1 C2 bPrev i singleMode isLast halfNeg edgeW
    set nxt := fc6RelaxStepList halfNeg cur edges (Array.replicate dpSz (halfNeg * 2))
    have hflNext : halfNeg < ((i + 1 : Nat) : Int) * wMin := by
      have hle' : (g : Int) * wMin ≤ ((i + 1 : Nat) : Int) * wMin := by
        have hiLe : ((i + 1 : Nat) : Int) ≤ (g : Int) := by exact_mod_cast (show i + 1 ≤ g by omega)
        nlinarith
      linarith
    have hedgesOk : ∀ e ∈ edges, e.1 < dpSz ∧ e.2.1 < dpSz ∧
        (halfNeg < cur.getD e.1 (halfNeg * 2) →
          ((i + 1 : Nat) : Int) * wMin ≤ cur.getD e.1 (halfNeg * 2) + e.2.2) := by
      intro e he
      unfold edges fc6StepEdges at he
      obtain ⟨bp, hbpM, he1⟩ := List.mem_flatMap.mp he
      obtain ⟨bc, hbcM, he2⟩ := List.mem_flatMap.mp he1
      obtain ⟨c1, hc1M, he3⟩ := List.mem_flatMap.mp he2
      obtain ⟨c2, hc2M, he4⟩ := List.mem_flatMap.mp he3
      obtain ⟨kd, hkdM, he5⟩ := List.mem_flatMap.mp he4
      have hbpLt : bp < 2 := List.mem_range.mp hbpM
      have hbcLt : bc < 2 := List.mem_range.mp hbcM
      have hc1Lt : c1 < C1 := List.mem_range.mp hc1M
      have hc2Lt : c2 < C2 := List.mem_range.mp hc2M
      have hkdLt : kd < 3 := List.mem_range.mp hkdM
      by_cases hsk : fc6SkipKd e1Max e2Flag bPrev bc c1 c2 kd singleMode = true
      · simp [hsk] at he5
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at he5
        obtain ⟨bn, hbnM, he6⟩ := List.mem_filterMap.mp he5
        have hbnLt : bn < 2 := List.mem_range.mp hbnM
        by_cases hsk2 : fc6SkipStepBn bPrev bc c1 c2 kd bn singleMode isLast = true
        · simp [hsk2] at he6
        · simp only [hsk2, Bool.false_eq_true, ↓reduceIte] at he6
          by_cases hw : halfNeg < fc6GetW edgeW i kd bp bn (halfNeg * 2)
          · simp only [hw, ↓reduceIte, Option.some.injEq] at he6
            subst he6
            have hnc1 : c1 + (if kd == 1 then 1 else 0) < C1 := by
              have : ¬(e1Max < c1 + (if kd == 1 then 1 else 0)) := by
                intro h; apply hsk; unfold fc6SkipKd; simp at h ⊢; tauto
              omega
            have hnc2 : c2 + (if kd == 2 then 1 else 0) < C2 := by
              have : ¬(e2Flag < c2 + (if kd == 2 then 1 else 0)) := by
                intro h; apply hsk; unfold fc6SkipKd; simp at h ⊢; tauto
              omega
            have huLt : fc6Idx C1 C2 bp bc c1 c2 < dpSz := fc6Idx_lt hbpLt hbcLt hc1Lt hc2Lt
            have hvLt : fc6Idx C1 C2 bc bn (c1 + if kd == 1 then 1 else 0) (c2 + if kd == 2 then 1 else 0) < dpSz :=
              fc6Idx_lt hbcLt hbnLt hnc1 hnc2
            refine ⟨huLt, hvLt, fun hpu => ?_⟩
            dsimp only at hpu ⊢
            have hcurGe : (i : Int) * wMin ≤ cur.getD (fc6Idx C1 C2 bp bc c1 c2) (halfNeg * 2) := by
              rcases hcurInv _ huLt with hle' | hge'
              · omega
              · exact hge'
            have hwGe := hwBound i hilt kd hkdLt bp hbpLt bn hbnLt hw
            push_cast; linarith
          · simp [hw] at he6
    have hnegLt : halfNeg < 0 := by
      have hgPos : (1 : Int) ≤ (g : Int) := by exact_mod_cast (show 1 ≤ g by omega)
      nlinarith
    have hinitInv : ∀ s < dpSz,
        (Array.replicate dpSz (halfNeg * 2)).getD s (halfNeg * 2) ≤ halfNeg ∨
        ((i + 1 : Nat) : Int) * wMin ≤ (Array.replicate dpSz (halfNeg * 2)).getD s (halfNeg * 2) := by
      intro s _
      left
      simp [Array.getD]; omega
    have hrelax := fc6RelaxStepList_spec halfNeg (((i + 1 : Nat) : Int) * wMin) dpSz cur hflNext
      edges (Array.replicate dpSz (halfNeg * 2)) (by simp) hinitInv hedgesOk
    have hpushGet : ∀ t < i, (acc.push nxt).getD t #[] = acc.getD t #[] := by
      intro t ht
      have ht1 : t < acc.size := by omega
      have ht2 : t < (acc.push nxt).size := by simp [haccSz]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht2, Option.getD_some,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht1, Option.getD_some,
        Array.getElem_push_lt ht1]
    have hpushLast : (acc.push nxt).getD i #[] = nxt := by
      have hi2 : i < (acc.push nxt).size := by simp [haccSz]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some,
        Array.getElem_push]
      simp [haccSz]
    have hrec := ih (i + 1) (by omega) (by omega) (by omega) nxt (acc.push nxt)
      (by simp [haccSz])
      (by simpa using hpushLast)
      hrelax.1 hrelax.2.1
      (fun t ht => by
        simp only [Array.size_push, haccSz] at ht
        by_cases hti : t = i
        · subst hti; rw [hpushLast]; exact hrelax.1
        · rw [hpushGet t (by omega)]; exact haccTblSz t (by omega))
      (fun t ht => by
        by_cases htm : t < i - 1
        · rw [hpushGet t (by omega), hpushGet (t + 1) (by omega)]
          exact hsteps t htm
        · have hteq : t = i - 1 := by omega
          subst hteq
          have ht1 : i - 1 + 1 = i := by omega
          dsimp only
          rw [ht1, hpushGet (i - 1) (by omega), haccLast, hpushLast]
          intro e he
          have he' : e ∈ edges := by
            dsimp only [edges, isLast]
            simpa [ht1] using he
          have he1 := hedgesOk e he'
          exact ⟨he1.1, he1.2.1, fun hpu _ => hrelax.2.2.2 e he' hpu⟩)
    refine ⟨hrec.1, hrec.2.1, fun t ht => ?_, hrec.2.2.2⟩
    rw [hrec.2.2.1 t (by omega), hpushGet t ht]

/-- **Factored-`C6` Online-to-Materialized Soundness Theorem**:
for any `1 ≤ g`, `pL < 4`, `fc6EdgeWNoUnderflow g halfNeg edgeW = true`:
1. `FlowDuality.checkK4FactoredC6 (materializeFc6Cert g e1Max e2Flag halfNeg edgeW pL pR) = true`,
2. `¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty)` and `fc.stepLayers.size = g - 1`,
3. `fc.outMax = matGet (evalK4Fc6OutMax g e1Max e2Flag halfNeg edgeW) pL pR (halfNeg * 2)`
   for every valid port pair `(pL, pR)`. -/
theorem materializeFc6Cert_sound {g e1Max e2Flag pL pR : Nat} {halfNeg : Int}
    {edgeW : Array (Array (Array (Array Int)))}
    (hg : 1 ≤ g) (hpL : pL < 4)
    (hNoUf : fc6EdgeWNoUnderflow g halfNeg edgeW = true) :
    let fc := materializeFc6Cert g e1Max e2Flag halfNeg edgeW pL pR
    checkK4FactoredC6 fc = true ∧
    ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty) ∧
    fc.stepLayers.size = g - 1 ∧
    ((let singleMode := e1Max + e2Flag == 1
      let nP := if singleMode then 3 else 4
      pL < nP ∧ pR < nP ∧ !(singleMode && pL / 2 == 1 && pL % 2 == 1)) →
      fc.outMax = matGet (evalK4Fc6OutMax g e1Max e2Flag halfNeg edgeW) pL pR (halfNeg * 2)) := by
  unfold fc6EdgeWNoUnderflow at hNoUf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hNoUf
  obtain ⟨hnegLe, hallW⟩ := hNoUf
  have hneg : halfNeg < 0 := by omega
  have hflSpec := fc6StepFloor_mul_gt hg hnegLe
  set wMin := fc6StepFloor g halfNeg
  have hwBound : ∀ i < g, ∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
      let w := fc6GetW edgeW i kd bp bn (halfNeg * 2)
      halfNeg < w → wMin ≤ w := by
    intro i hi kd hkd bp hbp bn hbn w hw
    have h1 := (allIdx_iff _ _).mp hallW i hi
    have h2 := (allIdx_iff _ _).mp h1 kd hkd
    have h3 := (allIdx_iff _ _).mp h2 bp hbp
    have h4 := (allIdx_iff _ _).mp h3 bn hbn
    rcases Bool.or_eq_true_iff.mp h4 with hle | hge
    · exfalso; have := of_decide_eq_true hle; omega
    · exact of_decide_eq_true hge
  set singleMode := e1Max + e2Flag == 1
  set C1 := e1Max + 1
  set C2 := e2Flag + 1
  set dpSz := 4 * C1 * C2
  set negInf := halfNeg * 2
  set bPrev := pL / 2
  set b0 := pL % 2
  set bgm1 := pR / 2
  set bNext := pR % 2
  set isTgt := fc6IsTargetState C1 C2 bPrev bgm1 bNext singleMode
  set rawInit := fc6InitEdges g e1Max e2Flag C1 C2 bPrev b0 singleMode halfNeg edgeW
  set cur0 := fc6RelaxInitList halfNeg rawInit (Array.replicate dpSz negInf)
  have hbpLt : bPrev < 2 := by dsimp only [bPrev]; omega
  have hb0Lt : b0 < 2 := Nat.mod_lt _ (by omega)
  have hfl1 : halfNeg < wMin := by
    have hg1 : (1 : Int) ≤ (g : Int) := by exact_mod_cast hg
    have hle' : (g : Int) * wMin ≤ 1 * wMin := by nlinarith [hflSpec.1]
    linarith [hflSpec.2]
  have hInitEdges : ∀ e ∈ rawInit, e.1 < dpSz ∧ wMin ≤ e.2 := by
    intro e he
    unfold rawInit fc6InitEdges at he
    obtain ⟨kd0, hkdMem, he1⟩ := List.mem_flatMap.mp he
    have hkdLt : kd0 < 3 := List.mem_range.mp hkdMem
    by_cases hsk : fc6SkipKd e1Max e2Flag bPrev b0 0 0 kd0 singleMode = true
    · simp [hsk] at he1
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at he1
      obtain ⟨bn, hbnMem, he2⟩ := List.mem_filterMap.mp he1
      have hbnLt : bn < 2 := List.mem_range.mp hbnMem
      by_cases hsk2 : fc6SkipInitBn g bPrev b0 kd0 bn singleMode = true
      · simp [hsk2] at he2
      · simp only [hsk2, Bool.false_eq_true, ↓reduceIte] at he2
        by_cases hw : halfNeg < fc6GetW edgeW 0 kd0 bPrev bn (halfNeg * 2)
        · simp only [hw, ↓reduceIte, Option.some.injEq] at he2
          subst he2
          have hdc1 : (if kd0 == 1 then 1 else 0) < C1 := by
            have : ¬(e1Max < if kd0 == 1 then 1 else 0) := by
              intro h; apply hsk; unfold fc6SkipKd; simp at h ⊢; tauto
            omega
          have hdc2 : (if kd0 == 2 then 1 else 0) < C2 := by
            have : ¬(e2Flag < if kd0 == 2 then 1 else 0) := by
              intro h; apply hsk; unfold fc6SkipKd; simp at h ⊢; tauto
            omega
          exact ⟨fc6Idx_lt hb0Lt hbnLt hdc1 hdc2, hwBound 0 (by omega) kd0 hkdLt bPrev hbpLt bn hbnLt hw⟩
        · simp [hw] at he2
  have hcur0Spec := fc6RelaxInitList_spec halfNeg wMin dpSz hfl1 rawInit
    (Array.replicate dpSz negInf) (by simp)
    (fun s _ => Or.inl (by simp [Array.getD, negInf]; omega))
    hInitEdges
  set rawLayers := fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW 1 cur0 #[cur0]
  have hLayers := fc6BuildLayersAux_spec (bPrev := bPrev) (singleMode := singleMode)
    hflSpec.1 hflSpec.2 hwBound 1 le_rfl hg cur0 #[cur0]
    rfl (by simp [Array.getD]) hcur0Spec.1
    (by simpa [one_mul] using hcur0Spec.2.1)
    (fun t ht => by
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0; simpa [Array.getD] using hcur0Spec.1)
    (fun t ht => by omega)
  have hrawSz : rawLayers.size = g := hLayers.1
  have hrawTblSz : ∀ t < g, (rawLayers.getD t #[]).size = dpSz := hLayers.2.1
  have hraw0Eq : rawLayers.getD 0 #[] = cur0 := by
    have h0 := hLayers.2.2.1 0 (by omega)
    simpa [rawLayers, Array.getD] using h0
  have hrawSteps := hLayers.2.2.2
  set curF := rawLayers.getD (rawLayers.size - 1) cur0
  set maskedLast := Array.ofFn fun s : Fin dpSz => if isTgt s.val then curF.getD s.val negInf else negInf
  have hmaskedGet : ∀ s < dpSz,
      maskedLast.getD s halfNeg = if isTgt s then curF.getD s negInf else negInf := by
    intro s hs
    have hs' : s < maskedLast.size := by simp [maskedLast, hs]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs', Option.getD_some]
    simp [maskedLast]
  have hgetD_halfNeg_eq : ∀ (a : Array Int) (s : Nat), a.size = dpSz → s < dpSz →
      a.getD s halfNeg = a.getD s negInf := by
    intro a s has hs
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  have hfcOutEq :
      (let singleMode := e1Max + e2Flag == 1
       let nP := if singleMode then 3 else 4
       pL < nP ∧ pR < nP ∧ !(singleMode && pL / 2 == 1 && pL % 2 == 1)) →
      (materializeFc6Cert g e1Max e2Flag halfNeg edgeW pL pR).outMax =
        matGet (evalK4Fc6OutMax g e1Max e2Flag halfNeg edgeW) pL pR (halfNeg * 2) := by
    rintro ⟨hpLnP, hpRnP, hnotSkip⟩
    have hgNe0 : (g == 0) = false := by simp [show g ≠ 0 by omega]
    have hskipF : ((e1Max + e2Flag == 1) && pL / 2 == 1 && pL % 2 == 1) = false :=
      Bool.eq_false_iff.mpr (fun h => by rw [h] at hnotSkip; cases hnotSkip)
    unfold matGet evalK4Fc6OutMax materializeFc6Cert
    simp only [hgNe0, Bool.false_eq_true, ↓reduceIte]
    conv_rhs =>
      arg 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hpLnP),
        Option.getD_some, Array.getElem_ofFn]
      simp only [hskipF, Bool.false_eq_true, ↓reduceIte]
    conv_rhs =>
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hpRnP),
        Option.getD_some, Array.getElem_ofFn]
  dsimp only
  refine ⟨?_, ?_, by simp [materializeFc6Cert], hfcOutEq⟩
  · set fc := materializeFc6Cert g e1Max e2Flag halfNeg edgeW pL pR
    have hfcHalf : fc.halfNeg = halfNeg := rfl
    have hfcNSt : fc.nStates = dpSz := rfl
    have hfcOut : fc.outMax = fc6ExtractMax C1 C2 bPrev bgm1 bNext singleMode halfNeg curF := rfl
    have hfcStepSz : fc.stepLayers.size = g - 1 := by simp [fc, materializeFc6Cert]
    unfold checkK4FactoredC6
    have hnotEmpty : (fc.stepLayers.isEmpty && fc.layerTables.isEmpty) = false := by
      unfold fc materializeFc6Cert
      by_cases hg1 : g = 1
      · simp [hg1]
      · simp [hg1]
    simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    have hLayerSz : fc.layerTables.size = g := by
      unfold fc materializeFc6Cert
      by_cases hg1 : g = 1
      · simp [hg1]
      · simp only [show (g == 1) = false by simp [hg1], Bool.false_eq_true, ↓reduceIte,
          Array.size_push, Array.size_extract]
        change min (g - 1) rawLayers.size - 0 + 1 = g
        omega
    have hLayerGet : ∀ t < g,
        fc.layerTables.getD t #[] = if t = g - 1 then maskedLast else rawLayers.getD t #[] := by
      intro t ht
      unfold fc materializeFc6Cert
      by_cases hg1 : g = 1
      · subst hg1
        have ht0 : t = 0 := by omega
        subst ht0
        simp only [beq_self_eq_true, Nat.sub_self, ↓reduceIte]
        rfl
      · have hg1F : (g == 1) = false := by simp [hg1]
        simp only [hg1F, Bool.false_eq_true, ↓reduceIte]
        set ext := rawLayers.extract 0 (g - 1)
        have hextSz : ext.size = g - 1 := by
          simp [ext, hrawSz]
        by_cases hlast : t = g - 1
        · subst hlast
          simp only [↓reduceIte]
          have hlt : g - 1 < (ext.push maskedLast).size := by simp [hextSz]
          change (ext.push maskedLast).getD (g - 1) #[] = maskedLast
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
            Array.getElem_push]
          simp [hextSz]
        · simp only [hlast, ↓reduceIte]
          have htExt : t < ext.size := by omega
          have hlt : t < (ext.push maskedLast).size := by simp [hextSz]; omega
          change (ext.push maskedLast).getD t #[] = rawLayers.getD t #[]
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
            Array.getElem_push_lt htExt]
          simp only [ext, Array.getElem_extract, Nat.zero_add]
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hrawSz]; exact ht),
            Option.getD_some]
    refine ⟨hneg, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [hLayerSz, hfcStepSz]; omega
    · rw [List.all_eq_true]
      intro tbl htbl
      rw [Array.mem_toList_iff] at htbl
      obtain ⟨t, ht, rfl⟩ := Array.mem_iff_getElem.mp htbl
      have htG : t < g := by omega
      have hget : fc.layerTables[t]'ht = fc.layerTables.getD t #[] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
      rw [hget, hLayerGet t htG, hfcNSt]
      by_cases hlast : t = g - 1
      · simp [hlast, maskedLast]
      · simp only [hlast, ↓reduceIte, hrawTblSz t htG, beq_self_eq_true]
    · rw [List.all_eq_true]
      intro sw hsw
      rcases sw with ⟨s, w⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hLayerGet 0 (by omega), hfcHalf, hfcNSt]
      by_cases hg1 : g = 1
      · subst hg1
        simp only [Nat.sub_self, ↓reduceIte]
        have hsw' : (s, w) ∈ rawInit.filter (fun p => isTgt p.1) := by
          simpa [fc, materializeFc6Cert, rawInit, isTgt, bPrev, b0, bgm1, bNext, singleMode, C1, C2] using hsw
        obtain ⟨hmem, htgtS⟩ := List.mem_filter.mp hsw'
        have heOk := hInitEdges (s, w) hmem
        have hrel := hcur0Spec.2.2.2 (s, w) hmem
        refine ⟨heOk.1, ?_⟩
        by_cases hwPos : halfNeg < w
        · simp only [hwPos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          rw [hmaskedGet s heOk.1, htgtS]
          have hcurFEq : curF = cur0 := by
            dsimp only [curF]; rw [hrawSz, Nat.sub_self, ← hraw0Eq]
            rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by rw [hrawSz]; omega), Option.getD_some, Option.getD_some]
          simp only [↓reduceIte, hcurFEq]
          exact hrel
        · simp [hwPos]
      · have hne0 : (0 : Nat) ≠ g - 1 := by omega
        simp only [hne0, ↓reduceIte]
        have hsw' : (s, w) ∈ rawInit := by
          simpa [fc, materializeFc6Cert, show (g == 1) = false by simp [hg1], rawInit, bPrev, b0,
            singleMode, C1, C2] using hsw
        have heOk := hInitEdges (s, w) hsw'
        have hrel := hcur0Spec.2.2.2 (s, w) hsw'
        rw [hraw0Eq]
        refine ⟨heOk.1, ?_⟩
        by_cases hwPos : halfNeg < w
        · simp only [hwPos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          rw [hgetD_halfNeg_eq cur0 s hcur0Spec.1 heOk.1]
          exact hrel
        · simp [hwPos]
    · rw [List.all_eq_true]
      intro t ht
      have htLt : t < g - 1 := by simpa [hfcStepSz] using List.mem_range.mp ht
      rw [List.all_eq_true]
      intro uvw huvw
      rcases uvw with ⟨u, v, w⟩
      have htNeLast : t ≠ g - 1 := by omega
      rw [hLayerGet t (by omega), hLayerGet (t + 1) (by omega), hfcHalf, hfcNSt]
      simp only [htNeLast, ↓reduceIte]
      have hstepAll := hrawSteps t htLt
      have hStepArr : fc.stepLayers.getD t #[] =
          let rawE := fc6StepEdges e1Max e2Flag C1 C2 bPrev (t + 1) singleMode (t + 1 == g - 1) halfNeg edgeW
          if t + 1 == g - 1 then (rawE.filter fun (_, v', _) => isTgt v').toArray
          else rawE.toArray := by
        unfold fc materializeFc6Cert
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [htLt]),
          Option.getD_some, Array.getElem_ofFn]
      rw [hStepArr] at huvw
      by_cases hlast : t + 1 = g - 1
      · have hlastB : (t + 1 == g - 1) = true := by simp [hlast]
        simp only [hlastB, ↓reduceIte, List.toList_toArray] at huvw
        obtain ⟨hmem, htgtV⟩ := List.mem_filter.mp huvw
        have hst := hstepAll (u, v, w) (by simpa [hlast] using hmem)
        simp only [hlast, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hst.1, hst.2.1⟩, ?_⟩
        rw [hgetD_halfNeg_eq _ u (hrawTblSz t (by omega)) hst.1]
        by_cases hcond : halfNeg < (rawLayers.getD t #[]).getD u negInf ∧ halfNeg < w
        · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          rw [hmaskedGet v hst.2.1, htgtV]
          simp only [↓reduceIte]
          have hcurFEq : curF = rawLayers.getD (t + 1) #[] := by
            dsimp only [curF]; rw [hrawSz, hlast]
            rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by rw [hrawSz]; omega), Option.getD_some, Option.getD_some]
          rw [hcurFEq]
          exact hst.2.2 hcond.1 hcond.2
        · simp only [hcond, ↓reduceIte]
      · have hlastB : (t + 1 == g - 1) = false := by simp [hlast]
        simp only [hlastB, Bool.false_eq_true, ↓reduceIte, List.toList_toArray] at huvw
        have hst := hstepAll (u, v, w) (by simpa [hlastB] using huvw)
        simp only [hlast, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hst.1, hst.2.1⟩, ?_⟩
        rw [hgetD_halfNeg_eq _ u (hrawTblSz t (by omega)) hst.1]
        by_cases hcond : halfNeg < (rawLayers.getD t #[]).getD u negInf ∧ halfNeg < w
        · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          rw [hgetD_halfNeg_eq _ v (hrawTblSz (t + 1) (by omega)) hst.2.1]
          exact hst.2.2 hcond.1 hcond.2
        · simp only [hcond, ↓reduceIte]
    · rw [List.all_eq_true]
      intro s hs
      have hsLt : s < dpSz := by simpa [hfcNSt] using List.mem_range.mp hs
      rw [hLayerSz, hLayerGet (g - 1) (by omega), hfcHalf, hfcOut]
      simp only [↓reduceIte]
      rw [hmaskedGet s hsLt]
      by_cases htgtS : isTgt s = true
      · simp only [htgtS, ↓reduceIte]
        by_cases hpos : halfNeg < curF.getD s negInf
        · simp only [hpos, ↓reduceIte, decide_eq_true_eq]
          exact fc6ExtractMax_ge hsLt htgtS
        · simp only [hpos, ↓reduceIte]
      · have htgtF : isTgt s = false := Bool.eq_false_iff.mpr htgtS
        simp only [htgtF, Bool.false_eq_true, ↓reduceIte]
        have hle : ¬(halfNeg < negInf) := by omega
        simp [hle]
  · unfold materializeFc6Cert
    by_cases hg1 : g = 1 <;> simp [hg1]

/-- Exact Bellman-layer path completeness for `materializeFc6Cert`:
every legal `(cutKinds, cutBits)` sequence matching ports `(pL, pR)` with active
weights above `halfNeg` has its initial step in `fc.initWeights` and every
subsequent step `t < g - 1` in `fc.stepLayers[t]`. -/
theorem materializeFc6Cert_path_mem {g e1Max e2Flag : Nat} {halfNeg : Int}
    {edgeW : Array (Array (Array (Array Int)))}
    {cutKinds : List K4CutKind} {cutBits : List Bool} {pL pR : K4CutPair}
    (hg : 1 ≤ g)
    (hckLen : cutKinds.length = g) (hcbLen : cutBits.length = g)
    (hbitEq : ∀ t < g, cutBits.getD t false = (cutKinds.getD t .ord != .ord))
    (hnc1 : (cutKinds.filter (· == .ear1)).length ≤ e1Max)
    (hnc2 : (cutKinds.filter (· == .quad2)).length ≤ e2Flag)
    (hpL2 : pL.2 = cutBits.getD 0 false)
    (hpR1 : pR.1 = cutBits.getD (g - 1) false)
    (hSingle : e1Max + e2Flag = 1 →
      (pL.1 = true → pL.2 = false ∧ (cutKinds.filter (· == .ear1)).length + (cutKinds.filter (· == .quad2)).length = 0) ∧
      (pR.2 = true → pR.1 = false ∧ pL.1 = false ∧ (cutKinds.filter (· == .ear1)).length + (cutKinds.filter (· == .quad2)).length = 0) ∧
      (∀ t < g - 1, ¬(cutBits.getD t false = true ∧ cutBits.getD (t + 1) false = true)))
    (hWeightsPos : ∀ t < g,
      let bp := if t == 0 then (if pL.1 then 1 else 0) else (if cutBits.getD (t - 1) false then 1 else 0)
      let bn := if t + 1 < g then (if cutBits.getD (t + 1) false then 1 else 0) else (if pR.2 then 1 else 0)
      halfNeg < fc6GetW edgeW t (cutKinds.getD t .ord).toNat bp bn (halfNeg * 2)) :
    let pLn := (if pL.1 then 1 else 0) * 2 + (if pL.2 then 1 else 0)
    let pRn := (if pR.1 then 1 else 0) * 2 + (if pR.2 then 1 else 0)
    let fc := materializeFc6Cert g e1Max e2Flag halfNeg edgeW pLn pRn
    let c1At (t : Nat) : Nat := ((cutKinds.take (t + 1)).filter (· == .ear1)).length
    let c2At (t : Nat) : Nat := ((cutKinds.take (t + 1)).filter (· == .quad2)).length
    let bitAt (t : Nat) : Bool := if t < cutBits.length then cutBits.getD t false else pR.2
    let stateAt (t : Nat) : Nat :=
      fc6StateIdx e1Max e2Flag (bitAt t) (bitAt (t + 1)) (c1At t) (c2At t)
    let weightAt (t : Nat) : Int :=
      let bp := if t == 0 then (if pL.1 then 1 else 0) else (if cutBits.getD (t - 1) false then 1 else 0)
      let bn := if t + 1 < g then (if cutBits.getD (t + 1) false then 1 else 0) else (if pR.2 then 1 else 0)
      fc6GetW edgeW t (cutKinds.getD t .ord).toNat bp bn (halfNeg * 2)
    (stateAt 0, weightAt 0) ∈ fc.initWeights.toList ∧
    fc.halfNeg < weightAt 0 ∧
    ∀ t < g - 1,
      (stateAt t, stateAt (t + 1), weightAt (t + 1)) ∈ (fc.stepLayers.getD t #[]).toList ∧
      fc.halfNeg < weightAt (t + 1) := by
  intro pLn pRn fc c1At c2At bitAt stateAt weightAt
  set singleMode := e1Max + e2Flag == 1
  set C1 := e1Max + 1
  set C2 := e2Flag + 1
  have hpLnDiv : pLn / 2 = if pL.1 then 1 else 0 := by
    dsimp only [pLn]; cases pL.1 <;> cases pL.2 <;> decide
  have hpLnMod : pLn % 2 = if pL.2 then 1 else 0 := by
    dsimp only [pLn]; cases pL.1 <;> cases pL.2 <;> decide
  have hpRnDiv : pRn / 2 = if pR.1 then 1 else 0 := by
    dsimp only [pRn]; cases pR.1 <;> cases pR.2 <;> decide
  have hpRnMod : pRn % 2 = if pR.2 then 1 else 0 := by
    dsimp only [pRn]; cases pR.1 <;> cases pR.2 <;> decide
  have hTakeLe1 : ∀ t, c1At t ≤ e1Max := fun t => by
    have hsub : ((cutKinds.take (t + 1)).filter (· == .ear1)).length ≤
        (cutKinds.filter (· == .ear1)).length := by
      have hsp := List.take_append_drop (t + 1) cutKinds
      conv_rhs => rw [← hsp, List.filter_append, List.length_append]
      omega
    exact hsub.trans hnc1
  have hTakeLe2 : ∀ t, c2At t ≤ e2Flag := fun t => by
    have hsub : ((cutKinds.take (t + 1)).filter (· == .quad2)).length ≤
        (cutKinds.filter (· == .quad2)).length := by
      have hsp := List.take_append_drop (t + 1) cutKinds
      conv_rhs => rw [← hsp, List.filter_append, List.length_append]
      omega
    exact hsub.trans hnc2
  have hTakeSumLe : ∀ t, c1At t + c2At t ≤
      (cutKinds.filter (· == .ear1)).length + (cutKinds.filter (· == .quad2)).length := by
    intro t
    have h1 : c1At t ≤ (cutKinds.filter (· == .ear1)).length := by
      dsimp only [c1At]
      have hsp := List.take_append_drop (t + 1) cutKinds
      conv_rhs => rw [← hsp, List.filter_append, List.length_append]
      omega
    have h2 : c2At t ≤ (cutKinds.filter (· == .quad2)).length := by
      dsimp only [c2At]
      have hsp := List.take_append_drop (t + 1) cutKinds
      conv_rhs => rw [← hsp, List.filter_append, List.length_append]
      omega
    omega
  have hc1_zero : c1At 0 = if (cutKinds.getD 0 .ord).toNat == 1 then 1 else 0 := by
    dsimp only [c1At]
    cases hck : cutKinds with
    | nil => simp [hck] at hckLen; omega
    | cons k0 rest =>
      cases k0 <;> simp [K4CutKind.toNat]
  have hc2_zero : c2At 0 = if (cutKinds.getD 0 .ord).toNat == 2 then 1 else 0 := by
    dsimp only [c2At]
    cases hck : cutKinds with
    | nil => simp [hck] at hckLen; omega
    | cons k0 rest =>
      cases k0 <;> simp [K4CutKind.toNat]
  have hc1_succ : ∀ t < g - 1,
      c1At (t + 1) = c1At t + (if (cutKinds.getD (t + 1) .ord).toNat == 1 then 1 else 0) := by
    intro t ht
    have hlt : t + 1 < cutKinds.length := by omega
    dsimp only [c1At]
    rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.length_append]
    have hget : cutKinds.getD (t + 1) .ord = cutKinds[t + 1]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]
    cases cutKinds[t + 1]'hlt <;> simp [K4CutKind.toNat]
  have hc2_succ : ∀ t < g - 1,
      c2At (t + 1) = c2At t + (if (cutKinds.getD (t + 1) .ord).toNat == 2 then 1 else 0) := by
    intro t ht
    have hlt : t + 1 < cutKinds.length := by omega
    dsimp only [c2At]
    rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.length_append]
    have hget : cutKinds.getD (t + 1) .ord = cutKinds[t + 1]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]
    cases cutKinds[t + 1]'hlt <;> simp [K4CutKind.toNat]
  have hkdLt : ∀ t, (cutKinds.getD t .ord).toNat < 3 := fun t => by
    cases cutKinds.getD t .ord <;> decide
  have hbkdEq : ∀ t < g,
      (if 0 < (cutKinds.getD t .ord).toNat then 1 else 0) = (if bitAt t then 1 else 0) := by
    intro t ht
    have hbt : bitAt t = cutBits.getD t false := by simp [bitAt, hcbLen, ht]
    rw [hbt, hbitEq t ht]
    cases cutKinds.getD t .ord <;> decide
  have hIsTgtLast : fc6IsTargetState C1 C2 (pLn / 2) (pRn / 2) (pRn % 2) singleMode
      (stateAt (g - 1)) = true := by
    have hbtLast : bitAt (g - 1) = pR.1 := by
      simp [bitAt, hcbLen, show g - 1 < g by omega, hpR1]
    have hbtEnd : bitAt g = pR.2 := by simp [bitAt, hcbLen]
    have hgm1 : g - 1 + 1 = g := by omega
    have hstEq : stateAt (g - 1) =
        fc6Idx C1 C2 (if pR.1 then 1 else 0) (if pR.2 then 1 else 0) (c1At (g - 1)) (c2At (g - 1)) := by
      dsimp only [stateAt]; rw [hgm1, hbtLast, hbtEnd]; rfl
    have hc1Lt : c1At (g - 1) < C1 := Nat.lt_succ_of_le (hTakeLe1 (g - 1))
    have hc2Lt : c2At (g - 1) < C2 := Nat.lt_succ_of_le (hTakeLe2 (g - 1))
    have hC1pos : 0 < C1 := by omega
    have hC2pos : 0 < C2 := by omega
    have hmod2 : stateAt (g - 1) % C2 = c2At (g - 1) := by
      rw [hstEq]; unfold fc6Idx; exact Nat.mul_add_mod_of_lt hc2Lt
    have hdiv2 : stateAt (g - 1) / C2 =
        ((if pR.1 then 1 else 0) * 2 + (if pR.2 then 1 else 0)) * C1 + c1At (g - 1) := by
      rw [hstEq]; unfold fc6Idx
      rw [Nat.mul_comm _ C2, Nat.mul_add_div hC2pos, Nat.div_eq_of_lt hc2Lt, Nat.add_zero]
    have hmod1 : (stateAt (g - 1) / C2) % C1 = c1At (g - 1) := by
      rw [hdiv2]; exact Nat.mul_add_mod_of_lt hc1Lt
    have hdiv1 : (stateAt (g - 1) / C2) / C1 =
        (if pR.1 then 1 else 0) * 2 + (if pR.2 then 1 else 0) := by
      rw [hdiv2, Nat.mul_comm _ C1, Nat.mul_add_div hC1pos, Nat.div_eq_of_lt hc1Lt, Nat.add_zero]
    have hbcEq : ((stateAt (g - 1) / C2) / C1) % 2 = if pR.2 then 1 else 0 := by
      rw [hdiv1]; cases pR.1 <;> cases pR.2 <;> decide
    have hbpEq : ((stateAt (g - 1) / C2) / C1) / 2 = if pR.1 then 1 else 0 := by
      rw [hdiv1]; cases pR.1 <;> cases pR.2 <;> decide
    unfold fc6IsTargetState
    dsimp +zetaHave only
    rw [hpLnDiv, hpRnDiv, hpRnMod, hmod2, hmod1, hbcEq, hbpEq]
    by_cases hsm : singleMode = true
    · have hsmEq : e1Max + e2Flag = 1 := of_decide_eq_true hsm
      have hS := hSingle hsmEq
      have hnot11 : ¬(pR.1 = true ∧ pR.2 = true) := fun ⟨h1, h2⟩ => by
        have := (hS.2.1 h2).1; rw [h1] at this; cases this
      have hsk0 : (singleMode && (if pR.1 then 1 else 0) == 1 && (if pR.2 then 1 else 0) == 1) = false := by
        cases hr1 : pR.1 <;> cases hr2 : pR.2 <;> simp [hsm, hr1, hr2] at hnot11 ⊢
      simp only [hsk0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨⟨⟨hc1Lt, hc2Lt⟩, ?_⟩, ?_⟩
      · cases hp1 : pL.1
        · simp
        · have h0 := (hS.1 hp1).2
          have hle := hTakeSumLe (g - 1)
          simp [hsm, show ¬(1 ≤ c1At (g - 1) + c2At (g - 1)) by omega]
      · cases hr2 : pR.2
        · simp
        · have h0 := hS.2.1 hr2
          have hle := hTakeSumLe (g - 1)
          simp [hsm, h0.2.1, show ¬(1 ≤ c1At (g - 1) + c2At (g - 1)) by omega]
    · have hsmF : singleMode = false := Bool.eq_false_iff.mpr hsm
      simp [hsmF, hc1Lt, hc2Lt]
  have hInitMem : (stateAt 0, weightAt 0) ∈
      fc6InitEdges g e1Max e2Flag C1 C2 (pLn / 2) (pLn % 2) singleMode halfNeg edgeW := by
    rw [hpLnDiv, hpLnMod]
    unfold fc6InitEdges
    apply List.mem_flatMap.mpr
    refine ⟨(cutKinds.getD 0 .ord).toNat, List.mem_range.mpr (hkdLt 0), ?_⟩
    have hbk0 : (if 0 < (cutKinds.getD 0 .ord).toNat then 1 else 0) = if pL.2 then 1 else 0 := by
      have h := hbkdEq 0 (by omega)
      have hb0 : bitAt 0 = pL.2 := by simp [bitAt, hcbLen, show 0 < g by omega, hpL2]
      rwa [hb0] at h
    have hskipKdF :
        fc6SkipKd e1Max e2Flag (if pL.1 then 1 else 0) (if pL.2 then 1 else 0) 0 0
          (cutKinds.getD 0 .ord).toNat singleMode = false := by
      unfold fc6SkipKd
      rw [Nat.zero_add, Nat.zero_add, hbk0, ← hc1_zero, ← hc2_zero]
      have h1 : ¬(e1Max < c1At 0) := Nat.not_lt.mpr (hTakeLe1 0)
      have h2 : ¬(e2Flag < c2At 0) := Nat.not_lt.mpr (hTakeLe2 0)
      have h3 : (singleMode && (if pL.1 then 1 else 0) == 1 && decide (1 ≤ c1At 0 + c2At 0)) = false := by
        by_cases hsm : singleMode = true
        · cases hp1 : pL.1
          · simp
          · have h0 := (hSingle (of_decide_eq_true hsm)).1 hp1
            have hle := hTakeSumLe 0
            simp [show ¬(1 ≤ c1At 0 + c2At 0) by omega]
        · simp [Bool.eq_false_iff.mpr hsm]
      simp [h1, h2, h3]
    simp only [hskipKdF, Bool.false_eq_true, ↓reduceIte]
    apply List.mem_filterMap.mpr
    let bn0 : Nat := if bitAt 1 then 1 else 0
    refine ⟨bn0, List.mem_range.mpr (by dsimp only [bn0]; split_ifs <;> omega), ?_⟩
    have hskipBnF :
        fc6SkipInitBn g (if pL.1 then 1 else 0) (if pL.2 then 1 else 0)
          (cutKinds.getD 0 .ord).toNat bn0 singleMode = false := by
      unfold fc6SkipInitBn
      by_cases hsm : singleMode = true
      · have hS := hSingle (of_decide_eq_true hsm)
        rw [← hc1_zero, ← hc2_zero]
        by_cases hg1 : g = 1
        · have hb1 : bitAt 1 = pR.2 := by simp [bitAt, hcbLen, hg1]
          have hbnEq : bn0 = if pR.2 then 1 else 0 := by simp [bn0, hb1]
          have hpR1Eq : pR.1 = pL.2 := by rw [hpR1, hg1, Nat.sub_self, hpL2]
          cases hr2 : pR.2
          · simp [hbnEq, hr2]
          · have h0 := hS.2.1 hr2
            have hle := hTakeSumLe 0
            simp [hbnEq, hr2, hpR1Eq ▸ h0.1, h0.2.1, show ¬(1 ≤ c1At 0 + c2At 0) by omega]
        · have h1lt : 1 < g := by omega
          have hb1 : bitAt 1 = cutBits.getD 1 false := by simp [bitAt, hcbLen, h1lt]
          have hbnEq : bn0 = if cutBits.getD 1 false then 1 else 0 := by simp [bn0, hb1]
          have hg1F : (g == 1) = false := by simp [hg1]
          simp only [hg1F, Bool.false_and, Bool.or_false]
          cases hcb1 : cutBits.getD 1 false
          · rw [hbnEq, hcb1]; simp
          · have hnot0 : pL.2 = false := by
              rw [hpL2]
              cases hcb0 : cutBits.getD 0 false
              · rfl
              · exact (hS.2.2 0 (by omega) ⟨hcb0, hcb1⟩).elim
            have hnotP : pL.1 = false := by
              cases hp1 : pL.1
              · rfl
              · have h0 := (hS.1 hp1).2
                have hck1 : cutKinds.getD 1 .ord ≠ .ord := by
                  have h := hbitEq 1 h1lt; rw [hcb1] at h; simpa using h.symm
                have hpos : 1 ≤ (cutKinds.filter (· == .ear1)).length + (cutKinds.filter (· == .quad2)).length := by
                  have hm : cutKinds[1]'(by omega) ∈ cutKinds := List.getElem_mem _
                  have hget : cutKinds.getD 1 .ord = cutKinds[1]'(by omega) := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                  rw [hget] at hck1
                  cases hkx : cutKinds[1]'(by omega) with
                  | ord => exact (hck1 hkx).elim
                  | ear1 =>
                    have : 0 < (cutKinds.filter (· == .ear1)).length :=
                      List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [hkx]⟩)
                    omega
                  | quad2 =>
                    have : 0 < (cutKinds.filter (· == .quad2)).length :=
                      List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [hkx]⟩)
                    omega
                omega
            simp [hbnEq, hnot0, hnotP]
      · simp [Bool.eq_false_iff.mpr hsm]
    have hbn0Eq : bn0 = if 0 + 1 < g then (if cutBits.getD (0 + 1) false then 1 else 0)
        else (if pR.2 then 1 else 0) := by
      dsimp only [bn0, bitAt]
      by_cases h1 : 1 < g <;> simp [hcbLen, h1]
    have hw0Pos : halfNeg < weightAt 0 := hWeightsPos 0 (by omega)
    have hwEq : fc6GetW edgeW 0 (cutKinds.getD 0 .ord).toNat (if pL.1 then 1 else 0) bn0 (halfNeg * 2) =
        weightAt 0 := by
      dsimp only [weightAt]; simp [hbn0Eq]
    have hst0Eq : fc6Idx C1 C2 (if pL.2 then 1 else 0) bn0
        (if (cutKinds.getD 0 .ord).toNat == 1 then 1 else 0)
        (if (cutKinds.getD 0 .ord).toNat == 2 then 1 else 0) = stateAt 0 := by
      rw [← hc1_zero, ← hc2_zero]
      dsimp only [stateAt, bn0]
      have hb0 : bitAt 0 = pL.2 := by simp [bitAt, hcbLen, show 0 < g by omega, hpL2]
      rw [hb0]; rfl
    simp only [hskipBnF, Bool.false_eq_true, ↓reduceIte, hwEq, hw0Pos, hst0Eq]
  refine ⟨?_, hWeightsPos 0 (by omega), ?_⟩
  · unfold fc materializeFc6Cert
    by_cases hg1 : g = 1
    · subst hg1
      simp only [beq_self_eq_true, ↓reduceIte, List.toList_toArray]
      exact List.mem_filter.mpr ⟨hInitMem, hIsTgtLast⟩
    · simp only [show (g == 1) = false by simp [hg1], Bool.false_eq_true, ↓reduceIte,
        List.toList_toArray]
      exact hInitMem
  · intro t ht
    have hStepRaw : (stateAt t, stateAt (t + 1), weightAt (t + 1)) ∈
        fc6StepEdges e1Max e2Flag C1 C2 (pLn / 2) (t + 1) singleMode (t + 1 == g - 1) halfNeg edgeW := by
      rw [hpLnDiv]
      unfold fc6StepEdges
      apply List.mem_flatMap.mpr
      refine ⟨if bitAt t then 1 else 0, List.mem_range.mpr (by split_ifs <;> omega), ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨if bitAt (t + 1) then 1 else 0, List.mem_range.mpr (by split_ifs <;> omega), ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨c1At t, List.mem_range.mpr (Nat.lt_succ_of_le (hTakeLe1 t)), ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨c2At t, List.mem_range.mpr (Nat.lt_succ_of_le (hTakeLe2 t)), ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨(cutKinds.getD (t + 1) .ord).toNat, List.mem_range.mpr (hkdLt (t + 1)), ?_⟩
      have hbk := hbkdEq (t + 1) (by omega)
      have hskipKdF :
          fc6SkipKd e1Max e2Flag (if pL.1 then 1 else 0) (if bitAt (t + 1) then 1 else 0)
            (c1At t) (c2At t) (cutKinds.getD (t + 1) .ord).toNat singleMode = false := by
        unfold fc6SkipKd
        rw [hbk, ← hc1_succ t ht, ← hc2_succ t ht]
        have h1 : ¬(e1Max < c1At (t + 1)) := Nat.not_lt.mpr (hTakeLe1 (t + 1))
        have h2 : ¬(e2Flag < c2At (t + 1)) := Nat.not_lt.mpr (hTakeLe2 (t + 1))
        have h3 : (singleMode && (if pL.1 then 1 else 0) == 1 &&
            decide (1 ≤ c1At (t + 1) + c2At (t + 1))) = false := by
          by_cases hsm : singleMode = true
          · cases hp1 : pL.1
            · simp
            · have h0 := (hSingle (of_decide_eq_true hsm)).1 hp1
              have hle := hTakeSumLe (t + 1)
              simp [show ¬(1 ≤ c1At (t + 1) + c2At (t + 1)) by omega]
          · simp [Bool.eq_false_iff.mpr hsm]
        simp [h1, h2, h3]
      simp only [hskipKdF, Bool.false_eq_true, ↓reduceIte]
      apply List.mem_filterMap.mpr
      let bn : Nat := if bitAt (t + 2) then 1 else 0
      refine ⟨bn, List.mem_range.mpr (by dsimp only [bn]; split_ifs <;> omega), ?_⟩
      have hskipBnF :
          fc6SkipStepBn (if pL.1 then 1 else 0) (if bitAt (t + 1) then 1 else 0)
            (c1At t) (c2At t) (cutKinds.getD (t + 1) .ord).toNat bn singleMode (t + 1 == g - 1) = false := by
        unfold fc6SkipStepBn
        by_cases hsm : singleMode = true
        · have hS := hSingle (of_decide_eq_true hsm)
          rw [← hc1_succ t ht, ← hc2_succ t ht]
          by_cases hlast : t + 1 = g - 1
          · have hb1 : bitAt (t + 1) = pR.1 := by
              simp [bitAt, hcbLen, hlast, show g - 1 < g by omega, hpR1]
            have hb2 : bitAt (t + 2) = pR.2 := by
              simp [bitAt, hcbLen, show ¬(t + 2 < g) by omega]
            cases hr2 : pR.2
            · simp [bn, hb2, hr2]
            · have h0 := hS.2.1 hr2
              have hle := hTakeSumLe (t + 1)
              simp [bn, hb1, hb2, hr2, h0.1, h0.2.1, show ¬(1 ≤ c1At (t + 1) + c2At (t + 1)) by omega]
          · have hlt2 : t + 2 < g := by omega
            have hlastF : (t + 1 == g - 1) = false := by simp [hlast]
            have hb1 : bitAt (t + 1) = cutBits.getD (t + 1) false := by simp [bitAt, hcbLen, show t + 1 < g by omega]
            have hb2 : bitAt (t + 2) = cutBits.getD (t + 2) false := by simp [bitAt, hcbLen, hlt2]
            simp only [hlastF, Bool.false_and, Bool.or_false]
            cases hcb1 : cutBits.getD (t + 1) false
            · rw [hb1, hcb1]; simp
            · cases hcb2 : cutBits.getD (t + 2) false
              · dsimp only [bn]; rw [hb2, hcb2]; simp
              · exact (hS.2.2 (t + 1) (by omega) ⟨hcb1, hcb2⟩).elim
        · simp [Bool.eq_false_iff.mpr hsm]
      have hbpEq : (if bitAt t then 1 else 0) =
          if t + 1 == 0 then (if pL.1 then 1 else 0) else (if cutBits.getD (t + 1 - 1) false then 1 else 0) := by
        simp [bitAt, hcbLen, show t < g by omega]
      have hbnEq : bn = if t + 1 + 1 < g then (if cutBits.getD (t + 1 + 1) false then 1 else 0)
          else (if pR.2 then 1 else 0) := by
        dsimp only [bn, bitAt]
        by_cases h2 : t + 2 < g <;> simp [hcbLen, h2]
      have hwPos : halfNeg < weightAt (t + 1) := hWeightsPos (t + 1) (by omega)
      have hwEq : fc6GetW edgeW (t + 1) (cutKinds.getD (t + 1) .ord).toNat
          (if bitAt t then 1 else 0) bn (halfNeg * 2) = weightAt (t + 1) := by
        dsimp only [weightAt]; rw [hbpEq, hbnEq]
      have hstEq1 : fc6Idx C1 C2 (if bitAt t then 1 else 0) (if bitAt (t + 1) then 1 else 0)
          (c1At t) (c2At t) = stateAt t := rfl
      have hstEq2 : fc6Idx C1 C2 (if bitAt (t + 1) then 1 else 0) bn
          (c1At t + if (cutKinds.getD (t + 1) .ord).toNat == 1 then 1 else 0)
          (c2At t + if (cutKinds.getD (t + 1) .ord).toNat == 2 then 1 else 0) = stateAt (t + 1) := by
        rw [← hc1_succ t ht, ← hc2_succ t ht]; rfl
      simp only [hskipBnF, Bool.false_eq_true, ↓reduceIte, hwEq, hwPos, hstEq1, hstEq2]
    refine ⟨?_, hWeightsPos (t + 1) (by omega)⟩
    have hStepArr : (fc.stepLayers.getD t #[]).toList =
        let rawE := fc6StepEdges e1Max e2Flag C1 C2 (pLn / 2) (t + 1) singleMode (t + 1 == g - 1) halfNeg edgeW
        if t + 1 == g - 1 then rawE.filter fun (_, v, _) =>
          fc6IsTargetState C1 C2 (pLn / 2) (pRn / 2) (pRn % 2) singleMode v
        else rawE := by
      unfold fc materializeFc6Cert
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht]),
        Option.getD_some, Array.getElem_ofFn]
      by_cases hl : t + 1 = g - 1 <;> simp [hl, C1, C2, singleMode]
    rw [hStepArr]
    by_cases hlast : t + 1 = g - 1
    · have hlastB : (t + 1 == g - 1) = true := by simp [hlast]
      simp only [hlastB, ↓reduceIte]
      exact List.mem_filter.mpr ⟨by simpa [hlastB] using hStepRaw, by simpa [hlast] using hIsTgtLast⟩
    · have hlastB : (t + 1 == g - 1) = false := by simp [hlast]
      simp only [hlastB, Bool.false_eq_true, ↓reduceIte]
      simpa [hlastB] using hStepRaw

/-! ### Nested-List Integer Tree Decoder & Raw Bundle / Donor / Automaton Structures -/

def t2L : Nat := 0
def t2R : Nat := 1
def tD : Nat := 2
def tDD : Nat := 3
def tDDD : Nat := 4
def tDSS : Nat := 5
def tDi : Nat := 6
def tO3 : Nat := 7
def tO4 : Nat := 8
def tO5 : Nat := 9
def tOO : Nat := 10
def tOO_ADJ : Nat := 11
def tOO_CUT : Nat := 12
def tOO_CUT2 : Nat := 13
def tOO_LAD : Nat := 14
def tO_LA : Nat := 15
def tO_LD : Nat := 16
def tPAD : Nat := 17
def tS : Nat := 18
def tSD : Nat := 19
def tSDD : Nat := 20
def tSD_0 : Nat := 21
def tSD_L : Nat := 22
def tSD_LP : Nat := 23
def tSD_M : Nat := 24
def tSD_R : Nat := 25
def tSOO : Nat := 26
def tSO_EAR2_M0 : Nat := 27
def tSO_EAR2_MIN : Nat := 28
def tSO_EAR2_ML : Nat := 29
def tSO_EAR2_MR : Nat := 30
def tSO_EAR2_TIN : Nat := 31
def tSO_EAR2_TL : Nat := 32
def tSO_EAR2_TR : Nat := 33
def tSO_EAR_IN : Nat := 34
def tSO_EAR_TL : Nat := 35
def tSO_EAR_TR : Nat := 36
def tSO_L : Nat := 37
def tSO_LP_A : Nat := 38
def tSO_LP_D : Nat := 39
def tSO_R : Nat := 40
def tSO_in : Nat := 41
def tSO_ss : Nat := 42
def tSS : Nat := 43
def tSSO : Nat := 44
def tSSS : Nat := 45
def tSS_EAR2_1M : Nat := 46
def tSS_EAR2_1T : Nat := 47
def tSS_EAR2_M2 : Nat := 48
def tSS_EAR2_MID : Nat := 49
def tSS_EAR2_MT : Nat := 50
def tSS_EAR2_MW : Nat := 51
def tSS_EAR2_ROOT : Nat := 52
def tSS_EAR2_T2 : Nat := 53
def tSS_EAR2_TM : Nat := 54
def tSS_EAR2_TW : Nat := 55
def tSS_EAR_L : Nat := 56
def tSS_EAR_R : Nat := 57
def tSS_EAR_ROOT : Nat := 58
def tSS_LP : Nat := 59
def tSS_p2 : Nat := 60
def tS_EAR : Nat := 61
def tS_EAR2_M : Nat := 62
def tS_EAR2_T : Nat := 63
def tS_LP : Nat := 64

structure VKey where
  tag : Nat
  arity : Nat
  a0 : Nat := 0
  a1 : Nat := 0
  deriving DecidableEq, Hashable, Inhabited

def cmpVKey (x y : VKey) : Ordering :=
  cmpThen (cmpNat x.tag y.tag) <|
  if x.arity == 0 || y.arity == 0 then cmpNat x.arity y.arity
  else cmpThen (cmpNat x.a0 y.a0) <|
    if x.arity == 1 || y.arity == 1 then cmpNat x.arity y.arity
    else cmpThen (cmpNat x.a1 y.a1) (cmpNat x.arity y.arity)

@[inline] def mkV0 (tag : Nat) : VKey := ⟨tag, 0, 0, 0⟩
@[inline] def mkV1 (tag a0 : Nat) : VKey := ⟨tag, 1, a0, 0⟩
@[inline] def mkV2 (tag a0 a1 : Nat) : VKey := ⟨tag, 2, a0, a1⟩

@[inline] def isOVertTag (tag : Nat) : Bool :=
  tag == tO3 || tag == tO4 || tag == tO5 || tag == tO_LA || tag == tO_LD

inductive EAtom where
  | int (v : Int)
  | tag (t : Nat)
  | vtx (v : VKey)
  deriving DecidableEq, Hashable, Inhabited

def cmpEAtom : EAtom → EAtom → Ordering
  | .int a, .int b => cmpInt a b
  | .tag a, .tag b => cmpNat a b
  | .vtx a, .vtx b => cmpVKey a b
  | .int _, _ => .lt
  | .tag _, .vtx _ => .lt
  | _, _ => .gt

def cmpOptAtom : Option EAtom → Option EAtom → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => cmpEAtom a b

structure EKey where
  tag : Nat
  a0 : Option EAtom := none
  a1 : Option EAtom := none
  a2 : Option EAtom := none
  a3 : Option EAtom := none
  a4 : Option EAtom := none
  deriving DecidableEq, Hashable, Inhabited

def cmpEKey (x y : EKey) : Ordering :=
  cmpThen (cmpNat x.tag y.tag) <|
  cmpThen (cmpOptAtom x.a0 y.a0) <|
  cmpThen (cmpOptAtom x.a1 y.a1) <|
  cmpThen (cmpOptAtom x.a2 y.a2) <|
  cmpThen (cmpOptAtom x.a3 y.a3) (cmpOptAtom x.a4 y.a4)

@[inline] def mkE0 (tag : Nat) : EKey := ⟨tag, none, none, none, none, none⟩
@[inline] def mkE1 (tag : Nat) (a0 : EAtom) : EKey := ⟨tag, some a0, none, none, none, none⟩
@[inline] def mkE2 (tag : Nat) (a0 a1 : EAtom) : EKey := ⟨tag, some a0, some a1, none, none, none⟩
@[inline] def mkE3 (tag : Nat) (a0 a1 a2 : EAtom) : EKey := ⟨tag, some a0, some a1, some a2, none, none⟩
@[inline] def mkE4 (tag : Nat) (a0 a1 a2 a3 : EAtom) : EKey := ⟨tag, some a0, some a1, some a2, some a3, none⟩
@[inline] def mkE5 (tag : Nat) (a0 a1 a2 a3 a4 : EAtom) : EKey := ⟨tag, some a0, some a1, some a2, some a3, some a4⟩

structure FCorner where
  v : VKey
  e : Option EKey
  sgn : Int
  deriving DecidableEq, Hashable, Inhabited

def cmpOptEKey : Option EKey → Option EKey → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => cmpEKey a b

def cmpFCorner (x y : FCorner) : Ordering :=
  cmpThen (cmpVKey x.v y.v) <|
  cmpThen (cmpOptEKey x.e y.e) (cmpInt x.sgn y.sgn)

structure FKey where
  tag : Nat
  c0 : FCorner
  c1 : FCorner
  c2 : FCorner
  deriving DecidableEq, Hashable, Inhabited

def cmpFKey (x y : FKey) : Ordering :=
  cmpThen (cmpNat x.tag y.tag) <|
  cmpThen (cmpFCorner x.c0 y.c0) <|
  cmpThen (cmpFCorner x.c1 y.c1) (cmpFCorner x.c2 y.c2)

@[inline] def canonFKey (tag : Nat) (a b c : FCorner) : FKey :=
  let (x, y) := if cmpFCorner b a == .lt then (b, a) else (a, b)
  let (y, z) := if cmpFCorner c y == .lt then (c, y) else (y, c)
  let (x, y) := if cmpFCorner y x == .lt then (y, x) else (x, y)
  ⟨tag, x, y, z⟩

structure BBase where
  ou : VKey
  ov : VKey
  ek : EKey
  hasLeaf : Bool := false
  isLeaf : Nat := 0
  deriving DecidableEq, Hashable, Inhabited

def cmpBBase (x y : BBase) : Ordering :=
  cmpThen (cmpVKey x.ou y.ou) <|
  cmpThen (cmpVKey x.ov y.ov) <|
  cmpThen (cmpEKey x.ek y.ek) <|
  if x.hasLeaf && y.hasLeaf then cmpNat x.isLeaf y.isLeaf
  else if x.hasLeaf then .gt
  else if y.hasLeaf then .lt
  else .eq

structure BSpec where
  bs : BBase
  ck : Nat
  ci : Int
  cj : Int
  deriving DecidableEq, Hashable, Inhabited

def cmpBSpec (x y : BSpec) : Ordering :=
  cmpThen (cmpBBase x.bs y.bs) <|
  cmpThen (cmpNat x.ck y.ck) <|
  cmpThen (cmpInt x.ci y.ci) (cmpInt x.cj y.cj)

inductive JVal where
  | num (v : Int)
  | arr (xs : Array JVal)
  deriving Inhabited

def parseJValFuel (a : Array Int) : Nat → Nat → Option (JVal × Nat)
  | 0, _ => none
  | fuel + 1, pos =>
    if h : pos < a.size then
      let tg := a[pos]
      if tg == 0 then
        if h2 : pos + 1 < a.size then some (.num a[pos + 1], pos + 2) else none
      else if tg < 0 then none
      else
        let ln := (tg - 1).toNat
        parseJArrFuel a fuel ln (pos + 1) (Array.emptyWithCapacity ln)
    else none
where
  parseJArrFuel (a : Array Int) (fuel : Nat) : Nat → Nat → Array JVal → Option (JVal × Nat)
    | 0, pos, acc => some (.arr acc, pos)
    | rem + 1, pos, acc =>
      match fuel with
      | 0 => none
      | f + 1 =>
        match parseJValFuel a f pos with
        | none => none
        | some (jv, pos') => parseJArrFuel a f rem pos' (acc.push jv)

def jAsInt : JVal → Option Int
  | .num v => some v
  | _ => none

def jAsNat (jv : JVal) : Option Nat :=
  match jAsInt jv with
  | some v => if 0 ≤ v then some v.toNat else none
  | none => none

def jAsArr : JVal → Option (Array JVal)
  | .arr xs => some xs
  | _ => none

def jAsIntArr (jv : JVal) : Option (Array Int) := do
  let xs ← jAsArr jv
  xs.mapM jAsInt

def jAsNatArr (jv : JVal) : Option (Array Nat) := do
  let xs ← jAsArr jv
  xs.mapM jAsNat

structure K4DonorSpec where
  ptMode : Nat
  B : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  gMax : Nat
  gLpMax : Nat
  s1gMax : Nat
  degCap : Nat
  fHi : Nat
  degDMin : Nat
  degDMax : Nat
  maxD4 : Int
  twoD4AdjGe8 : Nat
  maxC2 : Nat
  maxMp : Nat
  etp : Nat
  ees : Nat
  e2tp : Nat
  e2es : Nat
  useIc : Nat
  kOff : Int
  icLe : Nat
  ooCutSep : Nat
  no00 : Nat
  mTauMode : Nat
  gThrPrice : Nat
  factoredC6 : Nat
  allowS1 : Nat
  L : Int
  cp : Int
  pArr : Array Int
  lxArr : Array Int
  leArr : Array Int
  p1Arr : Array Int
  p2Arr : Array Int
  deriving Inhabited

structure K4RawSlice where
  pid : Nat
  B : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  gMax : Nat
  gLpMax : Nat
  s1gMax : Nat
  degCap : Nat
  degDMin : Nat
  degDMax : Nat
  maxD4 : Int
  twoD4AdjGe8 : Nat
  reg : Nat
  allowS1 : Nat
  sMin : Nat
  exactS : Nat
  maxC2 : Nat
  maxMp : Nat
  exactC2 : Nat
  fLo : Nat
  fHi : Nat
  brGuard : Nat
  useN3 : Nat
  etp : Nat
  ees : Nat
  e2tp : Nat
  e2es : Nat
  useIc : Nat
  kOff : Int
  icLe : Nat
  ooCutSep : Nat
  no00 : Nat
  mTauMode : Nat
  gThrPrice : Nat
  factoredC6 : Nat
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  dCoreArr : Array Int
  M : Int
  mAlphaArr : Array Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  nu : Int
  X : Array Int
  Y : Array Int
  Z : Array Int
  exclCore : Array (Array Nat)
  deriving Inhabited

structure K4RawBundle where
  kind : Nat
  nTarget : Nat
  uNum : Int
  uDen : Int
  den : Int
  denF : Int
  donors : Array K4DonorSpec
  slices : Array K4RawSlice
  deriving Inhabited

def decodeDonorSpec (jv : JVal) : Option K4DonorSpec := do
  let xs ← jAsArr jv
  if xs.size < 10 then none else
  let ptMode ← jAsNat xs[0]!
  let ds ← jAsIntArr xs[1]!
  if ds.size != 30 then none else
  let L ← jAsInt xs[2]!
  let cp ← jAsInt xs[3]!
  let pArr ← jAsIntArr xs[5]!
  let lxArr ← jAsIntArr xs[6]!
  let leArr ← jAsIntArr xs[7]!
  let p1Arr ← jAsIntArr xs[8]!
  let p2Arr ← jAsIntArr xs[9]!
  some {
    ptMode,
    B := ds[0]!.toNat, K := ds[1]!.toNat, d := ds[2]!.toNat, e1 := ds[3]!.toNat,
    a := ds[4]!.toNat, e2 := ds[5]!.toNat, gMax := ds[6]!.toNat, gLpMax := ds[7]!.toNat,
    s1gMax := ds[8]!.toNat, degCap := ds[9]!.toNat, fHi := ds[10]!.toNat,
    degDMin := ds[11]!.toNat, degDMax := ds[12]!.toNat, maxD4 := ds[13]!,
    twoD4AdjGe8 := ds[14]!.toNat, maxC2 := ds[15]!.toNat, maxMp := ds[16]!.toNat,
    etp := ds[17]!.toNat, ees := ds[18]!.toNat, e2tp := ds[19]!.toNat, e2es := ds[20]!.toNat,
    useIc := ds[21]!.toNat, kOff := ds[22]!, icLe := ds[23]!.toNat,
    ooCutSep := ds[24]!.toNat, no00 := ds[25]!.toNat, mTauMode := ds[26]!.toNat,
    gThrPrice := ds[27]!.toNat, factoredC6 := ds[28]!.toNat, allowS1 := ds[29]!.toNat,
    L, cp, pArr, lxArr, leArr, p1Arr, p2Arr
  }

def decodeRawSlice (kind : Nat) (jv : JVal) : Option K4RawSlice := do
  let xs ← jAsArr jv
  if xs.size < 39 then none else
  let exclCore ←
    if kind == 102 then
      if xs.size < 40 then none else
      let ec ← jAsArr xs[39]!
      ec.mapM jAsNatArr
    else some #[]
  let fl ← jAsArr xs[38]!
  if fl.size != 21 then none else
  let dCoreArr ← jAsIntArr fl[5]!
  let mAlphaArr ← jAsIntArr fl[7]!
  let X ← jAsIntArr fl[18]!
  let Y ← jAsIntArr fl[19]!
  let Z ← jAsIntArr fl[20]!
  some {
    pid := (← jAsNat xs[0]!), B := (← jAsNat xs[1]!), K := (← jAsNat xs[2]!), d := (← jAsNat xs[3]!),
    e1 := (← jAsNat xs[4]!), a := (← jAsNat xs[5]!), e2 := (← jAsNat xs[6]!),
    gMax := (← jAsNat xs[7]!), gLpMax := (← jAsNat xs[8]!), s1gMax := (← jAsNat xs[9]!),
    degCap := (← jAsNat xs[10]!), degDMin := (← jAsNat xs[11]!), degDMax := (← jAsNat xs[12]!),
    maxD4 := (← jAsInt xs[13]!), twoD4AdjGe8 := (← jAsNat xs[14]!),
    reg := (← jAsNat xs[15]!), allowS1 := (← jAsNat xs[16]!), sMin := (← jAsNat xs[17]!),
    exactS := (← jAsNat xs[18]!), maxC2 := (← jAsNat xs[19]!), maxMp := (← jAsNat xs[20]!),
    exactC2 := (← jAsNat xs[21]!), fLo := (← jAsNat xs[22]!), fHi := (← jAsNat xs[23]!),
    brGuard := (← jAsNat xs[24]!), useN3 := (← jAsNat xs[25]!),
    etp := (← jAsNat xs[26]!), ees := (← jAsNat xs[27]!), e2tp := (← jAsNat xs[28]!), e2es := (← jAsNat xs[29]!),
    useIc := (← jAsNat xs[30]!), kOff := (← jAsInt xs[31]!), icLe := (← jAsNat xs[32]!),
    ooCutSep := (← jAsNat xs[33]!), no00 := (← jAsNat xs[34]!), mTauMode := (← jAsNat xs[35]!),
    gThrPrice := (← jAsNat xs[36]!), factoredC6 := (← jAsNat xs[37]!),
    A := (← jAsInt fl[0]!), Bp := (← jAsInt fl[1]!), Cs := (← jAsInt fl[2]!),
    Fd := (← jAsInt fl[3]!), Dd := (← jAsInt fl[4]!), dCoreArr,
    M := (← jAsInt fl[6]!), mAlphaArr, Leaf := (← jAsInt fl[8]!),
    Me2 := (← jAsInt fl[9]!), M2 := (← jAsInt fl[10]!),
    lamEar := (← jAsInt fl[11]!), lamG := (← jAsInt fl[12]!),
    mu2Lo := (← jAsInt fl[13]!), mu2Hi := (← jAsInt fl[14]!),
    mu3Lo := (← jAsInt fl[15]!), mu3Hi := (← jAsInt fl[16]!),
    nu := (← jAsInt fl[17]!), X, Y, Z, exclCore
  }

def decodeK4RawBundle (data : Array Int) : Option K4RawBundle := do
  let (jv, pos) ← parseJValFuel data (data.size + 1) 0
  if pos != data.size then none else
  let xs ← jAsArr jv
  if xs.size != 8 then none else
  let kind ← jAsNat xs[0]!
  let nTarget ← jAsNat xs[1]!
  let uNum ← jAsInt xs[2]!
  let uDen ← jAsInt xs[3]!
  let den ← jAsInt xs[4]!
  let denF ← jAsInt xs[5]!
  let ptsJ ← jAsArr xs[6]!
  let slsJ ← jAsArr xs[7]!
  let donors ← ptsJ.mapM decodeDonorSpec
  let slices ← slsJ.mapM (decodeRawSlice kind)
  some { kind, nTarget, uNum, uDen, den, denF, donors, slices }

def decodeK4KindNat : Nat → Option K4Kind
  | 101 => some .v4f
  | 102 => some .v5Excl
  | 103 => some .v4fCm4
  | _ => none

def decodeExclCoreTuples (d : Nat) (excl : Array (Array Nat)) : List IntCoreTuple :=
  let cat := opCoreCatalog d
  excl.toList.filterMap fun e =>
    if e.size == 1 + d then
      let gk := e.getD 0 999
      if h : gk < cat.size then
        let g := cat[gk]
        some { graphId := gk, degs := e.extract 1 e.size, branches := g.bVec, dddFaces := g.ddd.size }
      else none
    else none

/-- Check that a decoded raw slice header matches a 13-axis `DomainBox` without
materializing any edges or potentials. -/
def checkRawSliceMatchesBox (bun : K4RawBundle) (sl : K4RawSlice) (box : DomainBox)
    (bFullOverride : Option Nat := none) : Bool :=
  match decodeK4KindNat bun.kind with
  | none => false
  | some knd =>
    let bFull := bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0))
    box.m == IntInterval.point (bun.nTarget : Int) &&
    box.B == IntInterval.point (bFull : Int) &&
    box.K == IntInterval.point ((sl.K + sl.a : Nat) : Int) &&
    box.d == IntInterval.point (sl.d : Int) &&
    (match knd with
     | .v4fCm4 =>
         box.e1.lo == (sl.e1 : Int) &&
         box.e1.hi ≤ (sl.e1 + 1 : Int)
     | _ => box.e1 == IntInterval.point (sl.e1 : Int)) &&
    box.e2 == IntInterval.point (sl.e2 : Int) &&
    box.a == IntInterval.point (sl.a : Int) &&
    (sl.fLo : Int) ≤ box.f.lo && box.f.hi ≤ (sl.fHi : Int) &&
    (if sl.maxC2 == 1 then box.c2.hi ≤ 1 else box.c2.hi ≤ 0) &&
    (sl.sMin : Int) ≤ box.c1.lo &&
    (if sl.exactS == 1 then box.c1 == IntInterval.point 1 else true) &&
    (if !(sl.allowS1 == 1) then box.c1.hi ≤ 0 else true) &&
    (if 0 < sl.gThrPrice then
       (sl.gThrPrice : Int) ≤ box.gCore.lo ||
       (1 ≤ box.c1.lo && (sl.gThrPrice : Int) ≤ box.gTip.lo)
     else true)

/-! ### Section 3B: Automaton Builders, Donor Maps, Used-Key Collector & Verified Shard K2 Cache -/

/-- Exact `N = 30` scale fraction check `uNum / uDen = 218039432 / 10^9 = upperRadius`. -/
@[inline] def checkU30Scale (uNum uDen : Int) : Bool :=
  0 < uNum && 0 < uDen && uNum * 1000000000 == uDen * 218039432

theorem atScaleU30_of_checkU30Scale {uNum uDen : Int} (h : checkU30Scale uNum uDen = true)
    (sp : BoundarySpec) (hq1 : sp.qNum = uDen) (hq2 : sp.qDen = uNum) :
    AtScaleU30 sp := by
  unfold checkU30Scale at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨huNumPos, huDenPos⟩, hcross⟩
  unfold AtScaleU30
  rw [hq1, hq2, Q0_eq_u30_frac]
  have hNumNe : (uNum : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt huNumPos)
  have hCrossR : (uNum : ℝ) * (1000000000 : ℝ) = (uDen : ℝ) * (218039432 : ℝ) := by
    exact_mod_cast hcross
  have h218Ne : (218039432 : ℝ) ≠ 0 := by norm_num
  rw [div_eq_div_iff hNumNe h218Ne]
  linarith

/-- Full parameter bundle controlling the canonical K4 boundary-corridor automaton. -/
structure AutoParams where
  B : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  gMax : Nat
  gLpMax : Nat
  s1gMax : Nat
  degCap : Nat
  reg : Nat
  allowS1 : Nat
  fLo : Nat
  fHi : Nat
  degDMin : Nat
  degDMax : Nat
  maxD4 : Int
  twoD4AdjGe8 : Nat
  maxC2 : Nat
  maxMp : Nat
  etp : Nat
  ees : Nat
  e2tp : Nat
  e2es : Nat
  useIc : Nat
  kOff : Int
  icLe : Nat
  ooCutSep : Nat
  no00 : Nat
  mTauMode : Nat
  gThrPrice : Nat
  factoredC6 : Nat
  exclCore : Array (Array Nat)
  pruneD1 : Bool
  deriving Inhabited

/-- Shell-site DP signature `(isLp, xb, g, gL, gR)` with automatic `LawfulBEq`. -/
structure DPState where
  isLp : Bool
  xb : Nat
  g : Nat
  gL : Nat
  gR : Nat
  deriving DecidableEq, Hashable, Inhabited

@[inline] def DPState.toShellSig (s : DPState) : K4ShellSig :=
  { isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR }

@[inline] def DPState.ofShellSig (s : K4ShellSig) : DPState :=
  { isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR }

theorem DPState.ofShellSig_toShellSig (s : DPState) :
    DPState.ofShellSig s.toShellSig = s := by
  cases s; rfl

theorem DPState.toShellSig_ofShellSig (s : K4ShellSig) :
    (DPState.ofShellSig s).toShellSig = s := by
  cases s; rfl

@[inline] def DPState.sv (s : DPState) : VKey :=
  if s.isLp then mkV1 tS_LP (min s.xb 1)
  else mkV2 tS (min s.xb 1) (min s.g 2)

@[inline] def DPState.svStd (s : DPState) : VKey :=
  mkV2 tS (min s.xb 1) s.g

@[inline] def DPState.gbL (s : DPState) : Nat :=
  if s.isLp then (if s.gL == 0 then 3 else 1)
  else (if s.g == 0 then 0 else 1)

@[inline] def DPState.gbR (s : DPState) : Nat :=
  if s.isLp then (if s.gR == 0 then 3 else 1)
  else (if s.g == 0 then 0 else 1)

@[inline] def DPState.gbStd (s : DPState) : Nat := min s.g 2

theorem DPState.toShellSig_fanBlocks (s : DPState) :
    s.toShellSig.fanBlocks = if s.isLp then 1 + s.gL + s.gR else s.g := rfl

theorem DPState.toShellSig_leafCount (s : DPState) :
    s.toShellSig.leafCount = if s.isLp then 1 else 0 := rfl

theorem DPState.toShellSig_gbL (a : Nat) (s : DPState) :
    s.toShellSig.gbL a = if a == 1 then s.gbL else s.gbStd := rfl

theorem DPState.toShellSig_gbR (a : Nat) (s : DPState) :
    s.toShellSig.gbR a = if a == 1 then s.gbR else s.gbStd := rfl

@[inline] def oSharedLp (gbL gbR : Nat) : VKey :=
  if gbL == 0 || gbR == 0 then mkV0 tO5
  else if gbR == 3 then mkV0 tO_LA
  else if gbL == 3 then mkV0 tO_LD
  else mkV0 tO4

@[inline] def oSharedStd (gbL gbR : Nat) : VKey :=
  if gbL == 0 || gbR == 0 then mkV0 tO5
  else mkV2 tO4 (if gbL ≥ 2 then 1 else 0) (if gbR ≥ 2 then 1 else 0)

@[inline] def o3Std (g pos : Nat) : VKey :=
  if g == 2 then mkV2 tO3 2 0
  else mkV2 tO3 g (if pos == 0 then 0 else if pos == g - 2 then 2 else 1)

@[inline] def ssKeyStd (s1 s2 : DPState) : EKey :=
  mkE2 tSS (.int (min s1.xb 1)) (.int (min s2.xb 1))

@[inline] def ssKeyLp (s1 s2 : DPState) : EKey :=
  if s1.isLp || s2.isLp then
    mkE2 tSS_LP (.int (if s1.isLp then 1 else 0)) (.int (if s2.isLp then 1 else 0))
  else mkE0 tSS

@[inline] def sdKeyStd (tag : Nat) (tau : VKey) : EKey := mkE1 tag (.vtx tau)

@[inline] def sdKeyLp (s : DPState) (tau : VKey) : EKey :=
  mkE1 (if s.isLp then tSD_LP else tSD) (.vtx tau)

@[inline] def soKeyStd (tag : Nat) (g : Nat) (ol : VKey) : EKey :=
  mkE2 tag (.int g) (.vtx ol)

@[inline] def soKeyLp (s : DPState) (isRight : Bool) (ol : VKey) : EKey :=
  let tg :=
    if s.isLp then
      if !isRight then (if s.gL == 0 then tSO_LP_A else tSO_L)
      else (if s.gR == 0 then tSO_LP_D else tSO_R)
    else if s.g == 0 then tSO_ss
    else if isRight then tSO_R else tSO_L
  mkE1 tg (.vtx ol)

@[inline] def mkOO (oa ob : VKey) : EKey := mkE2 tOO (.vtx oa) (.vtx ob)
@[inline] def mkOOLad (oa ob : VKey) : EKey := mkE2 tOO_LAD (.vtx oa) (.vtx ob)

@[inline] def newOOEk (old : EKey) (ck ooCutSep : Nat) (ci cj : Int) : EKey :=
  if ooCutSep == 0 || old.tag != tOO then old
  else if ck == 1 then { old with tag := tOO_CUT }
  else if ck == 2 then { old with tag := tOO_CUT2 }
  else if ooCutSep ≥ 2 && (ci != 0 || cj != 0) then { old with tag := tOO_ADJ }
  else old

def renameOOInSOO (fk : FKey) (old newE : EKey) : FKey :=
  let rc (c : FCorner) : FCorner :=
    if c.e == some old then { c with e := some newE } else c
  canonFKey tSOO (rc fk.c0) (rc fk.c1) (rc fk.c2)

/-- Boundary cut-pattern descriptor for an outer-fan transition. -/
structure CutPat where
  pL : Nat × Nat
  pR : Nat × Nat
  nc1 : Nat
  nc2 : Nat
  specs : Array (Nat × Int × Int)
  deriving DecidableEq, Inhabited

def buildCutSpecs (bits : Array Nat) (kinds : Array Nat) (bPrev bNext : Nat) :
    Array (Nat × Int × Int) :=
  let g := kinds.size
  Array.ofFn fun i : Fin g =>
    let bp : Int := ((if i.val == 0 then bPrev else bits.getD (i.val - 1) 0 : Nat) : Int)
    let be : Int := ((bits.getD i.val 0 : Nat) : Int)
    let bn : Int := ((if i.val + 1 == g then bNext else bits.getD (i.val + 1) 0 : Nat) : Int)
    (kinds.getD i.val 0, be - bp, be - bn)

@[inline] def cutPairToPair (p : K4CutPair) : Nat × Nat :=
  (if p.1 then 1 else 0, if p.2 then 1 else 0)

@[inline] def pairToCutPair (p : Nat × Nat) : K4CutPair :=
  (p.1 == 1, p.2 == 1)

theorem pairToCutPair_cutPairToPair (p : K4CutPair) :
    pairToCutPair (cutPairToPair p) = p := by
  cases p with | mk a b => cases a <;> cases b <;> rfl

def getPairs (e1 e2 a : Nat) : Array (Nat × Nat) :=
  if e1 == 0 && e2 == 0 then
    if a == 1 then #[(0, 0), (0, 1), (1, 0)] else #[(0, 0)]
  else if e1 + e2 == 1 then
    if a == 1 then #[(0, 0), (0, 1), (1, 0), (1, 1)] else #[(0, 0), (0, 1), (1, 0)]
  else #[(0, 0), (0, 1), (1, 0), (1, 1)]

def pairIdxOfAux (pairs : Array (Nat × Nat)) (p : Nat × Nat) (i : Nat) : Nat :=
  if h : i < pairs.size then if pairs[i] == p then i else pairIdxOfAux pairs p (i + 1)
  else 0
termination_by pairs.size - i

@[inline] def pairIdxOf (pairs : Array (Nat × Nat)) (p : Nat × Nat) : Nat :=
  pairIdxOfAux pairs p 0

private theorem pairIdxOfAux_lt {pairs : Array (Nat × Nat)} {p : Nat × Nat} {i : Nat}
    (hpos : 0 < pairs.size) : pairIdxOfAux pairs p i < pairs.size := by
  unfold pairIdxOfAux
  split_ifs with h1 h2
  · exact h1
  · exact pairIdxOfAux_lt hpos
  · exact hpos
termination_by pairs.size - i

theorem getPairs_size_pos (e1 e2 a : Nat) : 0 < (getPairs e1 e2 a).size := by
  unfold getPairs
  split_ifs <;> decide

theorem pairIdxOf_lt (e1 e2 a : Nat) (p : Nat × Nat) :
    pairIdxOf (getPairs e1 e2 a) p < (getPairs e1 e2 a).size :=
  pairIdxOfAux_lt (getPairs_size_pos e1 e2 a)

def expandNormPatsAux (g e1 e2 : Nat) (singleMode pureLeaf : Bool) (idx c1 c2 : Nat)
    (chosen : Array Nat) (acc : Array CutPat) : Array CutPat :=
  if idx < g then
    let acc0 := expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) c1 c2 (chosen.push 0) acc
    let acc1 :=
      if !pureLeaf && c1 < e1 then
        expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) (c1 + 1) c2 (chosen.push 1) acc0
      else acc0
    if !pureLeaf && c2 < e2 then
      expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) c1 (c2 + 1) (chosen.push 2) acc1
    else acc1
  else
    let bits := chosen.map fun k => if k > 0 then 1 else 0
    let b0 := bits.getD 0 0
    let bl := bits.getD (g - 1) 0
    let cTot := c1 + c2
    #[0, 1].foldl (init := acc) fun acc1 bp =>
      if singleMode && bp == 1 && 1 ≤ cTot then acc1
      else
        #[0, 1].foldl (init := acc1) fun acc2 bn =>
          if singleMode && bn == 1 && (bp == 1 || 1 ≤ cTot) then acc2
          else if singleMode && ((bp == 1 && b0 == 1) || (bl == 1 && bn == 1)) then acc2
          else
            acc2.push ⟨(bp, b0), (bl, bn), c1, c2, buildCutSpecs bits chosen bp bn⟩
termination_by g - idx

def expandNormPats (g e1 e2 a : Nat) : Array CutPat :=
  let pairs := getPairs e1 e2 a
  if g == 0 then
    let validP := if e1 + e2 == 1 && a == 0 then #[(0, 0), (0, 1), (1, 0)] else pairs
    validP.map fun p => ⟨p, p, 0, 0, #[]⟩
  else if e1 == 0 && e2 == 0 && a == 0 then
    #[⟨(0, 0), (0, 0), 0, 0, Array.replicate g (0, 0, 0)⟩]
  else
    let singleMode := (e1 + e2 == 1 && a == 0)
    let pureLeaf := (e1 == 0 && e2 == 0)
    expandNormPatsAux g e1 e2 singleMode pureLeaf 0 0 0 #[] #[]

def expandLpPatsAux (gL gR e1 e2 : Nat) (idx c1 c2 : Nat) (chosen : Array Nat)
    (acc : Array CutPat) : Array CutPat :=
  if idx < gL + gR then
    let acc0 := expandLpPatsAux gL gR e1 e2 (idx + 1) c1 c2 (chosen.push 0) acc
    let acc1 :=
      if c1 < e1 then expandLpPatsAux gL gR e1 e2 (idx + 1) (c1 + 1) c2 (chosen.push 1) acc0
      else acc0
    if c2 < e2 then expandLpPatsAux gL gR e1 e2 (idx + 1) c1 (c2 + 1) (chosen.push 2) acc1
    else acc1
  else
    let lCh := chosen.extract 0 gL
    let rCh := chosen.extract gL (gL + gR)
    let allK := (lCh.push 1) ++ rCh
    let allBitsMid := allK.map fun k => if k > 0 then 1 else 0
    let b0 := allBitsMid.getD 0 1
    let bl := allBitsMid.getD (allBitsMid.size - 1) 1
    let validB := if e1 + e2 ≥ 1 then #[0, 1] else #[0]
    validB.foldl (init := acc) fun acc1 bp =>
      validB.foldl (init := acc1) fun acc2 bn =>
        acc2.push ⟨(bp, b0), (bl, bn), c1, c2, buildCutSpecs allBitsMid allK bp bn⟩
termination_by gL + gR - idx

def expandLpPats (gL gR e1 e2 : Nat) : Array CutPat :=
  if e1 == 0 && e2 == 0 && gL == 0 && gR == 0 then
    #[⟨(0, 1), (1, 0), 0, 0, #[(1, 1, 1)]⟩]
  else
    expandLpPatsAux gL gR e1 e2 0 0 0 #[] #[]

/-- Construct the canonical `CutPat` associated with `(cutKinds, pL, pR)`
(matching `expandNormPats` for non-leaf fans and `expandLpPats` for leaf fans). -/
def cutPatFromKinds (isLp : Bool) (gL : Nat) (cutKinds : List K4CutKind)
    (pL pR : K4CutPair) : CutPat :=
  let rawK := cutKinds.toArray.map K4CutKind.toNat
  let nc1 := (cutKinds.filter (· == .ear1)).length
  let nc2 := (cutKinds.filter (· == .quad2)).length
  let allK :=
    if isLp && gL < rawK.size then rawK.set! gL 1 else rawK
  let bits := allK.map fun k => if 0 < k then 1 else 0
  let bp := if pL.1 then 1 else 0
  let bn := if pR.2 then 1 else 0
  { pL := cutPairToPair pL, pR := cutPairToPair pR, nc1, nc2,
    specs := buildCutSpecs bits allK bp bn }

def compositions : Nat → Nat → Array (Array Nat)
  | n, 0 => if n == 0 then #[#[]] else #[]
  | n, 1 => #[#[n]]
  | n, k' + 1 =>
    (List.range (n + 1)).foldl (init := #[]) fun acc x =>
      (compositions (n - x) k').foldl (init := acc) fun a s => a.push (#[x] ++ s)
termination_by _ k => k

structure ICRow where
  fv : Nat
  gIdx : Nat
  tVec : Array Nat
  bVec : Array Nat
  mVec : Array Nat
  taus : Array VKey
  dddFs : Array FKey
  deriving Inhabited

def ICRow.toIntCoreTuple (r : ICRow) : IntCoreTuple :=
  { graphId := r.gIdx, degs := r.tVec, branches := r.bVec, dddFaces := r.fv }

def enumerateIC (p : AutoParams) (fv kCore : Nat) : Array ICRow :=
  let cat := opCoreCatalog p.d
  let exclKeys : Array (Array Nat) := p.exclCore
  let hasExcl (gk : Nat) (tv : Array Nat) : Bool :=
    exclKeys.any fun e => e.size == 1 + p.d && e.getD 0 999 == gk && e.extract 1 e.size == tv
  (List.range cat.size).foldl (init := #[]) fun out gIdx =>
    let g := cat.getD gIdx default
    if g.ddd.size != fv then out
    else
      let baseV := Array.ofFn fun i : Fin p.d => 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0
      let minT := Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0
      let badMax := p.degDMax > 0 && (List.range p.d).any fun i => baseV.getD i 0 > p.degDMax
      let minSum := minT.foldl (· + ·) 0
      if badMax || kCore < minSum then out
      else
        let rem := kCore - minSum
        let deltas := compositions rem p.d
        let (_, out') := deltas.foldl
            (init := (FastSet.empty (deltas.size + 4) (K := Array Nat), out)) fun (seen, acc) delta =>
          let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
          let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
          let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
          let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
          let okD4 := p.maxD4 < 0 || (d4Cnt : Int) ≤ p.maxD4
          let okAdj :=
            p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
            allIdx p.d fun i =>
              if mRaw.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4
              else true
          if !(okMax && okD4 && okAdj) then (seen, acc)
          else
            let canon := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.canonAutVec g.auts tVec
            if seen.map.contains canon then (seen, acc)
            else
              let seen' := seen.add canon
              if hasExcl gIdx canon then (seen', acc)
              else
                let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                let taus := mVec.map fun mv => mkV1 tD (min mv p.degCap)
                let dddFs := g.ddd.map fun (u, v, w) =>
                  canonFKey tDDD ⟨taus.getD u default, none, 0⟩
                    ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                (seen', acc.push ⟨fv, gIdx, canon, g.bVec, mVec, taus, dddFs⟩)
        out'

def legalTbrTuples (d K degCap fHi : Nat) : Array (VKey × Nat × Nat × Nat) :=
  let out0 : Array (VKey × Nat × Nat × Nat) :=
    if fHi ≥ 4 then
      let hi := min d (fHi + 1)
      (List.range (if 4 < hi then hi - 4 else 0)).foldl (init := #[]) fun acc dr =>
        let r := 4 + dr
        acc.push (mkV1 tDi r, 0, 0, r)
    else #[]
  (List.range (if 1 < d then d - 1 else 0)).foldl (init := out0) fun acc1 db =>
    let b := 1 + db
    let rHi := min (d - b) (fHi + 1)
    (List.range rHi).foldl (init := acc1) fun acc2 r =>
      (List.range (K + 1)).foldl (init := acc2) fun acc3 t =>
        let deg := t + 2 * b + r
        if deg < 4 then acc3
        else acc3.push (mkV1 tD (min deg degCap), t, b, r)

@[inline] def capTau (degCap : Nat) (t : VKey) : VKey :=
  if t.tag == tDi && t.a0 > degCap then mkV1 tDi degCap else t

def buildTauBnd (p : AutoParams) : Array VKey :=
  let lo := if p.a == 1 then (if p.d == 1 then min p.degDMin p.degCap else p.degDMin) else 4
  if p.degCap < lo then #[]
  else (List.range (p.degCap - lo + 1)).toArray.map fun di => mkV1 tD (lo + di)

def buildTauInt (p : AutoParams) : Array VKey :=
  if p.fHi < 4 then #[]
  else
    let hi := min p.d (p.fHi + 1)
    if hi ≤ 4 then #[]
    else
      let raw := (List.range (hi - 4)).toArray.map fun dr => mkV1 tDi (4 + dr)
      let cap := p.a == 1 || p.e1 > 0 || p.e2 > 0 || p.degDMin > 4 || raw.any (fun t => t.a0 > p.degCap)
      if !cap then raw
      else
        let s := raw.foldl (init := FastSet.empty raw.size) fun st t => st.add (capTau p.degCap t)
        s.toSorted cmpVKey

def buildSigmas (p : AutoParams) : Array DPState :=
  let xbs : Array Nat := if p.a == 1 && p.d == 2 then #[0, 1] else #[0, 1, 2]
  let n0 := xbs.foldl (init := #[]) fun acc1 xb =>
    (List.range (p.gMax + 1)).foldl (init := acc1) fun acc2 g =>
      acc2.push ⟨false, xb, g, 0, 0⟩
  if p.a == 0 then n0
  else
    xbs.foldl (init := n0) fun acc1 xb =>
      (List.range (p.gLpMax + 1)).foldl (init := acc1) fun acc2 gL =>
        (List.range (p.gLpMax + 1 - gL)).foldl (init := acc2) fun acc3 gR =>
          acc3.push ⟨true, xb, 0, gL, gR⟩

def buildGbs (p : AutoParams) : Array Nat :=
  if p.a == 1 then #[0, 1, 3] else #[0, 1, 2]

def activeTausOf (p : AutoParams) : Array VKey :=
  let isD1Prune := p.d == 1 && p.pruneD1
  if !isD1Prune then buildTauBnd p
  else
    let loK := p.degDMin
    let hiK := if p.degDMax > 0 then p.degDMax else min p.K p.degCap
    let s := (List.range (hiK - loK + 1)).foldl (init := FastSet.empty 16) fun acc dt =>
      acc.add (mkV1 tD (min (loK + dt) p.degCap))
    s.toSorted cmpVKey

def isActiveTau (p : AutoParams) (activeTaus : Array VKey) (t : VKey) : Bool :=
  if !(p.d == 1 && p.pruneD1) then true else activeTaus.any (· == t)

def tauAllOf (p : AutoParams) : Array VKey :=
  if p.d == 1 && p.pruneD1 then activeTausOf p
  else buildTauBnd p ++ buildTauInt p

def sooFanStd (sv : VKey) (sig : DPState) (gbP gbN : Nat) (ekL ekR : EKey)
    (inFn : VKey → EKey) : Array FKey × Array BBase :=
  let g := sig.g
  if g == 0 then (#[], #[])
  else
    let oL := oSharedStd gbP (min g 2)
    let oR := oSharedStd (min g 2) gbN
    let oSeq := (#[oL] ++ (List.range (g - 1)).toArray.map (o3Std g)).push oR
    let fs := Array.ofFn fun i : Fin g =>
      let oa := oSeq.getD i.val default
      let ob := oSeq.getD (i.val + 1) default
      let eka := if i.val == 0 then ekL else inFn oa
      let ekb := if i.val + 1 == g then ekR else inFn ob
      canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
    let bs := Array.ofFn fun i : Fin g =>
      let oa := oSeq.getD i.val default
      let ob := oSeq.getD (i.val + 1) default
      ⟨oa, ob, mkOO oa ob, false, 0⟩
    (fs, bs)

def sooFanLp (sig : DPState) (gbP gbN : Nat) :
    Array FKey × Array BBase × Option BBase × Array BBase :=
  let sv := sig.sv
  if !sig.isLp then
    let g := sig.g
    if g == 0 then (#[], #[], none, #[])
    else
      let gbi := 1
      let oL := oSharedLp gbP gbi
      let oR := oSharedLp gbi gbN
      let oSeq := (#[oL] ++ Array.replicate (g - 1) (mkV0 tO3)).push oR
      let fs := Array.ofFn fun i : Fin g =>
        let oa := oSeq.getD i.val default
        let ob := oSeq.getD (i.val + 1) default
        let eka := mkE1 (if i.val == 0 then tSO_L else tSO_in) (.vtx oa)
        let ekb := mkE1 (if i.val + 1 == g then tSO_R else tSO_in) (.vtx ob)
        canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
      let bs := Array.ofFn fun i : Fin g =>
        let oa := oSeq.getD i.val default
        let ob := oSeq.getD (i.val + 1) default
        ⟨oa, ob, mkOO oa ob, true, 0⟩
      (fs, bs, none, #[])
  else
    let gL := sig.gL
    let gR := sig.gR
    let oA := if gL == 0 then oSharedLp gbP 3 else mkV0 tO_LA
    let oD := if gR == 0 then oSharedLp 3 gbN else mkV0 tO_LD
    let ekPA := mkE1 tSO_LP_A (.vtx oA)
    let ekPD := mkE1 tSO_LP_D (.vtx oD)
    let ekAD := mkOOLad oA oD
    let fPad : FKey := ⟨tPAD, ⟨sv, some ekAD, 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
    let bPad : BBase := ⟨oA, oD, ekAD, true, 1⟩
    let (fsL, bsL) :=
      if gL == 0 then (#[], #[])
      else
        let oSeqL := (#[oSharedLp gbP 1] ++ Array.replicate (gL - 1) (mkV0 tO3)).push oA
        let f := Array.ofFn fun i : Fin gL =>
          let oa := oSeqL.getD i.val default
          let ob := oSeqL.getD (i.val + 1) default
          let eka := mkE1 (if i.val == 0 then tSO_L else tSO_in) (.vtx oa)
          let ekb := if i.val + 1 == gL then ekPA else mkE1 tSO_in (.vtx ob)
          canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
        let b := Array.ofFn fun i : Fin gL =>
          let oa := oSeqL.getD i.val default
          let ob := oSeqL.getD (i.val + 1) default
          ⟨oa, ob, mkOO oa ob, true, 0⟩
        (f, b)
    let (fsR, bsR) :=
      if gR == 0 then (#[], #[])
      else
        let oSeqR := (#[oD] ++ Array.replicate (gR - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)
        let f := Array.ofFn fun i : Fin gR =>
          let oa := oSeqR.getD i.val default
          let ob := oSeqR.getD (i.val + 1) default
          let eka := if i.val == 0 then ekPD else mkE1 tSO_in (.vtx oa)
          let ekb := mkE1 (if i.val + 1 == gR then tSO_R else tSO_in) (.vtx ob)
          canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
        let b := Array.ofFn fun i : Fin gR =>
          let oa := oSeqR.getD i.val default
          let ob := oSeqR.getD (i.val + 1) default
          ⟨oa, ob, mkOO oa ob, true, 0⟩
        (f, b)
    ((fsL.push fPad) ++ fsR, bsL, some bPad, bsR)

@[inline] def mkSDDFace (p : AutoParams) (sig : DPState) (tL tR : VKey) (tagL tagR : Nat) : FKey :=
  if p.a == 1 then
    let ekDD := mkE2 tDD
      (.vtx (if cmpVKey tL tR == .gt then tR else tL))
      (.vtx (if cmpVKey tL tR == .gt then tL else tR))
    let sgnDD : Int := if tL == tR then 0 else if cmpVKey tL tR == .lt then 1 else -1
    canonFKey tSDD ⟨sig.sv, some ekDD, sgnDD⟩ ⟨tL, some (sdKeyLp sig tR), 1⟩ ⟨tR, some (sdKeyLp sig tL), -1⟩
  else
    canonFKey tSDD ⟨sig.svStd, none, 0⟩ ⟨tR, some (sdKeyStd tagL tL), -1⟩ ⟨tL, some (sdKeyStd tagR tR), 1⟩

@[inline] def mkSSOFace (p : AutoParams) (s1 s2 : DPState) (gb1R gb2L : Nat) : FKey :=
  if p.a == 1 then
    let oM := oSharedLp gb1R gb2L
    let ekSS := ssKeyLp s1 s2
    canonFKey tSSO ⟨s1.sv, some (soKeyLp s2 false oM), -1⟩ ⟨oM, some ekSS, -1⟩ ⟨s2.sv, some (soKeyLp s1 true oM), 1⟩
  else
    let oR := oSharedStd gb1R gb2L
    let ekSS := ssKeyStd s1 s2
    let e1 := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g oR
    let e2 := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g oR
    canonFKey tSSO ⟨s1.svStd, some e2, -1⟩ ⟨oR, some ekSS, -1⟩ ⟨s2.svStd, some e1, 1⟩

@[inline] def mkDSSFace (p : AutoParams) (s1 s2 : DPState) (tau : VKey) (ekSS : EKey) : FKey :=
  if p.a == 1 then
    canonFKey tDSS ⟨s1.sv, some (sdKeyLp s2 tau), 1⟩ ⟨s2.sv, some (sdKeyLp s1 tau), -1⟩ ⟨tau, some ekSS, 1⟩
  else
    let e1 := sdKeyStd (if s1.xb == 0 then tSD_0 else tSD_R) tau
    let e2 := sdKeyStd (if s2.xb == 0 then tSD_0 else tSD_L) tau
    canonFKey tDSS ⟨s1.svStd, some e2, 1⟩ ⟨s2.svStd, some e1, -1⟩ ⟨tau, some ekSS, 1⟩

@[inline] def mkDDDFace (a : Nat) (t0 t1 t2 : VKey) : FKey :=
  if a == 1 then
    let mkDD (x y : VKey) : Option EKey × Int :=
      let lo := if cmpVKey x y == .gt then y else x
      let hi := if cmpVKey x y == .gt then x else y
      (some (mkE2 tDD (.vtx lo) (.vtx hi)),
        if x == y then 0 else if cmpVKey x y == .lt then 1 else -1)
    let (e0, s0) := mkDD t1 t2
    let (e1, s1) := mkDD t2 t0
    let (e2, s2) := mkDD t0 t1
    canonFKey tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
  else
    canonFKey tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩

structure Ear2Shape where
  svT : VKey
  svM : VKey
  fsBase : Array FKey
  bsBase : Array BBase
  ga1 : Nat
  gb2 : Nat
  ekRoot : EKey
  deriving Inhabited

def buildEar2Shape (p : AutoParams) (s1 s2 : DPState) (kindTag gT gM : Nat) : Ear2Shape :=
  let sv1 := s1.svStd; let gb1 := s1.gbStd; let xb1b := min s1.xb 1
  let sv2 := s2.svStd; let gb2 := s2.gbStd; let xb2b := min s2.xb 1
  let sT : DPState := ⟨false, 0, gT, 0, 0⟩
  let sM : DPState := ⟨false, 0, gM, 0, 0⟩
  let svT := if p.e2tp == 1 then mkV1 tS_EAR2_T gT else sT.svStd
  let svM := if p.e2tp == 1 then mkV1 tS_EAR2_M gM else sM.svStd
  let gbT := min gT 2; let gbM := min gM 2
  let ekRootShared := ssKeyStd s1 s2
  let ekRoot :=
    if p.e2es == 0 then ekRootShared
    else if p.e2es == 1 then mkE0 tSS_EAR2_ROOT
    else mkE5 tSS_EAR2_ROOT (.int gT) (.int gM) (.tag kindTag) (.int xb1b) (.int xb2b)
  let ekMid :=
    if p.e2es == 0 then mkE1 tSS_p2 (.tag kindTag)
    else if p.e2es == 1 then mkE0 tSS_EAR2_MID
    else mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag kindTag)
  if kindTag == t2L then
    let o1 := oSharedStd gb1 gbT; let o2 := oSharedStd gbT gbM; let o3 := oSharedStd gbM gb2
    let ek1T :=
      if p.e2es == 0 then ssKeyStd s1 sT
      else if p.e2es == 1 then mkE1 tSS_EAR2_TW (.int xb1b)
      else mkE4 tSS_EAR2_1T (.int gT) (.int gM) (.tag kindTag) (.int xb1b)
    let ekTM :=
      if p.e2es == 0 then ssKeyStd sT sM
      else if p.e2es == 1 then mkE0 tSS_EAR2_TM
      else mkE3 tSS_EAR2_TM (.int gT) (.int gM) (.tag kindTag)
    let ekM2 :=
      if p.e2es == 0 then ssKeyStd sM s2
      else if p.e2es == 1 then mkE1 tSS_EAR2_MW (.int xb2b)
      else mkE4 tSS_EAR2_M2 (.int gT) (.int gM) (.tag kindTag) (.int xb2b)
    let eTL :=
      if p.e2es == 0 then soKeyStd tSO_L gT o1
      else if p.e2es == 1 then mkE1 tSO_EAR2_TL (.vtx o1)
      else mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx o1)
    let eTR :=
      if p.e2es == 0 then soKeyStd tSO_R gT o2
      else if p.e2es == 1 then mkE1 tSO_EAR2_TR (.vtx o2)
      else mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eML :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o2
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o2)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eMR :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o3
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o3)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx o3)
    let inT := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gT ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_TIN (.vtx ol)
      else mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let inM := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gM ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_MIN (.vtx ol)
      else mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let e1R := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g o1
    let e2L := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g o3
    let f1 := canonFKey tSSS ⟨sv1, some ekM2, 1⟩ ⟨sv2, some ekMid, 1⟩ ⟨svM, some ekRoot, -1⟩
    let f2 := canonFKey tSSS ⟨sv1, some ekTM, 1⟩ ⟨svM, some ek1T, 1⟩ ⟨svT, some ekMid, -1⟩
    let sso1 := canonFKey tSSO ⟨sv1, some eTL, -1⟩ ⟨o1, some ek1T, -1⟩ ⟨svT, some e1R, 1⟩
    let sso2 := canonFKey tSSO ⟨svT, some eML, -1⟩ ⟨o2, some ekTM, -1⟩ ⟨svM, some eTR, 1⟩
    let sso3 := canonFKey tSSO ⟨svM, some e2L, -1⟩ ⟨o3, some ekM2, -1⟩ ⟨sv2, some eMR, 1⟩
    let (fT, bT) := sooFanStd svT sT gb1 gbM eTL eTR inT
    let (fM, bM) := sooFanStd svM sM gbT gb2 eML eMR inM
    ⟨svT, svM, (#[f1, f2, sso1, sso2, sso3] ++ fT) ++ fM, bT ++ bM, gbT, gbM, ekRoot⟩
  else
    let o1 := oSharedStd gb1 gbM; let o2 := oSharedStd gbM gbT; let o3 := oSharedStd gbT gb2
    let ek1M :=
      if p.e2es == 0 then ssKeyStd s1 sM
      else if p.e2es == 1 then mkE1 tSS_EAR2_MW (.int xb1b)
      else mkE4 tSS_EAR2_1M (.int gT) (.int gM) (.tag kindTag) (.int xb1b)
    let ekMT :=
      if p.e2es == 0 then ssKeyStd sM sT
      else if p.e2es == 1 then mkE0 tSS_EAR2_TM
      else mkE3 tSS_EAR2_MT (.int gT) (.int gM) (.tag kindTag)
    let ekT2 :=
      if p.e2es == 0 then ssKeyStd sT s2
      else if p.e2es == 1 then mkE1 tSS_EAR2_TW (.int xb2b)
      else mkE4 tSS_EAR2_T2 (.int gT) (.int gM) (.tag kindTag) (.int xb2b)
    let eML :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o1
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o1)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx o1)
    let eMR :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o2
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o2)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eTL :=
      if p.e2es == 0 then soKeyStd tSO_L gT o2
      else if p.e2es == 1 then mkE1 tSO_EAR2_TL (.vtx o2)
      else mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eTR :=
      if p.e2es == 0 then soKeyStd tSO_R gT o3
      else if p.e2es == 1 then mkE1 tSO_EAR2_TR (.vtx o3)
      else mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx o3)
    let inT := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gT ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_TIN (.vtx ol)
      else mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let inM := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gM ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_MIN (.vtx ol)
      else mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let e1R := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g o1
    let e2L := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g o3
    let f1 := canonFKey tSSS ⟨sv1, some ekMid, 1⟩ ⟨sv2, some ek1M, 1⟩ ⟨svM, some ekRoot, -1⟩
    let f2 := canonFKey tSSS ⟨svM, some ekT2, 1⟩ ⟨sv2, some ekMT, 1⟩ ⟨svT, some ekMid, -1⟩
    let sso1 := canonFKey tSSO ⟨sv1, some eML, -1⟩ ⟨o1, some ek1M, -1⟩ ⟨svM, some e1R, 1⟩
    let sso2 := canonFKey tSSO ⟨svM, some eTL, -1⟩ ⟨o2, some ekMT, -1⟩ ⟨svT, some eMR, 1⟩
    let sso3 := canonFKey tSSO ⟨svT, some e2L, -1⟩ ⟨o3, some ekT2, -1⟩ ⟨sv2, some eTR, 1⟩
    let (fM, bM) := sooFanStd svM sM gb1 gbT eML eMR inM
    let (fT, bT) := sooFanStd svT sT gbM gb2 eTL eTR inT
    ⟨svT, svM, (#[f1, f2, sso1, sso2, sso3] ++ fM) ++ fT, bM ++ bT, gbM, gbT, ekRoot⟩

@[inline] def orientTag : K4Ear2Orient → Nat
  | .left2L => t2L
  | .right2R => t2R

theorem buildEar2Shape_ga1_gb2 (p : AutoParams) (s1 s2 : DPState)
    (orient : K4Ear2Orient) (gT gM : Nat) :
    let sh := buildEar2Shape p s1 s2 (orientTag orient) gT gM
    sh.ga1 = orient.ga1 gT gM ∧ sh.gb2 = orient.gb2 gT gM := by
  cases orient <;> simp [orientTag, buildEar2Shape, K4Ear2Orient.ga1, K4Ear2Orient.gb2, t2L, t2R]

theorem sooFanStd_bs_size (sv : VKey) (sig : DPState) (gbP gbN : Nat) (ekL ekR : EKey)
    (inFn : VKey → EKey) :
    (sooFanStd sv sig gbP gbN ekL ekR inFn).2.size = sig.g := by
  unfold sooFanStd
  by_cases hg : sig.g = 0
  · simp [hg]
  · simp [hg]

theorem buildEar2Shape_bsBase_size (p : AutoParams) (s1 s2 : DPState) (kindTag gT gM : Nat) :
    (buildEar2Shape p s1 s2 kindTag gT gM).bsBase.size = gT + gM := by
  unfold buildEar2Shape
  by_cases hk : kindTag = t2L
  · simp [hk, sooFanStd_bs_size]
  · simp [hk, sooFanStd_bs_size, Nat.add_comm]

structure Ear1Shape where
  svT : VKey
  fsBase : Array FKey
  bsBase : Array BBase
  gbT : Nat
  ekSS : EKey
  deriving Inhabited

def buildEar1StdShape (p : AutoParams) (s1 s2 : DPState) (gT : Nat) : Ear1Shape :=
  let sv1 := s1.svStd; let gb1 := s1.gbStd
  let sv2 := s2.svStd; let gb2 := s2.gbStd
  let sT : DPState := ⟨false, 0, gT, 0, 0⟩
  let svT := if p.etp == 1 then mkV1 tS_EAR gT else sT.svStd
  let gbT := min gT 2
  let oL := oSharedStd gb1 gbT; let oR := oSharedStd gbT gb2
  let ekSS :=
    if p.ees == 1 then mkE3 tSS_EAR_ROOT (.int gT) (.int (min s1.xb 1)) (.int (min s2.xb 1))
    else ssKeyStd s1 s2
  let ekL := if p.ees == 1 then mkE2 tSS_EAR_L (.int gT) (.int (min s1.xb 1)) else ssKeyStd s1 sT
  let ekR := if p.ees == 1 then mkE2 tSS_EAR_R (.int gT) (.int (min s2.xb 1)) else ssKeyStd sT s2
  let eTL :=
    if p.ees == 1 then mkE2 tSO_EAR_TL (.int gT) (.vtx oL)
    else soKeyStd (if gT == 0 then tSO_ss else tSO_L) gT oL
  let eTR :=
    if p.ees == 1 then mkE2 (if gT == 0 then tSO_EAR_TL else tSO_EAR_TR) (.int gT) (.vtx oR)
    else soKeyStd (if gT == 0 then tSO_ss else tSO_R) gT oR
  let inFn := fun ol =>
    if p.ees == 1 then mkE2 tSO_EAR_IN (.int gT) (.vtx ol)
    else soKeyStd tSO_in gT ol
  let e1R := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g oL
  let e2L := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g oR
  let fSSS := canonFKey tSSS ⟨sv1, some ekR, 1⟩ ⟨svT, some ekSS, -1⟩ ⟨sv2, some ekL, 1⟩
  let fSSOL := canonFKey tSSO ⟨sv1, some eTL, -1⟩ ⟨oL, some ekL, -1⟩ ⟨svT, some e1R, 1⟩
  let fSSOR := canonFKey tSSO ⟨svT, some e2L, -1⟩ ⟨oR, some ekR, -1⟩ ⟨sv2, some eTR, 1⟩
  let (fFan, bFan) := sooFanStd svT sT gb1 gb2 eTL eTR inFn
  ⟨svT, #[fSSS, fSSOL, fSSOR] ++ fFan, bFan, gbT, ekSS⟩

/-- Decoded donor price-table maps for one donor specification. -/
structure DonorMaps where
  L : Int
  cp : Int
  ptMode : Nat
  pMap : FastMap VKey
  lxMap : FastMap EKey
  leMap : FastMap EKey
  p1Map : FastMap VKey
  p2Map : FastMap VKey

def touchFaceSets (fs : FKey) (vSet : FastSet VKey) (eSet : FastSet EKey) (oSet : FastSet VKey)
    (updO : Bool) : FastSet VKey × FastSet EKey × FastSet VKey :=
  let step (st : FastSet VKey × FastSet EKey × FastSet VKey) (c : FCorner) :=
    let (vs, es, os) := st
    let vs1 := vs.add c.v
    let os1 := if updO && isOVertTag c.v.tag then os.add c.v else os
    let es1 :=
      match c.e with
      | some ek => if c.sgn != 0 then es.add ek else es
      | none => es
    (vs1, es1, os1)
  step (step (step (vSet, eSet, oSet) fs.c0) fs.c1) fs.c2

def touchFaceArr (fsArr : Array FKey) (vSet : FastSet VKey) (eSet : FastSet EKey)
    (oSet : FastSet VKey) (updO : Bool) : FastSet VKey × FastSet EKey × FastSet VKey :=
  fsArr.foldl (init := (vSet, eSet, oSet)) fun (vs, es, os) f => touchFaceSets f vs es os updO

def touchBBase (b : BBase) (vSet : FastSet VKey) (eSet : FastSet EKey) (oSet : FastSet VKey)
    (updO : Bool) : FastSet VKey × FastSet EKey × FastSet VKey :=
  let vs := (vSet.add b.ou).add b.ov
  let os := if updO then (oSet.add b.ou).add b.ov else oSet
  (vs, eSet.add b.ek, os)

def buildVEOSets (p : AutoParams) : FastSet VKey × FastSet EKey × FastSet VKey :=
  let tauBnd := buildTauBnd p
  let tauInt := buildTauInt p
  let tauAll := tauBnd ++ tauInt
  let sigs := buildSigmas p
  let gbs := buildGbs p
  let isD1Prune := p.d == 1 && p.pruneD1
  let activeTaus := activeTausOf p
  let activeTau (t : VKey) : Bool := isActiveTau p activeTaus t
  let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
  let v0 : FastSet VKey := tauAll.foldl (init := FastSet.empty 128) (·.add ·)
  let o0 : FastSet VKey :=
    if p.a == 1 then
      #[mkV0 tO_LA, mkV0 tO_LD, mkV0 tO5, mkV0 tO4, mkV0 tO3].foldl (init := FastSet.empty 16) (·.add ·)
    else
      let base := #[mkV0 tO5, mkV2 tO4 0 0, mkV2 tO4 0 1, mkV2 tO4 1 0, mkV2 tO4 1 1].foldl
        (init := FastSet.empty 32) (·.add ·)
      (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl (init := base) fun st dg =>
        let g := 2 + dg
        (List.range (g - 1)).foldl (init := st) fun st2 pos => st2.add (o3Std g pos)
  let v0 := o0.items.foldl (init := v0) (·.add ·)
  let v0 := sigs.foldl (init := v0) fun st s => st.add (if p.a == 1 then s.sv else s.svStd)
  let e0 : FastSet EKey := FastSet.empty 256
  let o0 := if isD1Prune then FastSet.empty 16 else o0
  let v0 := if isD1Prune then
      tauAll.filter activeTau |>.foldl (init := FastSet.empty 64) (·.add ·)
    else if p.ooCutSep > 0 then
      o0.items.foldl (init := tauAll.foldl (init := FastSet.empty 64) (·.add ·)) (·.add ·)
    else v0
  let updO := isD1Prune
  let ooMode := p.ooCutSep
  let touchSpecOO (spBs : BBase) (ck : Nat) (ci cj : Int) (st : FastSet VKey × FastSet EKey × FastSet VKey) :=
    let ek := newOOEk spBs.ek ck ooMode ci cj
    touchBBase { spBs with ek } st.1 st.2.1 st.2.2 updO
  let touchFan (fs : Array FKey) (bs : Array BBase) (isEar1 : Bool) (st : FastSet VKey × FastSet EKey × FastSet VKey) :=
    if ooMode == 0 && !isD1Prune then
      let st1 := touchFaceArr fs st.1 st.2.1 st.2.2 updO
      bs.foldl (init := st1) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
    else
      let pats := expandNormPats bs.size p.e1 p.e2 p.a
      let off := if isEar1 then 4 else 0
      pats.foldl (init := st) fun a pat =>
        let (a', fsMut) := (List.range bs.size).foldl (init := (a, fs)) fun (aa, ff) idx =>
          let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
          let oldB := bs.getD idx default
          let nek := newOOEk oldB.ek ck ooMode ci cj
          let ff' := if nek != oldB.ek then ff.set! (off + idx) (renameOOInSOO (ff.getD (off + idx) default) oldB.ek nek) else ff
          (touchSpecOO oldB ck ci cj aa, ff')
        touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 updO
  let st := sigs.foldl (init := (v0, e0, o0)) fun st1 s =>
    if isD1Prune && s.xb != 0 then st1
    else if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then st1
    else
      gbs.foldl (init := st1) fun st2 gbP =>
        if p.a == 1 && s.isLp && gbP == 3 then st2
        else gbs.foldl (init := st2) fun st3 gbN =>
          if p.a == 1 && s.isLp && gbN == 3 then st3
          else if p.a == 1 then
            let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
            let st4 := touchFaceArr fs st3.1 st3.2.1 st3.2.2 updO
            let st5 := bsL.foldl (init := st4) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
            let st6 := match padOpt with | some bp => touchBBase bp st5.1 st5.2.1 st5.2.2 updO | none => st5
            let st7 := bsR.foldl (init := st6) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
            (st7.1.add s.sv, st7.2.1, st7.2.2)
          else
            let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
            let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
            let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
            let st4 := touchFan fs bs false st3
            (st4.1.add s.svStd, st4.2.1, st4.2.2)
  let st := if isD1Prune then st else
    sigs.foldl (init := st) fun st1 s =>
      if s.xb == 0 then st1
      else
        tauBnd.foldl (init := st1) fun st2 tL =>
          tauBnd.foldl (init := st2) fun st3 tR =>
            if s.xb == 1 then
              touchFaceSets (mkSDDFace p s tL tR tSD_L tSD_R) st3.1 st3.2.1 st3.2.2 updO
            else
              let st4 := touchFaceSets (mkSDDFace p s tL tR tSD_L tSD_M) st3.1 st3.2.1 st3.2.2 updO
              let st5 := touchFaceSets (mkSDDFace p s tL tR tSD_M tSD_M) st4.1 st4.2.1 st4.2.2 updO
              touchFaceSets (mkSDDFace p s tL tR tSD_M tSD_R) st5.1 st5.2.1 st5.2.2 updO
  let st := sigs.foldl (init := st) fun st1 s1 =>
    if isD1Prune && s1.xb != 0 then st1
    else sigs.foldl (init := st1) fun st2 s2 =>
      if isD1Prune && s2.xb != 0 then st2
      else if p.a == 1 && s1.isLp && s2.isLp then st2
      else
        let ekSS := if p.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
        let fSSO := mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)
        let hasTau := tauBnd.any activeTau
        let st3 := if hasTau then touchFaceSets fSSO st2.1 st2.2.1 st2.2.2 updO else st2
        tauBnd.foldl (init := st3) fun st4 tau =>
          if !activeTau tau then st4
          else if p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then st4
          else touchFaceSets (mkDSSFace p s1 s2 tau ekSS) st4.1 st4.2.1 st4.2.2 updO
  let st := if p.allowS1 == 0 then st else
    sigs.foldl (init := st) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else if p.a == 1 && s1.isLp && s2.isLp then st2
        else if p.a == 1 then
          let ekSS := ssKeyLp s1 s2
          let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
            let sT : DPState := ⟨false, 0, gT, 0, 0⟩
            let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
            let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
            let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
            let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
            let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
            let (fFan, bFan, _, _) := sooFanLp sT s1.gbR s2.gbL
            let sb := touchFaceArr (#[fSSS, fL, fR] ++ fFan) sa.1 sa.2.1 sa.2.2 updO
            let sc := bFan.foldl (init := sb) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
            let sd := (sc.1.add sT.sv, sc.2.1, sc.2.2)
            tauBnd.foldl (init := sd) fun se tau =>
              if !activeTau tau then se
              else touchFaceSets (mkDSSFace p s1 s2 tau ekSS) se.1 se.2.1 se.2.2 updO
          if s1.isLp || s2.isLp then st3
          else
            (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
              (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
                if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
                else
                  let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                  let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
                  let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
                  let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                  let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
                  let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
                  let (fsLf, bsL, padOpt, bsR) := sooFanLp sT s1.gbR s2.gbL
                  let sc := touchFaceArr (#[fSSS, fL, fR] ++ fsLf) sb.1 sb.2.1 sb.2.2 updO
                  let sd := bsL.foldl (init := sc) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
                  let se := match padOpt with | some bp => touchBBase bp sd.1 sd.2.1 sd.2.2 updO | none => sd
                  let sf := bsR.foldl (init := se) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
                  let sg := (sf.1.add sT.sv, sf.2.1, sf.2.2)
                  tauBnd.foldl (init := sg) fun sh tau =>
                    if !activeTau tau then sh
                    else touchFaceSets (mkDSSFace p s1 s2 tau ekSS) sh.1 sh.2.1 sh.2.2 updO
        else
          (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
            if p.reg == 0 && gT < 1 then sa
            else
              let sh := buildEar1StdShape p s1 s2 gT
              let sa1 := (sa.1.add sh.svT, sa.2.1, sa.2.2)
              let hasTau := tauBnd.any activeTau
              if !hasTau then sa1
              else
                let dss0 := mkDSSFace p s1 s2 (tauBnd.find? activeTau |>.getD (mkV1 tD 4)) sh.ekSS
                let sa2 := touchFan (#[dss0] ++ sh.fsBase) sh.bsBase true sa1
                tauBnd.foldl (init := sa2) fun sb tau =>
                  if !activeTau tau then sb
                  else touchFaceSets (mkDSSFace p s1 s2 tau sh.ekSS) sb.1 sb.2.1 sb.2.2 updO
  let st := if p.maxC2 == 0 then st else
    sigs.foldl (init := st) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else #[t2L, t2R].foldl (init := st2) fun st3 kindTag =>
          (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
            let gT := 1 + dgT
            let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
            (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
              if !(gT ≤ effMp) then st5
              else
                let sh := buildEar2Shape p s1 s2 kindTag gT gM
                let sa1 := ((st5.1.add sh.svT).add sh.svM, st5.2.1, st5.2.2)
                let sa2 := touchFaceArr sh.fsBase sa1.1 sa1.2.1 sa1.2.2 updO
                let sa3 :=
                  if ooMode == 0 then
                    sh.bsBase.foldl (init := sa2) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
                  else
                    let pats := expandNormPats sh.bsBase.size p.e1 p.e2 0
                    pats.foldl (init := sa2) fun a pat =>
                      (List.range sh.bsBase.size).foldl (init := a) fun aa idx =>
                        let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                        touchSpecOO (sh.bsBase.getD idx default) ck ci cj aa
                tauBnd.foldl (init := sa3) fun sb tau =>
                  if !activeTau tau then sb
                  else touchFaceSets (mkDSSFace p s1 s2 tau sh.ekRoot) sb.1 sb.2.1 sb.2.2 updO
  let st := if p.fHi < 1 || isD1Prune then st else
    (List.range tauAll.size).foldl (init := st) fun st1 i0 =>
      (List.range (tauAll.size - i0)).foldl (init := st1) fun st2 di1 =>
        let i1 := i0 + di1
        (List.range (tauAll.size - i1)).foldl (init := st2) fun st3 di2 =>
          let i2 := i1 + di2
          let f := mkDDDFace p.a (tauAll.getD i0 default) (tauAll.getD i1 default) (tauAll.getD i2 default)
          touchFaceSets f st3.1 st3.2.1 st3.2.2 updO
  if !isD1Prune && ooMode == 0 && p.a == 0 && (p.reg == 0 || p.allowS1 == 0) then
    let st1 := sigs.foldl (init := st) fun sA s =>
      gbs.foldl (init := sA) fun sB gbP =>
        gbs.foldl (init := sB) fun sC gbN =>
          let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
          let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
          let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
          let sD := touchFaceArr fs sC.1 sC.2.1 sC.2.2 false
          bs.foldl (init := sD) fun a b => touchBBase b a.1 a.2.1 a.2.2 false
    if (p.allowS1 == 0 && p.e2 == 0) ||
       (p.allowS1 == 1 && p.e1 == 0 && p.e2 == 0 && p.s1gMax < p.gMax) then
      sigs.foldl (init := st1) fun sA s1 =>
        sigs.foldl (init := sA) fun sB s2 =>
          (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
            let sh := buildEar1StdShape { p with etp := 0, ees := 0 } s1 s2 gT
            let sD := touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
            let sE := sh.bsBase.foldl (init := sD) fun a b => touchBBase b a.1 a.2.1 a.2.2 false
            tauBnd.foldl (init := sE) fun sF tau =>
              touchFaceSets (mkDSSFace p s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false
    else st1
  else st

def buildDonorMaps (ds : K4DonorSpec) : Option DonorMaps := do
  let p : AutoParams := {
    B := ds.B, K := ds.K, d := ds.d, e1 := ds.e1, a := ds.a, e2 := ds.e2,
    gMax := ds.gMax, gLpMax := ds.gLpMax, s1gMax := ds.s1gMax, degCap := ds.degCap,
    reg := 1, allowS1 := ds.allowS1, fLo := 0, fHi := ds.fHi,
    degDMin := ds.degDMin, degDMax := ds.degDMax, maxD4 := ds.maxD4,
    twoD4AdjGe8 := ds.twoD4AdjGe8, maxC2 := ds.maxC2, maxMp := ds.maxMp,
    etp := ds.etp, ees := ds.ees, e2tp := ds.e2tp, e2es := ds.e2es,
    useIc := ds.useIc, kOff := ds.kOff, icLe := ds.icLe,
    ooCutSep := ds.ooCutSep, no00 := ds.no00, mTauMode := ds.mTauMode,
    gThrPrice := ds.gThrPrice, factoredC6 := ds.factoredC6, exclCore := #[],
    pruneD1 := (ds.ptMode != 4)
  }
  let (vSet, eSet, oSet) := buildVEOSets p
  let vS := vSet.toSorted cmpVKey
  let eS := eSet.toSorted cmpEKey
  let oS := oSet.toSorted cmpVKey
  let pMap ← buildSortedMap vS ds.pArr
  let lxMap ← buildSortedMap eS ds.lxArr
  let leMap ← buildSortedMap eS ds.leArr
  let p1Map ← buildSortedMap oS ds.p1Arr
  let p2Map ← buildSortedMap oS ds.p2Arr
  some { L := ds.L, cp := ds.cp, ptMode := ds.ptMode, pMap, lxMap, leMap, p1Map, p2Map }

def collectUsedSets (p : AutoParams) : FastSet FKey × FastSet BSpec :=
  let tauBnd := buildTauBnd p
  let tauAll := tauBnd ++ buildTauInt p
  let sigs := buildSigmas p
  let gbs := buildGbs p
  let isD1Prune := p.d == 1 && p.pruneD1
  let activeTaus := activeTausOf p
  let activeTau (t : VKey) : Bool := isActiveTau p activeTaus t
  let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
  let singleMode := p.e1 + p.e2 == 1
  let addF (fs : FastSet FKey) (arr : Array FKey) := arr.foldl (init := fs) (·.add ·)
  let addSpecPat (bs : Array BBase) (pat : CutPat) (bSet : FastSet BSpec) : FastSet BSpec :=
    (List.range bs.size).foldl (init := bSet) fun st idx =>
      let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
      let oldB := bs.getD idx default
      let nek := newOOEk oldB.ek ck p.ooCutSep ci cj
      st.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩
  let f0 : FastSet FKey := FastSet.empty 1024
  let b0 : FastSet BSpec := FastSet.empty 64
  let (f1, b1) := sigs.foldl (init := (f0, b0)) fun st1 s =>
    if isD1Prune && s.xb != 0 then st1
    else if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then st1
    else gbs.foldl (init := st1) fun st2 gbP =>
      if p.a == 1 && s.isLp && gbP == 3 then st2
      else gbs.foldl (init := st2) fun st3 gbN =>
        if p.a == 1 && s.isLp && gbN == 3 then st3
        else if !tauBnd.any activeTau then st3
        else if p.a == 1 then
          let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
          let (allBs, pats) :=
            match padOpt with
            | some bp => ((bsL.push bp) ++ bsR, expandLpPats bsL.size bsR.size p.e1 p.e2)
            | none => (bsL, expandNormPats bsL.size p.e1 p.e2 1)
          let fs' := addF st3.1 fs
          let bs' := pats.foldl (init := st3.2) fun bS pat => addSpecPat allBs pat bS
          (fs', bs')
        else
          let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
          let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
          let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
          let pats := expandNormPats bs.size p.e1 p.e2 0
          pats.foldl (init := (st3.1, st3.2)) fun (fS, bS) pat =>
            let fsM := (List.range bs.size).foldl (init := fs) fun arr idx =>
              let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
              let oldB := bs.getD idx default
              let nek := newOOEk oldB.ek ck p.ooCutSep ci cj
              if nek != oldB.ek then arr.set! idx (renameOOInSOO (arr.getD idx default) oldB.ek nek)
              else arr
            (addF fS fsM, addSpecPat bs pat bS)
  let f2 := if isD1Prune then f1 else
    sigs.foldl (init := f1) fun fs1 s =>
      if s.xb == 0 then fs1
      else tauBnd.foldl (init := fs1) fun fs2 tL =>
        tauBnd.foldl (init := fs2) fun fs3 tR =>
          if s.xb == 1 then fs3.add (mkSDDFace p s tL tR tSD_L tSD_R)
          else
            ((fs3.add (mkSDDFace p s tL tR tSD_L tSD_M)).add (mkSDDFace p s tL tR tSD_M tSD_M)).add
              (mkSDDFace p s tL tR tSD_M tSD_R)
  let f3 := sigs.foldl (init := f2) fun fs1 s1 =>
    if isD1Prune && s1.xb != 0 then fs1
    else sigs.foldl (init := fs1) fun fs2 s2 =>
      if isD1Prune && s2.xb != 0 then fs2
      else if p.a == 1 && s1.isLp && s2.isLp then fs2
      else if p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then fs2
      else
        let ekSS := if p.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
        let fSSO := mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)
        tauBnd.foldl (init := fs2) fun fs3 tau =>
          if !activeTau tau then fs3
          else (fs3.add (mkDSSFace p s1 s2 tau ekSS)).add fSSO
  let (f4, b4) := if p.allowS1 == 0 then (f3, b1) else
    sigs.foldl (init := (f3, b1)) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else if p.a == 1 && s1.isLp && s2.isLp then st2
        else if !tauBnd.any activeTau then st2
        else if p.a == 1 then
          let ekSS := ssKeyLp s1 s2
          let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
            let sT : DPState := ⟨false, 0, gT, 0, 0⟩
            let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
            let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
            let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
            let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
            let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
            let (fFan, bFan, _, _) := sooFanLp sT s1.gbR s2.gbL
            let pats := expandNormPats bFan.size p.e1 p.e2 1
            let fs1 := addF sa.1 (#[fSSS, fL, fR] ++ fFan)
            let fs2 := tauBnd.foldl (init := fs1) fun fS tau =>
              if activeTau tau then fS.add (mkDSSFace p s1 s2 tau ekSS) else fS
            let bs1 := pats.foldl (init := sa.2) fun bS pat => addSpecPat bFan pat bS
            (fs2, bs1)
          if s1.isLp || s2.isLp then st3
          else (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
            (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
              if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
              else
                let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
                let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
                let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
                let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
                let (fsLf, bsL, padOpt, bsR) := sooFanLp sT s1.gbR s2.gbL
                let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                let pats := expandLpPats bsL.size bsR.size p.e1 p.e2
                let fs1 := addF sb.1 (#[fSSS, fL, fR] ++ fsLf)
                let fs2 := tauBnd.foldl (init := fs1) fun fS tau =>
                  if activeTau tau then fS.add (mkDSSFace p s1 s2 tau ekSS) else fS
                let bs1 := pats.foldl (init := sb.2) fun bS pat => addSpecPat allBs pat bS
                (fs2, bs1)
        else (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
          if p.reg == 0 && gT < 1 then sa
          else
            let sh := buildEar1StdShape p s1 s2 gT
            let pats := expandNormPats sh.bsBase.size p.e1 p.e2 0
            let fs1 := tauBnd.foldl (init := sa.1) fun fS tau =>
              if activeTau tau then fS.add (mkDSSFace p s1 s2 tau sh.ekSS) else fS
            pats.foldl (init := (fs1, sa.2)) fun (fS, bS) pat =>
              let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                let oldB := sh.bsBase.getD idx default
                let nek := newOOEk oldB.ek ck p.ooCutSep ci cj
                if nek != oldB.ek then arr.set! (3 + idx) (renameOOInSOO (arr.getD (3 + idx) default) oldB.ek nek)
                else arr
              (addF fS fsM, addSpecPat sh.bsBase pat bS)
  let (f5, b5) := if p.maxC2 == 0 then (f4, b4) else
    sigs.foldl (init := (f4, b4)) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else if !tauBnd.any activeTau then st2
        else #[t2L, t2R].foldl (init := st2) fun st3 kindTag =>
          (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
            let gT := 1 + dgT
            let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
            (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
              let sh := buildEar2Shape p s1 s2 kindTag gT gM
              let fs1 := tauBnd.foldl (init := st5.1) fun fS tau =>
                if activeTau tau then fS.add (mkDSSFace p s1 s2 tau sh.ekRoot) else fS
              if p.factoredC6 == 1 then
                let fs2 := addF fs1 sh.fsBase
                let bs1 := sh.bsBase.foldl (init := st5.2) fun bS b =>
                  if p.e1 == 0 && p.e2 == 0 then bS.add ⟨b, 0, 0, 0⟩
                  else #[0, 1, 2].foldl (init := bS) fun bS1 kd =>
                    if (kd == 1 && p.e1 == 0) || (kd == 2 && p.e2 == 0) then bS1
                    else
                      let be : Int := if kd > 0 then 1 else 0
                      #[0, 1].foldl (init := bS1) fun bS2 bp =>
                        if singleMode && be == 1 && bp == 1 then bS2
                        else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                          if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then bS3
                          else bS3.add ⟨b, kd, be - (bp : Int), be - (bn : Int)⟩
                (fs2, bs1)
              else
                let pats := expandNormPats sh.bsBase.size p.e1 p.e2 0
                pats.foldl (init := (fs1, st5.2)) fun (fS, bS) pat =>
                  let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                    let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                    let oldB := sh.bsBase.getD idx default
                    let nek := newOOEk oldB.ek ck p.ooCutSep ci cj
                    if nek != oldB.ek then arr.set! (5 + idx) (renameOOInSOO (arr.getD (5 + idx) default) oldB.ek nek)
                    else arr
                  (addF fS fsM, addSpecPat sh.bsBase pat bS)
  let f6 := if (p.a == 1 && p.fHi < 1) || isD1Prune then f5 else
    (List.range tauAll.size).foldl (init := f5) fun fs1 i0 =>
      (List.range (tauAll.size - i0)).foldl (init := fs1) fun fs2 di1 =>
        let i1 := i0 + di1
        (List.range (tauAll.size - i1)).foldl (init := fs2) fun fs3 di2 =>
          let i2 := i1 + di2
          fs3.add (mkDDDFace p.a (tauAll.getD i0 default) (tauAll.getD i1 default) (tauAll.getD i2 default))
  let f7 := if p.useIc == 0 then f6 else
    let kMax := ((p.K : Int) - p.kOff).toNat
    let kVals := if p.icLe == 1 then (List.range (kMax + 1)).toArray else #[kMax]
    (List.range (p.fHi - p.fLo + 1)).foldl (init := f6) fun fs1 df =>
      let fv := p.fLo + df
      kVals.foldl (init := fs1) fun fs2 kv =>
        (enumerateIC p fv kv).foldl (init := fs2) fun fs3 r => addF fs3 r.dddFs
  (f7, b5)

@[inline] def sliceAutoParams (bun : K4RawBundle) (sl : K4RawSlice) : AutoParams := {
  B := sl.B, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
  gMax := sl.gMax, gLpMax := sl.gLpMax, s1gMax := sl.s1gMax, degCap := sl.degCap,
  reg := sl.reg, allowS1 := sl.allowS1, fLo := sl.fLo, fHi := sl.fHi,
  degDMin := sl.degDMin, degDMax := sl.degDMax, maxD4 := sl.maxD4,
  twoD4AdjGe8 := sl.twoD4AdjGe8, maxC2 := sl.maxC2, maxMp := sl.maxMp,
  etp := sl.etp, ees := sl.ees, e2tp := sl.e2tp, e2es := sl.e2es,
  useIc := sl.useIc, kOff := sl.kOff, icLe := sl.icLe,
  ooCutSep := sl.ooCutSep, no00 := sl.no00, mTauMode := sl.mTauMode,
  gThrPrice := sl.gThrPrice, factoredC6 := sl.factoredC6, exclCore := sl.exclCore,
  pruneD1 := (bun.kind != 103)
}

@[inline] def cornerLM (dm : DonorMaps) (c : FCorner) : Option (Int × Int) :=
  match c.e with
  | none => some (0, 0)
  | some ek =>
    if c.sgn == 0 then some (0, 0)
    else do
      let lx ← dm.lxMap.getOpt ek
      let le ← dm.leMap.getOpt ek
      some (c.sgn * lx, c.sgn * le)

@[inline] def mkK2FaceKey (dm : DonorMaps) (den : Int) (fs : FKey) : Option (Int × K2FaceKey) := do
  let p0 ← dm.pMap.getOpt fs.c0.v
  let p1 ← dm.pMap.getOpt fs.c1.v
  let p2 ← dm.pMap.getOpt fs.c2.v
  let (l0, m0) ← cornerLM dm fs.c0
  let (l1, m1) ← cornerLM dm fs.c1
  let (l2, m2) ← cornerLM dm fs.c2
  let c := min p0 (min p1 p2)
  let (t0, t1, t2) := sort3Key (p0 - c, l0, m0) (p1 - c, l1, m1) (p2 - c, l2, m2)
  some (c, {
    den,
    p0 := t0.1, l0 := t0.2.1, m0 := t0.2.2,
    p1 := t1.1, l1 := t1.2.1, m1 := t1.2.2,
    p2 := t2.1, l2 := t2.2.1, m2 := t2.2.2
  })

/-- Unshifted physical `FaceSpec` of `fs: FKey` under donor price table `dm`. -/
@[inline] def toUnshiftedFaceSpec (dm : DonorMaps) (den : Int) (fs : FKey) : Option FaceSpec := do
  let p0 ← dm.pMap.getOpt fs.c0.v
  let p1 ← dm.pMap.getOpt fs.c1.v
  let p2 ← dm.pMap.getOpt fs.c2.v
  let (l0, m0) ← cornerLM dm fs.c0
  let (l1, m1) ← cornerLM dm fs.c1
  let (l2, m2) ← cornerLM dm fs.c2
  some (mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2)

@[inline] def mkK2PadKey (dm : DonorMaps) (den : Int) (fs : FKey) : Option K2PadKey := do
  let p0 ← dm.pMap.getOpt fs.c0.v
  let p1 ← dm.pMap.getOpt fs.c1.v
  let p2 ← dm.pMap.getOpt fs.c2.v
  let (lx0, le0) ← cornerLM dm fs.c0
  let (lx1, le1) ← cornerLM dm fs.c1
  let (lx2, le2) ← cornerLM dm fs.c2
  some { den, p0, p1, p2, lx0, lx1, lx2, le0, le1, le2 }

@[inline] def toUnshiftedPadParams (dm : DonorMaps) (den : Int) (fs : FKey) : Option PadParams := do
  let kp ← mkK2PadKey dm den fs
  some (toPadParams kp)

@[inline] def bndFlagOf (dm : DonorMaps) (sp : BSpec) : Nat :=
  if sp.bs.isLeaf == 1 then (if dm.ptMode == 4 then 4 else 3)
  else if sp.ck == 2 then 2
  else if sp.ck == 1 then 1
  else 0

@[inline] def mkK2BndKey (bun : K4RawBundle) (dm : DonorMaps) (sp : BSpec) : Option (Int × K2BndKey) := do
  let pi ← dm.pMap.getOpt sp.bs.ou
  let pj ← dm.pMap.getOpt sp.bs.ov
  let lx ← dm.lxMap.getOpt sp.bs.ek
  let le ← dm.leMap.getOpt sp.bs.ek
  let p1i ← dm.p1Map.getOpt sp.bs.ou
  let p1j ← dm.p1Map.getOpt sp.bs.ov
  let p2i ← dm.p2Map.getOpt sp.bs.ou
  let p2j ← dm.p2Map.getOpt sp.bs.ov
  let c := min pi pj
  let flag := bndFlagOf dm sp
  some (c, {
    uNum := bun.uNum, uDen := bun.uDen, den := bun.den, flag,
    L := dm.L + c, pi := pi - c, pj := pj - c, lx, le,
    p1i, p1j, p2i, p2j, wi := sp.ci * dm.cp, wj := sp.cj * dm.cp
  })

/-- Unshifted physical `BoundarySpec` of `sp: BSpec` under `(bun, dm)`. -/
@[inline] def toUnshiftedBoundarySpec (bun : K4RawBundle) (dm : DonorMaps) (sp : BSpec) :
    Option BoundarySpec := do
  let pi ← dm.pMap.getOpt sp.bs.ou
  let pj ← dm.pMap.getOpt sp.bs.ov
  let lx ← dm.lxMap.getOpt sp.bs.ek
  let le ← dm.leMap.getOpt sp.bs.ek
  let p1i ← dm.p1Map.getOpt sp.bs.ou
  let p1j ← dm.p1Map.getOpt sp.bs.ov
  let p2i ← dm.p2Map.getOpt sp.bs.ou
  let p2j ← dm.p2Map.getOpt sp.bs.ov
  some (mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den (bndFlagOf dm sp)
    dm.L pi pj lx le p1i p1j p2i p2j (sp.ci * dm.cp) (sp.cj * dm.cp))

/-- Pure functional collector of all unique canonical K2 query keys across a shard of K4 bundles. -/
def collectShardK2Keys (buns : Array K4RawBundle) :
    Option (Array K2FaceKey × Array K2PadKey × Array K2BndKey) := do
  let init : FastSet K2FaceKey × FastSet K2PadKey × FastSet K2BndKey :=
    (FastSet.empty 16384, FastSet.empty 128, FastSet.empty 2048)
  let (fSet, pSet, bSet) ← buns.foldlM (init := init) fun sets bun => do
    let dms ← bun.donors.mapM buildDonorMaps
    bun.slices.foldlM (init := sets) fun (fs, ps, bs) sl => do
      if h : sl.pid < dms.size then
        let dm := dms[sl.pid]
        let p := sliceAutoParams bun sl
        let (fRawSet, bRawSet) := collectUsedSets p
        let (fs', ps') ← fRawSet.items.foldlM (init := (fs, ps)) fun (fa, pa) fk =>
          if fk.tag == tPAD then do
            let kp ← mkK2PadKey dm bun.den fk
            some (fa, pa.add kp)
          else do
            let (_, kf) ← mkK2FaceKey dm bun.den fk
            some (fa.add kf, pa)
        let bs' ← bRawSet.items.foldlM (init := bs) fun ba bk => do
          let (_, kb) ← mkK2BndKey bun dm bk
          some (ba.add kb)
        some (fs', ps', bs')
      else none
  some (fSet.toSorted cmpK2FaceKey, pSet.toSorted cmpK2PadKey, bSet.toSorted cmpK2BndKey)

/-- Verify 100% of a shard's quantized K2 upper-bound hints (`raw = hint * 2^sh`, `sh ≤ 48`)
at exact `S = 2^64` via `eval: K2EvaluatorSpec`, returning a certified `K2VerifiedCache`. -/
def verifyShardK2Hints (eval : K2EvaluatorSpec) (buns : Array K4RawBundle)
    (hints : K2HintTable) : Option K2VerifiedCache := do
  let (fKeys, pKeys, bKeys) ← collectShardK2Keys buns
  if !(fKeys.size < 2 ^ 65 && pKeys.size < 2 ^ 65 && bKeys.size < 2 ^ 65) then none
  else verifyK2HintsArr eval hints.shift fKeys pKeys bKeys hints

/-- **Shard Quantized K2-Hint Soundness**: if `verifyShardK2Hints eval buns hints = some cache`,
then every face, pad (CCW & CW), and boundary entry in `cache` is certified by `eval`. -/
theorem verifyShardK2Hints_sound (eval : K2EvaluatorSpec) {buns : Array K4RawBundle}
    {hints : K2HintTable} {cache : K2VerifiedCache}
    (hver : verifyShardK2Hints eval buns hints = some cache) :
    K2CacheVerified eval cache := by
  unfold verifyShardK2Hints at hver
  cases hcol : collectShardK2Keys buns with
  | none => simp [hcol] at hver
  | some keys =>
    rcases keys with ⟨fKeys, pKeys, bKeys⟩
    simp only [hcol, Option.bind_eq_bind, Option.bind] at hver
    by_cases hcap : (fKeys.size < 2 ^ 65 && pKeys.size < 2 ^ 65 && bKeys.size < 2 ^ 65) = true
    · simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
      exact verifyK2HintsArr_sound eval hcap.1.1 hcap.1.2 hcap.2 hver
    · have hcapF : (fKeys.size < 2 ^ 65 && pKeys.size < 2 ^ 65 && bKeys.size < 2 ^ 65) = false :=
        Bool.eq_false_iff.mpr hcap
      simp only [hcapF, Bool.not_false, ↓reduceIte] at hver
      cases hver

@[inline] def lookupFaceVerified (cache : K2VerifiedCache) (dm : DonorMaps) (den : Int)
    (fs : FKey) : Option Int :=
  if fs.tag == tPAD then do
    let k ← mkK2PadKey dm den fs
    cache.padMap.getOpt k
  else do
    let (c, k) ← mkK2FaceKey dm den fs
    let raw ← cache.faceMap.getOpt k
    some (raw + upperPiRat c den)

@[inline] def lookupBndVerified (cache : K2VerifiedCache) (bun : K4RawBundle) (dm : DonorMaps)
    (sp : BSpec) : Option Int := do
  let (c, k) ← mkK2BndKey bun dm sp
  let raw ← cache.bndMap.getOpt k
  some (raw + upperPiRat (-c) bun.den)

/-- Soundness of `lookupFaceVerified` on non-pad Delaunay faces (with exact `S_3`
permutation and gauge-shift `upperPiRat c den` restoration). -/
theorem lookupFaceVerified_face_sound {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {dm : DonorMaps} {den : Int} {fs : FKey} {val : Int}
    (hcache : K2CacheVerified eval cache) (hden : 0 < den) (hnotPad : fs.tag ≠ tPAD)
    (hlook : lookupFaceVerified cache dm den fs = some val) :
    ∃ sp, toUnshiftedFaceSpec dm den fs = some sp ∧ K2FaceCert sp val := by
  unfold lookupFaceVerified at hlook
  have hpadF : (fs.tag == tPAD) = false := beq_false_of_ne hnotPad
  simp only [hpadF, Bool.false_eq_true, ↓reduceIte] at hlook
  unfold mkK2FaceKey at hlook
  unfold toUnshiftedFaceSpec
  cases hp0 : dm.pMap.getOpt fs.c0.v with
  | none => simp [hp0] at hlook
  | some p0 =>
    cases hp1 : dm.pMap.getOpt fs.c1.v with
    | none => simp [hp0, hp1] at hlook
    | some p1 =>
      cases hp2 : dm.pMap.getOpt fs.c2.v with
      | none => simp [hp0, hp1, hp2] at hlook
      | some p2 =>
        cases hlm0 : cornerLM dm fs.c0 with
        | none => simp [hp0, hp1, hp2, hlm0] at hlook
        | some lm0 =>
          rcases lm0 with ⟨l0, m0⟩
          cases hlm1 : cornerLM dm fs.c1 with
          | none => simp [hp0, hp1, hp2, hlm0, hlm1] at hlook
          | some lm1 =>
            rcases lm1 with ⟨l1, m1⟩
            cases hlm2 : cornerLM dm fs.c2 with
            | none => simp [hp0, hp1, hp2, hlm0, hlm1, hlm2] at hlook
            | some lm2 =>
              rcases lm2 with ⟨l2, m2⟩
              simp only [hp0, hp1, hp2, hlm0, hlm1, hlm2, Option.bind_eq_bind, Option.bind] at hlook ⊢
              set c := min p0 (min p1 p2)
              set s3 := sort3Key (p0 - c, l0, m0) (p1 - c, l1, m1) (p2 - c, l2, m2)
              set k : K2FaceKey := {
                den,
                p0 := s3.1.1, l0 := s3.1.2.1, m0 := s3.1.2.2,
                p1 := s3.2.1.1, l1 := s3.2.1.2.1, m1 := s3.2.1.2.2,
                p2 := s3.2.2.1, l2 := s3.2.2.2.1, m2 := s3.2.2.2.2 }
              cases hget : cache.faceMap.getOpt k with
              | none => simp [c, s3, k, hget] at hlook
              | some raw =>
                simp only [c, s3, k, hget, Option.some.injEq] at hlook
                subst hlook
                refine ⟨mkUnshiftedFaceSpec den p0 l0 m0 p1 l1 m1 p2 l2 m2, rfl, ?_⟩
                exact k2FaceCert_unshifted_of_shifted hden (hcache.face_cert hget)

/-- Soundness of `lookupFaceVerified` on virtual leaf-pad triangles (`fs.tag = tPAD`). -/
theorem lookupFaceVerified_pad_sound {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {dm : DonorMaps} {den : Int} {fs : FKey} {val : Int}
    (hcache : K2CacheVerified eval cache) (hpad : fs.tag = tPAD)
    (hlook : lookupFaceVerified cache dm den fs = some val) :
    ∃ pp, toUnshiftedPadParams dm den fs = some pp ∧ K2PadCert pp val := by
  unfold lookupFaceVerified at hlook
  simp only [hpad, beq_self_eq_true, ↓reduceIte] at hlook
  unfold toUnshiftedPadParams
  cases hkp : mkK2PadKey dm den fs with
  | none => simp [hkp] at hlook
  | some kp =>
    simp only [hkp, Option.bind_eq_bind, Option.bind] at hlook ⊢
    exact ⟨toPadParams kp, rfl, hcache.pad_cert hlook⟩

/-- Soundness of `lookupBndVerified` on boundary/cut/quad/leaf specs (with exact
gauge-shift `upperPiRat (-c) bun.den` restoration and `AtScaleU30` verification). -/
theorem lookupBndVerified_sound {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {dm : DonorMaps} {sp : BSpec} {val : Int}
    (hcache : K2CacheVerified eval cache) (hden : 0 < bun.den)
    (hScale : checkU30Scale bun.uNum bun.uDen = true)
    (hlook : lookupBndVerified cache bun dm sp = some val) :
    ∃ bsp, toUnshiftedBoundarySpec bun dm sp = some bsp ∧ K2BoundaryCert bsp val := by
  unfold lookupBndVerified mkK2BndKey at hlook
  unfold toUnshiftedBoundarySpec
  cases hpi : dm.pMap.getOpt sp.bs.ou with
  | none => simp [hpi] at hlook
  | some pi =>
    cases hpj : dm.pMap.getOpt sp.bs.ov with
    | none => simp [hpi, hpj] at hlook
    | some pj =>
      cases hlx : dm.lxMap.getOpt sp.bs.ek with
      | none => simp [hpi, hpj, hlx] at hlook
      | some lx =>
        cases hle : dm.leMap.getOpt sp.bs.ek with
        | none => simp [hpi, hpj, hlx, hle] at hlook
        | some le =>
          cases hp1i : dm.p1Map.getOpt sp.bs.ou with
          | none => simp [hpi, hpj, hlx, hle, hp1i] at hlook
          | some p1i =>
            cases hp1j : dm.p1Map.getOpt sp.bs.ov with
            | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j] at hlook
            | some p1j =>
              cases hp2i : dm.p2Map.getOpt sp.bs.ou with
              | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i] at hlook
              | some p2i =>
                cases hp2j : dm.p2Map.getOpt sp.bs.ov with
                | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j] at hlook
                | some p2j =>
                  simp only [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, Option.bind_eq_bind, Option.bind] at hlook ⊢
                  set c := min pi pj
                  set k : K2BndKey := {
                    uNum := bun.uNum, uDen := bun.uDen, den := bun.den,
                    flag := bndFlagOf dm sp, L := dm.L + c, pi := pi - c, pj := pj - c,
                    lx, le, p1i, p1j, p2i, p2j, wi := sp.ci * dm.cp, wj := sp.cj * dm.cp }
                  cases hget : cache.bndMap.getOpt k with
                  | none => simp [c, k, hget] at hlook
                  | some raw =>
                    simp only [c, k, hget, Option.some.injEq] at hlook
                    subst hlook
                    have hQ : AtScaleU30 (toBoundarySpec k) :=
                      atScaleU30_of_checkU30Scale hScale (toBoundarySpec k) rfl rfl
                    refine ⟨mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den (bndFlagOf dm sp)
                      dm.L pi pj lx le p1i p1j p2i p2j (sp.ci * dm.cp) (sp.cj * dm.cp), rfl, ?_⟩
                    exact k2BoundaryCert_unshifted_of_shifted hden (hcache.bnd_cert hQ hget)

/-! ## Section 4: Streaming Online K4 Checker, Materializer, Automaton Schema & Slice Oracle -/

/-- Scale a raw fixed-point multiplier `v / denF` to exact scale `S = 2^64`. -/
@[inline] def scaleFla (v denF : Int) : Int := fdivPos (v * S) denF

@[inline] def mAlphaIndex (p : AutoParams) (tau : VKey) (xb0 : Nat) : Nat :=
  if p.mTauMode == 1 && tau.tag == tD && 4 ≤ tau.a0 && tau.a0 ≤ p.degCap then
    (tau.a0 - 4) * 2 + xb0
  else 0

@[inline] def mAlphaAdmissible (_degCap : Nat) (ai : Nat) (r : ICRow) : Bool :=
  let tauDeg := 4 + ai / 2
  let reqT := if ai % 2 == 1 then 2 else 1
  (List.range r.taus.size).any fun i =>
    let tv := r.taus.getD i default
    tv.tag == tD && tv.a0 == tauDeg && reqT ≤ r.tVec.getD i 0

/-- Scaled header & dimension context for one online K4 slice. -/
structure SliceCtx where
  kind : Nat
  nTarget : Nat
  den : Int
  L : Int
  B : Nat
  BFull : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  sMin : Nat
  exactS : Bool
  allowS1 : Bool
  maxC2 : Bool
  fLo : Nat
  fHi : Nat
  useN3 : Bool
  useIc : Bool
  kOff : Int
  icLe : Bool
  no00 : Bool
  mTau : Bool
  gThr : Nat
  mOrig : Nat
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  dCore : Array Int
  M : Int
  mAlpha : Array Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  X : Array Int
  Y : Array Int
  Z : Array Int
  halfNeg : Int
  negInf : Int
  nPB : Nat
  nQ : Nat
  nT : Nat
  nP : Nat
  pairs : Array (Nat × Nat)

def checkHeaderGuards (c : SliceCtx) : Bool :=
  let kindOk :=
    if c.kind == 101 then c.B == c.BFull
    else if c.kind == 102 then c.B == c.BFull && c.useIc
    else if c.kind == 103 then
      c.mOrig == 3 && c.a == 1 && c.e2 == 0 && c.B + 1 == c.BFull &&
      c.K + c.d + c.a + c.BFull == c.nTarget
    else false
  0 < c.den && 1 ≤ c.d && c.a ≤ 1 && c.a + c.e1 + 2 * c.e2 ≤ c.B && c.fLo ≤ c.fHi && c.sMin ≤ 2 &&
  kindOk &&
  (if c.d == 1 then c.fLo == 0 && c.fHi == 0 && !c.useIc else true) &&
  (if c.no00 then !c.allowS1 && !c.maxC2 && c.a == 0 && c.e2 == 0 && c.e1 ≤ 2 else true) &&
  (if c.mTau then
     c.useIc && c.e1 == 1 && c.e2 == 0 && c.a == 0 && !c.maxC2 && c.M == 0 && !c.mAlpha.isEmpty
   else c.mAlpha.isEmpty) &&
  0 ≤ c.mu2Lo && 0 ≤ c.mu2Hi && 0 ≤ c.mu3Lo && 0 ≤ c.mu3Hi &&
  (if c.exactS then c.sMin == 1 else 0 ≤ c.lamEar) &&
  (if c.gThr == 0 then c.lamG == 0 else 0 ≤ c.lamG) &&
  (if c.maxC2 then true else c.M2 == 0) &&
  (if c.e1 == 0 then c.M == 0 else true) &&
  (if c.a == 0 then c.Leaf == 0 else true) &&
  (if c.e2 == 0 then c.Me2 == 0 else true) &&
  (if 0 < c.mu3Lo || 0 < c.mu3Hi then c.useN3 else true) &&
  (if 0 < c.mu2Lo || 0 < c.mu2Hi || 0 < c.mu3Lo || 0 < c.mu3Hi then 2 ≤ c.d else true) &&
  (if c.useIc then 0 ≤ c.kOff && c.kOff ≤ 4 && c.fHi - c.fLo + 1 ≤ c.dCore.size else true)

def checkBudget (c : SliceCtx) : Bool :=
  let b0 : Int := (c.B : Int) - (c.a : Int) - (c.e1 : Int) - 2 * (c.e2 : Int)
  let neg2PiL := upperPiRat (-2 * c.L) c.den
  allIdx (c.fHi - c.fLo + 1) fun df =>
    let fv := c.fLo + df
    let coreRhs :=
      if c.useIc then c.dCore.getD df 0
      else (if 0 < c.fHi then (fv : Int) * c.Fd else 0) + (c.d : Int) * c.Dd
    let mTerm := if c.mTau then 0 else (c.e1 : Int) * c.M
    let c2Term := if c.maxC2 then c.M2 else 0
    (c.K : Int) * c.A + b0 * c.Bp + (2 * (c.d : Int) - 2 - (fv : Int)) * c.Cs +
      coreRhs + mTerm + (c.a : Int) * c.Leaf + (c.e2 : Int) * c.Me2 + c2Term -
      (c.sMin : Int) * c.lamEar - c.lamG + neg2PiL < 0

/-- Build a `FastMap` mapping each key `arr[i]` to its index `i` (with capacity bound). -/
def buildIndexMap {K : Type} [BEq K] [Hashable K] [Inhabited K] (arr : Array K) :
    Option (FastMap K) :=
  if arr.size < 2 ^ 65 then
    buildSortedMap arr ((List.range arr.size).toArray.map fun (i : Nat) => (i : Int))
  else none

private theorem buildIndexMap_wf {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    {arr : Array K} {m : FastMap K} (hm : buildIndexMap arr = some m) :
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < arr.size ∧ arr.getD v.toNat default = k) m := by
  unfold buildIndexMap at hm
  by_cases hcap : arr.size < 2 ^ 65
  · simp only [hcap, ↓reduceIte] at hm
    refine buildSortedMap_wf hcap (fun i hi => ?_) hm
    have hval : (((List.range arr.size).toArray.map fun (j : Nat) => (j : Int)).getD i 0) = (i : Int) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]), Option.getD_some]
      simp
    rw [hval]
    refine ⟨Int.natCast_nonneg i, by simpa using hi, ?_⟩
    rw [Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  · simp only [hcap, ↓reduceIte] at hm
    cases hm

/-- Verified slice environment tying together decoded header, donor price maps,
certified face/pad/boundary bound arrays, potentials, and `Psi` blocks. -/
structure SliceEnv where
  bun : K4RawBundle
  sl : K4RawSlice
  pot : K4PotSlice
  knd : K4Kind
  dm : DonorMaps
  p : AutoParams
  c : SliceCtx
  isD1Prune : Bool
  tauBnd : Array VKey
  tauInt : Array VKey
  activeTaus : Array VKey
  tauAll : Array VKey
  sigs : Array DPState
  gbs : Array Nat
  keptQBs : Array (DPState × VKey × Nat)
  faceKeys : Array FKey
  padKeys : Array FKey
  bndKeys : Array BSpec
  faceBounds : Array Int
  padBounds : Array Int
  bndBounds : Array Int
  faceIdxMap : FastMap FKey
  padIdxMap : FastMap FKey
  bndIdxMap : FastMap BSpec
  tauAllIdx : FastMap VKey
  qbIdxMap : FastMap (DPState × VKey × Nat)
  certPTau : Array Int
  certX : Array Int
  certY : Array Int
  certZ : Array Int
  svKeys : Array VKey
  skMap : FastMap VKey
  psiBlks : Array K4PsiBlock
  pi0 : Array Int
  pi2 : Array Int

@[inline] def SliceEnv.nL (env : SliceEnv) : Nat := env.c.nPB * env.c.nQ

@[inline] def SliceEnv.getTauAllI (env : SliceEnv) (t : VKey) : Option Nat := do
  let v ← env.tauAllIdx.getOpt t
  if 0 ≤ v && v.toNat < env.tauAll.size then some v.toNat else none

@[inline] def SliceEnv.getQB (env : SliceEnv) (s : DPState) (t : VKey) (gb : Nat) : Option Nat := do
  let v ← env.qbIdxMap.getOpt (s, t, gb)
  if 0 ≤ v && v.toNat < env.keptQBs.size then some v.toNat else none

@[inline] def SliceEnv.faceSlotOpt (env : SliceEnv) (fk : FKey) : Option (Nat × Int) := do
  let v ← env.faceIdxMap.getOpt fk
  if 0 ≤ v && v.toNat < env.faceBounds.size then
    some (v.toNat, env.faceBounds.getD v.toNat 0)
  else none

@[inline] def SliceEnv.padSlotOpt (env : SliceEnv) (fk : FKey) : Option (Nat × Int) := do
  let v ← env.padIdxMap.getOpt fk
  if 0 ≤ v && v.toNat < env.padBounds.size then
    some (v.toNat, env.padBounds.getD v.toNat 0)
  else none

@[inline] def SliceEnv.bndSlotOpt (env : SliceEnv) (sp : BSpec) : Option (Nat × Int) := do
  let v ← env.bndIdxMap.getOpt sp
  if 0 ≤ v && v.toNat < env.bndBounds.size then
    some (v.toNat, env.bndBounds.getD v.toNat 0)
  else none

@[inline] def SliceEnv.faceSlotOf (env : SliceEnv) (fk : FKey) : Nat :=
  (env.faceSlotOpt fk).map Prod.fst |>.getD 0

@[inline] def SliceEnv.padSlotOf (env : SliceEnv) (fk : FKey) : Nat :=
  (env.padSlotOpt fk).map Prod.fst |>.getD 0

@[inline] def SliceEnv.bndSlotOf (env : SliceEnv) (sp : BSpec) : Nat :=
  (env.bndSlotOpt sp).map Prod.fst |>.getD 0

/-- Resolve a list of `FKey`s in a single pass, splitting non-`tPAD` faces into
`faceIdxs` (`cert.faceBounds`) and `tPAD` faces into `padIdxs` (`cert.padBounds`),
returning `(faceIdxs, padIdxs, totalBoundSum)`. -/
def resolveFaceList (env : SliceEnv) : List FKey → Option (List Nat × List Nat × Int)
  | [] => some ([], [], 0)
  | fk :: rest => do
    let (fs, ps, tot) ← resolveFaceList env rest
    if fk.tag == tPAD then do
      let (idx, v) ← env.padSlotOpt fk
      some (fs, idx :: ps, v + tot)
    else do
      let (idx, v) ← env.faceSlotOpt fk
      some (idx :: fs, ps, v + tot)

private theorem resolveFaceList_spec (env : SliceEnv) :
    ∀ (fks : List FKey) (fIdxs pIdxs : List Nat) (tot : Int),
      resolveFaceList env fks = some (fIdxs, pIdxs, tot) →
      ∃ fSum pSum,
        sumBoundIdxs env.faceBounds fIdxs = some fSum ∧
        sumBoundIdxs env.padBounds pIdxs = some pSum ∧
        fSum + pSum = tot := by
  intro fks
  induction fks with
  | nil =>
    intro fIdxs pIdxs tot h
    simp only [resolveFaceList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨0, 0, rfl, rfl, by omega⟩
  | cons fk rest ih =>
    intro fIdxs pIdxs tot h
    unfold resolveFaceList at h
    cases hrec : resolveFaceList env rest with
    | none => simp [hrec] at h
    | some r =>
      rcases r with ⟨fs, ps, rtot⟩
      simp only [hrec, Option.bind_eq_bind, Option.bind] at h
      obtain ⟨fS, pS, hfS, hpS, htot⟩ := ih fs ps rtot hrec
      by_cases hpad : (fk.tag == tPAD) = true
      · simp only [hpad, ↓reduceIte] at h
        cases hsp : env.padSlotOpt fk with
        | none => simp [hsp] at h
        | some iv =>
          rcases iv with ⟨idx, v⟩
          simp only [hsp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          unfold SliceEnv.padSlotOpt at hsp
          cases hget : env.padIdxMap.getOpt fk with
          | none => simp [hget] at hsp
          | some rawI =>
            simp only [hget, Option.bind_eq_bind, Option.bind] at hsp
            by_cases hbd : (0 ≤ rawI && rawI.toNat < env.padBounds.size) = true
            · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp
              rcases hsp with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              refine ⟨fS, env.padBounds.getD rawI.toNat 0 + pS, hfS, ?_, by omega⟩
              unfold sumBoundIdxs
              have hnotLe : ¬(env.padBounds.size ≤ rawI.toNat) := by omega
              simp only [hnotLe, ↓reduceIte, hpS]
            · simp [hbd] at hsp
      · have hpadF : (fk.tag == tPAD) = false := Bool.eq_false_iff.mpr hpad
        simp only [hpadF, Bool.false_eq_true, ↓reduceIte] at h
        cases hsf : env.faceSlotOpt fk with
        | none => simp [hsf] at h
        | some iv =>
          rcases iv with ⟨idx, v⟩
          simp only [hsf, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          unfold SliceEnv.faceSlotOpt at hsf
          cases hget : env.faceIdxMap.getOpt fk with
          | none => simp [hget] at hsf
          | some rawI =>
            simp only [hget, Option.bind_eq_bind, Option.bind] at hsf
            by_cases hbd : (0 ≤ rawI && rawI.toNat < env.faceBounds.size) = true
            · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsf
              rcases hsf with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              refine ⟨env.faceBounds.getD rawI.toNat 0 + fS, pS, ?_, hpS, by omega⟩
              unfold sumBoundIdxs
              have hnotLe : ¬(env.faceBounds.size ≤ rawI.toNat) := by omega
              simp only [hnotLe, ↓reduceIte, hfS]
            · simp [hbd] at hsf

/-- Deterministic slot extraction matching `resolveFaceList` for `K4AutomatonSchema`. -/
def splitFaceSlots (env : SliceEnv) : List FKey → List Nat × List Nat
  | [] => ([], [])
  | fk :: rest =>
    let (fs, ps) := splitFaceSlots env rest
    if fk.tag == tPAD then (fs, env.padSlotOf fk :: ps)
    else (env.faceSlotOf fk :: fs, ps)

private theorem resolveFaceList_slots (env : SliceEnv) :
    ∀ (fks : List FKey) (fIdxs pIdxs : List Nat) (tot : Int),
      resolveFaceList env fks = some (fIdxs, pIdxs, tot) →
      splitFaceSlots env fks = (fIdxs, pIdxs) := by
  intro fks
  induction fks with
  | nil =>
    intro fIdxs pIdxs tot h
    simp only [resolveFaceList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | cons fk rest ih =>
    intro fIdxs pIdxs tot h
    unfold resolveFaceList at h
    cases hrec : resolveFaceList env rest with
    | none => simp [hrec] at h
    | some r =>
      rcases r with ⟨fs, ps, rtot⟩
      simp only [hrec, Option.bind_eq_bind, Option.bind] at h
      have hih := ih fs ps rtot hrec
      unfold splitFaceSlots
      rw [hih]
      by_cases hpad : (fk.tag == tPAD) = true
      · simp only [hpad, ↓reduceIte] at h ⊢
        cases hsp : env.padSlotOpt fk with
        | none => simp [hsp] at h
        | some iv =>
          rcases iv with ⟨idx, v⟩
          simp only [hsp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp [SliceEnv.padSlotOf, hsp]
      · have hpadF : (fk.tag == tPAD) = false := Bool.eq_false_iff.mpr hpad
        simp only [hpadF, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hsf : env.faceSlotOpt fk with
        | none => simp [hsf] at h
        | some iv =>
          rcases iv with ⟨idx, v⟩
          simp only [hsf, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp [SliceEnv.faceSlotOf, hsf]

/-- Resolve a list of `BSpec`s into `(bndIdxs, totalBoundSum)`. -/
def resolveBndList (env : SliceEnv) : List BSpec → Option (List Nat × Int)
  | [] => some ([], 0)
  | sp :: rest => do
    let (bs, tot) ← resolveBndList env rest
    let (idx, v) ← env.bndSlotOpt sp
    some (idx :: bs, v + tot)

private theorem resolveBndList_spec (env : SliceEnv) :
    ∀ (sps : List BSpec) (bIdxs : List Nat) (tot : Int),
      resolveBndList env sps = some (bIdxs, tot) →
      sumBoundIdxs env.bndBounds bIdxs = some tot := by
  intro sps
  induction sps with
  | nil =>
    intro bIdxs tot h
    simp only [resolveBndList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons sp rest ih =>
    intro bIdxs tot h
    unfold resolveBndList at h
    cases hrec : resolveBndList env rest with
    | none => simp [hrec] at h
    | some r =>
      rcases r with ⟨bs, rtot⟩
      simp only [hrec, Option.bind_eq_bind, Option.bind] at h
      cases hsb : env.bndSlotOpt sp with
      | none => simp [hsb] at h
      | some iv =>
        rcases iv with ⟨idx, v⟩
        simp only [hsb, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold SliceEnv.bndSlotOpt at hsb
        cases hget : env.bndIdxMap.getOpt sp with
        | none => simp [hget] at hsb
        | some rawI =>
          simp only [hget, Option.bind_eq_bind, Option.bind] at hsb
          by_cases hbd : (0 ≤ rawI && rawI.toNat < env.bndBounds.size) = true
          · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsb
            rcases hsb with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
            unfold sumBoundIdxs
            have hnotLe : ¬(env.bndBounds.size ≤ rawI.toNat) := by omega
            simp only [hnotLe, ↓reduceIte, ih bs rtot hrec]
          · simp [hbd] at hsb

private theorem resolveBndList_slots (env : SliceEnv) :
    ∀ (sps : List BSpec) (bIdxs : List Nat) (tot : Int),
      resolveBndList env sps = some (bIdxs, tot) →
      sps.map env.bndSlotOf = bIdxs := by
  intro sps
  induction sps with
  | nil =>
    intro bIdxs tot h
    simp only [resolveBndList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons sp rest ih =>
    intro bIdxs tot h
    unfold resolveBndList at h
    cases hrec : resolveBndList env rest with
    | none => simp [hrec] at h
    | some r =>
      rcases r with ⟨bs, rtot⟩
      simp only [hrec, Option.bind_eq_bind, Option.bind] at h
      cases hsb : env.bndSlotOpt sp with
      | none => simp [hsb] at h
      | some iv =>
        rcases iv with ⟨idx, v⟩
        simp only [hsb, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [SliceEnv.bndSlotOf, hsb, ih bs rtot hrec]

/-- Apply `ooCutSep` renaming to a base fan's `FKey` array and `BBase` array for pattern `pat`. -/
def applyFanCutPat (ooCutSep off : Nat) (fs : Array FKey) (bs : Array BBase) (pat : CutPat) :
    List FKey × List BSpec :=
  let fsM :=
    if ooCutSep == 0 then fs
    else
      (List.range bs.size).foldl (init := fs) fun arr idx =>
        let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
        let oldB := bs.getD idx default
        let nek := newOOEk oldB.ek ck ooCutSep ci cj
        if nek != oldB.ek then
          arr.set! (off + idx) (renameOOInSOO (arr.getD (off + idx) default) oldB.ek nek)
        else arr
  let bSpecs := (List.range bs.size).map fun idx =>
    let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
    let oldB := bs.getD idx default
    let nek := newOOEk oldB.ek ck ooCutSep ci cj
    (⟨{ oldB with ek := nek }, ck, ci, cj⟩ : BSpec)
  (fsM.toList, bSpecs)

/-- Build the `Psi` block `(firstEdges, midEdges, lastEdges)` edge lists for one
`svKey` block index `bi` (pure functional, matching `VoronoiK4` identically). -/
def buildPsiStageEdges (p : AutoParams) (c : SliceCtx) (tauBnd : Array VKey)
    (getTauAllI : VKey → Option Nat) (getFaceVal : FKey → Option Int)
    (psiSigs : Array DPState) (sk : VKey) (tagL tagR : Nat) :
    Option (Array (Nat × Nat × Int)) := do
  let nT := tauBnd.size
  let matching := psiSigs.filter fun s => (if c.a == 1 then s.sv else s.svStd) == sk
  matching.foldlM (init := #[]) fun acc s =>
    (List.range nT).foldlM (init := acc) fun acc1 u => do
      let tL := tauBnd.getD u default
      let tiL ← getTauAllI tL
      (List.range nT).foldlM (init := acc1) fun acc2 v => do
        let tR := tauBnd.getD v default
        let tiR ← getTauAllI tR
        let f := mkSDDFace p s tL tR tagL tagR
        let hv ← getFaceVal f
        let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
        some (acc2.push (u, v, w))

/-- Build the static `SliceCtx` and finite index sets for one slice without
unfolding `10 ^ 27` or `collectUsedSets` during proofs. -/
def k4HalfNeg : Int := -(10 ^ 27) / 2

def buildSliceCtx (bun : K4RawBundle) (sl : K4RawSlice) (dm : DonorMaps)
    (bFullOverride : Option Nat) (nQ nPB nT : Nat) : SliceCtx :=
  let nFic := if sl.useIc == 1 then sl.fHi - sl.fLo + 1 else 0
  let halfNeg : Int := k4HalfNeg
  let negInf : Int := halfNeg * 2
  let pairs := getPairs sl.e1 sl.e2 sl.a
  let bFull := bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0))
  { kind := bun.kind, nTarget := bun.nTarget, den := bun.den, L := dm.L,
    B := sl.B, BFull := bFull, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
    sMin := sl.sMin, exactS := sl.exactS == 1, allowS1 := sl.allowS1 == 1, maxC2 := sl.maxC2 == 1,
    fLo := sl.fLo, fHi := sl.fHi, useN3 := sl.useN3 == 1, useIc := sl.useIc == 1,
    kOff := sl.kOff, icLe := sl.icLe == 1, no00 := sl.no00 == 1, mTau := sl.mTauMode > 0,
    gThr := sl.gThrPrice, mOrig := if bun.kind == 103 then 3 else 0,
    A := scaleFla sl.A bun.denF, Bp := scaleFla sl.Bp bun.denF, Cs := scaleFla sl.Cs bun.denF,
    Fd := scaleFla sl.Fd bun.denF, Dd := scaleFla sl.Dd bun.denF,
    dCore := (sl.dCoreArr.extract 0 nFic).map (fun v => scaleFla v bun.denF),
    M := scaleFla sl.M bun.denF,
    mAlpha := sl.mAlphaArr.map (fun v => scaleFla v bun.denF),
    Leaf := scaleFla sl.Leaf bun.denF, Me2 := scaleFla sl.Me2 bun.denF, M2 := scaleFla sl.M2 bun.denF,
    lamEar := scaleFla sl.lamEar bun.denF, lamG := scaleFla sl.lamG bun.denF,
    mu2Lo := scaleFla sl.mu2Lo bun.denF, mu2Hi := scaleFla sl.mu2Hi bun.denF,
    mu3Lo := scaleFla sl.mu3Lo bun.denF, mu3Hi := scaleFla sl.mu3Hi bun.denF,
    X := sl.X.map (fun v => scaleFla v bun.denF),
    Y := sl.Y.map (fun v => scaleFla v bun.denF),
    Z := sl.Z.map (fun v => scaleFla v bun.denF),
    halfNeg, negInf, nPB, nQ, nT, nP := pairs.size, pairs }

/-- Build and check one `Psi` block at index `bi`. -/
def buildCheckedPsiBlock (p : AutoParams) (c : SliceCtx) (pot : K4PotSlice)
    (tauBnd : Array VKey) (getTauAllI : VKey → Option Nat) (getFaceVal : FKey → Option Int)
    (psiSigs : Array DPState) (svKeys : Array VKey) (bi : Nat) : Option K4PsiBlock := do
  let gScale := gScaleOfBits pot.gBits
  let mStride := if c.nT > 1 then c.nT * (c.nT - 1) else 0
  let sk := svKeys.getD bi default
  let fe ← buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tSD_L tSD_M
  let me ← buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tSD_M tSD_M
  let le ← buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tSD_M tSD_R
  let blk ← reconstructK4PsiBlock c.nT c.halfNeg pot.sent gScale pot.psiMnd (bi * mStride) fe me le
  if checkK4PsiBlockFast blk then some blk else none

private theorem reconstructK4PsiBlock_fields {nT : Nat} {halfNeg sent gScale : Int}
    {psiMnd : Array Int} {off : Nat} {fe me le : Array (Nat × Nat × Int)} {blk : K4PsiBlock}
    (h : reconstructK4PsiBlock nT halfNeg sent gScale psiMnd off fe me le = some blk) :
    blk.firstEdges = fe ∧ blk.midEdges = me ∧ blk.lastEdges = le ∧
    blk.nT = nT ∧ blk.halfNeg = halfNeg := by
  unfold reconstructK4PsiBlock at h
  by_cases hbad : (decide (halfNeg ≥ 0) || decide (off + (if nT > 1 then nT * (nT - 1) else 0) > psiMnd.size)) = true
  · simp only [hbad, ↓reduceIte] at h; cases h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    cases h1 : buildPsiFMAux nT halfNeg
        (unpackPsiMAux nT (halfNeg * 2) sent gScale psiMnd 0 off (Array.emptyWithCapacity nT))
        fe 0 (Array.replicate nT (Array.replicate nT (halfNeg * 2))) with
    | none => rw [h1] at h; cases h
    | some matFM =>
      rw [h1] at h; dsimp only at h
      cases h2 : buildPsiDAux nT halfNeg matFM le 0 (Array.replicate nT (Array.replicate nT (halfNeg * 2))) with
      | none => rw [h2] at h; cases h
      | some matD =>
        rw [h2] at h
        cases h
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem buildCheckedPsiBlock_sound {p : AutoParams} {c : SliceCtx} {pot : K4PotSlice}
    {tauBnd : Array VKey} {getTauAllI : VKey → Option Nat} {getFaceVal : FKey → Option Int}
    {psiSigs : Array DPState} {svKeys : Array VKey} {bi : Nat} {blk : K4PsiBlock}
    (h : buildCheckedPsiBlock p c pot tauBnd getTauAllI getFaceVal psiSigs svKeys bi = some blk) :
    checkK4PsiBlock blk = true ∧
    let sk := svKeys.getD bi default
    ∃ fe me le,
      buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tSD_L tSD_M = some fe ∧
      buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tSD_M tSD_M = some me ∧
      buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tSD_M tSD_R = some le ∧
      blk.firstEdges = fe ∧ blk.midEdges = me ∧ blk.lastEdges = le ∧
      blk.nT = c.nT ∧ blk.halfNeg = c.halfNeg := by
  unfold buildCheckedPsiBlock at h
  simp only [Option.bind_eq_bind] at h
  cases hfe : buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs (svKeys.getD bi default) tSD_L tSD_M with
  | none => rw [hfe] at h; cases h
  | some fe =>
    rw [hfe] at h; simp only [Option.bind] at h
    cases hme : buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs (svKeys.getD bi default) tSD_M tSD_M with
    | none => rw [hme] at h; cases h
    | some me =>
      rw [hme] at h; dsimp only at h
      cases hle : buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs (svKeys.getD bi default) tSD_M tSD_R with
      | none => rw [hle] at h; cases h
      | some le =>
        rw [hle] at h; dsimp only at h
        cases hrec : reconstructK4PsiBlock c.nT c.halfNeg pot.sent (gScaleOfBits pot.gBits) pot.psiMnd
            (bi * if c.nT > 1 then c.nT * (c.nT - 1) else 0) fe me le with
        | none => rw [hrec] at h; cases h
        | some b0 =>
          rw [hrec] at h; dsimp only at h
          by_cases hfast : checkK4PsiBlockFast b0 = true
          · simp only [hfast, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hchk : checkK4PsiBlock b0 = true := by rwa [← checkK4PsiBlockFast_eq]
            have hf := reconstructK4PsiBlock_fields hrec
            exact ⟨hchk, fe, me, le, hfe, hme, hle, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
          · simp only [hfast] at h; cases h

/-- Stage 1 of `initSliceEnv`: decode donor, header guards, dimensions, and budget. -/
structure SlicePrep where
  bun : K4RawBundle
  sl : K4RawSlice
  pot : K4PotSlice
  knd : K4Kind
  dm : DonorMaps
  p : AutoParams
  c : SliceCtx
  isD1Prune : Bool
  tauBnd : Array VKey
  tauInt : Array VKey
  activeTaus : Array VKey
  tauAll : Array VKey
  sigs : Array DPState
  gbs : Array Nat
  keptQBs : Array (DPState × VKey × Nat)

def initSlicePrep (bun : K4RawBundle) (sl : K4RawSlice) (pot : K4PotSlice)
    (bFullOverride : Option Nat := none) : Option SlicePrep :=
  if sl.brGuard != 0 || sl.nu != 0 || !checkU30Scale bun.uNum bun.uDen then none
  else if bun.kind != 102 && !sl.exclCore.isEmpty then none
  else
    match decodeK4KindNat bun.kind, bun.donors[sl.pid]? with
    | some knd, some ds =>
      match buildDonorMaps ds with
      | none => none
      | some dm =>
        let p := sliceAutoParams bun sl
        let pairs := getPairs sl.e1 sl.e2 sl.a
        let tauBnd := buildTauBnd p
        let tauInt := buildTauInt p
        let sigs := buildSigmas p
        let gbs := buildGbs p
        let isD1Prune := sl.d == 1 && p.pruneD1
        let activeTaus := activeTausOf p
        let activeTau (t : VKey) : Bool := isActiveTau p activeTaus t
        let tauAll := tauAllOf p
        let keptQBs : Array (DPState × VKey × Nat) :=
          sigs.foldl (init := #[]) fun a1 s =>
            if isD1Prune && s.xb != 0 then a1
            else tauBnd.foldl (init := a1) fun a2 t =>
              if !activeTau t then a2
              else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
        let nQ := keptQBs.size * pairs.size
        let nPB := if sl.useN3 == 1 then 2 else 1
        let nT := if isD1Prune then (tauBnd.filter activeTau).size else tauBnd.size
        let c := buildSliceCtx bun sl dm bFullOverride nQ nPB nT
        if !checkHeaderGuards c || !checkBudget c then none
        else if pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT then none
        else some {
          bun, sl, pot, knd, dm, p, c, isD1Prune, tauBnd, tauInt, activeTaus,
          tauAll, sigs, gbs, keptQBs
        }
    | _, _ => none

/-- current of `initSliceEnv`: verified K2 bound lookup tables, index maps, and `pi0`/`pi2`. -/
structure SliceTables where
  faceKeys : Array FKey
  padKeys : Array FKey
  bndKeys : Array BSpec
  faceBounds : Array Int
  padBounds : Array Int
  bndBounds : Array Int
  faceIdxMap : FastMap FKey
  padIdxMap : FastMap FKey
  bndIdxMap : FastMap BSpec
  tauAllIdx : FastMap VKey
  qbIdxMap : FastMap (DPState × VKey × Nat)
  certPTau : Array Int
  certX : Array Int
  certY : Array Int
  certZ : Array Int
  pi0 : Array Int
  pi2 : Array Int

def initSliceTables (cache : K2VerifiedCache) (pr : SlicePrep) : Option SliceTables :=
  let (fSet, bSet) := collectUsedSets pr.p
  let fKeys := fSet.toSorted cmpFKey
  let faceKeys := fKeys.filter fun f => f.tag != tPAD
  let padKeys := fKeys.filter fun f => f.tag == tPAD
  let bndKeys := bSet.toSorted cmpBSpec
  match faceKeys.mapM (lookupFaceVerified cache pr.dm pr.bun.den),
        padKeys.mapM (lookupFaceVerified cache pr.dm pr.bun.den),
        bndKeys.mapM (lookupBndVerified cache pr.bun pr.dm),
        buildIndexMap faceKeys, buildIndexMap padKeys, buildIndexMap bndKeys,
        buildIndexMap pr.tauAll, buildIndexMap pr.keptQBs, expandK4Pi02 pr.pot with
  | some faceBounds, some padBounds, some bndBounds,
    some faceIdxMap, some padIdxMap, some bndIdxMap,
    some tauAllIdx, some qbIdxMap, some (pi0, pi2) =>
    let certPTau := Array.ofFn fun i : Fin pr.tauAll.size =>
      (pr.dm.pMap.getOpt (pr.tauAll.getD i.val default)).getD 0
    let certX := Array.ofFn fun i : Fin pr.tauAll.size => pr.c.X.getD i.val 0
    let certY := Array.ofFn fun i : Fin pr.tauAll.size => pr.c.Y.getD i.val 0
    let certZ := Array.ofFn fun i : Fin pr.tauAll.size => pr.c.Z.getD i.val 0
    some {
      faceKeys, padKeys, bndKeys, faceBounds, padBounds, bndBounds,
      faceIdxMap, padIdxMap, bndIdxMap, tauAllIdx, qbIdxMap,
      certPTau, certX, certY, certZ, pi0, pi2
    }
  | _, _, _, _, _, _, _, _, _ => none

/-- Construct the verified `SliceEnv` for one slice from a verified K2 cache,
verifying header guards, `N = 30` scale, potential dimensions, budget, K2 cache
lookups, potential expansion, and all `Psi` blocks (`checkK4PsiBlockFast`). -/
def initSliceEnv (cache : K2VerifiedCache) (bun : K4RawBundle) (sl : K4RawSlice)
    (pot : K4PotSlice) (bFullOverride : Option Nat := none) : Option SliceEnv :=
  match initSlicePrep bun sl pot bFullOverride with
  | none => none
  | some pr =>
    match initSliceTables cache pr with
    | none => none
    | some tb =>
      let psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      let svKeys := (psiSigs.foldl (init := FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted cmpVKey
      if svKeys.size != pr.pot.nBlk then none
      else
        let getTauAllI (t : VKey) : Option Nat := do
          let v ← tb.tauAllIdx.getOpt t
          if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none
        let getFaceVal (f : FKey) : Option Int := do
          let v ← tb.faceIdxMap.getOpt f
          if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none
        match buildIndexMap svKeys,
              (List.range svKeys.size).toArray.mapM
                (buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd getTauAllI getFaceVal psiSigs svKeys) with
        | some skMap, some psiBlks =>
          some {
            bun := pr.bun, sl := pr.sl, pot := pr.pot, knd := pr.knd, dm := pr.dm,
            p := pr.p, c := pr.c, isD1Prune := pr.isD1Prune,
            tauBnd := pr.tauBnd, tauInt := pr.tauInt, activeTaus := pr.activeTaus,
            tauAll := pr.tauAll, sigs := pr.sigs, gbs := pr.gbs, keptQBs := pr.keptQBs,
            faceKeys := tb.faceKeys, padKeys := tb.padKeys, bndKeys := tb.bndKeys,
            faceBounds := tb.faceBounds, padBounds := tb.padBounds, bndBounds := tb.bndBounds,
            faceIdxMap := tb.faceIdxMap, padIdxMap := tb.padIdxMap, bndIdxMap := tb.bndIdxMap,
            tauAllIdx := tb.tauAllIdx, qbIdxMap := tb.qbIdxMap,
            certPTau := tb.certPTau, certX := tb.certX, certY := tb.certY, certZ := tb.certZ,
            svKeys, skMap, psiBlks, pi0 := tb.pi0, pi2 := tb.pi2
          }
        | _, _ => none

/-- Soundness invariants extracted directly from `initSliceEnv = some env`. -/
structure SliceEnvWF (eval : K2EvaluatorSpec) (env : SliceEnv) : Prop where
  u30 : checkU30Scale env.bun.uNum env.bun.uDen = true
  kind_eq : decodeK4KindNat env.bun.kind = some env.knd
  ckind_eq : env.c.kind = env.bun.kind
  excl_non102 : env.bun.kind ≠ 102 → env.sl.exclCore = #[]
  hdr_ok : checkHeaderGuards env.c = true
  bgt_ok : checkBudget env.c = true
  pot_dims : env.pot.nPB = env.c.nPB ∧ env.pot.nQ = env.c.nQ ∧ env.pot.nT = env.c.nT
  pi0_sz : env.pi0.size = env.nL
  pi2_sz : env.pi2.size = env.nL
  nPB_eq : env.c.nPB = if env.c.useN3 then 2 else 1
  nQ_eq : env.c.nQ = env.keptQBs.size * env.c.nP
  nP_eq : env.c.nP = env.c.pairs.size
  pairs_eq : env.c.pairs = getPairs env.c.e1 env.c.e2 env.c.a
  p_a_eq : env.p.a = env.c.a
  sigs_eq : env.sigs = buildSigmas env.p
  nT_eq_not_prune : env.isD1Prune = false → env.c.nT = env.tauBnd.size
  halfNeg_eq : env.c.halfNeg = k4HalfNeg
  negInf_eq : env.c.negInf = env.c.halfNeg * 2
  face_sz : env.faceBounds.size = env.faceKeys.size
  pad_sz : env.padBounds.size = env.padKeys.size
  bnd_sz : env.bndBounds.size = env.bndKeys.size
  face_cert : ∀ i < env.faceBounds.size,
    ∃ sp, toUnshiftedFaceSpec env.dm env.bun.den (env.faceKeys.getD i default) = some sp ∧
      K2FaceCert sp (env.faceBounds.getD i 0)
  pad_cert : ∀ i < env.padBounds.size,
    ∃ pp, toUnshiftedPadParams env.dm env.bun.den (env.padKeys.getD i default) = some pp ∧
      K2PadCert pp (env.padBounds.getD i 0)
  bnd_cert : ∀ i < env.bndBounds.size,
    ∃ bsp, toUnshiftedBoundarySpec env.bun env.dm (env.bndKeys.getD i default) = some bsp ∧
      K2BoundaryCert bsp (env.bndBounds.getD i 0)
  pTau_sz : env.certPTau.size = env.tauAll.size
  pTau_getD : ∀ i < env.tauAll.size,
    env.certPTau.getD i 0 = (env.dm.pMap.getOpt (env.tauAll.getD i default)).getD 0
  x_sz : env.certX.size = env.tauAll.size
  x_getD : ∀ i < env.tauAll.size, env.certX.getD i 0 = env.c.X.getD i 0
  y_sz : env.certY.size = env.tauAll.size
  y_getD : ∀ i < env.tauAll.size, env.certY.getD i 0 = env.c.Y.getD i 0
  z_sz : env.certZ.size = env.tauAll.size
  z_getD : ∀ i < env.tauAll.size, env.certZ.getD i 0 = env.c.Z.getD i 0
  tauAllIdx_wf : FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.tauAll.size ∧
    env.tauAll.getD v.toNat default = k) env.tauAllIdx
  qbIdxMap_wf : FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.keptQBs.size ∧
    env.keptQBs.getD v.toNat default = k) env.qbIdxMap
  skMap_wf : FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < env.svKeys.size ∧
    env.svKeys.getD v.toNat default = k) env.skMap
  psi_sz : env.psiBlks.size = env.svKeys.size
  psi_ok : env.psiBlks.toList.all checkK4PsiBlock = true
  psi_spec : ∀ bi < env.svKeys.size,
    let sk := env.svKeys.getD bi default
    let blk := env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
    let psiSigs := if env.isD1Prune then #[] else env.sigs.filter (fun s => s.xb == 2)
    let getFaceVal (f : FKey) : Option Int :=
      (env.faceSlotOpt f).map Prod.snd
    ∃ fe me le,
      buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigs sk tSD_L tSD_M = some fe ∧
      buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigs sk tSD_M tSD_M = some me ∧
      buildPsiStageEdges env.p env.c env.tauBnd env.getTauAllI getFaceVal psiSigs sk tSD_M tSD_R = some le ∧
      blk.firstEdges = fe ∧ blk.midEdges = me ∧ blk.lastEdges = le ∧
      blk.nT = env.c.nT ∧ blk.halfNeg = env.c.halfNeg

private theorem array_mapM_size {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) : ys.size = xs.size := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : xs.toList.mapM f with
  | none => simp [hm] at h
  | some l =>
    simp only [hm, Option.map_eq_map, Option.map, Option.some.injEq] at h
    subst h
    have hlen : l.length = xs.toList.length := by
      have aux : ∀ (as : List α) (bs : List β), as.mapM f = some bs → bs.length = as.length := by
        intro as
        induction as with
        | nil => intro bs hbs; simp at hbs; subst hbs; rfl
        | cons x rest ih =>
          intro bs hbs
          simp only [List.mapM_cons, Option.bind_eq_bind] at hbs
          cases hfx : f x with
          | none => rw [hfx] at hbs; cases hbs
          | some y =>
            rw [hfx] at hbs; simp only [Option.bind] at hbs
            cases hmr : rest.mapM f with
            | none => rw [hmr] at hbs; cases hbs
            | some ys' =>
              rw [hmr] at hbs; simp only [Option.pure_def, Option.some.injEq] at hbs
              subst hbs; simp [ih ys' hmr]
      exact aux xs.toList l hm
    simpa using hlen

/-- Helper: `Array.mapM` succeeds implies size equality and pointwise success. -/
private theorem array_mapM_some {α β : Type} [Inhabited α] [Inhabited β]
    {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    ys.size = xs.size ∧ ∀ i < xs.size, f (xs.getD i default) = some (ys.getD i default) := by
  have hL : xs.toList.mapM f = some ys.toList := by
    rw [Array.mapM_eq_mapM_toList] at h
    cases hm : xs.toList.mapM f with
    | none => simp [hm] at h
    | some l =>
      simp only [hm, Option.map_eq_map, Option.map, Option.some.injEq] at h
      subst h; simp
  have hgo : ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ i < l.length, f (l.getD i default) = some (r.getD i default) := by
    intro l
    induction l with
    | nil =>
      intro r hr
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hr
      subst hr; exact ⟨rfl, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro r hr
      simp only [List.mapM_cons, Option.bind_eq_bind] at hr
      cases hfa : f a with
      | none => simp [hfa] at hr
      | some b =>
        simp only [hfa, Option.bind] at hr
        cases hrest : rest.mapM f with
        | none => simp [hrest] at hr
        | some rs =>
          simp only [hrest, Option.pure_def, Option.some.injEq] at hr
          subst hr
          obtain ⟨hlen, hpt⟩ := ih rs hrest
          refine ⟨by simp [hlen], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hfa
          | succ k => exact hpt k (by simpa using hi)
  obtain ⟨hlen, hpt⟩ := hgo xs.toList ys.toList hL
  have hszEq : ys.size = xs.size := by
    rw [← Array.length_toList, hlen, Array.length_toList]
  refine ⟨hszEq, fun i hi => ?_⟩
  have h1 := hpt i (by simpa using hi)
  have hx : xs.toList.getD i default = xs.getD i default := by
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
      List.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi]
    rfl
  have hy : ys.toList.getD i default = ys.getD i default := by
    have hyi : i < ys.size := by rw [hszEq]; exact hi
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
      List.getElem?_eq_getElem (by simpa using hyi), Array.getElem?_eq_getElem hyi]
    rfl
  rwa [hx, hy] at h1

private theorem initSlicePrep_wf {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {pr : SlicePrep}
    (h : initSlicePrep bun sl pot bFullOverride = some pr) :
    pr.bun = bun ∧ pr.sl = sl ∧ pr.pot = pot ∧ pr.p = sliceAutoParams bun sl ∧
    checkU30Scale pr.bun.uNum pr.bun.uDen = true ∧
    decodeK4KindNat pr.bun.kind = some pr.knd ∧
    (pr.bun.kind ≠ 102 → pr.sl.exclCore = #[]) ∧
    checkHeaderGuards pr.c = true ∧ checkBudget pr.c = true ∧
    0 < pr.bun.den ∧
    (pr.pot.nPB = pr.c.nPB ∧ pr.pot.nQ = pr.c.nQ ∧ pr.pot.nT = pr.c.nT) ∧
    pr.c.nPB = (if pr.c.useN3 then 2 else 1) ∧
    pr.c.nQ = pr.keptQBs.size * pr.c.nP ∧
    pr.c.nP = pr.c.pairs.size ∧
    pr.c.halfNeg = k4HalfNeg ∧ pr.c.negInf = pr.c.halfNeg * 2 ∧
    pr.c.BFull = bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0)) ∧
    pr.c.B = sl.B ∧ pr.c.K = sl.K ∧ pr.c.d = sl.d ∧ pr.c.e1 = sl.e1 ∧
    pr.c.a = sl.a ∧ pr.c.e2 = sl.e2 ∧ pr.c.fLo = sl.fLo ∧ pr.c.fHi = sl.fHi ∧
    pr.c.sMin = sl.sMin ∧ pr.c.exactS = (sl.exactS == 1) ∧ pr.c.allowS1 = (sl.allowS1 == 1) ∧
    pr.c.maxC2 = (sl.maxC2 == 1) ∧ pr.c.gThr = sl.gThrPrice ∧ pr.c.nTarget = bun.nTarget ∧
    pr.c.kind = pr.bun.kind ∧ pr.c.pairs = getPairs pr.c.e1 pr.c.e2 pr.c.a ∧
    pr.p.a = pr.c.a ∧ pr.sigs = buildSigmas pr.p ∧
    (pr.isD1Prune = false → pr.c.nT = pr.tauBnd.size) := by
  unfold initSlicePrep at h
  by_cases h1 : (sl.brGuard != 0 || sl.nu != 0 || !checkU30Scale bun.uNum bun.uDen) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      have hu30 : checkU30Scale bun.uNum bun.uDen = true := by
        cases hu : checkU30Scale bun.uNum bun.uDen <;> simp [hu] at h1 ⊢
      have hexclNon102 : bun.kind ≠ 102 → sl.exclCore = #[] := by
        intro hne
        have hneB : (bun.kind != 102) = true := by simp [hne]
        have hEmp : sl.exclCore.isEmpty = true := by
          cases he : sl.exclCore.isEmpty <;> simp [hneB, he] at h2 ⊢
        exact Array.isEmpty_iff.mp hEmp
      cases hknd : decodeK4KindNat bun.kind with
      | none => rw [hknd] at h; cases h
      | some knd =>
        cases hds : bun.donors[sl.pid]? with
        | none => rw [hknd, hds] at h; cases h
        | some ds =>
          rw [hknd, hds] at h
          dsimp only at h
          cases hdm : buildDonorMaps ds with
          | none => rw [hdm] at h; cases h
          | some dm =>
            rw [hdm] at h
            dsimp only at h
            set p := sliceAutoParams bun sl
            set pairs := getPairs sl.e1 sl.e2 sl.a
            set tauBnd := buildTauBnd p
            set sigs := buildSigmas p
            set gbs := buildGbs p
            set isD1Prune := sl.d == 1 && p.pruneD1
            set activeTaus := activeTausOf p
            set activeTau : VKey → Bool := fun t => isActiveTau p activeTaus t
            set keptQBs : Array (DPState × VKey × Nat) :=
              sigs.foldl (init := #[]) fun a1 s =>
                if isD1Prune && s.xb != 0 then a1
                else tauBnd.foldl (init := a1) fun a2 t =>
                  if !activeTau t then a2
                  else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
            set nQ := keptQBs.size * pairs.size
            set nPB := if sl.useN3 == 1 then 2 else 1
            set nT := if isD1Prune then (tauBnd.filter activeTau).size else tauBnd.size
            set c := buildSliceCtx bun sl dm bFullOverride nQ nPB nT
            by_cases hguard : (!checkHeaderGuards c || !checkBudget c) = true
            · simp only [hguard, ↓reduceIte] at h; cases h
            · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hdims : (pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT) = true
              · simp only [hdims, ↓reduceIte] at h; cases h
              · simp only [hdims, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                have hHdrOk : checkHeaderGuards c = true := by
                  cases hh : checkHeaderGuards c <;> simp [hh] at hguard ⊢
                have hBgtOk : checkBudget c = true := by
                  cases hb : checkBudget c <;> simp [hb] at hguard ⊢
                have hdenPos : 0 < bun.den := by
                  have hh := hHdrOk
                  unfold checkHeaderGuards at hh
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
                  exact hh.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
                have hPotD : pot.nPB = nPB ∧ pot.nQ = nQ ∧ pot.nT = nT := by
                  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hdims
                  exact ⟨hdims.1.1, hdims.1.2, hdims.2⟩
                exact ⟨rfl, rfl, rfl, rfl, hu30, hknd, hexclNon102, hHdrOk, hBgtOk, hdenPos,
                  hPotD, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hnp => by
                    dsimp only at hnp; dsimp only [c, buildSliceCtx, nT]; rw [hnp]; rfl⟩

private theorem initSliceTables_wf {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {pr : SlicePrep} {tb : SliceTables}
    (hcache : K2CacheVerified eval cache) (hdenPos : 0 < pr.bun.den)
    (hu30 : checkU30Scale pr.bun.uNum pr.bun.uDen = true)
    (h : initSliceTables cache pr = some tb) :
    tb.pi0.size = pr.pot.nPB * pr.pot.nQ ∧
    tb.pi2.size = pr.pot.nPB * pr.pot.nQ ∧
    tb.faceBounds.size = tb.faceKeys.size ∧
    tb.padBounds.size = tb.padKeys.size ∧
    tb.bndBounds.size = tb.bndKeys.size ∧
    (∀ i < tb.faceBounds.size,
      ∃ sp, toUnshiftedFaceSpec pr.dm pr.bun.den (tb.faceKeys.getD i default) = some sp ∧
        K2FaceCert sp (tb.faceBounds.getD i 0)) ∧
    (∀ i < tb.padBounds.size,
      ∃ pp, toUnshiftedPadParams pr.dm pr.bun.den (tb.padKeys.getD i default) = some pp ∧
        K2PadCert pp (tb.padBounds.getD i 0)) ∧
    (∀ i < tb.bndBounds.size,
      ∃ bsp, toUnshiftedBoundarySpec pr.bun pr.dm (tb.bndKeys.getD i default) = some bsp ∧
        K2BoundaryCert bsp (tb.bndBounds.getD i 0)) ∧
    tb.certPTau.size = pr.tauAll.size ∧
    (∀ i < pr.tauAll.size, tb.certPTau.getD i 0 = (pr.dm.pMap.getOpt (pr.tauAll.getD i default)).getD 0) ∧
    tb.certX.size = pr.tauAll.size ∧
    (∀ i < pr.tauAll.size, tb.certX.getD i 0 = pr.c.X.getD i 0) ∧
    tb.certY.size = pr.tauAll.size ∧
    (∀ i < pr.tauAll.size, tb.certY.getD i 0 = pr.c.Y.getD i 0) ∧
    tb.certZ.size = pr.tauAll.size ∧
    (∀ i < pr.tauAll.size, tb.certZ.getD i 0 = pr.c.Z.getD i 0) ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < pr.tauAll.size ∧ pr.tauAll.getD v.toNat default = k) tb.tauAllIdx ∧
    FastMapWF (fun k v => 0 ≤ v ∧ v.toNat < pr.keptQBs.size ∧ pr.keptQBs.getD v.toNat default = k) tb.qbIdxMap := by
  unfold initSliceTables at h
  dsimp only at h
  set fKeys := (collectUsedSets pr.p).1.toSorted cmpFKey
  set faceKeys := fKeys.filter fun f => f.tag != tPAD
  set padKeys := fKeys.filter fun f => f.tag == tPAD
  set bndKeys := (collectUsedSets pr.p).2.toSorted cmpBSpec
  cases hFB : faceKeys.mapM (lookupFaceVerified cache pr.dm pr.bun.den) with
  | none => rw [hFB] at h; cases h
  | some faceBounds =>
    cases hPB : padKeys.mapM (lookupFaceVerified cache pr.dm pr.bun.den) with
    | none => rw [hFB, hPB] at h; cases h
    | some padBounds =>
      cases hBB : bndKeys.mapM (lookupBndVerified cache pr.bun pr.dm) with
      | none => rw [hFB, hPB, hBB] at h; cases h
      | some bndBounds =>
        cases hFM : buildIndexMap faceKeys with
        | none => rw [hFB, hPB, hBB, hFM] at h; cases h
        | some faceIdxMap =>
          cases hPM : buildIndexMap padKeys with
          | none => rw [hFB, hPB, hBB, hFM, hPM] at h; cases h
          | some padIdxMap =>
            cases hBM : buildIndexMap bndKeys with
            | none => rw [hFB, hPB, hBB, hFM, hPM, hBM] at h; cases h
            | some bndIdxMap =>
              cases hTM : buildIndexMap pr.tauAll with
              | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM] at h; cases h
              | some tauAllIdx =>
                cases hQM : buildIndexMap pr.keptQBs with
                | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM] at h; cases h
                | some qbIdxMap =>
                  cases hPi : expandK4Pi02 pr.pot with
                  | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM, hPi] at h; cases h
                  | some piPair =>
                    rcases piPair with ⟨pi0, pi2⟩
                    rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM, hPi] at h
                    cases h
                    have hpiSz := expandK4Pi02_size hPi
                    have hFBs := array_mapM_some hFB
                    have hPBs := array_mapM_some hPB
                    have hBBs := array_mapM_some hBB
                    refine ⟨hpiSz.1, hpiSz.2, hFBs.1, hPBs.1, hBBs.1, ?_, ?_, ?_,
                      by simp, fun i hi => ?_, by simp, fun i hi => ?_,
                      by simp, fun i hi => ?_, by simp, fun i hi => ?_,
                      buildIndexMap_wf hTM, buildIndexMap_wf hQM⟩
                    · intro i hi
                      have hi' : i < faceKeys.size := by rw [← hFBs.1]; exact hi
                      have hmem := Array.getElem_mem hi'
                      have hnotPad : (faceKeys.getD i default).tag ≠ tPAD := by
                        have h1 := (Array.mem_filter.mp hmem).2
                        have hget : faceKeys.getD i default = faceKeys[i]'hi' := by
                          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
                        rw [hget]; simpa using h1
                      exact lookupFaceVerified_face_sound hcache hdenPos hnotPad (hFBs.2 i hi')
                    · intro i hi
                      have hi' : i < padKeys.size := by rw [← hPBs.1]; exact hi
                      have hmem := Array.getElem_mem hi'
                      have hpad : (padKeys.getD i default).tag = tPAD := by
                        have h1 := (Array.mem_filter.mp hmem).2
                        have hget : padKeys.getD i default = padKeys[i]'hi' := by
                          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
                        rw [hget]; simpa using h1
                      exact lookupFaceVerified_pad_sound hcache hpad (hPBs.2 i hi')
                    · intro i hi
                      have hi' : i < bndKeys.size := by rw [← hBBs.1]; exact hi
                      exact lookupBndVerified_sound hcache hdenPos hu30 (hBBs.2 i hi')
                    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]),
                        Option.getD_some, Array.getElem_ofFn]
                    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]),
                        Option.getD_some, Array.getElem_ofFn]
                    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]),
                        Option.getD_some, Array.getElem_ofFn]
                    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]),
                        Option.getD_some, Array.getElem_ofFn]

theorem initSliceEnv_wf {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    SliceEnvWF eval env ∧
    env.bun = bun ∧ env.sl = sl ∧ env.pot = pot ∧ env.p = sliceAutoParams bun sl ∧
    env.c.BFull = bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0)) ∧
    env.c.B = sl.B ∧ env.c.K = sl.K ∧ env.c.d = sl.d ∧ env.c.e1 = sl.e1 ∧
    env.c.a = sl.a ∧ env.c.e2 = sl.e2 ∧ env.c.fLo = sl.fLo ∧ env.c.fHi = sl.fHi ∧
    env.c.sMin = sl.sMin ∧ env.c.exactS = (sl.exactS == 1) ∧ env.c.allowS1 = (sl.allowS1 == 1) ∧
    env.c.maxC2 = (sl.maxC2 == 1) ∧ env.c.gThr = sl.gThrPrice ∧ env.c.nTarget = bun.nTarget := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    have hPW := initSlicePrep_wf hpr
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      have hTW := initSliceTables_wf hcache hPW.2.2.2.2.2.2.2.2.2.1 hPW.2.2.2.2.1 htb
      set psiSigs : Array DPState := if pr.isD1Prune then #[] else pr.sigs.filter (fun s => s.xb == 2)
      set svKeys := (psiSigs.foldl (init := FastSet.empty 16) fun acc s =>
        acc.add (if pr.c.a == 1 then s.sv else s.svStd)).toSorted cmpVKey
      by_cases hsvSz : (svKeys.size != pr.pot.nBlk) = true
      · simp only [hsvSz, ↓reduceIte] at hinit; cases hinit
      · simp only [hsvSz, Bool.false_eq_true, ↓reduceIte] at hinit
        let getTauAllI (t : VKey) : Option Nat := do
          let v ← tb.tauAllIdx.getOpt t
          if 0 ≤ v && v.toNat < pr.tauAll.size then some v.toNat else none
        let getFaceVal (f : FKey) : Option Int := do
          let v ← tb.faceIdxMap.getOpt f
          if 0 ≤ v && v.toNat < tb.faceBounds.size then some (tb.faceBounds.getD v.toNat 0) else none
        cases hSK : buildIndexMap svKeys with
        | none => rw [hSK] at hinit; cases hinit
        | some skMap =>
          cases hPsi : (List.range svKeys.size).toArray.mapM
              (buildCheckedPsiBlock pr.p pr.c pr.pot pr.tauBnd getTauAllI getFaceVal psiSigs svKeys) with
          | none => rw [hSK, hPsi] at hinit; cases hinit
          | some psiBlks =>
            rw [hSK, hPsi] at hinit; cases hinit
            let _ : Inhabited K4PsiBlock := ⟨⟨0, -1, #[], #[], #[], #[], #[], #[]⟩⟩
            have hPsis := array_mapM_some hPsi
            have hEachPsi : ∀ bi < svKeys.size,
                let blk := psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
                checkK4PsiBlock blk = true ∧
                ∃ fe me le,
                  buildPsiStageEdges pr.p pr.c pr.tauBnd getTauAllI getFaceVal psiSigs
                    (svKeys.getD bi default) tSD_L tSD_M = some fe ∧
                  buildPsiStageEdges pr.p pr.c pr.tauBnd getTauAllI getFaceVal psiSigs
                    (svKeys.getD bi default) tSD_M tSD_M = some me ∧
                  buildPsiStageEdges pr.p pr.c pr.tauBnd getTauAllI getFaceVal psiSigs
                    (svKeys.getD bi default) tSD_M tSD_R = some le ∧
                  blk.firstEdges = fe ∧ blk.midEdges = me ∧ blk.lastEdges = le ∧
                  blk.nT = pr.c.nT ∧ blk.halfNeg = pr.c.halfNeg := by
              intro bi hbi
              have h1 := hPsis.2 bi (by simpa using hbi)
              have hgetI : (List.range svKeys.size).toArray.getD bi default = bi := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hbi),
                  Option.getD_some]
                simp
              rw [hgetI] at h1
              exact buildCheckedPsiBlock_sound h1
            have hgetFaceEq : (fun f : FKey =>
                ((do let v ← tb.faceIdxMap.getOpt f
                     if 0 ≤ v && v.toNat < tb.faceBounds.size then
                       some (v.toNat, tb.faceBounds.getD v.toNat 0)
                     else none) : Option (Nat × Int)).map Prod.snd) = getFaceVal := by
              funext f; dsimp only [getFaceVal]
              cases h1 : tb.faceIdxMap.getOpt f with
              | none => rfl
              | some v => simp only [Option.bind_eq_bind, Option.bind]; split_ifs <;> rfl
            rcases hPW with ⟨hbun, hsl, hpot, hp, hu30, hknd, hexcl, hhdr, hbgt, _, hpotD,
              hnPB, hnQ, hnP, hhn, hni, hBF, hB, hK, hd, he1, ha, he2, hfLo, hfHi, hsMin,
              hexS, hallowS1, hmaxC2, hgThr, hnTgt, hckEq, hpairsEq, hpaEq, hsigsEq, hnTnp⟩
            rcases hTW with ⟨hpi0, hpi2, hfsz, hpsz, hbsz, hfcert, hpcert, hbcert,
              hpTsz, hpTget, hXsz, hXget, hYsz, hYget, hZsz, hZget, hTMwf, hQMwf⟩
            refine ⟨?_, hbun, hsl, hpot, hp, hBF, hB, hK, hd, he1, ha, he2, hfLo, hfHi,
              hsMin, hexS, hallowS1, hmaxC2, hgThr, hnTgt⟩
            exact
              { u30 := hu30, kind_eq := hknd, ckind_eq := hckEq, excl_non102 := hexcl, hdr_ok := hhdr, bgt_ok := hbgt,
                pot_dims := hpotD,
                pi0_sz := by simpa [SliceEnv.nL, hpotD.1, hpotD.2.1] using hpi0,
                pi2_sz := by simpa [SliceEnv.nL, hpotD.1, hpotD.2.1] using hpi2,
                nPB_eq := hnPB, nQ_eq := hnQ, nP_eq := hnP, pairs_eq := hpairsEq,
                p_a_eq := hpaEq, sigs_eq := hsigsEq, nT_eq_not_prune := hnTnp,
                halfNeg_eq := hhn, negInf_eq := hni,
                face_sz := hfsz, pad_sz := hpsz, bnd_sz := hbsz,
                face_cert := hfcert, pad_cert := hpcert, bnd_cert := hbcert,
                pTau_sz := hpTsz, pTau_getD := hpTget, x_sz := hXsz, x_getD := hXget,
                y_sz := hYsz, y_getD := hYget, z_sz := hZsz, z_getD := hZget,
                tauAllIdx_wf := hTMwf, qbIdxMap_wf := hQMwf, skMap_wf := buildIndexMap_wf hSK,
                psi_sz := by simpa using hPsis.1,
                psi_ok := by
                  rw [List.all_eq_true]
                  intro blk hblk
                  rw [Array.mem_toList_iff] at hblk
                  obtain ⟨bi, hbi, rfl⟩ := Array.mem_iff_getElem.mp hblk
                  have hbi' : bi < svKeys.size := by rw [hPsis.1] at hbi; simpa using hbi
                  have heq : psiBlks[bi]'hbi = psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩ := by
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hbi, Option.getD_some]
                  rw [heq]; exact (hEachPsi bi hbi').1,
                psi_spec := fun bi hbi => by
                  dsimp only [SliceEnv.getTauAllI, SliceEnv.faceSlotOpt]
                  rw [hgetFaceEq]
                  exact (hEachPsi bi hbi).2 }

/-- Build `CertifiedK2Oracle env.faceBounds env.bndBounds env.padBounds` directly
from `SliceEnvWF eval env` (plugs into `Oracles.OracleAdapter` and `K4ForwardRealization`). -/
noncomputable def sliceCertifiedK2Oracle {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) :
    CertifiedK2Oracle env.faceBounds env.bndBounds env.padBounds where
  faceSpec := fun idx =>
    (toUnshiftedFaceSpec env.dm env.bun.den (env.faceKeys.getD idx default)).getD
      { p0 := 0, p1 := 0, p2 := 0, l0 := 0, l1 := 0, l2 := 0, m0 := 0, m1 := 0, m2 := 0, ordered := false }
  faceCert := fun idx hidx => by
    obtain ⟨sp, hsp, hcert⟩ := hwf.face_cert idx hidx
    rw [hsp]; exact hcert
  bndSpec := fun idx =>
    (toUnshiftedBoundarySpec env.bun env.dm (env.bndKeys.getD idx default)).getD
      { qNum := 1, qDen := 1, L := 0, pi := 0, pj := 0, lx := 0, le := 0,
        p1i := 0, p1j := 0, p2i := 0, p2j := 0, wi := 0, wj := 0,
        enforceLo := false, cutMult := 0, lMaxSq := 4 }
  bndCert := fun idx hidx => by
    obtain ⟨bsp, hbsp, hcert⟩ := hwf.bnd_cert idx hidx
    rw [hbsp]; exact hcert
  padParams := fun idx =>
    (toUnshiftedPadParams env.dm env.bun.den (env.padKeys.getD idx default)).getD
      { pP := 0, pA := 0, pD := 0, lxAD := 0, leAD := 0, lxD := 0, leD := 0, lxA := 0, leA := 0 }
  padCert := fun idx hidx => by
    obtain ⟨pp, hpp, hcert⟩ := hwf.pad_cert idx hidx
    rw [hpp]; exact hcert

/-! ### Section 4B: Streaming Checkers, Materializer & Canonical Automaton Schema -/

/-- Pure streaming verifier over `items`: checks every item on the fly via `f` and `ok`. -/
def streamAllOpt {α β : Type} (items : List α) (f : α → Option β) (ok : β → Bool) : Bool :=
  items.all fun x => match f x with | none => false | some b => ok b

private theorem streamAllOpt_mem_ok {α β : Type} {items : List α} {f : α → Option β} {ok : β → Bool}
    (h : streamAllOpt items f ok = true) :
    ∀ b ∈ items.filterMap f, ok b = true := by
  intro b hb
  obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hb
  have hxOk := (List.all_eq_true.mp h) x hx
  simpa [hfx] using hxOk

private theorem streamAllOpt_complete {α β : Type} {items : List α} {f : α → Option β} {ok : β → Bool}
    (h : streamAllOpt items f ok = true) {x : α} (hx : x ∈ items) :
    ∃ b, f x = some b ∧ b ∈ items.filterMap f ∧ ok b = true := by
  have hxOk := (List.all_eq_true.mp h) x hx
  cases hfx : f x with
  | none => simp [hfx] at hxOk
  | some b =>
    refine ⟨b, rfl, List.mem_filterMap.mpr ⟨x, hx, hfx⟩, ?_⟩
    simpa [hfx] using hxOk

/-- Pure streaming verifier allowing explicit clean skips (`some none`) while rejecting errors (`none`). -/
def streamAllOptSkip {α β : Type} (items : List α) (f : α → Option (Option β))
    (ok : β → Bool) : Bool :=
  items.all fun x =>
    match f x with
    | none => false
    | some none => true
    | some (some b) => ok b

def materializeOptSkip {α β : Type} (items : List α) (f : α → Option (Option β)) : List β :=
  items.filterMap fun x => match f x with | some (some b) => some b | _ => none

private theorem streamAllOptSkip_mem_ok {α β : Type} {items : List α}
    {f : α → Option (Option β)} {ok : β → Bool}
    (h : streamAllOptSkip items f ok = true) :
    ∀ b ∈ materializeOptSkip items f, ok b = true := by
  intro b hb
  obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hb
  have hxOk := (List.all_eq_true.mp h) x hx
  cases h1 : f x with
  | none => simp [h1] at hfx
  | some ob =>
    cases ob with
    | none => simp [h1] at hfx
    | some b' =>
      simp only [h1, Option.some.injEq] at hfx
      subst hfx
      simpa [h1] using hxOk

private theorem streamAllOptSkip_complete {α β : Type} {items : List α}
    {f : α → Option (Option β)} {ok : β → Bool}
    (h : streamAllOptSkip items f ok = true) {x : α} (hx : x ∈ items) :
    ∃ ob, f x = some ob ∧ ∀ b, ob = some b → b ∈ materializeOptSkip items f ∧ ok b = true := by
  have hxOk := (List.all_eq_true.mp h) x hx
  cases h1 : f x with
  | none => simp [h1] at hxOk
  | some ob =>
    refine ⟨ob, rfl, fun b hb => ?_⟩
    subst hb
    refine ⟨List.mem_filterMap.mpr ⟨x, hx, by simp [h1]⟩, ?_⟩
    simpa [h1] using hxOk

/-- Pure streaming `A1` relaxation (Layer 0 → Layer 1) verifying no sentinel underflow
(`halfNeg < pi0[src] + w`) on every edge without materializing an edge array. -/
def streamRelaxA1 {α : Type} (nL : Nat) (halfNeg : Int) (pi0 : Array Int)
    (items : List α) (f : α → Option (K4TransEdge × Int)) (pi1 : Array Int) : Option (Array Int) :=
  items.foldlM (init := pi1) fun arr x =>
    match f x with
    | none => none
    | some (e, w) =>
      let idx0 := e.src
      let idx1 := e.dst - nL
      if idx0 < nL && e.dst == nL + idx1 && idx1 < nL then
        let nv := pi0.getD idx0 0 + w
        if halfNeg < nv then
          let cur := arr.getD idx1 (halfNeg * 2)
          some (if cur ≤ halfNeg || cur < nv then arr.set! idx1 nv else arr)
        else none
      else none

private theorem streamRelaxA1_spec {α : Type} {nL : Nat} {halfNeg : Int} {pi0 : Array Int}
    (f : α → Option (K4TransEdge × Int)) :
    ∀ (items : List α) (pi1 pi1Out : Array Int),
      pi1.size = nL →
      streamRelaxA1 nL halfNeg pi0 items f pi1 = some pi1Out →
      pi1Out.size = nL ∧
      (∀ i < nL, halfNeg < pi1.getD i (halfNeg * 2) →
        halfNeg < pi1Out.getD i (halfNeg * 2) ∧
        pi1.getD i (halfNeg * 2) ≤ pi1Out.getD i (halfNeg * 2)) ∧
      (∀ ew ∈ items.filterMap f,
        let e := ew.1
        let w := ew.2
        e.src < nL ∧ e.dst = nL + (e.dst - nL) ∧ e.dst - nL < nL ∧
        halfNeg < pi1Out.getD (e.dst - nL) (halfNeg * 2) ∧
        pi0.getD e.src 0 + w ≤ pi1Out.getD (e.dst - nL) (halfNeg * 2)) ∧
      (∀ x ∈ items, ∃ ew, f x = some ew ∧ ew ∈ items.filterMap f) := by
  intro items
  induction items with
  | nil =>
    intro pi1 pi1Out hsz h
    simp only [streamRelaxA1, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨hsz, fun _ _ hp => ⟨hp, le_rfl⟩, fun _ hm => by simp at hm, fun _ hm => by cases hm⟩
  | cons x rest ih =>
    intro pi1 pi1Out hsz h
    unfold streamRelaxA1 at h
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some ew =>
      rcases ew with ⟨e, w⟩
      simp only [hfx] at h
      set idx0 := e.src
      set idx1 := e.dst - nL
      by_cases hdom : (idx0 < nL && e.dst == nL + idx1 && idx1 < nL) = true
      · simp only [hdom, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdom
        rcases hdom with ⟨⟨hsrcLt, hdstEq⟩, hidx1Lt⟩
        set nv := pi0.getD idx0 0 + w
        by_cases hnv : halfNeg < nv
        · simp only [hnv, ↓reduceIte, Option.bind] at h
          set cur := pi1.getD idx1 (halfNeg * 2)
          set arr1 := if cur ≤ halfNeg || cur < nv then pi1.set! idx1 nv else pi1
          have harr1Sz : arr1.size = nL := by
            dsimp only [arr1]; split_ifs <;> simp [hsz]
          have harr1Mono : ∀ i < nL, halfNeg < pi1.getD i (halfNeg * 2) →
              halfNeg < arr1.getD i (halfNeg * 2) ∧
              pi1.getD i (halfNeg * 2) ≤ arr1.getD i (halfNeg * 2) := by
            intro i hi hpos
            dsimp only [arr1]
            split_ifs with hupd
            · by_cases hie : i = idx1
              · subst hie
                rw [array_getD_set!_self pi1 (by omega) nv (halfNeg * 2)]
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hupd
                rcases hupd with hle | hlt
                · exact ⟨hnv, by omega⟩
                · exact ⟨hnv, by omega⟩
              · rw [array_getD_set!_ne pi1 hie nv (halfNeg * 2)]
                exact ⟨hpos, le_rfl⟩
            · exact ⟨hpos, le_rfl⟩
          have harr1Self : halfNeg < arr1.getD idx1 (halfNeg * 2) ∧ nv ≤ arr1.getD idx1 (halfNeg * 2) := by
            dsimp only [arr1]
            split_ifs with hupd
            · rw [array_getD_set!_self pi1 (by omega) nv (halfNeg * 2)]
              exact ⟨hnv, le_rfl⟩
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hupd
              exact ⟨hupd.1, hupd.2⟩
          obtain ⟨houtSz, houtMono, houtMem, houtComp⟩ := ih arr1 pi1Out harr1Sz h
          refine ⟨houtSz, fun i hi hpos => ?_, fun ew' hew' => ?_, fun y hy => ?_⟩
          · have h1 := harr1Mono i hi hpos
            have h2 := houtMono i hi h1.1
            exact ⟨h2.1, h1.2.trans h2.2⟩
          · simp only [List.filterMap_cons, hfx, List.mem_cons] at hew'
            rcases hew' with rfl | hrest
            · have h2 := houtMono idx1 hidx1Lt harr1Self.1
              exact ⟨hsrcLt, hdstEq, hidx1Lt, h2.1, harr1Self.2.trans h2.2⟩
            · exact houtMem ew' hrest
          · rcases List.mem_cons.mp hy with rfl | hrest
            · exact ⟨(e, w), hfx, by simp [hfx]⟩
            · obtain ⟨ew', hfy, hmem⟩ := houtComp y hrest
              exact ⟨ew', hfy, by simp [hfx, hmem]⟩
        · simp only [hnv, ↓reduceIte, Option.bind] at h; cases h
      · simp only [hdom, Bool.false_eq_true, ↓reduceIte, Option.bind] at h; cases h

/-- Materialize unreachable layer-1 potentials (`pi1[idx1] ≤ halfNeg`) strictly
below every outgoing `A2` target `pi2[idx2] - w`, leaving all reachable layer-1
potentials (`halfNeg < pi1[idx1]`) bit-for-bit unchanged. -/
def lowerUnreachablePi1 (nL : Nat) (halfNeg : Int) (pi1 pi2 : Array Int)
    (a2Edges : List (K4TransEdge × Int)) : Array Int :=
  a2Edges.foldl (init := pi1) fun arr (e, w) =>
    let idx1 := e.src - nL
    let idx2 := e.dst - 2 * nL
    if e.src == nL + idx1 && idx1 < nL && e.dst == 2 * nL + idx2 && idx2 < nL then
      if halfNeg < pi1.getD idx1 (halfNeg * 2) then arr
      else
        let cap := pi2.getD idx2 0 - w
        let cur := arr.getD idx1 0
        if cap < cur then arr.set! idx1 cap else arr
    else arr

private theorem lowerUnreachablePi1_spec {nL : Nat} {halfNeg : Int} {pi1 pi2 : Array Int}
    (hsz : pi1.size = nL) (a2Edges : List (K4TransEdge × Int)) :
    let out := lowerUnreachablePi1 nL halfNeg pi1 pi2 a2Edges
    out.size = nL ∧
    (∀ i < nL, halfNeg < pi1.getD i (halfNeg * 2) → out.getD i 0 = pi1.getD i 0) ∧
    (∀ ew ∈ a2Edges,
      let e := ew.1; let w := ew.2
      let idx1 := e.src - nL; let idx2 := e.dst - 2 * nL
      e.src = nL + idx1 → idx1 < nL → e.dst = 2 * nL + idx2 → idx2 < nL →
      pi1.getD idx1 (halfNeg * 2) ≤ halfNeg →
      out.getD idx1 0 + w ≤ pi2.getD idx2 0) := by
  have hgo : ∀ (l : List (K4TransEdge × Int)) (arr : Array Int),
      arr.size = nL →
      (∀ i < nL, halfNeg < pi1.getD i (halfNeg * 2) → arr.getD i 0 = pi1.getD i 0) →
      let out := l.foldl (init := arr) fun a (e, w) =>
        let idx1 := e.src - nL
        let idx2 := e.dst - 2 * nL
        if e.src == nL + idx1 && idx1 < nL && e.dst == 2 * nL + idx2 && idx2 < nL then
          if halfNeg < pi1.getD idx1 (halfNeg * 2) then a
          else
            let cap := pi2.getD idx2 0 - w
            let cur := a.getD idx1 0
            if cap < cur then a.set! idx1 cap else a
        else a
      out.size = nL ∧
      (∀ i < nL, out.getD i 0 ≤ arr.getD i 0) ∧
      (∀ i < nL, halfNeg < pi1.getD i (halfNeg * 2) → out.getD i 0 = pi1.getD i 0) ∧
      (∀ ew ∈ l,
        let e := ew.1; let w := ew.2
        let idx1 := e.src - nL; let idx2 := e.dst - 2 * nL
        e.src = nL + idx1 → idx1 < nL → e.dst = 2 * nL + idx2 → idx2 < nL →
        pi1.getD idx1 (halfNeg * 2) ≤ halfNeg →
        out.getD idx1 0 + w ≤ pi2.getD idx2 0) := by
    intro l
    induction l with
    | nil =>
      intro arr hars hreach
      exact ⟨hars, fun _ _ => le_rfl, hreach, fun _ hm => by cases hm⟩
    | cons ew rest ih =>
      rcases ew with ⟨e, w⟩
      intro arr hars hreach
      simp only [List.foldl_cons]
      set idx1 := e.src - nL
      set idx2 := e.dst - 2 * nL
      set arr1 :=
        if e.src == nL + idx1 && idx1 < nL && e.dst == 2 * nL + idx2 && idx2 < nL then
          if halfNeg < pi1.getD idx1 (halfNeg * 2) then arr
          else
            let cap := pi2.getD idx2 0 - w
            let cur := arr.getD idx1 0
            if cap < cur then arr.set! idx1 cap else arr
        else arr
      have h1sz : arr1.size = nL := by
        dsimp only [arr1]; split_ifs <;> simp [hars]
      have h1le : ∀ i < nL, arr1.getD i 0 ≤ arr.getD i 0 := by
        intro i hi
        dsimp only [arr1]
        split_ifs with h1 h2 h3
        · exact le_rfl
        · by_cases hie : i = idx1
          · subst hie
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
            rw [array_getD_set!_self arr (by omega)]; omega
          · rw [array_getD_set!_ne arr hie]
        · exact le_rfl
        · exact le_rfl
      have h1reach : ∀ i < nL, halfNeg < pi1.getD i (halfNeg * 2) → arr1.getD i 0 = pi1.getD i 0 := by
        intro i hi hpos
        dsimp only [arr1]
        split_ifs with h1 h2 h3
        · exact hreach i hi hpos
        · have hne : i ≠ idx1 := fun he => by subst he; exact h2 hpos
          rw [array_getD_set!_ne arr hne]
          exact hreach i hi hpos
        · exact hreach i hi hpos
        · exact hreach i hi hpos
      have h1self : e.src = nL + idx1 → idx1 < nL → e.dst = 2 * nL + idx2 → idx2 < nL →
          pi1.getD idx1 (halfNeg * 2) ≤ halfNeg →
          arr1.getD idx1 0 + w ≤ pi2.getD idx2 0 := by
        intro hs hi1 hd hi2 hunr
        have hcond : (e.src == nL + idx1 && idx1 < nL && e.dst == 2 * nL + idx2 && idx2 < nL) = true := by
          simp [hs, hi1, hd, hi2]
        have hnotr : ¬(halfNeg < pi1.getD idx1 (halfNeg * 2)) := by omega
        dsimp only [arr1]
        simp only [hcond, ↓reduceIte, hnotr]
        split_ifs with hlt
        · rw [array_getD_set!_self arr (by omega)]; omega
        · omega
      obtain ⟨hszR, hleR, hreachR, hmemR⟩ := ih arr1 h1sz h1reach
      refine ⟨hszR, fun i hi => (hleR i hi).trans (h1le i hi), hreachR, fun ew' hew' => ?_⟩
      rcases List.mem_cons.mp hew' with rfl | hrest
      · intro hs hi1 hd hi2 hunr
        have ha := h1self hs hi1 hd hi2 hunr
        have hb := hleR idx1 hi1
        exact (Int.add_le_add_right hb w).trans ha
      · exact hmemR ew' hrest
  obtain ⟨h1, _, h3, h4⟩ := hgo a2Edges pi1 hsz (fun _ _ _ => rfl)
  exact ⟨h1, h3, h4⟩

/-- Base `K4SliceCert` skeleton extracted directly from `env` and `fc6Certs`.
All `checkK4CondB`, `checkK4CondC`, `checkK4IntCoreRow`, `evalK4EdgeWeight`, and
`evalK4BudgetHi` evaluations depend ONLY on these fields (not on `condB`, `condC`,
`intCoreRows`, `piPotentials`, or `edges`). -/
def baseCertOfEnv (env : SliceEnv) (fc6Certs : Array K4FactoredC6Cert) : K4SliceCert := {
  kind := env.knd
  nTarget := env.c.nTarget
  B := env.c.B
  BFull := env.c.BFull
  K := env.c.K
  d := env.c.d
  e1 := env.c.e1
  a := env.c.a
  e2 := env.c.e2
  sMin := env.c.sMin
  exactS := env.c.exactS
  allowS1 := env.c.allowS1
  maxC2 := env.c.maxC2
  fLo := env.c.fLo
  fHi := env.c.fHi
  useN3 := env.c.useN3
  useIntCore := env.c.useIc
  kOff := env.c.kOff.toNat
  intCoreLe := env.c.icLe
  no00 := env.c.no00
  mTau := env.c.mTau
  gThrPrice := env.c.gThr
  mOrig := env.c.mOrig
  exclCoreTuples := decodeExclCoreTuples env.c.d env.sl.exclCore
  den := env.c.den
  L := env.c.L
  pTau := env.certPTau
  A := env.c.A
  Bp := env.c.Bp
  Cs := env.c.Cs
  Fd := env.c.Fd
  Dd := env.c.Dd
  dCoreByF := env.c.dCore
  M := env.c.M
  mAlphaList := env.c.mAlpha
  Leaf := env.c.Leaf
  Me2 := env.c.Me2
  M2 := env.c.M2
  lamEar := env.c.lamEar
  lamG := env.c.lamG
  mu2Lo := env.c.mu2Lo
  mu2Hi := env.c.mu2Hi
  mu3Lo := env.c.mu3Lo
  mu3Hi := env.c.mu3Hi
  X := env.certX
  Y := env.certY
  Z := env.certZ
  faceBounds := env.faceBounds
  bndBounds := env.bndBounds
  padBounds := env.padBounds
  condB := #[]
  condC := #[]
  intCoreRows := #[]
  psiBlocks := env.psiBlks
  fc6Certs := fc6Certs
  piPotentials := #[]
  edges := #[]
}

/-- Canonical state-id encoding for `(layer, pb, qb, pi)` matching `packPiLayersFlat`. -/
@[inline] def SliceEnv.stateIdx (env : SliceEnv) (layer : K4Layer) (pb : Bool)
    (qb pi : Nat) : Nat :=
  let pbN := if env.c.useN3 && pb then 1 else 0
  let base := pbN * env.c.nQ + (qb * env.c.nP + pi)
  match layer with
  | .l0 => base
  | .l1 => env.nL + base
  | .l2 => 2 * env.nL + base

@[inline] def SliceEnv.pbList (env : SliceEnv) : List Bool :=
  if env.c.useN3 then [false, true] else [false]

private theorem SliceEnv.baseIdx_lt {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) {pb : Bool} {qb pi : Nat}
    (hqb : qb < env.keptQBs.size) (hpi : pi < env.c.nP) :
    (if env.c.useN3 && pb then 1 else 0) * env.c.nQ + (qb * env.c.nP + pi) < env.nL := by
  have hq : qb * env.c.nP + pi < env.c.nQ := by
    rw [hwf.nQ_eq]
    calc qb * env.c.nP + pi < qb * env.c.nP + env.c.nP := Nat.add_lt_add_left hpi _
      _ = (qb + 1) * env.c.nP := by ring
      _ ≤ env.keptQBs.size * env.c.nP := Nat.mul_le_mul_right _ hqb
  unfold SliceEnv.nL
  rw [hwf.nPB_eq]
  cases hu : env.c.useN3 <;> cases pb <;> simp <;> omega

/-- Resolve `(sk: VKey)` into its `Psi` block index `< env.psiBlks.size`. -/
@[inline] def SliceEnv.getSkIdx (env : SliceEnv) (sk : VKey) : Option Nat := do
  let v ← env.skMap.getOpt sk
  if 0 ≤ v && v.toNat < env.psiBlks.size then some v.toNat else none

/-! #### Core Row Generators & Streaming Checkers (`condB`, `condC`, `intCore`) -/

def condBItems (env : SliceEnv) : List (Nat × Nat × Nat) :=
  if !env.c.useIc && 1 < env.c.d && (env.c.a == 0 || 1 ≤ env.c.fHi) && !env.isD1Prune then
    (List.range env.tauAll.size).flatMap fun i0 =>
      (List.range (env.tauAll.size - i0)).flatMap fun di1 =>
        let i1 := i0 + di1
        (List.range (env.tauAll.size - i1)).map fun di2 =>
          (i0, i1, i1 + di2)
  else []

def condBRowOf (env : SliceEnv) (t : Nat × Nat × Nat) : Option K4CondB := do
  let f := mkDDDFace env.c.a (env.tauAll.getD t.1 default)
    (env.tauAll.getD t.2.1 default) (env.tauAll.getD t.2.2 default)
  let (fIdx, _) ← env.faceSlotOpt f
  some ⟨t.1, t.2.1, t.2.2, fIdx⟩

def checkOnlineCondB (env : SliceEnv) : Bool :=
  streamAllOpt (condBItems env) (condBRowOf env) (checkK4CondB (baseCertOfEnv env #[]))

def condCItems (env : SliceEnv) : List (VKey × Nat × Nat × Nat) :=
  if env.c.useIc then []
  else if env.c.d == 1 then
    let loK := env.p.degDMin
    let hiK := if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap
    (List.range (hiK - loK + 1)).map fun dt =>
      let tv := loK + dt
      (mkV1 tD (min tv env.p.degCap), tv, 0, 0)
  else
    ((legalTbrTuples env.c.d env.c.K env.p.degCap env.c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
      if tauRaw.tag == tD then
        if tauRaw.a0 < env.p.degDMin || (env.p.degDMax > 0 && tauRaw.a0 > env.p.degDMax) then none
        else some (tauRaw, tv, bv, rv)
      else
        if tauRaw.a0 < env.p.degDMin then none
        else
          let tc := capTau env.p.degCap tauRaw
          if (env.tauAllIdx.getOpt tc).isSome && (env.p.degDMax == 0 || tc.a0 ≤ env.p.degDMax) then
            some (tc, tv, bv, rv)
          else none).toList

def condCRowOf (env : SliceEnv) (it : VKey × Nat × Nat × Nat) : Option K4CondC := do
  let ti ← env.getTauAllI it.1
  let _ ← env.dm.pMap.getOpt it.1
  some ⟨ti, it.2.1, it.2.2.1, it.2.2.2⟩

def checkOnlineCondC (env : SliceEnv) : Bool :=
  streamAllOpt (condCItems env) (condCRowOf env) (checkK4CondC (baseCertOfEnv env #[]))

def intCoreItems (env : SliceEnv) : List ICRow :=
  if !env.c.useIc then []
  else
    let kMax := ((env.c.K : Int) - env.c.kOff).toNat
    let kVals := if env.p.icLe == 1 then List.range (kMax + 1) else [kMax]
    (List.range (env.c.fHi - env.c.fLo + 1)).flatMap fun df =>
      let fv := env.c.fLo + df
      kVals.flatMap fun kv => (enumerateIC env.p fv kv).toList

def intCoreRowOf (env : SliceEnv) (r : ICRow) : Option K4IntCoreRow := do
  let dddIdxs ← r.dddFs.mapM fun fk => do
    let (idx, _) ← env.faceSlotOpt fk
    some idx
  let deepSpecs ← (List.range env.c.d).toArray.mapM fun i => do
    let tau := r.taus.getD i default
    let ti ← env.getTauAllI tau
    let _ ← env.dm.pMap.getOpt tau
    some (⟨ti, r.tVec.getD i 0, r.bVec.getD i 0⟩ : K4DeepSpec)
  let admAlphas :=
    if env.c.mTau then
      ((List.range env.c.mAlpha.size).filter fun ai => mAlphaAdmissible env.p.degCap ai r).toArray
    else #[]
  some ⟨r.fv, r.toIntCoreTuple, dddIdxs, deepSpecs, admAlphas⟩

def checkOnlineIntCore (env : SliceEnv) : Bool :=
  streamAllOpt (intCoreItems env) (intCoreRowOf env) (checkK4IntCoreRow (baseCertOfEnv env #[]))

/-! #### Six Transition Families (`A1`, `A2_xb0`, `A2_xb1`, `A2_psi`, `A3`, `A3_ear`, `A3_ear2`) -/

def a1FanOf (env : SliceEnv) (s : DPState) (gbP gbN : Nat) :
    Array FKey × Array BBase × Array CutPat × Nat × Nat :=
  if env.c.a == 1 then
    let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
    match padOpt with
    | some bp => (fs, (bsL.push bp) ++ bsR, expandLpPats bsL.size bsR.size env.c.e1 env.c.e2,
        1 + s.gL + s.gR, 1)
    | none => (fs, bsL, expandNormPats bsL.size env.c.e1 env.c.e2 1, s.g, 0)
  else
    let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
    let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
    let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
    (fs, bs, expandNormPats bs.size env.c.e1 env.c.e2 0, s.g, 0)

def a1Items (env : SliceEnv) : List (Bool × DPState × Nat × Nat × CutPat × VKey) :=
  let activeTaus := env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)
  env.sigs.toList.flatMap fun s =>
    if (env.isD1Prune && s.xb != 0) ||
       (env.p.reg == 0 && (if env.p.a == 1 then s.xb < 1 else s.g < 1)) then []
    else
      env.gbs.toList.flatMap fun gbP =>
        if env.c.a == 1 && s.isLp && gbP == 3 then []
        else
          env.gbs.toList.flatMap fun gbN =>
            if env.c.a == 1 && s.isLp && gbN == 3 then []
            else
              let (_, _, pats, _, _) := a1FanOf env s gbP gbN
              pats.toList.flatMap fun pat =>
                activeTaus.flatMap fun tau =>
                  env.pbList.map fun pb => (pb, s, gbP, gbN, pat, tau)

def a1EdgeOf (env : SliceEnv) (it : Bool × DPState × Nat × Nat × CutPat × VKey) :
    Option (K4TransEdge × Int) := do
  let (pb, s, gbP, gbN, pat, tau) := it
  let sv := if env.c.a == 1 then s.sv else s.svStd
  let psv ← env.dm.pMap.getOpt sv
  let svPi := upperPiRat (-2 * psv) env.c.den
  let (fsBase, bsAll, _, gCnt, lfCnt) := a1FanOf env s gbP gbN
  let (fks, bSpecs) := applyFanCutPat env.p.ooCutSep 0 fsBase bsAll pat
  let (fIdxs, pIdxs, fTot) ← resolveFaceList env fks
  let (bIdxs, bTot) ← resolveBndList env bSpecs
  let _ ← env.getTauAllI tau
  let q1b ← env.getQB s tau gbP
  let q2b ← env.getQB s tau gbN
  let pLi := pairIdxOf env.c.pairs pat.pL
  let pRi := pairIdxOf env.c.pairs pat.pR
  let ai : Option Nat :=
    if env.c.mTau && pat.nc1 == 1 then
      some (mAlphaIndex env.p tau (if s.xb == 0 then 1 else 0))
    else none
  let extra := a1ExtraConst (baseCertOfEnv env #[]) gCnt lfCnt pat.nc1 pat.nc2 ai
  let w := svPi + fTot + bTot + extra
  let e : K4TransEdge := {
    src := env.stateIdx .l0 pb q1b pLi
    dst := env.stateIdx .l1 pb q2b pRi
    kind := .a1
    faceIdxs := fIdxs.toArray
    bndIdxs := bIdxs.toArray
    padIdxs := pIdxs.toArray
    piAngleNum := -2 * psv
    extraConst := extra
    cXb0 := false
    pbIn := false
  }
  some (e, w)

def a2Xb0Items (env : SliceEnv) : List (Bool × DPState × Nat × VKey × Nat) :=
  let activeTaus := env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)
  env.sigs.toList.flatMap fun s =>
    if s.xb != 0 then []
    else
      env.gbs.toList.flatMap fun gbN =>
        if env.c.a == 1 && s.isLp && gbN == 3 then []
        else
          activeTaus.flatMap fun tau =>
            (List.range env.c.nP).flatMap fun pi =>
              env.pbList.map fun pb => (pb, s, gbN, tau, pi)

def a2Xb0EdgeOf (env : SliceEnv) (it : Bool × DPState × Nat × VKey × Nat) :
    Option (K4TransEdge × Int) := do
  let (pb, s, gbN, tau, pi) := it
  let _ ← env.getTauAllI tau
  let qb ← env.getQB s tau gbN
  let n2Pen := env.c.mu2Lo - env.c.mu2Hi
  let n3Pen := if env.c.useN3 && pb then env.c.mu3Lo - env.c.mu3Hi else 0
  let w := n2Pen + n3Pen
  let e : K4TransEdge := {
    src := env.stateIdx .l1 pb qb pi
    dst := env.stateIdx .l2 env.c.useN3 qb pi
    kind := .a2Xb0
    faceIdxs := #[]
    bndIdxs := #[]
    padIdxs := #[]
    piAngleNum := 0
    extraConst := 0
    cXb0 := true
    pbIn := pb
  }
  some (e, w)

def a2Xb1Items (env : SliceEnv) : List (Bool × DPState × Nat × VKey × VKey × Nat) :=
  if env.isD1Prune then []
  else
    env.sigs.toList.flatMap fun s =>
      if s.xb != 1 then []
      else
        env.gbs.toList.flatMap fun gbN =>
          if env.c.a == 1 && s.isLp && gbN == 3 then []
          else
            env.tauBnd.toList.flatMap fun tL =>
              env.tauBnd.toList.flatMap fun tR =>
                (List.range env.c.nP).flatMap fun pi =>
                  env.pbList.map fun pb => (pb, s, gbN, tL, tR, pi)

def a2Xb1EdgeOf (env : SliceEnv) (it : Bool × DPState × Nat × VKey × VKey × Nat) :
    Option (K4TransEdge × Int) := do
  let (pb, s, gbN, tL, tR, pi) := it
  let tiL ← env.getTauAllI tL
  let tiR ← env.getTauAllI tR
  let q2b ← env.getQB s tL gbN
  let q3b ← env.getQB s tR gbN
  let (fIdx, hv) ← env.faceSlotOpt (mkSDDFace env.p s tL tR tSD_L tSD_R)
  let extra := a2Xb1ExtraConst (baseCertOfEnv env #[]) tiL tiR
  let w := hv + extra
  let e : K4TransEdge := {
    src := env.stateIdx .l1 pb q2b pi
    dst := env.stateIdx .l2 false q3b pi
    kind := .a2Xb1
    faceIdxs := #[fIdx]
    bndIdxs := #[]
    padIdxs := #[]
    piAngleNum := 0
    extraConst := extra
    cXb0 := false
    pbIn := false
  }
  some (e, w)

def a2PsiItems (env : SliceEnv) : List (Bool × DPState × Nat × Nat × Nat × Nat) :=
  if env.isD1Prune then []
  else
    env.sigs.toList.flatMap fun s =>
      if s.xb != 2 then []
      else
        env.gbs.toList.flatMap fun gbN =>
          if env.c.a == 1 && s.isLp && gbN == 3 then []
          else
            (List.range env.c.nT).flatMap fun u =>
              (List.range env.c.nT).flatMap fun v =>
                (List.range env.c.nP).flatMap fun pi =>
                  env.pbList.map fun pb => (pb, s, gbN, u, v, pi)

def a2PsiEdgeOf (env : SliceEnv) (it : Bool × DPState × Nat × Nat × Nat × Nat) :
    Option (Option (K4TransEdge × Int)) := do
  let (pb, s, gbN, u, v, pi) := it
  let sk := if env.c.a == 1 then s.sv else s.svStd
  let bi ← env.getSkIdx sk
  let blk := env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
  let q2b ← env.getQB s (env.tauBnd.getD u default) gbN
  let q3b ← env.getQB s (env.tauBnd.getD v default) gbN
  let dv := matGet blk.matD u v env.c.halfNeg
  if dv ≤ env.c.halfNeg then some none
  else if blk.nT ≤ u || blk.nT ≤ v || blk.halfNeg != env.c.halfNeg then none
  else
    let e : K4TransEdge := {
      src := env.stateIdx .l1 pb q2b pi
      dst := env.stateIdx .l2 false q3b pi
      kind := .a2Psi bi u v
      faceIdxs := #[]
      bndIdxs := #[]
      padIdxs := #[]
      piAngleNum := 0
      extraConst := 0
      cXb0 := false
      pbIn := false
    }
    some (some (e, dv))

def a3Items (env : SliceEnv) : List (Bool × DPState × DPState × VKey × Nat) :=
  let activeTaus := env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)
  env.sigs.toList.flatMap fun s1 =>
    if env.isD1Prune && s1.xb != 0 then []
    else
      env.sigs.toList.flatMap fun s2 =>
        if (env.isD1Prune && s2.xb != 0) ||
           (env.c.a == 1 && s1.isLp && s2.isLp) ||
           (env.c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0) then []
        else
          activeTaus.flatMap fun tau =>
            (List.range env.c.nP).flatMap fun pi =>
              env.pbList.map fun pb => (pb, s1, s2, tau, pi)

def a3EdgeOf (env : SliceEnv) (it : Bool × DPState × DPState × VKey × Nat) :
    Option (K4TransEdge × Int) := do
  let (pb, s1, s2, tau, pi) := it
  let ekSS := if env.c.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
  let gb1R := if env.c.a == 1 then s1.gbR else s1.gbStd
  let gb2L := if env.c.a == 1 then s2.gbL else s2.gbStd
  let (fDss, hvDss) ← env.faceSlotOpt (mkDSSFace env.p s1 s2 tau ekSS)
  let (fSso, hvSso) ← env.faceSlotOpt (mkSSOFace env.p s1 s2 gb1R gb2L)
  let ti ← env.getTauAllI tau
  let q3b ← env.getQB s1 tau gb2L
  let q1b ← env.getQB s2 tau gb1R
  let extra := a3ExtraConst (baseCertOfEnv env #[]) ti
  let w := hvDss + hvSso + extra
  let e : K4TransEdge := {
    src := env.stateIdx .l2 pb q3b pi
    dst := env.stateIdx .l0 pb q1b pi
    kind := .a3
    faceIdxs := #[fDss, fSso]
    bndIdxs := #[]
    padIdxs := #[]
    piAngleNum := 0
    extraConst := extra
    cXb0 := false
    pbIn := false
  }
  some (e, w)

def a3EarShapeOf (env : SliceEnv) (s1 s2 tip : DPState) :
    VKey × EKey × Array FKey × Array BBase × Array CutPat × Nat × Nat × Nat × Nat :=
  if env.c.a == 1 then
    let ekSS := ssKeyLp s1 s2
    let oL := oSharedLp s1.gbR tip.gbL
    let oR := oSharedLp tip.gbR s2.gbL
    let ekL := ssKeyLp s1 tip
    let ekR := ssKeyLp tip s2
    let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨tip.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
    let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp tip false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨tip.sv, some (soKeyLp s1 true oL), 1⟩
    let fR := canonFKey tSSO ⟨tip.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp tip true oR), 1⟩
    let (fFan, bsL, padOpt, bsR) := sooFanLp tip s1.gbR s2.gbL
    match padOpt with
    | some bp =>
      (tip.sv, ekSS, #[fSSS, fL, fR] ++ fFan, (bsL.push bp) ++ bsR,
        expandLpPats bsL.size bsR.size env.c.e1 env.c.e2, 1 + tip.gL + tip.gR, 1, tip.gbL, tip.gbR)
    | none =>
      (tip.sv, ekSS, #[fSSS, fL, fR] ++ fFan, bsL,
        expandNormPats bsL.size env.c.e1 env.c.e2 1, tip.g, 0, tip.gbL, tip.gbR)
  else
    let sh := buildEar1StdShape env.p s1 s2 tip.g
    (sh.svT, sh.ekSS, sh.fsBase, sh.bsBase,
      expandNormPats sh.bsBase.size env.c.e1 env.c.e2 0, tip.g, 0, sh.gbT, sh.gbT)

def a3EarTipsOf (env : SliceEnv) (s1 s2 : DPState) : List DPState :=
  if env.c.a == 1 then
    let normTips := (List.range (min env.p.gMax env.p.s1gMax + 1)).map fun gT =>
      (⟨false, 0, gT, 0, 0⟩ : DPState)
    let lpTips :=
      if s1.isLp || s2.isLp then []
      else
        (List.range (env.p.gLpMax + 1)).flatMap fun gL =>
          (List.range (env.p.gLpMax + 1 - gL)).filterMap fun gR =>
            if 1 + gL + gR > env.p.s1gMax + 1 && env.c.e1 == 0 && env.c.e2 == 0 then none
            else some ⟨true, 0, 0, gL, gR⟩
    normTips ++ lpTips
  else
    (List.range (min env.p.gMax env.p.s1gMax + 1)).filterMap fun gT =>
      if env.p.reg == 0 && gT < 1 then none
      else some ⟨false, 0, gT, 0, 0⟩

def a3EarItems (env : SliceEnv) : List (Bool × DPState × DPState × DPState × CutPat × VKey) :=
  if !env.c.allowS1 then []
  else
    let activeTaus := env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)
    env.sigs.toList.flatMap fun s1 =>
      if env.isD1Prune && s1.xb != 0 then []
      else
        env.sigs.toList.flatMap fun s2 =>
          if (env.isD1Prune && s2.xb != 0) || (env.c.a == 1 && s1.isLp && s2.isLp) then []
          else
            (a3EarTipsOf env s1 s2).flatMap fun tip =>
              let (_, _, _, _, pats, _, _, _, _) := a3EarShapeOf env s1 s2 tip
              pats.toList.flatMap fun pat =>
                activeTaus.flatMap fun tau =>
                  env.pbList.map fun pb => (pb, s1, s2, tip, pat, tau)

def a3EarEdgeOf (env : SliceEnv) (it : Bool × DPState × DPState × DPState × CutPat × VKey) :
    Option (K4TransEdge × Int) := do
  let (pb, s1, s2, tip, pat, tau) := it
  let (svT, ekSS, fsBase, bsAll, _, gCnt, lfCnt, gbTipL, gbTipR) := a3EarShapeOf env s1 s2 tip
  let psvT ← env.dm.pMap.getOpt svT
  let svPi := upperPiRat (-2 * psvT) env.c.den
  let (fksTail, bSpecs) := applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 fsBase bsAll pat
  let fDss := mkDSSFace env.p s1 s2 tau ekSS
  let (fIdxs, pIdxs, fTot) ← resolveFaceList env (fDss :: fksTail)
  let (bIdxs, bTot) ← resolveBndList env bSpecs
  let ti ← env.getTauAllI tau
  let q3b ← env.getQB s1 tau gbTipL
  let q1b ← env.getQB s2 tau gbTipR
  let pLi := pairIdxOf env.c.pairs pat.pL
  let pRi := pairIdxOf env.c.pairs pat.pR
  let ai : Option Nat :=
    if env.c.mTau && pat.nc1 == 1 then some (mAlphaIndex env.p tau 0) else none
  let extra := a3EarExtraConst (baseCertOfEnv env #[]) ti gCnt lfCnt pat.nc1 pat.nc2 ai
  let w := svPi + fTot + bTot + extra
  let e : K4TransEdge := {
    src := env.stateIdx .l2 pb q3b pLi
    dst := env.stateIdx .l0 pb q1b pRi
    kind := .a3Ear
    faceIdxs := fIdxs.toArray
    bndIdxs := bIdxs.toArray
    padIdxs := pIdxs.toArray
    piAngleNum := -2 * psvT
    extraConst := extra
    cXb0 := false
    pbIn := false
  }
  some (e, w)

def ear2DomainItems (env : SliceEnv) : List (DPState × DPState × K4Ear2Orient × Nat × Nat) :=
  if !env.c.maxC2 then []
  else
    let effMp := if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax
    env.sigs.toList.flatMap fun s1 =>
      if env.isD1Prune && s1.xb != 0 then []
      else
        env.sigs.toList.flatMap fun s2 =>
          if env.isD1Prune && s2.xb != 0 then []
          else
            [K4Ear2Orient.left2L, K4Ear2Orient.right2R].flatMap fun orient =>
              (List.range env.p.gMax).flatMap fun dgT =>
                let gT := 1 + dgT
                let gMHi := min env.p.gMax (if gT ≤ effMp then effMp - gT else 0)
                (List.range (gMHi + 1)).map fun gM => (s1, s2, orient, gT, gM)

def a3Ear2UnfacItems (env : SliceEnv) :
    List (Bool × DPState × DPState × K4Ear2Orient × Nat × Nat × CutPat × VKey) :=
  if !env.c.maxC2 || env.p.factoredC6 == 1 then []
  else
    let activeTaus := env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)
    (ear2DomainItems env).flatMap fun (s1, s2, orient, gT, gM) =>
      let sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
      let pats := expandNormPats sh.bsBase.size env.c.e1 env.c.e2 0
      pats.toList.flatMap fun pat =>
        activeTaus.flatMap fun tau =>
          env.pbList.map fun pb => (pb, s1, s2, orient, gT, gM, pat, tau)

def a3Ear2UnfacEdgeOf (env : SliceEnv)
    (it : Bool × DPState × DPState × K4Ear2Orient × Nat × Nat × CutPat × VKey) :
    Option (K4TransEdge × Int) := do
  let (pb, s1, s2, orient, gT, gM, pat, tau) := it
  let sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
  let psvT ← env.dm.pMap.getOpt sh.svT
  let psvM ← env.dm.pMap.getOpt sh.svM
  let svPi := upperPiRat (-2 * (psvT + psvM)) env.c.den
  let (fksTail, bSpecs) := applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat
  let fDss := mkDSSFace env.p s1 s2 tau sh.ekRoot
  let (fIdxs, pIdxs, fTot) ← resolveFaceList env (fDss :: fksTail)
  if !pIdxs.isEmpty then none
  let (bIdxs, bTot) ← resolveBndList env bSpecs
  let ti ← env.getTauAllI tau
  let q3b ← env.getQB s1 tau sh.ga1
  let q1b ← env.getQB s2 tau sh.gb2
  let pLi := pairIdxOf env.c.pairs pat.pL
  let pRi := pairIdxOf env.c.pairs pat.pR
  let extra := a3Ear2UnfactoredExtraConst (baseCertOfEnv env #[]) ti gT gM pat.nc1 pat.nc2
  let w := svPi + fTot + bTot + extra
  let e : K4TransEdge := {
    src := env.stateIdx .l2 pb q3b pLi
    dst := env.stateIdx .l0 pb q1b pRi
    kind := .a3Ear2 none
    faceIdxs := fIdxs.toArray
    bndIdxs := bIdxs.toArray
    padIdxs := #[]
    piAngleNum := -2 * (psvT + psvM)
    extraConst := extra
    cXb0 := false
    pbIn := false
  }
  some (e, w)

/-- One active factored-`C6` port entry for `(s1, s2, orient, gT, gM, pLi, pRi)`. -/
structure Fc6PortEntry where
  s1 : DPState
  s2 : DPState
  orient : K4Ear2Orient
  gT : Nat
  gM : Nat
  pLi : Nat
  pRi : Nat
  sh : Ear2Shape
  psvT : Int
  psvM : Int
  fBaseIdxs : List Nat
  fBaseSum : Int
  edgeW : Array (Array (Array (Array Int)))
  dvm : Int

/-- Build the 4D factored-`C6` boundary-arc weight table `edgeW` from `env.bndSlotOpt`. -/
def buildFc6EdgeW (env : SliceEnv) (bsBase : Array BBase) : Array (Array (Array (Array Int))) :=
  let singleMode := env.c.e1 + env.c.e2 == 1
  bsBase.map fun b =>
    Array.ofFn fun kdF : Fin 3 =>
      let kd := kdF.val
      let skipKd := (kd == 1 && env.c.e1 == 0) || (kd == 2 && env.c.e2 == 0)
      let be : Int := if 0 < kd then 1 else 0
      let mPen := if kd == 1 then env.c.M else if kd == 2 then env.c.Me2 else 0
      Array.ofFn fun bpF : Fin 2 =>
        let bp := bpF.val
        Array.ofFn fun bnF : Fin 2 =>
          let bn := bnF.val
          if skipKd ||
             (singleMode && be == 1 && bp == 1) ||
             (singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
             (env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
            env.c.negInf
          else
            match env.bndSlotOpt ⟨b, kd, be - (bp : Int), be - (bn : Int)⟩ with
            | some (_, cv) => cv - mPen
            | none => env.c.negInf

/-- Collect all active factored-`C6` port entries and verify `fc6EdgeWNoUnderflow`
for every `(s1, s2, orient, gT, gM)` when `env.c.maxC2 && env.p.factoredC6 == 1`. -/
def buildFc6Entries (env : SliceEnv) : Option (List Fc6PortEntry) :=
  if !(env.c.maxC2 && env.p.factoredC6 == 1) then some []
  else
    let singleMode := env.c.e1 + env.c.e2 == 1
    let nPExp := if singleMode then 3 else 4
    if env.c.nP > nPExp then none
    else
      (ear2DomainItems env).foldlM (init := []) fun acc (s1, s2, orient, gT, gM) => do
        let sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
        let psvT ← env.dm.pMap.getOpt sh.svT
        let psvM ← env.dm.pMap.getOpt sh.svM
        let (fBaseIdxs, pBaseIdxs, fBaseSum) ← resolveFaceList env sh.fsBase.toList
        if !pBaseIdxs.isEmpty then none
        let gCnt := gT + gM
        if gCnt == 0 then none
        let edgeW := buildFc6EdgeW env sh.bsBase
        if !fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
        let dpM := evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
        let added := (List.range env.c.nP).flatMap fun pLi =>
          (List.range env.c.nP).filterMap fun pRi =>
            let dvm := matGet dpM pLi pRi env.c.negInf
            if env.c.halfNeg < dvm && !(singleMode && pLi / 2 == 1 && pLi % 2 == 1) then
              some {
                s1, s2, orient, gT, gM, pLi, pRi, sh, psvT, psvM,
                fBaseIdxs, fBaseSum, edgeW, dvm
              }
            else none
        some (acc ++ added)

def materializeFc6Certs (env : SliceEnv) (entries : List Fc6PortEntry) :
    Array K4FactoredC6Cert :=
  (entries.map fun ent =>
    materializeFc6Cert (ent.gT + ent.gM) env.c.e1 env.c.e2 env.c.halfNeg ent.edgeW ent.pLi ent.pRi).toArray

def a3Ear2FacItems (env : SliceEnv) (entries : List Fc6PortEntry) :
    List (Bool × Nat × VKey) :=
  let activeTaus := env.tauBnd.toList.filter (isActiveTau env.p env.activeTaus)
  (List.range entries.length).flatMap fun idx =>
    activeTaus.flatMap fun tau =>
      env.pbList.map fun pb => (pb, idx, tau)

def a3Ear2FacEdgeOf (env : SliceEnv) (entries : List Fc6PortEntry)
    (it : Bool × Nat × VKey) : Option (K4TransEdge × Int) := do
  let (pb, idx, tau) := it
  let ent ← entries[idx]?
  let svPi := upperPiRat (-2 * (ent.psvT + ent.psvM)) env.c.den
  let (fDss, dssV) ← env.faceSlotOpt (mkDSSFace env.p ent.s1 ent.s2 tau ent.sh.ekRoot)
  let ti ← env.getTauAllI tau
  let q3b ← env.getQB ent.s1 tau ent.sh.ga1
  let q1b ← env.getQB ent.s2 tau ent.sh.gb2
  let extra := a3Ear2FactoredExtraConst (baseCertOfEnv env #[]) ti ent.gT ent.gM
  let w := svPi + dssV + ent.fBaseSum + extra + ent.dvm
  let e : K4TransEdge := {
    src := env.stateIdx .l2 pb q3b ent.pLi
    dst := env.stateIdx .l0 pb q1b ent.pRi
    kind := .a3Ear2 (some idx)
    faceIdxs := (fDss :: ent.fBaseIdxs).toArray
    bndIdxs := #[]
    padIdxs := #[]
    piAngleNum := -2 * (ent.psvT + ent.psvM)
    extraConst := extra
    cXb0 := false
    pbIn := false
  }
  some (e, w)

/-! #### Top-Level Online Streaming Verifier, Materializer & `Payload` Entrypoints -/

@[inline] def a2EdgeOk (env : SliceEnv) (pi1 : Array Int) (ew : K4TransEdge × Int) : Bool :=
  let e := ew.1; let w := ew.2
  let nL := env.nL
  let idx1 := e.src - nL
  let idx2 := e.dst - 2 * nL
  e.src == nL + idx1 && idx1 < nL && e.dst == 2 * nL + idx2 && idx2 < nL &&
  (let p1v := pi1.getD idx1 env.c.negInf
   if env.c.halfNeg < p1v then p1v + w ≤ env.pi2.getD idx2 0 else true)

@[inline] def a3EdgeOk (env : SliceEnv) (ew : K4TransEdge × Int) : Bool :=
  let e := ew.1; let w := ew.2
  let nL := env.nL
  let idx2 := e.src - 2 * nL
  e.src == 2 * nL + idx2 && idx2 < nL && e.dst < nL &&
  env.pi2.getD idx2 0 + w ≤ env.pi0.getD e.dst 0

/-- Pure streaming eight-phase online verifier on a prepared `SliceEnv`.
Checks every core row and every transition inequality on the fly without
materializing any `K4SliceCert` or edge array in memory. -/
def checkK4OnlineSliceEnv (env : SliceEnv) : Bool :=
  let coreOk :=
    if env.c.useIc then checkOnlineIntCore env
    else checkOnlineCondB env && checkOnlineCondC env
  if !coreOk then false
  else
    match streamRelaxA1 env.nL env.c.halfNeg env.pi0 (a1Items env) (a1EdgeOf env)
        (Array.replicate env.nL env.c.negInf) with
    | none => false
    | some pi1 =>
      let a2Ok :=
        streamAllOpt (a2Xb0Items env) (a2Xb0EdgeOf env) (a2EdgeOk env pi1) &&
        streamAllOpt (a2Xb1Items env) (a2Xb1EdgeOf env) (a2EdgeOk env pi1) &&
        streamAllOptSkip (a2PsiItems env) (a2PsiEdgeOf env) (a2EdgeOk env pi1)
      let a3Ok := streamAllOpt (a3Items env) (a3EdgeOf env) (a3EdgeOk env)
      let a3EarOk :=
        if env.c.allowS1 then streamAllOpt (a3EarItems env) (a3EarEdgeOf env) (a3EdgeOk env)
        else true
      let a3Ear2Ok :=
        if !env.c.maxC2 then true
        else if env.p.factoredC6 == 1 then
          match buildFc6Entries env with
          | none => false
          | some entries =>
            streamAllOpt (a3Ear2FacItems env entries) (a3Ear2FacEdgeOf env entries) (a3EdgeOk env)
        else
          streamAllOpt (a3Ear2UnfacItems env) (a3Ear2UnfacEdgeOf env) (a3EdgeOk env)
      a2Ok && a3Ok && a3EarOk && a3Ear2Ok

/-- Top-level streaming online verifier for one `(bun, sl, pot)` K4 slice. -/
def checkK4OnlineSliceBool (cache : K2VerifiedCache) (bun : K4RawBundle) (sl : K4RawSlice)
    (pot : K4PotSlice) (bFullOverride : Option Nat := none) : Bool :=
  match initSliceEnv cache bun sl pot bFullOverride with
  | none => false
  | some env => checkK4OnlineSliceEnv env

/-- Top-level streaming online verifier for one K4 bundle (`slices` + `pots`). -/
def checkK4OnlineBundleBool (cache : K2VerifiedCache) (bun : K4RawBundle)
    (pots : Array K4PotSlice) : Bool :=
  bun.slices.size == pots.size &&
  allIdx bun.slices.size fun i =>
    checkK4OnlineSliceBool cache bun (bun.slices.getD i default) (pots.getD i default)

/-- Top-level streaming online verifier for a shard of raw integer streams + quantized K2 hints. -/
def checkK4OnlineShardBool (eval : K2EvaluatorSpec) (rawBuns rawPots : Array (Array Int))
    (hintArr : Array Int) : Bool :=
  if rawBuns.size != rawPots.size then false
  else
    match decodeK2HintTable hintArr, rawBuns.mapM decodeK4RawBundle, rawPots.mapM decodeK4Pot with
    | some hints, some buns, some potArrs =>
      match verifyShardK2Hints eval buns hints with
      | none => false
      | some cache =>
        allIdx buns.size fun i =>
          checkK4OnlineBundleBool cache (buns.getD i default) (potArrs.getD i default)
    | _, _, _ => false

/-- `CompactStream.Payload`-parameterized bundle verifier (zero Base85 unfolding in theorems). -/
def checkK4OnlineBundlePayload (cache : K2VerifiedCache)
    (bunPayload potPayload : Payload) : Bool :=
  match bunPayload.decode, potPayload.decode with
  | some rawBun, some rawPot =>
    match decodeK4RawBundle rawBun, decodeK4Pot rawPot with
    | some bun, some pots => checkK4OnlineBundleBool cache bun pots
    | _, _ => false
  | _, _ => false

/-- `CompactStream.Payload`-parameterized shard verifier (P1-2 RAM rule: all shard
soundness theorems quantify over abstract `Payload` arguments). -/
def checkK4OnlineShardPayloads (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload) : Bool :=
  match bunPayloads.mapM Payload.decode, potPayloads.mapM Payload.decode, hintPayload.decode with
  | some rawBuns, some rawPots, some hintArr =>
    checkK4OnlineShardBool eval rawBuns rawPots hintArr
  | _, _, _ => false

/-- Materialize the exact concrete `FlowDuality.K4SliceCert` corresponding to an
accepted streaming `SliceEnv` (used strictly in proofs, never allocated at runtime!). -/
def materializeK4SliceCert (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry) :
    K4SliceCert :=
  let a1E := (a1Items env).filterMap (a1EdgeOf env)
  let a2_0E := (a2Xb0Items env).filterMap (a2Xb0EdgeOf env)
  let a2_1E := (a2Xb1Items env).filterMap (a2Xb1EdgeOf env)
  let a2_pE := materializeOptSkip (a2PsiItems env) (a2PsiEdgeOf env)
  let a2All := a2_0E ++ a2_1E ++ a2_pE
  let pi1Full := lowerUnreachablePi1 env.nL env.c.halfNeg pi1 env.pi2 a2All
  let a3E := (a3Items env).filterMap (a3EdgeOf env)
  let a3EarE := if env.c.allowS1 then (a3EarItems env).filterMap (a3EarEdgeOf env) else []
  let a3Ear2E :=
    if !env.c.maxC2 then []
    else if env.p.factoredC6 == 1 then
      (a3Ear2FacItems env entries).filterMap (a3Ear2FacEdgeOf env entries)
    else (a3Ear2UnfacItems env).filterMap (a3Ear2UnfacEdgeOf env)
  let allEdges := (a1E ++ a2All ++ a3E ++ a3EarE ++ a3Ear2E).map Prod.fst
  let fc6Certs := if env.c.maxC2 && env.p.factoredC6 == 1 then materializeFc6Certs env entries else #[]
  { baseCertOfEnv env fc6Certs with
    condB := if env.c.useIc then #[] else ((condBItems env).filterMap (condBRowOf env)).toArray
    condC := if env.c.useIc then #[] else ((condCItems env).filterMap (condCRowOf env)).toArray
    intCoreRows := if env.c.useIc then ((intCoreItems env).filterMap (intCoreRowOf env)).toArray else #[]
    piPotentials := env.pi0 ++ pi1Full ++ env.pi2
    edges := allEdges.toArray }

/-- Canonical `K4AutomatonSpec.K4AutomatonSchema` corresponding to `(env, entries)`. -/
def onlineAutomatonSchema (env : SliceEnv) (entries : List Fc6PortEntry) : K4AutomatonSchema where
  stateId nk :=
    let s := DPState.ofShellSig nk.sig
    let tau := env.tauAll.getD nk.tauIdx default
    let qb := (env.getQB s tau nk.gb).getD 0
    let pi := pairIdxOf env.c.pairs (cutPairToPair nk.cutPair)
    env.stateIdx nk.layer nk.pb qb pi
  psiBlkOf sig :=
    let s := DPState.ofShellSig sig
    let sk := if env.c.a == 1 then s.sv else s.svStd
    (env.getSkIdx sk).getD 0
  fc6IdxOf s1 s2 orient gT gM pL pR :=
    if !(env.c.maxC2 && env.p.factoredC6 == 1) then none
    else
      let d1 := DPState.ofShellSig s1
      let d2 := DPState.ofShellSig s2
      let pLi := pairIdxOf env.c.pairs (cutPairToPair pL)
      let pRi := pairIdxOf env.c.pairs (cutPairToPair pR)
      entries.findIdx? fun ent =>
        ent.s1 == d1 && ent.s2 == d2 && ent.orient == orient &&
        ent.gT == gT && ent.gM == gM && ent.pLi == pLi && ent.pRi == pRi
  pShellNum sig :=
    let s := DPState.ofShellSig sig
    (env.dm.pMap.getOpt (if env.c.a == 1 then s.sv else s.svStd)).getD 0
  pTipNum tipSig :=
    let tip := DPState.ofShellSig tipSig
    let svT :=
      if env.c.a == 1 then tip.sv
      else if env.p.etp == 1 then mkV1 tS_EAR tip.g else tip.svStd
    (env.dm.pMap.getOpt svT).getD 0
  pEar2Num _orient gT gM :=
    let svT := if env.p.e2tp == 1 then mkV1 tS_EAR2_T gT else mkV2 tS 0 gT
    let svM := if env.p.e2tp == 1 then mkV1 tS_EAR2_M gM else mkV2 tS 0 gM
    (env.dm.pMap.getOpt svT).getD 0 + (env.dm.pMap.getOpt svM).getD 0
  mAlphaIdxOf tauIdx isXb0 :=
    mAlphaIndex env.p (env.tauAll.getD tauIdx default) (if isXb0 then 1 else 0)
  dddSlot t0 t1 t2 :=
    env.faceSlotOf (mkDDDFace env.c.a (env.tauAll.getD t0 default)
      (env.tauAll.getD t1 default) (env.tauAll.getD t2 default))
  ddsSlot sig stage tL tR :=
    let s := DPState.ofShellSig sig
    let tauL := env.tauAll.getD tL default
    let tauR := env.tauAll.getD tR default
    let (tgL, tgR) :=
      if stage == 0 then (tSD_L, tSD_R)
      else if stage == 1 then (tSD_L, tSD_M)
      else if stage == 2 then (tSD_M, tSD_M)
      else (tSD_M, tSD_R)
    env.faceSlotOf (mkSDDFace env.p s tauL tauR tgL tgR)
  a3Slots s1 s2 tauIdx :=
    let d1 := DPState.ofShellSig s1
    let d2 := DPState.ofShellSig s2
    let tau := env.tauAll.getD tauIdx default
    let ekSS := if env.c.a == 1 then ssKeyLp d1 d2 else ssKeyStd d1 d2
    let gb1R := if env.c.a == 1 then d1.gbR else d1.gbStd
    let gb2L := if env.c.a == 1 then d2.gbL else d2.gbStd
    (env.faceSlotOf (mkDSSFace env.p d1 d2 tau ekSS),
     env.faceSlotOf (mkSSOFace env.p d1 d2 gb1R gb2L))
  a1Slots sig gbP gbN cutKinds pL pR :=
    let s := DPState.ofShellSig sig
    let (fsBase, bsAll, _, _, _) := a1FanOf env s gbP gbN
    let pat := cutPatFromKinds s.isLp s.gL cutKinds pL pR
    let (fks, bSpecs) := applyFanCutPat env.p.ooCutSep 0 fsBase bsAll pat
    let (fIdxs, pIdxs) := splitFaceSlots env fks
    (fIdxs, bSpecs.map env.bndSlotOf, pIdxs)
  a3EarSlots s1 s2 tauIdx tipSig cutKinds pL pR :=
    let d1 := DPState.ofShellSig s1
    let d2 := DPState.ofShellSig s2
    let tip := DPState.ofShellSig tipSig
    let tau := env.tauAll.getD tauIdx default
    let (_, ekSS, fsBase, bsAll, _, _, _, _, _) := a3EarShapeOf env d1 d2 tip
    let pat := cutPatFromKinds tip.isLp tip.gL cutKinds pL pR
    let (fksTail, bSpecs) := applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 fsBase bsAll pat
    let fDss := mkDSSFace env.p d1 d2 tau ekSS
    let (fIdxs, pIdxs) := splitFaceSlots env (fDss :: fksTail)
    (fIdxs, bSpecs.map env.bndSlotOf, pIdxs)
  a3Ear2Slots s1 s2 tauIdx orient gT gM cutKinds pL pR :=
    let d1 := DPState.ofShellSig s1
    let d2 := DPState.ofShellSig s2
    let tau := env.tauAll.getD tauIdx default
    let sh := buildEar2Shape env.p d1 d2 (orientTag orient) gT gM
    let pat := cutPatFromKinds false 0 cutKinds pL pR
    let fDss := mkDSSFace env.p d1 d2 tau sh.ekRoot
    if env.p.factoredC6 == 1 then
      let fIdxs := (fDss :: sh.fsBase.toList).map env.faceSlotOf
      let (_, bSpecs) := applyFanCutPat 0 5 sh.fsBase sh.bsBase pat
      (fIdxs, bSpecs.map env.bndSlotOf)
    else
      let (fksTail, bSpecs) := applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat
      ((fDss :: fksTail).map env.faceSlotOf, bSpecs.map env.bndSlotOf)

/-! ## Section 5: Streaming-to-Materialized Equivalence, 10-Clause Completeness & `Payload` Theorems -/

/-! ### Section 5.1: One-Step Weight & Factored-`C6` Soundness Lemmas -/

private theorem pairIdxOf_getD_pairs (e1 e2 a : Nat) :
    (getPairs e1 e2 a).size ≤ 4 ∧
    (∀ pi < (getPairs e1 e2 a).size,
      pairIdxOf (getPairs e1 e2 a)
        (cutPairToPair (pairToCutPair ((getPairs e1 e2 a).getD pi (0, 0)))) = pi) := by
  unfold getPairs
  split_ifs
  · exact ⟨by decide, by
      intro pi hpi; change pi < 3 at hpi
      interval_cases pi <;> simp [pairIdxOf, pairIdxOfAux, cutPairToPair, pairToCutPair]⟩
  · exact ⟨by decide, by
      intro pi hpi; change pi < 1 at hpi
      interval_cases pi; simp [pairIdxOf, pairIdxOfAux, cutPairToPair, pairToCutPair]⟩
  · exact ⟨by decide, by
      intro pi hpi; change pi < 4 at hpi
      interval_cases pi <;> simp [pairIdxOf, pairIdxOfAux, cutPairToPair, pairToCutPair]⟩
  · exact ⟨by decide, by
      intro pi hpi; change pi < 3 at hpi
      interval_cases pi <;> simp [pairIdxOf, pairIdxOfAux, cutPairToPair, pairToCutPair]⟩
  · exact ⟨by decide, by
      intro pi hpi; change pi < 4 at hpi
      interval_cases pi <;> simp [pairIdxOf, pairIdxOfAux, cutPairToPair, pairToCutPair]⟩

private theorem getPairs_eq_div_mod (e1 e2 a : Nat) :
    ∀ pi < (getPairs e1 e2 a).size,
      (getPairs e1 e2 a).getD pi (0, 0) = (pi / 2, pi % 2) := by
  unfold getPairs
  split_ifs
  · intro pi hpi; change pi < 3 at hpi; interval_cases pi <;> decide
  · intro pi hpi; change pi < 1 at hpi; interval_cases pi; decide
  · intro pi hpi; change pi < 4 at hpi; interval_cases pi <;> decide
  · intro pi hpi; change pi < 3 at hpi; interval_cases pi <;> decide
  · intro pi hpi; change pi < 4 at hpi; interval_cases pi <;> decide

private theorem a1EdgeOf_eval (env : SliceEnv) (fc6s : Array K4FactoredC6Cert)
    (hden : 0 < env.c.den)
    {it : Bool × DPState × Nat × Nat × CutPat × VKey} {e : K4TransEdge} {w : Int}
    (h : a1EdgeOf env it = some (e, w)) :
    evalK4EdgeWeight (baseCertOfEnv env fc6s) e = some w := by
  rcases it with ⟨pb, s, gbP, gbN, pat, tau⟩
  unfold a1EdgeOf at h
  simp only [Option.bind_eq_bind] at h
  cases hpsv : env.dm.pMap.getOpt (if env.c.a == 1 then s.sv else s.svStd) with
  | none => rw [hpsv] at h; cases h
  | some psv =>
    rw [hpsv] at h; simp only [Option.bind] at h
    set fan := a1FanOf env s gbP gbN
    set fb := applyFanCutPat env.p.ooCutSep 0 fan.1 fan.2.1 pat
    cases hrf : resolveFaceList env fb.1 with
    | none => rw [hrf] at h; cases h
    | some rf =>
      rcases rf with ⟨fIdxs, pIdxs, fTot⟩
      rw [hrf] at h; dsimp only at h
      cases hrb : resolveBndList env fb.2 with
      | none => rw [hrb] at h; cases h
      | some rb =>
        rcases rb with ⟨bIdxs, bTot⟩
        rw [hrb] at h; dsimp only at h
        cases hti : env.getTauAllI tau with
        | none => rw [hti] at h; cases h
        | some ti =>
          rw [hti] at h; dsimp only at h
          cases hq1 : env.getQB s tau gbP with
          | none => rw [hq1] at h; cases h
          | some q1b =>
            rw [hq1] at h; dsimp only at h
            cases hq2 : env.getQB s tau gbN with
            | none => rw [hq2] at h; cases h
            | some q2b =>
              rw [hq2] at h; dsimp only [Option.bind] at h
              cases h
              obtain ⟨fSum, pSum, hfS, hpS, hfpEq⟩ := resolveFaceList_spec env _ _ _ _ hrf
              have hbS := resolveBndList_spec env _ _ _ hrb
              unfold evalK4EdgeWeight baseCertOfEnv
              simp only [hfS, hbS, hpS, Bool.false_eq_true, ↓reduceIte,
                Bool.and_false, upperPiRat_ite_eq hden, Option.some.injEq]
              dsimp only [a1ExtraConst, mAlphaCost, baseCertOfEnv]
              omega

private theorem a2Xb0EdgeOf_eval (env : SliceEnv) (fc6s : Array K4FactoredC6Cert)
    {it : Bool × DPState × Nat × VKey × Nat} {e : K4TransEdge} {w : Int}
    (h : a2Xb0EdgeOf env it = some (e, w)) :
    evalK4EdgeWeight (baseCertOfEnv env fc6s) e = some w := by
  rcases it with ⟨pb, s, gbN, tau, pi⟩
  unfold a2Xb0EdgeOf at h
  simp only [Option.bind_eq_bind] at h
  cases hti : env.getTauAllI tau with
  | none => rw [hti] at h; cases h
  | some ti =>
    rw [hti] at h; simp only [Option.bind] at h
    cases hqb : env.getQB s tau gbN with
    | none => rw [hqb] at h; cases h
    | some qb =>
      rw [hqb] at h; dsimp only [Option.bind] at h; cases h
      unfold evalK4EdgeWeight baseCertOfEnv
      simp only [sumBoundIdxs, ↓reduceIte, Bool.and_true,
        beq_self_eq_true, Option.some.injEq]
      omega

private theorem a2Xb1EdgeOf_eval (env : SliceEnv) (fc6s : Array K4FactoredC6Cert)
    {it : Bool × DPState × Nat × VKey × VKey × Nat} {e : K4TransEdge} {w : Int}
    (h : a2Xb1EdgeOf env it = some (e, w)) :
    evalK4EdgeWeight (baseCertOfEnv env fc6s) e = some w := by
  rcases it with ⟨pb, s, gbN, tL, tR, pi⟩
  unfold a2Xb1EdgeOf at h
  simp only [Option.bind_eq_bind] at h
  cases htiL : env.getTauAllI tL with
  | none => rw [htiL] at h; cases h
  | some tiL =>
    rw [htiL] at h; simp only [Option.bind] at h
    cases htiR : env.getTauAllI tR with
    | none => rw [htiR] at h; cases h
    | some tiR =>
      rw [htiR] at h; dsimp only at h
      cases hq2 : env.getQB s tL gbN with
      | none => rw [hq2] at h; cases h
      | some q2b =>
        rw [hq2] at h; dsimp only at h
        cases hq3 : env.getQB s tR gbN with
        | none => rw [hq3] at h; cases h
        | some q3b =>
          rw [hq3] at h; dsimp only at h
          cases hf : env.faceSlotOpt (mkSDDFace env.p s tL tR tSD_L tSD_R) with
          | none => rw [hf] at h; cases h
          | some iv =>
            rcases iv with ⟨fIdx, hv⟩
            rw [hf] at h; dsimp only [Option.bind] at h; cases h
            unfold SliceEnv.faceSlotOpt at hf
            cases hg : env.faceIdxMap.getOpt (mkSDDFace env.p s tL tR tSD_L tSD_R) with
            | none => simp [hg] at hf
            | some rawI =>
              simp only [hg, Option.bind_eq_bind, Option.bind] at hf
              by_cases hbd : (0 ≤ rawI && rawI.toNat < env.faceBounds.size) = true
              · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
                rcases hf with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
                have hnotLe : ¬(env.faceBounds.size ≤ rawI.toNat) := by omega
                unfold evalK4EdgeWeight baseCertOfEnv
                simp only [sumBoundIdxs, hnotLe,
                  ↓reduceIte, Bool.false_eq_true, Bool.and_false, beq_self_eq_true, Option.some.injEq]
                dsimp only [a2Xb1ExtraConst, baseCertOfEnv]
                omega
              · simp [hbd] at hf

private theorem a2PsiEdgeOf_eval (env : SliceEnv) (fc6s : Array K4FactoredC6Cert)
    {it : Bool × DPState × Nat × Nat × Nat × Nat} {e : K4TransEdge} {w : Int}
    (h : a2PsiEdgeOf env it = some (some (e, w))) :
    evalK4EdgeWeight (baseCertOfEnv env fc6s) e = some w := by
  rcases it with ⟨pb, s, gbN, u, v, pi⟩
  unfold a2PsiEdgeOf at h
  simp only [Option.bind_eq_bind] at h
  cases hbi : env.getSkIdx (if env.c.a == 1 then s.sv else s.svStd) with
  | none => rw [hbi] at h; cases h
  | some bi =>
    rw [hbi] at h; simp only [Option.bind] at h
    cases hq2 : env.getQB s (env.tauBnd.getD u default) gbN with
    | none => rw [hq2] at h; cases h
    | some q2b =>
      rw [hq2] at h; dsimp only at h
      cases hq3 : env.getQB s (env.tauBnd.getD v default) gbN with
      | none => rw [hq3] at h; cases h
      | some q3b =>
        rw [hq3] at h; dsimp only [Option.bind] at h
        set blk := env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
        set dv := matGet blk.matD u v env.c.halfNeg
        by_cases hle : dv ≤ env.c.halfNeg
        · simp only [hle, ↓reduceIte] at h; cases h
        · simp only [hle, ↓reduceIte] at h
          by_cases hbad : (blk.nT ≤ u || blk.nT ≤ v || blk.halfNeg != env.c.halfNeg) = true
          · simp only [hbad, ↓reduceIte] at h; cases h
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hbiLt : bi < env.psiBlks.size := by
              unfold SliceEnv.getSkIdx at hbi
              cases hg : env.skMap.getOpt (if env.c.a == 1 then s.sv else s.svStd) with
              | none => rw [hg] at hbi; cases hbi
              | some rv =>
                rw [hg] at hbi
                simp only [Option.bind_eq_bind, Option.bind] at hbi
                by_cases hb : (0 ≤ rv && rv.toNat < env.psiBlks.size) = true
                · simp only [hb, ↓reduceIte, Option.some.injEq] at hbi
                  subst hbi
                  exact (Bool.and_eq_true _ _ |>.mp hb).2 |> of_decide_eq_true
                · simp [hb] at hbi
            simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_le, not_ne_iff] at hbad
            rcases hbad with ⟨⟨huLt, hvLt⟩, hhnEq⟩
            have hnotSz : ¬(env.psiBlks.size ≤ bi) := by omega
            have hnotUV : (decide (blk.nT ≤ u) || decide (blk.nT ≤ v)) = false := by
              simp [Nat.not_le.mpr huLt, Nat.not_le.mpr hvLt]
            have hle' : ¬(matGet blk.matD u v blk.halfNeg ≤ blk.halfNeg) := by
              rw [hhnEq]; exact hle
            unfold evalK4EdgeWeight baseCertOfEnv
            simp only [sumBoundIdxs, Bool.false_eq_true, ↓reduceIte,
              Bool.and_false, beq_self_eq_true, hnotSz]
            change (if (decide (blk.nT ≤ u) || decide (blk.nT ≤ v)) = true then none
              else
                let dv' := matGet blk.matD u v blk.halfNeg
                if dv' ≤ blk.halfNeg then none else some (0 + 0 + 0 + 0 + 0 + 0 + 0 + dv')) = some dv
            rw [hnotUV]
            simp only [Bool.false_eq_true, ↓reduceIte, hle', Option.some.injEq]
            dsimp only [dv]; rw [hhnEq]; omega

private theorem a3EdgeOf_eval (env : SliceEnv) (fc6s : Array K4FactoredC6Cert)
    {it : Bool × DPState × DPState × VKey × Nat} {e : K4TransEdge} {w : Int}
    (h : a3EdgeOf env it = some (e, w)) :
    evalK4EdgeWeight (baseCertOfEnv env fc6s) e = some w := by
  rcases it with ⟨pb, s1, s2, tau, pi⟩
  unfold a3EdgeOf at h
  simp only [Option.bind_eq_bind] at h
  set ekSS := if env.c.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
  set gb1R := if env.c.a == 1 then s1.gbR else s1.gbStd
  set gb2L := if env.c.a == 1 then s2.gbL else s2.gbStd
  cases h1 : env.faceSlotOpt (mkDSSFace env.p s1 s2 tau ekSS) with
  | none => rw [h1] at h; cases h
  | some iv1 =>
    rcases iv1 with ⟨fDss, hvDss⟩
    rw [h1] at h; simp only [Option.bind] at h
    cases h2 : env.faceSlotOpt (mkSSOFace env.p s1 s2 gb1R gb2L) with
    | none => rw [h2] at h; cases h
    | some iv2 =>
      rcases iv2 with ⟨fSso, hvSso⟩
      rw [h2] at h; dsimp only at h
      cases hti : env.getTauAllI tau with
      | none => rw [hti] at h; cases h
      | some ti =>
        rw [hti] at h; dsimp only at h
        cases hq3 : env.getQB s1 tau gb2L with
        | none => rw [hq3] at h; cases h
        | some q3b =>
          rw [hq3] at h; dsimp only at h
          cases hq1 : env.getQB s2 tau gb1R with
          | none => rw [hq1] at h; cases h
          | some q1b =>
            rw [hq1] at h; dsimp only [Option.bind] at h; cases h
            have hslot : ∀ fk idx v, env.faceSlotOpt fk = some (idx, v) →
                idx < env.faceBounds.size ∧ env.faceBounds.getD idx 0 = v := by
              intro fk idx v hsp
              unfold SliceEnv.faceSlotOpt at hsp
              cases hg : env.faceIdxMap.getOpt fk with
              | none => simp [hg] at hsp
              | some rv =>
                simp only [hg, Option.bind_eq_bind, Option.bind] at hsp
                by_cases hb : (0 ≤ rv && rv.toNat < env.faceBounds.size) = true
                · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp
                  rcases hsp with ⟨rfl, rfl⟩
                  exact ⟨(Bool.and_eq_true _ _ |>.mp hb).2 |> of_decide_eq_true, rfl⟩
                · simp [hb] at hsp
            obtain ⟨h1lt, h1eq⟩ := hslot _ _ _ h1
            obtain ⟨h2lt, h2eq⟩ := hslot _ _ _ h2
            unfold evalK4EdgeWeight baseCertOfEnv
            simp only [sumBoundIdxs,
              show ¬(env.faceBounds.size ≤ fDss) by omega,
              show ¬(env.faceBounds.size ≤ fSso) by omega,
              h1eq, h2eq, ↓reduceIte, Bool.false_eq_true, Bool.and_false,
              beq_self_eq_true, Option.some.injEq]
            dsimp only [a3ExtraConst, baseCertOfEnv]
            omega

private theorem a3EarEdgeOf_eval (env : SliceEnv) (fc6s : Array K4FactoredC6Cert)
    (hden : 0 < env.c.den)
    {it : Bool × DPState × DPState × DPState × CutPat × VKey} {e : K4TransEdge} {w : Int}
    (h : a3EarEdgeOf env it = some (e, w)) :
    evalK4EdgeWeight (baseCertOfEnv env fc6s) e = some w := by
  rcases it with ⟨pb, s1, s2, tip, pat, tau⟩
  unfold a3EarEdgeOf at h
  simp only [Option.bind_eq_bind] at h
  set sh := a3EarShapeOf env s1 s2 tip
  cases hpsv : env.dm.pMap.getOpt sh.1 with
  | none => rw [hpsv] at h; cases h
  | some psvT =>
    rw [hpsv] at h; simp only [Option.bind] at h
    set fb := applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 sh.2.2.1 sh.2.2.2.1 pat
    cases hrf : resolveFaceList env (mkDSSFace env.p s1 s2 tau sh.2.1 :: fb.1) with
    | none => rw [hrf] at h; cases h
    | some rf =>
      rcases rf with ⟨fIdxs, pIdxs, fTot⟩
      rw [hrf] at h; dsimp only at h
      cases hrb : resolveBndList env fb.2 with
      | none => rw [hrb] at h; cases h
      | some rb =>
        rcases rb with ⟨bIdxs, bTot⟩
        rw [hrb] at h; dsimp only at h
        cases hti : env.getTauAllI tau with
        | none => rw [hti] at h; cases h
        | some ti =>
          rw [hti] at h; dsimp only at h
          cases hq3 : env.getQB s1 tau sh.2.2.2.2.2.2.2.1 with
          | none => rw [hq3] at h; cases h
          | some q3b =>
            rw [hq3] at h; dsimp only at h
            cases hq1 : env.getQB s2 tau sh.2.2.2.2.2.2.2.2 with
            | none => rw [hq1] at h; cases h
            | some q1b =>
              rw [hq1] at h; dsimp only [Option.bind] at h; cases h
              obtain ⟨fSum, pSum, hfS, hpS, hfpEq⟩ := resolveFaceList_spec env _ _ _ _ hrf
              have hbS := resolveBndList_spec env _ _ _ hrb
              unfold evalK4EdgeWeight baseCertOfEnv
              simp only [hfS, hbS, hpS, Bool.false_eq_true, ↓reduceIte,
                Bool.and_false, upperPiRat_ite_eq hden, Option.some.injEq]
              dsimp only [a3EarExtraConst, mAlphaCost, baseCertOfEnv]
              omega

private theorem a3Ear2UnfacEdgeOf_eval (env : SliceEnv) (fc6s : Array K4FactoredC6Cert)
    (hden : 0 < env.c.den)
    {it : Bool × DPState × DPState × K4Ear2Orient × Nat × Nat × CutPat × VKey}
    {e : K4TransEdge} {w : Int}
    (h : a3Ear2UnfacEdgeOf env it = some (e, w)) :
    evalK4EdgeWeight (baseCertOfEnv env fc6s) e = some w := by
  rcases it with ⟨pb, s1, s2, orient, gT, gM, pat, tau⟩
  unfold a3Ear2UnfacEdgeOf at h
  simp only [Option.bind_eq_bind] at h
  set sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
  cases hpt : env.dm.pMap.getOpt sh.svT with
  | none => rw [hpt] at h; cases h
  | some psvT =>
    rw [hpt] at h; simp only [Option.bind] at h
    cases hpm : env.dm.pMap.getOpt sh.svM with
    | none => rw [hpm] at h; cases h
    | some psvM =>
      rw [hpm] at h; dsimp only at h
      set fb := applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat
      cases hrf : resolveFaceList env (mkDSSFace env.p s1 s2 tau sh.ekRoot :: fb.1) with
      | none => rw [hrf] at h; cases h
      | some rf =>
        rcases rf with ⟨fIdxs, pIdxs, fTot⟩
        rw [hrf] at h; dsimp only at h
        by_cases hpne : (!pIdxs.isEmpty) = true
        · simp only [hpne, ↓reduceIte] at h; cases h
        · simp only [hpne, Bool.false_eq_true, ↓reduceIte] at h
          have hpEmpty : pIdxs = [] := List.isEmpty_iff.mp (by
            cases hpe : pIdxs.isEmpty <;> simp [hpe] at hpne ⊢)
          cases hrb : resolveBndList env fb.2 with
          | none => rw [hrb] at h; cases h
          | some rb =>
            rcases rb with ⟨bIdxs, bTot⟩
            rw [hrb] at h; dsimp only at h
            cases hti : env.getTauAllI tau with
            | none => rw [hti] at h; cases h
            | some ti =>
              rw [hti] at h; dsimp only at h
              cases hq3 : env.getQB s1 tau sh.ga1 with
              | none => rw [hq3] at h; cases h
              | some q3b =>
                rw [hq3] at h; dsimp only at h
                cases hq1 : env.getQB s2 tau sh.gb2 with
                | none => rw [hq1] at h; cases h
                | some q1b =>
                  rw [hq1] at h; dsimp only [Option.bind] at h; cases h
                  obtain ⟨fSum, pSum, hfS, hpS, hfpEq⟩ := resolveFaceList_spec env _ _ _ _ hrf
                  rw [hpEmpty] at hpS
                  simp only [sumBoundIdxs, Option.some.injEq] at hpS
                  subst hpS
                  have hbS := resolveBndList_spec env _ _ _ hrb
                  unfold evalK4EdgeWeight baseCertOfEnv
                  simp only [hfS, hbS, sumBoundIdxs,
                    Bool.false_eq_true, ↓reduceIte, Bool.and_false, upperPiRat_ite_eq hden, Option.some.injEq]
                  dsimp only [a3Ear2UnfactoredExtraConst, baseCertOfEnv]
                  omega

/-- Exact soundness invariant of every `Fc6PortEntry` produced by `buildFc6Entries`. -/
structure Fc6EntryWF (env : SliceEnv) (ent : Fc6PortEntry) : Prop where
  sh_eq : ent.sh = buildEar2Shape env.p ent.s1 ent.s2 (orientTag ent.orient) ent.gT ent.gM
  psvT_eq : env.dm.pMap.getOpt ent.sh.svT = some ent.psvT
  psvM_eq : env.dm.pMap.getOpt ent.sh.svM = some ent.psvM
  fBase_sum : sumBoundIdxs env.faceBounds ent.fBaseIdxs = some ent.fBaseSum
  fBase_slots : splitFaceSlots env ent.sh.fsBase.toList = (ent.fBaseIdxs, [])
  gCnt_pos : 1 ≤ ent.gT + ent.gM
  edgeW_eq : ent.edgeW = buildFc6EdgeW env ent.sh.bsBase
  no_uf : fc6EdgeWNoUnderflow (ent.gT + ent.gM) env.c.halfNeg ent.edgeW = true
  pLi_lt : ent.pLi < if env.c.e1 + env.c.e2 == 1 then 3 else 4
  pRi_lt : ent.pRi < if env.c.e1 + env.c.e2 == 1 then 3 else 4
  pLi_lt_nP : ent.pLi < env.c.nP
  pRi_lt_nP : ent.pRi < env.c.nP
  not_skip : !(env.c.e1 + env.c.e2 == 1 && ent.pLi / 2 == 1 && ent.pLi % 2 == 1) = true
  dvm_eq : ent.dvm = matGet (evalK4Fc6OutMax (ent.gT + ent.gM) env.c.e1 env.c.e2 env.c.halfNeg ent.edgeW)
    ent.pLi ent.pRi env.c.negInf
  dvm_pos : env.c.halfNeg < ent.dvm

private theorem buildFc6Entries_wf {env : SliceEnv} {entries : List Fc6PortEntry}
    (h : buildFc6Entries env = some entries) :
    ∀ ent ∈ entries, Fc6EntryWF env ent := by
  unfold buildFc6Entries at h
  by_cases hact : (!(env.c.maxC2 && env.p.factoredC6 == 1)) = true
  · simp only [hact, ↓reduceIte, Option.some.injEq] at h
    subst h; intro _ hm; cases hm
  · simp only [hact, Bool.false_eq_true, ↓reduceIte] at h
    set singleMode := env.c.e1 + env.c.e2 == 1
    set nPExp := if singleMode then 3 else 4
    by_cases hnp : nPExp < env.c.nP
    · simp only [hnp, ↓reduceIte] at h; cases h
    · simp only [hnp, ↓reduceIte] at h
      have hnpLe : env.c.nP ≤ nPExp := by omega
      have hfold : ∀ (l : List (DPState × DPState × K4Ear2Orient × Nat × Nat))
          (acc out : List Fc6PortEntry),
          (∀ e ∈ acc, Fc6EntryWF env e) →
          l.foldlM (init := acc) (fun acc' x =>
            match x with
            | (s1, s2, orient, gT, gM) => do
              let sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
              let psvT ← env.dm.pMap.getOpt sh.svT
              let psvM ← env.dm.pMap.getOpt sh.svM
              let (fBaseIdxs, pBaseIdxs, fBaseSum) ← resolveFaceList env sh.fsBase.toList
              if !pBaseIdxs.isEmpty then none
              let gCnt := gT + gM
              if gCnt == 0 then none
              let edgeW := buildFc6EdgeW env sh.bsBase
              if !fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
              let dpM := evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
              let added := (List.range env.c.nP).flatMap fun pLi =>
                (List.range env.c.nP).filterMap fun pRi =>
                  let dvm := matGet dpM pLi pRi env.c.negInf
                  if env.c.halfNeg < dvm && !(singleMode && pLi / 2 == 1 && pLi % 2 == 1) then
                    some { s1, s2, orient, gT, gM, pLi, pRi, sh, psvT, psvM,
                           fBaseIdxs, fBaseSum, edgeW, dvm }
                  else none
              some (acc' ++ added)) = some out →
          ∀ e ∈ out, Fc6EntryWF env e := by
        intro l
        induction l with
        | nil =>
          intro acc out hacc hf
          simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf
          subst hf; exact hacc
        | cons x rest ih =>
          rcases x with ⟨s1, s2, orient, gT, gM⟩
          intro acc out hacc hf
          simp only [List.foldlM_cons, Option.bind_eq_bind] at hf
          set sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
          cases hpt : env.dm.pMap.getOpt sh.svT with
          | none => rw [hpt] at hf; cases hf
          | some psvT =>
            rw [hpt] at hf; simp only [Option.bind] at hf
            cases hpm : env.dm.pMap.getOpt sh.svM with
            | none => rw [hpm] at hf; cases hf
            | some psvM =>
              rw [hpm] at hf; dsimp only at hf
              cases hrf : resolveFaceList env sh.fsBase.toList with
              | none => rw [hrf] at hf; cases hf
              | some rf =>
                rcases rf with ⟨fBaseIdxs, pBaseIdxs, fBaseSum⟩
                rw [hrf] at hf; dsimp only at hf
                by_cases hpne : (!pBaseIdxs.isEmpty) = true
                · simp only [hpne, ↓reduceIte] at hf; cases hf
                · simp only [hpne, Bool.false_eq_true, ↓reduceIte] at hf
                  have hpEmpty : pBaseIdxs = [] := List.isEmpty_iff.mp (by
                    cases hpe : pBaseIdxs.isEmpty <;> simp [hpe] at hpne ⊢)
                  by_cases hgz : (gT + gM == 0) = true
                  · simp only [hgz, ↓reduceIte] at hf; cases hf
                  · simp only [hgz, Bool.false_eq_true, ↓reduceIte] at hf
                    have hgPos : 1 ≤ gT + gM := by
                      have : gT + gM ≠ 0 := by intro h0; simp [h0] at hgz
                      omega
                    set edgeW := buildFc6EdgeW env sh.bsBase
                    by_cases huf : (!fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg edgeW) = true
                    · simp only [huf, ↓reduceIte] at hf; cases hf
                    · simp only [huf, Bool.false_eq_true, ↓reduceIte] at hf
                      have hufT : fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg edgeW = true := by
                        cases hu : fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg edgeW <;> simp [hu] at huf ⊢
                      obtain ⟨fS, pS, hfS, hpS, hfpEq⟩ := resolveFaceList_spec env _ _ _ _ hrf
                      have hslots := resolveFaceList_slots env _ _ _ _ hrf
                      rw [hpEmpty] at hpS hslots
                      simp only [sumBoundIdxs, Option.some.injEq] at hpS
                      subst hpS
                      have hfSumEq : fS = fBaseSum := by omega
                      subst hfSumEq
                      refine ih _ out (fun ent hent => ?_) hf
                      rcases List.mem_append.mp hent with hOld | hNew
                      · exact hacc ent hOld
                      · obtain ⟨pLi, hpLiM, h2⟩ := List.mem_flatMap.mp hNew
                        obtain ⟨pRi, hpRiM, h3⟩ := List.mem_filterMap.mp h2
                        have hpLiLt : pLi < env.c.nP := List.mem_range.mp hpLiM
                        have hpRiLt : pRi < env.c.nP := List.mem_range.mp hpRiM
                        set dpM := evalK4Fc6OutMax (gT + gM) env.c.e1 env.c.e2 env.c.halfNeg edgeW
                        set dvm := matGet dpM pLi pRi env.c.negInf
                        by_cases hcond : (decide (env.c.halfNeg < dvm) &&
                            !(singleMode && pLi / 2 == 1 && pLi % 2 == 1)) = true
                        · simp only [hcond, ↓reduceIte, Option.some.injEq] at h3
                          subst h3
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                          have hpLiBound : pLi < if (env.c.e1 + env.c.e2 == 1) = true then 3 else 4 := by
                            dsimp only [nPExp, singleMode] at hnpLe; omega
                          have hpRiBound : pRi < if (env.c.e1 + env.c.e2 == 1) = true then 3 else 4 := by
                            dsimp only [nPExp, singleMode] at hnpLe; omega
                          exact
                            { sh_eq := rfl, psvT_eq := hpt, psvM_eq := hpm,
                              fBase_sum := hfS, fBase_slots := hslots,
                              gCnt_pos := hgPos, edgeW_eq := rfl, no_uf := hufT,
                              pLi_lt := hpLiBound, pRi_lt := hpRiBound,
                              pLi_lt_nP := hpLiLt, pRi_lt_nP := hpRiLt,
                              not_skip := hcond.2, dvm_eq := rfl, dvm_pos := hcond.1 }
                        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h3; cases h3
      exact hfold (ear2DomainItems env) [] entries (fun _ hm => by cases hm) h

private theorem materializeFc6Certs_sound {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) {entries : List Fc6PortEntry}
    (hbuild : buildFc6Entries env = some entries) :
    let fc6s := materializeFc6Certs env entries
    fc6s.size = entries.length ∧
    fc6s.toList.all checkK4FactoredC6 = true ∧
    (∀ idx (hidx : idx < entries.length),
      let ent := entries[idx]'hidx
      let fc := fc6s.getD idx ⟨0, -1, #[], #[], #[], 0⟩
      fc = materializeFc6Cert (ent.gT + ent.gM) env.c.e1 env.c.e2 env.c.halfNeg ent.edgeW ent.pLi ent.pRi ∧
      fc.outMax = ent.dvm ∧
      ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty) ∧
      fc.stepLayers.size = ent.gT + ent.gM - 1) := by
  have hwfE := buildFc6Entries_wf hbuild
  have hsz : (materializeFc6Certs env entries).size = entries.length := by
    simp [materializeFc6Certs]
  have hget : ∀ idx (hidx : idx < entries.length),
      (materializeFc6Certs env entries).getD idx ⟨0, -1, #[], #[], #[], 0⟩ =
        materializeFc6Cert (entries[idx].gT + entries[idx].gM) env.c.e1 env.c.e2
          env.c.halfNeg entries[idx].edgeW entries[idx].pLi entries[idx].pRi := by
    intro idx hidx
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hidx),
      Option.getD_some]
    simp [materializeFc6Certs]
  refine ⟨hsz, ?_, fun idx hidx => ?_⟩
  · rw [List.all_eq_true]
    intro fc hfc
    simp only [materializeFc6Certs, List.toList_toArray, List.mem_map] at hfc
    obtain ⟨ent, hent, rfl⟩ := hfc
    have he := hwfE ent hent
    have hpL4 : ent.pLi < 4 := by
      have := he.pLi_lt; split_ifs at this <;> omega
    exact (materializeFc6Cert_sound he.gCnt_pos hpL4 he.no_uf).1
  · have he := hwfE (entries[idx]'hidx) (List.getElem_mem hidx)
    have hpL4 : (entries[idx]'hidx).pLi < 4 := by
      have := he.pLi_lt; split_ifs at this <;> omega
    have hms := materializeFc6Cert_sound (e1Max := env.c.e1) (e2Flag := env.c.e2)
      (pR := (entries[idx]'hidx).pRi) he.gCnt_pos hpL4 he.no_uf
    rw [hget idx hidx]
    refine ⟨rfl, ?_, hms.2.1, hms.2.2.1⟩
    rw [hms.2.2.2 ⟨he.pLi_lt, he.pRi_lt, he.not_skip⟩, he.dvm_eq, hwf.negInf_eq]

private theorem a3Ear2FacEdgeOf_eval {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) (hden : 0 < env.c.den) {entries : List Fc6PortEntry}
    (hbuild : buildFc6Entries env = some entries)
    {it : Bool × Nat × VKey} {e : K4TransEdge} {w : Int}
    (h : a3Ear2FacEdgeOf env entries it = some (e, w)) :
    evalK4EdgeWeight (baseCertOfEnv env (materializeFc6Certs env entries)) e = some w := by
  rcases it with ⟨pb, idx, tau⟩
  unfold a3Ear2FacEdgeOf at h
  simp only [Option.bind_eq_bind] at h
  cases hent : entries[idx]? with
  | none => rw [hent] at h; cases h
  | some ent =>
    rw [hent] at h; simp only [Option.bind] at h
    have hidxLt : idx < entries.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hent; cases hent
    have hentEq : ent = entries[idx]'hidxLt := by
      rw [List.getElem?_eq_getElem hidxLt, Option.some.injEq] at hent; exact hent.symm
    have he := buildFc6Entries_wf hbuild ent (hentEq ▸ List.getElem_mem hidxLt)
    have hfcS := materializeFc6Certs_sound hwf hbuild
    cases hfd : env.faceSlotOpt (mkDSSFace env.p ent.s1 ent.s2 tau ent.sh.ekRoot) with
    | none => rw [hfd] at h; cases h
    | some iv =>
      rcases iv with ⟨fDss, dssV⟩
      rw [hfd] at h; dsimp only at h
      cases hti : env.getTauAllI tau with
      | none => rw [hti] at h; cases h
      | some ti =>
        rw [hti] at h; dsimp only at h
        cases hq3 : env.getQB ent.s1 tau ent.sh.ga1 with
        | none => rw [hq3] at h; cases h
        | some q3b =>
          rw [hq3] at h; dsimp only at h
          cases hq1 : env.getQB ent.s2 tau ent.sh.gb2 with
          | none => rw [hq1] at h; cases h
          | some q1b =>
            rw [hq1] at h; dsimp only [Option.bind] at h; cases h
            have hfdSpec : fDss < env.faceBounds.size ∧ env.faceBounds.getD fDss 0 = dssV := by
              unfold SliceEnv.faceSlotOpt at hfd
              cases hg : env.faceIdxMap.getOpt (mkDSSFace env.p ent.s1 ent.s2 tau ent.sh.ekRoot) with
              | none => simp [hg] at hfd
              | some rv =>
                simp only [hg, Option.bind_eq_bind, Option.bind] at hfd
                by_cases hb : (0 ≤ rv && rv.toNat < env.faceBounds.size) = true
                · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfd
                  rcases hfd with ⟨rfl, rfl⟩
                  exact ⟨(Bool.and_eq_true _ _ |>.mp hb).2 |> of_decide_eq_true, rfl⟩
                · simp [hb] at hfd
            have hsumF : sumBoundIdxs env.faceBounds (fDss :: ent.fBaseIdxs) = some (dssV + ent.fBaseSum) := by
              unfold sumBoundIdxs
              simp only [show ¬(env.faceBounds.size ≤ fDss) by omega, ↓reduceIte, he.fBase_sum, hfdSpec.2]
            have hfcOut := (hfcS.2.2 idx hidxLt).2.1
            rw [← hentEq] at hfcOut
            unfold evalK4EdgeWeight baseCertOfEnv
            dsimp only
            rw [hsumF]
            simp only [sumBoundIdxs, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
              upperPiRat_ite_eq hden,
              show ¬((materializeFc6Certs env entries).size ≤ idx) by omega, hfcOut, Option.some.injEq]
            dsimp only [a3Ear2FactoredExtraConst, baseCertOfEnv]
            omega

/-! ### Section 5.2: Header, Budget, Box-Match & `FlowDuality.checkK4Slice` Equivalence -/

/-- Exact equivalence between raw header box matching and materialized `checkK4SliceMatchesBox`. -/
theorem checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox {eval : K2EvaluatorSpec}
    {cache : K2VerifiedCache} {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (box : DomainBox) :
    checkK4SliceMatchesBox (materializeK4SliceCert env pi1 entries) box =
      checkRawSliceMatchesBox bun sl box bFullOverride := by
  obtain ⟨hwf, hbun, hsl, _, _, hBF, hB, hK, hd, he1, ha, he2, hfLo, hfHi, hsMin,
    hexS, hallowS1, hmaxC2, hgThr, hnTgt⟩ := initSliceEnv_wf hcache hinit
  unfold checkK4SliceMatchesBox checkRawSliceMatchesBox materializeK4SliceCert baseCertOfEnv
  have hknd := hwf.kind_eq
  rw [hbun] at hknd
  rw [hknd]
  dsimp only
  rw [hnTgt, hBF, hK, hd, he1, he2, ha, hfLo, hfHi, hmaxC2, hsMin, hexS, hallowS1, hgThr]
  rfl

private theorem decodeK4KindNat_eq {k : Nat} {knd : K4Kind}
    (h : decodeK4KindNat k = some knd) :
    (knd = .v4f → k = 101) ∧ (knd = .v5Excl → k = 102) ∧ (knd = .v4fCm4 → k = 103) := by
  unfold decodeK4KindNat at h
  split at h <;> cases h
  · exact ⟨fun _ => rfl, by simp, by simp⟩
  · exact ⟨by simp, fun _ => rfl, by simp⟩
  · exact ⟨by simp, by simp, fun _ => rfl⟩

private theorem decodeExclCoreTuples_empty (d : Nat) :
    decodeExclCoreTuples d #[] = [] := rfl

private theorem evalK4DeepSpecs_base_eq (env : SliceEnv) (pi1 : Array Int) (entries : List Fc6PortEntry) :
    ∀ l : List K4DeepSpec,
      evalK4DeepSpecs (materializeK4SliceCert env pi1 entries) l =
        evalK4DeepSpecs (baseCertOfEnv env #[]) l := by
  intro l
  induction l with
  | nil => rfl
  | cons ds rest ih =>
    unfold evalK4DeepSpecs
    rw [ih]
    rfl

private theorem checkK4IntCoreRow_base_eq (env : SliceEnv) (pi1 : Array Int)
    (entries : List Fc6PortEntry) (r : K4IntCoreRow) :
    checkK4IntCoreRow (materializeK4SliceCert env pi1 entries) r =
      checkK4IntCoreRow (baseCertOfEnv env #[]) r := by
  unfold checkK4IntCoreRow
  rw [evalK4DeepSpecs_base_eq]
  rfl

/-- **Streaming-to-Materialized `FlowDuality.checkK4Slice` Soundness**:
whenever `checkK4OnlineSliceEnv env = true`, `materializeK4SliceCert env pi1 entries`
passes the full pure `FlowDuality.checkK4Slice` checker. -/
theorem checkK4OnlineSliceEnv_checkK4Slice {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) (hok : checkK4OnlineSliceEnv env = true) :
    ∃ pi1 entries,
      streamRelaxA1 env.nL env.c.halfNeg env.pi0 (a1Items env) (a1EdgeOf env)
        (Array.replicate env.nL env.c.negInf) = some pi1 ∧
      (if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
       else entries = []) ∧
      checkK4Slice (materializeK4SliceCert env pi1 entries) = true := by
  unfold checkK4OnlineSliceEnv at hok
  set coreOk := if env.c.useIc then checkOnlineIntCore env else checkOnlineCondB env && checkOnlineCondC env
  by_cases hcore : (!coreOk) = true
  · simp only [hcore, ↓reduceIte] at hok; cases hok
  · simp only [hcore, Bool.false_eq_true, ↓reduceIte] at hok
    have hcoreT : coreOk = true := by cases hc : coreOk <;> simp [hc] at hcore ⊢
    cases hpi1 : streamRelaxA1 env.nL env.c.halfNeg env.pi0 (a1Items env) (a1EdgeOf env)
        (Array.replicate env.nL env.c.negInf) with
    | none => rw [hpi1] at hok; cases hok
    | some pi1 =>
      rw [hpi1] at hok; dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨⟨ha2_0, ha2_1⟩, ha2_p⟩, ha3⟩, ha3e⟩, ha3e2⟩
      have hfc6Ex : ∃ entries,
          (if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
           else entries = []) ∧
          (env.c.maxC2 = true → env.p.factoredC6 == 1 →
            streamAllOpt (a3Ear2FacItems env entries) (a3Ear2FacEdgeOf env entries) (a3EdgeOk env) = true) := by
        by_cases hc2 : env.c.maxC2 = true
        · by_cases hfc : (env.p.factoredC6 == 1) = true
          · simp only [hc2, hfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha3e2
            cases hbe : buildFc6Entries env with
            | none => rw [hbe] at ha3e2; cases ha3e2
            | some entries =>
              rw [hbe] at ha3e2
              exact ⟨entries, by simp [hc2, hfc], fun _ _ => ha3e2⟩
          · exact ⟨[], by simp [hc2, hfc], fun _ h => by simp [h] at hfc⟩
        · exact ⟨[], by simp [hc2], fun h _ => by simp [h] at hc2⟩
      obtain ⟨entries, hentSpec, ha3e2Fac⟩ := hfc6Ex
      refine ⟨pi1, entries, rfl, hentSpec, ?_⟩
      set cert := materializeK4SliceCert env pi1 entries
      set a1E := (a1Items env).filterMap (a1EdgeOf env)
      set a2_0E := (a2Xb0Items env).filterMap (a2Xb0EdgeOf env)
      set a2_1E := (a2Xb1Items env).filterMap (a2Xb1EdgeOf env)
      set a2_pE := materializeOptSkip (a2PsiItems env) (a2PsiEdgeOf env)
      set a2All := a2_0E ++ a2_1E ++ a2_pE
      set pi1Full := lowerUnreachablePi1 env.nL env.c.halfNeg pi1 env.pi2 a2All
      have hA1S := streamRelaxA1_spec (a1EdgeOf env) (a1Items env)
        (Array.replicate env.nL env.c.negInf) pi1 (by simp) hpi1
      have hPi1Full := lowerUnreachablePi1_spec (halfNeg := env.c.halfNeg) (pi2 := env.pi2) hA1S.1 a2All
      have hpi1Sz : pi1Full.size = env.nL := hPi1Full.1
      have hPackSz : (env.pi0 ++ pi1Full ++ env.pi2).size = 3 * env.nL := by
        simp only [Array.size_append, hwf.pi0_sz, hpi1Sz, hwf.pi2_sz]; omega
      -- Extract all header guards from `hwf.hdr_ok`
      have hhdr := hwf.hdr_ok
      unfold checkHeaderGuards at hhdr
      simp only [Bool.and_eq_true, and_assoc] at hhdr
      rcases hhdr with
        ⟨hden, hd1, _, hB0le, hfLoHi, hsMin2, hkindOk, hd1g, hno00g, hmTaug,
         hmu2L, hmu2H, hmu3L, hmu3H, hexSg, hgThrg, hmaxC2g, he1g, hag, he2g,
         hmu3N3, hn23D2, hicG⟩
      have hKindCert :
          (match cert.kind with
           | .v4f => cert.exclCoreTuples.isEmpty && cert.B == cert.BFull
           | .v5Excl => cert.useIntCore && cert.B == cert.BFull
           | .v4fCm4 =>
               cert.exclCoreTuples.isEmpty &&
               cert.mOrig == 3 && cert.a == 1 && cert.e2 == 0 &&
               cert.B + 1 == cert.BFull &&
               cert.K + cert.d + cert.a + cert.BFull == cert.nTarget) = true := by
        have hknd := decodeK4KindNat_eq hwf.kind_eq
        have hck := hwf.ckind_eq
        dsimp only [cert, materializeK4SliceCert, baseCertOfEnv]
        cases hkk : env.knd with
        | v4f =>
          have h101 : env.bun.kind = 101 := hknd.1 hkk
          have hexE : env.sl.exclCore = #[] := hwf.excl_non102 (by omega)
          have h101c : env.c.kind = 101 := hck.trans h101
          simp only [h101c, beq_self_eq_true, ↓reduceIte] at hkindOk
          rw [hexE, decodeExclCoreTuples_empty]
          simpa using hkindOk
        | v5Excl =>
          have h102 : env.bun.kind = 102 := hknd.2.1 hkk
          have h102c : env.c.kind = 102 := hck.trans h102
          simp only [h102c, show (102 == 101) = false by decide, Bool.false_eq_true,
            beq_self_eq_true, ↓reduceIte] at hkindOk
          simpa [Bool.and_comm] using hkindOk
        | v4fCm4 =>
          have h103 : env.bun.kind = 103 := hknd.2.2 hkk
          have hexE : env.sl.exclCore = #[] := hwf.excl_non102 (by omega)
          have h103c : env.c.kind = 103 := hck.trans h103
          simp only [h103c, show (103 == 101) = false by decide, show (103 == 102) = false by decide,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hkindOk
          rw [hexE, decodeExclCoreTuples_empty]
          simpa [Bool.and_assoc] using hkindOk
      have hD1Cert :
          (if cert.d == 1 then
             cert.fLo == 0 && cert.fHi == 0 && !cert.useIntCore && cert.condB.isEmpty
           else true) = true := by
        dsimp only [cert, materializeK4SliceCert, baseCertOfEnv]
        by_cases hdEq : env.c.d = 1
        · have hdB : (env.c.d == 1) = true := by simp [hdEq]
          simp only [hdB, ↓reduceIte] at hd1g ⊢
          have hcbEmpty : condBItems env = [] := by
            unfold condBItems
            have : ¬(1 < env.c.d) := by omega
            simp [this]
          simp only [hd1g, hcbEmpty, List.filterMap_nil, Array.isEmpty_empty, ite_self, Bool.and_true]
        · have hdF : (env.c.d == 1) = false := by simp [hdEq]
          simp only [hdF, Bool.false_eq_true, ↓reduceIte]
      have hIcGuardCert :
          (if cert.useIntCore then
             cert.kOff ≤ 4 && cert.fHi - cert.fLo + 1 ≤ cert.dCoreByF.size
           else true) = true := by
        dsimp only [cert, materializeK4SliceCert, baseCertOfEnv]
        by_cases hic : env.c.useIc = true
        · simp only [hic, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hicG
          simp only [hic, ↓reduceIte, Bool.and_eq_true]
          exact ⟨decide_eq_true (by omega), decide_eq_true hicG.2.2⟩
        · have hicF : env.c.useIc = false := Bool.eq_false_iff.mpr hic
          simp only [hicF, Bool.false_eq_true, ↓reduceIte]
      have hFc6All : cert.fc6Certs.toList.all checkK4FactoredC6 = true := by
        dsimp only [cert, materializeK4SliceCert, baseCertOfEnv]
        by_cases hfcm : (env.c.maxC2 && env.p.factoredC6 == 1) = true
        · simp only [hfcm, ↓reduceIte] at hentSpec ⊢
          exact (materializeFc6Certs_sound hwf hentSpec).2.1
        · have hfcmF : (env.c.maxC2 && env.p.factoredC6 == 1) = false := Bool.eq_false_iff.mpr hfcm
          simp only [hfcmF, Bool.false_eq_true, ↓reduceIte, Array.toList_empty, List.all_nil]
      have hCoreCert :
          (if cert.useIntCore then
             cert.intCoreRows.toList.all (checkK4IntCoreRow cert)
           else
             cert.condB.toList.all (checkK4CondB cert) &&
             cert.condC.toList.all (checkK4CondC cert)) = true := by
        by_cases hic : env.c.useIc = true
        · dsimp only [coreOk] at hcoreT
          simp only [hic, ↓reduceIte] at hcoreT
          have hcUse : cert.useIntCore = true := hic
          have hcr : cert.intCoreRows.toList = (intCoreItems env).filterMap (intCoreRowOf env) := by
            change (if env.c.useIc then ((intCoreItems env).filterMap (intCoreRowOf env)).toArray else #[]).toList = _
            rw [hic]; rfl
          rw [hcUse, hcr]; simp only [↓reduceIte]
          rw [List.all_eq_true]
          intro r hr
          rw [show checkK4IntCoreRow cert r = checkK4IntCoreRow (baseCertOfEnv env #[]) r from
            checkK4IntCoreRow_base_eq env pi1 entries r]
          exact streamAllOpt_mem_ok hcoreT r hr
        · have hicF : env.c.useIc = false := Bool.eq_false_iff.mpr hic
          dsimp only [coreOk] at hcoreT
          simp only [hicF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcoreT
          have hcUse : cert.useIntCore = false := hicF
          have hcb : cert.condB.toList = (condBItems env).filterMap (condBRowOf env) := by
            change (if env.c.useIc then #[] else ((condBItems env).filterMap (condBRowOf env)).toArray).toList = _
            rw [hicF]; rfl
          have hcc : cert.condC.toList = (condCItems env).filterMap (condCRowOf env) := by
            change (if env.c.useIc then #[] else ((condCItems env).filterMap (condCRowOf env)).toArray).toList = _
            rw [hicF]; rfl
          rw [hcUse, hcb, hcc]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          exact ⟨List.all_eq_true.mpr fun r hr => streamAllOpt_mem_ok hcoreT.1 r hr,
                 List.all_eq_true.mpr fun r hr => streamAllOpt_mem_ok hcoreT.2 r hr⟩
      have hBudgetCert :
          (List.range (cert.fHi - cert.fLo + 1)).all (fun df => evalK4BudgetHi cert (cert.fLo + df) < 0) = true := by
        have hbgt := hwf.bgt_ok
        unfold checkBudget at hbgt
        have hB0cast : (cert.B0 : Int) = (env.c.B : Int) - (env.c.a : Int) - (env.c.e1 : Int) - 2 * (env.c.e2 : Int) :=
          K4SliceCert.B0_cast_int (of_decide_eq_true hB0le)
        rw [List.all_eq_true]
        intro df hdf
        have hdfLt : df < env.c.fHi - env.c.fLo + 1 := List.mem_range.mp hdf
        have h1 := of_decide_eq_true ((allIdx_iff _ _).mp hbgt df hdfLt)
        have hEv : evalK4BudgetHi cert (cert.fLo + df) < 0 := by
          unfold evalK4BudgetHi
          rw [hB0cast]
          change (((env.c.K : Int) * env.c.A +
            ((env.c.B : Int) - (env.c.a : Int) - (env.c.e1 : Int) - 2 * (env.c.e2 : Int)) * env.c.Bp +
            (2 * (env.c.d : Int) - 2 - ((env.c.fLo + df : Nat) : Int)) * env.c.Cs +
            (if env.c.useIc then env.c.dCore.getD (env.c.fLo + df - env.c.fLo) 0
             else (if 0 < env.c.fHi then ((env.c.fLo + df : Nat) : Int) * env.c.Fd else 0) + (env.c.d : Int) * env.c.Dd) +
            (if env.c.mTau then 0 else (env.c.e1 : Int) * env.c.M) +
            (env.c.a : Int) * env.c.Leaf + (env.c.e2 : Int) * env.c.Me2 +
            (if env.c.maxC2 then env.c.M2 else 0)) -
            (env.c.sMin : Int) * env.c.lamEar - env.c.lamG + upperPiRat (-2 * env.c.L) env.c.den) < 0
          rw [Nat.add_sub_cancel_left]
          exact h1
        exact decide_eq_true hEv
      have hEdgesCert : cert.edges.toList.all (checkK4Edge cert) = true := by
        set fc6s := if env.c.maxC2 && env.p.factoredC6 == 1 then materializeFc6Certs env entries else #[]
        have hEvalEq : ∀ e, evalK4EdgeWeight cert e = evalK4EdgeWeight (baseCertOfEnv env fc6s) e :=
          fun _ => rfl
        have hGetL0 : ∀ i < env.nL, cert.piPotentials.getD i 0 = env.pi0.getD i 0 := fun i hi => by
          change (env.pi0 ++ pi1Full ++ env.pi2).getD i 0 = env.pi0.getD i 0
          have hi0 : i < env.pi0.size := by rw [hwf.pi0_sz]; exact hi
          have hi01 : i < (env.pi0 ++ pi1Full).size := by simp only [Array.size_append]; omega
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by simp only [Array.size_append]; omega),
            Array.getElem?_eq_getElem hi0, Option.getD_some, Option.getD_some,
            Array.getElem_append_left hi01, Array.getElem_append_left hi0]
        have hGetL1 : ∀ i < env.nL, cert.piPotentials.getD (env.nL + i) 0 = pi1Full.getD i 0 := fun i hi => by
          change (env.pi0 ++ pi1Full ++ env.pi2).getD (env.nL + i) 0 = pi1Full.getD i 0
          have hi1 : i < pi1Full.size := by rw [hpi1Sz]; exact hi
          have hi01 : env.nL + i < (env.pi0 ++ pi1Full).size := by
            simp only [Array.size_append, hwf.pi0_sz, hpi1Sz]; omega
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by simp only [Array.size_append, hwf.pi0_sz, hpi1Sz, hwf.pi2_sz]; omega),
            Array.getElem?_eq_getElem hi1, Option.getD_some, Option.getD_some,
            Array.getElem_append_left hi01,
            Array.getElem_append_right (by rw [hwf.pi0_sz]; omega)]
          simp [hwf.pi0_sz]
        have hGetL2 : ∀ i < env.nL, cert.piPotentials.getD (2 * env.nL + i) 0 = env.pi2.getD i 0 := fun i hi => by
          change (env.pi0 ++ pi1Full ++ env.pi2).getD (2 * env.nL + i) 0 = env.pi2.getD i 0
          have hi2 : i < env.pi2.size := by rw [hwf.pi2_sz]; exact hi
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by simp only [Array.size_append, hwf.pi0_sz, hpi1Sz, hwf.pi2_sz]; omega),
            Array.getElem?_eq_getElem hi2, Option.getD_some, Option.getD_some,
            Array.getElem_append_right (by simp only [Array.size_append, hwf.pi0_sz, hpi1Sz]; omega)]
          simp only [Array.size_append, hwf.pi0_sz, hpi1Sz]
          congr 1; omega
        have hA2Check : ∀ ew ∈ a2All, a2EdgeOk env pi1 ew = true →
            evalK4EdgeWeight (baseCertOfEnv env fc6s) ew.1 = some ew.2 →
            checkK4Edge cert ew.1 = true := by
          intro ew hew hok2 heval
          rcases ew with ⟨e, w⟩
          unfold a2EdgeOk at hok2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok2
          rcases hok2 with ⟨⟨⟨⟨hsrcEq, hi1Lt⟩, hdstEq⟩, hi2Lt⟩, hineq⟩
          set idx1 := e.src - env.nL
          set idx2 := e.dst - 2 * env.nL
          unfold checkK4Edge
          rw [hEvalEq, heval, hsrcEq, hdstEq, hGetL1 idx1 hi1Lt, hGetL2 idx2 hi2Lt]
          have hszC : cert.piPotentials.size = 3 * env.nL := hPackSz
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          by_cases hreach : env.c.halfNeg < pi1.getD idx1 env.c.negInf
          · have hreach' : env.c.halfNeg < pi1.getD idx1 (env.c.halfNeg * 2) := by
              rwa [← hwf.negInf_eq]
            rw [hPi1Full.2.1 idx1 hi1Lt hreach']
            simp only [hreach, ↓reduceIte, decide_eq_true_eq] at hineq
            have hgetEq : pi1.getD idx1 0 = pi1.getD idx1 env.c.negInf := by
              rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_getElem (by rw [hA1S.1]; exact hi1Lt), Option.getD_some, Option.getD_some]
            rw [hgetEq]; omega
          · have hunr : pi1.getD idx1 (env.c.halfNeg * 2) ≤ env.c.halfNeg := by
              rw [← hwf.negInf_eq]; omega
            have hlow := hPi1Full.2.2 (e, w) hew hsrcEq hi1Lt hdstEq hi2Lt hunr
            dsimp only [idx1, idx2, pi1Full] at hlow ⊢
            omega
        have hA3Check : ∀ ew : K4TransEdge × Int, a3EdgeOk env ew = true →
            evalK4EdgeWeight (baseCertOfEnv env fc6s) ew.1 = some ew.2 →
            checkK4Edge cert ew.1 = true := by
          intro ew hok3 heval
          rcases ew with ⟨e, w⟩
          unfold a3EdgeOk at hok3
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok3
          rcases hok3 with ⟨⟨⟨hsrcEq, hi2Lt⟩, hdstLt⟩, hineq⟩
          set idx2 := e.src - 2 * env.nL
          unfold checkK4Edge
          rw [hEvalEq, heval, hsrcEq, hGetL2 idx2 hi2Lt, hGetL0 e.dst hdstLt]
          have hszC : cert.piPotentials.size = 3 * env.nL := hPackSz
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [List.all_eq_true]
        intro e he
        change e ∈ ((a1E ++ a2All ++ (a3Items env).filterMap (a3EdgeOf env) ++
          (if env.c.allowS1 then (a3EarItems env).filterMap (a3EarEdgeOf env) else []) ++
          (if !env.c.maxC2 then []
           else if env.p.factoredC6 == 1 then (a3Ear2FacItems env entries).filterMap (a3Ear2FacEdgeOf env entries)
           else (a3Ear2UnfacItems env).filterMap (a3Ear2UnfacEdgeOf env))).map Prod.fst) at he
        obtain ⟨⟨e', w⟩, hmem, rfl⟩ := List.mem_map.mp he
        dsimp only [a2All] at hmem
        simp only [List.mem_append, or_assoc] at hmem
        rcases hmem with hm | hm | hm | hm | hm | hm | hm
        · -- A1
          obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
          have heval := a1EdgeOf_eval env fc6s (of_decide_eq_true hden) hit
          have hst := hA1S.2.2.1 (e', w) hm
          rcases hst with ⟨hsrcLt, hdstEq, hi1Lt, hreach, hle⟩
          dsimp only at hsrcLt hdstEq hi1Lt hreach hle
          unfold checkK4Edge
          rw [hEvalEq, heval, hdstEq, hGetL0 e'.src hsrcLt, hGetL1 (e'.dst - env.nL) hi1Lt,
            hPi1Full.2.1 (e'.dst - env.nL) hi1Lt hreach]
          have hszC : cert.piPotentials.size = 3 * env.nL := hPackSz
          have hgetEq : pi1.getD (e'.dst - env.nL) 0 = pi1.getD (e'.dst - env.nL) (env.c.halfNeg * 2) := by
            rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by rw [hA1S.1]; exact hi1Lt), Option.getD_some, Option.getD_some]
          rw [hgetEq]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · -- A2_xb0
          obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
          exact hA2Check (e', w) (by simp [a2All, a2_0E, hm]) (streamAllOpt_mem_ok ha2_0 _ hm)
            (a2Xb0EdgeOf_eval env fc6s hit)
        · -- A2_xb1
          obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
          exact hA2Check (e', w) (by simp [a2All, a2_1E, hm]) (streamAllOpt_mem_ok ha2_1 _ hm)
            (a2Xb1EdgeOf_eval env fc6s hit)
        · -- A2_psi
          obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
          have hit' : a2PsiEdgeOf env it = some (some (e', w)) := by
            cases h1 : a2PsiEdgeOf env it with
            | none => simp [h1] at hit
            | some ob =>
              cases ob with
              | none => simp [h1] at hit
              | some ew' => simp only [h1, Option.some.injEq] at hit; subst hit; rfl
          exact hA2Check (e', w) (by simp [a2All, a2_pE, hm]) (streamAllOptSkip_mem_ok ha2_p _ hm)
            (a2PsiEdgeOf_eval env fc6s hit')
        · -- A3
          obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
          exact hA3Check (e', w) (streamAllOpt_mem_ok ha3 _ hm) (a3EdgeOf_eval env fc6s hit)
        · -- A3_ear
          by_cases hs1 : env.c.allowS1 = true
          · simp only [hs1, ↓reduceIte] at hm ha3e
            obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
            exact hA3Check (e', w) (streamAllOpt_mem_ok ha3e _ hm) (a3EarEdgeOf_eval env fc6s (of_decide_eq_true hden) hit)
          · have hs1F : env.c.allowS1 = false := Bool.eq_false_iff.mpr hs1
            simp only [hs1F, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
        · -- A3_ear2
          by_cases hc2 : env.c.maxC2 = true
          · by_cases hfc : (env.p.factoredC6 == 1) = true
            · simp only [hc2, hfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm hentSpec
              have hfcsEq : fc6s = materializeFc6Certs env entries := by simp [fc6s, hc2, hfc]
              obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
              exact hA3Check (e', w) (streamAllOpt_mem_ok (ha3e2Fac hc2 hfc) _ hm)
                (by rw [hfcsEq]; exact a3Ear2FacEdgeOf_eval hwf (of_decide_eq_true hden) hentSpec hit)
            · simp only [hc2, hfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ha3e2
              obtain ⟨it, _, hit⟩ := List.mem_filterMap.mp hm
              exact hA3Check (e', w) (streamAllOpt_mem_ok ha3e2 _ hm) (a3Ear2UnfacEdgeOf_eval env fc6s (of_decide_eq_true hden) hit)
          · have hc2F : env.c.maxC2 = false := Bool.eq_false_iff.mpr hc2
            simp only [hc2F, Bool.not_false, ↓reduceIte] at hm; cases hm
      -- Assemble all conjuncts of `FlowDuality.checkK4Slice cert = true`
      unfold checkK4Slice
      simp only [Bool.and_eq_true, and_assoc]
      exact ⟨hden, hd1, hfLoHi, hsMin2, hB0le, hKindCert, hD1Cert, hno00g, hmTaug,
        hmu2L, hmu2H, hmu3L, hmu3H, hexSg, hgThrg, hmaxC2g, he1g, hag, he2g,
        hmu3N3, hn23D2, hIcGuardCert, hwf.psi_ok, hFc6All, hCoreCert, hEdgesCert, hBudgetCert⟩

/-! ### Section 5.3: 10-Clause Scoped Transition Completeness (`K4OnlineTransitionComplete`) -/

private theorem buildSigmas_isLp_false {p : AutoParams} (ha0 : p.a = 0) :
    ∀ s ∈ (buildSigmas p).toList, s.isLp = false := by
  unfold buildSigmas
  simp only [ha0, beq_self_eq_true, ↓reduceIte]
  have hfold : ∀ (xs : List Nat) (acc : Array DPState),
      (∀ s ∈ acc.toList, s.isLp = false) →
      ∀ s ∈ (xs.foldl (init := acc) fun acc1 xb =>
        (List.range (p.gMax + 1)).foldl (init := acc1) fun acc2 g =>
          acc2.push ⟨false, xb, g, 0, 0⟩).toList, s.isLp = false := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons xb rest ih =>
      intro acc hacc
      refine ih _ ?_
      have hinner : ∀ (gs : List Nat) (a : Array DPState),
          (∀ s ∈ a.toList, s.isLp = false) →
          ∀ s ∈ (gs.foldl (init := a) fun acc2 g => acc2.push ⟨false, xb, g, 0, 0⟩).toList,
            s.isLp = false := by
        intro gs
        induction gs with
        | nil => intro a ha; exact ha
        | cons g gr ihg =>
          intro a ha
          refine ihg _ fun s hs => ?_
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs
          rcases hs with hOld | rfl
          · exact ha s hOld
          · rfl
      exact hinner (List.range (p.gMax + 1)) acc hacc
  set xbs : Array Nat := if (0 == 1 && p.d == 2) = true then #[0, 1] else #[0, 1, 2]
  rw [← Array.foldl_toList]
  exact hfold xbs.toList #[] (fun _ hm => by cases hm)

private theorem SliceEnv.getTauAllI_spec {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) {tau : VKey} {ti : Nat}
    (h : env.getTauAllI tau = some ti) :
    ti < env.tauAll.size ∧ env.tauAll.getD ti default = tau := by
  unfold SliceEnv.getTauAllI at h
  cases hg : env.tauAllIdx.getOpt tau with
  | none => simp [hg] at h
  | some v =>
    simp only [hg, Option.bind_eq_bind, Option.bind] at h
    by_cases hb : (0 ≤ v && v.toNat < env.tauAll.size) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hwfV := hwf.tauAllIdx_wf.getOpt_sound hg
      exact ⟨hwfV.2.1, hwfV.2.2⟩
    · simp [hb] at h

private theorem SliceEnv.getSkIdx_spec {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) {sk : VKey} {bi : Nat}
    (h : env.getSkIdx sk = some bi) :
    bi < env.psiBlks.size ∧ bi < env.svKeys.size ∧
    env.svKeys.getD bi default = sk ∧ (env.getSkIdx sk).getD 0 = bi := by
  have hget : (env.getSkIdx sk).getD 0 = bi := by simp [h]
  unfold SliceEnv.getSkIdx at h
  cases hg : env.skMap.getOpt sk with
  | none => simp [hg] at h
  | some v =>
    simp only [hg, Option.bind_eq_bind, Option.bind] at h
    by_cases hb : (0 ≤ v && v.toNat < env.psiBlks.size) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hwfV := hwf.skMap_wf.getOpt_sound hg
      exact ⟨by rw [hwf.psi_sz]; exact hwfV.2.1, hwfV.2.1, hwfV.2.2, hget⟩
    · simp [hb] at h

private theorem SliceEnv.faceSlotOpt_spec {env : SliceEnv} {fk : FKey} {idx : Nat} {v : Int}
    (h : env.faceSlotOpt fk = some (idx, v)) :
    env.faceSlotOf fk = idx ∧ idx < env.faceBounds.size ∧ env.faceBounds.getD idx 0 = v := by
  have hslot : env.faceSlotOf fk = idx := by unfold SliceEnv.faceSlotOf; simp [h]
  unfold SliceEnv.faceSlotOpt at h
  cases hg : env.faceIdxMap.getOpt fk with
  | none => simp [hg] at h
  | some rv =>
    simp only [hg, Option.bind_eq_bind, Option.bind] at h
    by_cases hb : (0 ≤ rv && rv.toNat < env.faceBounds.size) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hslot, (Bool.and_eq_true _ _ |>.mp hb).2 |> of_decide_eq_true, rfl⟩
    · simp [hb] at h

private theorem SliceEnv.bndSlotOpt_spec {env : SliceEnv} {sp : BSpec} {idx : Nat} {v : Int}
    (h : env.bndSlotOpt sp = some (idx, v)) :
    env.bndSlotOf sp = idx ∧ idx < env.bndBounds.size ∧ env.bndBounds.getD idx 0 = v := by
  have hslot : env.bndSlotOf sp = idx := by unfold SliceEnv.bndSlotOf; simp [h]
  unfold SliceEnv.bndSlotOpt at h
  cases hg : env.bndIdxMap.getOpt sp with
  | none => simp [hg] at h
  | some rv =>
    simp only [hg, Option.bind_eq_bind, Option.bind] at h
    by_cases hb : (0 ≤ rv && rv.toNat < env.bndBounds.size) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hslot, (Bool.and_eq_true _ _ |>.mp hb).2 |> of_decide_eq_true, rfl⟩
    · simp [hb] at h

private theorem splitFaceSlots_nil_pad (env : SliceEnv) :
    ∀ (fks : List FKey) (fs : List Nat),
      splitFaceSlots env fks = (fs, []) → fks.map env.faceSlotOf = fs := by
  intro fks
  induction fks with
  | nil =>
    intro fs h
    simp only [splitFaceSlots, Prod.mk.injEq] at h
    exact h.1
  | cons fk rest ih =>
    intro fs h
    unfold splitFaceSlots at h
    dsimp only at h
    by_cases hpad : (fk.tag == tPAD) = true
    · simp only [hpad, ↓reduceIte, Prod.mk.injEq] at h
      cases h.2
    · simp only [hpad, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hnil⟩
      have hrec : splitFaceSlots env rest = ((splitFaceSlots env rest).1, []) :=
        Prod.ext rfl hnil
      simp only [List.map_cons, ih _ hrec]

private theorem list_foldlM_mono {α β : Type} {f : Array β → α → Option (Array β)}
    (hmono : ∀ (a a' : Array β) (x : α), f a x = some a' → ∀ y ∈ a.toList, y ∈ a'.toList) :
    ∀ (l : List α) (a out : Array β),
      l.foldlM f a = some out →
      (∀ y ∈ a.toList, y ∈ out.toList) ∧
      (∀ x ∈ l, ∃ a1 a2, f a1 x = some a2 ∧ ∀ y ∈ a2.toList, y ∈ out.toList) := by
  intro l
  induction l with
  | nil =>
    intro a out h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hy => hy, fun _ hx => by cases hx⟩
  | cons x rest ih =>
    intro a out h
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    cases hfx : f a x with
    | none => rw [hfx] at h; cases h
    | some a1 =>
      rw [hfx] at h; simp only [Option.bind] at h
      obtain ⟨hsub1, hrest⟩ := ih a1 out h
      refine ⟨fun y hy => hsub1 y (hmono a a1 x hfx y hy), fun x' hx' => ?_⟩
      rcases List.mem_cons.mp hx' with rfl | hmr
      · exact ⟨a, a1, hfx, hsub1⟩
      · exact hrest x' hmr

private theorem mem_buildPsiStageEdges {p : AutoParams} {c : SliceCtx}
    {tauBnd : Array VKey} {getTauAllI : VKey → Option Nat} {getFaceVal : FKey → Option Int}
    {psiSigs : Array DPState} {sk : VKey} {tagL tagR : Nat}
    {out : Array (Nat × Nat × Int)}
    (h : buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tagL tagR = some out) :
    ∀ s ∈ psiSigs.toList, (if c.a == 1 then s.sv else s.svStd) = sk →
    ∀ u < tauBnd.size, ∀ v < tauBnd.size,
      ∃ tiL tiR hv,
        getTauAllI (tauBnd.getD u default) = some tiL ∧
        getTauAllI (tauBnd.getD v default) = some tiR ∧
        getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) = some hv ∧
        (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0) ∈ out.toList := by
  unfold buildPsiStageEdges at h
  set matching := psiSigs.filter fun s => (if c.a == 1 then s.sv else s.svStd) == sk
  let stepV (s : DPState) (u : Nat) (tL : VKey) (tiL : Nat)
      (acc2 : Array (Nat × Nat × Int)) (v : Nat) : Option (Array (Nat × Nat × Int)) := do
    let tR := tauBnd.getD v default
    let tiR ← getTauAllI tR
    let f := mkSDDFace p s tL tR tagL tagR
    let hv ← getFaceVal f
    let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
    some (acc2.push (u, v, w))
  have hmonoV : ∀ s u tL tiL a a' v, stepV s u tL tiL a v = some a' →
      ∀ y ∈ a.toList, y ∈ a'.toList := by
    intro s u tL tiL a a' v hv y hy
    dsimp only [stepV] at hv
    simp only [Option.bind_eq_bind] at hv
    cases h1 : getTauAllI (tauBnd.getD v default) with
    | none => rw [h1] at hv; cases hv
    | some tiR =>
      rw [h1] at hv; simp only [Option.bind] at hv
      cases h2 : getFaceVal (mkSDDFace p s tL (tauBnd.getD v default) tagL tagR) with
      | none => rw [h2] at hv; cases hv
      | some fval =>
        rw [h2] at hv; dsimp only [Option.bind] at hv; cases hv
        rw [Array.toList_push, List.mem_append]; exact Or.inl hy
  let stepU (s : DPState) (acc1 : Array (Nat × Nat × Int)) (u : Nat) :
      Option (Array (Nat × Nat × Int)) := do
    let tL := tauBnd.getD u default
    let tiL ← getTauAllI tL
    (List.range tauBnd.size).foldlM (stepV s u tL tiL) acc1
  have hmonoU : ∀ s a a' u, stepU s a u = some a' → ∀ y ∈ a.toList, y ∈ a'.toList := by
    intro s a a' u hu
    dsimp only [stepU] at hu
    simp only [Option.bind_eq_bind] at hu
    cases h1 : getTauAllI (tauBnd.getD u default) with
    | none => rw [h1] at hu; cases hu
    | some tiL =>
      rw [h1] at hu; simp only [Option.bind] at hu
      exact (list_foldlM_mono (hmonoV s u (tauBnd.getD u default) tiL) _ a a' hu).1
  let stepS (acc : Array (Nat × Nat × Int)) (s : DPState) : Option (Array (Nat × Nat × Int)) :=
    (List.range tauBnd.size).foldlM (stepU s) acc
  have hmonoS : ∀ a a' s, stepS a s = some a' → ∀ y ∈ a.toList, y ∈ a'.toList := fun a a' s hs =>
    (list_foldlM_mono (hmonoU s) _ a a' hs).1
  have hL : matching.toList.foldlM stepS #[] = some out := by
    rw [Array.foldlM_toList]; exact h
  have hAllS := (list_foldlM_mono hmonoS matching.toList #[] out hL).2
  intro s hs hsk u hu v hv
  have hsM : s ∈ matching.toList := by
    rw [Array.mem_toList_iff] at hs ⊢
    exact Array.mem_filter.mpr ⟨hs, by rw [beq_iff_eq]; exact hsk⟩
  obtain ⟨a1, a2, hsEq, hsubS⟩ := hAllS s hsM
  obtain ⟨b1, b2, huEq, hsubU⟩ := (list_foldlM_mono (hmonoU s) _ a1 a2 hsEq).2 u (List.mem_range.mpr hu)
  dsimp only [stepU] at huEq
  simp only [Option.bind_eq_bind] at huEq
  cases htiL : getTauAllI (tauBnd.getD u default) with
  | none => rw [htiL] at huEq; cases huEq
  | some tiL =>
    rw [htiL] at huEq; simp only [Option.bind] at huEq
    obtain ⟨c1, c2, hvEq, hsubV⟩ :=
      (list_foldlM_mono (hmonoV s u (tauBnd.getD u default) tiL) _ b1 b2 huEq).2 v (List.mem_range.mpr hv)
    dsimp only [stepV] at hvEq
    simp only [Option.bind_eq_bind] at hvEq
    cases htiR : getTauAllI (tauBnd.getD v default) with
    | none => rw [htiR] at hvEq; cases hvEq
    | some tiR =>
      rw [htiR] at hvEq; simp only [Option.bind] at hvEq
      cases hfv : getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) with
      | none => rw [hfv] at hvEq; cases hvEq
      | some fval =>
        rw [hfv] at hvEq; dsimp only [Option.bind] at hvEq
        cases hvEq
        refine ⟨tiL, tiR, fval, rfl, rfl, rfl, hsubS _ (hsubU _ (hsubV _ ?_))⟩
        rw [Array.toList_push, List.mem_append, List.mem_singleton]
        exact Or.inr rfl

private theorem k4CutKind_bit_eq (k : K4CutKind) :
    (if (k != .ord) = true then 1 else 0) = if 0 < k.toNat then 1 else 0 := by
  cases k <;> decide

private theorem k4CutKind_mPen_eq (c : K4SliceCert) (k : K4CutKind) :
    (if k.toNat == 1 then c.M else if k.toNat == 2 then c.Me2 else 0) = k.mPen c := by
  cases k <;> rfl

private theorem buildFc6EdgeW_weight_eq {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) {bsBase : Array BBase}
    {cutKinds : List K4CutKind} {cutBits : List Bool} {pL pR : K4CutPair}
    {t : Nat} (ht : t < bsBase.size)
    (hckLen : cutKinds.length = bsBase.size)
    (hbitEq : ∀ j < bsBase.size, cutBits.getD j false = (cutKinds.getD j .ord != .ord))
    (hpos :
      let bp := if t == 0 then (if pL.1 then 1 else 0) else (if cutBits.getD (t - 1) false then 1 else 0)
      let bn := if t + 1 < bsBase.size then (if cutBits.getD (t + 1) false then 1 else 0) else (if pR.2 then 1 else 0)
      env.c.halfNeg < fc6GetW (buildFc6EdgeW env bsBase) t (cutKinds.getD t .ord).toNat bp bn (env.c.halfNeg * 2)) :
    let bp := if t == 0 then (if pL.1 then 1 else 0) else (if cutBits.getD (t - 1) false then 1 else 0)
    let bn := if t + 1 < bsBase.size then (if cutBits.getD (t + 1) false then 1 else 0) else (if pR.2 then 1 else 0)
    let pat := cutPatFromKinds false 0 cutKinds pL pR
    let bSpecs := (applyFanCutPat 0 5 #[] bsBase pat).2
    let bIdxs := bSpecs.map env.bndSlotOf
    fc6GetW (buildFc6EdgeW env bsBase) t (cutKinds.getD t .ord).toNat bp bn (env.c.halfNeg * 2) =
      env.bndBounds.getD (bIdxs.getD t 0) 0 - (cutKinds.getD t .ord).mPen (baseCertOfEnv env #[]) := by
  intro bp bn pat bSpecs bIdxs
  have hkdLt : (cutKinds.getD t .ord).toNat < 3 := by cases cutKinds.getD t .ord <;> decide
  have hbpLt : bp < 2 := by dsimp only [bp]; split_ifs <;> omega
  have hbnLt : bn < 2 := by dsimp only [bn]; split_ifs <;> omega
  have hnegLt : env.c.negInf ≤ env.c.halfNeg := by
    rw [hwf.negInf_eq, hwf.halfNeg_eq]; unfold k4HalfNeg; omega
  have hgetW :
      fc6GetW (buildFc6EdgeW env bsBase) t (cutKinds.getD t .ord).toNat bp bn (env.c.halfNeg * 2) =
        let kd := (cutKinds.getD t .ord).toNat
        let singleMode := env.c.e1 + env.c.e2 == 1
        let skipKd := (kd == 1 && env.c.e1 == 0) || (kd == 2 && env.c.e2 == 0)
        let be : Int := if 0 < kd then 1 else 0
        let mPen := if kd == 1 then env.c.M else if kd == 2 then env.c.Me2 else 0
        if skipKd ||
           (singleMode && be == 1 && bp == 1) ||
           (singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
           (env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
          env.c.negInf
        else
          match env.bndSlotOpt ⟨bsBase[t]'ht, kd, be - (bp : Int), be - (bn : Int)⟩ with
          | some (_, cv) => cv - mPen
          | none => env.c.negInf := by
    unfold fc6GetW buildFc6EdgeW
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem ht,
      Option.map_some, Option.getD_some, Array.getElem?_ofFn, hkdLt, hbpLt, hbnLt, ↓reduceDIte]
  dsimp only at hpos
  change env.c.halfNeg < fc6GetW (buildFc6EdgeW env bsBase) t (cutKinds.getD t .ord).toNat bp bn (env.c.halfNeg * 2) at hpos
  rw [hgetW] at hpos ⊢
  dsimp only at hpos ⊢
  set kd := (cutKinds.getD t .ord).toNat
  set singleMode := env.c.e1 + env.c.e2 == 1
  set skipKd := (kd == 1 && env.c.e1 == 0) || (kd == 2 && env.c.e2 == 0)
  set be : Int := if 0 < kd then 1 else 0
  set mPen := if kd == 1 then env.c.M else if kd == 2 then env.c.Me2 else 0
  set skipCond := skipKd ||
    (singleMode && be == 1 && bp == 1) ||
    (singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
    (env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0))
  by_cases hskip : skipCond = true
  · simp only [hskip, ↓reduceIte] at hpos; omega
  · have hskipF : skipCond = false := Bool.eq_false_iff.mpr hskip
    simp only [hskipF, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    cases hbo : env.bndSlotOpt ⟨bsBase[t]'ht, kd, be - (bp : Int), be - (bn : Int)⟩ with
    | none => rw [hbo] at hpos; dsimp only at hpos; omega
    | some iv =>
      rcases iv with ⟨idx, cv⟩
      dsimp only
      obtain ⟨hslot, _, hval⟩ := SliceEnv.bndSlotOpt_spec hbo
      have hspecEq :
          pat.specs.getD t (0, 0, 0) = (kd, be - (bp : Int), be - (bn : Int)) := by
        dsimp only [pat, cutPatFromKinds, buildCutSpecs]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hlenR : (cutKinds.toArray.map K4CutKind.toNat).size = bsBase.size := by simp [hckLen]
        have hgetK : ∀ j < bsBase.size,
            (cutKinds.toArray.map K4CutKind.toNat).getD j 0 = (cutKinds.getD j .ord).toNat := by
          intro j hj
          have hjL : j < cutKinds.length := by omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_map,
            Array.getElem?_eq_getElem (by simp [hjL]), Option.map_some, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
          rfl
        have hgetBit : ∀ j < bsBase.size,
            ((cutKinds.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD j 0 =
              if cutBits.getD j false then 1 else 0 := by
          intro j hj
          have hjL : j < cutKinds.length := by omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_map,
            Array.getElem?_eq_getElem (by simp [hjL]), Option.map_some, Option.map_some,
            Option.getD_some, hbitEq j hj, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hjL, Option.getD_some]
          cases hkj : cutKinds[j]'hjL <;> simp [hkj, K4CutKind.toNat]
        have htLen : t < (cutKinds.toArray.map K4CutKind.toNat).size := by rw [hlenR]; exact ht
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, htLen, ↓reduceDIte, Option.getD_some]
        have hbeNat : ((cutKinds.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD t 0 =
            if 0 < kd then 1 else 0 := by
          rw [hgetBit t ht, hbitEq t ht]
          exact k4CutKind_bit_eq (cutKinds.getD t .ord)
        have hbeEq : ((((cutKinds.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD t 0 : Nat) : Int) = be := by
          rw [hbeNat]; dsimp only [be]; split_ifs <;> rfl
        have hbpEq : (if (t == 0) = true then if pL.1 = true then 1 else 0
            else ((cutKinds.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD (t - 1) 0) = bp := by
          dsimp only [bp]
          by_cases ht0 : t = 0
          · subst ht0; rfl
          · have ht0F : (t == 0) = false := by simp [ht0]
            simp only [ht0F, Bool.false_eq_true, ↓reduceIte]
            exact hgetBit (t - 1) (by omega)
        have hbnEq : (if (t + 1 == (cutKinds.toArray.map K4CutKind.toNat).size) = true then if pR.2 = true then 1 else 0
            else ((cutKinds.toArray.map K4CutKind.toNat).map fun k => if 0 < k then 1 else 0).getD (t + 1) 0) = bn := by
          dsimp only [bn]
          rw [hlenR]
          by_cases hlast : t + 1 < bsBase.size
          · have hne : (t + 1 == bsBase.size) = false := by simp [show t + 1 ≠ bsBase.size by omega]
            simp only [hne, hlast, Bool.false_eq_true, ↓reduceIte]
            exact hgetBit (t + 1) hlast
          · have heq : t + 1 = bsBase.size := by omega
            simp only [heq, beq_self_eq_true, Nat.lt_irrefl, ↓reduceIte]
        rw [hgetK t ht, hbeEq, hbpEq, hbnEq]
      have hbIdxEq : bIdxs.getD t 0 = idx := by
        dsimp only [bIdxs, bSpecs, applyFanCutPat]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
          List.getElem?_range ht, Option.map_some, Option.map_some, Option.getD_some]
        change env.bndSlotOf
          { bs := { bsBase.getD t default with
              ek := newOOEk (bsBase.getD t default).ek
                (pat.specs.getD t (0, 0, 0)).1 0
                (pat.specs.getD t (0, 0, 0)).2.1
                (pat.specs.getD t (0, 0, 0)).2.2 }
            ck := (pat.specs.getD t (0, 0, 0)).1
            ci := (pat.specs.getD t (0, 0, 0)).2.1
            cj := (pat.specs.getD t (0, 0, 0)).2.2 } = idx
        rw [hspecEq]
        have hbs : bsBase.getD t default = bsBase[t]'ht := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
        rw [hbs]
        simpa [newOOEk] using hslot
      have hmPenEq : mPen = (cutKinds.getD t .ord).mPen (baseCertOfEnv env #[]) :=
        k4CutKind_mPen_eq (baseCertOfEnv env #[]) (cutKinds.getD t .ord)
      rw [hbIdxEq, hval, hmPenEq]

/-- **10-Clause Scoped K4 Automaton Completeness Predicate** (`K4OnlineTransitionComplete`),
mirroring every clause of `K4AutomatonSpec.K4TransitionComplete` on the finite legal
transition domain generated by `VoronoiK4` (`condB`, `condC`, `intCore`, `A1`,
`A2_xb0`, `A2_xb1`, `A2_psi`, `A3`, `A3_ear`, and unfactored/factored `A3_ear2`). -/
structure K4OnlineTransitionComplete (cert : K4SliceCert) (S : K4AutomatonSchema)
    (env : SliceEnv) (entries : List Fc6PortEntry) : Prop where
  /-- Clause 1: Generic `condB` completeness (`useIntCore = false`, `1 < d`, non-pruned). -/
  condB_complete :
    cert.useIntCore = false → 1 < cert.d → (cert.a = 0 ∨ 0 < cert.fHi) →
    env.isD1Prune = false →
    ∀ t0 t1 t2 : Nat, t0 ≤ t1 → t1 ≤ t2 → t2 < cert.Z.size →
      ⟨t0, t1, t2, S.dddSlot t0 t1 t2⟩ ∈ cert.condB.toList
  /-- Clause 2: Generic `condC` completeness (`useIntCore = false`). -/
  condC_complete :
    cert.useIntCore = false →
    ∀ it ∈ condCItems env,
      ∃ ti < cert.pTau.size, env.tauAll.getD ti default = it.1 ∧
        ⟨ti, it.2.1, it.2.2.1, it.2.2.2⟩ ∈ cert.condC.toList
  /-- Clause 3: Integer deep-core completeness (`useIntCore = true`). -/
  intCore_complete :
    cert.useIntCore = true →
    ∀ r ∈ intCoreItems env,
      ∃ row ∈ cert.intCoreRows.toList,
        row.tuple = r.toIntCoreTuple ∧
        row.fVal = r.fv ∧
        row.dddFaces.toList = r.dddFs.toList.map env.faceSlotOf ∧
        row.deepSpecs.size = cert.d ∧
        (∀ i < cert.d, ∃ ti < cert.pTau.size,
          env.tauAll.getD ti default = r.taus.getD i default ∧
          row.deepSpecs.getD i ⟨0, 0, 0⟩ = ⟨ti, r.tVec.getD i 0, r.bVec.getD i 0⟩) ∧
        (cert.mTau = true → ∀ ai < cert.mAlphaList.size,
          mAlphaAdmissible env.p.degCap ai r = true → ai ∈ row.admAlphas.toList)
  /-- Clause 4: `A1` (Layer 0 → Layer 1) outer-fan transition completeness. -/
  a1_complete :
    ∀ pb s gbP gbN pat tau,
      (pb, s, gbP, gbN, pat, tau) ∈ a1Items env →
      ∀ (cutKinds : List K4CutKind) (pL pR : K4CutPair),
        cutPatFromKinds s.isLp s.gL cutKinds pL pR = pat →
        ∃ ti < cert.pTau.size, env.tauAll.getD ti default = tau ∧
          let sig := s.toShellSig
          let nc1 := (cutKinds.filter (· == .ear1)).length
          let nc2 := (cutKinds.filter (· == .quad2)).length
          let ai : Option Nat :=
            if cert.mTau && nc1 == 1 then some (S.mAlphaIdxOf ti (sig.xb == 0)) else none
          let (fIdxs, bIdxs, pIdxs) := S.a1Slots sig gbP gbN cutKinds pL pR
          { src := S.stateId ⟨.l0, pb, sig, ti, gbP, pL⟩
            dst := S.stateId ⟨.l1, pb, sig, ti, gbN, pR⟩
            kind := .a1
            faceIdxs := fIdxs.toArray
            bndIdxs := bIdxs.toArray
            padIdxs := pIdxs.toArray
            piAngleNum := -2 * S.pShellNum sig
            extraConst := a1ExtraConst cert sig.fanBlocks sig.leafCount nc1 nc2 ai
            cXb0 := false
            pbIn := false } ∈ cert.edges.toList
  /-- Clause 5: `A2 (xb = 0)` (Layer 1 → Layer 2) transition completeness. -/
  a2_xb0_complete :
    ∀ pb s gbN tau pi,
      (pb, s, gbN, tau, pi) ∈ a2Xb0Items env →
      ∃ ti < cert.pTau.size, env.tauAll.getD ti default = tau ∧
        let sig := s.toShellSig
        let pR := pairToCutPair (env.c.pairs.getD pi (0, 0))
        sig.xb = 0 ∧
        { src := S.stateId ⟨.l1, pb, sig, ti, gbN, pR⟩
          dst := S.stateId ⟨.l2, cert.useN3, sig, ti, gbN, pR⟩
          kind := .a2Xb0
          faceIdxs := #[]
          bndIdxs := #[]
          padIdxs := #[]
          piAngleNum := 0
          extraConst := 0
          cXb0 := true
          pbIn := pb } ∈ cert.edges.toList
  /-- Clause 6: `A2 (xb = 1)` (Layer 1 → Layer 2) single-`DDS` transition completeness. -/
  a2_xb1_complete :
    ∀ pb s gbN tL tR pi,
      (pb, s, gbN, tL, tR, pi) ∈ a2Xb1Items env →
      ∃ tiL < cert.Y.size, ∃ tiR < cert.Y.size,
        env.tauAll.getD tiL default = tL ∧ env.tauAll.getD tiR default = tR ∧
        let sig := s.toShellSig
        let pR := pairToCutPair (env.c.pairs.getD pi (0, 0))
        sig.xb = 1 ∧
        { src := S.stateId ⟨.l1, pb, sig, tiL, gbN, pR⟩
          dst := S.stateId ⟨.l2, false, sig, tiR, gbN, pR⟩
          kind := .a2Xb1
          faceIdxs := #[S.ddsSlot sig 0 tiL tiR]
          bndIdxs := #[]
          padIdxs := #[]
          piAngleNum := 0
          extraConst := a2Xb1ExtraConst cert tiL tiR
          cXb0 := false
          pbIn := false } ∈ cert.edges.toList
  /-- Clause 7: `A2_psi (xb = 2)` (Layer 1 → Layer 2) multi-`DDS` transition & `Psi`-block completeness. -/
  a2_psi_complete :
    ∀ pb s gbN u v pi,
      (pb, s, gbN, u, v, pi) ∈ a2PsiItems env →
      let sig := s.toShellSig
      let blkIdx := S.psiBlkOf sig
      let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
      let pR := pairToCutPair (env.c.pairs.getD pi (0, 0))
      sig.xb = 2 ∧ blkIdx < cert.psiBlocks.size ∧
      (∃ tiU < cert.Y.size, ∃ tiV < cert.Y.size,
        env.tauAll.getD tiU default = env.tauBnd.getD u default ∧
        env.tauAll.getD tiV default = env.tauBnd.getD v default ∧
        (blk.halfNeg < matGet blk.matD u v blk.halfNeg →
          { src := S.stateId ⟨.l1, pb, sig, tiU, gbN, pR⟩
            dst := S.stateId ⟨.l2, false, sig, tiV, gbN, pR⟩
            kind := .a2Psi blkIdx u v
            faceIdxs := #[]
            bndIdxs := #[]
            padIdxs := #[]
            piAngleNum := 0
            extraConst := 0
            cXb0 := false
            pbIn := false } ∈ cert.edges.toList)) ∧
      (∀ ta < env.c.nT, ∀ tb < env.c.nT,
        ∃ tiA < cert.Y.size, ∃ tiB < cert.Y.size,
          env.tauAll.getD tiA default = env.tauBnd.getD ta default ∧
          env.tauAll.getD tiB default = env.tauBnd.getD tb default ∧
          (ta, tb, cert.faceBounds.getD (S.ddsSlot sig 1 tiA tiB) 0 -
            cert.Cs - cert.Y.getD tiA 0 - cert.Y.getD tiB 0) ∈ blk.firstEdges.toList ∧
          (ta, tb, cert.faceBounds.getD (S.ddsSlot sig 2 tiA tiB) 0 -
            cert.Cs - cert.Y.getD tiA 0 - cert.Y.getD tiB 0) ∈ blk.midEdges.toList ∧
          (ta, tb, cert.faceBounds.getD (S.ddsSlot sig 3 tiA tiB) 0 -
            cert.Cs - cert.Y.getD tiA 0 - cert.Y.getD tiB 0) ∈ blk.lastEdges.toList)
  /-- Clause 8: `A3` (Layer 2 → Layer 0) direct-`SSO` corridor transition completeness. -/
  a3_complete :
    ∀ pb s1 s2 tau pi,
      (pb, s1, s2, tau, pi) ∈ a3Items env →
      ∃ ti < cert.X.size, env.tauAll.getD ti default = tau ∧
        let sig1 := s1.toShellSig
        let sig2 := s2.toShellSig
        let pR := pairToCutPair (env.c.pairs.getD pi (0, 0))
        let (fDss, fSso) := S.a3Slots sig1 sig2 ti
        { src := S.stateId ⟨.l2, pb, sig1, ti, sig2.gbL cert.a, pR⟩
          dst := S.stateId ⟨.l0, pb, sig2, ti, sig1.gbR cert.a, pR⟩
          kind := .a3
          faceIdxs := #[fDss, fSso]
          bndIdxs := #[]
          padIdxs := #[]
          piAngleNum := 0
          extraConst := a3ExtraConst cert ti
          cXb0 := false
          pbIn := false } ∈ cert.edges.toList
  /-- Clause 9: `A3_ear` (Layer 2 → Layer 0) single-pocket corridor transition completeness. -/
  a3_ear_complete :
    cert.allowS1 = true →
    ∀ pb s1 s2 tip pat tau,
      (pb, s1, s2, tip, pat, tau) ∈ a3EarItems env →
      ∀ (cutKinds : List K4CutKind) (pL pR : K4CutPair),
        cutPatFromKinds tip.isLp tip.gL cutKinds pL pR = pat →
        ∃ ti < cert.X.size, env.tauAll.getD ti default = tau ∧
          let sig1 := s1.toShellSig
          let sig2 := s2.toShellSig
          let tipSig := tip.toShellSig
          let nc1 := (cutKinds.filter (· == .ear1)).length
          let nc2 := (cutKinds.filter (· == .quad2)).length
          let ai : Option Nat :=
            if cert.mTau && nc1 == 1 then some (S.mAlphaIdxOf ti false) else none
          let (fIdxs, bIdxs, pIdxs) := S.a3EarSlots sig1 sig2 ti tipSig cutKinds pL pR
          { src := S.stateId ⟨.l2, pb, sig1, ti, tipSig.gbL cert.a, pL⟩
            dst := S.stateId ⟨.l0, pb, sig2, ti, tipSig.gbR cert.a, pR⟩
            kind := .a3Ear
            faceIdxs := fIdxs.toArray
            bndIdxs := bIdxs.toArray
            padIdxs := pIdxs.toArray
            piAngleNum := -2 * S.pTipNum tipSig
            extraConst := a3EarExtraConst cert ti tipSig.fanBlocks tipSig.leafCount nc1 nc2 ai
            cXb0 := false
            pbIn := false } ∈ cert.edges.toList
  /-- Clause 10a: `A3_ear2` unfactored double-pocket transition completeness. -/
  a3_ear2_unfac_complete :
    cert.maxC2 = true → env.p.factoredC6 ≠ 1 →
    ∀ pb s1 s2 orient gT gM pat tau,
      (pb, s1, s2, orient, gT, gM, pat, tau) ∈ a3Ear2UnfacItems env →
      ∀ (cutKinds : List K4CutKind) (pL pR : K4CutPair),
        cutPatFromKinds false 0 cutKinds pL pR = pat →
        ∃ ti < cert.X.size, env.tauAll.getD ti default = tau ∧
          let sig1 := s1.toShellSig
          let sig2 := s2.toShellSig
          let nc1 := (cutKinds.filter (· == .ear1)).length
          let nc2 := (cutKinds.filter (· == .quad2)).length
          let (fIdxs, bIdxs) := S.a3Ear2Slots sig1 sig2 ti orient gT gM cutKinds pL pR
          S.fc6IdxOf sig1 sig2 orient gT gM pL pR = none ∧
          { src := S.stateId ⟨.l2, pb, sig1, ti, orient.ga1 gT gM, pL⟩
            dst := S.stateId ⟨.l0, pb, sig2, ti, orient.gb2 gT gM, pR⟩
            kind := .a3Ear2 none
            faceIdxs := fIdxs.toArray
            bndIdxs := bIdxs.toArray
            padIdxs := #[]
            piAngleNum := -2 * S.pEar2Num orient gT gM
            extraConst := a3Ear2UnfactoredExtraConst cert ti gT gM nc1 nc2
            cXb0 := false
            pbIn := false } ∈ cert.edges.toList
  /-- Clause 10b: `A3_ear2` factored-`C6` double-pocket & Bellman-layer path completeness. -/
  a3_ear2_fac_complete :
    cert.maxC2 = true → env.p.factoredC6 = 1 →
    ∀ pb idx tau,
      (pb, idx, tau) ∈ a3Ear2FacItems env entries →
      ∀ (hidx : idx < entries.length),
        let ent := entries[idx]'hidx
        let sig1 := ent.s1.toShellSig
        let sig2 := ent.s2.toShellSig
        let pL := pairToCutPair (env.c.pairs.getD ent.pLi (0, 0))
        let pR := pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))
        ∃ ti < cert.X.size, env.tauAll.getD ti default = tau ∧
          idx < cert.fc6Certs.size ∧
          let fc := cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩
          let fIdxs := (S.a3Ear2Slots sig1 sig2 ti ent.orient ent.gT ent.gM [] pL pR).1
          { src := S.stateId ⟨.l2, pb, sig1, ti, ent.orient.ga1 ent.gT ent.gM, pL⟩
            dst := S.stateId ⟨.l0, pb, sig2, ti, ent.orient.gb2 ent.gT ent.gM, pR⟩
            kind := .a3Ear2 (some idx)
            faceIdxs := fIdxs.toArray
            bndIdxs := #[]
            padIdxs := #[]
            piAngleNum := -2 * S.pEar2Num ent.orient ent.gT ent.gM
            extraConst := a3Ear2FactoredExtraConst cert ti ent.gT ent.gM
            cXb0 := false
            pbIn := false } ∈ cert.edges.toList ∧
          ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty) ∧
          fc.stepLayers.size = ent.gT + ent.gM - 1 ∧
          ∀ (cutKinds : List K4CutKind) (cutBits : List Bool),
            cutKinds.length = ent.gT + ent.gM →
            cutBits.length = ent.gT + ent.gM →
            (∀ t < ent.gT + ent.gM, cutBits.getD t false = (cutKinds.getD t .ord != .ord)) →
            (cutKinds.filter (· == .ear1)).length ≤ cert.e1 →
            (cutKinds.filter (· == .quad2)).length ≤ cert.e2 →
            pL.2 = cutBits.getD 0 false →
            pR.1 = cutBits.getD (ent.gT + ent.gM - 1) false →
            (cert.e1 + cert.e2 = 1 →
              (pL.1 = true → pL.2 = false ∧ (cutKinds.filter (· == .ear1)).length + (cutKinds.filter (· == .quad2)).length = 0) ∧
              (pR.2 = true → pR.1 = false ∧ pL.1 = false ∧ (cutKinds.filter (· == .ear1)).length + (cutKinds.filter (· == .quad2)).length = 0) ∧
              (∀ t < ent.gT + ent.gM - 1, ¬(cutBits.getD t false = true ∧ cutBits.getD (t + 1) false = true))) →
            (∀ t < ent.gT + ent.gM,
              let bp := if t == 0 then (if pL.1 then 1 else 0) else (if cutBits.getD (t - 1) false then 1 else 0)
              let bn := if t + 1 < ent.gT + ent.gM then (if cutBits.getD (t + 1) false then 1 else 0) else (if pR.2 then 1 else 0)
              fc.halfNeg < fc6GetW ent.edgeW t (cutKinds.getD t .ord).toNat bp bn (fc.halfNeg * 2)) →
            let bIdxs := (S.a3Ear2Slots sig1 sig2 ti ent.orient ent.gT ent.gM cutKinds pL pR).2
            let c1At (t : Nat) : Nat := ((cutKinds.take (t + 1)).filter (· == .ear1)).length
            let c2At (t : Nat) : Nat := ((cutKinds.take (t + 1)).filter (· == .quad2)).length
            let bitAt (t : Nat) : Bool := if t < cutBits.length then cutBits.getD t false else pR.2
            let stateAt (t : Nat) : Nat :=
              fc6StateIdx cert.e1 cert.e2 (bitAt t) (bitAt (t + 1)) (c1At t) (c2At t)
            let weightAt (t : Nat) : Int :=
              cert.bndBounds.getD (bIdxs.getD t 0) 0 - (cutKinds.getD t .ord).mPen cert
            (stateAt 0, weightAt 0) ∈ fc.initWeights.toList ∧
            fc.halfNeg < weightAt 0 ∧
            ∀ t < ent.gT + ent.gM - 1,
              (stateAt t, stateAt (t + 1), weightAt (t + 1)) ∈ (fc.stepLayers.getD t #[]).toList ∧
              fc.halfNeg < weightAt (t + 1)

/-- **10-Clause Completeness Proof for the Online Streaming Verifier**:
whenever `checkK4OnlineSliceEnv env = true`, `materializeK4SliceCert env pi1 entries`
and `onlineAutomatonSchema env entries` satisfy all 10 clauses of
`K4OnlineTransitionComplete`. -/
theorem checkK4OnlineSliceEnv_complete {eval : K2EvaluatorSpec} {env : SliceEnv}
    (hwf : SliceEnvWF eval env) {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hok : checkK4OnlineSliceEnv env = true)
    (hpi1 : streamRelaxA1 env.nL env.c.halfNeg env.pi0 (a1Items env) (a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (hentSpec : if env.c.maxC2 && env.p.factoredC6 == 1 then buildFc6Entries env = some entries
      else entries = []) :
    K4OnlineTransitionComplete (materializeK4SliceCert env pi1 entries)
      (onlineAutomatonSchema env entries) env entries := by
  unfold checkK4OnlineSliceEnv at hok
  set coreOk := if env.c.useIc then checkOnlineIntCore env else checkOnlineCondB env && checkOnlineCondC env
  by_cases hcore : (!coreOk) = true
  · simp only [hcore, ↓reduceIte] at hok; cases hok
  · simp only [hcore, Bool.false_eq_true, ↓reduceIte] at hok
    have hcoreT : coreOk = true := by cases hc : coreOk <;> simp [hc] at hcore ⊢
    rw [hpi1] at hok; dsimp only at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨ha2_0, ha2_1⟩, ha2_p⟩, ha3⟩, ha3e⟩, ha3e2⟩
    have hA1S := streamRelaxA1_spec (a1EdgeOf env) (a1Items env)
      (Array.replicate env.nL env.c.negInf) pi1 (by simp) hpi1
    set cert := materializeK4SliceCert env pi1 entries
    set S := onlineAutomatonSchema env entries
    have hPairsIdx : ∀ pi < env.c.nP,
        pairIdxOf env.c.pairs (cutPairToPair (pairToCutPair (env.c.pairs.getD pi (0, 0)))) = pi := by
      intro pi hpi
      rw [hwf.pairs_eq]
      rw [hwf.nP_eq, hwf.pairs_eq] at hpi
      exact (pairIdxOf_getD_pairs env.c.e1 env.c.e2 env.c.a).2 pi hpi
    have hhdr := hwf.hdr_ok
    unfold checkHeaderGuards at hhdr
    simp only [Bool.and_eq_true, and_assoc] at hhdr
    rcases hhdr with
      ⟨_, _, haLe1B, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have haLe1 : env.c.a ≤ 1 := of_decide_eq_true haLe1B
    have hEdgeMem : ∀ (e : K4TransEdge) (w : Int),
        ((e, w) ∈ (a1Items env).filterMap (a1EdgeOf env) ∨
         (e, w) ∈ (a2Xb0Items env).filterMap (a2Xb0EdgeOf env) ∨
         (e, w) ∈ (a2Xb1Items env).filterMap (a2Xb1EdgeOf env) ∨
         (e, w) ∈ materializeOptSkip (a2PsiItems env) (a2PsiEdgeOf env) ∨
         (e, w) ∈ (a3Items env).filterMap (a3EdgeOf env) ∨
         (env.c.allowS1 = true ∧ (e, w) ∈ (a3EarItems env).filterMap (a3EarEdgeOf env)) ∨
         (env.c.maxC2 = true ∧ env.p.factoredC6 ≠ 1 ∧ (e, w) ∈ (a3Ear2UnfacItems env).filterMap (a3Ear2UnfacEdgeOf env)) ∨
         (env.c.maxC2 = true ∧ env.p.factoredC6 = 1 ∧ (e, w) ∈ (a3Ear2FacItems env entries).filterMap (a3Ear2FacEdgeOf env entries))) →
        e ∈ cert.edges.toList := by
      intro e w hdisj
      change e ∈ (((a1Items env).filterMap (a1EdgeOf env) ++
        ((a2Xb0Items env).filterMap (a2Xb0EdgeOf env) ++
         (a2Xb1Items env).filterMap (a2Xb1EdgeOf env) ++
         materializeOptSkip (a2PsiItems env) (a2PsiEdgeOf env)) ++
        (a3Items env).filterMap (a3EdgeOf env) ++
        (if env.c.allowS1 then (a3EarItems env).filterMap (a3EarEdgeOf env) else []) ++
        (if !env.c.maxC2 then []
         else if env.p.factoredC6 == 1 then (a3Ear2FacItems env entries).filterMap (a3Ear2FacEdgeOf env entries)
         else (a3Ear2UnfacItems env).filterMap (a3Ear2UnfacEdgeOf env))).map Prod.fst)
      refine List.mem_map.mpr ⟨(e, w), ?_, rfl⟩
      simp only [List.mem_append, or_assoc]
      rcases hdisj with h1 | h2 | h3 | h4 | h5 | ⟨hs1, h6⟩ | ⟨hc2, hnf, h7⟩ | ⟨hc2, hfc, h8⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [hs1, h6]))))))
      · have hc2F : (!env.c.maxC2) = false := by simp [hc2]
        have hfcF : (env.p.factoredC6 == 1) = false := by simp [hnf]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [hc2F, hfcF, h7]))))))
      · have hc2F : (!env.c.maxC2) = false := by simp [hc2]
        have hfcT : (env.p.factoredC6 == 1) = true := by simp [hfc]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [hc2F, hfcT, h8]))))))
    refine
      { condB_complete := ?_
        condC_complete := ?_
        intCore_complete := ?_
        a1_complete := ?_
        a2_xb0_complete := ?_
        a2_xb1_complete := ?_
        a2_psi_complete := ?_
        a3_complete := ?_
        a3_ear_complete := ?_
        a3_ear2_unfac_complete := ?_
        a3_ear2_fac_complete := ?_ }
    · -- 1. condB_complete
      intro hicF hdGt haOrF hnp t0 t1 t2 h01 h12 h2Z
      have hicF' : env.c.useIc = false := hicF
      dsimp only [coreOk] at hcoreT
      simp only [hicF', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcoreT
      have h2Sz : t2 < env.tauAll.size := by rwa [← hwf.z_sz]
      have hmem : (t0, t1, t2) ∈ condBItems env := by
        unfold condBItems
        have hcond : ((!env.c.useIc) && decide (1 < env.c.d) &&
            (env.c.a == 0 || decide (1 ≤ env.c.fHi)) && !env.isD1Prune) = true := by
          simp only [hicF', hnp, Bool.not_false, Bool.true_and, Bool.and_true,
            Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
          exact ⟨hdGt, by
            rcases haOrF with ha0 | hfP
            · exact Or.inl ha0
            · change 0 < env.c.fHi at hfP; exact Or.inr (by omega)⟩
        simp only [hcond, ↓reduceIte]
        apply List.mem_flatMap.mpr
        refine ⟨t0, List.mem_range.mpr (by omega), ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨t1 - t0, List.mem_range.mpr (by omega), ?_⟩
        apply List.mem_map.mpr
        refine ⟨t2 - t1, List.mem_range.mpr (by omega), ?_⟩
        ext <;> dsimp only <;> omega
      obtain ⟨row, hrowEq, hrowMem, _⟩ := streamAllOpt_complete hcoreT.1 hmem
      unfold condBRowOf at hrowEq
      simp only [Option.bind_eq_bind] at hrowEq
      cases hfs : env.faceSlotOpt (mkDDDFace env.c.a (env.tauAll.getD t0 default)
          (env.tauAll.getD t1 default) (env.tauAll.getD t2 default)) with
      | none => rw [hfs] at hrowEq; cases hrowEq
      | some iv =>
        rcases iv with ⟨fIdx, fv⟩
        rw [hfs] at hrowEq; simp only [Option.bind, Option.some.injEq] at hrowEq
        subst hrowEq
        have hslot := (SliceEnv.faceSlotOpt_spec hfs).1
        have hcbList : cert.condB.toList = (condBItems env).filterMap (condBRowOf env) := by
          change (if env.c.useIc then #[] else ((condBItems env).filterMap (condBRowOf env)).toArray).toList = _
          rw [hicF']; rfl
        rw [hcbList]
        simpa only [S, onlineAutomatonSchema, hslot] using hrowMem
    · -- 2. condC_complete
      intro hicF it hit
      have hicF' : env.c.useIc = false := hicF
      dsimp only [coreOk] at hcoreT
      simp only [hicF', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcoreT
      obtain ⟨row, hrowEq, hrowMem, _⟩ := streamAllOpt_complete hcoreT.2 hit
      unfold condCRowOf at hrowEq
      simp only [Option.bind_eq_bind] at hrowEq
      cases hti : env.getTauAllI it.1 with
      | none => rw [hti] at hrowEq; cases hrowEq
      | some ti =>
        rw [hti] at hrowEq; simp only [Option.bind] at hrowEq
        cases hpm : env.dm.pMap.getOpt it.1 with
        | none => rw [hpm] at hrowEq; cases hrowEq
        | some pv =>
          rw [hpm] at hrowEq; dsimp only [Option.bind] at hrowEq; cases hrowEq
          obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
          have hccList : cert.condC.toList = (condCItems env).filterMap (condCRowOf env) := by
            change (if env.c.useIc then #[] else ((condCItems env).filterMap (condCRowOf env)).toArray).toList = _
            rw [hicF']; rfl
          refine ⟨ti, by rw [show cert.pTau.size = env.tauAll.size from hwf.pTau_sz]; exact htiLt,
            htiEq, by rw [hccList]; exact hrowMem⟩
    · -- 3. intCore_complete
      intro hicT r hr
      have hicT' : env.c.useIc = true := hicT
      dsimp only [coreOk] at hcoreT
      simp only [hicT', ↓reduceIte] at hcoreT
      obtain ⟨row, hrowEq, hrowMem, _⟩ := streamAllOpt_complete hcoreT hr
      have hcrList : cert.intCoreRows.toList = (intCoreItems env).filterMap (intCoreRowOf env) := by
        change (if env.c.useIc then ((intCoreItems env).filterMap (intCoreRowOf env)).toArray else #[]).toList = _
        rw [hicT']; rfl
      unfold intCoreRowOf at hrowEq
      simp only [Option.bind_eq_bind] at hrowEq
      cases hddd : r.dddFs.mapM (fun fk => (env.faceSlotOpt fk).bind fun x => some x.1) with
      | none => rw [hddd] at hrowEq; cases hrowEq
      | some dddIdxs =>
        cases hds : (List.range env.c.d).toArray.mapM (fun i =>
            (env.getTauAllI (r.taus.getD i default)).bind fun ti =>
              (env.dm.pMap.getOpt (r.taus.getD i default)).bind fun _ =>
                some (⟨ti, r.tVec.getD i 0, r.bVec.getD i 0⟩ : K4DeepSpec)) with
        | none => rw [hddd, hds] at hrowEq; cases hrowEq
        | some deepSpecs =>
          rw [hddd, hds] at hrowEq; simp only [Option.bind] at hrowEq; cases hrowEq
          have hdddS := array_mapM_some hddd
          have hdddMap : dddIdxs.toList = r.dddFs.toList.map env.faceSlotOf := by
            refine List.ext_getElem (by simp [hdddS.1]) fun i hi1 hi2 => ?_
            have hiSz : i < r.dddFs.size := by simpa using hi2
            have h1 := hdddS.2 i hiSz
            have hfGet : r.dddFs.getD i default = r.dddFs[i]'hiSz := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiSz, Option.getD_some]
            have hdGet : dddIdxs.getD i default = dddIdxs[i]'(by simpa using hi1) := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi1), Option.getD_some]
            rw [hfGet, hdGet] at h1
            cases hfo : env.faceSlotOpt (r.dddFs[i]'hiSz) with
            | none => rw [hfo] at h1; cases h1
            | some iv =>
              rcases iv with ⟨idx, fv⟩
              rw [hfo] at h1; simp only [Option.bind, Option.some.injEq] at h1
              have hslot := (SliceEnv.faceSlotOpt_spec hfo).1
              simp only [List.getElem_map, Array.getElem_toList, hslot, h1]
          let _ : Inhabited K4DeepSpec := ⟨⟨0, 0, 0⟩⟩
          have hdsS := array_mapM_some hds
          have hdsSz : deepSpecs.size = env.c.d := by simpa using hdsS.1
          refine ⟨_, by rw [hcrList]; exact hrowMem, rfl, rfl, hdddMap, hdsSz, ?_, ?_⟩
          · intro i hi
            have hi' : i < env.c.d := hi
            have h1 := hdsS.2 i (by simpa using hi')
            have hiR : (List.range env.c.d).toArray.getD i default = i := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi'),
                Option.getD_some]
              simp
            rw [hiR] at h1
            cases hti : env.getTauAllI (r.taus.getD i default) with
            | none => rw [hti] at h1; cases h1
            | some ti =>
              rw [hti] at h1; simp only [Option.bind] at h1
              cases hpm : env.dm.pMap.getOpt (r.taus.getD i default) with
              | none => rw [hpm] at h1; cases h1
              | some pv =>
                rw [hpm] at h1; simp only [Option.some.injEq] at h1
                obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
                exact ⟨ti, by rw [show cert.pTau.size = env.tauAll.size from hwf.pTau_sz]; exact htiLt,
                  htiEq, h1.symm⟩
          · intro hmTau ai hai hadm
            have hmTau' : env.c.mTau = true := hmTau
            simp only [hmTau', ↓reduceIte, List.mem_filter]
            exact ⟨List.mem_range.mpr hai, hadm⟩
    · -- 4. a1_complete
      intro pb s gbP gbN pat tau hmem cutKinds pL pR hpat
      obtain ⟨⟨e, w⟩, heEq, heMem⟩ := hA1S.2.2.2 (pb, s, gbP, gbN, pat, tau) hmem
      have hsInSigs : s ∈ env.sigs.toList := by
        unfold a1Items at hmem
        obtain ⟨s', hs', h2⟩ := List.mem_flatMap.mp hmem
        by_cases hskip : ((env.isD1Prune && s'.xb != 0) ||
            (env.p.reg == 0 && (if env.p.a == 1 then decide (s'.xb < 1) else decide (s'.g < 1)))) = true
        · simp only [hskip, ↓reduceIte] at h2; cases h2
        · simp only [hskip] at h2
          obtain ⟨gbP', _, h3⟩ := List.mem_flatMap.mp h2
          by_cases hg1 : (env.c.a == 1 && s'.isLp && gbP' == 3) = true
          · simp only [hg1, ↓reduceIte] at h3; cases h3
          · simp only [hg1] at h3
            obtain ⟨gbN', _, h4⟩ := List.mem_flatMap.mp h3
            by_cases hg2 : (env.c.a == 1 && s'.isLp && gbN' == 3) = true
            · simp only [hg2, ↓reduceIte] at h4; cases h4
            · simp only [hg2] at h4
              obtain ⟨_, _, h5⟩ := List.mem_flatMap.mp h4
              obtain ⟨_, _, h6⟩ := List.mem_flatMap.mp h5
              obtain ⟨_, _, h7⟩ := List.mem_map.mp h6
              cases h7; exact hs'
      have hfanCnt : (a1FanOf env s gbP gbN).2.2.2.1 = s.toShellSig.fanBlocks ∧
          (a1FanOf env s gbP gbN).2.2.2.2 = s.toShellSig.leafCount := by
        unfold a1FanOf
        by_cases ha1 : env.c.a = 1
        · simp only [ha1, beq_self_eq_true, ↓reduceIte]
          unfold sooFanLp
          cases hlp : s.isLp
          · by_cases hg0 : (s.g == 0) = true <;>
              simp [DPState.toShellSig_fanBlocks, DPState.toShellSig_leafCount, hlp, hg0]
          · simp [DPState.toShellSig_fanBlocks, DPState.toShellSig_leafCount, hlp]
        · have ha0 : env.c.a = 0 := by omega
          have hpa0 : env.p.a = 0 := hwf.p_a_eq.trans ha0
          have hslp : s.isLp = false :=
            buildSigmas_isLp_false hpa0 s (by rwa [← hwf.sigs_eq])
          simp [ha0, DPState.toShellSig_fanBlocks, DPState.toShellSig_leafCount, hslp]
      unfold a1EdgeOf at heEq
      simp only [Option.bind_eq_bind] at heEq
      cases hpsv : env.dm.pMap.getOpt (if env.c.a == 1 then s.sv else s.svStd) with
      | none => rw [hpsv] at heEq; cases heEq
      | some psv =>
        rw [hpsv] at heEq; simp only [Option.bind] at heEq
        set fan := a1FanOf env s gbP gbN
        set fb := applyFanCutPat env.p.ooCutSep 0 fan.1 fan.2.1 pat
        cases hrf : resolveFaceList env fb.1 with
        | none => rw [hrf] at heEq; cases heEq
        | some rf =>
          rcases rf with ⟨fIdxs, pIdxs, fTot⟩
          rw [hrf] at heEq; dsimp only at heEq
          cases hrb : resolveBndList env fb.2 with
          | none => rw [hrb] at heEq; cases heEq
          | some rb =>
            rcases rb with ⟨bIdxs, bTot⟩
            rw [hrb] at heEq; dsimp only at heEq
            cases hti : env.getTauAllI tau with
            | none => rw [hti] at heEq; cases heEq
            | some ti =>
              rw [hti] at heEq; dsimp only at heEq
              cases hq1 : env.getQB s tau gbP with
              | none => rw [hq1] at heEq; cases heEq
              | some q1b =>
                rw [hq1] at heEq; dsimp only at heEq
                cases hq2 : env.getQB s tau gbN with
                | none => rw [hq2] at heEq; cases heEq
                | some q2b =>
                  rw [hq2] at heEq; dsimp only [Option.bind] at heEq
                  cases heEq
                  obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
                  have hfSlots := resolveFaceList_slots env fb.1 fIdxs pIdxs fTot hrf
                  have hbSlots := resolveBndList_slots env fb.2 bIdxs bTot hrb
                  have hpL : pat.pL = cutPairToPair pL := by rw [← hpat]; rfl
                  have hpR : pat.pR = cutPairToPair pR := by rw [← hpat]; rfl
                  have hnc1 : pat.nc1 = (cutKinds.filter (· == .ear1)).length := by rw [← hpat]; rfl
                  have hnc2 : pat.nc2 = (cutKinds.filter (· == .quad2)).length := by rw [← hpat]; rfl
                  refine ⟨ti, by rw [show cert.pTau.size = env.tauAll.size from hwf.pTau_sz]; exact htiLt, htiEq, ?_⟩
                  have hslots : S.a1Slots s.toShellSig gbP gbN cutKinds pL pR = (fIdxs, bIdxs, pIdxs) := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, hpat]
                    dsimp only [fan, fb] at hfSlots hbSlots
                    rw [hfSlots, hbSlots]
                  have hsrc : S.stateId ⟨.l0, pb, s.toShellSig, ti, gbP, pL⟩ = env.stateIdx .l0 pb q1b (pairIdxOf env.c.pairs pat.pL) := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, htiEq, hq1, hpL]; rfl
                  have hdst : S.stateId ⟨.l1, pb, s.toShellSig, ti, gbN, pR⟩ = env.stateIdx .l1 pb q2b (pairIdxOf env.c.pairs pat.pR) := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, htiEq, hq2, hpR]; rfl
                  have hpShell : S.pShellNum s.toShellSig = psv := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, hpsv]; rfl
                  have hmAlpha : S.mAlphaIdxOf ti (s.toShellSig.xb == 0) = mAlphaIndex env.p tau (if s.xb == 0 then 1 else 0) := by
                    dsimp only [S, onlineAutomatonSchema, DPState.toShellSig]
                    rw [htiEq]
                  have hExtra : a1ExtraConst cert s.toShellSig.fanBlocks s.toShellSig.leafCount
                      (cutKinds.filter (· == .ear1)).length (cutKinds.filter (· == .quad2)).length
                      (if cert.mTau && (cutKinds.filter (· == .ear1)).length == 1 then
                        some (S.mAlphaIdxOf ti (s.toShellSig.xb == 0)) else none) =
                      a1ExtraConst (baseCertOfEnv env #[]) fan.2.2.2.1 fan.2.2.2.2 pat.nc1 pat.nc2
                        (if env.c.mTau && pat.nc1 == 1 then some (mAlphaIndex env.p tau (if s.xb == 0 then 1 else 0)) else none) := by
                    rw [hfanCnt.1, hfanCnt.2, hnc1, hnc2, hmAlpha]; rfl
                  change (match S.a1Slots s.toShellSig gbP gbN cutKinds pL pR with
                    | (fIdxs, bIdxs, pIdxs) =>
                      { src := S.stateId ⟨.l0, pb, s.toShellSig, ti, gbP, pL⟩
                        dst := S.stateId ⟨.l1, pb, s.toShellSig, ti, gbN, pR⟩
                        kind := .a1
                        faceIdxs := fIdxs.toArray
                        bndIdxs := bIdxs.toArray
                        padIdxs := pIdxs.toArray
                        piAngleNum := -2 * S.pShellNum s.toShellSig
                        extraConst := a1ExtraConst cert s.toShellSig.fanBlocks s.toShellSig.leafCount
                          (cutKinds.filter (· == .ear1)).length (cutKinds.filter (· == .quad2)).length
                          (if cert.mTau && (cutKinds.filter (· == .ear1)).length == 1 then
                            some (S.mAlphaIdxOf ti (s.toShellSig.xb == 0)) else none)
                        cXb0 := false
                        pbIn := false } ∈ cert.edges.toList)
                  rw [hslots]
                  dsimp only
                  rw [hsrc, hdst, hpShell, hExtra]
                  exact hEdgeMem _ _ (Or.inl heMem)
    · -- 5. a2_xb0_complete
      intro pb s gbN tau pi hmem
      obtain ⟨⟨e, w⟩, heEq, heMem, _⟩ := streamAllOpt_complete ha2_0 hmem
      have hxb0Pi : s.xb = 0 ∧ pi < env.c.nP := by
        unfold a2Xb0Items at hmem
        obtain ⟨s', _, h2⟩ := List.mem_flatMap.mp hmem
        by_cases hxb : (s'.xb != 0) = true
        · simp [hxb] at h2
        · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨gbN', _, h3⟩ := List.mem_flatMap.mp h2
          by_cases hg : (env.c.a == 1 && s'.isLp && gbN' == 3) = true
          · simp [hg] at h3
          · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h3
            obtain ⟨_, _, h4⟩ := List.mem_flatMap.mp h3
            obtain ⟨pi', hpi', h5⟩ := List.mem_flatMap.mp h4
            obtain ⟨_, _, h6⟩ := List.mem_map.mp h5
            cases h6
            exact ⟨by cases h0 : s.xb == 0
                      · exfalso; exact hxb (by simp [bne, h0])
                      · exact of_decide_eq_true h0, List.mem_range.mp hpi'⟩
      unfold a2Xb0EdgeOf at heEq
      simp only [Option.bind_eq_bind] at heEq
      cases hti : env.getTauAllI tau with
      | none => rw [hti] at heEq; cases heEq
      | some ti =>
        rw [hti] at heEq; simp only [Option.bind] at heEq
        cases hqb : env.getQB s tau gbN with
        | none => rw [hqb] at heEq; cases heEq
        | some qb =>
          rw [hqb] at heEq; dsimp only [Option.bind] at heEq; cases heEq
          obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
          refine ⟨ti, by rw [show cert.pTau.size = env.tauAll.size from hwf.pTau_sz]; exact htiLt,
            htiEq, hxb0Pi.1, ?_⟩
          have hsrc : S.stateId ⟨.l1, pb, s.toShellSig, ti, gbN, pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ =
              env.stateIdx .l1 pb qb pi := by
            dsimp only [S, onlineAutomatonSchema]
            rw [DPState.ofShellSig_toShellSig, htiEq, hqb, hPairsIdx pi hxb0Pi.2]; rfl
          have hdst : S.stateId ⟨.l2, cert.useN3, s.toShellSig, ti, gbN, pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ =
              env.stateIdx .l2 env.c.useN3 qb pi := by
            dsimp only [S, onlineAutomatonSchema]
            rw [DPState.ofShellSig_toShellSig, htiEq, hqb, hPairsIdx pi hxb0Pi.2]; rfl
          rw [hsrc, hdst]
          exact hEdgeMem _ _ (Or.inr (Or.inl heMem))
    · -- 6. a2_xb1_complete
      intro pb s gbN tL tR pi hmem
      obtain ⟨⟨e, w⟩, heEq, heMem, _⟩ := streamAllOpt_complete ha2_1 hmem
      have hxb1Pi : s.xb = 1 ∧ pi < env.c.nP := by
        unfold a2Xb1Items at hmem
        by_cases hpr : env.isD1Prune = true
        · simp [hpr] at hmem
        · simp only [hpr] at hmem
          obtain ⟨s', _, h2⟩ := List.mem_flatMap.mp hmem
          by_cases hxb : (s'.xb != 1) = true
          · simp [hxb] at h2
          · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨gbN', _, h3⟩ := List.mem_flatMap.mp h2
            by_cases hg : (env.c.a == 1 && s'.isLp && gbN' == 3) = true
            · simp [hg] at h3
            · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h3
              obtain ⟨_, _, h4⟩ := List.mem_flatMap.mp h3
              obtain ⟨_, _, h5⟩ := List.mem_flatMap.mp h4
              obtain ⟨pi', hpi', h6⟩ := List.mem_flatMap.mp h5
              obtain ⟨_, _, h7⟩ := List.mem_map.mp h6
              cases h7
              exact ⟨by cases h1 : s.xb == 1
                        · exfalso; exact hxb (by simp [bne, h1])
                        · exact of_decide_eq_true h1, List.mem_range.mp hpi'⟩
      unfold a2Xb1EdgeOf at heEq
      simp only [Option.bind_eq_bind] at heEq
      cases htiL : env.getTauAllI tL with
      | none => rw [htiL] at heEq; cases heEq
      | some tiL =>
        rw [htiL] at heEq; simp only [Option.bind] at heEq
        cases htiR : env.getTauAllI tR with
        | none => rw [htiR] at heEq; cases heEq
        | some tiR =>
          rw [htiR] at heEq; dsimp only at heEq
          cases hq2 : env.getQB s tL gbN with
          | none => rw [hq2] at heEq; cases heEq
          | some q2b =>
            rw [hq2] at heEq; dsimp only at heEq
            cases hq3 : env.getQB s tR gbN with
            | none => rw [hq3] at heEq; cases heEq
            | some q3b =>
              rw [hq3] at heEq; dsimp only at heEq
              cases hfs : env.faceSlotOpt (mkSDDFace env.p s tL tR tSD_L tSD_R) with
              | none => rw [hfs] at heEq; cases heEq
              | some iv =>
                rcases iv with ⟨fIdx, fv⟩
                rw [hfs] at heEq; dsimp only [Option.bind] at heEq; cases heEq
                obtain ⟨htiLLt, htiLEq⟩ := SliceEnv.getTauAllI_spec hwf htiL
                obtain ⟨htiRLt, htiREq⟩ := SliceEnv.getTauAllI_spec hwf htiR
                have hslot := (SliceEnv.faceSlotOpt_spec hfs).1
                refine ⟨tiL, by rw [show cert.Y.size = env.tauAll.size from hwf.y_sz]; exact htiLLt,
                  tiR, by rw [show cert.Y.size = env.tauAll.size from hwf.y_sz]; exact htiRLt,
                  htiLEq, htiREq, hxb1Pi.1, ?_⟩
                have hsrc : S.stateId ⟨.l1, pb, s.toShellSig, tiL, gbN, pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ =
                    env.stateIdx .l1 pb q2b pi := by
                  dsimp only [S, onlineAutomatonSchema]
                  rw [DPState.ofShellSig_toShellSig, htiLEq, hq2, hPairsIdx pi hxb1Pi.2]; rfl
                have hdst : S.stateId ⟨.l2, false, s.toShellSig, tiR, gbN, pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ =
                    env.stateIdx .l2 false q3b pi := by
                  dsimp only [S, onlineAutomatonSchema]
                  rw [DPState.ofShellSig_toShellSig, htiREq, hq3, hPairsIdx pi hxb1Pi.2]; rfl
                have hdds : S.ddsSlot s.toShellSig 0 tiL tiR = fIdx := by
                  dsimp only [S, onlineAutomatonSchema]
                  rw [DPState.ofShellSig_toShellSig, htiLEq, htiREq]; simpa using hslot
                rw [hsrc, hdst, hdds]
                exact hEdgeMem _ _ (Or.inr (Or.inr (Or.inl heMem)))
    · -- 7. a2_psi_complete
      intro pb s gbN u v pi hmem
      have hdom : env.isD1Prune = false ∧ s ∈ env.sigs.toList ∧ s.xb = 2 ∧
          u < env.c.nT ∧ v < env.c.nT ∧ pi < env.c.nP := by
        unfold a2PsiItems at hmem
        by_cases hpr : env.isD1Prune = true
        · simp [hpr] at hmem
        · have hprF : env.isD1Prune = false := Bool.eq_false_iff.mpr hpr
          simp only [hprF, Bool.false_eq_true, ↓reduceIte] at hmem
          obtain ⟨s', hs', h2⟩ := List.mem_flatMap.mp hmem
          by_cases hxb : (s'.xb != 2) = true
          · simp [hxb] at h2
          · simp only [hxb, Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨gbN', _, h3⟩ := List.mem_flatMap.mp h2
            by_cases hg : (env.c.a == 1 && s'.isLp && gbN' == 3) = true
            · simp [hg] at h3
            · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h3
              obtain ⟨u', hu', h4⟩ := List.mem_flatMap.mp h3
              obtain ⟨v', hv', h5⟩ := List.mem_flatMap.mp h4
              obtain ⟨pi', hpi', h6⟩ := List.mem_flatMap.mp h5
              obtain ⟨_, _, h7⟩ := List.mem_map.mp h6
              cases h7
              exact ⟨hprF, hs',
                by cases h2b : s.xb == 2
                   · exfalso; exact hxb (by simp [bne, h2b])
                   · exact of_decide_eq_true h2b,
                List.mem_range.mp hu', List.mem_range.mp hv', List.mem_range.mp hpi'⟩
      obtain ⟨hprF, hsInSigs, hxb2, huLt, hvLt, hpiLt⟩ := hdom
      obtain ⟨ob, hobEq, hobMem⟩ := streamAllOptSkip_complete ha2_p hmem
      unfold a2PsiEdgeOf at hobEq
      simp only [Option.bind_eq_bind] at hobEq
      cases hbi : env.getSkIdx (if env.c.a == 1 then s.sv else s.svStd) with
      | none => rw [hbi] at hobEq; cases hobEq
      | some bi =>
        rw [hbi] at hobEq; simp only [Option.bind] at hobEq
        cases hq2 : env.getQB s (env.tauBnd.getD u default) gbN with
        | none => rw [hq2] at hobEq; cases hobEq
        | some q2b =>
          rw [hq2] at hobEq; dsimp only at hobEq
          cases hq3 : env.getQB s (env.tauBnd.getD v default) gbN with
          | none => rw [hq3] at hobEq; cases hobEq
          | some q3b =>
            rw [hq3] at hobEq; dsimp only [Option.bind] at hobEq
            obtain ⟨hbiPsi, hbiSv, hsvEq, hbiGet⟩ := SliceEnv.getSkIdx_spec hwf hbi
            have hblkIdx : S.psiBlkOf s.toShellSig = bi := by
              dsimp only [S, onlineAutomatonSchema]
              rw [DPState.ofShellSig_toShellSig, hbiGet]
            have hpsiS := hwf.psi_spec bi hbiSv
            rcases hpsiS with ⟨fe, me, le, hfe, hme, hle, hfeEq, hmeEq, hleEq, hblkNt, hblkHn⟩
            have hnTeq : env.c.nT = env.tauBnd.size := hwf.nT_eq_not_prune hprF
            have hsInPsi : s ∈ (if env.isD1Prune = true then #[] else env.sigs.filter fun s => s.xb == 2).toList := by
              simp only [hprF, Bool.false_eq_true, ↓reduceIte, Array.mem_toList_iff]
              exact Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp hsInSigs, by simp [hxb2]⟩
            have hStageAll : ∀ ta < env.c.nT, ∀ tb < env.c.nT,
                ∃ tiA < cert.Y.size, ∃ tiB < cert.Y.size,
                  env.tauAll.getD tiA default = env.tauBnd.getD ta default ∧
                  env.tauAll.getD tiB default = env.tauBnd.getD tb default ∧
                  (ta, tb, cert.faceBounds.getD (S.ddsSlot s.toShellSig 1 tiA tiB) 0 -
                    cert.Cs - cert.Y.getD tiA 0 - cert.Y.getD tiB 0) ∈
                      (cert.psiBlocks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).firstEdges.toList ∧
                  (ta, tb, cert.faceBounds.getD (S.ddsSlot s.toShellSig 2 tiA tiB) 0 -
                    cert.Cs - cert.Y.getD tiA 0 - cert.Y.getD tiB 0) ∈
                      (cert.psiBlocks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).midEdges.toList ∧
                  (ta, tb, cert.faceBounds.getD (S.ddsSlot s.toShellSig 3 tiA tiB) 0 -
                    cert.Cs - cert.Y.getD tiA 0 - cert.Y.getD tiB 0) ∈
                      (cert.psiBlocks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).lastEdges.toList := by
              intro ta hta tb htb
              obtain ⟨tiA, tiB, hv1, htiA, htiB, hfv1, hm1⟩ :=
                mem_buildPsiStageEdges hfe s hsInPsi hsvEq.symm ta (hnTeq ▸ hta) tb (hnTeq ▸ htb)
              obtain ⟨tiA2, tiB2, hv2, htiA2, htiB2, hfv2, hm2⟩ :=
                mem_buildPsiStageEdges hme s hsInPsi hsvEq.symm ta (hnTeq ▸ hta) tb (hnTeq ▸ htb)
              obtain ⟨tiA3, tiB3, hv3, htiA3, htiB3, hfv3, hm3⟩ :=
                mem_buildPsiStageEdges hle s hsInPsi hsvEq.symm ta (hnTeq ▸ hta) tb (hnTeq ▸ htb)
              rw [htiA] at htiA2 htiA3; cases htiA2; cases htiA3
              rw [htiB] at htiB2 htiB3; cases htiB2; cases htiB3
              obtain ⟨htiALt, htiAEq⟩ := SliceEnv.getTauAllI_spec hwf htiA
              obtain ⟨htiBLt, htiBEq⟩ := SliceEnv.getTauAllI_spec hwf htiB
              have hfvUnpack : ∀ fk hv, (env.faceSlotOpt fk).map Prod.snd = some hv →
                  env.faceBounds.getD (env.faceSlotOf fk) 0 = hv := by
                intro fk hv hmap
                cases hfo : env.faceSlotOpt fk with
                | none => simp [hfo] at hmap
                | some iv =>
                  rcases iv with ⟨idx, fv⟩
                  simp only [hfo, Option.map_some, Option.some.injEq] at hmap
                  subst hmap
                  have hsp := SliceEnv.faceSlotOpt_spec hfo
                  rw [hsp.1, hsp.2.2]
              have hfb1 := hfvUnpack _ _ hfv1
              have hfb2 := hfvUnpack _ _ hfv2
              have hfb3 := hfvUnpack _ _ hfv3
              have hyA : cert.Y.getD tiA 0 = env.c.Y.getD tiA 0 := hwf.y_getD tiA htiALt
              have hyB : cert.Y.getD tiB 0 = env.c.Y.getD tiB 0 := hwf.y_getD tiB htiBLt
              have hdds1 : S.ddsSlot s.toShellSig 1 tiA tiB =
                  env.faceSlotOf (mkSDDFace env.p s (env.tauBnd.getD ta default) (env.tauBnd.getD tb default) tSD_L tSD_M) := by
                dsimp only [S, onlineAutomatonSchema]; rw [DPState.ofShellSig_toShellSig, htiAEq, htiBEq]; rfl
              have hdds2 : S.ddsSlot s.toShellSig 2 tiA tiB =
                  env.faceSlotOf (mkSDDFace env.p s (env.tauBnd.getD ta default) (env.tauBnd.getD tb default) tSD_M tSD_M) := by
                dsimp only [S, onlineAutomatonSchema]; rw [DPState.ofShellSig_toShellSig, htiAEq, htiBEq]; rfl
              have hdds3 : S.ddsSlot s.toShellSig 3 tiA tiB =
                  env.faceSlotOf (mkSDDFace env.p s (env.tauBnd.getD ta default) (env.tauBnd.getD tb default) tSD_M tSD_R) := by
                dsimp only [S, onlineAutomatonSchema]; rw [DPState.ofShellSig_toShellSig, htiAEq, htiBEq]; rfl
              refine ⟨tiA, by rw [show cert.Y.size = env.tauAll.size from hwf.y_sz]; exact htiALt,
                tiB, by rw [show cert.Y.size = env.tauAll.size from hwf.y_sz]; exact htiBLt,
                htiAEq, htiBEq, ?_, ?_, ?_⟩
              · rw [hdds1, show cert.faceBounds = env.faceBounds from rfl, hfb1, hyA, hyB,
                  show cert.Cs = env.c.Cs from rfl,
                  show (cert.psiBlocks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).firstEdges = fe from hfeEq]
                exact hm1
              · rw [hdds2, show cert.faceBounds = env.faceBounds from rfl, hfb2, hyA, hyB,
                  show cert.Cs = env.c.Cs from rfl,
                  show (cert.psiBlocks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).midEdges = me from hmeEq]
                exact hm2
              · rw [hdds3, show cert.faceBounds = env.faceBounds from rfl, hfb3, hyA, hyB,
                  show cert.Cs = env.c.Cs from rfl,
                  show (cert.psiBlocks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).lastEdges = le from hleEq]
                exact hm3
            dsimp only
            rw [hblkIdx]
            refine ⟨hxb2, hbiPsi, ?_, hStageAll⟩
            obtain ⟨tiU, htiULt, tiV, htiVLt, htiUEq, htiVEq, _, _, _⟩ := hStageAll u huLt v hvLt
            refine ⟨tiU, htiULt, tiV, htiVLt, htiUEq, htiVEq, fun hdvPos => ?_⟩
            have hdvPos' : ¬(matGet (env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).matD u v env.c.halfNeg ≤ env.c.halfNeg) := by
              rw [show cert.psiBlocks = env.psiBlks from rfl] at hdvPos
              rw [← hblkHn]; omega
            have hnotBad : (decide ((env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).nT ≤ u) ||
                decide ((env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).nT ≤ v) ||
                (env.psiBlks.getD bi ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩).halfNeg != env.c.halfNeg) = false := by
              rw [hblkNt, hblkHn]
              simp [Nat.not_le.mpr huLt, Nat.not_le.mpr hvLt]
            simp only [hdvPos', hnotBad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hobEq
            subst hobEq
            have heMem := (hobMem _ rfl).1
            have hsrc : S.stateId ⟨.l1, pb, s.toShellSig, tiU, gbN, pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ =
                env.stateIdx .l1 pb q2b pi := by
              dsimp only [S, onlineAutomatonSchema]
              rw [DPState.ofShellSig_toShellSig, htiUEq, hq2, hPairsIdx pi hpiLt]; rfl
            have hdst : S.stateId ⟨.l2, false, s.toShellSig, tiV, gbN, pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ =
                env.stateIdx .l2 false q3b pi := by
              dsimp only [S, onlineAutomatonSchema]
              rw [DPState.ofShellSig_toShellSig, htiVEq, hq3, hPairsIdx pi hpiLt]; rfl
            rw [hsrc, hdst]
            exact hEdgeMem _ _ (Or.inr (Or.inr (Or.inr (Or.inl heMem))))
    · -- 8. a3_complete
      intro pb s1 s2 tau pi hmem
      obtain ⟨⟨e, w⟩, heEq, heMem, _⟩ := streamAllOpt_complete ha3 hmem
      have hpiLt : pi < env.c.nP := by
        unfold a3Items at hmem
        obtain ⟨s1', _, h2⟩ := List.mem_flatMap.mp hmem
        by_cases hp1 : (env.isD1Prune && s1'.xb != 0) = true
        · simp [hp1] at h2
        · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨s2', _, h3⟩ := List.mem_flatMap.mp h2
          by_cases hp2 : ((env.isD1Prune && s2'.xb != 0) ||
              (env.c.a == 1 && s1'.isLp && s2'.isLp) ||
              (env.c.no00 && !s1'.isLp && !s2'.isLp && s1'.xb == 0 && s2'.xb == 0 && s1'.g == 0 && s2'.g == 0)) = true
          · simp [hp2] at h3
          · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h3
            obtain ⟨_, _, h4⟩ := List.mem_flatMap.mp h3
            obtain ⟨pi', hpi', h5⟩ := List.mem_flatMap.mp h4
            obtain ⟨_, _, h6⟩ := List.mem_map.mp h5
            cases h6; exact List.mem_range.mp hpi'
      unfold a3EdgeOf at heEq
      simp only [Option.bind_eq_bind] at heEq
      set ekSS := if env.c.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
      set gb1R := if env.c.a == 1 then s1.gbR else s1.gbStd
      set gb2L := if env.c.a == 1 then s2.gbL else s2.gbStd
      cases h1 : env.faceSlotOpt (mkDSSFace env.p s1 s2 tau ekSS) with
      | none => rw [h1] at heEq; cases heEq
      | some iv1 =>
        rcases iv1 with ⟨fDss, _⟩
        rw [h1] at heEq; simp only [Option.bind] at heEq
        cases h2 : env.faceSlotOpt (mkSSOFace env.p s1 s2 gb1R gb2L) with
        | none => rw [h2] at heEq; cases heEq
        | some iv2 =>
          rcases iv2 with ⟨fSso, _⟩
          rw [h2] at heEq; dsimp only at heEq
          cases hti : env.getTauAllI tau with
          | none => rw [hti] at heEq; cases heEq
          | some ti =>
            rw [hti] at heEq; dsimp only at heEq
            cases hq3 : env.getQB s1 tau gb2L with
            | none => rw [hq3] at heEq; cases heEq
            | some q3b =>
              rw [hq3] at heEq; dsimp only at heEq
              cases hq1 : env.getQB s2 tau gb1R with
              | none => rw [hq1] at heEq; cases heEq
              | some q1b =>
                rw [hq1] at heEq; dsimp only [Option.bind] at heEq; cases heEq
                obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
                have hslot1 := (SliceEnv.faceSlotOpt_spec h1).1
                have hslot2 := (SliceEnv.faceSlotOpt_spec h2).1
                refine ⟨ti, by rw [show cert.X.size = env.tauAll.size from hwf.x_sz]; exact htiLt, htiEq, ?_⟩
                have ha3Sl : S.a3Slots s1.toShellSig s2.toShellSig ti = (fDss, fSso) := by
                  dsimp only [S, onlineAutomatonSchema]
                  rw [DPState.ofShellSig_toShellSig, DPState.ofShellSig_toShellSig, htiEq]
                  exact Prod.ext hslot1 hslot2
                have hsrc : S.stateId ⟨.l2, pb, s1.toShellSig, ti, s2.toShellSig.gbL cert.a,
                    pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ = env.stateIdx .l2 pb q3b pi := by
                  dsimp only [S, onlineAutomatonSchema]
                  rw [DPState.ofShellSig_toShellSig, DPState.toShellSig_gbL, htiEq,
                    show (if cert.a == 1 then s2.gbL else s2.gbStd) = gb2L from rfl, hq3, hPairsIdx pi hpiLt]; rfl
                have hdst : S.stateId ⟨.l0, pb, s2.toShellSig, ti, s1.toShellSig.gbR cert.a,
                    pairToCutPair (env.c.pairs.getD pi (0, 0))⟩ = env.stateIdx .l0 pb q1b pi := by
                  dsimp only [S, onlineAutomatonSchema]
                  rw [DPState.ofShellSig_toShellSig, DPState.toShellSig_gbR, htiEq,
                    show (if cert.a == 1 then s1.gbR else s1.gbStd) = gb1R from rfl, hq1, hPairsIdx pi hpiLt]; rfl
                change (match S.a3Slots s1.toShellSig s2.toShellSig ti with
                  | (fDss, fSso) =>
                    { src := S.stateId ⟨.l2, pb, s1.toShellSig, ti, s2.toShellSig.gbL cert.a,
                        pairToCutPair (env.c.pairs.getD pi (0, 0))⟩
                      dst := S.stateId ⟨.l0, pb, s2.toShellSig, ti, s1.toShellSig.gbR cert.a,
                        pairToCutPair (env.c.pairs.getD pi (0, 0))⟩
                      kind := .a3
                      faceIdxs := #[fDss, fSso]
                      bndIdxs := #[]
                      padIdxs := #[]
                      piAngleNum := 0
                      extraConst := a3ExtraConst cert ti
                      cXb0 := false
                      pbIn := false } ∈ cert.edges.toList)
                rw [ha3Sl]
                dsimp only
                rw [hsrc, hdst]
                exact hEdgeMem _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heMem)))))
    · -- 9. a3_ear_complete
      intro hs1 pb s1 s2 tip pat tau hmem cutKinds pL pR hpat
      have hs1' : env.c.allowS1 = true := hs1
      simp only [hs1', ↓reduceIte] at ha3e
      obtain ⟨⟨e, w⟩, heEq, heMem, _⟩ := streamAllOpt_complete ha3e hmem
      have htipProps : env.c.a ≠ 1 → tip.isLp = false ∧ tip.xb = 0 := by
        intro hne
        unfold a3EarItems at hmem
        simp only [hs1', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨s1', _, h2⟩ := List.mem_flatMap.mp hmem
        by_cases hp1 : (env.isD1Prune && s1'.xb != 0) = true
        · simp [hp1] at h2
        · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨s2', _, h3⟩ := List.mem_flatMap.mp h2
          by_cases hp2 : ((env.isD1Prune && s2'.xb != 0) || (env.c.a == 1 && s1'.isLp && s2'.isLp)) = true
          · simp [hp2] at h3
          · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h3
            obtain ⟨tip', htip', h4⟩ := List.mem_flatMap.mp h3
            obtain ⟨_, _, h5⟩ := List.mem_flatMap.mp h4
            obtain ⟨_, _, h6⟩ := List.mem_flatMap.mp h5
            obtain ⟨_, _, h7⟩ := List.mem_map.mp h6
            cases h7
            unfold a3EarTipsOf at htip'
            have hneB : (env.c.a == 1) = false := by simp [hne]
            simp only [hneB, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at htip'
            obtain ⟨gT, _, hgT⟩ := htip'
            by_cases hreg : (env.p.reg == 0 && decide (gT < 1)) = true
            · simp only [hreg, ↓reduceIte] at hgT; cases hgT
            · simp only [hreg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hgT
              subst hgT; exact ⟨rfl, rfl⟩
      set sh := a3EarShapeOf env s1 s2 tip
      have hshProps :
          sh.1 =
            (if env.c.a == 1 then tip.sv else if env.p.etp == 1 then mkV1 tS_EAR tip.g else tip.svStd) ∧
          sh.2.2.2.2.2.1 = tip.toShellSig.fanBlocks ∧
          sh.2.2.2.2.2.2.1 = tip.toShellSig.leafCount ∧
          sh.2.2.2.2.2.2.2.1 = tip.toShellSig.gbL env.c.a ∧
          sh.2.2.2.2.2.2.2.2 = tip.toShellSig.gbR env.c.a := by
        dsimp only [sh]; unfold a3EarShapeOf
        by_cases ha1 : env.c.a = 1
        · simp only [ha1, beq_self_eq_true, ↓reduceIte]
          unfold sooFanLp
          cases hlp : tip.isLp
          · by_cases hg0 : (tip.g == 0) = true <;>
              simp [DPState.toShellSig_fanBlocks, DPState.toShellSig_leafCount,
                DPState.toShellSig_gbL, DPState.toShellSig_gbR, hlp, hg0]
          · simp [DPState.toShellSig_fanBlocks, DPState.toShellSig_leafCount,
              DPState.toShellSig_gbL, DPState.toShellSig_gbR, hlp]
        · obtain ⟨hlpF, hxb0⟩ := htipProps ha1
          have haB : (env.c.a == 1) = false := by simp [ha1]
          simp only [haB, Bool.false_eq_true, ↓reduceIte, buildEar1StdShape,
            DPState.toShellSig_fanBlocks, DPState.toShellSig_leafCount,
            DPState.toShellSig_gbL, DPState.toShellSig_gbR, hlpF, DPState.gbStd]
          exact ⟨by split_ifs <;> simp [DPState.svStd, hxb0], trivial, trivial, by simp, by simp⟩
      unfold a3EarEdgeOf at heEq
      simp only [Option.bind_eq_bind] at heEq
      cases hpsv : env.dm.pMap.getOpt sh.1 with
      | none => rw [hpsv] at heEq; cases heEq
      | some psvT =>
        rw [hpsv] at heEq; simp only [Option.bind] at heEq
        set fb := applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 sh.2.2.1 sh.2.2.2.1 pat
        cases hrf : resolveFaceList env (mkDSSFace env.p s1 s2 tau sh.2.1 :: fb.1) with
        | none => rw [hrf] at heEq; cases heEq
        | some rf =>
          rcases rf with ⟨fIdxs, pIdxs, fTot⟩
          rw [hrf] at heEq; dsimp only at heEq
          cases hrb : resolveBndList env fb.2 with
          | none => rw [hrb] at heEq; cases heEq
          | some rb =>
            rcases rb with ⟨bIdxs, bTot⟩
            rw [hrb] at heEq; dsimp only at heEq
            cases hti : env.getTauAllI tau with
            | none => rw [hti] at heEq; cases heEq
            | some ti =>
              rw [hti] at heEq; dsimp only at heEq
              cases hq3 : env.getQB s1 tau sh.2.2.2.2.2.2.2.1 with
              | none => rw [hq3] at heEq; cases heEq
              | some q3b =>
                rw [hq3] at heEq; dsimp only at heEq
                cases hq1 : env.getQB s2 tau sh.2.2.2.2.2.2.2.2 with
                | none => rw [hq1] at heEq; cases heEq
                | some q1b =>
                  rw [hq1] at heEq; dsimp only [Option.bind] at heEq; cases heEq
                  obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
                  have hfSlots := resolveFaceList_slots env _ fIdxs pIdxs fTot hrf
                  have hbSlots := resolveBndList_slots env _ bIdxs bTot hrb
                  have hpL : pat.pL = cutPairToPair pL := by rw [← hpat]; rfl
                  have hpR : pat.pR = cutPairToPair pR := by rw [← hpat]; rfl
                  have hnc1 : pat.nc1 = (cutKinds.filter (· == .ear1)).length := by rw [← hpat]; rfl
                  have hnc2 : pat.nc2 = (cutKinds.filter (· == .quad2)).length := by rw [← hpat]; rfl
                  refine ⟨ti, by rw [show cert.X.size = env.tauAll.size from hwf.x_sz]; exact htiLt, htiEq, ?_⟩
                  have hslots : S.a3EarSlots s1.toShellSig s2.toShellSig ti tip.toShellSig cutKinds pL pR =
                      (fIdxs, bIdxs, pIdxs) := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, DPState.ofShellSig_toShellSig,
                      DPState.ofShellSig_toShellSig, htiEq, hpat]
                    dsimp only [sh, fb] at hfSlots hbSlots
                    rw [hfSlots, hbSlots]
                  have hsrc : S.stateId ⟨.l2, pb, s1.toShellSig, ti, tip.toShellSig.gbL cert.a, pL⟩ =
                      env.stateIdx .l2 pb q3b (pairIdxOf env.c.pairs pat.pL) := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, htiEq, show cert.a = env.c.a from rfl,
                      ← hshProps.2.2.2.1, hq3, hpL]; rfl
                  have hdst : S.stateId ⟨.l0, pb, s2.toShellSig, ti, tip.toShellSig.gbR cert.a, pR⟩ =
                      env.stateIdx .l0 pb q1b (pairIdxOf env.c.pairs pat.pR) := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, htiEq, show cert.a = env.c.a from rfl,
                      ← hshProps.2.2.2.2, hq1, hpR]; rfl
                  have hpTip : S.pTipNum tip.toShellSig = psvT := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, ← hshProps.1, hpsv]; rfl
                  have hmAlpha : S.mAlphaIdxOf ti false = mAlphaIndex env.p tau 0 := by
                    dsimp only [S, onlineAutomatonSchema]; rw [htiEq]; rfl
                  have hExtra : a3EarExtraConst cert ti tip.toShellSig.fanBlocks tip.toShellSig.leafCount
                      (cutKinds.filter (· == .ear1)).length (cutKinds.filter (· == .quad2)).length
                      (if cert.mTau && (cutKinds.filter (· == .ear1)).length == 1 then some (S.mAlphaIdxOf ti false) else none) =
                      a3EarExtraConst (baseCertOfEnv env #[]) ti sh.2.2.2.2.2.1 sh.2.2.2.2.2.2.1 pat.nc1 pat.nc2
                        (if env.c.mTau && pat.nc1 == 1 then some (mAlphaIndex env.p tau 0) else none) := by
                    rw [hshProps.2.1, hshProps.2.2.1, hnc1, hnc2, hmAlpha]; rfl
                  change (match S.a3EarSlots s1.toShellSig s2.toShellSig ti tip.toShellSig cutKinds pL pR with
                    | (fIdxs, bIdxs, pIdxs) =>
                      { src := S.stateId ⟨.l2, pb, s1.toShellSig, ti, tip.toShellSig.gbL cert.a, pL⟩
                        dst := S.stateId ⟨.l0, pb, s2.toShellSig, ti, tip.toShellSig.gbR cert.a, pR⟩
                        kind := .a3Ear
                        faceIdxs := fIdxs.toArray
                        bndIdxs := bIdxs.toArray
                        padIdxs := pIdxs.toArray
                        piAngleNum := -2 * S.pTipNum tip.toShellSig
                        extraConst := a3EarExtraConst cert ti tip.toShellSig.fanBlocks tip.toShellSig.leafCount
                          (cutKinds.filter (· == .ear1)).length (cutKinds.filter (· == .quad2)).length
                          (if cert.mTau && (cutKinds.filter (· == .ear1)).length == 1 then
                            some (S.mAlphaIdxOf ti false) else none)
                        cXb0 := false
                        pbIn := false } ∈ cert.edges.toList)
                  rw [hslots]
                  dsimp only
                  rw [hsrc, hdst, hpTip, hExtra]
                  exact hEdgeMem _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs1', heMem⟩))))))
    · -- 10a. a3_ear2_unfac_complete
      intro hc2 hnf pb s1 s2 orient gT gM pat tau hmem cutKinds pL pR hpat
      have hc2' : env.c.maxC2 = true := hc2
      have hfcF : (env.p.factoredC6 == 1) = false := by simp [hnf]
      simp only [hc2', hfcF, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha3e2
      obtain ⟨⟨e, w⟩, heEq, heMem, _⟩ := streamAllOpt_complete ha3e2 hmem
      unfold a3Ear2UnfacEdgeOf at heEq
      simp only [Option.bind_eq_bind] at heEq
      set sh := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
      cases hpt : env.dm.pMap.getOpt sh.svT with
      | none => rw [hpt] at heEq; cases heEq
      | some psvT =>
        rw [hpt] at heEq; simp only [Option.bind] at heEq
        cases hpm : env.dm.pMap.getOpt sh.svM with
        | none => rw [hpm] at heEq; cases heEq
        | some psvM =>
          rw [hpm] at heEq; dsimp only at heEq
          set fb := applyFanCutPat env.p.ooCutSep 5 sh.fsBase sh.bsBase pat
          cases hrf : resolveFaceList env (mkDSSFace env.p s1 s2 tau sh.ekRoot :: fb.1) with
          | none => rw [hrf] at heEq; cases heEq
          | some rf =>
            rcases rf with ⟨fIdxs, pIdxs, fTot⟩
            rw [hrf] at heEq; dsimp only at heEq
            by_cases hpne : (!pIdxs.isEmpty) = true
            · simp only [hpne, ↓reduceIte] at heEq; cases heEq
            · simp only [hpne, Bool.false_eq_true, ↓reduceIte] at heEq
              have hpEmpty : pIdxs = [] := List.isEmpty_iff.mp (by
                cases hpe : pIdxs.isEmpty <;> simp [hpe] at hpne ⊢)
              cases hrb : resolveBndList env fb.2 with
              | none => rw [hrb] at heEq; cases heEq
              | some rb =>
                rcases rb with ⟨bIdxs, bTot⟩
                rw [hrb] at heEq; dsimp only at heEq
                cases hti : env.getTauAllI tau with
                | none => rw [hti] at heEq; cases heEq
                | some ti =>
                  rw [hti] at heEq; dsimp only at heEq
                  cases hq3 : env.getQB s1 tau sh.ga1 with
                  | none => rw [hq3] at heEq; cases heEq
                  | some q3b =>
                    rw [hq3] at heEq; dsimp only at heEq
                    cases hq1 : env.getQB s2 tau sh.gb2 with
                    | none => rw [hq1] at heEq; cases heEq
                    | some q1b =>
                      rw [hq1] at heEq; dsimp only [Option.bind] at heEq; cases heEq
                      obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
                      have hfSlots := resolveFaceList_slots env _ fIdxs pIdxs fTot hrf
                      rw [hpEmpty] at hfSlots
                      have hfMap := splitFaceSlots_nil_pad env _ fIdxs hfSlots
                      have hbSlots := resolveBndList_slots env _ bIdxs bTot hrb
                      have hga := buildEar2Shape_ga1_gb2 env.p s1 s2 orient gT gM
                      have hpL : pat.pL = cutPairToPair pL := by rw [← hpat]; rfl
                      have hpR : pat.pR = cutPairToPair pR := by rw [← hpat]; rfl
                      have hnc1 : pat.nc1 = (cutKinds.filter (· == .ear1)).length := by rw [← hpat]; rfl
                      have hnc2 : pat.nc2 = (cutKinds.filter (· == .quad2)).length := by rw [← hpat]; rfl
                      refine ⟨ti, by rw [show cert.X.size = env.tauAll.size from hwf.x_sz]; exact htiLt, htiEq, ?_, ?_⟩
                      · dsimp only [S, onlineAutomatonSchema]; simp [hfcF]
                      · have hslots : S.a3Ear2Slots s1.toShellSig s2.toShellSig ti orient gT gM cutKinds pL pR =
                            (fIdxs, bIdxs) := by
                          dsimp only [S, onlineAutomatonSchema]
                          rw [DPState.ofShellSig_toShellSig, DPState.ofShellSig_toShellSig, htiEq, hpat]
                          simp only [hfcF, Bool.false_eq_true, ↓reduceIte]
                          exact Prod.ext hfMap hbSlots
                        have hsrc : S.stateId ⟨.l2, pb, s1.toShellSig, ti, orient.ga1 gT gM, pL⟩ =
                            env.stateIdx .l2 pb q3b (pairIdxOf env.c.pairs pat.pL) := by
                          dsimp only [S, onlineAutomatonSchema]
                          rw [DPState.ofShellSig_toShellSig, htiEq, ← hga.1, hq3, hpL]; rfl
                        have hdst : S.stateId ⟨.l0, pb, s2.toShellSig, ti, orient.gb2 gT gM, pR⟩ =
                            env.stateIdx .l0 pb q1b (pairIdxOf env.c.pairs pat.pR) := by
                          dsimp only [S, onlineAutomatonSchema]
                          rw [DPState.ofShellSig_toShellSig, htiEq, ← hga.2, hq1, hpR]; rfl
                        have hpEar2 : S.pEar2Num orient gT gM = psvT + psvM := by
                          have hsvT : sh.svT = if env.p.e2tp == 1 then mkV1 tS_EAR2_T gT else mkV2 tS 0 gT := by
                            dsimp only [sh, buildEar2Shape]; cases orient <;> simp [orientTag, t2L, t2R, DPState.svStd]
                          have hsvM : sh.svM = if env.p.e2tp == 1 then mkV1 tS_EAR2_M gM else mkV2 tS 0 gM := by
                            dsimp only [sh, buildEar2Shape]; cases orient <;> simp [orientTag, t2L, t2R, DPState.svStd]
                          dsimp only [S, onlineAutomatonSchema]
                          rw [← hsvT, ← hsvM, hpt, hpm]; rfl
                        change (match S.a3Ear2Slots s1.toShellSig s2.toShellSig ti orient gT gM cutKinds pL pR with
                          | (fIdxs, bIdxs) =>
                            { src := S.stateId ⟨.l2, pb, s1.toShellSig, ti, orient.ga1 gT gM, pL⟩
                              dst := S.stateId ⟨.l0, pb, s2.toShellSig, ti, orient.gb2 gT gM, pR⟩
                              kind := .a3Ear2 none
                              faceIdxs := fIdxs.toArray
                              bndIdxs := bIdxs.toArray
                              padIdxs := #[]
                              piAngleNum := -2 * S.pEar2Num orient gT gM
                              extraConst := a3Ear2UnfactoredExtraConst cert ti gT gM
                                (cutKinds.filter (· == .ear1)).length (cutKinds.filter (· == .quad2)).length
                              cXb0 := false
                              pbIn := false } ∈ cert.edges.toList)
                        rw [hslots]
                        dsimp only
                        rw [hsrc, hdst, hpEar2, ← hnc1, ← hnc2]
                        exact hEdgeMem _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc2', hnf, heMem⟩)))))))
    · -- 10b. a3_ear2_fac_complete
      intro hc2 hfc pb idx tau hmem hidx
      have hc2' : env.c.maxC2 = true := hc2
      have hfcT : (env.p.factoredC6 == 1) = true := by simp [hfc]
      simp only [hc2', hfcT, Bool.and_true, ↓reduceIte] at hentSpec
      simp only [hc2', hfcT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hentSpec] at ha3e2
      obtain ⟨⟨e, w⟩, heEq, heMem, _⟩ := streamAllOpt_complete ha3e2 hmem
      set ent := entries[idx]'hidx
      have heWF := buildFc6Entries_wf hentSpec ent (List.getElem_mem hidx)
      have hfcS := materializeFc6Certs_sound hwf hentSpec
      have hfcIdxLt : idx < cert.fc6Certs.size := by
        dsimp only [cert, materializeK4SliceCert, baseCertOfEnv]
        simp only [hc2', hfcT, Bool.and_true, ↓reduceIte, hfcS.1, hidx]
      have hfcGet := hfcS.2.2 idx hidx
      have hcertFcEq : cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩ =
          materializeFc6Cert (ent.gT + ent.gM) env.c.e1 env.c.e2 env.c.halfNeg ent.edgeW ent.pLi ent.pRi := by
        dsimp only [cert, materializeK4SliceCert, baseCertOfEnv]
        simp only [hc2', hfcT, Bool.and_true, ↓reduceIte]
        exact hfcGet.1
      unfold a3Ear2FacEdgeOf at heEq
      simp only [Option.bind_eq_bind, List.getElem?_eq_getElem hidx, Option.bind] at heEq
      cases hfd : env.faceSlotOpt (mkDSSFace env.p ent.s1 ent.s2 tau ent.sh.ekRoot) with
      | none => rw [hfd] at heEq; cases heEq
      | some iv =>
        rcases iv with ⟨fDss, _⟩
        rw [hfd] at heEq; dsimp only at heEq
        cases hti : env.getTauAllI tau with
        | none => rw [hti] at heEq; cases heEq
        | some ti =>
          rw [hti] at heEq; dsimp only at heEq
          cases hq3 : env.getQB ent.s1 tau ent.sh.ga1 with
          | none => rw [hq3] at heEq; cases heEq
          | some q3b =>
            rw [hq3] at heEq; dsimp only at heEq
            cases hq1 : env.getQB ent.s2 tau ent.sh.gb2 with
            | none => rw [hq1] at heEq; cases heEq
            | some q1b =>
              rw [hq1] at heEq; dsimp only [Option.bind] at heEq; cases heEq
              obtain ⟨htiLt, htiEq⟩ := SliceEnv.getTauAllI_spec hwf hti
              have hfdSlot := (SliceEnv.faceSlotOpt_spec hfd).1
              have hfBaseMap := splitFaceSlots_nil_pad env _ ent.fBaseIdxs heWF.fBase_slots
              have hga := buildEar2Shape_ga1_gb2 env.p ent.s1 ent.s2 ent.orient ent.gT ent.gM
              rw [← heWF.sh_eq] at hga
              have hpLiDiv : env.c.pairs.getD ent.pLi (0, 0) = (ent.pLi / 2, ent.pLi % 2) := by
                rw [hwf.pairs_eq]
                have hlt := heWF.pLi_lt_nP
                rw [hwf.nP_eq, hwf.pairs_eq] at hlt
                exact getPairs_eq_div_mod env.c.e1 env.c.e2 env.c.a ent.pLi hlt
              have hpRiDiv : env.c.pairs.getD ent.pRi (0, 0) = (ent.pRi / 2, ent.pRi % 2) := by
                rw [hwf.pairs_eq]
                have hlt := heWF.pRi_lt_nP
                rw [hwf.nP_eq, hwf.pairs_eq] at hlt
                exact getPairs_eq_div_mod env.c.e1 env.c.e2 env.c.a ent.pRi hlt
              have hpL4 : ent.pLi < 4 := by have := heWF.pLi_lt; split_ifs at this <;> omega
              have hpR4 : ent.pRi < 4 := by have := heWF.pRi_lt; split_ifs at this <;> omega
              have hpLnEq : (if (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0))).1 then 1 else 0) * 2 +
                  (if (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0))).2 then 1 else 0) = ent.pLi := by
                rw [hpLiDiv]; unfold pairToCutPair; dsimp only; interval_cases ent.pLi <;> decide
              have hpRnEq : (if (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))).1 then 1 else 0) * 2 +
                  (if (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))).2 then 1 else 0) = ent.pRi := by
                rw [hpRiDiv]; unfold pairToCutPair; dsimp only; interval_cases ent.pRi <;> decide
              have hfIdxsEq : (S.a3Ear2Slots ent.s1.toShellSig ent.s2.toShellSig ti ent.orient ent.gT ent.gM []
                  (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
                  (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)))).1 = fDss :: ent.fBaseIdxs := by
                dsimp only [S, onlineAutomatonSchema]
                rw [DPState.ofShellSig_toShellSig, DPState.ofShellSig_toShellSig, htiEq, ← heWF.sh_eq]
                simp only [hfcT, ↓reduceIte, List.map_cons, hfdSlot, hfBaseMap]
              have hsrc : S.stateId ⟨.l2, pb, ent.s1.toShellSig, ti, ent.orient.ga1 ent.gT ent.gM,
                  pairToCutPair (env.c.pairs.getD ent.pLi (0, 0))⟩ = env.stateIdx .l2 pb q3b ent.pLi := by
                dsimp only [S, onlineAutomatonSchema]
                rw [DPState.ofShellSig_toShellSig, htiEq, ← hga.1, hq3, hPairsIdx ent.pLi heWF.pLi_lt_nP]; rfl
              have hdst : S.stateId ⟨.l0, pb, ent.s2.toShellSig, ti, ent.orient.gb2 ent.gT ent.gM,
                  pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))⟩ = env.stateIdx .l0 pb q1b ent.pRi := by
                dsimp only [S, onlineAutomatonSchema]
                rw [DPState.ofShellSig_toShellSig, htiEq, ← hga.2, hq1, hPairsIdx ent.pRi heWF.pRi_lt_nP]; rfl
              have hpEar2 : S.pEar2Num ent.orient ent.gT ent.gM = ent.psvT + ent.psvM := by
                have hsvT : ent.sh.svT = if env.p.e2tp == 1 then mkV1 tS_EAR2_T ent.gT else mkV2 tS 0 ent.gT := by
                  rw [heWF.sh_eq]; unfold buildEar2Shape; cases ent.orient <;> simp [orientTag, t2L, t2R, DPState.svStd]
                have hsvM : ent.sh.svM = if env.p.e2tp == 1 then mkV1 tS_EAR2_M ent.gM else mkV2 tS 0 ent.gM := by
                  rw [heWF.sh_eq]; unfold buildEar2Shape; cases ent.orient <;> simp [orientTag, t2L, t2R, DPState.svStd]
                dsimp only [S, onlineAutomatonSchema]
                rw [← hsvT, ← hsvM, heWF.psvT_eq, heWF.psvM_eq]; rfl
              refine ⟨ti, by rw [show cert.X.size = env.tauAll.size from hwf.x_sz]; exact htiLt,
                htiEq, hfcIdxLt, ?_, ?_, ?_, ?_⟩
              · rw [hfIdxsEq, hsrc, hdst, hpEar2]
                exact hEdgeMem _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc2', hfc, heMem⟩)))))))
              · rw [hcertFcEq, ← hfcGet.1]; exact hfcGet.2.2.1
              · rw [hcertFcEq, ← hfcGet.1]; exact hfcGet.2.2.2
              · intro cutKinds cutBits hckLen hcbLen hbitEq hnc1 hnc2 hpL2 hpR1 hSingle hWPos
                have hfcHalf : (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
                  rw [hcertFcEq]; rfl
                rw [hfcHalf] at hWPos
                have hpm := materializeFc6Cert_path_mem (e1Max := env.c.e1) (e2Flag := env.c.e2)
                  (edgeW := ent.edgeW) heWF.gCnt_pos
                  hckLen hcbLen hbitEq hnc1 hnc2 hpL2 hpR1 hSingle hWPos
                dsimp only at hpm
                rw [hpLnEq, hpRnEq, ← hcertFcEq] at hpm
                have hbsSz : ent.sh.bsBase.size = ent.gT + ent.gM := by
                  rw [heWF.sh_eq]; exact buildEar2Shape_bsBase_size _ _ _ _ _ _
                have hWMatch : ∀ t < ent.gT + ent.gM,
                    let bp := if t == 0 then (if (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0))).1 then 1 else 0)
                              else (if cutBits.getD (t - 1) false then 1 else 0)
                    let bn := if t + 1 < ent.gT + ent.gM then (if cutBits.getD (t + 1) false then 1 else 0)
                              else (if (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))).2 then 1 else 0)
                    fc6GetW ent.edgeW t (cutKinds.getD t .ord).toNat bp bn (env.c.halfNeg * 2) =
                      cert.bndBounds.getD ((S.a3Ear2Slots ent.s1.toShellSig ent.s2.toShellSig ti ent.orient ent.gT ent.gM
                        cutKinds (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
                        (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)))).2.getD t 0) 0 -
                      (cutKinds.getD t .ord).mPen cert := by
                  intro t ht
                  have h1 := buildFc6EdgeW_weight_eq hwf (bsBase := ent.sh.bsBase) (cutKinds := cutKinds)
                    (cutBits := cutBits) (pL := pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
                    (pR := pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)))
                    (hbsSz.symm ▸ ht) (by omega) (fun j hj => hbitEq j (by omega))
                    (by rw [← heWF.edgeW_eq]; simpa only [hbsSz] using hWPos t ht)
                  dsimp only at h1 ⊢
                  rw [← heWF.edgeW_eq] at h1
                  simp only [hbsSz] at h1
                  rw [h1]
                  have hbEq : (S.a3Ear2Slots ent.s1.toShellSig ent.s2.toShellSig ti ent.orient ent.gT ent.gM
                      cutKinds (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
                      (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0)))).2 =
                      (applyFanCutPat 0 5 #[] ent.sh.bsBase (cutPatFromKinds false 0 cutKinds
                        (pairToCutPair (env.c.pairs.getD ent.pLi (0, 0)))
                        (pairToCutPair (env.c.pairs.getD ent.pRi (0, 0))))).2.map env.bndSlotOf := by
                    dsimp only [S, onlineAutomatonSchema]
                    rw [DPState.ofShellSig_toShellSig, DPState.ofShellSig_toShellSig, ← heWF.sh_eq]
                    simp only [hfcT, ↓reduceIte]
                    rfl
                  rw [hbEq]
                  cases cutKinds.getD t .ord <;> rfl
                have hgPos : 1 ≤ ent.gT + ent.gM := heWF.gCnt_pos
                refine ⟨?_, ?_, fun t ht => ?_⟩
                · dsimp only; rw [← hWMatch 0 (by omega)]; exact hpm.1
                · dsimp only; rw [← hWMatch 0 (by omega)]; exact hpm.2.1
                · dsimp only; rw [← hWMatch (t + 1) (by omega)]; exact hpm.2.2 t ht

/-! ### Section 5.4: Exported Slice, Bundle, & `Payload`-Parameterized Shard Theorems -/

/-- **Main Slice-Level Streaming-to-Materialized Equivalence Theorem**:
whenever `checkK4OnlineSliceBool cache bun sl pot bFullOverride = true` under a
verified K2 cache `K2CacheVerified eval cache`, there exist a concrete
`K4SliceCert`, canonical `K4AutomatonSchema`, and certified K2 oracle satisfying:
1. `FlowDuality.checkK4Slice cert = true`,
2. all 10 clauses of `K4OnlineTransitionComplete cert S env entries`,
3. `Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds)`
   (constructed explicitly via `sliceCertifiedK2Oracle hwf`),
4. exact domain-box match equivalence `checkK4SliceMatchesBox cert box = checkRawSliceMatchesBox bun sl box bFullOverride`, and
5. exact header-parameter equality (`BFull`, `B`, `K`, `d`, `e1`, `a`, `e2`, `fLo`, `fHi`, `sMin`,
   `exactS`, `allowS1`, `maxC2`, `gThrPrice`, `nTarget`, `exclCoreTuples`). -/
theorem checkK4OnlineSliceBool_sound {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat}
    (hcache : K2CacheVerified eval cache)
    (hok : checkK4OnlineSliceBool cache bun sl pot bFullOverride = true) :
    ∃ (env : SliceEnv) (entries : List Fc6PortEntry) (cert : K4SliceCert)
      (S : K4AutomatonSchema),
      SliceEnvWF eval env ∧
      checkK4Slice cert = true ∧
      K4OnlineTransitionComplete cert S env entries ∧
      Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
      (∀ box : DomainBox,
        checkK4SliceMatchesBox cert box = checkRawSliceMatchesBox bun sl box bFullOverride) ∧
      cert.BFull = bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0)) ∧
      cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
      cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
      cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
      cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
      cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
      cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold checkK4OnlineSliceBool at hok
  cases hinit : initSliceEnv cache bun sl pot bFullOverride with
  | none => rw [hinit] at hok; cases hok
  | some env =>
    rw [hinit] at hok
    obtain ⟨hwf, _, hsl, _, _, hBF, hB, hK, hd, he1, ha, he2, hfLo, hfHi, hsMin,
      hexS, hallowS1, hmaxC2, hgThr, hnTgt⟩ := initSliceEnv_wf hcache hinit
    obtain ⟨pi1, entries, hpi1, hentSpec, hchk⟩ := checkK4OnlineSliceEnv_checkK4Slice hwf hok
    have hcomp := checkK4OnlineSliceEnv_complete hwf hok hpi1 hentSpec
    have hbox := fun box => checkRawSliceMatchesBox_eq_checkK4SliceMatchesBox hcache hinit
      (pi1 := pi1) (entries := entries) box
    refine ⟨env, entries, materializeK4SliceCert env pi1 entries,
      onlineAutomatonSchema env entries, hwf, hchk, hcomp,
      ⟨sliceCertifiedK2Oracle hwf⟩, hbox, hBF, hB, hK, hd, he1, ha, he2,
      hfLo, hfHi, hsMin, hexS, hallowS1, hmaxC2, hgThr, hnTgt, ?_⟩
    change decodeExclCoreTuples env.c.d env.sl.exclCore = decodeExclCoreTuples sl.d sl.exclCore
    rw [hd, hsl]

/-- Bundle-level streaming-to-materialized soundness across all slices of one bundle. -/
theorem checkK4OnlineBundleBool_sound {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {pots : Array K4PotSlice}
    (hcache : K2CacheVerified eval cache)
    (hok : checkK4OnlineBundleBool cache bun pots = true) :
    bun.slices.size = pots.size ∧
    ∀ si < bun.slices.size,
      let sl := bun.slices.getD si default
      ∃ (env : SliceEnv) (entries : List Fc6PortEntry) (cert : K4SliceCert)
        (S : K4AutomatonSchema),
        SliceEnvWF eval env ∧
        checkK4Slice cert = true ∧
        K4OnlineTransitionComplete cert S env entries ∧
        Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
        (∀ box : DomainBox,
          checkK4SliceMatchesBox cert box = checkRawSliceMatchesBox bun sl box none) ∧
        cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
        cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
        cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
        cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
        cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
        cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
        cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold checkK4OnlineBundleBool at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  refine ⟨hok.1, fun si hsi => ?_⟩
  have h1 := (allIdx_iff _ _).mp hok.2 si hsi
  exact checkK4OnlineSliceBool_sound hcache h1

/-- `CompactStream.Payload`-parameterized bundle soundness theorem (never unfolds
concrete Base85 payloads in proof terms). -/
theorem checkK4OnlineBundlePayload_sound {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (bunPayload potPayload : Payload)
    (hcache : K2CacheVerified eval cache)
    (hok : checkK4OnlineBundlePayload cache bunPayload potPayload = true) :
    ∃ rawBun rawPot bun pots,
      bunPayload.decode = some rawBun ∧
      potPayload.decode = some rawPot ∧
      decodeK4RawBundle rawBun = some bun ∧
      decodeK4Pot rawPot = some pots ∧
      bun.slices.size = pots.size ∧
      ∀ si < bun.slices.size,
        let sl := bun.slices.getD si default
        ∃ (env : SliceEnv) (entries : List Fc6PortEntry) (cert : K4SliceCert)
          (S : K4AutomatonSchema),
          SliceEnvWF eval env ∧
          checkK4Slice cert = true ∧
          K4OnlineTransitionComplete cert S env entries ∧
          Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
          (∀ box : DomainBox,
            checkK4SliceMatchesBox cert box = checkRawSliceMatchesBox bun sl box none) ∧
          cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
          cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
          cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
          cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
          cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
          cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
          cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold checkK4OnlineBundlePayload at hok
  cases hdb : bunPayload.decode with
  | none => rw [hdb] at hok; cases hok
  | some rawBun =>
    cases hdp : potPayload.decode with
    | none => rw [hdb, hdp] at hok; cases hok
    | some rawPot =>
      rw [hdb, hdp] at hok; dsimp only at hok
      cases hb : decodeK4RawBundle rawBun with
      | none => rw [hb] at hok; cases hok
      | some bun =>
        cases hp : decodeK4Pot rawPot with
        | none => rw [hb, hp] at hok; cases hok
        | some pots =>
          rw [hb, hp] at hok; dsimp only at hok
          obtain ⟨hsz, hSl⟩ := checkK4OnlineBundleBool_sound hcache hok
          exact ⟨rawBun, rawPot, bun, pots, rfl, rfl, hb, hp, hsz, hSl⟩

/-- Raw-stream shard-level soundness theorem (quantized K2 hints + all bundles/slices). -/
theorem checkK4OnlineShardBool_sound (eval : K2EvaluatorSpec)
    (rawBuns rawPots : Array (Array Int)) (hintArr : Array Int)
    (hok : checkK4OnlineShardBool eval rawBuns rawPots hintArr = true) :
    rawBuns.size = rawPots.size ∧
    ∃ hints buns potArrs cache,
      decodeK2HintTable hintArr = some hints ∧
      rawBuns.mapM decodeK4RawBundle = some buns ∧
      rawPots.mapM decodeK4Pot = some potArrs ∧
      verifyShardK2Hints eval buns hints = some cache ∧
      K2CacheVerified eval cache ∧
      buns.size = rawBuns.size ∧
      potArrs.size = rawPots.size ∧
      ∀ bi < buns.size,
        let bun := buns.getD bi default
        let pots := potArrs.getD bi default
        bun.slices.size = pots.size ∧
        ∀ si < bun.slices.size,
          let sl := bun.slices.getD si default
          ∃ (env : SliceEnv) (entries : List Fc6PortEntry) (cert : K4SliceCert)
            (S : K4AutomatonSchema),
            SliceEnvWF eval env ∧
            checkK4Slice cert = true ∧
            K4OnlineTransitionComplete cert S env entries ∧
            Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
            (∀ box : DomainBox,
              checkK4SliceMatchesBox cert box = checkRawSliceMatchesBox bun sl box none) ∧
            cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
            cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
            cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
            cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
            cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
            cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
            cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold checkK4OnlineShardBool at hok
  by_cases hne : (rawBuns.size != rawPots.size) = true
  · simp only [hne, ↓reduceIte] at hok; cases hok
  · have hszEq : rawBuns.size = rawPots.size := by
      cases heq : rawBuns.size == rawPots.size <;> simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
    cases hH : decodeK2HintTable hintArr with
    | none => rw [hH] at hok; cases hok
    | some hints =>
      cases hB : rawBuns.mapM decodeK4RawBundle with
      | none => rw [hH, hB] at hok; cases hok
      | some buns =>
        cases hP : rawPots.mapM decodeK4Pot with
        | none => rw [hH, hB, hP] at hok; cases hok
        | some potArrs =>
          rw [hH, hB, hP] at hok; dsimp only at hok
          cases hC : verifyShardK2Hints eval buns hints with
          | none => rw [hC] at hok; cases hok
          | some cache =>
            rw [hC] at hok; dsimp only at hok
            have hcache := verifyShardK2Hints_sound eval hC
            have hBsz := array_mapM_size hB
            have hPsz := array_mapM_size hP
            refine ⟨hszEq, hints, buns, potArrs, cache, rfl, rfl, rfl, hC, hcache, hBsz, hPsz,
              fun bi hbi => ?_⟩
            have hbiOk := (allIdx_iff _ _).mp hok bi hbi
            exact checkK4OnlineBundleBool_sound hcache hbiOk

/-- **Top-Level `CompactStream.Payload`-Parameterized Shard Soundness Theorem**
(parameterized over `FlowDuality/Part00..19`, instantiating `eval` directly
with `Oracles.FastSoundness` or `K2EvaluatorSpec.classicAutoCheck` without ever unfolding
concrete Base85 payloads in proof terms). -/
theorem checkK4OnlineShardPayloads_sound (eval : K2EvaluatorSpec)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads eval bunPayloads potPayloads hintPayload = true) :
    bunPayloads.size = potPayloads.size ∧
    ∃ rawBuns rawPots hintArr hints buns potArrs cache,
      bunPayloads.mapM Payload.decode = some rawBuns ∧
      potPayloads.mapM Payload.decode = some rawPots ∧
      hintPayload.decode = some hintArr ∧
      decodeK2HintTable hintArr = some hints ∧
      rawBuns.mapM decodeK4RawBundle = some buns ∧
      rawPots.mapM decodeK4Pot = some potArrs ∧
      verifyShardK2Hints eval buns hints = some cache ∧
      K2CacheVerified eval cache ∧
      buns.size = bunPayloads.size ∧
      potArrs.size = potPayloads.size ∧
      ∀ bi < buns.size,
        let bun := buns.getD bi default
        let pots := potArrs.getD bi default
        bun.slices.size = pots.size ∧
        ∀ si < bun.slices.size,
          let sl := bun.slices.getD si default
          ∃ (env : SliceEnv) (entries : List Fc6PortEntry) (cert : K4SliceCert)
            (S : K4AutomatonSchema),
            SliceEnvWF eval env ∧
            checkK4Slice cert = true ∧
            K4OnlineTransitionComplete cert S env entries ∧
            Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
            (∀ box : DomainBox,
              checkK4SliceMatchesBox cert box = checkRawSliceMatchesBox bun sl box none) ∧
            cert.BFull = sl.B + (if bun.kind == 103 then 1 else 0) ∧
            cert.B = sl.B ∧ cert.K = sl.K ∧ cert.d = sl.d ∧ cert.e1 = sl.e1 ∧
            cert.a = sl.a ∧ cert.e2 = sl.e2 ∧ cert.fLo = sl.fLo ∧ cert.fHi = sl.fHi ∧
            cert.sMin = sl.sMin ∧ cert.exactS = (sl.exactS == 1) ∧
            cert.allowS1 = (sl.allowS1 == 1) ∧ cert.maxC2 = (sl.maxC2 == 1) ∧
            cert.gThrPrice = sl.gThrPrice ∧ cert.nTarget = bun.nTarget ∧
            cert.exclCoreTuples = decodeExclCoreTuples sl.d sl.exclCore := by
  unfold checkK4OnlineShardPayloads at hok
  cases hRB : bunPayloads.mapM Payload.decode with
  | none => rw [hRB] at hok; cases hok
  | some rawBuns =>
    cases hRP : potPayloads.mapM Payload.decode with
    | none => rw [hRB, hRP] at hok; cases hok
    | some rawPots =>
      cases hHA : hintPayload.decode with
      | none => rw [hRB, hRP, hHA] at hok; cases hok
      | some hintArr =>
        rw [hRB, hRP, hHA] at hok; dsimp only at hok
        have hRBsz := array_mapM_size hRB
        have hRPsz := array_mapM_size hRP
        obtain ⟨hszEq, hints, buns, potArrs, cache, hH, hB, hP, hC, hcache, hBsz, hPsz, hAll⟩ :=
          checkK4OnlineShardBool_sound eval rawBuns rawPots hintArr hok
        exact ⟨by omega, rawBuns, rawPots, hintArr, hints, buns, potArrs, cache,
          rfl, rfl, rfl, hH, hB, hP, hC, hcache, by omega, by omega, hAll⟩

/-- **Box-Oracle Specialization for `K2EvaluatorSpec.classicAutoCheck`**:
when the streaming shard checker is backed by the classic box evaluator, the
verified quantized K2 cache additionally induces a `Oracles.OracleAdapter.CertifiedK2BoxOracle`
on the canonical verified shard cache tables (plus all slice certificates above). -/
theorem checkK4OnlineShardPayloads_boxOracle_sound (dFace dBnd dPad : Nat)
    (bunPayloads potPayloads : Array Payload) (hintPayload : Payload)
    (hok : checkK4OnlineShardPayloads (K2EvaluatorSpec.classicAutoCheck dFace dBnd dPad)
      bunPayloads potPayloads hintPayload = true) :
    ∃ rawBuns rawPots hintArr hints buns potArrs cache,
      bunPayloads.mapM Payload.decode = some rawBuns ∧
      potPayloads.mapM Payload.decode = some rawPots ∧
      hintPayload.decode = some hintArr ∧
      decodeK2HintTable hintArr = some hints ∧
      rawBuns.mapM decodeK4RawBundle = some buns ∧
      rawPots.mapM decodeK4Pot = some potArrs ∧
      verifyShardK2Hints (K2EvaluatorSpec.classicAutoCheck dFace dBnd dPad) buns hints = some cache ∧
      K2CacheVerified (K2EvaluatorSpec.classicAutoCheck dFace dBnd dPad) cache ∧
      (∀ (fKeys : Array K2FaceKey) (fBounds : Array Int)
         (bKeys : Array K2BndKey) (bBounds : Array Int)
         (pKeys : Array K2PadKey) (pBounds : Array Int),
        (∀ i < fBounds.size, cache.faceMap.getOpt (fKeys.getD i default) = some (fBounds.getD i 0)) →
        (∀ i < bBounds.size, AtScaleU30 (toBoundarySpec (bKeys.getD i default))) →
        (∀ i < bBounds.size, cache.bndMap.getOpt (bKeys.getD i default) = some (bBounds.getD i 0)) →
        (∀ i < pBounds.size, cache.padMap.getOpt (pKeys.getD i default) = some (pBounds.getD i 0)) →
        Nonempty (CertifiedK2BoxOracle fBounds bBounds pBounds)) ∧
      (∀ bi < buns.size,
        let bun := buns.getD bi default
        let pots := potArrs.getD bi default
        bun.slices.size = pots.size ∧
        ∀ si < bun.slices.size,
          let sl := bun.slices.getD si default
          ∃ (env : SliceEnv) (entries : List Fc6PortEntry) (cert : K4SliceCert)
            (S : K4AutomatonSchema),
            SliceEnvWF (K2EvaluatorSpec.classicAutoCheck dFace dBnd dPad) env ∧
            checkK4Slice cert = true ∧
            K4OnlineTransitionComplete cert S env entries ∧
            Nonempty (CertifiedK2Oracle cert.faceBounds cert.bndBounds cert.padBounds) ∧
            (∀ box : DomainBox,
              checkK4SliceMatchesBox cert box = checkRawSliceMatchesBox bun sl box none)) := by
  obtain ⟨_, rawBuns, rawPots, hintArr, hints, buns, potArrs, cache,
    hRB, hRP, hHA, hH, hB, hP, hC, hcache, _, _, hAll⟩ :=
    checkK4OnlineShardPayloads_sound (K2EvaluatorSpec.classicAutoCheck dFace dBnd dPad)
      bunPayloads potPayloads hintPayload hok
  refine ⟨rawBuns, rawPots, hintArr, hints, buns, potArrs, cache,
    hRB, hRP, hHA, hH, hB, hP, hC, hcache,
    fun fKeys fBounds bKeys bBounds pKeys pBounds hf hbQ hb hp =>
      ⟨certifiedK2BoxOracle_of_canonical_cache hcache fKeys fBounds hf bKeys bBounds hbQ hb pKeys pBounds hp⟩,
    fun bi hbi => ?_⟩
  obtain ⟨hsz, hSl⟩ := hAll bi hbi
  refine ⟨hsz, fun si hsi => ?_⟩
  obtain ⟨env, entries, cert, S, hwf, hchk, hcomp, hor, hbox, _⟩ := hSl si hsi
  exact ⟨env, entries, cert, S, hwf, hchk, hcomp, hor, hbox⟩

/-- Pure-kernel self-check validating core scale, hint-decoder, and underflow-guard
executables directly in Lean's kernel (`decide +kernel`). -/
theorem k4NativeBridge_kernel_selfCheck :
    checkU30Scale 218039432 1000000000 = true ∧
    (decodeK2HintTable #[32, 0, 0, 0]).map (fun t => (t.shift, t.faceHints.size, t.padHints.size, t.bndHints.size)) =
      some (32, 0, 0, 0) ∧
    fc6EdgeWNoUnderflow 1 k4HalfNeg
      #[#[#[#[0, 0], #[0, 0]], #[#[0, 0], #[0, 0]], #[#[0, 0], #[0, 0]]]] = true := by
  decide +kernel

end DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
