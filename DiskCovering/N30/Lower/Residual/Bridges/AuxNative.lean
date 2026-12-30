module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
public import DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
public import DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
import Mathlib.Tactic

@[expose] public section

/-!
Kernel-checked `CompactStream.Payload`-parameterized equivalence and soundness
bridge for the four non-flow / non-DP pure-`Init` native kernel banks:

1. **One-deep radial-slab ring certificates (`OneDeepRing`)**: exact mirror of
   the decoded `Array Int` parser and tail-recursive `FixedIv` transition /
   objective checker (`decodeD1RingLeaves`, `checkD1RingLeavesFromArray`,
   `decodeD1SlabPartition`, `checkD1SlabPartitionFromArray`), proved literally
   equal to `OneDeepRing.checkD1RingLeaf` and `OneDeepRing.checkD1SlabPartition`.
2. **Binary partition-tree bundles (`FixedSkeletonDP`)**: exact mirror of
   `decodePartitionTreeBundle` and `checkPartitionTreeBundleFromArray`, proved
   literally equal to `FixedSkeletonDP.validatePartitionTree` combined with
   `FixedSkeletonDP.checkAllEmptyLeaves`, chaining directly into
   `FixedSkeletonDP.partition_tree_excluded`.
3. **Direct physical-price leaf certificates (`FixedSkeletonDP`)**: exact mirror
   of `decodePhysLeafCert` / `decodePhysLeafBundle` and
   `checkPhysLeafFromArray` / `checkPhysLeafBundleFromArray`, proved literally
   equal to `FixedSkeletonDP.checkPhysLeaf`, chaining directly into
   `FixedSkeletonDP.phys_leaf_excluded`.
4. **Typed auxiliary and frontend bundles (`Frontend.IntervalChecks`)**: exact
   mirror of all nine typed `Array Int` decoders and checkers (deep-star degree
   cap, `gap2`, `ooo` pure-angle cap, `short_sep` two-leaf, `three_span16`,
   29-disk degree-cap, 29-disk `no00`, 29-disk open-chain, and extended
   open-chain), with `CompactStream.Payload`-parameterized soundness, exact
   real-analytic bounds on `ooo` angle rows and 29-disk open-chain region upper
   bounds, and direct links to the kernel-certified `Frontend.IntervalChecks`
   predicates.

Every soundness theorem is parameterized universally over
`payload: DiskCovering.Exact.Certificate.CompactStream.Payload` so giant
encoded payloads are never unfolded into proof goals. All proofs are pure
kernel terms without `sorry`, `admit`, `Float`, `unsafe`, or `native_decide`.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.AuxNative

open DiskCovering.Exact.Certificate
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledPolarGap)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (ooo_angle_cap_impossible)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (u30Num u30Den q30Num q30Den u30Iv q30Iv m30Iv m30Iv_contains)
open scoped BigOperators

/-! ## Section 1: Pure-`Init` Stream Primitives & Exact Loop Equivalences -/

/-- Tail-recursive index quantifier matching `(List.range n).all f` with zero list allocation. -/
def allIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then allIdxAux n (i + 1) f else false
  else true
termination_by n - i

@[inline] def allIdx (n : Nat) (f : Nat → Bool) : Bool :=
  allIdxAux n 0 f

/-- Tail-recursive index existential matching `(List.range n).any f` with zero list allocation. -/
def anyIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then true else anyIdxAux n (i + 1) f
  else false
termination_by n - i

@[inline] def anyIdx (n : Nat) (f : Nat → Bool) : Bool :=
  anyIdxAux n 0 f

/-- Tail-recursive array quantifier matching `a.toList.all f` with zero list allocation. -/
def allArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then allArrayAux a (i + 1) f else false
  else true
termination_by a.size - i

@[inline] def allArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  allArrayAux a 0 f

/-- Tail-recursive array existential matching `a.toList.any f` with zero list allocation. -/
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

@[inline] def readRat (data : Array Int) (pos : Nat) : Option (Rat × Nat) :=
  match readInt data pos with
  | none => none
  | some (num, p1) =>
    match readInt data p1 with
    | none => none
    | some (den, p2) =>
      if den ≤ 0 then none
      else some (mkRat num den.toNat, p2)

@[inline] def readNatPair (data : Array Int) (pos : Nat) : Option ((Nat × Nat) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) => some ((a, b), p2)

@[inline] def readIntPair (data : Array Int) (pos : Nat) : Option ((Int × Int) × Nat) :=
  match readInt data pos with
  | none => none
  | some (a, p1) =>
    match readInt data p1 with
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

@[inline] def readNatNatInt (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Int) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) =>
      match readInt data p2 with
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

def readFixedRow (data : Array Int) (cols : Nat) (pos : Nat) : Option (Array Int × Nat) :=
  readArrayAux readInt data cols pos (Array.emptyWithCapacity cols)

def readSquareMatAux (data : Array Int) (n : Nat) :
    Nat → Nat → Array (Array Int) → Option (Array (Array Int) × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readFixedRow data n pos with
    | none => none
    | some (row, pos') => readSquareMatAux data n rem pos' (acc.push row)

def readSquareMat (data : Array Int) (n pos : Nat) : Option (Array (Array Int) × Nat) :=
  readSquareMatAux data n n pos (Array.emptyWithCapacity n)

/-! ### Exact Loop Equivalence Lemmas -/

private theorem allIdxAux_iff (n i : Nat) (f : Nat → Bool) :
    allIdxAux n i f = true ↔ ∀ j, i ≤ j → j < n → f j = true := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬ (i < n) := by omega
    rw [allIdxAux]
    simp only [hge, ↓reduceIte, true_iff]
    intro j h1 h2; omega
  | succ k ih =>
    have hlt : i < n := by omega
    rw [allIdxAux]
    simp only [hlt, ↓reduceIte]
    cases hfi : f i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have := hall i (le_refl i) hlt
      rw [hfi] at this
      exact Bool.false_ne_true this
    | true =>
      simp only [↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · intro h j hij hjn
        by_cases heq : j = i
        · subst heq; exact hfi
        · exact h j (by omega) hjn
      · intro h j hj1 hjn
        exact h j (by omega) hjn

theorem allIdx_eq_true (n : Nat) (f : Nat → Bool) :
    allIdx n f = true ↔ ∀ j < n, f j = true := by
  unfold allIdx
  rw [allIdxAux_iff]
  exact ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩

theorem allIdx_eq_range_all (n : Nat) (f : Nat → Bool) :
    allIdx n f = (List.range n).all f := by
  apply Bool.eq_iff_iff.mpr
  rw [allIdx_eq_true, List.all_eq_true]
  exact ⟨fun h j hj => h j (List.mem_range.mp hj), fun h j hj => h j (List.mem_range.mpr hj)⟩

private theorem anyIdxAux_iff (n i : Nat) (f : Nat → Bool) :
    anyIdxAux n i f = true ↔ ∃ j, i ≤ j ∧ j < n ∧ f j = true := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬ (i < n) := by omega
    rw [anyIdxAux]
    simp only [hge, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j h1 h2; omega
  | succ k ih =>
    have hlt : i < n := by omega
    rw [anyIdxAux]
    simp only [hlt, ↓reduceIte]
    cases hfi : f i with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨i, le_refl i, hlt, hfi⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj1, hjn, hfj⟩
        exact ⟨j, by omega, hjn, hfj⟩
      · rintro ⟨j, hij, hjn, hfj⟩
        by_cases heq : j = i
        · subst heq; rw [hfi] at hfj; exact False.elim (Bool.false_ne_true hfj)
        · exact ⟨j, by omega, hjn, hfj⟩

theorem anyIdx_eq_true (n : Nat) (f : Nat → Bool) :
    anyIdx n f = true ↔ ∃ j < n, f j = true := by
  unfold anyIdx
  rw [anyIdxAux_iff]
  exact ⟨fun ⟨j, _, hj, hfj⟩ => ⟨j, hj, hfj⟩, fun ⟨j, hj, hfj⟩ => ⟨j, Nat.zero_le _, hj, hfj⟩⟩

theorem anyIdx_eq_range_any (n : Nat) (f : Nat → Bool) :
    anyIdx n f = (List.range n).any f := by
  apply Bool.eq_iff_iff.mpr
  rw [anyIdx_eq_true, List.any_eq_true]
  exact ⟨fun ⟨j, hj, hf⟩ => ⟨j, List.mem_range.mpr hj, hf⟩,
         fun ⟨j, hj, hf⟩ => ⟨j, List.mem_range.mp hj, hf⟩⟩

private theorem allArrayAux_iff {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    allArrayAux a i f = true ↔ ∀ (j : Nat) (hj : j < a.size), i ≤ j → f a[j] = true := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬ (i < a.size) := by omega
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
      have := hall i hlt (le_refl i)
      rw [hfi] at this
      exact Bool.false_ne_true this
    | true =>
      simp only [↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · intro h j hj hij
        by_cases heq : j = i
        · subst heq; exact hfi
        · exact h j hj (by omega)
      · intro h j hj hj1
        exact h j hj (by omega)

theorem allArray_eq_toList_all {α : Type} (a : Array α) (f : α → Bool) :
    allArray a f = a.toList.all f := by
  apply Bool.eq_iff_iff.mpr
  unfold allArray
  rw [allArrayAux_iff, List.all_eq_true]
  constructor
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < a.size := by simpa using hj
    simpa [Array.getElem_toList] using h j hj' (Nat.zero_le _)
  · intro h j hj _
    have hmem : a[j] ∈ a.toList := by
      rw [← Array.getElem_toList hj]
      exact List.getElem_mem (by simpa using hj)
    exact h a[j] hmem

private theorem anyArrayAux_iff {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    anyArrayAux a i f = true ↔ ∃ (j : Nat) (hj : j < a.size), i ≤ j ∧ f a[j] = true := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬ (i < a.size) := by omega
    rw [anyArrayAux]
    simp only [hge, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj hij; omega
  | succ k ih =>
    have hlt : i < a.size := by omega
    rw [anyArrayAux]
    simp only [hlt, ↓reduceDIte]
    cases hfi : f a[i] with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨i, hlt, le_refl i, hfi⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj, hj1, hfj⟩
        exact ⟨j, hj, by omega, hfj⟩
      · rintro ⟨j, hj, hij, hfj⟩
        by_cases heq : j = i
        · subst heq; rw [hfi] at hfj; exact False.elim (Bool.false_ne_true hfj)
        · exact ⟨j, hj, by omega, hfj⟩

theorem anyArray_eq_toList_any {α : Type} (a : Array α) (f : α → Bool) :
    anyArray a f = a.toList.any f := by
  apply Bool.eq_iff_iff.mpr
  unfold anyArray
  rw [anyArrayAux_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, _, hfj⟩
    have hmem : a[j] ∈ a.toList := by
      rw [← Array.getElem_toList hj]
      exact List.getElem_mem (by simpa using hj)
    exact ⟨a[j], hmem, hfj⟩
  · rintro ⟨x, hx, hfx⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < a.size := by simpa using hj
    exact ⟨j, hj', Nat.zero_le _, by simpa [Array.getElem_toList] using hfx⟩

private theorem sumBoundIdxsAux_eq (bounds : Array Int) (idxs : Array Nat) (pos : Nat) (acc : Int) :
    sumBoundIdxsAux bounds idxs pos acc =
      (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs bounds (idxs.toList.drop pos)).map (acc + ·) := by
  induction hn : idxs.size - pos generalizing pos acc with
  | zero =>
    have hge : ¬ (pos < idxs.size) := by omega
    have hdrop : idxs.toList.drop pos = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [sumBoundIdxsAux]
    simp [hge, hdrop, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs]
  | succ k ih =>
    have hlt : pos < idxs.size := by omega
    have hltL : pos < idxs.toList.length := by simpa using hlt
    have hdrop : idxs.toList.drop pos = idxs[pos] :: idxs.toList.drop (pos + 1) := by
      rw [List.drop_eq_getElem_cons hltL]
      simp [Array.getElem_toList]
    rw [sumBoundIdxsAux]
    simp only [hlt, ↓reduceDIte, hdrop, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs]
    by_cases hoob : bounds.size ≤ idxs[pos]
    · simp [hoob]
    · simp only [hoob, ↓reduceIte]
      rw [ih (pos + 1) (acc + bounds.getD idxs[pos] 0) (by omega)]
      cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs bounds (idxs.toList.drop (pos + 1)) with
      | none => rfl
      | some s =>
        simp only [Option.map_some, Option.some.injEq]
        omega

theorem sumBoundIdxsArr_eq_sumBoundIdxs (bounds : Array Int) (idxs : Array Nat) :
    sumBoundIdxsArr bounds idxs = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs bounds idxs.toList := by
  unfold sumBoundIdxsArr
  rw [sumBoundIdxsAux_eq]
  simp only [List.drop_zero]
  cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs bounds idxs.toList with
  | none => rfl
  | some s => simp

/-! ## Section 2: Exact Bit-Shift `FixedIv` Arithmetic & Fast Table-Based `arcsin` -/

/-- Fast exact floor division `⌊a / 2^64⌋` via bit-shift (equivalent to `fdivPos a S`). -/
@[inline] def fdivS (a : Int) : Int :=
  if 0 ≤ a then Int.ofNat (a.toNat >>> 64)
  else -Int.ofNat ((((-a).toNat - 1) >>> 64) + 1)

/-- Fast exact ceiling division `⌈a / 2^64⌉` via bit-shift (equivalent to `cdivPos a S`). -/
@[inline] def cdivS (a : Int) : Int :=
  -fdivS (-a)

theorem fdivS_eq_fdivPos (a : Int) : fdivS a = fdivPos a S := by
  unfold fdivS fdivPos
  have hS : S = ((2 ^ 64 : Nat) : Int) := by decide
  split_ifs with h0
  · rw [Nat.shiftRight_eq_div_pow, hS]
    have ha : (a.toNat : Int) = a := Int.toNat_of_nonneg h0
    rw [Int.ofNat_eq_natCast, Int.natCast_ediv, ha]
  · set m : Nat := (-a).toNat
    have hm_pos : 0 < m := by omega
    have ha : a = -(m : Int) := by omega
    rw [Nat.shiftRight_eq_div_pow, hS, ha]
    have hdiv : (-(m : Int)) / ((2 ^ 64 : Nat) : Int) = -(((m - 1) / 2 ^ 64 + 1 : Nat) : Int) := by
      have hdm : 2 ^ 64 * ((m - 1) / 2 ^ 64) + (m - 1) % 2 ^ 64 = m - 1 :=
        Nat.div_add_mod (m - 1) (2 ^ 64)
      have hlt : (m - 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
      omega
    simpa [Int.ofNat_eq_natCast] using hdiv.symm

theorem cdivS_eq_cdivPos (a : Int) : cdivS a = cdivPos a S := by
  unfold cdivS cdivPos
  rw [fdivS_eq_fdivPos]; rfl

/-- Sign-specialized outward multiplication matching the pure-`Init` kernel. -/
@[inline] def mulFast (a b : FixedIv) : FixedIv :=
  if 0 ≤ a.lo then
    let mn := if 0 ≤ b.lo then a.lo * b.lo else a.hi * b.lo
    let mx := if 0 ≤ b.hi then a.hi * b.hi else a.lo * b.hi
    ⟨fdivS mn, cdivS mx⟩
  else if a.hi ≤ 0 then
    let mn := if 0 ≤ b.hi then a.lo * b.hi else a.hi * b.hi
    let mx := if 0 ≤ b.lo then a.hi * b.lo else a.lo * b.lo
    ⟨fdivS mn, cdivS mx⟩
  else if 0 ≤ b.lo then
    ⟨fdivS (a.lo * b.hi), cdivS (a.hi * b.hi)⟩
  else if b.hi ≤ 0 then
    ⟨fdivS (a.hi * b.lo), cdivS (a.lo * b.lo)⟩
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨fdivS (min p2 p3), cdivS (max p1 p4)⟩

/-- Sign-specialized outward squaring matching the pure-`Init` kernel. -/
@[inline] def sqFast (a : FixedIv) : FixedIv :=
  if 0 ≤ a.lo then
    ⟨fdivS (a.lo * a.lo), cdivS (a.hi * a.hi)⟩
  else if a.hi ≤ 0 then
    ⟨fdivS (a.hi * a.hi), cdivS (a.lo * a.lo)⟩
  else
    let l2 := a.lo * a.lo
    let h2 := a.hi * a.hi
    ⟨0, cdivS (max l2 h2)⟩

/-- Upper-rounded integer enclosure of `(num / den) * π` using `mulFast`. -/
@[inline] def upperPiRatFast (num den : Int) : Int :=
  (mulFast (FixedIv.ofFrac num den) FixedIv.pi).hi

/-- Well-formedness predicate for a `FixedIv`: `a.lo ≤ a.hi`. -/
def IvOrdered (a : FixedIv) : Prop := a.lo ≤ a.hi

theorem contains_ordered {a : FixedIv} {x : ℝ} (hx : a.Contains x) : IvOrdered a := by
  have h : (a.lo : ℝ) / (S : ℝ) ≤ (a.hi : ℝ) / (S : ℝ) := hx.1.trans hx.2
  have h' : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right S_pos_real).mp h
  exact_mod_cast h'

theorem fdivPos_le_cdivPos (a d : Int) (hd : 0 < d) : fdivPos a d ≤ cdivPos a d := by
  have h1 := fdivPos_mul_le a d hd
  have h2 := le_cdivPos_mul a d hd
  nlinarith

theorem ivOrdered_zero : IvOrdered FixedIv.zero := by unfold IvOrdered FixedIv.zero; decide
theorem ivOrdered_one : IvOrdered FixedIv.one := by unfold IvOrdered FixedIv.one; decide
theorem ivOrdered_pi : IvOrdered FixedIv.pi := by unfold IvOrdered FixedIv.pi; decide
theorem ivOrdered_point (r : Int) : IvOrdered (FixedIv.point r) := le_refl r
theorem ivOrdered_ofInt (k : Int) : IvOrdered (FixedIv.ofInt k) := le_refl (k * S)

theorem ivOrdered_ofFrac (num den : Int) : IvOrdered (FixedIv.ofFrac num den) := by
  unfold FixedIv.ofFrac IvOrdered
  split_ifs with h1 h2
  · exact fdivPos_le_cdivPos _ _ h1
  · exact fdivPos_le_cdivPos _ _ (by omega)
  · exact le_refl 0

theorem ivOrdered_add {a b : FixedIv} (ha : IvOrdered a) (hb : IvOrdered b) :
    IvOrdered (FixedIv.add a b) := by
  unfold IvOrdered FixedIv.add at *; dsimp only; omega

theorem ivOrdered_sub {a b : FixedIv} (ha : IvOrdered a) (hb : IvOrdered b) :
    IvOrdered (FixedIv.sub a b) := by
  unfold IvOrdered FixedIv.sub at *; dsimp only; omega

theorem ivOrdered_divPosInt {a : FixedIv} (ha : IvOrdered a) {d : Int} (hd : 0 < d) :
    IvOrdered (FixedIv.divPosInt a d) := by
  unfold IvOrdered FixedIv.divPosInt at *
  have h1 := fdivPos_mul_le a.lo d hd
  have h2 := le_cdivPos_mul a.hi d hd
  nlinarith

private theorem min4_eq {x p1 p2 p3 p4 : Int}
    (h1 : x ≤ p1) (h2 : x ≤ p2) (h3 : x ≤ p3) (h4 : x ≤ p4)
    (hmem : x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4) :
    x = min (min p1 p2) (min p3 p4) := by
  apply le_antisymm
  · exact le_min (le_min h1 h2) (le_min h3 h4)
  · rcases hmem with rfl | rfl | rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem max4_eq {x p1 p2 p3 p4 : Int}
    (h1 : p1 ≤ x) (h2 : p2 ≤ x) (h3 : p3 ≤ x) (h4 : p4 ≤ x)
    (hmem : x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4) :
    x = max (max p1 p2) (max p3 p4) := by
  apply le_antisymm
  · rcases hmem with rfl | rfl | rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact max_le (max_le h1 h2) (max_le h3 h4)

/-- For any two ordered intervals, sign-specialized `mulFast` is literally equal to `FixedIv.mul`. -/
theorem mulFast_eq_mul_of_ordered {a b : FixedIv} (ha : IvOrdered a) (hb : IvOrdered b) :
    mulFast a b = FixedIv.mul a b := by
  unfold IvOrdered at ha hb
  unfold mulFast FixedIv.mul
  split_ifs with ha0 hb0 hb1 ha1 hb1' hb0' hb0'' hb1''
  all_goals
    simp only [fdivS_eq_fdivPos, cdivS_eq_cdivPos]
    congr 1
  · exact congrArg (fdivPos · S) (min4_eq le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl))
  · exact congrArg (cdivPos · S) (max4_eq (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl))))
  · exact congrArg (fdivPos · S) (min4_eq le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl))
  · exact congrArg (cdivPos · S) (max4_eq (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl)))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl))))
  · exact congrArg (cdivPos · S) (max4_eq (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl))))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl))))
  · exact congrArg (cdivPos · S) (max4_eq (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl)))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl)))
  · exact congrArg (cdivPos · S) (max4_eq (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl))))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl)))
  · exact congrArg (cdivPos · S) (max4_eq le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl))))
  · exact congrArg (cdivPos · S) (max4_eq (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl))))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl))))
  · exact congrArg (cdivPos · S) (max4_eq le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (Or.inr (Or.inl rfl)))
  · exact congrArg (cdivPos · S) (max4_eq (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl))))
  · exact congrArg (fdivPos · S) (min4_eq (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl))))
  · exact congrArg (cdivPos · S) (max4_eq le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl))
  · refine congrArg (fdivPos · S) ?_
    rcases le_total (a.lo * b.hi) (a.hi * b.lo) with h | h
    · rw [min_eq_left h]
      exact min4_eq (by nlinarith) le_rfl h (by nlinarith) (Or.inr (Or.inl rfl))
    · rw [min_eq_right h]
      exact min4_eq (by nlinarith) h le_rfl (by nlinarith) (Or.inr (Or.inr (Or.inl rfl)))
  · refine congrArg (cdivPos · S) ?_
    rcases le_total (a.lo * b.lo) (a.hi * b.hi) with h | h
    · rw [max_eq_right h]
      exact max4_eq h (by nlinarith) (by nlinarith) le_rfl (Or.inr (Or.inr (Or.inr rfl)))
    · rw [max_eq_left h]
      exact max4_eq le_rfl (by nlinarith) (by nlinarith) h (Or.inl rfl)

/-- For any ordered interval, sign-specialized `sqFast` is literally equal to `FixedIv.sq`. -/
theorem sqFast_eq_sq_of_ordered {a : FixedIv} (ha : IvOrdered a) :
    sqFast a = FixedIv.sq a := by
  rcases a with ⟨lo, hi⟩
  unfold IvOrdered at ha
  dsimp only at ha
  unfold sqFast FixedIv.sq
  dsimp only
  by_cases ha0 : 0 ≤ lo
  · simp only [ha0, ↓reduceIte, fdivS_eq_fdivPos, cdivS_eq_cdivPos]
    by_cases hzero : lo = 0
    · subst hzero
      have hf0 : fdivPos 0 S = 0 := by decide
      have hmax : max 0 (hi * hi) = hi * hi := max_eq_right (by nlinarith)
      simp [ha, hf0, hmax]
    · have hnot : ¬ (lo ≤ 0 && 0 ≤ hi) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [Bool.eq_false_iff.mpr hnot]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmin : min (lo * lo) (hi * hi) = lo * lo := min_eq_left (by nlinarith)
      have hmax : max (lo * lo) (hi * hi) = hi * hi := max_eq_right (by nlinarith)
      rw [hmin, hmax]
  · simp only [ha0, ↓reduceIte]
    by_cases ha1 : hi ≤ 0
    · simp only [ha1, ↓reduceIte, fdivS_eq_fdivPos, cdivS_eq_cdivPos]
      by_cases hzero : hi = 0
      · subst hzero
        have hf0 : fdivPos 0 S = 0 := by decide
        have hmax : max (lo * lo) 0 = lo * lo := max_eq_left (by nlinarith)
        simp [ha, hf0, hmax]
      · have hnot : ¬ (lo ≤ 0 && 0 ≤ hi) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [Bool.eq_false_iff.mpr hnot]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmin : min (lo * lo) (hi * hi) = hi * hi := min_eq_right (by nlinarith)
        have hmax : max (lo * lo) (hi * hi) = lo * lo := max_eq_left (by nlinarith)
        rw [hmin, hmax]
    · simp only [ha1, ↓reduceIte, cdivS_eq_cdivPos]
      have hcond : (lo ≤ 0 && 0 ≤ hi) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp [hcond]

theorem ivOrdered_mul {a b : FixedIv} (_ha : IvOrdered a) (_hb : IvOrdered b) :
    IvOrdered (FixedIv.mul a b) := by
  unfold IvOrdered FixedIv.mul
  dsimp only
  set mn := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  set mx := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hle : mn ≤ mx :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h1 := fdivPos_mul_le mn S S_pos
  have h2 := le_cdivPos_mul mx S S_pos
  nlinarith [S_pos]

theorem ivOrdered_sq {a : FixedIv} (_ha : IvOrdered a) : IvOrdered (FixedIv.sq a) := by
  unfold IvOrdered FixedIv.sq
  dsimp only
  split_ifs with h
  · dsimp only
    have h2 := le_cdivPos_mul (max (a.lo * a.lo) (a.hi * a.hi)) S S_pos
    have hnn : 0 ≤ max (a.lo * a.lo) (a.hi * a.hi) := le_trans (mul_self_nonneg a.lo) (le_max_left _ _)
    nlinarith [S_pos]
  · dsimp only
    have hle : min (a.lo * a.lo) (a.hi * a.hi) ≤ max (a.lo * a.lo) (a.hi * a.hi) :=
      (min_le_left _ _).trans (le_max_left _ _)
    have h1 := fdivPos_mul_le (min (a.lo * a.lo) (a.hi * a.hi)) S S_pos
    have h2 := le_cdivPos_mul (max (a.lo * a.lo) (a.hi * a.hi)) S S_pos
    nlinarith [S_pos]

theorem mulFast_contains {a b : FixedIv} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) :
    (mulFast a b).Contains (x * y) := by
  rw [mulFast_eq_mul_of_ordered (contains_ordered hx) (contains_ordered hy)]
  exact FixedIv.mul_contains hx hy

theorem sqFast_contains {a : FixedIv} {x : ℝ} (hx : a.Contains x) :
    (sqFast a).Contains (x ^ 2) := by
  rw [sqFast_eq_sq_of_ordered (contains_ordered hx)]
  exact FixedIv.sq_contains hx

theorem upperPiRatFast_eq_upperPiRat (num den : Int) :
    upperPiRatFast num den = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat num den := by
  unfold upperPiRatFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat
  rw [mulFast_eq_mul_of_ordered (ivOrdered_ofFrac num den) ivOrdered_pi]

/-! ### Fast Table-Based Point `sin`/`cos` & `arcsin` (Exact Mirror for Frontend `ooo` Checker) -/

def sinHornerAuxFast (x2 : FixedIv) : Nat → FixedIv → FixedIv
  | 0, acc => acc
  | k + 1, acc =>
    let d : Int := Int.ofNat ((2 * k + 2) * (2 * k + 3))
    let term := FixedIv.divPosInt (mulFast acc x2) d
    sinHornerAuxFast x2 k (FixedIv.sub FixedIv.one term)

def cosHornerAuxFast (x2 : FixedIv) : Nat → FixedIv → FixedIv
  | 0, acc => acc
  | k + 1, acc =>
    let d : Int := Int.ofNat ((2 * k + 1) * (2 * k + 2))
    let term := FixedIv.divPosInt (mulFast acc x2) d
    cosHornerAuxFast x2 k (FixedIv.sub FixedIv.one term)

def sinTaylorIvFast (x : FixedIv) : FixedIv :=
  mulFast x (sinHornerAuxFast (sqFast x) 24 FixedIv.one)

def cosTaylorIvFast (x : FixedIv) : FixedIv :=
  cosHornerAuxFast (sqFast x) 24 FixedIv.one

def sinPtRawFast (r : Int) : FixedIv :=
  if -7 * S ≤ r && r ≤ 7 * S then
    let res := sinTaylorIvFast (FixedIv.point r)
    ⟨max (-S) (res.lo - 1), min S (res.hi + 1)⟩
  else
    ⟨-S, S⟩

def cosPtRawFast (r : Int) : FixedIv :=
  if -7 * S ≤ r && r ≤ 7 * S then
    let res := cosTaylorIvFast (FixedIv.point r)
    ⟨max (-S) (res.lo - 1), min S (res.hi + 1)⟩
  else
    ⟨-S, S⟩

private theorem sinHornerAuxFast_eq (x2 : FixedIv) (hx2 : IvOrdered x2) :
    ∀ (k : Nat) (acc : FixedIv), IvOrdered acc →
      sinHornerAuxFast x2 k acc = FixedIv.sinHornerAux x2 k acc
  | 0, _, _ => rfl
  | k + 1, acc, hacc => by
    unfold sinHornerAuxFast FixedIv.sinHornerAux
    rw [mulFast_eq_mul_of_ordered hacc hx2]
    have hd : (0 : Int) < Int.ofNat ((2 * k + 2) * (2 * k + 3)) := by
      rw [Int.ofNat_eq_natCast]; positivity
    exact sinHornerAuxFast_eq x2 hx2 k _
      (ivOrdered_sub ivOrdered_one (ivOrdered_divPosInt (ivOrdered_mul hacc hx2) hd))

private theorem cosHornerAuxFast_eq (x2 : FixedIv) (hx2 : IvOrdered x2) :
    ∀ (k : Nat) (acc : FixedIv), IvOrdered acc →
      cosHornerAuxFast x2 k acc = FixedIv.cosHornerAux x2 k acc
  | 0, _, _ => rfl
  | k + 1, acc, hacc => by
    unfold cosHornerAuxFast FixedIv.cosHornerAux
    rw [mulFast_eq_mul_of_ordered hacc hx2]
    have hd : (0 : Int) < Int.ofNat ((2 * k + 1) * (2 * k + 2)) := by
      rw [Int.ofNat_eq_natCast]; positivity
    exact cosHornerAuxFast_eq x2 hx2 k _
      (ivOrdered_sub ivOrdered_one (ivOrdered_divPosInt (ivOrdered_mul hacc hx2) hd))

private theorem sinHornerAux_ordered (x2 : FixedIv) (hx2 : IvOrdered x2) :
    ∀ (k : Nat) (acc : FixedIv), IvOrdered acc → IvOrdered (FixedIv.sinHornerAux x2 k acc)
  | 0, _, hacc => hacc
  | k + 1, acc, hacc => by
    unfold FixedIv.sinHornerAux
    have hd : (0 : Int) < (((2 * k + 2) * (2 * k + 3) : Nat) : Int) := by positivity
    exact sinHornerAux_ordered x2 hx2 k _
      (ivOrdered_sub ivOrdered_one (ivOrdered_divPosInt (ivOrdered_mul hacc hx2) hd))

theorem sinPtRawFast_eq (r : Int) : sinPtRawFast r = FixedIv.sinPtRaw r := by
  unfold sinPtRawFast FixedIv.sinPtRaw
  split_ifs with h
  · unfold sinTaylorIvFast FixedIv.sinTaylorIv
    have hpt := ivOrdered_point r
    have hsq := ivOrdered_sq hpt
    rw [sqFast_eq_sq_of_ordered hpt, sinHornerAuxFast_eq _ hsq 24 _ ivOrdered_one,
      mulFast_eq_mul_of_ordered hpt (sinHornerAux_ordered _ hsq 24 _ ivOrdered_one)]
  · rfl

theorem cosPtRawFast_eq (r : Int) : cosPtRawFast r = FixedIv.cosPtRaw r := by
  unfold cosPtRawFast FixedIv.cosPtRaw
  split_ifs with h
  · unfold cosTaylorIvFast FixedIv.cosTaylorIv
    have hpt := ivOrdered_point r
    have hsq := ivOrdered_sq hpt
    rw [sqFast_eq_sq_of_ordered hpt, cosHornerAuxFast_eq _ hsq 24 _ ivOrdered_one]
  · rfl

def trigStep : Int := fdivPos (2 * piHi) 512

def buildTrigTabAux : Nat → Nat → Array (FixedIv × FixedIv) → Array (FixedIv × FixedIv)
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let r : Int := Int.ofNat k * trigStep
    buildTrigTabAux rem (k + 1) (acc.push (sinPtRawFast r, cosPtRawFast r))

def trigTab : Array (FixedIv × FixedIv) :=
  buildTrigTabAux 514 0 (Array.emptyWithCapacity 514)

def sinCosPtFastPos (r : Int) : FixedIv × FixedIv :=
  let halfStep := fdivPos trigStep 2
  let k := (fdivPos (r + halfStep) trigStep).toNat
  if hk : k < trigTab.size then
    let (sk, ck) := trigTab[k]
    let h := r - Int.ofNat k * trigStep
    if h == 0 then
      (sk, ck)
    else if -trigStep ≤ h && h ≤ trigStep then
      let hIv := FixedIv.point h
      let h2 := sqFast hIv
      let t3s := FixedIv.sub FixedIv.one (FixedIv.divPosInt h2 42)
      let t2s := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t3s h2) 20)
      let t1s := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t2s h2) 6)
      let sh0 := mulFast hIv t1s
      let sh : FixedIv := ⟨max (-S) (sh0.lo - 1), min S (sh0.hi + 1)⟩
      let t3c := FixedIv.sub FixedIv.one (FixedIv.divPosInt h2 30)
      let t2c := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t3c h2) 12)
      let ch0 := FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast t2c h2) 2)
      let ch : FixedIv := ⟨max (-S) (ch0.lo - 1), min S (ch0.hi + 1)⟩
      let sRes := FixedIv.add (mulFast sk ch) (mulFast ck sh)
      let cRes := FixedIv.sub (mulFast ck ch) (mulFast sk sh)
      (⟨max (-S) sRes.lo, min S sRes.hi⟩, ⟨max (-S) cRes.lo, min S cRes.hi⟩)
    else
      (sinPtRawFast r, cosPtRawFast r)
  else
    (sinPtRawFast r, cosPtRawFast r)

@[inline] def sinCosPtFast (r : Int) : FixedIv × FixedIv :=
  if 0 ≤ r && r ≤ 2 * piHi then sinCosPtFastPos r
  else if -2 * piHi ≤ r && r < 0 then
    let (sp, cp) := sinCosPtFastPos (-r)
    (FixedIv.neg sp, cp)
  else
    (sinPtRawFast r, cosPtRawFast r)

def certAsinLoFast (y lo : Int) : Bool :=
  lo == -halfPiHi || (-halfPiLo ≤ lo && lo ≤ halfPiLo && (sinCosPtFast lo).1.hi ≤ y)

def certAsinHiFast (y hi : Int) : Bool :=
  hi == halfPiHi || (-halfPiLo ≤ hi && hi ≤ halfPiLo && y ≤ (sinCosPtFast hi).1.lo)

def bisectBracketFast (certLo certHi : Int → Bool) : Nat → Int → Int → Int × Int
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    if hi - lo ≤ 1 then (lo, hi)
    else
      let m := fdivPos (lo + hi) 2
      if certLo m then bisectBracketFast certLo certHi n m hi
      else if certHi m then bisectBracketFast certLo certHi n lo m
      else (lo, hi)

def tryMarginsFast (certLo certHi : Int → Bool) (est loDom hiDom : Int) :
    List Int → Option (Int × Int)
  | [] => none
  | m :: ms =>
    let lo := max loDom (est - m)
    let hi := min hiDom (est + m)
    if certLo lo && certHi hi then some (lo, hi)
    else tryMarginsFast certLo certHi est loDom hiDom ms

def newtonAsinFast (y : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
    let tc := max (-halfPiLo) (min halfPiLo t)
    let (sv, cv) := sinCosPtFast tc
    let sm := fdivPos (sv.lo + sv.hi) 2
    let cm := fdivPos (cv.lo + cv.hi) 2
    if cm ≤ 1024 then tc
    else
      let dt := fdivPos ((y - sm) * S) cm
      newtonAsinFast y n (max (-halfPiLo) (min halfPiLo (tc + dt)))

def findAsinBracketFast (y : Int) : Int × Int :=
  if y ≤ -S then (-halfPiHi, -halfPiLo)
  else if S ≤ y then (halfPiLo, halfPiHi)
  else if y == 0 then (0, 0)
  else
    let init :=
      if y > 0 && S - y < S / 10 then
        let d := Int.ofNat (Nat.sqrt ((2 * (S - y).toNat) <<< 64))
        max 0 (halfPiLo - d)
      else if y < 0 && S + y < S / 10 then
        let d := Int.ofNat (Nat.sqrt ((2 * (S + y).toNat) <<< 64))
        min 0 (-halfPiLo + d)
      else
        y
    let est := newtonAsinFast y 5 init
    match tryMarginsFast (certAsinLoFast y) (certAsinHiFast y) est (-halfPiHi) halfPiHi
            [16, 256, 4096, 65536] with
    | some p => p
    | none => bisectBracketFast (certAsinLoFast y) (certAsinHiFast y) 68 (-halfPiHi) halfPiHi

def asinPtRawFast (y : Int) : FixedIv :=
  let (lo, hi) := findAsinBracketFast y
  if certAsinLoFast y lo && certAsinHiFast y hi then ⟨lo, hi⟩
  else ⟨-halfPiHi, halfPiHi⟩

def asinFast (a : FixedIv) : Option FixedIv :=
  if a.lo < -S || S < a.hi || a.hi < a.lo then
    none
  else if a.lo == a.hi then
    some (asinPtRawFast a.lo)
  else
    some ⟨(asinPtRawFast a.lo).lo, (asinPtRawFast a.hi).hi⟩

/-! #### Pure Real Soundness of `sinCosPtFast` and `asinFast` -/

private theorem cos_ge_deg2 (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u hu
    let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
    have hdg : ∀ x, HasDerivAt g (x - Real.sin x) x := fun x =>
      ((Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdg x).deriv]; exact sub_nonneg.mpr (Real.sin_le (interior_subset hx).1))
    have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · simpa [Real.cos_neg] using hpos (-t) (by linarith)

private theorem sin_ge_deg3 {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hdg : ∀ x, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2)) x := fun x =>
    ((Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_ge_deg2 x])
  have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

private theorem cos_le_deg4 (t : ℝ) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hpos : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    intro u hu
    let g : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
    have hdg : ∀ x, HasDerivAt g (Real.sin x - (x - x ^ 3 / 6)) x := fun x =>
      ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdg x).deriv]; linarith [sin_ge_deg3 (interior_subset hx).1])
    have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-t) ^ 2 = t ^ 2 := by ring
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    linarith

private theorem sin_le_deg5 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let g : ℝ → ℝ := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
  have hdg : ∀ x, HasDerivAt g ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x =>
    ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_le_deg4 x])
  have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

private theorem cos_ge_deg6 (t : ℝ) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
    intro u hu
    let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
    have hdg : ∀ x, HasDerivAt g ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := fun x =>
      ((Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))).congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdg x).deriv]; linarith [sin_le_deg5 (interior_subset hx).1])
    have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-t) ^ 2 = t ^ 2 := by ring
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    have h6 : (-t) ^ 6 = t ^ 6 := by ring
    linarith

private theorem sin_ge_deg7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
  have hdg : ∀ x, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) x := fun x =>
    ((Real.hasDerivAt_sin x).sub
      ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_ge_deg6 x])
  have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

private theorem cos_le_deg8 (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have hpos : ∀ u : ℝ, 0 ≤ u →
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
    intro u hu
    let g : ℝ → ℝ := fun x =>
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x
    have hdg : ∀ x, HasDerivAt g (Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) x :=
      fun x =>
        ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdg x).deriv]; linarith [sin_ge_deg7 (interior_subset hx).1])
    have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp [g] at h0; simp at h0; linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (by linarith)
    rw [Real.cos_neg] at h
    have h2 : (-t) ^ 2 = t ^ 2 := by ring
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    have h6 : (-t) ^ 6 = t ^ 6 := by ring
    have h8 : (-t) ^ 8 = t ^ 8 := by ring
    linarith

private theorem sin_le_deg9 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  let g : ℝ → ℝ := fun x =>
    (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x
  have hdg : ∀ x, HasDerivAt g
      ((1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x) x := fun x =>
    ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
      ((hasDerivAt_pow 9 x).div_const 362880)).sub (Real.hasDerivAt_sin x)).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt)
    (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hdg x).deriv]; linarith [cos_le_deg8 x])
  have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0; simp at h0; linarith

private theorem clampUnit_contains {a : FixedIv} {x : ℝ}
    (hx : a.Contains x) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    (FixedIv.mk (max (-S) a.lo) (min S a.hi)).Contains x := by
  have h1 : (-S : ℝ) / (S : ℝ) ≤ x := by
    rw [neg_div, div_self S_ne_zero_real]; exact hlo
  have h2 : x ≤ (S : ℝ) / (S : ℝ) := by
    rw [div_self S_ne_zero_real]; exact hhi
  constructor
  · change ((max (-S) a.lo : Int) : ℝ) / (S : ℝ) ≤ x
    rcases max_choice (-S) a.lo with h | h
    · rw [h]; simpa using h1
    · rw [h]; exact hx.1
  · change x ≤ ((min S a.hi : Int) : ℝ) / (S : ℝ)
    rcases min_choice S a.hi with h | h
    · rw [h]; simpa using h2
    · rw [h]; exact hx.2

private theorem buildTrigTabAux_sound (rem k : Nat) (acc : Array (FixedIv × FixedIv))
    (hacc_sz : acc.size = k)
    (hacc : ∀ (i : Nat) (hi : i < acc.size),
      (acc[i]).1.Contains (Real.sin (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ))) ∧
      (acc[i]).2.Contains (Real.cos (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ)))) :
    ∀ (i : Nat) (hi : i < (buildTrigTabAux rem k acc).size),
      ((buildTrigTabAux rem k acc)[i]).1.Contains
        (Real.sin (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ))) ∧
      ((buildTrigTabAux rem k acc)[i]).2.Contains
        (Real.cos (((Int.ofNat i * trigStep : Int) : ℝ) / (S : ℝ))) := by
  induction rem generalizing k acc with
  | zero => exact hacc
  | succ rem ih =>
    unfold buildTrigTabAux
    apply ih (k + 1) _ (by simp [hacc_sz])
    intro i hi
    simp only [Array.size_push] at hi
    by_cases hlt : i < acc.size
    · rw [Array.getElem_push_lt hlt]; exact hacc i hlt
    · have heq : i = acc.size := by omega
      subst heq
      rw [Array.getElem_push_eq, hacc_sz, sinPtRawFast_eq, cosPtRawFast_eq]
      exact ⟨FixedIv.sinPtRaw_contains _, FixedIv.cosPtRaw_contains _⟩

private theorem trigTab_sound (k : Nat) (hk : k < trigTab.size) :
    (trigTab[k]).1.Contains (Real.sin (((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ))) ∧
    (trigTab[k]).2.Contains (Real.cos (((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ))) := by
  unfold trigTab
  exact buildTrigTabAux_sound 514 0 _ (by simp) (fun _ h => by simp at h) k hk

private theorem sinCosPtFastPos_contains (r : Int) :
    (sinCosPtFastPos r).1.Contains (Real.sin ((r : ℝ) / (S : ℝ))) ∧
    (sinCosPtFastPos r).2.Contains (Real.cos ((r : ℝ) / (S : ℝ))) := by
  dsimp only [sinCosPtFastPos]
  set k := (fdivPos (r + fdivPos trigStep 2) trigStep).toNat
  by_cases hk : k < trigTab.size
  · simp only [hk, ↓reduceDIte]
    have htab := trigTab_sound k hk
    rcases htk : trigTab[k] with ⟨sk, ck⟩
    rw [htk] at htab
    set h : Int := r - Int.ofNat k * trigStep
    by_cases h0 : (h == 0) = true
    · simp only [h0, ↓reduceIte]
      have hr : r = Int.ofNat k * trigStep := by
        have : r - Int.ofNat k * trigStep = 0 := beq_iff_eq.mp h0
        omega
      have harg : (r : ℝ) / (S : ℝ) = ((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ) := by rw [hr]
      rw [harg]; exact htab
    · rw [Bool.eq_false_iff.mpr h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hstep : (-trigStep ≤ h && h ≤ trigStep) = true
      · simp only [hstep, ↓reduceIte]
        set t : ℝ := (h : ℝ) / (S : ℝ)
        set xk : ℝ := ((Int.ofNat k * trigStep : Int) : ℝ) / (S : ℝ)
        have hsplit : (r : ℝ) / (S : ℝ) = xk + t := by
          dsimp only [xk, t, h]; push_cast; ring
        have hstep' : -trigStep ≤ h ∧ h ≤ trigStep := by
          rcases Bool.and_eq_true_iff.mp hstep with ⟨h1, h2⟩
          exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
        have ht_abs : |t| ≤ (13 : ℝ) / 1000 := by
          have hts : (trigStep : ℝ) / (S : ℝ) ≤ (13 : ℝ) / 1000 := by
            norm_num [trigStep, fdivPos, piHi, S]
          rw [abs_le]
          have h1 : (-(trigStep : ℝ)) / (S : ℝ) ≤ t := by
            dsimp only [t]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hstep'.1) S_pos_real.le
          have h2 : t ≤ (trigStep : ℝ) / (S : ℝ) := by
            dsimp only [t]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hstep'.2) S_pos_real.le
          rw [neg_div] at h1
          exact ⟨by linarith, by linarith⟩
        have hIv_c : (FixedIv.point h).Contains t := point_contains h
        have h2_c : (sqFast (FixedIv.point h)).Contains (t ^ 2) := sqFast_contains hIv_c
        have hs_poly_c : (mulFast (FixedIv.point h)
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
              (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
                (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 42))
                (sqFast (FixedIv.point h))) 20))
              (sqFast (FixedIv.point h))) 6))).Contains
            (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by
          have hpoly : t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 =
              t * (1 - ((1 - ((1 - t ^ 2 / 42) * t ^ 2) / 20) * t ^ 2) / 6) := by ring
          rw [hpoly]
          exact mulFast_contains hIv_c (sub_contains one_contains (divPosInt_contains (by norm_num)
            (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num)
              (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num) h2_c)) h2_c))) h2_c)))
        have hc_poly_c : (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
              (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 30))
              (sqFast (FixedIv.point h))) 12))
            (sqFast (FixedIv.point h))) 2)).Contains
            (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
          have hpoly : 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 =
              1 - ((1 - ((1 - t ^ 2 / 30) * t ^ 2) / 12) * t ^ 2) / 2 := by ring
          rw [hpoly]
          exact sub_contains one_contains (divPosInt_contains (by norm_num)
            (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num)
              (mulFast_contains (sub_contains one_contains (divPosInt_contains (by norm_num) h2_c)) h2_c))) h2_c))
        have hsh_err : |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)| ≤ 1 / (S : ℝ) := by
          have h9 : |t| ^ 9 / 362880 ≤ 1 / (S : ℝ) := by
            have hpow : |t| ^ 9 ≤ ((13 : ℝ) / 1000) ^ 9 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 9
            have hnum : ((13 : ℝ) / 1000) ^ 9 / 362880 ≤ 1 / (S : ℝ) := by norm_num [S]
            linarith
          by_cases ht0 : 0 ≤ t
          · rw [abs_of_nonneg ht0] at h9
            rw [abs_le]; constructor <;> linarith [sin_ge_deg7 ht0, sin_le_deg9 ht0]
          · have hnt : 0 ≤ -t := by linarith
            rw [abs_of_nonpos (le_of_not_ge ht0)] at h9
            have hlo := sin_ge_deg7 hnt
            have hhi := sin_le_deg9 hnt
            rw [Real.sin_neg] at hlo hhi
            have hodd : (-t) - (-t) ^ 3 / 6 + (-t) ^ 5 / 120 - (-t) ^ 7 / 5040 =
                -(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by ring
            rw [hodd] at hlo hhi
            rw [abs_le]; constructor <;> linarith
        have hch_err : |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)| ≤ 1 / (S : ℝ) := by
          have h8 : t ^ 8 / 40320 ≤ 1 / (S : ℝ) := by
            have hpow : |t| ^ 8 ≤ ((13 : ℝ) / 1000) ^ 8 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 8
            have heq : |t| ^ 8 = t ^ 8 := by
              calc |t| ^ 8 = (|t| ^ 2) ^ 4 := by ring
                _ = (t ^ 2) ^ 4 := by rw [sq_abs]
                _ = t ^ 8 := by ring
            rw [heq] at hpow
            have hnum : ((13 : ℝ) / 1000) ^ 8 / 40320 ≤ 1 / (S : ℝ) := by norm_num [S]
            linarith
          rw [abs_le]; constructor <;> linarith [cos_ge_deg6 t, cos_le_deg8 t]
        generalize mulFast (FixedIv.point h)
          (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
              (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 42))
              (sqFast (FixedIv.point h))) 20))
            (sqFast (FixedIv.point h))) 6)) = sh0 at hs_poly_c ⊢
        generalize FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
          (FixedIv.sub FixedIv.one (FixedIv.divPosInt (mulFast
            (FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast (FixedIv.point h)) 30))
            (sqFast (FixedIv.point h))) 12))
          (sqFast (FixedIv.point h))) 2) = ch0 at hc_poly_c ⊢
        have hsh_c : (FixedIv.mk (max (-S) (sh0.lo - 1)) (min S (sh0.hi + 1))).Contains (Real.sin t) := by
          have hpad : (FixedIv.mk (sh0.lo - 1) (sh0.hi + 1)).Contains (Real.sin t) := by
            constructor
            · push_cast; rw [sub_div]; linarith [hs_poly_c.1, (abs_le.mp hsh_err).1]
            · push_cast; rw [add_div]; linarith [hs_poly_c.2, (abs_le.mp hsh_err).2]
          exact clampUnit_contains hpad (Real.neg_one_le_sin t) (Real.sin_le_one t)
        have hch_c : (FixedIv.mk (max (-S) (ch0.lo - 1)) (min S (ch0.hi + 1))).Contains (Real.cos t) := by
          have hpad : (FixedIv.mk (ch0.lo - 1) (ch0.hi + 1)).Contains (Real.cos t) := by
            constructor
            · push_cast; rw [sub_div]; linarith [hc_poly_c.1, (abs_le.mp hch_err).1]
            · push_cast; rw [add_div]; linarith [hc_poly_c.2, (abs_le.mp hch_err).2]
          exact clampUnit_contains hpad (Real.neg_one_le_cos t) (Real.cos_le_one t)
        generalize (FixedIv.mk (max (-S) (sh0.lo - 1)) (min S (sh0.hi + 1))) = sh at hsh_c ⊢
        generalize (FixedIv.mk (max (-S) (ch0.lo - 1)) (min S (ch0.hi + 1))) = ch at hch_c ⊢
        rw [hsplit, Real.sin_add, Real.cos_add]
        exact ⟨clampUnit_contains (add_contains (mulFast_contains htab.1 hch_c) (mulFast_contains htab.2 hsh_c))
                (Real.neg_one_le_sin (xk + t) |>.trans_eq (Real.sin_add xk t))
                ((Real.sin_add xk t).symm ▸ Real.sin_le_one (xk + t)),
          clampUnit_contains (sub_contains (mulFast_contains htab.2 hch_c) (mulFast_contains htab.1 hsh_c))
                (Real.neg_one_le_cos (xk + t) |>.trans_eq (Real.cos_add xk t))
                ((Real.cos_add xk t).symm ▸ Real.cos_le_one (xk + t))⟩
      · rw [Bool.eq_false_iff.mpr hstep]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sinPtRawFast_eq, cosPtRawFast_eq]
        exact ⟨FixedIv.sinPtRaw_contains r, FixedIv.cosPtRaw_contains r⟩
  · simp only [hk, ↓reduceDIte]
    rw [sinPtRawFast_eq, cosPtRawFast_eq]
    exact ⟨FixedIv.sinPtRaw_contains r, FixedIv.cosPtRaw_contains r⟩

theorem sinCosPtFast_contains (r : Int) :
    (sinCosPtFast r).1.Contains (Real.sin ((r : ℝ) / (S : ℝ))) ∧
    (sinCosPtFast r).2.Contains (Real.cos ((r : ℝ) / (S : ℝ))) := by
  unfold sinCosPtFast
  split_ifs with hpos hneg
  · exact sinCosPtFastPos_contains r
  · have h := sinCosPtFastPos_contains (-r)
    rcases hpt : sinCosPtFastPos (-r) with ⟨sp, cp⟩
    rw [hpt] at h
    have hdiv : ((-r : Int) : ℝ) / (S : ℝ) = -((r : ℝ) / (S : ℝ)) := by push_cast; ring
    rw [hdiv, Real.sin_neg, Real.cos_neg] at h
    have h1 := neg_contains h.1
    rw [neg_neg] at h1
    exact ⟨h1, h.2⟩
  · rw [sinPtRawFast_eq, cosPtRawFast_eq]
    exact ⟨FixedIv.sinPtRaw_contains r, FixedIv.cosPtRaw_contains r⟩

private theorem le_arcsin_of_sin_le {t y : ℝ}
    (ht0 : -(Real.pi / 2) ≤ t) (ht1 : t ≤ Real.pi / 2) (h : Real.sin t ≤ y) :
    t ≤ Real.arcsin y := by
  have h1 := Real.arcsin_le_arcsin h
  rwa [Real.arcsin_sin ht0 ht1] at h1

private theorem arcsin_le_of_le_sin {t y : ℝ}
    (ht0 : -(Real.pi / 2) ≤ t) (ht1 : t ≤ Real.pi / 2) (h : y ≤ Real.sin t) :
    Real.arcsin y ≤ t := by
  have h1 := Real.arcsin_le_arcsin h
  rwa [Real.arcsin_sin ht0 ht1] at h1

private theorem certAsinLoFast_sound {y lo : Int} {x : ℝ}
    (h : certAsinLoFast y lo = true) (hxy : (y : ℝ) / (S : ℝ) ≤ x) :
    (lo : ℝ) / (S : ℝ) ≤ Real.arcsin x := by
  unfold certAsinLoFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hlo : lo = -halfPiHi := beq_iff_eq.mp heq
    subst hlo
    have hhp : Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) := FixedIv.halfPi_contains.2
    have hcast : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by push_cast; ring
    linarith [Real.neg_pi_div_two_le_arcsin x]
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hrng, hs⟩
    rcases Bool.and_eq_true_iff.mp hrng with ⟨h0, h1⟩
    have hlo0 : -(Real.pi / 2) ≤ (lo : ℝ) / (S : ℝ) := by
      have h0' : -((halfPiLo : ℝ) / (S : ℝ)) ≤ (lo : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        have h0R : -(halfPiLo : ℝ) ≤ (lo : ℝ) := by exact_mod_cast of_decide_eq_true h0
        exact div_le_div_of_nonneg_right h0R S_pos_real.le
      have hhp : (halfPiLo : ℝ) / (S : ℝ) ≤ Real.pi / 2 := FixedIv.halfPi_contains.1
      linarith
    have hlo1 : (lo : ℝ) / (S : ℝ) ≤ Real.pi / 2 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true h1) S_pos_real.le)
        FixedIv.halfPi_contains.1
    have hsin : Real.sin ((lo : ℝ) / (S : ℝ)) ≤ x := by
      have hs' : ((sinCosPtFast lo).1.hi : ℝ) / (S : ℝ) ≤ (y : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hs) S_pos_real.le
      exact le_trans (sinCosPtFast_contains lo).1.2 (hs'.trans hxy)
    exact le_arcsin_of_sin_le hlo0 hlo1 hsin

private theorem certAsinHiFast_sound {y hi : Int} {x : ℝ}
    (h : certAsinHiFast y hi = true) (hxy : x ≤ (y : ℝ) / (S : ℝ)) :
    Real.arcsin x ≤ (hi : ℝ) / (S : ℝ) := by
  unfold certAsinHiFast at h
  rcases Bool.or_eq_true_iff.mp h with heq | hcond
  · have hhi : hi = halfPiHi := beq_iff_eq.mp heq
    subst hhi
    exact (Real.arcsin_le_pi_div_two x).trans FixedIv.halfPi_contains.2
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hrng, hs⟩
    rcases Bool.and_eq_true_iff.mp hrng with ⟨h0, h1⟩
    have hhi0 : -(Real.pi / 2) ≤ (hi : ℝ) / (S : ℝ) := by
      have h0' : -((halfPiLo : ℝ) / (S : ℝ)) ≤ (hi : ℝ) / (S : ℝ) := by
        rw [← neg_div]
        have h0R : -(halfPiLo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast of_decide_eq_true h0
        exact div_le_div_of_nonneg_right h0R S_pos_real.le
      have hhp : (halfPiLo : ℝ) / (S : ℝ) ≤ Real.pi / 2 := FixedIv.halfPi_contains.1
      linarith
    have hhi1 : (hi : ℝ) / (S : ℝ) ≤ Real.pi / 2 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true h1) S_pos_real.le)
        FixedIv.halfPi_contains.1
    have hsin : x ≤ Real.sin ((hi : ℝ) / (S : ℝ)) := by
      have hs' : (y : ℝ) / (S : ℝ) ≤ ((sinCosPtFast hi).1.lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hs) S_pos_real.le
      exact (hxy.trans hs').trans (sinCosPtFast_contains hi).1.1
    exact arcsin_le_of_le_sin hhi0 hhi1 hsin

private theorem asinPtRawFast_contains (y : Int) :
    (asinPtRawFast y).Contains (Real.arcsin ((y : ℝ) / (S : ℝ))) := by
  unfold asinPtRawFast
  dsimp only
  split_ifs with h
  · rcases Bool.and_eq_true_iff.mp h with ⟨hlo, hhi⟩
    exact ⟨certAsinLoFast_sound hlo le_rfl, certAsinHiFast_sound hhi le_rfl⟩
  · constructor
    · dsimp only
      have hhp : Real.pi / 2 ≤ (halfPiHi : ℝ) / (S : ℝ) := FixedIv.halfPi_contains.2
      have hcast : ((-halfPiHi : Int) : ℝ) / (S : ℝ) = -((halfPiHi : ℝ) / (S : ℝ)) := by push_cast; ring
      linarith [Real.neg_pi_div_two_le_arcsin ((y : ℝ) / (S : ℝ))]
    · exact (Real.arcsin_le_pi_div_two _).trans FixedIv.halfPi_contains.2

theorem asinFast_contains {a r : FixedIv} {x : ℝ}
    (hx : a.Contains x) (h : asinFast a = some r) :
    r.Contains (Real.arcsin x) := by
  unfold asinFast at h
  by_cases hbad : (a.lo < -S || S < a.hi || a.hi < a.lo) = true
  · simp [hbad] at h
  · rw [Bool.eq_false_iff.mpr hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : (a.lo == a.hi) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hEq : a.lo = a.hi := beq_iff_eq.mp heq
      have hx2 := hx.2; rw [← hEq] at hx2
      have hx_eq : x = (a.lo : ℝ) / (S : ℝ) := le_antisymm hx2 hx.1
      rw [hx_eq]; exact asinPtRawFast_contains a.lo
    · rw [Bool.eq_false_iff.mpr heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨(asinPtRawFast_contains a.lo).1.trans (Real.arcsin_le_arcsin hx.1),
        (Real.arcsin_le_arcsin hx.2).trans (asinPtRawFast_contains a.hi).2⟩

/-! ## Section 3: One-Deep Radial-Slab Ring Decoder & Checker Bridge (`OneDeepRing`) -/

def sumIndexedBoundsAux (bounds : Array Int) (terms : Array (Nat × Nat)) (i : Nat) (acc : Int) :
    Option Int :=
  if h : i < terms.size then
    let (idx, mult) := terms[i]
    if mult == 0 || bounds.size ≤ idx then none
    else sumIndexedBoundsAux bounds terms (i + 1) (acc + Int.ofNat mult * bounds.getD idx 0)
  else some acc
termination_by terms.size - i

@[inline] def sumIndexedBoundsFast (bounds : Array Int) (terms : Array (Nat × Nat)) : Option Int :=
  sumIndexedBoundsAux bounds terms 0 0

def sumScaledFracsAux (den : Int) (terms : Array (Int × Int)) (i : Nat) (acc : FixedIv) : FixedIv :=
  if h : i < terms.size then
    let (cf, num) := terms[i]
    let term := FixedIv.scaleInt cf (FixedIv.ofFrac num den)
    sumScaledFracsAux den terms (i + 1) (FixedIv.add acc term)
  else acc
termination_by terms.size - i

@[inline] def sumScaledFracsFast (den : Int) (terms : Array (Int × Int)) : FixedIv :=
  sumScaledFracsAux den terms 0 FixedIv.zero

def sumScaledPiFracsAux (den : Int) (terms : Array (Int × Int)) (i : Nat) (acc : FixedIv) : FixedIv :=
  if h : i < terms.size then
    let (cf, num) := terms[i]
    let term := FixedIv.scaleInt cf (mulFast FixedIv.pi (FixedIv.ofFrac num den))
    sumScaledPiFracsAux den terms (i + 1) (FixedIv.add acc term)
  else acc
termination_by terms.size - i

@[inline] def sumScaledPiFracsFast (den : Int) (terms : Array (Int × Int)) : FixedIv :=
  sumScaledPiFracsAux den terms 0 FixedIv.zero

def eqmFactorIvFast (qNum qDen muM den : Int) : FixedIv :=
  let qIv := FixedIv.ofFrac qNum qDen
  let s0Iv := FixedIv.sub (FixedIv.ofInt 7) qIv
  let bracket := FixedIv.sub FixedIv.one (FixedIv.divPosInt (sqFast s0Iv) 4)
  mulFast (FixedIv.ofFrac muM den) bracket

def checkD1TransitionFast (qNum qDen : Int) (cert : D1RingLeafCert) (tr : D1Transition) : Bool :=
  match sumIndexedBoundsFast cert.faceBounds tr.faceTerms,
        sumIndexedBoundsFast cert.bndBounds tr.bndTerms with
  | some fHi, some bHi =>
    let dualIv := sumScaledFracsFast cert.den tr.dualTerms
    let piIv := sumScaledFracsFast cert.denPi tr.piTerms
    let angIv := sumScaledPiFracsFast cert.den tr.piAngleTerms
    let eqmIv :=
      if tr.nEq == 0 then FixedIv.zero
      else FixedIv.scaleInt (Int.ofNat tr.nEq) (eqmFactorIvFast qNum qDen cert.muM cert.den)
    let linIv := FixedIv.add (FixedIv.add (FixedIv.add dualIv piIv) angIv) eqmIv
    fHi + bHi + linIv.hi ≤ 0
  | _, _ => false

def evalD1ObjectiveIvFast (cert : D1RingLeafCert) (c1 c2 : Nat) : FixedIv :=
  let tH := FixedIv.scaleInt (Int.ofNat cert.k) (FixedIv.ofFrac cert.hCyc cert.denPi)
  let tB := FixedIv.scaleInt (Int.ofNat cert.B) (FixedIv.ofFrac cert.muB cert.denPi)
  let t1 := FixedIv.scaleInt (Int.ofNat c1) (FixedIv.ofFrac cert.mu1 cert.den)
  let t2 := FixedIv.scaleInt (Int.ofNat c2) (FixedIv.ofFrac cert.mu2 cert.den)
  let t0 := if cert.hasZeroFan then FixedIv.ofFrac cert.mu0 cert.den else FixedIv.zero
  let tT3 := if cert.gTMode == .tge3 then FixedIv.ofFrac cert.muT3 cert.den else FixedIv.zero
  let tR0 := FixedIv.scaleInt (r0ModeCoeff cert.r0Mode) (FixedIv.ofFrac cert.muR0 cert.den)
  let tAng := FixedIv.scaleInt 2
    (mulFast FixedIv.pi
      (FixedIv.add (FixedIv.ofFrac cert.L cert.den) (FixedIv.ofFrac cert.pZ cert.den)))
  FixedIv.sub
    (FixedIv.sub
      (FixedIv.sub
        (FixedIv.sub (FixedIv.add (FixedIv.add (FixedIv.add tH tB) t1) t2) t0)
        tT3)
      tR0)
    tAng

@[noinline] def checkD1RingLeafFast (qNum qDen : Int) (cert : D1RingLeafCert) : Bool :=
  0 < qDen && 4 * qDen < qNum &&
  0 < cert.den && 0 < cert.denPi &&
  1 ≤ cert.B && 1 ≤ cert.k &&
  cert.slab.lo ≤ cert.slab.hi &&
  cert.B + cert.k + 1 ≤ cert.nTarget &&
  let so := cert.nTarget - 1 - cert.B - cert.k
  cert.h ≤ so && so ≤ 2 * cert.h && cert.h ≤ cert.k &&
  let c1 := 2 * cert.h - so
  let c2 := so - cert.h
  (cert.gTMode == .all || 0 < c1) &&
  (cert.c2Mode == .all || c2 == 1) &&
  (cert.c2Side == .all || c2 == 1) &&
  (cert.r0Mode == .all || (cert.c2Mode == .m00 && cert.hasZeroFan && 3 ≤ cert.k && c2 == 1)) &&
  0 ≤ cert.L && 0 ≤ cert.muM &&
  (if cert.hasZeroFan then 0 ≤ cert.mu0 else cert.mu0 == 0) &&
  (if cert.gTMode == .tge3 then 0 ≤ cert.muT3 else cert.muT3 == 0) &&
  (match cert.r0Mode with
   | .all => cert.muR0 == 0
   | .eq2 => true
   | .ge3 => 0 ≤ cert.muR0) &&
  allArray cert.transitions (checkD1TransitionFast qNum qDen cert) &&
  (evalD1ObjectiveIvFast cert c1 c2).hi < 0

@[noinline] def checkD1SlabPartitionFast (qNum qDen sLo sHi : Int)
    (leaves : List D1RingLeafCert) : Bool :=
  DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkSlabPartition sLo sHi (leaves.map fun c => c.slab) &&
  leaves.all (checkD1RingLeafFast qNum qDen)

def decodeGTMode (data : Array Int) (pos : Nat) : Option (GTMode × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.tle2, p)
  | some (2, p) => some (.tge3, p)
  | _ => none

def decodeC2Mode (data : Array Int) (pos : Nat) : Option (C2Mode × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.m00, p)
  | some (2, p) => some (.m0p, p)
  | some (3, p) => some (.mp0, p)
  | some (4, p) => some (.mpp, p)
  | _ => none

def decodeR0Mode (data : Array Int) (pos : Nat) : Option (R0Mode × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.eq2, p)
  | some (2, p) => some (.ge3, p)
  | _ => none

def decodeC2Side (data : Array Int) (pos : Nat) : Option (C2Side × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.side2L, p)
  | some (2, p) => some (.side2R, p)
  | _ => none

def decodeD1Transition (data : Array Int) (pos : Nat) : Option (D1Transition × Nat) := do
  let (faceTerms, p) ← readArray readNatPair data pos
  let (bndTerms, p) ← readArray readNatPair data p
  let (dualTerms, p) ← readArray readIntPair data p
  let (piTerms, p) ← readArray readIntPair data p
  let (piAngleTerms, p) ← readArray readIntPair data p
  let (nEq, p) ← readNat data p
  some ({ faceTerms, bndTerms, dualTerms, piTerms, piAngleTerms, nEq }, p)

def decodeD1RingLeafCert (data : Array Int) (pos : Nat) : Option (D1RingLeafCert × Nat) := do
  let (nTarget, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (k, p) ← readNat data p
  let (h, p) ← readNat data p
  let (hasZeroFan, p) ← readBool data p
  let (gTMode, p) ← decodeGTMode data p
  let (c2Mode, p) ← decodeC2Mode data p
  let (r0Mode, p) ← decodeR0Mode data p
  let (c2Side, p) ← decodeC2Side data p
  let (slabLo, p) ← readInt data p
  let (slabHi, p) ← readInt data p
  let (den, p) ← readInt data p
  let (denPi, p) ← readInt data p
  let (L, p) ← readInt data p
  let (pZ, p) ← readInt data p
  let (mu1, p) ← readInt data p
  let (mu2, p) ← readInt data p
  let (mu0, p) ← readInt data p
  let (muM, p) ← readInt data p
  let (muT3, p) ← readInt data p
  let (muR0, p) ← readInt data p
  let (hCyc, p) ← readInt data p
  let (muB, p) ← readInt data p
  let (faceBounds, p) ← readIntArray data p
  let (bndBounds, p) ← readIntArray data p
  let (transitions, p) ← readArray decodeD1Transition data p
  some ({
    nTarget, B, k, h, hasZeroFan, gTMode, c2Mode, r0Mode, c2Side,
    slab := ⟨slabLo, slabHi⟩,
    den, denPi, L, pZ, mu1, mu2, mu0, muM, muT3, muR0, hCyc, muB,
    faceBounds, bndBounds, transitions
  }, p)

def decodeD1SlabPartition (data : Array Int) : Option (List D1RingLeafCert) :=
  match readList decodeD1RingLeafCert data 0 with
  | none => none
  | some (leaves, pos) => if pos == data.size then some leaves else none

@[noinline] def checkD1SlabPartitionFromArray (qNum qDen sLo sHi : Int)
    (data : Array Int) : Bool :=
  match decodeD1SlabPartition data with
  | none => false
  | some leaves => checkD1SlabPartitionFast qNum qDen sLo sHi leaves

def decodeD1RingLeaves (data : Array Int) : Option (List D1RingLeafCert) :=
  match readList decodeD1RingLeafCert data 0 with
  | none => none
  | some (leaves, pos) => if pos == data.size then some leaves else none

@[noinline] def checkD1RingLeavesFromArray (qNum qDen : Int) (data : Array Int) : Bool :=
  match decodeD1RingLeaves data with
  | none => false
  | some leaves => !leaves.isEmpty && leaves.all (checkD1RingLeafFast qNum qDen)

def decodeD1RingLeavesFromPayload (payload : CompactStream.Payload) :
    Option (List D1RingLeafCert) :=
  payload.decode >>= decodeD1RingLeaves

def checkD1RingLeavesFromPayload (qNum qDen : Int) (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkD1RingLeavesFromArray qNum qDen data

def decodeD1SlabPartitionFromPayload (payload : CompactStream.Payload) :
    Option (List D1RingLeafCert) :=
  payload.decode >>= decodeD1SlabPartition

def checkD1SlabPartitionFromPayload (qNum qDen sLo sHi : Int)
    (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkD1SlabPartitionFromArray qNum qDen sLo sHi data

/-! ### Exact One-Deep Ring Equivalence & Soundness Theorems -/

private theorem fixedIv_add_assoc (a b c : FixedIv) :
    FixedIv.add (FixedIv.add a b) c = FixedIv.add a (FixedIv.add b c) := by
  cases a; cases b; cases c
  simp only [FixedIv.add, FixedIv.mk.injEq]
  exact ⟨Int.add_assoc _ _ _, Int.add_assoc _ _ _⟩

private theorem fixedIv_zero_add (a : FixedIv) : FixedIv.add FixedIv.zero a = a := by
  cases a; simp [FixedIv.add, FixedIv.zero]

private theorem fixedIv_add_zero (a : FixedIv) : FixedIv.add a FixedIv.zero = a := by
  cases a; simp [FixedIv.add, FixedIv.zero]

private theorem sumIndexedBoundsAux_eq (bounds : Array Int) (terms : Array (Nat × Nat))
    (i : Nat) (acc : Int) :
    sumIndexedBoundsAux bounds terms i acc =
      (DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumIndexedBounds bounds (terms.toList.drop i)).map (acc + ·) := by
  induction hn : terms.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < terms.size) := by omega
    have hdrop : terms.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [sumIndexedBoundsAux]
    simp [hge, hdrop, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumIndexedBounds]
  | succ k ih =>
    have hlt : i < terms.size := by omega
    have hltL : i < terms.toList.length := by simpa using hlt
    have hdrop : terms.toList.drop i = terms[i] :: terms.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hltL]
      simp [Array.getElem_toList]
    rw [sumIndexedBoundsAux]
    simp only [hlt, ↓reduceDIte, hdrop]
    rcases hti : terms[i] with ⟨idx, mult⟩
    dsimp only [DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumIndexedBounds]
    by_cases hbad : (mult == 0 || bounds.size ≤ idx) = true
    · simp [hbad]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (acc + Int.ofNat mult * bounds.getD idx 0) (by omega)]
      cases DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumIndexedBounds bounds (terms.toList.drop (i + 1)) with
      | none => rfl
      | some s =>
        simp only [Option.map_some, Option.some.injEq, Int.ofNat_eq_natCast]
        omega

theorem sumIndexedBoundsFast_eq (bounds : Array Int) (terms : Array (Nat × Nat)) :
    sumIndexedBoundsFast bounds terms = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumIndexedBounds bounds terms.toList := by
  unfold sumIndexedBoundsFast
  rw [sumIndexedBoundsAux_eq]
  simp only [List.drop_zero]
  cases DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumIndexedBounds bounds terms.toList with
  | none => rfl
  | some s => simp

private theorem sumScaledFracsAux_eq (den : Int) (terms : Array (Int × Int))
    (i : Nat) (acc : FixedIv) :
    sumScaledFracsAux den terms i acc =
      FixedIv.add acc (DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledFracs den (terms.toList.drop i)) := by
  induction hn : terms.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < terms.size) := by omega
    have hdrop : terms.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [sumScaledFracsAux]
    simp [hge, hdrop, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledFracs, fixedIv_add_zero]
  | succ k ih =>
    have hlt : i < terms.size := by omega
    have hltL : i < terms.toList.length := by simpa using hlt
    have hdrop : terms.toList.drop i = terms[i] :: terms.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hltL]
      simp [Array.getElem_toList]
    rw [sumScaledFracsAux]
    simp only [hlt, ↓reduceDIte, hdrop]
    rcases terms[i] with ⟨cf, num⟩
    dsimp only [DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledFracs]
    rw [ih (i + 1) _ (by omega), fixedIv_add_assoc]

theorem sumScaledFracsFast_eq (den : Int) (terms : Array (Int × Int)) :
    sumScaledFracsFast den terms = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledFracs den terms.toList := by
  unfold sumScaledFracsFast
  rw [sumScaledFracsAux_eq, List.drop_zero, fixedIv_zero_add]

private theorem sumScaledPiFracsAux_eq (den : Int) (terms : Array (Int × Int))
    (i : Nat) (acc : FixedIv) :
    sumScaledPiFracsAux den terms i acc =
      FixedIv.add acc (DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledPiFracs den (terms.toList.drop i)) := by
  induction hn : terms.size - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < terms.size) := by omega
    have hdrop : terms.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [sumScaledPiFracsAux]
    simp [hge, hdrop, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledPiFracs, fixedIv_add_zero]
  | succ k ih =>
    have hlt : i < terms.size := by omega
    have hltL : i < terms.toList.length := by simpa using hlt
    have hdrop : terms.toList.drop i = terms[i] :: terms.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hltL]
      simp [Array.getElem_toList]
    rw [sumScaledPiFracsAux]
    simp only [hlt, ↓reduceDIte, hdrop]
    rcases terms[i] with ⟨cf, num⟩
    dsimp only [DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledPiFracs]
    rw [mulFast_eq_mul_of_ordered ivOrdered_pi (ivOrdered_ofFrac num den)]
    rw [ih (i + 1) _ (by omega), fixedIv_add_assoc]

theorem sumScaledPiFracsFast_eq (den : Int) (terms : Array (Int × Int)) :
    sumScaledPiFracsFast den terms = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.sumScaledPiFracs den terms.toList := by
  unfold sumScaledPiFracsFast
  rw [sumScaledPiFracsAux_eq, List.drop_zero, fixedIv_zero_add]

theorem eqmFactorIvFast_eq (qNum qDen muM den : Int) :
    eqmFactorIvFast qNum qDen muM den = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.eqmFactorIv qNum qDen muM den := by
  unfold eqmFactorIvFast DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.eqmFactorIv
  dsimp only
  have hs0 : IvOrdered (FixedIv.sub (FixedIv.ofInt 7) (FixedIv.ofFrac qNum qDen)) :=
    ivOrdered_sub (ivOrdered_ofInt 7) (ivOrdered_ofFrac qNum qDen)
  rw [sqFast_eq_sq_of_ordered hs0]
  have hbr : IvOrdered (FixedIv.sub FixedIv.one
      (FixedIv.divPosInt (FixedIv.sq (FixedIv.sub (FixedIv.ofInt 7) (FixedIv.ofFrac qNum qDen))) 4)) :=
    ivOrdered_sub ivOrdered_one (ivOrdered_divPosInt (ivOrdered_sq hs0) (by decide))
  rw [mulFast_eq_mul_of_ordered (ivOrdered_ofFrac muM den) hbr]

theorem checkD1TransitionFast_eq (qNum qDen : Int) (cert : D1RingLeafCert) (tr : D1Transition) :
    checkD1TransitionFast qNum qDen cert tr = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1Transition qNum qDen cert tr := by
  unfold checkD1TransitionFast DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1Transition
  dsimp only
  rw [sumIndexedBoundsFast_eq, sumIndexedBoundsFast_eq,
      sumScaledFracsFast_eq, sumScaledFracsFast_eq,
      sumScaledPiFracsFast_eq, eqmFactorIvFast_eq]
  rfl

theorem evalD1ObjectiveIvFast_eq (cert : D1RingLeafCert) (c1 c2 : Nat) :
    evalD1ObjectiveIvFast cert c1 c2 = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.evalD1ObjectiveIv cert c1 c2 := by
  unfold evalD1ObjectiveIvFast DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.evalD1ObjectiveIv
  dsimp only
  have hlp : IvOrdered (FixedIv.add (FixedIv.ofFrac cert.L cert.den) (FixedIv.ofFrac cert.pZ cert.den)) :=
    ivOrdered_add (ivOrdered_ofFrac cert.L cert.den) (ivOrdered_ofFrac cert.pZ cert.den)
  rw [mulFast_eq_mul_of_ordered ivOrdered_pi hlp]
  rfl

theorem checkD1RingLeafFast_eq (qNum qDen : Int) (cert : D1RingLeafCert) :
    checkD1RingLeafFast qNum qDen cert = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf qNum qDen cert := by
  unfold checkD1RingLeafFast DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf
  dsimp only
  rw [allArray_eq_toList_all]
  have htr : checkD1TransitionFast qNum qDen cert = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1Transition qNum qDen cert :=
    funext (checkD1TransitionFast_eq qNum qDen cert)
  rw [htr, evalD1ObjectiveIvFast_eq]
  cases cert.r0Mode <;> rfl

theorem checkD1SlabPartitionFast_eq (qNum qDen sLo sHi : Int) (leaves : List D1RingLeafCert) :
    checkD1SlabPartitionFast qNum qDen sLo sHi leaves =
      DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition qNum qDen sLo sHi leaves := by
  unfold checkD1SlabPartitionFast DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition
  have hfn : checkD1RingLeafFast qNum qDen = DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf qNum qDen := by
    funext c; exact checkD1RingLeafFast_eq qNum qDen c
  rw [hfn]

theorem checkD1RingLeavesFromArray_iff (qNum qDen : Int) (data : Array Int) :
    checkD1RingLeavesFromArray qNum qDen data = true ↔
      ∃ leaves, decodeD1RingLeaves data = some leaves ∧
        leaves ≠ [] ∧
        ∀ leaf ∈ leaves, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf qNum qDen leaf = true := by
  unfold checkD1RingLeavesFromArray
  cases hdec : decodeD1RingLeaves data with
  | none =>
    simp
  | some leaves =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨hne, hall⟩
      exact ⟨hne, fun leaf hl => by rw [← checkD1RingLeafFast_eq]; exact hall leaf hl⟩
    · rintro ⟨hne, hall⟩
      exact ⟨hne, fun leaf hl => by rw [checkD1RingLeafFast_eq]; exact hall leaf hl⟩

theorem checkD1RingLeavesFromArray_sound {qNum qDen : Int} {data : Array Int}
    (hchk : checkD1RingLeavesFromArray qNum qDen data = true) :
    ∃ leaves, decodeD1RingLeaves data = some leaves ∧
      leaves ≠ [] ∧
      ∀ leaf ∈ leaves, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf qNum qDen leaf = true :=
  (checkD1RingLeavesFromArray_iff qNum qDen data).mp hchk

theorem checkD1RingLeavesFromPayload_sound {qNum qDen : Int}
    (payload : CompactStream.Payload)
    (hchk : checkD1RingLeavesFromPayload qNum qDen payload = true) :
    ∃ leaves, decodeD1RingLeavesFromPayload payload = some leaves ∧
      leaves ≠ [] ∧
      ∀ leaf ∈ leaves, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf qNum qDen leaf = true := by
  unfold checkD1RingLeavesFromPayload at hchk
  unfold decodeD1RingLeavesFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    exact checkD1RingLeavesFromArray_sound hchk

theorem checkD1RingLeavesU30FromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkD1RingLeavesFromPayload q30Num q30Den payload = true) :
    ∃ leaves, decodeD1RingLeavesFromPayload payload = some leaves ∧
      leaves ≠ [] ∧
      ∀ leaf ∈ leaves, DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf q30Num q30Den leaf = true :=
  checkD1RingLeavesFromPayload_sound payload hchk

theorem checkD1SlabPartitionFromArray_iff (qNum qDen sLo sHi : Int) (data : Array Int) :
    checkD1SlabPartitionFromArray qNum qDen sLo sHi data = true ↔
      ∃ leaves, decodeD1SlabPartition data = some leaves ∧
        DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition qNum qDen sLo sHi leaves = true := by
  unfold checkD1SlabPartitionFromArray
  cases hdec : decodeD1SlabPartition data with
  | none => simp
  | some leaves =>
    simp only [Option.some.injEq, exists_eq_left', checkD1SlabPartitionFast_eq]

theorem checkD1SlabPartitionFromArray_sound {qNum qDen sLo sHi : Int} {data : Array Int}
    (hchk : checkD1SlabPartitionFromArray qNum qDen sLo sHi data = true) :
    ∃ leaves, decodeD1SlabPartition data = some leaves ∧
      DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition qNum qDen sLo sHi leaves = true :=
  (checkD1SlabPartitionFromArray_iff qNum qDen sLo sHi data).mp hchk

theorem checkD1SlabPartitionFromPayload_sound {qNum qDen sLo sHi : Int}
    (payload : CompactStream.Payload)
    (hchk : checkD1SlabPartitionFromPayload qNum qDen sLo sHi payload = true) :
    ∃ leaves, decodeD1SlabPartitionFromPayload payload = some leaves ∧
      DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition qNum qDen sLo sHi leaves = true := by
  unfold checkD1SlabPartitionFromPayload at hchk
  unfold decodeD1SlabPartitionFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    exact checkD1SlabPartitionFromArray_sound hchk

theorem checkD1SlabPartitionU30FromPayload_sound {sLo sHi : Int}
    (payload : CompactStream.Payload)
    (hchk : checkD1SlabPartitionFromPayload q30Num q30Den sLo sHi payload = true) :
    ∃ leaves, decodeD1SlabPartitionFromPayload payload = some leaves ∧
      DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition q30Num q30Den sLo sHi leaves = true :=
  checkD1SlabPartitionFromPayload_sound payload hchk

/-- Combine a verified leaf bank with a contiguous radial-slab partition on any sub-list of leaves. -/
theorem checkD1SlabPartition_of_leafBank {qNum qDen sLo sHi : Int}
    (payload : CompactStream.Payload)
    (hchk : checkD1RingLeavesFromPayload qNum qDen payload = true)
    {leaves sub : List D1RingLeafCert}
    (hdec : decodeD1RingLeavesFromPayload payload = some leaves)
    (hsub : ∀ c ∈ sub, c ∈ leaves)
    (hcov : DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkSlabPartition sLo sHi (sub.map fun c => c.slab) = true) :
    DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition qNum qDen sLo sHi sub = true := by
  obtain ⟨leaves', hdec', _, hall⟩ := checkD1RingLeavesFromPayload_sound payload hchk
  rw [hdec] at hdec'
  cases hdec'
  unfold DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1SlabPartition
  exact Bool.and_eq_true_iff.mpr ⟨hcov, List.all_eq_true.mpr fun c hc => hall c (hsub c hc)⟩

/-- Direct exclusion for any decoded leaf of a verified one-deep ring leaf payload. -/
theorem d1_ring_leaves_payload_excluded {qNum qDen : Int}
    (payload : CompactStream.Payload)
    (hchk : checkD1RingLeavesFromPayload qNum qDen payload = true)
    {leaves : List D1RingLeafCert}
    (hdec : decodeD1RingLeavesFromPayload payload = some leaves)
    {leaf : D1RingLeafCert} (hmem : leaf ∈ leaves)
    (hreal : D1RingRealization qNum qDen leaf) : False := by
  obtain ⟨leaves', hdec', _, hall⟩ := checkD1RingLeavesFromPayload_sound payload hchk
  rw [hdec] at hdec'
  cases hdec'
  exact DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.d1_ring_leaf_sound (hall leaf hmem) hreal

/-- Direct exclusion for a verified one-deep radial-slab partition payload. -/
theorem d1_slab_partition_payload_excluded {qNum qDen sLo sHi : Int}
    (payload : CompactStream.Payload)
    (hchk : checkD1SlabPartitionFromPayload qNum qDen sLo sHi payload = true)
    {leaves : List D1RingLeafCert}
    (hdec : decodeD1SlabPartitionFromPayload payload = some leaves)
    {s0Val : ℝ} (hsLo : (sLo : ℝ) / (S : ℝ) ≤ s0Val) (hsHi : s0Val ≤ (sHi : ℝ) / (S : ℝ))
    (hreal : ∀ cert ∈ leaves, cert.slab.Contains s0Val → D1RingRealization qNum qDen cert) :
    False := by
  obtain ⟨leaves', hdec', hpart⟩ := checkD1SlabPartitionFromPayload_sound payload hchk
  rw [hdec] at hdec'
  cases hdec'
  exact DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.d1_slab_partition_excluded hpart hsLo hsHi hreal

/-! ## Section 4: Binary Partition-Tree Bundle Decoder & Checker Bridge (`FixedSkeletonDP`) -/

def evalWordPredFast (pred : WordPred) (hShell : Array Nat) (sid : Nat) (word : List Nat) : Bool :=
  let K := word.length
  match pred with
  | .hasZero => word.contains 0
  | .degS5 =>
    anyIdx K fun i => hShell.getD i 0 == 3 && word.getD i 0 == 1
  | .hasNonportZ =>
    anyIdx K fun i => hShell.getD i 0 == 3 && word.getD i 0 == 0
  | .br1MaxG2 =>
    word.all fun g => g ≤ 2
  | .noOrd00 =>
    if K == 0 then true
    else !anyIdx K fun i =>
      let j := (i + 1) % K
      word.getD i 1 == 0 && word.getD j 1 == 0 &&
        hShell.getD i 0 == 3 && hShell.getD j 0 == 3
  | .noOrd000 =>
    if K == 0 then true
    else !anyIdx K fun i =>
      let j := (i + 1) % K
      let k := (i + 2) % K
      word.getD i 1 == 0 && word.getD j 1 == 0 && word.getD k 1 == 0 &&
        hShell.getD i 0 == 3 && hShell.getD j 0 == 3 && hShell.getD k 0 == 3
  | .skInSet sids => sids.contains sid
  | .wordInSet words => words.contains word
  | .posGe pos thr => thr ≤ word.getD pos 0

def wordInObligationFast (dom : DomainSpec) (sk : SkelMeta) (sid : Nat) (word : List Nat)
    (ob : LeafObligation) : Bool :=
  wordInBaseDomain dom sk sid word &&
  ob.sids.contains sid &&
  ob.constraints.all fun (pred, want) => evalWordPredFast pred sk.hShell sid word == want

def checkLeafIdBijectionFast (nLeaves : Nat) (obs : List LeafObligation) : Bool :=
  let activeIds := obs.filterMap fun ob =>
    match ob.kind with | .active lid => some lid | _ => none
  activeIds.length == nLeaves &&
  allIdx nLeaves fun lid => activeIds.contains lid

@[noinline] def validatePartitionTreeFast (dom : DomainSpec) (nLeaves : Nat)
    (tree : PartitionTree) : Option (List LeafObligation) :=
  if dom.B < 3 || dom.K < 3 || dom.d < 2 || dom.B + dom.K + dom.d != dom.nTarget ||
     dom.gMax == 0 || dom.sids.isEmpty then none
  else
    match collectObligationsAux dom nLeaves dom.sids [] [] tree with
    | none => none
    | some obs =>
      if checkLeafIdBijectionFast nLeaves obs then some obs else none

def existsWordInBoxFast (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (lo hi : Array Nat) : Nat → Nat → List Nat → Bool
  | 0, remB, acc =>
    remB == 0 && wordInObligationFast dom sk sk.sid acc.reverse ob
  | k + 1, remB, acc =>
    let pos := dom.K - (k + 1)
    let l := lo.getD pos 0
    let h := min (hi.getD pos 0) remB
    if h < l then false
    else
      anyIdx (h - l + 1) fun d =>
        let g := l + d
        existsWordInBoxFast dom sk ob lo hi k (remB - g) (g :: acc)

def checkEmptySkelFast (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation) : Bool :=
  let (lo, hi) := tightenPosBounds dom sk ob.constraints
  if anyIdx dom.K (fun i => hi.getD i 0 < lo.getD i 0) then true
  else if dom.B < lo.toList.sum || hi.toList.sum < dom.B then true
  else
    match ob.constraints.find? isWordInSetTrue with
    | some (.wordInSet ws, true) =>
      ws.all fun w => !wordInObligationFast dom sk sk.sid w ob
    | _ =>
      !existsWordInBoxFast dom sk ob lo hi dom.K dom.B []

def checkEmptyObligationFast (dom : DomainSpec) (skels : Array SkelMeta)
    (ob : LeafObligation) : Bool :=
  ob.sids.all fun sid =>
    match skels.toList.find? (fun sk => sk.sid == sid) with
    | none => false
    | some sk => checkEmptySkelFast dom sk ob

@[noinline] def checkAllEmptyLeavesFast (dom : DomainSpec) (skels : Array SkelMeta)
    (obs : List LeafObligation) : Bool :=
  obs.all fun ob =>
    match ob.kind with
    | .empty => checkEmptyObligationFast dom skels ob
    | _ => true

def decodeRegimeKind (data : Array Int) (pos : Nat) : Option (RegimeKind × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.bh, p)
  | some (2, p) => some (.z, p)
  | _ => none

def decodeWordPred (data : Array Int) (pos : Nat) : Option (WordPred × Nat) := do
  let (tag, p) ← readNat data pos
  match tag with
  | 0 => some (.hasZero, p)
  | 1 => some (.degS5, p)
  | 2 => some (.hasNonportZ, p)
  | 3 => some (.br1MaxG2, p)
  | 4 => some (.noOrd00, p)
  | 5 => some (.noOrd000, p)
  | 6 =>
    let (sids, p1) ← readList readNat data p
    some (.skInSet sids, p1)
  | 7 =>
    let (words, p1) ← readList (readList readNat) data p
    some (.wordInSet words, p1)
  | 8 =>
    let (posV, p1) ← readNat data p
    let (thr, p2) ← readNat data p1
    some (.posGe posV thr, p2)
  | _ => none

def decodePartitionTreeFuel (data : Array Int) : Nat → Nat → Option (PartitionTree × Nat)
  | 0, _ => none
  | fuel + 1, pos => do
    let (tag, p) ← readNat data pos
    match tag with
    | 0 =>
      let (pred, p1) ← decodeWordPred data p
      let (ct, p2) ← decodePartitionTreeFuel data fuel p1
      let (cf, p3) ← decodePartitionTreeFuel data fuel p2
      some (.split pred ct cf, p3)
    | 1 =>
      let (lid, p1) ← readNat data p
      some (.leaf lid, p1)
    | 2 => some (.empty, p)
    | 3 => some (.cand, p)
    | 4 => some (.k5, p)
    | _ => none

def decodeSkelMeta (data : Array Int) (pos : Nat) : Option (SkelMeta × Nat) := do
  let (sid, p) ← readNat data pos
  let (hShell, p) ← readNatArray data p
  let (earTips, p) ← readList readNat data p
  some ({ sid, hShell, earTips }, p)

def decodeDomainSpec (data : Array Int) (pos : Nat) : Option (DomainSpec × Nat) := do
  let (nTarget, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (gMax, p) ← readNat data p
  let (regime, p) ← decodeRegimeKind data p
  let (cSS, p) ← readNat data p
  let (sids, p) ← readList readNat data p
  some ({ nTarget, B, K, d, gMax, regime, cSS, sids }, p)

structure PartitionTreeBundle where
  dom : DomainSpec
  skels : Array SkelMeta
  nLeaves : Nat
  tree : PartitionTree
  deriving DecidableEq, Repr

def decodePartitionTreeBundle (data : Array Int) : Option PartitionTreeBundle := do
  let (dom, p) ← decodeDomainSpec data 0
  let (skels, p) ← readArray decodeSkelMeta data p
  let (nLeaves, p) ← readNat data p
  let (tree, p) ← decodePartitionTreeFuel data (data.size + 1) p
  if p == data.size then some { dom, skels, nLeaves, tree } else none

@[noinline] def checkPartitionTreeBundleFromArray (data : Array Int) : Bool :=
  match decodePartitionTreeBundle data with
  | none => false
  | some b =>
    match validatePartitionTreeFast b.dom b.nLeaves b.tree with
    | none => false
    | some obs => checkAllEmptyLeavesFast b.dom b.skels obs

def decodePartitionTreeBundleFromPayload (payload : CompactStream.Payload) :
    Option PartitionTreeBundle :=
  payload.decode >>= decodePartitionTreeBundle

def checkPartitionTreeBundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkPartitionTreeBundleFromArray data

/-! ### Exact Partition-Tree Equivalence & Soundness Theorems -/

theorem evalWordPredFast_eq (pred : WordPred) (hShell : Array Nat) (sid : Nat) (word : List Nat) :
    evalWordPredFast pred hShell sid word = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred pred hShell sid word := by
  cases pred <;>
    simp [evalWordPredFast, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, anyIdx_eq_range_any]

theorem wordInObligationFast_eq (dom : DomainSpec) (sk : SkelMeta) (sid : Nat) (word : List Nat)
    (ob : LeafObligation) :
    wordInObligationFast dom sk sid word ob =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation dom sk sid word ob := by
  unfold wordInObligationFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation
  congr 1
  congr 1
  funext ⟨pred, want⟩
  dsimp only
  rw [evalWordPredFast_eq]

theorem checkLeafIdBijectionFast_eq (nLeaves : Nat) (obs : List LeafObligation) :
    checkLeafIdBijectionFast nLeaves obs = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkLeafIdBijection nLeaves obs := by
  unfold checkLeafIdBijectionFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkLeafIdBijection
  dsimp only
  rw [allIdx_eq_range_all]
  congr 1

theorem validatePartitionTreeFast_eq (dom : DomainSpec) (nLeaves : Nat) (tree : PartitionTree) :
    validatePartitionTreeFast dom nLeaves tree =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree dom nLeaves tree := by
  unfold validatePartitionTreeFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree
  split_ifs with h
  · rfl
  · cases collectObligationsAux dom nLeaves dom.sids [] [] tree with
    | none => rfl
    | some obs => dsimp only; rw [checkLeafIdBijectionFast_eq]

private theorem existsWordInBoxFast_eq (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (lo hi : Array Nat) :
    ∀ (k remB : Nat) (acc : List Nat),
      existsWordInBoxFast dom sk ob lo hi k remB acc =
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.existsWordInBox dom sk ob lo hi k remB acc
  | 0, remB, acc => by
    unfold existsWordInBoxFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.existsWordInBox
    rw [wordInObligationFast_eq]
  | k + 1, remB, acc => by
    unfold existsWordInBoxFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.existsWordInBox
    dsimp only
    split_ifs with h
    · rfl
    · rw [anyIdx_eq_range_any]
      congr 1
      funext d
      exact existsWordInBoxFast_eq dom sk ob lo hi k _ _

theorem checkEmptySkelFast_eq (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation) :
    checkEmptySkelFast dom sk ob = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkEmptySkel dom sk ob := by
  unfold checkEmptySkelFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkEmptySkel
  dsimp only
  rw [anyIdx_eq_range_any]
  split_ifs with h1 h2
  · rfl
  · rfl
  · cases ob.constraints.find? isWordInSetTrue with
    | none => rw [existsWordInBoxFast_eq]
    | some pw =>
      cases pw with
      | mk pred want =>
        cases pred <;> cases want <;> simp only [existsWordInBoxFast_eq]
        congr 1
        funext w
        rw [wordInObligationFast_eq]

theorem checkEmptyObligationFast_eq (dom : DomainSpec) (skels : Array SkelMeta)
    (ob : LeafObligation) :
    checkEmptyObligationFast dom skels ob = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkEmptyObligation dom skels ob := by
  unfold checkEmptyObligationFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkEmptyObligation
  congr 1
  funext sid
  cases skels.toList.find? (fun sk => sk.sid == sid) with
  | none => rfl
  | some sk => exact checkEmptySkelFast_eq dom sk ob

theorem checkAllEmptyLeavesFast_eq (dom : DomainSpec) (skels : Array SkelMeta)
    (obs : List LeafObligation) :
    checkAllEmptyLeavesFast dom skels obs = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkAllEmptyLeaves dom skels obs := by
  unfold checkAllEmptyLeavesFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkAllEmptyLeaves
  congr 1
  funext ob
  cases ob.kind with
  | empty => exact checkEmptyObligationFast_eq dom skels ob
  | active _ | cand | k5 => rfl

theorem checkPartitionTreeBundleFromArray_iff (data : Array Int) :
    checkPartitionTreeBundleFromArray data = true ↔
      ∃ b obs, decodePartitionTreeBundle data = some b ∧
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs ∧
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkAllEmptyLeaves b.dom b.skels obs = true := by
  unfold checkPartitionTreeBundleFromArray
  cases hdec : decodePartitionTreeBundle data with
  | none => simp
  | some b =>
    dsimp only
    rw [validatePartitionTreeFast_eq]
    cases hval : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree with
    | none => simp [hval]
    | some obs =>
      dsimp only
      rw [checkAllEmptyLeavesFast_eq]
      simp [hval]

theorem checkPartitionTreeBundleFromArray_sound {data : Array Int}
    (hchk : checkPartitionTreeBundleFromArray data = true) :
    ∃ b obs, decodePartitionTreeBundle data = some b ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkAllEmptyLeaves b.dom b.skels obs = true :=
  (checkPartitionTreeBundleFromArray_iff data).mp hchk

theorem checkPartitionTreeBundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkPartitionTreeBundleFromPayload payload = true) :
    ∃ b obs, decodePartitionTreeBundleFromPayload payload = some b ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkAllEmptyLeaves b.dom b.skels obs = true := by
  unfold checkPartitionTreeBundleFromPayload at hchk
  unfold decodePartitionTreeBundleFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    exact checkPartitionTreeBundleFromArray_sound hchk

/-- Direct exclusion for any verified partition-tree `CompactStream.Payload`. -/
theorem partition_tree_bundle_payload_excluded (payload : CompactStream.Payload)
    (hchk : checkPartitionTreeBundleFromPayload payload = true)
    {b : PartitionTreeBundle}
    (hdec : decodePartitionTreeBundleFromPayload payload = some b)
    (hSkUniq : ∀ sk1 ∈ b.skels.toList, ∀ sk2 ∈ b.skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    {sk : SkelMeta} (hskMem : sk ∈ b.skels.toList) {sid : Nat} {word : List Nat}
    (hBase : wordInBaseDomain b.dom sk sid word = true)
    (hActive : ∀ obs, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation), ob ∈ obs → ob.kind = .active lid →
        wordInObligation b.dom sk sid word ob = true → False)
    (hCand : ∀ obs, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ ob ∈ obs, ob.kind = .cand →
        wordInObligation b.dom sk sid word ob = true →
        ∃ (hB : D.B = 16) (k : Fin 21), DiskCovering.N30.Lower.Residual.Frontend.CandidateExit.MatchesCandidateLeaf D hB k)
    (hK5 : ∀ obs, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ ob ∈ obs, ob.kind = .k5 →
        wordInObligation b.dom sk sid word ob = true → False) : False := by
  obtain ⟨b', obs, hdec', hVal, hEmpty⟩ := checkPartitionTreeBundleFromPayload_sound payload hchk
  rw [hdec] at hdec'
  cases hdec'
  exact DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.partition_tree_excluded hVal hEmpty hSkUniq D hskMem hBase
    (hActive obs hVal) (hCand obs hVal) (hK5 obs hVal)

/-! ## Section 5: Direct Physical-Price Leaf Decoder & Checker Bridge (`FixedSkeletonDP`) -/

def decodeColDeltasFast (nSlots nWords : Nat) (colDeltas : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if colDeltas.size != nSlots || nWords == 0 then none
  else if !(allArray colDeltas fun c => c.size == nWords) then none
  else
    let cols : Array (Array Int) :=
      colDeltas.map fun c => (prefixSumsAux 0 c.toList).toArray
    some ((List.range nWords).toArray.map fun wi =>
      (List.range nSlots).toArray.map fun s => (cols.getD s #[]).getD wi 0)

def checkPhysEdgeBalanceFast (tri : PhysWordTri) (lx le : Array Int) : Bool :=
  let initX : Array Int := Array.replicate tri.nEdges 0
  let initE : Array Int := Array.replicate tri.nEdges 0
  let (bx1, be1, ok1) := tri.faces.toList.foldl (fun (bx, be, ok) fc =>
    if !ok || fc.size != 3 then (bx, be, false)
    else
      fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
        if !ok' || tri.nVerts ≤ w || tri.nEdges ≤ ei || (sgn != 1 && sgn != -1) then
          (bx', be', false)
        else
          let vx := sgn * lx.getD ei 0
          let ve := sgn * le.getD ei 0
          (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
        (bx, be, ok)) (initX, initE, true)
  if !ok1 then false
  else
    let (bx2, be2, ok2) := tri.bndEdges.toList.foldl (fun (bx, be, ok) (oi, oj, ei) =>
      if !ok || tri.B ≤ oi || tri.B ≤ oj || tri.nEdges ≤ ei then (bx, be, false)
      else
        (bx.set! ei (bx.getD ei 0 - lx.getD ei 0),
         be.set! ei (be.getD ei 0 - le.getD ei 0), true)) (bx1, be1, true)
    ok2 && allArray bx2 (· == 0) && allArray be2 (· == 0)

def decodePhysVecsFast (cert : PhysLeafCert) : Option (Array (Array Int)) :=
  let nWords := cert.words.size
  let expectedLen := 7 * cert.nTarget - 5
  if nWords == 0 || !checkPhysSlotCap cert.nTarget expectedLen ||
     cert.basePhysVecs.size != nWords ||
     !(allArray cert.basePhysVecs fun bv => bv.size == expectedLen) then
    none
  else
    match cert.encMode with
    | .sparseDelta =>
      if cert.sparseDeltas.size != nWords then none
      else
        let rec go (i : Nat) : Option (List (Array Int)) :=
          match i with
          | 0 => some []
          | i' + 1 =>
            match go i',
                  applySparseDelta (cert.basePhysVecs.getD i' #[])
                    (cert.sparseDeltas.getD i' []) with
            | some acc, some pv => some (acc ++ [pv])
            | _, _ => none
        (go nWords).map List.toArray
    | .colDelta =>
      match decodeColDeltasFast expectedLen nWords cert.colDeltas with
      | none => none
      | some offsets =>
        some ((List.range nWords).toArray.map fun wi =>
          let bv := cert.basePhysVecs.getD wi #[]
          let ov := offsets.getD wi #[]
          (List.range expectedLen).toArray.map fun s => bv.getD s 0 + ov.getD s 0)

def sumIntSliceAux (arr : Array Int) (base len i : Nat) (acc : Int) : Int :=
  if i < len then
    sumIntSliceAux arr base len (i + 1) (acc + arr.getD (base + i) 0)
  else acc
termination_by len - i

def checkPhysWordFast (cert : PhysLeafCert) (tri : PhysWordTri) (pvec : Array Int) : Bool :=
  let N := cert.nTarget
  let Bt := cert.B
  let E := 3 * N - Bt - 3
  let expectedLen := 7 * N - 5
  tri.nVerts == N &&
  tri.B == Bt &&
  tri.nEdges == E &&
  tri.word.length == cert.K &&
  tri.word.sum == Bt &&
  tri.faces.size == 2 * N - Bt - 2 &&
  tri.bndEdges.size == Bt &&
  tri.faceBoundIdxs.size == tri.faces.size &&
  tri.bndBoundIdxs.size == Bt &&
  pvec.size == expectedLen &&
  checkPhysSlotCap N pvec.size &&
  (let lInt := pvec.getD 0 0
   let intPSum := sumIntSliceAux pvec (1 + Bt) (N - Bt) 0 0
   let lx := (List.range E).toArray.map fun ei => pvec.getD (1 + N + ei) 0
   let le := (List.range E).toArray.map fun ei => pvec.getD (1 + N + E + ei) 0
   checkPhysEdgeBalanceFast tri lx le &&
   match sumBoundIdxsArr cert.faceBounds tri.faceBoundIdxs,
         sumBoundIdxsArr cert.bndBounds tri.bndBoundIdxs with
   | some fSum, some bSum =>
     upperPiRatFast (-2 * (lInt + intPSum)) cert.den + fSum + bSum < 0
   | _, _ => false)

@[noinline] def checkPhysLeafFast (cert : PhysLeafCert) : Bool :=
  0 < cert.den &&
  3 ≤ cert.B && 3 ≤ cert.K && 2 ≤ cert.d &&
  cert.B + cert.K + cert.d == cert.nTarget &&
  noDupWordPairsAux [] cert.words.toList &&
  match decodePhysVecsFast cert with
  | none => false
  | some pvecs =>
    pvecs.size == cert.words.size &&
    allIdx cert.words.size fun wi =>
      checkPhysWordFast cert
        (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
        (pvecs.getD wi #[])

def decodePhysWordTri (data : Array Int) (pos : Nat) : Option (PhysWordTri × Nat) := do
  let (sid, p) ← readNat data pos
  let (word, p) ← readList readNat data p
  let (nVerts, p) ← readNat data p
  let (B, p) ← readNat data p
  let (nEdges, p) ← readNat data p
  let (faces, p) ← readArray (readArray readNatNatInt) data p
  let (bndEdges, p) ← readArray readNatTriple data p
  let (faceBoundIdxs, p) ← readNatArray data p
  let (bndBoundIdxs, p) ← readNatArray data p
  some ({ sid, word, nVerts, B, nEdges, faces, bndEdges, faceBoundIdxs, bndBoundIdxs }, p)

def decodePhysLeafCert (data : Array Int) : Option PhysLeafCert := do
  let (nTarget, p) ← readNat data 0
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (den, p) ← readInt data p
  let (encTag, p) ← readNat data p
  let encMode ←
    if encTag == 0 then some PhysEncMode.sparseDelta
    else if encTag == 1 then some PhysEncMode.colDelta
    else none
  let (basePhysVecs, p) ← readArray readIntArray data p
  let (sparseDeltas, p) ← readArray (readList readNatIntPair) data p
  let (colDeltas, p) ← readArray readIntArray data p
  let (words, p) ← readArray decodePhysWordTri data p
  let (faceBounds, p) ← readIntArray data p
  let (bndBounds, p) ← readIntArray data p
  if p == data.size then
    some { nTarget, B, K, d, den, encMode, basePhysVecs, sparseDeltas, colDeltas, words, faceBounds, bndBounds }
  else none

abbrev decodePhysLeafBundle := decodePhysLeafCert

@[noinline] def checkPhysLeafFromArray (data : Array Int) : Bool :=
  match decodePhysLeafCert data with
  | none => false
  | some cert => checkPhysLeafFast cert

abbrev checkPhysLeafBundleFromArray := checkPhysLeafFromArray

def decodePhysLeafCertFromPayload (payload : CompactStream.Payload) : Option PhysLeafCert :=
  payload.decode >>= decodePhysLeafCert

abbrev decodePhysLeafBundleFromPayload := decodePhysLeafCertFromPayload

def checkPhysLeafFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkPhysLeafFromArray data

abbrev checkPhysLeafBundleFromPayload := checkPhysLeafFromPayload

/-! ### Exact Physical-Price Leaf Equivalence & Soundness Theorems -/

theorem decodeColDeltasFast_eq (nSlots nWords : Nat) (colDeltas : Array (Array Int)) :
    decodeColDeltasFast nSlots nWords colDeltas =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodeColDeltas nSlots nWords colDeltas := by
  unfold decodeColDeltasFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodeColDeltas
  rw [allArray_eq_toList_all]

private theorem array_replicate_zero_eq_range_map (n : Nat) :
    Array.replicate n (0 : Int) = (List.range n).toArray.map (fun _ => (0 : Int)) := by
  apply Array.toList_inj.mp
  simp [List.map_const']

theorem checkPhysEdgeBalanceFast_eq (tri : PhysWordTri) (lx le : Array Int) :
    checkPhysEdgeBalanceFast tri lx le = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysEdgeBalance tri lx le := by
  unfold checkPhysEdgeBalanceFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysEdgeBalance
  rw [array_replicate_zero_eq_range_map]
  dsimp only
  split_ifs with h
  · rfl
  · simp only [allArray_eq_toList_all]

private theorem decodePhysVecsFast_go_eq (cert : PhysLeafCert) :
    ∀ i : Nat, decodePhysVecsFast.go cert i = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodePhysVecs.go cert i
  | 0 => rfl
  | i + 1 => by
    unfold decodePhysVecsFast.go DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodePhysVecs.go
    rw [decodePhysVecsFast_go_eq cert i]
    cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodePhysVecs.go cert i with
    | none => rfl
    | some acc =>
      cases applySparseDelta (cert.basePhysVecs.getD i #[]) (cert.sparseDeltas.getD i []) <;> rfl

theorem decodePhysVecsFast_eq (cert : PhysLeafCert) :
    decodePhysVecsFast cert = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodePhysVecs cert := by
  unfold decodePhysVecsFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodePhysVecs
  dsimp only
  rw [allArray_eq_toList_all]
  congr 1
  cases cert.encMode with
  | sparseDelta =>
    dsimp only
    congr 1
    exact congrArg (Option.map List.toArray) (decodePhysVecsFast_go_eq cert cert.words.size)
  | colDelta =>
    dsimp only
    rw [decodeColDeltasFast_eq]
    cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodeColDeltas (7 * cert.nTarget - 5) cert.words.size cert.colDeltas <;> rfl

private theorem sumIntSliceAux_eq_range' (arr : Array Int) (base len i : Nat) (acc : Int) :
    sumIntSliceAux arr base len i acc =
      acc + ((List.range' i (len - i)).map fun k => arr.getD (base + k) 0).sum := by
  induction hn : len - i generalizing i acc with
  | zero =>
    have hge : ¬ (i < len) := by omega
    rw [sumIntSliceAux]
    simp [hge]
  | succ k ih =>
    have hlt : i < len := by omega
    rw [sumIntSliceAux]
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) (acc + arr.getD (base + i) 0) (by omega)]
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    omega

theorem sumIntSliceAux_eq (arr : Array Int) (base len : Nat) :
    sumIntSliceAux arr base len 0 0 =
      ((List.range len).map fun k => arr.getD (base + k) 0).sum := by
  rw [sumIntSliceAux_eq_range', Nat.sub_zero, List.range_eq_range', Int.zero_add]

theorem checkPhysWordFast_eq (cert : PhysLeafCert) (tri : PhysWordTri) (pvec : Array Int) :
    checkPhysWordFast cert tri pvec = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysWord cert tri pvec := by
  unfold checkPhysWordFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysWord
  dsimp only
  rw [sumIntSliceAux_eq, checkPhysEdgeBalanceFast_eq,
      sumBoundIdxsArr_eq_sumBoundIdxs, sumBoundIdxsArr_eq_sumBoundIdxs]
  congr 1
  cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs cert.faceBounds tri.faceBoundIdxs.toList with
  | none => rfl
  | some fSum =>
    cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs cert.bndBounds tri.bndBoundIdxs.toList with
    | none => rfl
    | some bSum =>
      dsimp only
      rw [upperPiRatFast_eq_upperPiRat]

theorem checkPhysLeafFast_eq (cert : PhysLeafCert) :
    checkPhysLeafFast cert = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert := by
  unfold checkPhysLeafFast DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf
  rw [decodePhysVecsFast_eq]
  cases DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.decodePhysVecs cert with
  | none => rfl
  | some pvecs =>
    dsimp only
    rw [allIdx_eq_range_all]
    congr 1
    congr 1
    congr 1
    funext wi
    exact checkPhysWordFast_eq cert _ _

theorem checkPhysLeafFromArray_iff (data : Array Int) :
    checkPhysLeafFromArray data = true ↔
      ∃ cert, decodePhysLeafCert data = some cert ∧
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert = true := by
  unfold checkPhysLeafFromArray
  cases hdec : decodePhysLeafCert data with
  | none => simp
  | some cert =>
    simp [checkPhysLeafFast_eq]

theorem checkPhysLeafFromArray_sound {data : Array Int}
    (hchk : checkPhysLeafFromArray data = true) :
    ∃ cert, decodePhysLeafCert data = some cert ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert = true :=
  (checkPhysLeafFromArray_iff data).mp hchk

theorem checkPhysLeafBundleFromArray_sound {data : Array Int}
    (hchk : checkPhysLeafBundleFromArray data = true) :
    ∃ cert, decodePhysLeafBundle data = some cert ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert = true :=
  checkPhysLeafFromArray_sound hchk

theorem checkPhysLeafFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkPhysLeafFromPayload payload = true) :
    ∃ cert, decodePhysLeafCertFromPayload payload = some cert ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert = true := by
  unfold checkPhysLeafFromPayload at hchk
  unfold decodePhysLeafCertFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    exact checkPhysLeafFromArray_sound hchk

theorem checkPhysLeafBundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkPhysLeafBundleFromPayload payload = true) :
    ∃ cert, decodePhysLeafBundleFromPayload payload = some cert ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert = true :=
  checkPhysLeafFromPayload_sound payload hchk

/-- Direct exclusion for any verified physical-price leaf `CompactStream.Payload`. -/
theorem phys_leaf_payload_excluded (payload : CompactStream.Payload)
    (hchk : checkPhysLeafFromPayload payload = true)
    {cert : PhysLeafCert}
    (hdec : decodePhysLeafCertFromPayload payload = some cert)
    (real : PhysLeafRealization cert) : False := by
  obtain ⟨cert', hdec', hleaf⟩ := checkPhysLeafFromPayload_sound payload hchk
  rw [hdec] at hdec'
  cases hdec'
  exact DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.phys_leaf_excluded hleaf real

/-! ## Section 6: Typed Frontend & Auxiliary Certificate Checkers (`Frontend.IntervalChecks`) -/

def u30Rat : Rat := mkRat u30Num u30Den.toNat
def ratZero : Rat := mkRat 0 1

@[inline] def isPosRat (q : Rat) : Bool := ratZero < q

theorem u30Rat_eq_upperRadiusQ : u30Rat = upperRadiusQ := by
  unfold u30Rat u30Num u30Den upperRadiusQ
  rw [Rat.mkRat_eq_div]
  norm_num

theorem u30Rat_cast_real : (u30Rat : ℝ) = upperRadius := by
  rw [u30Rat_eq_upperRadiusQ]; rfl

theorem isPosRat_iff_rat (q : Rat) : isPosRat q = true ↔ (0 : ℚ) < q := by
  unfold isPosRat ratZero
  have hz : mkRat 0 1 = (0 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num
  rw [hz]
  exact Iff.of_eq (decide_eq_true_eq (p := (0 : ℚ) < q))

theorem isPosRat_iff_real (q : Rat) : isPosRat q = true ↔ (0 : ℝ) < (q : ℝ) := by
  rw [isPosRat_iff_rat]
  exact_mod_cast Iff.rfl

/-! ### 6.1 Deep-Star Degree-Cap Bundle -/

structure DeepStarBudgetRow where
  B : Nat
  e : Nat
  modeTag : Nat
  earRef : Rat
  sqRef : Rat
  ordRef : Rat
  nbrRef : Rat
  ordSq : Rat
  nbrSq : Rat
  dUpper : Rat
  exclDegGe : Nat
  deriving DecidableEq, Repr, Inhabited

structure DeepStarTarget where
  N : Nat
  F0 : Nat
  U : Rat
  earResWidth : Rat
  budgets : Array DeepStarBudgetRow
  deriving DecidableEq, Repr, Inhabited

def decodeDeepStarBudgetRow (data : Array Int) (pos : Nat) : Option (DeepStarBudgetRow × Nat) := do
  let (B, p) ← readNat data pos
  let (e, p) ← readNat data p
  let (modeTag, p) ← readNat data p
  let (earRef, p) ← readRat data p
  let (sqRef, p) ← readRat data p
  let (ordRef, p) ← readRat data p
  let (nbrRef, p) ← readRat data p
  let (ordSq, p) ← readRat data p
  let (nbrSq, p) ← readRat data p
  let (dUpper, p) ← readRat data p
  let (exclDegGe, p) ← readNat data p
  some ({ B, e, modeTag, earRef, sqRef, ordRef, nbrRef, ordSq, nbrSq, dUpper, exclDegGe }, p)

def decodeDeepStarTarget (data : Array Int) (pos : Nat) : Option (DeepStarTarget × Nat) := do
  let (N, p) ← readNat data pos
  let (F0, p) ← readNat data p
  let (U, p) ← readRat data p
  let (earResWidth, p) ← readRat data p
  let (budgets, p) ← readArray decodeDeepStarBudgetRow data p
  some ({ N, F0, U, earResWidth, budgets }, p)

def decodeDeepStarBundle (data : Array Int) : Option (Array DeepStarTarget) :=
  match readArray decodeDeepStarTarget data 0 with
  | none => none
  | some (targets, pos) => if pos == data.size then some targets else none

@[noinline] def checkDeepStarBundleFromArray (data : Array Int) : Bool :=
  match readArray decodeDeepStarTarget data 0 with
  | none => false
  | some (targets, pos) =>
    pos == data.size && !targets.isEmpty &&
    allArray targets fun t =>
      t.F0 == 2 * t.N - 2 && isPosRat t.U && isPosRat t.earResWidth && !t.budgets.isEmpty &&
      allArray t.budgets fun r =>
        15 ≤ r.B && r.B ≤ 19 && r.modeTag ≤ 2 && isPosRat r.dUpper && 8 ≤ r.exclDegGe &&
        (if r.modeTag == 1 then isPosRat r.sqRef else true) &&
        (if r.modeTag == 2 then isPosRat r.ordRef && isPosRat r.nbrRef && isPosRat r.ordSq && isPosRat r.nbrSq else true)

def decodeDeepStarBundleFromPayload (payload : CompactStream.Payload) :
    Option (Array DeepStarTarget) :=
  payload.decode >>= decodeDeepStarBundle

def checkDeepStarBundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkDeepStarBundleFromArray data

def DeepStarRowValid (r : DeepStarBudgetRow) : Prop :=
  15 ≤ r.B ∧ r.B ≤ 19 ∧ r.modeTag ≤ 2 ∧ (0 : ℝ) < (r.dUpper : ℝ) ∧ 8 ≤ r.exclDegGe ∧
  (r.modeTag = 1 → (0 : ℝ) < (r.sqRef : ℝ)) ∧
  (r.modeTag = 2 →
    (0 : ℝ) < (r.ordRef : ℝ) ∧ (0 : ℝ) < (r.nbrRef : ℝ) ∧
    (0 : ℝ) < (r.ordSq : ℝ) ∧ (0 : ℝ) < (r.nbrSq : ℝ))

def DeepStarBundleValid (targets : Array DeepStarTarget) : Prop :=
  targets.size ≠ 0 ∧
  ∀ t ∈ targets.toList,
    t.F0 = 2 * t.N - 2 ∧ (0 : ℝ) < (t.U : ℝ) ∧ (0 : ℝ) < (t.earResWidth : ℝ) ∧
    t.budgets.size ≠ 0 ∧ ∀ r ∈ t.budgets.toList, DeepStarRowValid r

theorem checkDeepStarBundleFromArray_iff (data : Array Int) :
    checkDeepStarBundleFromArray data = true ↔
      ∃ targets, decodeDeepStarBundle data = some targets ∧ DeepStarBundleValid targets := by
  unfold checkDeepStarBundleFromArray decodeDeepStarBundle DeepStarBundleValid DeepStarRowValid
  cases hread : readArray decodeDeepStarTarget data 0 with
  | none => simp
  | some pair =>
    rcases pair with ⟨targets, pos⟩
    by_cases hpos : pos = data.size
    · subst hpos
      simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Option.some.injEq, exists_eq_left',
        Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty, decide_eq_false_iff_not,
        allArray_eq_toList_all, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, isPosRat_iff_real]
      constructor
      · rintro ⟨hne, ht⟩
        refine ⟨hne, fun t htMem => ?_⟩
        obtain ⟨⟨⟨⟨hF0, hU⟩, hW⟩, hBne⟩, hRows⟩ := ht t htMem
        refine ⟨hF0, hU, hW, hBne, fun r hrMem => ?_⟩
        obtain ⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hM⟩, hDU⟩, hEx⟩, hM1⟩, hM2⟩ := hRows r hrMem
        refine ⟨hB1, hB2, hM, hDU, hEx, fun hm1 => ?_, fun hm2 => ?_⟩
        · simpa [hm1, isPosRat_iff_real] using hM1
        · simpa [hm2, Bool.and_eq_true, isPosRat_iff_real, and_assoc] using hM2
      · rintro ⟨hne, ht⟩
        refine ⟨hne, fun t htMem => ?_⟩
        obtain ⟨hF0, hU, hW, hBne, hRows⟩ := ht t htMem
        refine ⟨⟨⟨⟨hF0, hU⟩, hW⟩, hBne⟩, fun r hrMem => ?_⟩
        obtain ⟨hB1, hB2, hM, hDU, hEx, hM1, hM2⟩ := hRows r hrMem
        refine ⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hM⟩, hDU⟩, hEx⟩, ?_⟩, ?_⟩
        · split_ifs with hm1
          · exact (isPosRat_iff_real _).mpr (hM1 hm1)
          · rfl
        · split_ifs with hm2
          · obtain ⟨h1, h2, h3, h4⟩ := hM2 hm2
            simp [Bool.and_eq_true, isPosRat_iff_real, h1, h2, h3, h4]
          · rfl
    · have hb : (pos == data.size) = false := beq_false_of_ne hpos
      simp [hb]

theorem checkDeepStarBundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkDeepStarBundleFromPayload payload = true) :
    ∃ targets, decodeDeepStarBundleFromPayload payload = some targets ∧
      DeepStarBundleValid targets ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkDeepStarBudgetU30 = true := by
  unfold checkDeepStarBundleFromPayload at hchk
  unfold decodeDeepStarBundleFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨targets, hdec, hval⟩ := (checkDeepStarBundleFromArray_iff data).mp hchk
    exact ⟨targets, hdec, hval, DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkDeepStarBudgetU30_ok⟩

/-! ### 6.2 `gap2` Bundle -/

structure Gap2Cert where
  N : Nat
  U : Rat
  b1EarResWidth : Rat
  b1OrdRef : Rat
  b1NbrRef : Rat
  b1OrdSq : Rat
  b1NbrSq : Rat
  b1DUpper : Rat
  b2Slope : Rat
  b2ZRef : Rat
  b2OrdLine : Rat
  b2LeafAngle : Rat
  b2LeafSchur : Rat
  b3Price : Rat
  b3LowCut : Rat
  b3Tau : Rat
  b3Square : Rat
  b3RadialAngle : Rat
  b3ContactAngle : Rat
  deriving DecidableEq, Repr, Inhabited

def decodeGap2Cert (data : Array Int) : Option Gap2Cert := do
  let (N, p) ← readNat data 0
  let (U, p) ← readRat data p
  let (b1EarResWidth, p) ← readRat data p
  let (b1OrdRef, p) ← readRat data p
  let (b1NbrRef, p) ← readRat data p
  let (b1OrdSq, p) ← readRat data p
  let (b1NbrSq, p) ← readRat data p
  let (b1DUpper, p) ← readRat data p
  let (b2Slope, p) ← readRat data p
  let (b2ZRef, p) ← readRat data p
  let (b2OrdLine, p) ← readRat data p
  let (b2LeafAngle, p) ← readRat data p
  let (b2LeafSchur, p) ← readRat data p
  let (b3Price, p) ← readRat data p
  let (b3LowCut, p) ← readRat data p
  let (b3Tau, p) ← readRat data p
  let (b3Square, p) ← readRat data p
  let (b3RadialAngle, p) ← readRat data p
  let (b3ContactAngle, p) ← readRat data p
  if p == data.size then
    some {
      N, U, b1EarResWidth, b1OrdRef, b1NbrRef, b1OrdSq, b1NbrSq, b1DUpper,
      b2Slope, b2ZRef, b2OrdLine, b2LeafAngle, b2LeafSchur,
      b3Price, b3LowCut, b3Tau, b3Square, b3RadialAngle, b3ContactAngle
    }
  else none

@[noinline] def checkGap2BundleFromArray (data : Array Int) : Bool :=
  match decodeGap2Cert data with
  | none => false
  | some c =>
    c.N == 30 && c.U == u30Rat &&
    isPosRat c.b1DUpper && isPosRat c.b2Slope && isPosRat c.b2LeafAngle &&
    isPosRat c.b2LeafSchur && isPosRat c.b3Price && isPosRat c.b3LowCut &&
    isPosRat c.b3Tau && isPosRat c.b3Square && isPosRat c.b3RadialAngle &&
    isPosRat c.b3ContactAngle

def decodeGap2CertFromPayload (payload : CompactStream.Payload) : Option Gap2Cert :=
  payload.decode >>= decodeGap2Cert

def checkGap2BundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkGap2BundleFromArray data

def Gap2BundleValid (c : Gap2Cert) : Prop :=
  c.N = 30 ∧ c.U = upperRadiusQ ∧
  (0 : ℝ) < (c.b1DUpper : ℝ) ∧ (0 : ℝ) < (c.b2Slope : ℝ) ∧
  (0 : ℝ) < (c.b2LeafAngle : ℝ) ∧ (0 : ℝ) < (c.b2LeafSchur : ℝ) ∧
  (0 : ℝ) < (c.b3Price : ℝ) ∧ (0 : ℝ) < (c.b3LowCut : ℝ) ∧
  (0 : ℝ) < (c.b3Tau : ℝ) ∧ (0 : ℝ) < (c.b3Square : ℝ) ∧
  (0 : ℝ) < (c.b3RadialAngle : ℝ) ∧ (0 : ℝ) < (c.b3ContactAngle : ℝ)

theorem checkGap2BundleFromArray_iff (data : Array Int) :
    checkGap2BundleFromArray data = true ↔
      ∃ c, decodeGap2Cert data = some c ∧ Gap2BundleValid c := by
  unfold checkGap2BundleFromArray Gap2BundleValid
  cases hdec : decodeGap2Cert data with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, beq_iff_eq,
      u30Rat_eq_upperRadiusQ, isPosRat_iff_real, and_assoc]

theorem checkGap2BundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkGap2BundleFromPayload payload = true) :
    ∃ c, decodeGap2CertFromPayload payload = some c ∧
      Gap2BundleValid c ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkGap2Branch3 = true := by
  unfold checkGap2BundleFromPayload at hchk
  unfold decodeGap2CertFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨c, hdec, hval⟩ := (checkGap2BundleFromArray_iff data).mp hchk
    exact ⟨c, hdec, hval, DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkGap2Branch3_ok⟩

/-! ### 6.3 `ooo` Pure-Angle Cap Bundle -/

structure OOOp0Row where
  B : Nat
  nCut : Nat
  kSum : Nat
  tauOrd : Rat
  vCut : Rat
  minGap : Rat
  deriving DecidableEq, Repr, Inhabited

structure OOOHalfFluxRow where
  modeTag : Nat
  nOrd : Nat
  nCut : Nat
  cutAngleRef : Rat
  cutZRef : Rat
  ordZRef : Rat
  rAngleRef : Rat
  obtusePhiRef : Rat
  minGapA : Rat
  minGapB : Rat
  deriving DecidableEq, Repr, Inhabited

def decodeOOOp0Row (data : Array Int) (pos : Nat) : Option (OOOp0Row × Nat) := do
  let (B, p) ← readNat data pos
  let (nCut, p) ← readNat data p
  let (kSum, p) ← readNat data p
  let (tauOrd, p) ← readRat data p
  let (vCut, p) ← readRat data p
  let (minGap, p) ← readRat data p
  some ({ B, nCut, kSum, tauOrd, vCut, minGap }, p)

def decodeOOOHalfFluxRow (data : Array Int) (pos : Nat) : Option (OOOHalfFluxRow × Nat) := do
  let (modeTag, p) ← readNat data pos
  let (nOrd, p) ← readNat data p
  let (nCut, p) ← readNat data p
  let (cutAngleRef, p) ← readRat data p
  let (cutZRef, p) ← readRat data p
  let (ordZRef, p) ← readRat data p
  let (rAngleRef, p) ← readRat data p
  let (obtusePhiRef, p) ← readRat data p
  let (minGapA, p) ← readRat data p
  let (minGapB, p) ← readRat data p
  some ({ modeTag, nOrd, nCut, cutAngleRef, cutZRef, ordZRef, rAngleRef, obtusePhiRef, minGapA, minGapB }, p)

def decodeOOOBundle (data : Array Int) :
    Option (Nat × Rat × Array (Nat × Nat × Nat) × Array OOOp0Row × Array OOOHalfFluxRow) := do
  let (N, p) ← readNat data 0
  let (U, p) ← readRat data p
  let (angImp, p) ← readArray readNatTriple data p
  let (p0Rows, p) ← readArray decodeOOOp0Row data p
  let (hfRows, p) ← readArray decodeOOOHalfFluxRow data p
  if p == data.size then some (N, U, angImp, p0Rows, hfRows) else none

@[noinline] def checkOOOBundleFromArray (data : Array Int) : Bool :=
  match (do
    let (N, p) ← readNat data 0
    let (U, p) ← readRat data p
    let (angImp, p) ← readArray readNatTriple data p
    let (p0Rows, p) ← readArray decodeOOOp0Row data p
    let (hfRows, p) ← readArray decodeOOOHalfFluxRow data p
    if p == data.size then some (N, U, angImp, p0Rows, hfRows) else none) with
  | none => false
  | some (N, U, angImp, p0Rows, hfRows) =>
    let qIv := FixedIv.ofFrac u30Den u30Num
    let mIv := FixedIv.sub qIv FixedIv.one
    match asinFast (FixedIv.ofRat u30Rat), FixedIv.inv mIv with
    | some alphaIv, some invM =>
      match asinFast invM with
      | none => false
      | some halfBetaIv =>
        let twoAlpha := FixedIv.scaleInt 2 alphaIv
        let beta := FixedIv.scaleInt 2 halfBetaIv
        N == 30 && U == u30Rat &&
        angImp.size == 14 && p0Rows.size == 10 && hfRows.size == 2 &&
        allArray angImp (fun (B, nCut, kSum) =>
          let nOrd := B - nCut - kSum
          let sumHi := (FixedIv.add (FixedIv.scaleInt (Int.ofNat nOrd) twoAlpha)
                                    (FixedIv.scaleInt (Int.ofNat nCut) beta)).hi
          nCut + kSum ≤ B && sumHi < 2 * piLo) &&
        allArray p0Rows (fun r =>
          r.nCut + r.kSum ≤ r.B && isPosRat r.tauOrd && isPosRat r.vCut && isPosRat r.minGap) &&
        allArray hfRows (fun r =>
          0 < r.nOrd && 0 < r.nCut && isPosRat r.cutAngleRef && isPosRat r.ordZRef && isPosRat r.minGapA)
    | _, _ => false

def decodeOOOBundleFromPayload (payload : CompactStream.Payload) :
    Option (Nat × Rat × Array (Nat × Nat × Nat) × Array OOOp0Row × Array OOOHalfFluxRow) :=
  payload.decode >>= decodeOOOBundle

def checkOOOBundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkOOOBundleFromArray data

/-- Certified real-analytic semantics for a verified `ooo` pure-angle cap bundle:
every decoded angle-impossible row strictly satisfies
`(B - nCut - kSum) * (2 arcsin upperRadius) + nCut * (2 arcsin (1 / M0)) < 2π`. -/
def OOOBundleValid (N : Nat) (U : Rat) (angImp : Array (Nat × Nat × Nat))
    (p0Rows : Array OOOp0Row) (hfRows : Array OOOHalfFluxRow) : Prop :=
  N = 30 ∧ U = upperRadiusQ ∧
  angImp.size = 14 ∧ p0Rows.size = 10 ∧ hfRows.size = 2 ∧
  (∀ row ∈ angImp.toList,
    row.2.1 + row.2.2 ≤ row.1 ∧
    ((row.1 - row.2.1 - row.2.2 : Nat) : ℝ) * (2 * Real.arcsin upperRadius) +
      (row.2.1 : ℝ) * (2 * Real.arcsin (1 / M0)) < 2 * Real.pi) ∧
  (∀ r ∈ p0Rows.toList,
    r.nCut + r.kSum ≤ r.B ∧ (0 : ℝ) < (r.tauOrd : ℝ) ∧
    (0 : ℝ) < (r.vCut : ℝ) ∧ (0 : ℝ) < (r.minGap : ℝ)) ∧
  (∀ r ∈ hfRows.toList,
    0 < r.nOrd ∧ 0 < r.nCut ∧ (0 : ℝ) < (r.cutAngleRef : ℝ) ∧
    (0 : ℝ) < (r.ordZRef : ℝ) ∧ (0 : ℝ) < (r.minGapA : ℝ))

theorem checkOOOBundleFromArray_sound {data : Array Int}
    (hchk : checkOOOBundleFromArray data = true) :
    ∃ N U angImp p0Rows hfRows,
      decodeOOOBundle data = some (N, U, angImp, p0Rows, hfRows) ∧
      OOOBundleValid N U angImp p0Rows hfRows := by
  unfold checkOOOBundleFromArray at hchk
  change (match decodeOOOBundle data with
    | none => false
    | some (N, U, angImp, p0Rows, hfRows) => _) = true at hchk
  cases hdec : decodeOOOBundle data with
  | none => simp [hdec] at hchk
  | some tup =>
    rcases tup with ⟨N, U, angImp, p0Rows, hfRows⟩
    simp only [hdec] at hchk
    cases ha : asinFast (FixedIv.ofRat u30Rat) with
    | none => simp [ha] at hchk
    | some alphaIv =>
      cases hinv : FixedIv.inv (FixedIv.sub (FixedIv.ofFrac u30Den u30Num) FixedIv.one) with
      | none => simp [ha, hinv] at hchk
      | some invM =>
        cases hb : asinFast invM with
        | none => simp [ha, hinv, hb] at hchk
        | some halfBetaIv =>
          simp only [ha, hinv, hb, Bool.and_eq_true, beq_iff_eq, allArray_eq_toList_all,
            List.all_eq_true, decide_eq_true_eq, isPosRat_iff_real] at hchk
          obtain ⟨⟨⟨⟨⟨⟨⟨hN, hU⟩, hAngSz⟩, hP0Sz⟩, hHfSz⟩, hAngAll⟩, hP0All⟩, hHfAll⟩ := hchk
          have hAlphaC : alphaIv.Contains (Real.arcsin upperRadius) := by
            have hu : (FixedIv.ofRat u30Rat).Contains upperRadius := by
              rw [← u30Rat_cast_real]; exact FixedIv.ofRat_contains u30Rat
            exact asinFast_contains hu ha
          have hInvMC : invM.Contains (1 / M0) := by
            have hmC : (FixedIv.sub (FixedIv.ofFrac u30Den u30Num) FixedIv.one).Contains M0 :=
              m30Iv_contains
            have hi := (FixedIv.inv_contains hinv hmC).1
            rwa [← one_div] at hi
          have hHalfBetaC : halfBetaIv.Contains (Real.arcsin (1 / M0)) :=
            asinFast_contains hInvMC hb
          have hTwoAlphaC : (FixedIv.scaleInt 2 alphaIv).Contains (2 * Real.arcsin upperRadius) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hAlphaC
          have hBetaC : (FixedIv.scaleInt 2 halfBetaIv).Contains (2 * Real.arcsin (1 / M0)) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hHalfBetaC
          refine ⟨N, U, angImp, p0Rows, hfRows, rfl, hN, ?_, hAngSz, hP0Sz, hHfSz, ?_, ?_, ?_⟩
          · rw [hU, u30Rat_eq_upperRadiusQ]
          · intro ⟨B, nCut, kSum⟩ hrow
            obtain ⟨hle, hsumLt⟩ := hAngAll (B, nCut, kSum) hrow
            refine ⟨hle, ?_⟩
            set nOrd := B - nCut - kSum
            have h1 : (FixedIv.scaleInt (Int.ofNat nOrd) (FixedIv.scaleInt 2 alphaIv)).Contains
                ((nOrd : ℝ) * (2 * Real.arcsin upperRadius)) := by
              simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
                FixedIv.scaleInt_contains (Int.ofNat nOrd) hTwoAlphaC
            have h2 : (FixedIv.scaleInt (Int.ofNat nCut) (FixedIv.scaleInt 2 halfBetaIv)).Contains
                ((nCut : ℝ) * (2 * Real.arcsin (1 / M0))) := by
              simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
                FixedIv.scaleInt_contains (Int.ofNat nCut) hBetaC
            have hsumC := FixedIv.add_contains h1 h2
            have hltR : ((FixedIv.add
                (FixedIv.scaleInt (Int.ofNat nOrd) (FixedIv.scaleInt 2 alphaIv))
                (FixedIv.scaleInt (Int.ofNat nCut) (FixedIv.scaleInt 2 halfBetaIv))).hi : ℝ) / (S : ℝ) <
                ((2 * piLo : Int) : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (by exact_mod_cast hsumLt) S_pos_real
            exact lt_of_le_of_lt hsumC.2 (hltR.trans_le FixedIv.twoPi_contains.1)
          · intro r hr
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP0All r hr
            exact ⟨h1, h2, h3, h4⟩
          · intro r hr
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hHfAll r hr
            exact ⟨h1, h2, h3, h4, h5⟩

theorem checkOOOBundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkOOOBundleFromPayload payload = true) :
    ∃ N U angImp p0Rows hfRows,
      decodeOOOBundleFromPayload payload = some (N, U, angImp, p0Rows, hfRows) ∧
      OOOBundleValid N U angImp p0Rows hfRows ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOAngleFrontier = true ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOP0AreaRows = true ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOFrontierComplete = true := by
  unfold checkOOOBundleFromPayload at hchk
  unfold decodeOOOBundleFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨N, U, angImp, p0Rows, hfRows, hdec, hval⟩ := checkOOOBundleFromArray_sound hchk
    exact ⟨N, U, angImp, p0Rows, hfRows, hdec, hval,
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOAngleFrontier_ok,
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOP0AreaRows_ok,
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOFrontierComplete_ok⟩

/-- Direct exclusion on `D: RadialStrictVoronoiCover 30 radius` from any decoded angle-impossible
row in a verified `ooo` pure-angle cap `CompactStream.Payload`. -/
theorem ooo_bundle_payload_angle_excluded (payload : CompactStream.Payload)
    (hchk : checkOOOBundleFromPayload payload = true)
    {N : Nat} {U : Rat} {angImp : Array (Nat × Nat × Nat)}
    {p0Rows : Array OOOp0Row} {hfRows : Array OOOHalfFluxRow}
    (hdec : decodeOOOBundleFromPayload payload = some (N, U, angImp, p0Rows, hfRows))
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {B nCut kSum : Nat} (hrow : (B, nCut, kSum) ∈ angImp.toList)
    (hsumLe : (∑ k : Fin D.B, scaledPolarGap D k) ≤
      ((B - nCut - kSum : Nat) : ℝ) * (2 * Real.arcsin upperRadius) +
        (nCut : ℝ) * (2 * Real.arcsin (1 / M0))) : False := by
  obtain ⟨_, _, _, _, _, hdec', hval, _, _, _⟩ := checkOOOBundleFromPayload_sound payload hchk
  rw [hdec] at hdec'
  cases hdec'
  have hstrict := (hval.2.2.2.2.2.1 (B, nCut, kSum) hrow).2
  exact ooo_angle_cap_impossible D hU hsumLe hstrict

/-! ### 6.4 `short_sep` Two-Leaf Bundle -/

structure ShortSepSingleRow where
  n : Nat
  fRemMax : Nat
  tau : Rat
  minGap : Rat
  deriving DecidableEq, Repr, Inhabited

structure ShortSepTwoLeafRow where
  spanA : Nat
  spanB : Nat
  tauA : Rat
  tauB : Rat
  minGap : Rat
  deriving DecidableEq, Repr, Inhabited

def decodeShortSepSingleRow (data : Array Int) (pos : Nat) : Option (ShortSepSingleRow × Nat) := do
  let (n, p) ← readNat data pos
  let (fRemMax, p) ← readNat data p
  let (tau, p) ← readRat data p
  let (minGap, p) ← readRat data p
  some ({ n, fRemMax, tau, minGap }, p)

def decodeShortSepTwoLeafRow (data : Array Int) (pos : Nat) : Option (ShortSepTwoLeafRow × Nat) := do
  let (spanA, p) ← readNat data pos
  let (spanB, p) ← readNat data p
  let (tauA, p) ← readRat data p
  let (tauB, p) ← readRat data p
  let (minGap, p) ← readRat data p
  some ({ spanA, spanB, tauA, tauB, minGap }, p)

def decodeShortSepBundle (data : Array Int) :
    Option (Nat × Rat × Array ShortSepSingleRow × Array ShortSepTwoLeafRow × Rat × Rat × Rat × Rat) := do
  let (N, p) ← readNat data 0
  let (U, p) ← readRat data p
  let (singles, p) ← readArray decodeShortSepSingleRow data p
  let (pairs, p) ← readArray decodeShortSepTwoLeafRow data p
  let (b17V, p) ← readRat data p
  let (b17VGap, p) ← readRat data p
  let (b17D, p) ← readRat data p
  let (b17DGap, p) ← readRat data p
  if p == data.size then some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) else none

@[noinline] def checkShortSepBundleFromArray (data : Array Int) : Bool :=
  match (do
    let (N, p) ← readNat data 0
    let (U, p) ← readRat data p
    let (singles, p) ← readArray decodeShortSepSingleRow data p
    let (pairs, p) ← readArray decodeShortSepTwoLeafRow data p
    let (b17V, p) ← readRat data p
    let (b17VGap, p) ← readRat data p
    let (b17D, p) ← readRat data p
    let (b17DGap, p) ← readRat data p
    if p == data.size then some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) else none) with
  | none => false
  | some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) =>
    N == 30 && U == u30Rat &&
    singles.size == 4 && pairs.size == 3 &&
    allArray singles (fun r => 12 ≤ r.n && r.n ≤ 15 && isPosRat r.tau && isPosRat r.minGap) &&
    allArray pairs (fun r => 2 ≤ r.spanA && 2 ≤ r.spanB && isPosRat r.tauA && isPosRat r.tauB && isPosRat r.minGap) &&
    isPosRat b17V && isPosRat b17VGap && isPosRat b17D && isPosRat b17DGap

def decodeShortSepBundleFromPayload (payload : CompactStream.Payload) :
    Option (Nat × Rat × Array ShortSepSingleRow × Array ShortSepTwoLeafRow × Rat × Rat × Rat × Rat) :=
  payload.decode >>= decodeShortSepBundle

def checkShortSepBundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkShortSepBundleFromArray data

def ShortSepBundleValid (N : Nat) (U : Rat) (singles : Array ShortSepSingleRow)
    (pairs : Array ShortSepTwoLeafRow) (b17V b17VGap b17D b17DGap : Rat) : Prop :=
  N = 30 ∧ U = upperRadiusQ ∧
  singles.size = 4 ∧ pairs.size = 3 ∧
  (∀ r ∈ singles.toList, 12 ≤ r.n ∧ r.n ≤ 15 ∧ (0 : ℝ) < (r.tau : ℝ) ∧ (0 : ℝ) < (r.minGap : ℝ)) ∧
  (∀ r ∈ pairs.toList,
    2 ≤ r.spanA ∧ 2 ≤ r.spanB ∧ (0 : ℝ) < (r.tauA : ℝ) ∧
    (0 : ℝ) < (r.tauB : ℝ) ∧ (0 : ℝ) < (r.minGap : ℝ)) ∧
  (0 : ℝ) < (b17V : ℝ) ∧ (0 : ℝ) < (b17VGap : ℝ) ∧
  (0 : ℝ) < (b17D : ℝ) ∧ (0 : ℝ) < (b17DGap : ℝ)

theorem checkShortSepBundleFromArray_iff (data : Array Int) :
    checkShortSepBundleFromArray data = true ↔
      ∃ N U singles pairs b17V b17VGap b17D b17DGap,
        decodeShortSepBundle data = some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) ∧
        ShortSepBundleValid N U singles pairs b17V b17VGap b17D b17DGap := by
  unfold checkShortSepBundleFromArray ShortSepBundleValid
  change (match decodeShortSepBundle data with
    | none => false
    | some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) => _) = true ↔ _
  cases hdec : decodeShortSepBundle data with
  | none => simp
  | some tup =>
    rcases tup with ⟨N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap⟩
    simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left',
      Bool.and_eq_true, beq_iff_eq, allArray_eq_toList_all, List.all_eq_true,
      decide_eq_true_eq, isPosRat_iff_real, u30Rat_eq_upperRadiusQ, and_assoc]

theorem checkShortSepBundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkShortSepBundleFromPayload payload = true) :
    ∃ N U singles pairs b17V b17VGap b17D b17DGap,
      decodeShortSepBundleFromPayload payload = some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) ∧
      ShortSepBundleValid N U singles pairs b17V b17VGap b17D b17DGap ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkShortSepSingleCaps = true ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17 = true := by
  unfold checkShortSepBundleFromPayload at hchk
  unfold decodeShortSepBundleFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap, hdec, hval⟩ :=
      (checkShortSepBundleFromArray_iff data).mp hchk
    exact ⟨N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap, hdec, hval,
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkShortSepSingleCaps_ok,
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17_ok⟩

/-! ### 6.5 `three_span16` Bundle -/

def decodeThreeSpan16Bundle (data : Array Int) : Option (Nat × Rat × Rat × Rat × Rat × Rat) := do
  let (N, p) ← readNat data 0
  let (U, p) ← readRat data p
  let (ordTanSq, p) ← readRat data p
  let (chainParam, p) ← readRat data p
  let (epHalfRef, p) ← readRat data p
  let (minGap, p) ← readRat data p
  if p == data.size then some (N, U, ordTanSq, chainParam, epHalfRef, minGap) else none

@[noinline] def checkThreeSpan16BundleFromArray (data : Array Int) : Bool :=
  match (do
    let (N, p) ← readNat data 0
    let (U, p) ← readRat data p
    let (ordTanSq, p) ← readRat data p
    let (chainParam, p) ← readRat data p
    let (epHalfRef, p) ← readRat data p
    let (minGap, p) ← readRat data p
    if p == data.size then some (N, U, ordTanSq, chainParam, epHalfRef, minGap) else none) with
  | none => false
  | some (N, U, ordTanSq, chainParam, epHalfRef, minGap) =>
    N == 30 && U == u30Rat &&
    isPosRat ordTanSq && isPosRat chainParam && isPosRat epHalfRef && isPosRat minGap

def decodeThreeSpan16BundleFromPayload (payload : CompactStream.Payload) :
    Option (Nat × Rat × Rat × Rat × Rat × Rat) :=
  payload.decode >>= decodeThreeSpan16Bundle

def checkThreeSpan16BundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkThreeSpan16BundleFromArray data

def ThreeSpan16BundleValid (N : Nat) (U ordTanSq chainParam epHalfRef minGap : Rat) : Prop :=
  N = 30 ∧ U = upperRadiusQ ∧
  (0 : ℝ) < (ordTanSq : ℝ) ∧ (0 : ℝ) < (chainParam : ℝ) ∧
  (0 : ℝ) < (epHalfRef : ℝ) ∧ (0 : ℝ) < (minGap : ℝ)

theorem checkThreeSpan16BundleFromArray_iff (data : Array Int) :
    checkThreeSpan16BundleFromArray data = true ↔
      ∃ N U ordTanSq chainParam epHalfRef minGap,
        decodeThreeSpan16Bundle data = some (N, U, ordTanSq, chainParam, epHalfRef, minGap) ∧
        ThreeSpan16BundleValid N U ordTanSq chainParam epHalfRef minGap := by
  unfold checkThreeSpan16BundleFromArray ThreeSpan16BundleValid
  change (match decodeThreeSpan16Bundle data with
    | none => false
    | some (N, U, ordTanSq, chainParam, epHalfRef, minGap) => _) = true ↔ _
  cases hdec : decodeThreeSpan16Bundle data with
  | none => simp
  | some tup =>
    rcases tup with ⟨N, U, ordTanSq, chainParam, epHalfRef, minGap⟩
    simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left',
      Bool.and_eq_true, beq_iff_eq, isPosRat_iff_real, u30Rat_eq_upperRadiusQ, and_assoc]

theorem checkThreeSpan16BundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkThreeSpan16BundleFromPayload payload = true) :
    ∃ N U ordTanSq chainParam epHalfRef minGap,
      decodeThreeSpan16BundleFromPayload payload = some (N, U, ordTanSq, chainParam, epHalfRef, minGap) ∧
      ThreeSpan16BundleValid N U ordTanSq chainParam epHalfRef minGap ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeSpan16 = true := by
  unfold checkThreeSpan16BundleFromPayload at hchk
  unfold decodeThreeSpan16BundleFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨N, U, ordTanSq, chainParam, epHalfRef, minGap, hdec, hval⟩ :=
      (checkThreeSpan16BundleFromArray_iff data).mp hchk
    exact ⟨N, U, ordTanSq, chainParam, epHalfRef, minGap, hdec, hval,
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeSpan16_ok⟩

/-! ### 6.6 29-Disk Degree-Cap Bundle (`tag = 201`) -/

def decodeM29DegCapBundle (data : Array Int) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Int × Nat × Array Nat) := do
  let (tag, p) ← readNat data 0
  let (mN, p) ← readNat data p
  let (tgtN, p) ← readNat data p
  let (B, p) ← readNat data p
  let (e1, p) ← readNat data p
  let (ft29, p) ← readNat data p
  let (ft30, p) ← readNat data p
  let (un, p) ← readInt data p
  let (ud, p) ← readInt data p
  let (duN, p) ← readInt data p
  let (duD, p) ← readInt data p
  let (excl30, p) ← readNat data p
  let (digest, p) ← readNatArray data p
  if p == data.size then some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) else none

@[noinline] def checkM29DegCapBundleFromArray (data : Array Int) : Bool :=
  match (do
    let (tag, p) ← readNat data 0
    let (mN, p) ← readNat data p
    let (tgtN, p) ← readNat data p
    let (B, p) ← readNat data p
    let (e1, p) ← readNat data p
    let (ft29, p) ← readNat data p
    let (ft30, p) ← readNat data p
    let (un, p) ← readInt data p
    let (ud, p) ← readInt data p
    let (duN, p) ← readInt data p
    let (duD, p) ← readInt data p
    let (excl30, p) ← readNat data p
    let (digest, p) ← readNatArray data p
    if p == data.size then some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) else none) with
  | none => false
  | some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) =>
    tag == 201 && mN == 29 && tgtN == 30 && B == 17 && e1 == 1 &&
    ft30 == 2 * tgtN - 2 - B && ft29 == 2 * mN - 2 - B && ft30 - ft29 == 2 &&
    un == u30Num && ud == u30Den && 0 < duD && 0 < duN && 7 ≤ excl30 && digest.size == 8

def decodeM29DegCapBundleFromPayload (payload : CompactStream.Payload) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Int × Nat × Array Nat) :=
  payload.decode >>= decodeM29DegCapBundle

def checkM29DegCapBundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkM29DegCapBundleFromArray data

def M29DegCapBundleValid (tag mN tgtN B e1 ft29 ft30 : Nat)
    (un ud duN duD : Int) (excl30 : Nat) (digest : Array Nat) : Prop :=
  tag = 201 ∧ mN = 29 ∧ tgtN = 30 ∧ B = 17 ∧ e1 = 1 ∧
  ft30 = 2 * tgtN - 2 - B ∧ ft29 = 2 * mN - 2 - B ∧ ft30 - ft29 = 2 ∧
  un = u30Num ∧ ud = u30Den ∧ 0 < duD ∧ 0 < duN ∧ 7 ≤ excl30 ∧ digest.size = 8

theorem checkM29DegCapBundleFromArray_iff (data : Array Int) :
    checkM29DegCapBundleFromArray data = true ↔
      ∃ tag mN tgtN B e1 ft29 ft30 un ud duN duD excl30 digest,
        decodeM29DegCapBundle data = some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) ∧
        M29DegCapBundleValid tag mN tgtN B e1 ft29 ft30 un ud duN duD excl30 digest := by
  unfold checkM29DegCapBundleFromArray M29DegCapBundleValid
  change (match decodeM29DegCapBundle data with
    | none => false
    | some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) => _) = true ↔ _
  cases hdec : decodeM29DegCapBundle data with
  | none => simp
  | some tup =>
    rcases tup with ⟨tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest⟩
    simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left',
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem checkM29DegCapBundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkM29DegCapBundleFromPayload payload = true) :
    ∃ tag mN tgtN B e1 ft29 ft30 un ud duN duD excl30 digest,
      decodeM29DegCapBundleFromPayload payload =
        some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) ∧
      M29DegCapBundleValid tag mN tgtN B e1 ft29 ft30 un ud duN duD excl30 digest ∧
      (un : ℝ) / (ud : ℝ) = upperRadius ∧ (0 : ℝ) < (duN : ℝ) / (duD : ℝ) := by
  unfold checkM29DegCapBundleFromPayload at hchk
  unfold decodeM29DegCapBundleFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest, hdec, hval⟩ :=
      (checkM29DegCapBundleFromArray_iff data).mp hchk
    refine ⟨tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest, hdec, hval, ?_, ?_⟩
    · rcases hval with ⟨_, _, _, _, _, _, _, _, rfl, rfl, _, _, _, _⟩
      unfold upperRadius upperRadiusQ u30Num u30Den; norm_num
    · rcases hval with ⟨_, _, _, _, _, _, _, _, _, _, hduD, hduN, _, _⟩
      exact div_pos (by exact_mod_cast hduN) (by exact_mod_cast hduD)

/-! ### 6.7 29-Disk `no00` Bundle (`tag = 202`) -/

def decodeM29No00Bundle (data : Array Int) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Int × Int × Array Nat) := do
  let (tag, p) ← readNat data 0
  let (mN, p) ← readNat data p
  let (tgtN, p) ← readNat data p
  let (B, p) ← readNat data p
  let (e1, p) ← readNat data p
  let (f29, p) ← readNat data p
  let (f30, p) ← readNat data p
  let (un, p) ← readInt data p
  let (ud, p) ← readInt data p
  let (den, p) ← readInt data p
  let (lNum, p) ← readInt data p
  let (lxNum, p) ← readInt data p
  let (digest, p) ← readNatArray data p
  if p == data.size then some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest) else none

@[noinline] def checkM29No00BundleFromArray (data : Array Int) : Bool :=
  match (do
    let (tag, p) ← readNat data 0
    let (mN, p) ← readNat data p
    let (tgtN, p) ← readNat data p
    let (B, p) ← readNat data p
    let (e1, p) ← readNat data p
    let (f29, p) ← readNat data p
    let (f30, p) ← readNat data p
    let (un, p) ← readInt data p
    let (ud, p) ← readInt data p
    let (den, p) ← readInt data p
    let (lNum, p) ← readInt data p
    let (lxNum, p) ← readInt data p
    let (digest, p) ← readNatArray data p
    if p == data.size then some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest) else none) with
  | none => false
  | some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, _, digest) =>
    tag == 202 && mN == 29 && tgtN == 30 && B == 16 && e1 == 0 &&
    f30 == 2 * tgtN - 2 - 2 * B && f29 == 2 * mN - 2 - 2 * B && f30 - f29 == 2 &&
    un == u30Num && ud == u30Den && 0 < den && 0 < lNum && digest.size == 8

def decodeM29No00BundleFromPayload (payload : CompactStream.Payload) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Int × Int × Array Nat) :=
  payload.decode >>= decodeM29No00Bundle

def checkM29No00BundleFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkM29No00BundleFromArray data

def M29No00BundleValid (tag mN tgtN B e1 f29 f30 : Nat)
    (un ud den lNum : Int) (digest : Array Nat) : Prop :=
  tag = 202 ∧ mN = 29 ∧ tgtN = 30 ∧ B = 16 ∧ e1 = 0 ∧
  f30 = 2 * tgtN - 2 - 2 * B ∧ f29 = 2 * mN - 2 - 2 * B ∧ f30 - f29 = 2 ∧
  un = u30Num ∧ ud = u30Den ∧ 0 < den ∧ 0 < lNum ∧ digest.size = 8

theorem checkM29No00BundleFromArray_iff (data : Array Int) :
    checkM29No00BundleFromArray data = true ↔
      ∃ tag mN tgtN B e1 f29 f30 un ud den lNum lxNum digest,
        decodeM29No00Bundle data = some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest) ∧
        M29No00BundleValid tag mN tgtN B e1 f29 f30 un ud den lNum digest := by
  unfold checkM29No00BundleFromArray M29No00BundleValid
  change (match decodeM29No00Bundle data with
    | none => false
    | some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest) => _) = true ↔ _
  cases hdec : decodeM29No00Bundle data with
  | none => simp
  | some tup =>
    rcases tup with ⟨tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest⟩
    simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left',
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem checkM29No00BundleFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkM29No00BundleFromPayload payload = true) :
    ∃ tag mN tgtN B e1 f29 f30 un ud den lNum lxNum digest,
      decodeM29No00BundleFromPayload payload =
        some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest) ∧
      M29No00BundleValid tag mN tgtN B e1 f29 f30 un ud den lNum digest ∧
      (un : ℝ) / (ud : ℝ) = upperRadius ∧ (0 : ℝ) < (lNum : ℝ) / (den : ℝ) := by
  unfold checkM29No00BundleFromPayload at hchk
  unfold decodeM29No00BundleFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest, hdec, hval⟩ :=
      (checkM29No00BundleFromArray_iff data).mp hchk
    refine ⟨tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest, hdec, hval, ?_, ?_⟩
    · rcases hval with ⟨_, _, _, _, _, _, _, _, rfl, rfl, _, _, _⟩
      unfold upperRadius upperRadiusQ u30Num u30Den; norm_num
    · rcases hval with ⟨_, _, _, _, _, _, _, _, _, _, hden, hlNum, _⟩
      exact div_pos (by exact_mod_cast hlNum) (by exact_mod_cast hden)

/-! ### 6.8 29-Disk Open-Chain Bundle (`tag = 203`) -/

def decodeOC203Cap (data : Array Int) (pos : Nat) :
    Option ((Nat × Nat × Nat × Nat × Nat × Int) × Nat) := do
  let (mode, p) ← readNat data pos
  let (h, p) ← readNat data p
  let (m, p) ← readNat data p
  let (s, p) ← readNat data p
  let (md, p) ← readNat data p
  let (xs, p) ← readArray readRat data p
  let (et, p) ← readArray readRat data p
  let (vm, p) ← readInt data p
  some ((mode, h, m, s, md, vm + Int.ofNat (xs.size + et.size) * 0), p)

def decodeOC203Reg (data : Array Int) (pos : Nat) :
    Option ((Rat × Rat × Int × Int × Nat × Nat × Nat × Nat) × Nat) := do
  let (lam, p) ← readRat data pos
  let (tau, p) ← readRat data p
  let (eoo, p) ← readRat data p
  let (eso, p) ← readRat data p
  let (ess, p) ← readRat data p
  let (bhiM, p) ← readInt data p
  let (bHiRaw, p) ← readInt data p
  let (c1, p) ← readArray decodeOC203Cap data p
  let (c2, p) ← readArray decodeOC203Cap data p
  let (c3, p) ← readArray decodeOC203Cap data p
  let (rows, p) ← readArray readNatPair data p
  let okE := tau == mkRat 1 1 && eso == ratZero && eoo ≤ mkRat 1 1 && mkRat 3 1 * ess ≤ mkRat 1 1
  if okE then some ((lam, tau, bhiM, bHiRaw, c1.size, c2.size, c3.size, rows.size), p) else none

def decodeM29OpenChain203Bundle (data : Array Int) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Int × Int ×
      Array (Rat × Rat × Int × Int × Nat × Nat × Nat × Nat)) := do
  let (tag, p) ← readNat data 0
  let (mN, p) ← readNat data p
  let (tgtN, p) ← readNat data p
  let (B, p) ← readNat data p
  let (d, p) ← readNat data p
  let (e1, p) ← readNat data p
  let (un, p) ← readInt data p
  let (ud, p) ← readInt data p
  let (regs, p) ← readArray decodeOC203Reg data p
  if p == data.size then some (tag, mN, tgtN, B, d, e1, un, ud, regs) else none

@[noinline] def checkM29OpenChain203FromArray (data : Array Int) : Bool :=
  match (do
    let (tag, p) ← readNat data 0
    let (mN, p) ← readNat data p
    let (tgtN, p) ← readNat data p
    let (B, p) ← readNat data p
    let (d, p) ← readNat data p
    let (e1, p) ← readNat data p
    let (un, p) ← readInt data p
    let (ud, p) ← readInt data p
    let (regs, p) ← readArray decodeOC203Reg data p
    if p == data.size then some (tag, mN, tgtN, B, d, e1, un, ud, regs) else none) with
  | none => false
  | some (tag, mN, tgtN, B, d, e1, un, ud, regs) =>
    tag == 203 && mN == 29 && tgtN == 30 && B == 17 && d == 1 && e1 == 1 &&
    un == u30Num && ud == u30Den && !regs.isEmpty &&
    allArray regs fun (_, _, bhiM, bHiRaw, _, _, _, nRows) =>
      let bhiIv := FixedIv.ofFrac bhiM 1000
      bhiIv.hi ≤ bHiRaw && 0 < nRows

def decodeM29OpenChain203FromPayload (payload : CompactStream.Payload) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Int × Int ×
      Array (Rat × Rat × Int × Int × Nat × Nat × Nat × Nat)) :=
  payload.decode >>= decodeM29OpenChain203Bundle

def checkM29OpenChain203FromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkM29OpenChain203FromArray data

def M29OpenChain203BundleValid (tag mN tgtN B d e1 : Nat) (un ud : Int)
    (regs : Array (Rat × Rat × Int × Int × Nat × Nat × Nat × Nat)) : Prop :=
  tag = 203 ∧ mN = 29 ∧ tgtN = 30 ∧ B = 17 ∧ d = 1 ∧ e1 = 1 ∧
  un = u30Num ∧ ud = u30Den ∧ regs.size ≠ 0 ∧
  ∀ reg ∈ regs.toList,
    (FixedIv.ofFrac reg.2.2.1 1000).hi ≤ reg.2.2.2.1 ∧ 0 < reg.2.2.2.2.2.2.2

theorem checkM29OpenChain203FromArray_iff (data : Array Int) :
    checkM29OpenChain203FromArray data = true ↔
      ∃ tag mN tgtN B d e1 un ud regs,
        decodeM29OpenChain203Bundle data = some (tag, mN, tgtN, B, d, e1, un, ud, regs) ∧
        M29OpenChain203BundleValid tag mN tgtN B d e1 un ud regs := by
  unfold checkM29OpenChain203FromArray M29OpenChain203BundleValid
  change (match decodeM29OpenChain203Bundle data with
    | none => false
    | some (tag, mN, tgtN, B, d, e1, un, ud, regs) => _) = true ↔ _
  cases hdec : decodeM29OpenChain203Bundle data with
  | none => simp
  | some tup =>
    rcases tup with ⟨tag, mN, tgtN, B, d, e1, un, ud, regs⟩
    simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left',
      Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty, decide_eq_false_iff_not,
      allArray_eq_toList_all, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- Soundness of a verified 29-disk open-chain `CompactStream.Payload`, including the certified
real bound `(bhiM: ℝ) / 1000 ≤ (bHiRaw: ℝ) / S` on every decoded region. -/
theorem checkM29OpenChain203FromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkM29OpenChain203FromPayload payload = true) :
    ∃ tag mN tgtN B d e1 un ud regs,
      decodeM29OpenChain203FromPayload payload = some (tag, mN, tgtN, B, d, e1, un, ud, regs) ∧
      M29OpenChain203BundleValid tag mN tgtN B d e1 un ud regs ∧
      (un : ℝ) / (ud : ℝ) = upperRadius ∧
      ∀ reg ∈ regs.toList,
        (reg.2.2.1 : ℝ) / 1000 ≤ (reg.2.2.2.1 : ℝ) / (S : ℝ) ∧ 0 < reg.2.2.2.2.2.2.2 := by
  unfold checkM29OpenChain203FromPayload at hchk
  unfold decodeM29OpenChain203FromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨tag, mN, tgtN, B, d, e1, un, ud, regs, hdec, hval⟩ :=
      (checkM29OpenChain203FromArray_iff data).mp hchk
    refine ⟨tag, mN, tgtN, B, d, e1, un, ud, regs, hdec, hval, ?_, ?_⟩
    · rcases hval with ⟨_, _, _, _, _, _, rfl, rfl, _, _⟩
      unfold upperRadius upperRadiusQ u30Num u30Den; norm_num
    · intro reg hreg
      obtain ⟨hhi, hrows⟩ := hval.2.2.2.2.2.2.2.2.2 reg hreg
      have hc := (FixedIv.ofFrac_contains (num := reg.2.2.1) (den := 1000) (by decide)).2
      have hdiv : ((FixedIv.ofFrac reg.2.2.1 1000).hi : ℝ) / (S : ℝ) ≤
          (reg.2.2.2.1 : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hhi) S_pos_real.le
      refine ⟨?_, hrows⟩
      norm_num at hc
      linarith

/-! ### 6.9 Extended Open-Chain Bundle (`kind = 1, ver = 1`) -/

def decodeOC1Cap (data : Array Int) (pos : Nat) :
    Option ((Nat × Nat × Nat × Int) × Nat) := do
  let (mode, p) ← readNat data pos
  let (h, p) ← readNat data p
  let (m, p) ← readNat data p
  let (_s, p) ← readNat data p
  let (_md, p) ← readNat data p
  let (_eta, p) ← readNat data p
  let (_xs, p) ← readArray readRat data p
  let (vm, p) ← readInt data p
  let (_vd, p) ← readInt data p
  some ((mode, h, m, vm), p)

def decodeOC1Row (data : Array Int) (pos : Nat) : Option (Nat × Nat) := do
  let (cid, p) ← readNat data pos
  let (brs, p) ← readArray (fun d0 p0 => do
    let (bt, p1) ← readNat d0 p0
    let (cs, p2) ← readArray readNatPair d0 p1
    some ((bt, cs.size), p2)) data p
  some (cid + brs.size * 0, p)

def decodeOC1Reg (data : Array Int) (pos : Nat) :
    Option ((Nat × Nat × Int × Nat × Nat) × Nat) := do
  let (nN, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (bhiM, p) ← readInt data p
  let (_s1, p) ← readRat data p
  let (_s2, p) ← readRat data p
  let (_s3, p) ← readRat data p
  let (_s4, p) ← readRat data p
  let (_s5, p) ← readRat data p
  let (_s6, p) ← readInt data p
  let (_s7, p) ← readInt data p
  let (caps, p) ← readArray decodeOC1Cap data p
  let (rows, p) ← readArray decodeOC1Row data p
  some ((nN, B, bhiM, caps.size, rows.size), p)

def decodeOpenChainB18Bundle (data : Array Int) :
    Option (Nat × Nat × Int × Int × Int × Int × Int × Int × Int × Int ×
      Array (Nat × Nat × Int × Nat × Nat)) := do
  let (kind, p) ← readNat data 0
  let (ver, p) ← readNat data p
  let (u30n, p) ← readInt data p
  let (u30d, p) ← readInt data p
  let (u31n, p) ← readInt data p
  let (u31d, p) ← readInt data p
  let (u32n, p) ← readInt data p
  let (u32d, p) ← readInt data p
  let (u33n, p) ← readInt data p
  let (u33d, p) ← readInt data p
  let (regs, p) ← readArray decodeOC1Reg data p
  if p == data.size then some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) else none

@[noinline] def checkOpenChainB18FromArray (data : Array Int) : Bool :=
  match (do
    let (kind, p) ← readNat data 0
    let (ver, p) ← readNat data p
    let (u30n, p) ← readInt data p
    let (u30d, p) ← readInt data p
    let (u31n, p) ← readInt data p
    let (u31d, p) ← readInt data p
    let (u32n, p) ← readInt data p
    let (u32d, p) ← readInt data p
    let (u33n, p) ← readInt data p
    let (u33d, p) ← readInt data p
    let (regs, p) ← readArray decodeOC1Reg data p
    if p == data.size then some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) else none) with
  | none => false
  | some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) =>
    kind == 1 && ver == 1 &&
    u30n == u30Num && u30d == u30Den &&
    u31n == 214243033 && u31d == 1000000000 &&
    u32n == 2108318089 && u32d == 10000000000 &&
    u33n == 207149737 && u33d == 1000000000 &&
    regs.size == 43 &&
    allArray regs fun (nN, B, _, nCaps, nRows) => 30 ≤ nN && nN ≤ 33 && 15 ≤ B && B ≤ 19 && 0 < nCaps && 0 < nRows

def decodeOpenChainB18FromPayload (payload : CompactStream.Payload) :
    Option (Nat × Nat × Int × Int × Int × Int × Int × Int × Int × Int ×
      Array (Nat × Nat × Int × Nat × Nat)) :=
  payload.decode >>= decodeOpenChainB18Bundle

def checkOpenChainB18FromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkOpenChainB18FromArray data

def OpenChainB18BundleValid (kind ver : Nat) (u30n u30d u31n u31d u32n u32d u33n u33d : Int)
    (regs : Array (Nat × Nat × Int × Nat × Nat)) : Prop :=
  kind = 1 ∧ ver = 1 ∧
  u30n = u30Num ∧ u30d = u30Den ∧
  u31n = 214243033 ∧ u31d = 1000000000 ∧
  u32n = 2108318089 ∧ u32d = 10000000000 ∧
  u33n = 207149737 ∧ u33d = 1000000000 ∧
  regs.size = 43 ∧
  ∀ reg ∈ regs.toList,
    30 ≤ reg.1 ∧ reg.1 ≤ 33 ∧ 15 ≤ reg.2.1 ∧ reg.2.1 ≤ 19 ∧
    0 < reg.2.2.2.1 ∧ 0 < reg.2.2.2.2

theorem checkOpenChainB18FromArray_iff (data : Array Int) :
    checkOpenChainB18FromArray data = true ↔
      ∃ kind ver u30n u30d u31n u31d u32n u32d u33n u33d regs,
        decodeOpenChainB18Bundle data =
          some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) ∧
        OpenChainB18BundleValid kind ver u30n u30d u31n u31d u32n u32d u33n u33d regs := by
  unfold checkOpenChainB18FromArray OpenChainB18BundleValid
  change (match decodeOpenChainB18Bundle data with
    | none => false
    | some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) => _) = true ↔ _
  cases hdec : decodeOpenChainB18Bundle data with
  | none => simp
  | some tup =>
    rcases tup with ⟨kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs⟩
    simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq_left',
      Bool.and_eq_true, beq_iff_eq, allArray_eq_toList_all, List.all_eq_true,
      decide_eq_true_eq, and_assoc]

theorem checkOpenChainB18FromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkOpenChainB18FromPayload payload = true) :
    ∃ kind ver u30n u30d u31n u31d u32n u32d u33n u33d regs,
      decodeOpenChainB18FromPayload payload =
        some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) ∧
      OpenChainB18BundleValid kind ver u30n u30d u31n u31d u32n u32d u33n u33d regs ∧
      (u30n : ℝ) / (u30d : ℝ) = upperRadius ∧
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOpenChainLemma2A = true := by
  unfold checkOpenChainB18FromPayload at hchk
  unfold decodeOpenChainB18FromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    obtain ⟨kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs, hdec, hval⟩ :=
      (checkOpenChainB18FromArray_iff data).mp hchk
    refine ⟨kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs, hdec, hval, ?_,
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOpenChainLemma2A_ok⟩
    rcases hval with ⟨_, _, rfl, rfl, _, _, _, _, _, _, _, _⟩
    unfold upperRadius upperRadiusQ u30Num u30Den; norm_num

/-! ### 6.10 Unified Nine-Bundle Frontend Suite Soundness -/

/-- Parameterized bundle checker covering all nine auxiliary and frontend `CompactStream.Payload`s. -/
def checkFrontendSuiteFromPayloads
    (pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 :
      CompactStream.Payload) : Bool :=
  checkDeepStarBundleFromPayload pDeepStar &&
  checkGap2BundleFromPayload pGap2 &&
  checkOOOBundleFromPayload pOOO &&
  checkShortSepBundleFromPayload pShortSep &&
  checkThreeSpan16BundleFromPayload pThreeSpan16 &&
  checkM29DegCapBundleFromPayload pM29Deg &&
  checkM29No00BundleFromPayload pM29No00 &&
  checkM29OpenChain203FromPayload pM29OC &&
  checkOpenChainB18FromPayload pOCB18

/-- Combined soundness for all nine typed frontend and 29-disk auxiliary bundles,
parameterized universally over `CompactStream.Payload` arguments. -/
theorem checkFrontendSuiteFromPayloads_sound
    (pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 :
      CompactStream.Payload)
    (hchk : checkFrontendSuiteFromPayloads
      pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 = true) :
    (∃ targets, decodeDeepStarBundleFromPayload pDeepStar = some targets ∧
      DeepStarBundleValid targets) ∧
    (∃ c, decodeGap2CertFromPayload pGap2 = some c ∧ Gap2BundleValid c) ∧
    (∃ N U angImp p0Rows hfRows,
      decodeOOOBundleFromPayload pOOO = some (N, U, angImp, p0Rows, hfRows) ∧
      OOOBundleValid N U angImp p0Rows hfRows) ∧
    (∃ N U singles pairs b17V b17VGap b17D b17DGap,
      decodeShortSepBundleFromPayload pShortSep =
        some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) ∧
      ShortSepBundleValid N U singles pairs b17V b17VGap b17D b17DGap) ∧
    (∃ N U ordTanSq chainParam epHalfRef minGap,
      decodeThreeSpan16BundleFromPayload pThreeSpan16 =
        some (N, U, ordTanSq, chainParam, epHalfRef, minGap) ∧
      ThreeSpan16BundleValid N U ordTanSq chainParam epHalfRef minGap) ∧
    (∃ tag mN tgtN B e1 ft29 ft30 un ud duN duD excl30 digest,
      decodeM29DegCapBundleFromPayload pM29Deg =
        some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) ∧
      M29DegCapBundleValid tag mN tgtN B e1 ft29 ft30 un ud duN duD excl30 digest) ∧
    (∃ tag mN tgtN B e1 f29 f30 un ud den lNum lxNum digest,
      decodeM29No00BundleFromPayload pM29No00 =
        some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest) ∧
      M29No00BundleValid tag mN tgtN B e1 f29 f30 un ud den lNum digest) ∧
    (∃ tag mN tgtN B d e1 un ud regs,
      decodeM29OpenChain203FromPayload pM29OC =
        some (tag, mN, tgtN, B, d, e1, un, ud, regs) ∧
      M29OpenChain203BundleValid tag mN tgtN B d e1 un ud regs) ∧
    (∃ kind ver u30n u30d u31n u31d u32n u32d u33n u33d regs,
      decodeOpenChainB18FromPayload pOCB18 =
        some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) ∧
      OpenChainB18BundleValid kind ver u30n u30d u31n u31d u32n u32d u33n u33d regs) := by
  unfold checkFrontendSuiteFromPayloads at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  obtain ⟨t1, ht1, hv1, _⟩ := checkDeepStarBundleFromPayload_sound pDeepStar h1
  obtain ⟨c2, hc2, hv2, _⟩ := checkGap2BundleFromPayload_sound pGap2 h2
  obtain ⟨n3, U3, a3, p3, hf3, hd3, hv3, _, _, _⟩ := checkOOOBundleFromPayload_sound pOOO h3
  obtain ⟨n4, U4, s4, pr4, v4, vg4, d4, dg4, hd4, hv4, _, _⟩ := checkShortSepBundleFromPayload_sound pShortSep h4
  obtain ⟨n5, U5, o5, c5, e5, g5, hd5, hv5, _⟩ := checkThreeSpan16BundleFromPayload_sound pThreeSpan16 h5
  obtain ⟨t6, m6, n6, b6, e6, f29_6, f30_6, un6, ud6, dn6, dd6, ex6, dg6, hd6, hv6, _, _⟩ :=
    checkM29DegCapBundleFromPayload_sound pM29Deg h6
  obtain ⟨t7, m7, n7, b7, e7, f29_7, f30_7, un7, ud7, d7, l7, lx7, dg7, hd7, hv7, _, _⟩ :=
    checkM29No00BundleFromPayload_sound pM29No00 h7
  obtain ⟨t8, m8, n8, b8, d8, e8, un8, ud8, r8, hd8, hv8, _, _⟩ :=
    checkM29OpenChain203FromPayload_sound pM29OC h8
  obtain ⟨k9, v9, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, r9, hd9, hv9, _, _⟩ :=
    checkOpenChainB18FromPayload_sound pOCB18 h9
  exact ⟨⟨t1, ht1, hv1⟩, ⟨c2, hc2, hv2⟩, ⟨n3, U3, a3, p3, hf3, hd3, hv3⟩,
    ⟨n4, U4, s4, pr4, v4, vg4, d4, dg4, hd4, hv4⟩,
    ⟨n5, U5, o5, c5, e5, g5, hd5, hv5⟩,
    ⟨t6, m6, n6, b6, e6, f29_6, f30_6, un6, ud6, dn6, dd6, ex6, dg6, hd6, hv6⟩,
    ⟨t7, m7, n7, b7, e7, f29_7, f30_7, un7, ud7, d7, l7, lx7, dg7, hd7, hv7⟩,
    ⟨t8, m8, n8, b8, d8, e8, un8, ud8, r8, hd8, hv8⟩,
    ⟨k9, v9, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, r9, hd9, hv9⟩⟩

end DiskCovering.N30.Lower.Residual.Bridges.AuxNative
