module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace DiskCovering.Exact.Certificate.FastBitset64

/-- Bit test on `UInt64` for `i < 64`. -/
@[inline] def bit64 (x : UInt64) (i : Nat) : Bool :=
  ((x >>> i.toUInt64) &&& 1) != 0

private theorem toNat_toUInt64_of_lt {i : Nat} (hi : i < 64) : i.toUInt64.toNat = i := by
  have hlt : i < 2 ^ 64 := lt_trans hi (by decide)
  change i % 2 ^ 64 = i
  exact Nat.mod_eq_of_lt hlt

theorem bit64_eq_testBit (x : UInt64) {i : Nat} (hi : i < 64) :
    bit64 x i = x.toNat.testBit i := by
  unfold bit64
  have hshift : (x >>> i.toUInt64).toNat = x.toNat >>> i := by
    rw [UInt64.toNat_shiftRight, toNat_toUInt64_of_lt hi, Nat.mod_eq_of_lt hi]
  have hand : ((x >>> i.toUInt64) &&& 1).toNat = (x.toNat >>> i) &&& 1 := by
    rw [UInt64.toNat_and, hshift]; rfl
  have hval : ((x >>> i.toUInt64) &&& 1).toNat = (x.toNat >>> i) % 2 := by
    rw [hand, Nat.and_one_is_mod]
  have htb : x.toNat.testBit i = (((x.toNat >>> i) % 2) != 0) := by
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  rw [htb, ← hval]
  cases h : ((x >>> i.toUInt64) &&& 1 == 0) with
  | true =>
    have h0 : (x >>> i.toUInt64) &&& 1 = 0 := eq_of_beq h
    simp [h0]
  | false =>
    have hne0 : (x >>> i.toUInt64) &&& 1 ≠ 0 := fun e => by simp [e] at h
    have hn : ((x >>> i.toUInt64) &&& 1).toNat ≠ 0 := fun e =>
      hne0 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq e))
    have hneNat : (((x >>> i.toUInt64) &&& 1).toNat != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      exact hn
    rw [hneNat]
    simp [bne, h]

theorem bit64_zero (i : Nat) (hi : i < 64) : bit64 0 i = false := by
  rw [bit64_eq_testBit _ hi]; simp

theorem bit64_or (x y : UInt64) {i : Nat} (hi : i < 64) :
    bit64 (x ||| y) i = (bit64 x i || bit64 y i) := by
  rw [bit64_eq_testBit _ hi, bit64_eq_testBit _ hi, bit64_eq_testBit _ hi,
      UInt64.toNat_or, Nat.testBit_or]

theorem bit64_and (x y : UInt64) {i : Nat} (hi : i < 64) :
    bit64 (x &&& y) i = (bit64 x i && bit64 y i) := by
  rw [bit64_eq_testBit _ hi, bit64_eq_testBit _ hi, bit64_eq_testBit _ hi,
      UInt64.toNat_and, Nat.testBit_and]

theorem bit64_complement (x : UInt64) {i : Nat} (hi : i < 64) :
    bit64 (~~~ x) i = !(bit64 x i) := by
  rw [bit64_eq_testBit _ hi, bit64_eq_testBit _ hi]
  change (~~~ x.toBitVec).getLsbD i = !(x.toBitVec.getLsbD i)
  simp [hi]

theorem bit64_one_shiftLeft {j i : Nat} (hj : j < 64) (hi : i < 64) :
    bit64 ((1 : UInt64) <<< j.toUInt64) i = decide (j = i) := by
  rw [bit64_eq_testBit _ hi]
  have hval : ((1 : UInt64) <<< j.toUInt64).toNat = 2 ^ j := by
    rw [UInt64.toNat_shiftLeft, toNat_toUInt64_of_lt hj, Nat.mod_eq_of_lt hj]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)
  rw [hval, Nat.testBit_two_pow]

theorem ui64_eq_zero_iff (x : UInt64) :
    x = 0 ↔ ∀ i : Fin 64, bit64 x i.val = false := by
  constructor
  · intro h i; rw [h]; exact bit64_zero i.val i.isLt
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    change x.toNat.testBit i = (0 : Nat).testBit i
    by_cases hi : i < 64
    · have := h ⟨i, hi⟩
      rw [bit64_eq_testBit _ hi] at this
      simpa using this
    · have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      have hge : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hge)]

theorem ui64_subset_iff (x y : UInt64) :
    (x &&& y = x) ↔ ∀ i : Fin 64, bit64 x i.val = true → bit64 y i.val = true := by
  constructor
  · intro h i hx
    have := congrArg (fun z => bit64 z i.val) h
    rw [bit64_and _ _ i.isLt, hx, Bool.true_and] at this
    exact this
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    change (x &&& y).toNat.testBit i = x.toNat.testBit i
    by_cases hi : i < 64
    · rw [← bit64_eq_testBit _ hi, ← bit64_eq_testBit _ hi, bit64_and _ _ hi]
      cases hx : bit64 x i with
      | false => simp
      | true => simp [h ⟨i, hi⟩ hx]
    · have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      have hxy : (x &&& y).toNat < 2 ^ 64 := (x &&& y).toBitVec.isLt
      have hge : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hxy hge),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hge)]

theorem ui64_disjoint_iff (x y : UInt64) :
    (x &&& y = 0) ↔ ∀ i : Fin 64, bit64 x i.val = true → bit64 y i.val = false := by
  rw [ui64_eq_zero_iff]
  constructor
  · intro h i hx
    have := h i
    rw [bit64_and _ _ i.isLt, hx, Bool.true_and] at this
    exact this
  · intro h i
    rw [bit64_and _ _ i.isLt]
    cases hx : bit64 x i.val with
    | false => rfl
    | true => exact h i hx

/-- Bit test in a 3-word (`192`-bit) `UInt64` bitset. -/
@[inline] def bit3 (w0 w1 w2 : UInt64) (i : Nat) : Bool :=
  if i < 64 then bit64 w0 i else if i < 128 then bit64 w1 (i - 64) else bit64 w2 (i - 128)

/-- Bit test in a 2-word (`128`-bit) `UInt64` bitset. -/
@[inline] def bit2 (w0 w1 : UInt64) (i : Nat) : Bool :=
  if i < 64 then bit64 w0 i else bit64 w1 (i - 64)

/-- 8-bit lookup tables for O(1) popcount, lowest set bit, and set-bit enumeration. -/
def pop8 : Array Nat := Array.ofFn fun i : Fin 256 =>
  ((List.finRange 8).filter fun b => i.val.testBit b.val).length

def ctz8 : Array Nat := Array.ofFn fun i : Fin 256 =>
  ((List.finRange 8).find? fun b => i.val.testBit b.val).map Fin.val |>.getD 8

def bits8 : Array (List Nat) := Array.ofFn fun i : Fin 256 =>
  ((List.finRange 8).filter fun b => i.val.testBit b.val).map Fin.val

private theorem pop8_spec (b : Fin 256) :
    pop8[b.val]! = ((List.finRange 8).filter fun k => b.val.testBit k.val).length := by
  simp [pop8]

private theorem ctz8_spec : ∀ b : Fin 256, b.val ≠ 0 →
    ctz8[b.val]! < 8 ∧ b.val.testBit (ctz8[b.val]!) = true ∧
      ∀ k : Fin 8, k.val < ctz8[b.val]! → b.val.testBit k.val = false := by
  native_decide

private theorem bits8_spec : ∀ b : Fin 256,
    bits8[b.val]! = ((List.finRange 8).filter fun k => b.val.testBit k.val).map Fin.val := by
  intro b
  simp [bits8]

@[inline] def byteAt (x : UInt64) (bi : Nat) : Nat :=
  ((x >>> (bi * 8).toUInt64) &&& 255).toNat

theorem byteAt_lt (x : UInt64) (bi : Nat) : byteAt x bi < 256 := by
  unfold byteAt
  rw [UInt64.toNat_and]
  have h : (255 : UInt64).toNat = 255 := rfl
  rw [h]
  have hle : (x >>> (bi * 8).toUInt64).toNat &&& 255 ≤ 255 := Nat.and_le_right
  omega

theorem byteAt_testBit (x : UInt64) {bi k : Nat} (hbi : bi < 8) (hk : k < 8) :
    (byteAt x bi).testBit k = bit64 x (bi * 8 + k) := by
  unfold byteAt
  have hsh : bi * 8 < 64 := by omega
  have hsum : bi * 8 + k < 64 := by omega
  rw [bit64_eq_testBit _ hsum, UInt64.toNat_and, UInt64.toNat_shiftRight,
      toNat_toUInt64_of_lt hsh, Nat.mod_eq_of_lt hsh, Nat.testBit_and, Nat.testBit_shiftRight]
  have h255 : (255 : UInt64).toNat.testBit k = true := by
    have : ∀ k : Fin 8, (255 : Nat).testBit k.val = true := by decide
    exact this ⟨k, hk⟩
  rw [h255, Bool.and_true]

@[inline] def pop64 (x : UInt64) : Nat :=
  if x == 0 then 0 else
  pop8[byteAt x 0]! + pop8[byteAt x 1]! + pop8[byteAt x 2]! + pop8[byteAt x 3]! +
  pop8[byteAt x 4]! + pop8[byteAt x 5]! + pop8[byteAt x 6]! + pop8[byteAt x 7]!

private theorem finRange64_split :
    List.finRange 64 = (List.finRange 8).flatMap fun bi =>
      (List.finRange 8).map fun k => ⟨bi.val * 8 + k.val, by omega⟩ := by
  decide

theorem pop64_eq (x : UInt64) :
    pop64 x = ((List.finRange 64).filter fun i => bit64 x i.val).length := by
  have sumBytes :
      ((List.finRange 64).filter fun i => bit64 x i.val).length =
        ((List.finRange 8).map fun bi =>
          ((List.finRange 8).filter fun k => (byteAt x bi.val).testBit k.val).length).sum := by
    rw [finRange64_split, List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro bi _
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro k _
    exact (byteAt_testBit x bi.isLt k.isLt).symm
  have step (bi : Nat) :
      ((List.finRange 8).filter fun k => (byteAt x bi).testBit k.val).length = pop8[byteAt x bi]! :=
    (pop8_spec ⟨byteAt x bi, byteAt_lt x bi⟩).symm
  have expand8 :
      ((List.finRange 8).map fun bi =>
        ((List.finRange 8).filter fun k => (byteAt x bi.val).testBit k.val).length).sum =
      pop8[byteAt x 0]! + pop8[byteAt x 1]! + pop8[byteAt x 2]! + pop8[byteAt x 3]! +
      pop8[byteAt x 4]! + pop8[byteAt x 5]! + pop8[byteAt x 6]! + pop8[byteAt x 7]! := by
    simp only [step]
    have h8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [h8]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl]
    omega
  unfold pop64
  by_cases hx : x = 0
  · subst hx
    simp only [beq_self_eq_true, ↓reduceIte]
    have hf : (List.finRange 64).filter (fun i => bit64 0 i.val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      simp [bit64_zero i.val i.isLt]
    rw [hf]; rfl
  · have hbeq : (x == 0) = false := by
      cases h : (x == 0) with
      | false => rfl
      | true => exact (hx (eq_of_beq h)).elim
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [sumBytes, expand8]

/-- Lowest set bit of a nonzero `UInt64`, scanning bytes 0..7. -/
def ctz64Aux (x : UInt64) : Nat → Nat
  | 0 => 64
  | n + 1 =>
    let bi := 7 - n
    let b := byteAt x bi
    if b != 0 then bi * 8 + ctz8[b]! else ctz64Aux x n

@[inline] def ctz64 (x : UInt64) : Nat := ctz64Aux x 8

private theorem ctz64Aux_spec (x : UInt64) (n : Nat) (hn : n ≤ 8)
    (hprev : ∀ i : Nat, i < (8 - n) * 8 → bit64 x i = false)
    (hex : ∃ i : Fin 64, bit64 x i.val = true) :
    let r := ctz64Aux x n
    r < 64 ∧ bit64 x r = true ∧ ∀ j < r, bit64 x j = false := by
  induction n with
  | zero =>
    exfalso
    obtain ⟨i, hi⟩ := hex
    have := hprev i.val (by omega)
    rw [this] at hi; contradiction
  | succ m ih =>
    dsimp only [ctz64Aux]
    set bi := 7 - m
    set b := byteAt x bi
    have hbi : bi < 8 := by omega
    by_cases hb : b = 0
    · have hne : (b != 0) = false := by simp [hb]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      apply ih (by omega)
      intro i hi
      by_cases hold : i < (8 - (m + 1)) * 8
      · exact hprev i hold
      · have hk : i - bi * 8 < 8 := by omega
        have heq : bi * 8 + (i - bi * 8) = i := by omega
        have := byteAt_testBit x hbi hk
        rw [heq, show byteAt x bi = 0 from hb, Nat.zero_testBit] at this
        exact this.symm
    · have hne : (b != 0) = true := by simp [bne, hb]
      simp only [hne, ↓reduceIte]
      have ⟨hlt, hbit, hmin⟩ := ctz8_spec ⟨b, byteAt_lt x bi⟩ hb
      dsimp only at hlt hbit hmin
      refine ⟨by omega, ?_, ?_⟩
      · rw [← byteAt_testBit x hbi hlt]
        exact hbit
      · intro j hj
        by_cases hold : j < (8 - (m + 1)) * 8
        · exact hprev j hold
        · have hk : j - bi * 8 < 8 := by omega
          have heq : bi * 8 + (j - bi * 8) = j := by omega
          have hlt2 : j - bi * 8 < ctz8[b]! := by omega
          rw [← heq, ← byteAt_testBit x hbi hk]
          exact hmin ⟨j - bi * 8, hk⟩ hlt2

theorem ctz64_spec (x : UInt64) (hx : x ≠ 0) :
    ctz64 x < 64 ∧ bit64 x (ctz64 x) = true ∧ ∀ j < ctz64 x, bit64 x j = false := by
  have hex : ∃ i : Fin 64, bit64 x i.val = true := by
    by_contra h
    push Not at h
    apply hx
    rw [ui64_eq_zero_iff]
    intro i
    exact Bool.eq_false_iff.mpr (h i)
  exact ctz64Aux_spec x 8 (le_refl _) (fun i hi => by omega) hex

/-- Tail-recursive check over every set bit of `x : UInt64` (< 64). -/
def allBits64Aux (x : UInt64) (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let bi := 7 - n
    let b := byteAt x bi
    (if b == 0 then true else (bits8[b]!).all fun off => f (bi * 8 + off)) &&
      allBits64Aux x f n

@[inline] def allBits64 (x : UInt64) (f : Nat → Bool) : Bool :=
  if x == 0 then true else allBits64Aux x f 8

private theorem allBits64Aux_iff (x : UInt64) (f : Nat → Bool) (n : Nat) (hn : n ≤ 8) :
    allBits64Aux x f n = true ↔
      ∀ i : Fin 64, (8 - n) * 8 ≤ i.val → bit64 x i.val = true → f i.val = true := by
  induction n with
  | zero =>
    simp only [allBits64Aux, true_iff]
    intro i hi
    omega
  | succ m ih =>
    unfold allBits64Aux
    simp only [Bool.and_eq_true, ih (by omega)]
    set bi := 7 - m
    set b := byteAt x bi
    have hbi : bi < 8 := by omega
    have hcur : (if b == 0 then true else (bits8[b]!).all fun off => f (bi * 8 + off)) = true ↔
        ∀ k : Fin 8, bit64 x (bi * 8 + k.val) = true → f (bi * 8 + k.val) = true := by
      by_cases hb : b = 0
      · simp only [hb, beq_self_eq_true, ↓reduceIte, true_iff]
        intro k hk
        have := byteAt_testBit x hbi k.isLt
        rw [show byteAt x bi = 0 from hb, Nat.zero_testBit] at this
        rw [← this] at hk; contradiction
      · have hbeq : (b == 0) = false := by simp [hb]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [bits8_spec ⟨b, byteAt_lt x bi⟩, List.all_map, List.all_eq_true]
        constructor
        · intro h k hk
          have ht : b.testBit k.val = true := (byteAt_testBit x hbi k.isLt).trans hk
          exact h k (List.mem_filter.mpr ⟨List.mem_finRange _, ht⟩)
        · intro h k hk
          have ht := (List.mem_filter.mp hk).2
          exact h k ((byteAt_testBit x hbi k.isLt).symm.trans ht)
    rw [hcur]
    constructor
    · rintro ⟨h1, h2⟩ i hi hx
      by_cases hlt : i.val < (8 - m) * 8
      · have hk : i.val - bi * 8 < 8 := by omega
        have heq : bi * 8 + (i.val - bi * 8) = i.val := by omega
        have := h1 ⟨i.val - bi * 8, hk⟩ (by simpa only [heq] using hx)
        simpa only [heq] using this
      · exact h2 i (by omega) hx
    · intro h
      refine ⟨fun k hk => h ⟨bi * 8 + k.val, by omega⟩ (by show (8 - (m + 1)) * 8 ≤ bi * 8 + k.val; omega) hk,
              fun i hi hx => h i (by omega) hx⟩

theorem allBits64_iff (x : UInt64) (f : Nat → Bool) :
    allBits64 x f = true ↔ ∀ i : Fin 64, bit64 x i.val = true → f i.val = true := by
  unfold allBits64
  by_cases hx : x = 0
  · subst hx
    simp only [beq_self_eq_true, ↓reduceIte, true_iff]
    intro i hi
    rw [bit64_zero i.val i.isLt] at hi; contradiction
  · have hbeq : (x == 0) = false := by
      cases h : (x == 0) with
      | false => rfl
      | true => exact (hx (eq_of_beq h)).elim
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    simpa using allBits64Aux_iff x f 8 (le_refl _)

/-- Fold over set bits of `x : UInt64` in strictly ascending bit order `0..63`. -/
def foldBits64Aux {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) : Nat → α
  | 0 => acc
  | n + 1 =>
    let bi := 7 - n
    let b := byteAt x bi
    let acc' := if b == 0 then acc else (bits8[b]!).foldl (fun a off => f a (bi * 8 + off)) acc
    foldBits64Aux x f acc' n

@[inline] def foldBits64 {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) : α :=
  if x == 0 then acc else foldBits64Aux x f acc 8

private theorem foldBits64Aux_eq {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) (n : Nat)
    (hn : n ≤ 8) :
    foldBits64Aux x f acc n =
      ((List.finRange 8 |>.drop (8 - n)).flatMap fun bi =>
        ((List.finRange 8).filter fun k => bit64 x (bi.val * 8 + k.val)).map
          fun k => bi.val * 8 + k.val).foldl f acc := by
  induction n generalizing acc with
  | zero =>
    have hdrop : (List.finRange 8).drop 8 = [] := by decide
    simp [foldBits64Aux, hdrop]
  | succ m ih =>
    unfold foldBits64Aux
    set bi := 7 - m
    set b := byteAt x bi
    have hbi : bi < 8 := by omega
    have hdrop : (List.finRange 8).drop (8 - (m + 1)) = ⟨bi, hbi⟩ :: (List.finRange 8).drop (8 - m) := by
      have hidx : 8 - (m + 1) < (List.finRange 8).length := by simp; omega
      rw [← List.cons_getElem_drop_succ (h := hidx)]
      have h1 : (List.finRange 8)[8 - (m + 1)]'hidx = ⟨bi, hbi⟩ := by ext; simp [bi]
      have h2 : 8 - (m + 1) + 1 = 8 - m := by omega
      rw [h1, h2]
    rw [hdrop, List.flatMap_cons, List.foldl_append, ih _ (by omega)]
    congr 1
    change (if b == 0 then acc else (bits8[b]!).foldl (fun a off => f a (bi * 8 + off)) acc) = _
    by_cases hb : b = 0
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
      have hf : (List.finRange 8).filter (fun k => bit64 x (bi * 8 + k.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k _
        have := byteAt_testBit x hbi k.isLt
        rw [show byteAt x bi = 0 from hb, Nat.zero_testBit] at this
        simp [← this]
      rw [hf]; rfl
    · have hbeq : (b == 0) = false := by simp [hb]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [bits8_spec ⟨b, byteAt_lt x bi⟩, List.foldl_map, List.foldl_map]
      have hflt : (List.finRange 8).filter (fun k => b.testBit k.val) =
          (List.finRange 8).filter (fun k => bit64 x (bi * 8 + k.val)) :=
        List.filter_congr fun k _ => byteAt_testBit x hbi k.isLt
      exact congrArg (List.foldl (fun a y => f a (bi * 8 + y.val)) acc) hflt

theorem foldBits64_eq {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) :
    foldBits64 x f acc =
      (((List.finRange 64).filter fun i => bit64 x i.val).map Fin.val).foldl f acc := by
  have hlist :
      ((List.finRange 64).filter fun i => bit64 x i.val).map Fin.val =
      (List.finRange 8).flatMap fun bi =>
        ((List.finRange 8).filter fun k => bit64 x (bi.val * 8 + k.val)).map
          fun k => bi.val * 8 + k.val := by
    rw [finRange64_split, List.filter_flatMap, List.map_flatMap]
    congr 1; funext bi
    rw [List.filter_map, List.map_map]
    rfl
  unfold foldBits64
  by_cases hx : x = 0
  · subst hx
    simp only [beq_self_eq_true, ↓reduceIte]
    have hf : (List.finRange 64).filter (fun i => bit64 0 i.val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _; simp [bit64_zero i.val i.isLt]
    rw [hf]; rfl
  · have hbeq : (x == 0) = false := by
      cases h : (x == 0) with
      | false => rfl
      | true => exact (hx (eq_of_beq h)).elim
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [hlist, foldBits64Aux_eq x f acc 8 (le_refl _)]
    simp

private theorem add_pow2_testBit {a s : Nat} (hzero : s.testBit a = false) (j : Nat) :
    (2 ^ a + s).testBit j = (decide (a = j) || s.testBit j) := by
  have hdiv : ∀ k : Nat, (2 ^ a + s) / 2 ^ k = (if k ≤ a then 2 ^ (a - k) else 0) + s / 2 ^ k := by
    intro k
    by_cases hk : k ≤ a
    · have hpow : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
      rw [ite_eq_left hk, hpow, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    · rw [ite_eq_right hk, Nat.zero_add]
      have hlt : a < k := by omega
      have hmod : s % 2 ^ k + 2 ^ a < 2 ^ k := by
        have h1 : (s % 2 ^ k).testBit a = false := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and, hzero]
        have h2 : s % 2 ^ k = (s % 2 ^ k) / 2 ^ (a + 1) * 2 ^ (a + 1) + (s % 2 ^ k) % 2 ^ (a + 1) := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        have h3 : (s % 2 ^ k) % 2 ^ (a + 1) < 2 ^ a := by
          have hbit : ((s % 2 ^ k) / 2 ^ a) % 2 = 0 := by
            have := h1
            rw [Nat.testBit_eq_decide_div_mod_eq] at this
            simp only [decide_eq_false_iff_not] at this
            have := Nat.mod_lt ((s % 2 ^ k) / 2 ^ a) (by decide : 0 < 2)
            omega
          have hdvd : 2 ^ a ∣ 2 ^ (a + 1) := ⟨2, by rw [Nat.pow_succ]⟩
          have hrem : (s % 2 ^ k) % 2 ^ (a + 1) % 2 ^ a = (s % 2 ^ k) % 2 ^ a :=
            Nat.mod_mod_of_dvd _ hdvd
          have hqbit : (s % 2 ^ k) % 2 ^ (a + 1) / 2 ^ a = 0 := by
            rw [Nat.pow_succ, Nat.mod_mul_right_div_self, hbit]
          have hda := Nat.div_add_mod ((s % 2 ^ k) % 2 ^ (a + 1)) (2 ^ a)
          rw [hqbit, mul_zero, Nat.zero_add, hrem] at hda
          rw [← hda]
          exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
        have hq : (s % 2 ^ k) / 2 ^ (a + 1) + 1 ≤ 2 ^ (k - (a + 1)) := by
          have hpow2 : 2 ^ k = 2 ^ (k - (a + 1)) * 2 ^ (a + 1) := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hlt2 : s % 2 ^ k < 2 ^ (k - (a + 1)) * 2 ^ (a + 1) := by
            rw [← hpow2]; exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
          have : (s % 2 ^ k) / 2 ^ (a + 1) < 2 ^ (k - (a + 1)) :=
            (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr hlt2
          omega
        have hmul := Nat.mul_le_mul_right (2 ^ (a + 1)) hq
        rw [Nat.add_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hmul
        have hpow3 : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
        omega
      have hdecomp : 2 ^ a + s = 2 ^ k * (s / 2 ^ k) + (s % 2 ^ k + 2 ^ a) := by
        have := Nat.div_add_mod s (2 ^ k)
        omega
      rw [hdecomp, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hmod, Nat.add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv j]
  by_cases hj : j < a
  · have hle : j ≤ a := Nat.le_of_lt hj
    have hne : a ≠ j := by omega
    have heven : 2 ^ (a - j) % 2 = 0 := by
      have hsub : a - j = (a - j - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]; omega
    simp [hle, hne, Nat.add_mod, heven]
  · by_cases heq : j = a
    · subst heq
      have hbit : (s / 2 ^ j) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at hzero
        simp only [decide_eq_false_iff_not] at hzero
        have := Nat.mod_lt (s / 2 ^ j) (by decide : 0 < 2)
        omega
      simp [Nat.add_mod, hbit]
    · have hgt : ¬ j ≤ a := by omega
      have hne : a ≠ j := by omega
      simp [hgt, hne]

/-- Binary-expansion uniqueness for sums of distinct powers of `2`. -/
theorem testBit_sum_pow2 (S : Finset Nat) (j : Nat) :
    (S.sum fun k => 2 ^ k).testBit j = decide (j ∈ S) := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hzero : (s.sum fun k => 2 ^ k).testBit a = false := by
      rw [ih a]; simp [ha]
    rw [add_pow2_testBit hzero j, ih j]
    by_cases heq : a = j
    · subst heq; simp
    · simp [heq, Ne.symm heq]

/-- Any sum of distinct powers of `2` strictly below `2 ^ m` is strictly less than `2 ^ m`. -/
theorem sum_pow2_lt (S : Finset Nat) {m : Nat} (hm : ∀ k ∈ S, k < m) :
    S.sum (fun k => 2 ^ k) < 2 ^ m := by
  have hsub : S ⊆ Finset.range m := fun k hk => Finset.mem_range.mpr (hm k hk)
  have hle : S.sum (fun k => 2 ^ k) ≤ (Finset.range m).sum (fun k => 2 ^ k) :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ n : Nat, (Finset.range n).sum (fun k => 2 ^ k) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega
  have := hgeom m
  omega

/-- Reconstruct a `Nat < 2 ^ n` as the sum of powers of `2` of its set bits. -/
theorem eq_sum_pow2_of_lt {n x : Nat} (hx : x < 2 ^ n) :
    x = ((Finset.range n).filter fun k => x.testBit k).sum (fun k => 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_sum_pow2]
  by_cases hj : j < n
  · simp [hj]
  · have hge : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hge)]
    simp [hj]

end DiskCovering.Exact.Certificate.FastBitset64
