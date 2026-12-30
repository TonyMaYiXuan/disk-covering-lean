module

public import DiskCovering.N29.Lower.B17.K11.Bisector
public import DiskCovering.N29.Lower.B17.K11.Affine
public import DiskCovering.N29.Lower.B17.K11.OriginalLineProbe
public import DiskCovering.N29.Lower.B17.K11.MarkedRadialProbe
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.B17.K11.Bisector
meta import DiskCovering.N29.Lower.B17.K11.Affine
meta import DiskCovering.N29.Lower.B17.K11.OriginalLineProbe
meta import DiskCovering.N29.Lower.B17.K11.MarkedRadialProbe
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.U64ProofBase

open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.NativeKernel.K11FastExt
open DiskCovering.Exact.Interval
open DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification.Eighteen

def scale48Z : ℤ := 2 ^ 48
def scale40Z : ℤ := 2 ^ 40

def IContains' (a : ℤ × ℤ) (x : ℝ) : Prop :=
  (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)

abbrev TrigTblBound (tbl : Array (Int64 × Int64)) : Prop :=
  ∀ {k : ℕ}, k < 406 →
    let p := tbl.getD k (0, 0)
    |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.1.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)) ∧
    |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.2.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ))


/-! ### 1. Exact `UInt64` and `Int64` arithmetic lemmas -/

theorem uint64_shiftRight_toNat (a n : UInt64) (k : ℕ)
    (hn : n.toNat = k) (hk : k < 64) : (a >>> n).toNat = a.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, hn, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

theorem mulU48Lo_toNat {a b : UInt64} (ha : a.toNat < 2 ^ 55) (hb : b.toNat ≤ 2 ^ 55) :
    (mulU48Lo a b).toNat = (a.toNat * b.toNat) / 2 ^ 48 := by
  unfold mulU48Lo
  set aHiU := a >>> 24
  set aLoU := a &&& (0xffffff : UInt64)
  set bHiU := b >>> 24
  set bLoU := b &&& (0xffffff : UInt64)
  have haHi : aHiU.toNat = a.toNat / 2 ^ 24 := uint64_shiftRight_toNat a 24 24 rfl (by decide)
  have hbHi : bHiU.toNat = b.toNat / 2 ^ 24 := uint64_shiftRight_toNat b 24 24 rfl (by decide)
  have haLo : aLoU.toNat = a.toNat % 2 ^ 24 := by
    dsimp [aLoU]; rw [UInt64.toNat_and]
    change a.toNat &&& (2 ^ 24 - 1) = a.toNat % 2 ^ 24
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 24
  have hbLo : bLoU.toNat = b.toNat % 2 ^ 24 := by
    dsimp [bLoU]; rw [UInt64.toNat_and]
    change b.toNat &&& (2 ^ 24 - 1) = b.toNat % 2 ^ 24
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 24
  set aH := a.toNat / 2 ^ 24
  set aL := a.toNat % 2 ^ 24
  set bH := b.toNat / 2 ^ 24
  set bL := b.toNat % 2 ^ 24
  have haH : aH < 2 ^ 31 := by omega
  have hbH : bH ≤ 2 ^ 31 := by omega
  have haL : aL < 2 ^ 24 := Nat.mod_lt _ (by positivity)
  have hbL : bL < 2 ^ 24 := Nat.mod_lt _ (by positivity)
  have h1 : aL * bL < 2 ^ 64 := by nlinarith
  have h2 : aH * bL < 2 ^ 55 := by nlinarith
  have h3 : aL * bH < 2 ^ 55 := by nlinarith
  have h4 : (aL * bL) / 2 ^ 24 < 2 ^ 24 := by
    have : aL * bL < 2 ^ 24 * 2 ^ 24 := by nlinarith
    omega
  have h5 : aH * bH < 2 ^ 62 := by nlinarith
  have hmid : aH * bL + aL * bH + (aL * bL) / 2 ^ 24 < 2 ^ 57 := by omega
  have hres : aH * bH + (aH * bL + aL * bH + (aL * bL) / 2 ^ 24) / 2 ^ 24 < 2 ^ 64 := by omega
  have hmul_ab : (aLoU * bLoU).toNat = aL * bL := by
    rw [UInt64.toNat_mul, haLo, hbLo, Nat.mod_eq_of_lt h1]
  have hsh_ab : ((aLoU * bLoU) >>> 24).toNat = (aL * bL) / 2 ^ 24 := by
    rw [uint64_shiftRight_toNat _ 24 24 rfl (by decide), hmul_ab]
  have hmul_hl : (aHiU * bLoU).toNat = aH * bL := by
    rw [UInt64.toNat_mul, haHi, hbLo, Nat.mod_eq_of_lt (by omega)]
  have hmul_lh : (aLoU * bHiU).toNat = aL * bH := by
    rw [UInt64.toNat_mul, haLo, hbHi, Nat.mod_eq_of_lt (by omega)]
  have hsum1 : (aHiU * bLoU + aLoU * bHiU).toNat = aH * bL + aL * bH := by
    rw [UInt64.toNat_add, hmul_hl, hmul_lh, Nat.mod_eq_of_lt (by omega)]
  set midU := aHiU * bLoU + aLoU * bHiU + ((aLoU * bLoU) >>> 24)
  have hsum2 : midU.toNat = aH * bL + aL * bH + (aL * bL) / 2 ^ 24 := by
    dsimp only [midU]
    rw [UInt64.toNat_add, hsum1, hsh_ab, Nat.mod_eq_of_lt (by omega)]
  have hsh2 : (midU >>> 24).toNat = (aH * bL + aL * bH + (aL * bL) / 2 ^ 24) / 2 ^ 24 := by
    rw [uint64_shiftRight_toNat _ 24 24 rfl (by decide), hsum2]
  have hmul_hh : (aHiU * bHiU).toNat = aH * bH := by
    rw [UInt64.toNat_mul, haHi, hbHi, Nat.mod_eq_of_lt (by omega)]
  have htoNat : (aHiU * bHiU + (midU >>> 24)).toNat =
      aH * bH + (aH * bL + aL * bH + (aL * bL) / 2 ^ 24) / 2 ^ 24 := by
    rw [UInt64.toNat_add, hmul_hh, hsh2, Nat.mod_eq_of_lt hres]
  change (aHiU * bHiU + (midU >>> 24)).toNat = _
  rw [htoNat]
  -- Exact arithmetic identity
  set q0 := (aL * bL) / 2 ^ 24
  set r0 := (aL * bL) % 2 ^ 24
  set mid := aH * bL + aL * bH + q0
  set q1 := mid / 2 ^ 24
  set r1 := mid % 2 ^ 24
  have haEq : a.toNat = aH * 2 ^ 24 + aL := by have := Nat.div_add_mod a.toNat (2 ^ 24); omega
  have hbEq : b.toNat = bH * 2 ^ 24 + bL := by have := Nat.div_add_mod b.toNat (2 ^ 24); omega
  have h0Eq : aL * bL = q0 * 2 ^ 24 + r0 := by have := Nat.div_add_mod (aL * bL) (2 ^ 24); omega
  have h1Eq : mid = q1 * 2 ^ 24 + r1 := by have := Nat.div_add_mod mid (2 ^ 24); omega
  have hr0 : r0 < 2 ^ 24 := Nat.mod_lt _ (by positivity)
  have hr1 : r1 < 2 ^ 24 := Nat.mod_lt _ (by positivity)
  have hrem : r1 * 2 ^ 24 + r0 < 2 ^ 48 := by
    have : r1 ≤ 2 ^ 24 - 1 := by omega
    nlinarith
  have hprod : a.toNat * b.toNat = (aH * bH + q1) * 2 ^ 48 + (r1 * 2 ^ 24 + r0) := by
    calc a.toNat * b.toNat
        = (aH * 2 ^ 24 + aL) * (bH * 2 ^ 24 + bL) := by rw [haEq, hbEq]
      _ = aH * bH * 2 ^ 48 + (aH * bL + aL * bH) * 2 ^ 24 + (aL * bL) := by ring
      _ = aH * bH * 2 ^ 48 + (aH * bL + aL * bH) * 2 ^ 24 + (q0 * 2 ^ 24 + r0) := by rw [h0Eq]
      _ = aH * bH * 2 ^ 48 + mid * 2 ^ 24 + r0 := by dsimp [mid]; ring
      _ = aH * bH * 2 ^ 48 + (q1 * 2 ^ 24 + r1) * 2 ^ 24 + r0 := by rw [h1Eq]
      _ = (aH * bH + q1) * 2 ^ 48 + (r1 * 2 ^ 24 + r0) := by ring
  rw [hprod]
  have hdiv := Nat.mul_add_div (by positivity : 0 < 2 ^ 48) (aH * bH + q1) (r1 * 2 ^ 24 + r0)
  rw [Nat.div_eq_of_lt hrem, Nat.add_zero] at hdiv
  rw [mul_comm] at hdiv
  exact hdiv.symm

theorem mulU54Lo_toNat {a b : UInt64} (ha : a.toNat ≤ 2 ^ 55) (hb : b.toNat ≤ 2 ^ 55) :
    (mulU54Lo a b).toNat = (a.toNat * b.toNat) / 2 ^ 54 := by
  unfold mulU54Lo
  set aHiU := a >>> 27
  set aLoU := a &&& (0x7ffffff : UInt64)
  set bHiU := b >>> 27
  set bLoU := b &&& (0x7ffffff : UInt64)
  have haHi : aHiU.toNat = a.toNat / 2 ^ 27 := uint64_shiftRight_toNat a 27 27 rfl (by decide)
  have hbHi : bHiU.toNat = b.toNat / 2 ^ 27 := uint64_shiftRight_toNat b 27 27 rfl (by decide)
  have haLo : aLoU.toNat = a.toNat % 2 ^ 27 := by
    dsimp [aLoU]; rw [UInt64.toNat_and]
    change a.toNat &&& (2 ^ 27 - 1) = a.toNat % 2 ^ 27
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 27
  have hbLo : bLoU.toNat = b.toNat % 2 ^ 27 := by
    dsimp [bLoU]; rw [UInt64.toNat_and]
    change b.toNat &&& (2 ^ 27 - 1) = b.toNat % 2 ^ 27
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 27
  set aH := a.toNat / 2 ^ 27
  set aL := a.toNat % 2 ^ 27
  set bH := b.toNat / 2 ^ 27
  set bL := b.toNat % 2 ^ 27
  have haH : aH ≤ 2 ^ 28 := by omega
  have hbH : bH ≤ 2 ^ 28 := by omega
  have haL : aL < 2 ^ 27 := Nat.mod_lt _ (by positivity)
  have hbL : bL < 2 ^ 27 := Nat.mod_lt _ (by positivity)
  have h1 : aL * bL < 2 ^ 54 := by nlinarith
  have h2 : aH * bL < 2 ^ 55 := by nlinarith
  have h3 : aL * bH < 2 ^ 55 := by nlinarith
  have h4 : (aL * bL) / 2 ^ 27 < 2 ^ 27 := by omega
  have h5 : aH * bH ≤ 2 ^ 56 := by nlinarith
  have hmid : aH * bL + aL * bH + (aL * bL) / 2 ^ 27 < 2 ^ 57 := by omega
  have hres : aH * bH + (aH * bL + aL * bH + (aL * bL) / 2 ^ 27) / 2 ^ 27 < 2 ^ 64 := by omega
  have hmul_ab : (aLoU * bLoU).toNat = aL * bL := by
    rw [UInt64.toNat_mul, haLo, hbLo, Nat.mod_eq_of_lt (by omega)]
  have hsh_ab : ((aLoU * bLoU) >>> 27).toNat = (aL * bL) / 2 ^ 27 := by
    rw [uint64_shiftRight_toNat _ 27 27 rfl (by decide), hmul_ab]
  have hmul_hl : (aHiU * bLoU).toNat = aH * bL := by
    rw [UInt64.toNat_mul, haHi, hbLo, Nat.mod_eq_of_lt (by omega)]
  have hmul_lh : (aLoU * bHiU).toNat = aL * bH := by
    rw [UInt64.toNat_mul, haLo, hbHi, Nat.mod_eq_of_lt (by omega)]
  have hsum1 : (aHiU * bLoU + aLoU * bHiU).toNat = aH * bL + aL * bH := by
    rw [UInt64.toNat_add, hmul_hl, hmul_lh, Nat.mod_eq_of_lt (by omega)]
  set midU := aHiU * bLoU + aLoU * bHiU + ((aLoU * bLoU) >>> 27)
  have hsum2 : midU.toNat = aH * bL + aL * bH + (aL * bL) / 2 ^ 27 := by
    dsimp only [midU]
    rw [UInt64.toNat_add, hsum1, hsh_ab, Nat.mod_eq_of_lt (by omega)]
  have hsh2 : (midU >>> 27).toNat = (aH * bL + aL * bH + (aL * bL) / 2 ^ 27) / 2 ^ 27 := by
    rw [uint64_shiftRight_toNat _ 27 27 rfl (by decide), hsum2]
  have hmul_hh : (aHiU * bHiU).toNat = aH * bH := by
    rw [UInt64.toNat_mul, haHi, hbHi, Nat.mod_eq_of_lt (by omega)]
  have htoNat : (aHiU * bHiU + (midU >>> 27)).toNat =
      aH * bH + (aH * bL + aL * bH + (aL * bL) / 2 ^ 27) / 2 ^ 27 := by
    rw [UInt64.toNat_add, hmul_hh, hsh2, Nat.mod_eq_of_lt hres]
  change (aHiU * bHiU + (midU >>> 27)).toNat = _
  rw [htoNat]
  set q0 := (aL * bL) / 2 ^ 27
  set r0 := (aL * bL) % 2 ^ 27
  set mid := aH * bL + aL * bH + q0
  set q1 := mid / 2 ^ 27
  set r1 := mid % 2 ^ 27
  have haEq : a.toNat = aH * 2 ^ 27 + aL := by have := Nat.div_add_mod a.toNat (2 ^ 27); omega
  have hbEq : b.toNat = bH * 2 ^ 27 + bL := by have := Nat.div_add_mod b.toNat (2 ^ 27); omega
  have h0Eq : aL * bL = q0 * 2 ^ 27 + r0 := by have := Nat.div_add_mod (aL * bL) (2 ^ 27); omega
  have h1Eq : mid = q1 * 2 ^ 27 + r1 := by have := Nat.div_add_mod mid (2 ^ 27); omega
  have hr0 : r0 < 2 ^ 27 := Nat.mod_lt _ (by positivity)
  have hr1 : r1 < 2 ^ 27 := Nat.mod_lt _ (by positivity)
  have hrem : r1 * 2 ^ 27 + r0 < 2 ^ 54 := by
    have : r1 ≤ 2 ^ 27 - 1 := by omega
    nlinarith
  have hprod : a.toNat * b.toNat = (aH * bH + q1) * 2 ^ 54 + (r1 * 2 ^ 27 + r0) := by
    calc a.toNat * b.toNat
        = (aH * 2 ^ 27 + aL) * (bH * 2 ^ 27 + bL) := by rw [haEq, hbEq]
      _ = aH * bH * 2 ^ 54 + (aH * bL + aL * bH) * 2 ^ 27 + (aL * bL) := by ring
      _ = aH * bH * 2 ^ 54 + (aH * bL + aL * bH) * 2 ^ 27 + (q0 * 2 ^ 27 + r0) := by rw [h0Eq]
      _ = aH * bH * 2 ^ 54 + mid * 2 ^ 27 + r0 := by dsimp [mid]; ring
      _ = aH * bH * 2 ^ 54 + (q1 * 2 ^ 27 + r1) * 2 ^ 27 + r0 := by rw [h1Eq]
      _ = (aH * bH + q1) * 2 ^ 54 + (r1 * 2 ^ 27 + r0) := by ring
  rw [hprod]
  have hdiv := Nat.mul_add_div (by positivity : 0 < 2 ^ 54) (aH * bH + q1) (r1 * 2 ^ 27 + r0)
  rw [Nat.div_eq_of_lt hrem, Nat.add_zero] at hdiv
  rw [mul_comm] at hdiv
  exact hdiv.symm

theorem lim55I_toInt : lim55I.toInt = 2 ^ 55 := by decide
theorem neg_lim55I_toInt : (-lim55I).toInt = -(2 ^ 55) := by decide
theorem s48I_toInt : s48I.toInt = 2 ^ 48 := by decide
theorem s48U_toNat : s48U.toNat = 2 ^ 48 := by decide
theorem s54U_toNat : s54U.toNat = 2 ^ 54 := by decide
theorem lim54U_toNat : lim54U.toNat = 2 ^ 54 := by decide
theorem maxU40U_toNat : maxU40U.toNat = 1759218604441 := by decide
theorem lim31I_toInt : lim31I.toInt = 2 ^ 31 := by decide
theorem neg_lim31I_toInt : (-lim31I).toInt = -(2 ^ 31) := by decide

theorem ok55_iff {x : Int64} :
    ok55 x = true ↔ -(2 ^ 55 : ℤ) < x.toInt ∧ x.toInt < (2 ^ 55 : ℤ) := by
  unfold ok55
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      Int64.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt, neg_lim55I_toInt, lim55I_toInt]

theorem okI55_iff {a : Int64 × Int64} :
    okI55 a = true ↔ ok55 a.1 = true ∧ ok55 a.2 = true := by
  unfold okI55; exact Bool.and_eq_true_iff

theorem int64_toInt_of_toUInt64 {u : UInt64} (hu : u.toNat < 2 ^ 63) :
    u.toInt64.toInt = (u.toNat : ℤ) := by
  change u.toBitVec.toInt = (u.toBitVec.toNat : ℤ)
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * u.toBitVec.toNat < 2 ^ 64 := by change 2 * u.toNat < 2 ^ 64; omega
  rw [ite_eq_left h2]

theorem int64_toUInt64_toNat_of_nonneg {x : Int64} (hx : 0 ≤ x.toInt) :
    (x.toUInt64.toNat : ℤ) = x.toInt := by
  have hbv : x.toInt = x.toBitVec.toInt := rfl
  have hnat : x.toUInt64.toNat = x.toBitVec.toNat := rfl
  rw [hbv, BitVec.toInt_eq_toNat_cond] at hx ⊢
  rw [hnat]
  split_ifs at hx ⊢ with h
  · rfl
  · have hlt := x.toBitVec.isLt; omega

theorem int64_min_toInt (u v : Int64) :
    ((min u v).toInt : ℝ) = min (u.toInt : ℝ) (v.toInt : ℝ) := by
  change ((if u ≤ v then u else v).toInt : ℝ) = _
  by_cases h : u ≤ v
  · rw [ite_eq_left h, min_eq_left (by exact_mod_cast Int64.le_iff_toInt_le.mp h)]
  · rw [ite_eq_right h, min_eq_right (by
      have := mt Int64.le_iff_toInt_le.mpr h; exact_mod_cast (by omega : v.toInt ≤ u.toInt))]

theorem int64_max_toInt (u v : Int64) :
    ((max u v).toInt : ℝ) = max (u.toInt : ℝ) (v.toInt : ℝ) := by
  change ((if u ≤ v then v else u).toInt : ℝ) = _
  by_cases h : u ≤ v
  · rw [ite_eq_left h, max_eq_right (by exact_mod_cast Int64.le_iff_toInt_le.mp h)]
  · rw [ite_eq_right h, max_eq_left (by
      have := mt Int64.le_iff_toInt_le.mpr h; exact_mod_cast (by omega : v.toInt ≤ u.toInt))]

theorem guard_false_elim {b c : Bool} (h : (if !b then false else c) = true) :
    b = true ∧ c = true := by
  cases b <;> simp at h ⊢; exact h

theorem guard_pair_elim {b : Bool} {p : Bool × Int64}
    (h : (if !b then (false, (0 : Int64)) else p).1 = true) :
    b = true ∧ p.1 = true := by
  cases b <;> simp at h ⊢; exact h

theorem int64_neg_toInt {x : Int64} (hx : -(2 ^ 63 : ℤ) < x.toInt) :
    (-x).toInt = -x.toInt := by
  rw [Int64.toInt_neg]
  have hlo := Int64.le_toInt x
  have hhi := Int64.toInt_lt x
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem int64_add_toInt {x y : Int64}
    (hlo : -(2 ^ 63 : ℤ) ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt < 2 ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

theorem int64_sub_toInt {x y : Int64}
    (hlo : -(2 ^ 63 : ℤ) ≤ x.toInt - y.toInt) (hhi : x.toInt - y.toInt < 2 ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [Int64.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]

theorem absU64_spec {x : Int64} (hx : ok55 x = true) :
    (absU64 x).toNat = x.toInt.natAbs ∧ (absU64 x).toNat < 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := ok55_iff.mp hx
  unfold absU64
  by_cases hneg : x < 0
  · rw [ite_eq_left hneg]
    have hxneg : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
    have hsub : (0 - x).toInt = -x.toInt := by
      rw [int64_sub_toInt (by simp; omega) (by simp; omega)]; simp
    have hpos : 0 ≤ (0 - x).toInt := by omega
    have hlt : (0 - x).toInt < 2 ^ 55 := by omega
    have htoU : ((0 - x).toUInt64.toNat : ℤ) = (0 - x).toInt :=
      int64_toUInt64_toNat_of_nonneg hpos
    omega
  · rw [ite_eq_right hneg]
    have hxnn : 0 ≤ x.toInt := by
      have := mt Int64.lt_iff_toInt_lt.mpr hneg; simp at this; omega
    have htoU : (x.toUInt64.toNat : ℤ) = x.toInt :=
      int64_toUInt64_toNat_of_nonneg hxnn
    omega

theorem mul48_bounds {x y : Int64} (hx : ok55 x = true) (hy : ok55 y = true) :
    (mul48Lo64 x y).toInt * (2 ^ 48 : ℤ) ≤ x.toInt * y.toInt ∧
    x.toInt * y.toInt ≤ (mul48Hi64 x y).toInt * (2 ^ 48 : ℤ) := by
  obtain ⟨hax, haxLt⟩ := absU64_spec hx
  obtain ⟨hay, hayLt⟩ := absU64_spec hy
  set p := mulU48Lo (absU64 x) (absU64 y)
  have hp : p.toNat = (x.toInt.natAbs * y.toInt.natAbs) / 2 ^ 48 := by
    rw [mulU48Lo_toNat haxLt (le_of_lt hayLt), hax, hay]
  have hpLt : p.toNat < 2 ^ 62 := by
    rw [hp]
    have : x.toInt.natAbs * y.toInt.natAbs < 2 ^ 55 * 2 ^ 55 := by
      have h1 : x.toInt.natAbs < 2 ^ 55 := by omega
      have h2 : y.toInt.natAbs < 2 ^ 55 := by omega
      exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
    omega
  have hp1_toNat : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = p.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hpI : p.toInt64.toInt = (p.toNat : ℤ) := int64_toInt_of_toUInt64 (by omega)
  have hp1I : (p + 1).toInt64.toInt = (p.toNat : ℤ) + 1 := by
    rw [int64_toInt_of_toUInt64 (by omega), hp1_toNat]; push_cast; rfl
  have hnpI : (-(p.toInt64)).toInt = -(p.toNat : ℤ) := by
    rw [int64_neg_toInt (by omega), hpI]
  have hnp1I : (-((p + 1).toInt64)).toInt = -((p.toNat : ℤ) + 1) := by
    rw [int64_neg_toInt (by omega), hp1I]
  have hdiv1 : (p.toNat : ℤ) * 2 ^ 48 ≤ (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) := by
    have := Nat.div_mul_le_self (x.toInt.natAbs * y.toInt.natAbs) (2 ^ 48)
    rw [← hp] at this
    exact_mod_cast this
  have hdiv2 : (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) ≤ ((p.toNat : ℤ) + 1) * 2 ^ 48 := by
    have hlt := Nat.lt_div_mul_add (a := x.toInt.natAbs * y.toInt.natAbs) (b := 2 ^ 48) (by positivity)
    rw [← hp] at hlt
    have : x.toInt.natAbs * y.toInt.natAbs ≤ (p.toNat + 1) * 2 ^ 48 := by nlinarith
    exact_mod_cast this
  unfold mul48Lo64 mul48Hi64
  change (if (x < 0) != (y < 0) then -(p + 1).toInt64 else p.toInt64).toInt * 2 ^ 48 ≤ x.toInt * y.toInt ∧
    x.toInt * y.toInt ≤ (if (x < 0) != (y < 0) then -p.toInt64 else (p + 1).toInt64).toInt * 2 ^ 48
  by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0
  · have hxn : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp hx0
    have hyn : y.toInt < 0 := Int64.lt_iff_toInt_lt.mp hy0
    have hxy : x.toInt * y.toInt = (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) := by
      have h1 : (x.toInt.natAbs : ℤ) = -x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = -y.toInt := by omega
      rw [h1, h2]; ring
    simp only [hx0, hy0, bne_self_eq_false, Bool.false_eq_true, ite_false, hpI, hp1I, hxy]
    exact ⟨hdiv1, hdiv2⟩
  · have hxn : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp hx0
    have hyp : 0 ≤ y.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hy0; simp at this; omega
    have hxy : x.toInt * y.toInt = -((x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ)) := by
      have h1 : (x.toInt.natAbs : ℤ) = -x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = y.toInt := by omega
      rw [h1, h2]; ring
    simp only [hx0, hy0, decide_true, decide_false, Bool.bne_false, ite_true, hnp1I, hnpI, hxy]
    constructor <;> linarith
  · have hxp : 0 ≤ x.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hx0; simp at this; omega
    have hyn : y.toInt < 0 := Int64.lt_iff_toInt_lt.mp hy0
    have hxy : x.toInt * y.toInt = -((x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ)) := by
      have h1 : (x.toInt.natAbs : ℤ) = x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = -y.toInt := by omega
      rw [h1, h2]; ring
    simp only [hx0, hy0, decide_true, decide_false, Bool.bne_true, Bool.not_false, ite_true, hnp1I, hnpI, hxy]
    constructor <;> linarith
  · have hxp : 0 ≤ x.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hx0; simp at this; omega
    have hyp : 0 ≤ y.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hy0; simp at this; omega
    have hxy : x.toInt * y.toInt = (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) := by
      have h1 : (x.toInt.natAbs : ℤ) = x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = y.toInt := by omega
      rw [h1, h2]
    simp only [hx0, hy0, bne_self_eq_false, Bool.false_eq_true, ite_false, hpI, hp1I, hxy]
    exact ⟨hdiv1, hdiv2⟩

theorem mul54_bounds {x y : Int64} (hx : ok55 x = true) (hy : ok55 y = true) :
    (mul54Lo64 x y).toInt * (2 ^ 54 : ℤ) ≤ x.toInt * y.toInt ∧
    x.toInt * y.toInt ≤ (mul54Hi64 x y).toInt * (2 ^ 54 : ℤ) := by
  obtain ⟨hax, haxLt⟩ := absU64_spec hx
  obtain ⟨hay, hayLt⟩ := absU64_spec hy
  set p := mulU54Lo (absU64 x) (absU64 y)
  have hp : p.toNat = (x.toInt.natAbs * y.toInt.natAbs) / 2 ^ 54 := by
    rw [mulU54Lo_toNat (le_of_lt haxLt) (le_of_lt hayLt), hax, hay]
  have hpLt : p.toNat < 2 ^ 56 := by
    rw [hp]
    have : x.toInt.natAbs * y.toInt.natAbs < 2 ^ 55 * 2 ^ 55 := by
      have h1 : x.toInt.natAbs < 2 ^ 55 := by omega
      have h2 : y.toInt.natAbs < 2 ^ 55 := by omega
      exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
    omega
  have hp1_toNat : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = p.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hpI : p.toInt64.toInt = (p.toNat : ℤ) := int64_toInt_of_toUInt64 (by omega)
  have hp1I : (p + 1).toInt64.toInt = (p.toNat : ℤ) + 1 := by
    rw [int64_toInt_of_toUInt64 (by omega), hp1_toNat]; push_cast; rfl
  have hnpI : (-(p.toInt64)).toInt = -(p.toNat : ℤ) := by
    rw [int64_neg_toInt (by omega), hpI]
  have hnp1I : (-((p + 1).toInt64)).toInt = -((p.toNat : ℤ) + 1) := by
    rw [int64_neg_toInt (by omega), hp1I]
  have hdiv1 : (p.toNat : ℤ) * 2 ^ 54 ≤ (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) := by
    have := Nat.div_mul_le_self (x.toInt.natAbs * y.toInt.natAbs) (2 ^ 54)
    rw [← hp] at this
    exact_mod_cast this
  have hdiv2 : (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) ≤ ((p.toNat : ℤ) + 1) * 2 ^ 54 := by
    have hlt := Nat.lt_div_mul_add (a := x.toInt.natAbs * y.toInt.natAbs) (b := 2 ^ 54) (by positivity)
    rw [← hp] at hlt
    have : x.toInt.natAbs * y.toInt.natAbs ≤ (p.toNat + 1) * 2 ^ 54 := by nlinarith
    exact_mod_cast this
  unfold mul54Lo64 mul54Hi64
  change (if (x < 0) != (y < 0) then -(p + 1).toInt64 else p.toInt64).toInt * 2 ^ 54 ≤ x.toInt * y.toInt ∧
    x.toInt * y.toInt ≤ (if (x < 0) != (y < 0) then -p.toInt64 else (p + 1).toInt64).toInt * 2 ^ 54
  by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0
  · have hxn : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp hx0
    have hyn : y.toInt < 0 := Int64.lt_iff_toInt_lt.mp hy0
    have hxy : x.toInt * y.toInt = (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) := by
      have h1 : (x.toInt.natAbs : ℤ) = -x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = -y.toInt := by omega
      rw [h1, h2]; ring
    simp only [hx0, hy0, bne_self_eq_false, Bool.false_eq_true, ite_false, hpI, hp1I, hxy]
    exact ⟨hdiv1, hdiv2⟩
  · have hxn : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp hx0
    have hyp : 0 ≤ y.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hy0; simp at this; omega
    have hxy : x.toInt * y.toInt = -((x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ)) := by
      have h1 : (x.toInt.natAbs : ℤ) = -x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = y.toInt := by omega
      rw [h1, h2]; ring
    simp only [hx0, hy0, decide_true, decide_false, Bool.bne_false, ite_true, hnp1I, hnpI, hxy]
    constructor <;> linarith
  · have hxp : 0 ≤ x.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hx0; simp at this; omega
    have hyn : y.toInt < 0 := Int64.lt_iff_toInt_lt.mp hy0
    have hxy : x.toInt * y.toInt = -((x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ)) := by
      have h1 : (x.toInt.natAbs : ℤ) = x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = -y.toInt := by omega
      rw [h1, h2]; ring
    simp only [hx0, hy0, decide_true, decide_false, Bool.bne_true, Bool.not_false, ite_true, hnp1I, hnpI, hxy]
    constructor <;> linarith
  · have hxp : 0 ≤ x.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hx0; simp at this; omega
    have hyp : 0 ≤ y.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hy0; simp at this; omega
    have hxy : x.toInt * y.toInt = (x.toInt.natAbs : ℤ) * (y.toInt.natAbs : ℤ) := by
      have h1 : (x.toInt.natAbs : ℤ) = x.toInt := by omega
      have h2 : (y.toInt.natAbs : ℤ) = y.toInt := by omega
      rw [h1, h2]
    simp only [hx0, hy0, bne_self_eq_false, Bool.false_eq_true, ite_false, hpI, hp1I, hxy]
    exact ⟨hdiv1, hdiv2⟩

/-! ### 2. `IContains64` interval arithmetic soundness -/

def IContains64 (a : Int64 × Int64) (x : ℝ) : Prop :=
  (a.1.toInt : ℝ) ≤ x ∧ x ≤ (a.2.toInt : ℝ)

theorem iadd64_sound {a b : Int64 × Int64} {x y : ℝ}
    (haO : okI55 a = true) (hbO : okI55 b = true)
    (ha : IContains64 a x) (hb : IContains64 b y) :
    IContains64 (iadd64 a b) (x + y) := by
  obtain ⟨ha1, ha2⟩ := okI55_iff.mp haO
  obtain ⟨hb1, hb2⟩ := okI55_iff.mp hbO
  obtain ⟨_, _⟩ := ok55_iff.mp ha1; obtain ⟨_, _⟩ := ok55_iff.mp ha2
  obtain ⟨_, _⟩ := ok55_iff.mp hb1; obtain ⟨_, _⟩ := ok55_iff.mp hb2
  unfold iadd64 IContains64
  rw [int64_add_toInt (by omega) (by omega), int64_add_toInt (by omega) (by omega)]
  push_cast
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

theorem isub64_sound {a b : Int64 × Int64} {x y : ℝ}
    (haO : okI55 a = true) (hbO : okI55 b = true)
    (ha : IContains64 a x) (hb : IContains64 b y) :
    IContains64 (isub64 a b) (x - y) := by
  obtain ⟨ha1, ha2⟩ := okI55_iff.mp haO
  obtain ⟨hb1, hb2⟩ := okI55_iff.mp hbO
  obtain ⟨_, _⟩ := ok55_iff.mp ha1; obtain ⟨_, _⟩ := ok55_iff.mp ha2
  obtain ⟨_, _⟩ := ok55_iff.mp hb1; obtain ⟨_, _⟩ := ok55_iff.mp hb2
  unfold isub64 IContains64
  rw [int64_sub_toInt (by omega) (by omega), int64_sub_toInt (by omega) (by omega)]
  push_cast
  exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

theorem tdiv_pos_nonneg {a d : ℤ} (ha : 0 ≤ a) (hd : 0 < d) :
    d * (a.tdiv d) ≤ a ∧ a < d * (a.tdiv d + 1) := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha]
  have h1 := Int.mul_ediv_add_emod a d
  have h2 := Int.emod_nonneg a (ne_of_gt hd)
  have h3 := Int.emod_lt_of_pos a hd
  constructor <;> linarith

theorem tdiv_pos_neg {a d : ℤ} (ha : a ≤ 0) (hd : 0 < d) :
    a ≤ d * (a.tdiv d) ∧ d * (a.tdiv d - 1) < a := by
  have h : (-a).tdiv d = -(a.tdiv d) := Int.neg_tdiv a d
  have hnn : 0 ≤ -a := by omega
  have hb := tdiv_pos_nonneg hnn hd
  rw [h] at hb
  constructor <;> linarith

theorem int64_ofInt_toInt {n : ℤ} (hlo : -(2 ^ 63 : ℤ) ≤ n) (hhi : n < 2 ^ 63) :
    (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]
  change n.bmod (2 ^ 64) = n
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int64_div_pos_toInt {x : Int64} {d : Int64}
    (hx : -(2 ^ 62 : ℤ) < x.toInt ∧ x.toInt < 2 ^ 62) (hd : 0 < d.toInt) :
    (x / d).toInt = x.toInt.tdiv d.toInt := by
  rw [Int64.toInt_div]
  have hbound : -(2 ^ 63 : ℤ) ≤ x.toInt.tdiv d.toInt ∧ x.toInt.tdiv d.toInt < 2 ^ 63 := by
    rcases le_total 0 x.toInt with hxp | hxn
    · have hb := tdiv_pos_nonneg hxp hd
      have h1 : 0 ≤ x.toInt.tdiv d.toInt := by nlinarith
      have h2 : x.toInt.tdiv d.toInt ≤ x.toInt := by nlinarith
      omega
    · have hb := tdiv_pos_neg hxn hd
      have h1 : x.toInt.tdiv d.toInt ≤ 0 := by nlinarith
      have h2 : x.toInt ≤ x.toInt.tdiv d.toInt := by nlinarith
      omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem idiv2_64_sound {a : Int64 × Int64} {x : ℝ}
    (haO : okI55 a = true) (ha : IContains64 a x) :
    IContains64 (idiv2_64 a) (x / 2) := by
  obtain ⟨ha1, ha2⟩ := okI55_iff.mp haO
  obtain ⟨_, _⟩ := ok55_iff.mp ha1; obtain ⟨_, _⟩ := ok55_iff.mp ha2
  have h2I : (2 : Int64).toInt = 2 := by decide
  unfold idiv2_64 IContains64
  constructor
  · by_cases h1 : a.1 < 0
    · rw [ite_eq_left h1]
      have ha1n : a.1.toInt < 0 := Int64.lt_iff_toInt_lt.mp h1
      have hsub : (a.1 - 1).toInt = a.1.toInt - 1 := by
        rw [int64_sub_toInt (by simp; omega) (by simp; omega)]; simp
      rw [int64_div_pos_toInt (by rw [hsub]; omega) (by rw [h2I]; omega), hsub, h2I]
      have hZ : 2 * ((a.1.toInt - 1).tdiv 2) ≤ a.1.toInt := by
        have := (tdiv_pos_neg (a := a.1.toInt - 1) (d := 2) (by omega) (by decide)).2; omega
      have hR : 2 * (((a.1.toInt - 1).tdiv 2 : ℤ) : ℝ) ≤ (a.1.toInt : ℝ) := by exact_mod_cast hZ
      linarith [ha.1]
    · rw [ite_eq_right h1]
      have ha1p : 0 ≤ a.1.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h1; simp at this; omega
      rw [int64_div_pos_toInt (by omega) (by rw [h2I]; omega), h2I]
      have hZ : 2 * (a.1.toInt.tdiv 2) ≤ a.1.toInt := (tdiv_pos_nonneg ha1p (by decide : (0 : ℤ) < 2)).1
      have hR : 2 * ((a.1.toInt.tdiv 2 : ℤ) : ℝ) ≤ (a.1.toInt : ℝ) := by exact_mod_cast hZ
      linarith [ha.1]
  · by_cases h2 : a.2 < 0
    · rw [ite_eq_left h2]
      have ha2n : a.2.toInt < 0 := Int64.lt_iff_toInt_lt.mp h2
      rw [int64_div_pos_toInt (by omega) (by rw [h2I]; omega), h2I]
      have hZ : a.2.toInt ≤ 2 * (a.2.toInt.tdiv 2) := (tdiv_pos_neg ha2n.le (by decide : (0 : ℤ) < 2)).1
      have hR : (a.2.toInt : ℝ) ≤ 2 * ((a.2.toInt.tdiv 2 : ℤ) : ℝ) := by exact_mod_cast hZ
      linarith [ha.2]
    · rw [ite_eq_right h2]
      have ha2p : 0 ≤ a.2.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h2; simp at this; omega
      have hadd : (a.2 + 1).toInt = a.2.toInt + 1 := by
        rw [int64_add_toInt (by simp; omega) (by simp; omega)]; simp
      rw [int64_div_pos_toInt (by rw [hadd]; omega) (by rw [h2I]; omega), hadd, h2I]
      have hZ : a.2.toInt ≤ 2 * ((a.2.toInt + 1).tdiv 2) := by
        have := (tdiv_pos_nonneg (a := a.2.toInt + 1) (d := 2) (by omega) (by decide)).2; omega
      have hR : (a.2.toInt : ℝ) ≤ 2 * (((a.2.toInt + 1).tdiv 2 : ℤ) : ℝ) := by exact_mod_cast hZ
      linarith [ha.2]

theorem idiv2_64_ok {a : Int64 × Int64} (haO : okI55 a = true) :
    okI55 (idiv2_64 a) = true := by
  obtain ⟨ha1, ha2⟩ := okI55_iff.mp haO
  obtain ⟨_, _⟩ := ok55_iff.mp ha1; obtain ⟨_, _⟩ := ok55_iff.mp ha2
  have h2I : (2 : Int64).toInt = 2 := by decide
  rw [okI55_iff, ok55_iff, ok55_iff]
  unfold idiv2_64
  constructor
  · by_cases h1 : a.1 < 0
    · rw [ite_eq_left h1]
      have ha1n : a.1.toInt < 0 := Int64.lt_iff_toInt_lt.mp h1
      have hsub : (a.1 - 1).toInt = a.1.toInt - 1 := by
        rw [int64_sub_toInt (by simp; omega) (by simp; omega)]; simp
      rw [int64_div_pos_toInt (by rw [hsub]; omega) (by rw [h2I]; omega), hsub, h2I]
      have hb := tdiv_pos_neg (a := a.1.toInt - 1) (d := 2) (by omega) (by decide); omega
    · rw [ite_eq_right h1, int64_div_pos_toInt (by omega) (by rw [h2I]; omega), h2I]
      have ha1p : 0 ≤ a.1.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h1; simp at this; omega
      have hb := tdiv_pos_nonneg ha1p (by decide : (0 : ℤ) < 2); omega
  · by_cases h2 : a.2 < 0
    · rw [ite_eq_left h2, int64_div_pos_toInt (by omega) (by rw [h2I]; omega), h2I]
      have ha2n : a.2.toInt < 0 := Int64.lt_iff_toInt_lt.mp h2
      have hb := tdiv_pos_neg ha2n.le (by decide : (0 : ℤ) < 2); omega
    · rw [ite_eq_right h2]
      have ha2p : 0 ≤ a.2.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h2; simp at this; omega
      have hadd : (a.2 + 1).toInt = a.2.toInt + 1 := by
        rw [int64_add_toInt (by simp; omega) (by simp; omega)]; simp
      rw [int64_div_pos_toInt (by rw [hadd]; omega) (by rw [h2I]; omega), hadd, h2I]
      have hb := tdiv_pos_nonneg (a := a.2.toInt + 1) (d := 2) (by omega) (by decide); omega

theorem idiv4_64_sound {a : Int64 × Int64} {x : ℝ}
    (haO : okI55 a = true) (ha : IContains64 a x) :
    IContains64 (idiv4_64 a) (x / 4) := by
  obtain ⟨ha1, ha2⟩ := okI55_iff.mp haO
  obtain ⟨_, _⟩ := ok55_iff.mp ha1; obtain ⟨_, _⟩ := ok55_iff.mp ha2
  have h4I : (4 : Int64).toInt = 4 := by decide
  have h3I : (3 : Int64).toInt = 3 := by decide
  unfold idiv4_64 IContains64
  constructor
  · by_cases h1 : a.1 < 0
    · rw [ite_eq_left h1]
      have ha1n : a.1.toInt < 0 := Int64.lt_iff_toInt_lt.mp h1
      have hsub : (a.1 - 3).toInt = a.1.toInt - 3 := by
        rw [int64_sub_toInt (by rw [h3I]; omega) (by rw [h3I]; omega), h3I]
      rw [int64_div_pos_toInt (by rw [hsub]; omega) (by rw [h4I]; omega), hsub, h4I]
      have hZ : 4 * ((a.1.toInt - 3).tdiv 4) ≤ a.1.toInt := by
        have := (tdiv_pos_neg (a := a.1.toInt - 3) (d := 4) (by omega) (by decide)).2; omega
      have hR : 4 * (((a.1.toInt - 3).tdiv 4 : ℤ) : ℝ) ≤ (a.1.toInt : ℝ) := by exact_mod_cast hZ
      linarith [ha.1]
    · rw [ite_eq_right h1]
      have ha1p : 0 ≤ a.1.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h1; simp at this; omega
      rw [int64_div_pos_toInt (by omega) (by rw [h4I]; omega), h4I]
      have hZ : 4 * (a.1.toInt.tdiv 4) ≤ a.1.toInt := (tdiv_pos_nonneg ha1p (by decide : (0 : ℤ) < 4)).1
      have hR : 4 * ((a.1.toInt.tdiv 4 : ℤ) : ℝ) ≤ (a.1.toInt : ℝ) := by exact_mod_cast hZ
      linarith [ha.1]
  · by_cases h2 : a.2 < 0
    · rw [ite_eq_left h2]
      have ha2n : a.2.toInt < 0 := Int64.lt_iff_toInt_lt.mp h2
      rw [int64_div_pos_toInt (by omega) (by rw [h4I]; omega), h4I]
      have hZ : a.2.toInt ≤ 4 * (a.2.toInt.tdiv 4) := (tdiv_pos_neg ha2n.le (by decide : (0 : ℤ) < 4)).1
      have hR : (a.2.toInt : ℝ) ≤ 4 * ((a.2.toInt.tdiv 4 : ℤ) : ℝ) := by exact_mod_cast hZ
      linarith [ha.2]
    · rw [ite_eq_right h2]
      have ha2p : 0 ≤ a.2.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h2; simp at this; omega
      have hadd : (a.2 + 3).toInt = a.2.toInt + 3 := by
        rw [int64_add_toInt (by rw [h3I]; omega) (by rw [h3I]; omega), h3I]
      rw [int64_div_pos_toInt (by rw [hadd]; omega) (by rw [h4I]; omega), hadd, h4I]
      have hZ : a.2.toInt ≤ 4 * ((a.2.toInt + 3).tdiv 4) := by
        have := (tdiv_pos_nonneg (a := a.2.toInt + 3) (d := 4) (by omega) (by decide)).2; omega
      have hR : (a.2.toInt : ℝ) ≤ 4 * (((a.2.toInt + 3).tdiv 4 : ℤ) : ℝ) := by exact_mod_cast hZ
      linarith [ha.2]

theorem imul48_64_sound {a b : Int64 × Int64} {x y : ℝ}
    (haO : okI55 a = true) (hbO : okI55 b = true)
    (ha : IContains64 a (x * (scale48Z : ℝ))) (hb : IContains64 b (y * (scale48Z : ℝ))) :
    IContains64 (imul48_64 a b) (x * y * (scale48Z : ℝ)) := by
  obtain ⟨ha1, ha2⟩ := okI55_iff.mp haO
  obtain ⟨hb1, hb2⟩ := okI55_iff.mp hbO
  have hS : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS2 : ((2 ^ 48 : ℤ) : ℝ) = (scale48Z : ℝ) := by norm_num [scale48Z]
  have hlo (u v : Int64) (hu : ok55 u = true) (hv : ok55 v = true) :
      ((mul48Lo64 u v).toInt : ℝ) * (scale48Z : ℝ) ≤ (u.toInt : ℝ) * (v.toInt : ℝ) := by
    rw [← hS2]; exact_mod_cast (mul48_bounds hu hv).1
  have hhi (u v : Int64) (hu : ok55 u = true) (hv : ok55 v = true) :
      (u.toInt : ℝ) * (v.toInt : ℝ) ≤ ((mul48Hi64 u v).toInt : ℝ) * (scale48Z : ℝ) := by
    rw [← hS2]; exact_mod_cast (mul48_bounds hu hv).2
  have hmin := int64_min_toInt
  have hmax := int64_max_toInt
  have hxy : x * y * (scale48Z : ℝ) * (scale48Z : ℝ) = (x * (scale48Z : ℝ)) * (y * (scale48Z : ℝ)) := by ring
  unfold imul48_64 IContains64
  rw [hmin, hmin, hmin, hmax, hmax, hmax]
  constructor
  · apply le_of_mul_le_mul_right _ hS
    rw [hxy]
    rcases le_total 0 (y * (scale48Z : ℝ)) with hy | hy
    · rcases le_total 0 (a.1.toInt : ℝ) with h1 | h1
      · calc _ ≤ ((mul48Lo64 a.1 b.1).toInt : ℝ) * (scale48Z : ℝ) :=
              mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hS.le
          _ ≤ (a.1.toInt : ℝ) * (b.1.toInt : ℝ) := hlo a.1 b.1 ha1 hb1
          _ ≤ _ := by nlinarith [ha.1, hb.1, hy, h1]
      · calc _ ≤ ((mul48Lo64 a.1 b.2).toInt : ℝ) * (scale48Z : ℝ) :=
              mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hS.le
          _ ≤ (a.1.toInt : ℝ) * (b.2.toInt : ℝ) := hlo a.1 b.2 ha1 hb2
          _ ≤ _ := by nlinarith [ha.1, hb.2, hy, h1]
    · rcases le_total 0 (a.2.toInt : ℝ) with h2 | h2
      · calc _ ≤ ((mul48Lo64 a.2 b.1).toInt : ℝ) * (scale48Z : ℝ) :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hS.le
          _ ≤ (a.2.toInt : ℝ) * (b.1.toInt : ℝ) := hlo a.2 b.1 ha2 hb1
          _ ≤ _ := by nlinarith [ha.2, hb.1, hy, h2]
      · calc _ ≤ ((mul48Lo64 a.2 b.2).toInt : ℝ) * (scale48Z : ℝ) :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hS.le
          _ ≤ (a.2.toInt : ℝ) * (b.2.toInt : ℝ) := hlo a.2 b.2 ha2 hb2
          _ ≤ _ := by nlinarith [ha.2, hb.2, hy, h2]
  · apply le_of_mul_le_mul_right _ hS
    rw [hxy]
    rcases le_total 0 (y * (scale48Z : ℝ)) with hy | hy
    · rcases le_total 0 (a.2.toInt : ℝ) with h2 | h2
      · calc _ ≤ (a.2.toInt : ℝ) * (b.2.toInt : ℝ) := by nlinarith [ha.2, hb.2, hy, h2]
          _ ≤ ((mul48Hi64 a.2 b.2).toInt : ℝ) * (scale48Z : ℝ) := hhi a.2 b.2 ha2 hb2
          _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hS.le
      · calc _ ≤ (a.2.toInt : ℝ) * (b.1.toInt : ℝ) := by nlinarith [ha.2, hb.1, hy, h2]
          _ ≤ ((mul48Hi64 a.2 b.1).toInt : ℝ) * (scale48Z : ℝ) := hhi a.2 b.1 ha2 hb1
          _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hS.le
    · rcases le_total 0 (a.1.toInt : ℝ) with h1 | h1
      · calc _ ≤ (a.1.toInt : ℝ) * (b.2.toInt : ℝ) := by nlinarith [ha.1, hb.2, hy, h1]
          _ ≤ ((mul48Hi64 a.1 b.2).toInt : ℝ) * (scale48Z : ℝ) := hhi a.1 b.2 ha1 hb2
          _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hS.le
      · calc _ ≤ (a.1.toInt : ℝ) * (b.1.toInt : ℝ) := by nlinarith [ha.1, hb.1, hy, h1]
          _ ≤ ((mul48Hi64 a.1 b.1).toInt : ℝ) * (scale48Z : ℝ) := hhi a.1 b.1 ha1 hb1
          _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hS.le

theorem isq48_64_sound {a : Int64 × Int64} {x : ℝ}
    (haO : okI55 a = true) (ha : IContains64 a (x * (scale48Z : ℝ))) :
    IContains64 (isq48_64 a) (x ^ 2 * (scale48Z : ℝ)) := by
  obtain ⟨ha1, ha2⟩ := okI55_iff.mp haO
  have hS : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS2 : ((2 ^ 48 : ℤ) : ℝ) = (scale48Z : ℝ) := by norm_num [scale48Z]
  have hlo (u : Int64) (hu : ok55 u = true) :
      ((mul48Lo64 u u).toInt : ℝ) * (scale48Z : ℝ) ≤ (u.toInt : ℝ) * (u.toInt : ℝ) := by
    rw [← hS2]; exact_mod_cast (mul48_bounds hu hu).1
  have hhi (u : Int64) (hu : ok55 u = true) :
      (u.toInt : ℝ) * (u.toInt : ℝ) ≤ ((mul48Hi64 u u).toInt : ℝ) * (scale48Z : ℝ) := by
    rw [← hS2]; exact_mod_cast (mul48_bounds hu hu).2
  have hxsq : x ^ 2 * (scale48Z : ℝ) * (scale48Z : ℝ) = (x * (scale48Z : ℝ)) * (x * (scale48Z : ℝ)) := by ring
  unfold isq48_64 IContains64
  by_cases h1 : (0 : Int64) ≤ a.1
  · rw [ite_eq_left h1]
    have ha1p : (0 : ℝ) ≤ (a.1.toInt : ℝ) := by exact_mod_cast Int64.le_iff_toInt_le.mp h1
    constructor
    · apply le_of_mul_le_mul_right _ hS; rw [hxsq]
      exact (hlo a.1 ha1).trans (by nlinarith [ha.1, ha1p])
    · apply le_of_mul_le_mul_right _ hS; rw [hxsq]
      exact (by nlinarith [ha.1, ha.2, ha1p] : _ ≤ (a.2.toInt : ℝ) * (a.2.toInt : ℝ)).trans (hhi a.2 ha2)
  · rw [ite_eq_right h1]
    by_cases h2 : a.2 ≤ (0 : Int64)
    · rw [ite_eq_left h2]
      have ha2n : (a.2.toInt : ℝ) ≤ 0 := by exact_mod_cast Int64.le_iff_toInt_le.mp h2
      constructor
      · apply le_of_mul_le_mul_right _ hS; rw [hxsq]
        exact (hlo a.2 ha2).trans (by nlinarith [ha.2, ha2n])
      · apply le_of_mul_le_mul_right _ hS; rw [hxsq]
        exact (by nlinarith [ha.1, ha.2, ha2n] : _ ≤ (a.1.toInt : ℝ) * (a.1.toInt : ℝ)).trans (hhi a.1 ha1)
    · rw [ite_eq_right h2]
      have hmax := int64_max_toInt
      constructor
      · simp; positivity
      · rw [hmax]
        apply le_of_mul_le_mul_right _ hS; rw [hxsq]
        rcases le_total (x * (scale48Z : ℝ)) 0 with hx | hx
        · calc _ ≤ (a.1.toInt : ℝ) * (a.1.toInt : ℝ) := by nlinarith [ha.1, hx]
            _ ≤ ((mul48Hi64 a.1 a.1).toInt : ℝ) * (scale48Z : ℝ) := hhi a.1 ha1
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hS.le
        · calc _ ≤ (a.2.toInt : ℝ) * (a.2.toInt : ℝ) := by nlinarith [ha.2, hx]
            _ ≤ ((mul48Hi64 a.2 a.2).toInt : ℝ) * (scale48Z : ℝ) := hhi a.2 ha2
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hS.le

/-! ### 3. Pure-`UInt64`/`Int64` `acosCheck40U64_sound` -/

theorem cos4_err (x : ℝ) (hx : |x| ≤ 1 / 512) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ 1 / (2 ^ 60 : ℝ) := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have hstep : ‖(x : ℂ) * Complex.I‖ / (Nat.succ 6 : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [hnorm]; linarith
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 6) hstep
  have hp : ‖(x : ℂ) * Complex.I‖ ^ 6 / (Nat.factorial 6 : ℝ) * 2 ≤ 1 / (2 ^ 60 : ℝ) := by
    rw [hnorm]
    calc |x| ^ 6 / (Nat.factorial 6 : ℝ) * 2
        ≤ (1 / 512 : ℝ) ^ 6 / (Nat.factorial 6 : ℝ) * 2 := by gcongr
      _ ≤ 1 / (2 ^ 60 : ℝ) := by norm_num [Nat.factorial]
  have hsum : (∑ m ∈ Finset.range 6, ((x : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)).re =
      1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial]
    norm_num [mul_pow, Complex.I_sq, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
    ring
  have hr := Complex.abs_re_le_norm (Complex.exp ((x : ℂ) * Complex.I) -
    ∑ m ∈ Finset.range 6, ((x : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
  rw [Complex.sub_re, hsum, Complex.exp_ofReal_mul_I_re] at hr
  exact hr.trans (h.trans hp)

theorem sin5_err (x : ℝ) (hx : |x| ≤ 1 / 512) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ 1 / (2 ^ 60 : ℝ) := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have hstep : ‖(x : ℂ) * Complex.I‖ / (Nat.succ 6 : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [hnorm]; linarith
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 6) hstep
  have hp : ‖(x : ℂ) * Complex.I‖ ^ 6 / (Nat.factorial 6 : ℝ) * 2 ≤ 1 / (2 ^ 60 : ℝ) := by
    rw [hnorm]
    calc |x| ^ 6 / (Nat.factorial 6 : ℝ) * 2
        ≤ (1 / 512 : ℝ) ^ 6 / (Nat.factorial 6 : ℝ) * 2 := by gcongr
      _ ≤ 1 / (2 ^ 60 : ℝ) := by norm_num [Nat.factorial]
  have hsum : (∑ m ∈ Finset.range 6, ((x : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)).im =
      x - x ^ 3 / 6 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial]
    norm_num [mul_pow, Complex.I_sq, Complex.add_im, Complex.mul_im, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
    ring
  have hi := Complex.abs_im_le_norm (Complex.exp ((x : ℂ) * Complex.I) -
    ∑ m ∈ Finset.range 6, ((x : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
  rw [Complex.sub_im, hsum, Complex.exp_ofReal_mul_I_im] at hi
  exact hi.trans (h.trans hp)
