module

public import DiskCovering.N29.Lower.B17.K11.U64Arith
meta import DiskCovering.N29.Lower.B17.K11.U64Arith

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

theorem acosCheck40U64_taylor {rem cK sK c4 s5 : Int64} {lo54 r r2 r3 r4 s5Mag : UInt64} {θ s : ℝ}
    (hremLo : -(2 ^ 31 : ℤ) ≤ rem.toInt) (hremHi : rem.toInt ≤ 2 ^ 31)
    (hlo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hloHi : lo54.toNat ≤ 2 * 2 ^ 54)
    (hcKErr : |Real.cos θ - (cK.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)))
    (hsKErr : |Real.sin θ - (sK.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)))
    (hcKOk : ok55 cK = true) (hsKOk : ok55 sK = true)
    (hrDef : absU64 rem = r)
    (hr2Def : (r * r) >>> 26 = r2)
    (hr3Def : ((r2 >>> 4) * r) >>> 36 = r3)
    (hr4Def : ((r2 >>> 18) * (r2 >>> 18)) >>> 18 = r4)
    (hc4Def : (s54U - (r2 >>> 1) + r4 / 24).toInt64 = c4)
    (hs5MagDef : (r <<< 14) - r3 / 6 = s5Mag)
    (hs5Def : (if rem < 0 then -s5Mag.toInt64 else s5Mag.toInt64) = s5)
    (hok : decide (mul54Hi64 cK c4 - mul54Lo64 sK s5 + (12 : Int64) ≤ (lo54 >>> 1).toInt64) = true) :
    Real.cos (θ + (rem.toInt : ℝ) / (2 ^ 40 : ℝ)) ≤ s / 2 := by
  have hS54 : (0 : ℝ) < (2 ^ 54 : ℝ) := by positivity
  have hremOk : ok55 rem = true := ok55_iff.mpr ⟨by omega, by omega⟩
  set δ : ℝ := (rem.toInt : ℝ) / (2 ^ 40 : ℝ)
  have hδAbs : |δ| ≤ 1 / 512 := by
    dsimp only [δ]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    have h1 : |(rem.toInt : ℝ)| ≤ 2 ^ 31 := by
      rw [_root_.abs_le]; exact ⟨by exact_mod_cast hremLo, by exact_mod_cast hremHi⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40)]; linarith
  have hrSpec : r.toNat = rem.toInt.natAbs ∧ r.toNat < 2 ^ 55 := by
    rw [← hrDef]; exact absU64_spec hremOk
  have hrLe : r.toNat ≤ 2 ^ 31 := by rw [hrSpec.1]; omega
  have hrR : (r.toNat : ℝ) = |(rem.toInt : ℝ)| := by
    rw [hrSpec.1, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hδAbsEq : |δ| = (r.toNat : ℝ) / (2 ^ 40 : ℝ) := by
    dsimp only [δ]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40), hrR]
  have hr2N : r2.toNat = (r.toNat * r.toNat) / 2 ^ 26 := by
    rw [← hr2Def]
    have hrrLt : r.toNat * r.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hrLe hrLe) (by norm_num)
    have hrr : (r * r).toNat = r.toNat * r.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hrrLt]
    rw [uint64_shiftRight_toNat _ 26 26 rfl (by decide), hrr]
  have hr2Le : r2.toNat ≤ 2 ^ 36 := by
    rw [hr2N]; have := Nat.mul_le_mul hrLe hrLe; omega
  have hr3N : r3.toNat = ((r2.toNat / 2 ^ 4) * r.toNat) / 2 ^ 36 := by
    rw [← hr3Def]
    have hsh4 : (r2 >>> 4).toNat = r2.toNat / 2 ^ 4 := uint64_shiftRight_toNat r2 4 4 rfl (by decide)
    have hmulLt : (r2.toNat / 2 ^ 4) * r.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : r2.toNat / 2 ^ 4 ≤ 2 ^ 32) hrLe) (by norm_num)
    have hmul : ((r2 >>> 4) * r).toNat = (r2.toNat / 2 ^ 4) * r.toNat := by
      rw [UInt64.toNat_mul, hsh4, Nat.mod_eq_of_lt hmulLt]
    rw [uint64_shiftRight_toNat _ 36 36 rfl (by decide), hmul]
  have hr3Le : r3.toNat ≤ 2 ^ 27 := by
    rw [hr3N]
    have := Nat.mul_le_mul (by omega : r2.toNat / 2 ^ 4 ≤ 2 ^ 32) hrLe
    omega
  have hr4N : r4.toNat = ((r2.toNat / 2 ^ 18) * (r2.toNat / 2 ^ 18)) / 2 ^ 18 := by
    rw [← hr4Def]
    have hsh18 : (r2 >>> 18).toNat = r2.toNat / 2 ^ 18 := uint64_shiftRight_toNat r2 18 18 rfl (by decide)
    have hmulLt : (r2.toNat / 2 ^ 18) * (r2.toNat / 2 ^ 18) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : r2.toNat / 2 ^ 18 ≤ 2 ^ 18) (by omega : r2.toNat / 2 ^ 18 ≤ 2 ^ 18)) (by norm_num)
    have hmul : ((r2 >>> 18) * (r2 >>> 18)).toNat = (r2.toNat / 2 ^ 18) * (r2.toNat / 2 ^ 18) := by
      rw [UInt64.toNat_mul, hsh18, Nat.mod_eq_of_lt hmulLt]
    rw [uint64_shiftRight_toNat _ 18 18 rfl (by decide), hmul]
  have hr4Le : r4.toNat ≤ 2 ^ 18 := by
    rw [hr4N]
    have := Nat.mul_le_mul (by omega : r2.toNat / 2 ^ 18 ≤ 2 ^ 18) (by omega : r2.toNat / 2 ^ 18 ≤ 2 ^ 18)
    omega
  have hr2Half : (r2 >>> 1).toNat = r2.toNat / 2 := by simpa using uint64_shiftRight_toNat r2 1 1 rfl (by decide)
  have hr4Div : (r4 / 24).toNat = r4.toNat / 24 := by rw [UInt64.toNat_div]; rfl
  have hr3Div : (r3 / 6).toNat = r3.toNat / 6 := by rw [UInt64.toNat_div]; rfl
  have hrSh14 : (r <<< 14).toNat = r.toNat * 2 ^ 14 := by
    rw [UInt64.toNat_shiftLeft]
    have h1 : (14 : UInt64).toNat % 64 = 14 := by decide
    rw [h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hc4U : (s54U - (r2 >>> 1) + r4 / 24).toNat = 2 ^ 54 - r2.toNat / 2 + r4.toNat / 24 := by
    have hsub : (s54U - (r2 >>> 1)).toNat = 2 ^ 54 - r2.toNat / 2 := by
      rw [UInt64.toNat_sub_of_le s54U (r2 >>> 1) (UInt64.le_iff_toNat_le.mpr (by rw [s54U_toNat, hr2Half]; omega)),
          s54U_toNat, hr2Half]
    rw [UInt64.toNat_add, hsub, hr4Div, Nat.mod_eq_of_lt (by omega)]
  have hc4I : c4.toInt = (2 ^ 54 : ℤ) - (r2.toNat / 2 : ℕ) + (r4.toNat / 24 : ℕ) := by
    rw [← hc4Def, int64_toInt_of_toUInt64 (by rw [hc4U]; omega), hc4U]; omega
  have hc4Ok : ok55 c4 = true := ok55_iff.mpr ⟨by omega, by omega⟩
  have hs5SubLe : r3.toNat / 6 ≤ r.toNat * 2 ^ 14 := by
    have h1 : r2.toNat ≤ r.toNat * 2 ^ 5 := by
      rw [hr2N]; have := Nat.mul_le_mul_left r.toNat hrLe; omega
    have h2 : r3.toNat ≤ r.toNat * 2 ^ 14 := by
      rw [hr3N]
      have hdiv : r2.toNat / 2 ^ 4 ≤ r.toNat * 2 := by omega
      have := Nat.mul_le_mul hdiv hrLe
      omega
    omega
  have hs5MagN : s5Mag.toNat = r.toNat * 2 ^ 14 - r3.toNat / 6 := by
    rw [← hs5MagDef, UInt64.toNat_sub_of_le (r <<< 14) (r3 / 6) (UInt64.le_iff_toNat_le.mpr (by rw [hrSh14, hr3Div]; exact hs5SubLe)),
        hrSh14, hr3Div]
  have hs5MagI : s5Mag.toInt64.toInt = (r.toNat * 2 ^ 14 - r3.toNat / 6 : ℕ) := by
    rw [int64_toInt_of_toUInt64 (by rw [hs5MagN]; omega), hs5MagN]
  have hs5I : s5.toInt = if rem < 0 then -((r.toNat * 2 ^ 14 - r3.toNat / 6 : ℕ) : ℤ)
      else ((r.toNat * 2 ^ 14 - r3.toNat / 6 : ℕ) : ℤ) := by
    rw [← hs5Def]
    split_ifs
    · rw [int64_neg_toInt (by rw [hs5MagI]; omega), hs5MagI]
    · exact hs5MagI
  have hs5Ok : ok55 s5 = true := ok55_iff.mpr (by rw [hs5I]; split_ifs <;> omega)
  have hr2Err : |δ ^ 2 - (r2.toNat : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 ^ 54 : ℝ) := by
    have hd2 : δ ^ 2 = ((r.toNat * r.toNat : ℕ) : ℝ) / (2 ^ 26 * 2 ^ 54 : ℝ) := by
      rw [← sq_abs, hδAbsEq]; push_cast; ring
    rw [hd2, hr2N]
    have hq := Nat.div_add_mod (r.toNat * r.toNat) (2 ^ 26)
    have hm := Nat.mod_lt (r.toNat * r.toNat) (by positivity : 0 < 2 ^ 26)
    have hqR : (2 ^ 26 : ℝ) * (((r.toNat * r.toNat) / 2 ^ 26 : ℕ) : ℝ) +
        (((r.toNat * r.toNat) % 2 ^ 26 : ℕ) : ℝ) = ((r.toNat * r.toNat : ℕ) : ℝ) := by
      exact_mod_cast hq
    have hmR : (((r.toNat * r.toNat) % 2 ^ 26 : ℕ) : ℝ) < 2 ^ 26 := by exact_mod_cast hm
    have hsub : ((r.toNat * r.toNat : ℕ) : ℝ) / (2 ^ 26 * 2 ^ 54 : ℝ) -
        (((r.toNat * r.toNat) / 2 ^ 26 : ℕ) : ℝ) / (2 ^ 54 : ℝ) =
        (((r.toNat * r.toNat) % 2 ^ 26 : ℕ) : ℝ) / (2 ^ 26 * 2 ^ 54 : ℝ) := by
      rw [← hqR]; ring
    rw [hsub, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hmR]
  have hr4Err : |δ ^ 4 / 24 - ((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ)| ≤ 13 / (10 * (2 ^ 54 : ℝ)) := by
    have hsh := Nat.div_add_mod r2.toNat (2 ^ 18)
    have hm := Nat.mod_lt r2.toNat (by positivity : 0 < 2 ^ 18)
    have hshR : (2 ^ 18 : ℝ) * ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) + ((r2.toNat % 2 ^ 18 : ℕ) : ℝ) = (r2.toNat : ℝ) := by exact_mod_cast hsh
    have hmR : ((r2.toNat % 2 ^ 18 : ℕ) : ℝ) < 2 ^ 18 := by exact_mod_cast hm
    have hdiff1 : |δ ^ 2 - ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ)| ≤ 2 / (2 ^ 36 : ℝ) := by
      have hA : |(r2.toNat : ℝ) / (2 ^ 54 : ℝ) - ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ)| ≤ 1 / (2 ^ 36 : ℝ) := by
        have heq : (r2.toNat : ℝ) / (2 ^ 54 : ℝ) - ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ) =
            ((r2.toNat % 2 ^ 18 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by rw [← hshR]; ring
        rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmR]
      have htri := abs_sub_le (δ ^ 2) ((r2.toNat : ℝ) / (2 ^ 54 : ℝ)) (((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ))
      linarith only [htri, hr2Err, hA, show (1 : ℝ) / (2 ^ 54 : ℝ) ≤ 1 / (2 ^ 36 : ℝ) by norm_num]
    have hsum1 : |δ ^ 2 + ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ)| ≤ 2 / (2 ^ 18 : ℝ) := by
      have hδ2 : δ ^ 2 ≤ (1 / 512 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδAbs 2
      have hr2B : ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) ≤ 2 ^ 18 := by exact_mod_cast (by omega : r2.toNat / 2 ^ 18 ≤ 2 ^ 18)
      rw [abs_of_nonneg (by positivity)]
      have hdiv : ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ) ≤ 1 / (2 ^ 18 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hr2B]
      linarith only [hδ2, hdiv, show (1 / 512 : ℝ) ^ 2 = 1 / (2 ^ 18 : ℝ) by norm_num]
    have h1 : |δ ^ 4 - ((r2.toNat / 2 ^ 18 * (r2.toNat / 2 ^ 18) : ℕ) : ℝ) / (2 ^ 18 * 2 ^ 54 : ℝ)| ≤ 4 / (2 ^ 54 : ℝ) := by
      have hfac : δ ^ 4 - ((r2.toNat / 2 ^ 18 * (r2.toNat / 2 ^ 18) : ℕ) : ℝ) / (2 ^ 18 * 2 ^ 54 : ℝ) =
          (δ ^ 2 - ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ)) *
          (δ ^ 2 + ((r2.toNat / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 36 : ℝ)) := by push_cast; ring
      rw [hfac, abs_mul]
      calc _ ≤ (2 / (2 ^ 36 : ℝ)) * (2 / (2 ^ 18 : ℝ)) := mul_le_mul hdiff1 hsum1 (abs_nonneg _) (by positivity)
        _ = 4 / (2 ^ 54 : ℝ) := by ring
    have h2 : |((r2.toNat / 2 ^ 18 * (r2.toNat / 2 ^ 18) : ℕ) : ℝ) / (2 ^ 18 * 2 ^ 54 : ℝ) -
        (r4.toNat : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 ^ 54 : ℝ) := by
      rw [hr4N]
      set P := r2.toNat / 2 ^ 18 * (r2.toNat / 2 ^ 18)
      have hq := Nat.div_add_mod P (2 ^ 18)
      have hm' := Nat.mod_lt P (by positivity : 0 < 2 ^ 18)
      have hqR : (2 ^ 18 : ℝ) * ((P / 2 ^ 18 : ℕ) : ℝ) + ((P % 2 ^ 18 : ℕ) : ℝ) = (P : ℝ) := by exact_mod_cast hq
      have hmR' : ((P % 2 ^ 18 : ℕ) : ℝ) < 2 ^ 18 := by exact_mod_cast hm'
      have heq : (P : ℝ) / (2 ^ 18 * 2 ^ 54 : ℝ) - ((P / 2 ^ 18 : ℕ) : ℝ) / (2 ^ 54 : ℝ) =
          ((P % 2 ^ 18 : ℕ) : ℝ) / (2 ^ 18 * 2 ^ 54 : ℝ) := by rw [← hqR]; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmR']
    have h3 : |δ ^ 4 - (r4.toNat : ℝ) / (2 ^ 54 : ℝ)| ≤ 5 / (2 ^ 54 : ℝ) := by
      have := abs_sub_le (δ ^ 4) (((r2.toNat / 2 ^ 18 * (r2.toNat / 2 ^ 18) : ℕ) : ℝ) / (2 ^ 18 * 2 ^ 54 : ℝ))
        ((r4.toNat : ℝ) / (2 ^ 54 : ℝ))
      linarith only [this, h1, h2]
    have h4 : |(r4.toNat : ℝ) / (24 * 2 ^ 54 : ℝ) - ((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 ^ 54 : ℝ) := by
      have hq := Nat.div_add_mod r4.toNat 24
      have hm' := Nat.mod_lt r4.toNat (by positivity : 0 < 24)
      have hqR : 24 * ((r4.toNat / 24 : ℕ) : ℝ) + ((r4.toNat % 24 : ℕ) : ℝ) = (r4.toNat : ℝ) := by exact_mod_cast hq
      have hmR' : ((r4.toNat % 24 : ℕ) : ℝ) < 24 := by exact_mod_cast hm'
      have heq : (r4.toNat : ℝ) / (24 * 2 ^ 54 : ℝ) - ((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ) =
          ((r4.toNat % 24 : ℕ) : ℝ) / (24 * 2 ^ 54 : ℝ) := by rw [← hqR]; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmR']
    have h3d : |δ ^ 4 / 24 - (r4.toNat : ℝ) / (24 * 2 ^ 54 : ℝ)| ≤ 5 / (24 * 2 ^ 54 : ℝ) := by
      rw [show δ ^ 4 / 24 - (r4.toNat : ℝ) / (24 * 2 ^ 54 : ℝ) = (δ ^ 4 - (r4.toNat : ℝ) / (2 ^ 54 : ℝ)) / 24 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      linarith only [div_le_div_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 24)]
    have htri := abs_sub_le (δ ^ 4 / 24) ((r4.toNat : ℝ) / (24 * 2 ^ 54 : ℝ)) (((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ))
    linarith only [htri, h3d, h4, show (5 : ℝ) / (24 * 2 ^ 54 : ℝ) + 1 / (2 ^ 54 : ℝ) ≤ 13 / (10 * (2 ^ 54 : ℝ)) by norm_num]
  have hr2HalfErr : |δ ^ 2 / 2 - ((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 ^ 54 : ℝ) := by
    have h1 : |δ ^ 2 / 2 - (r2.toNat : ℝ) / (2 * 2 ^ 54 : ℝ)| ≤ 1 / (2 * 2 ^ 54 : ℝ) := by
      rw [show δ ^ 2 / 2 - (r2.toNat : ℝ) / (2 * 2 ^ 54 : ℝ) = (δ ^ 2 - (r2.toNat : ℝ) / (2 ^ 54 : ℝ)) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [div_le_div_of_nonneg_right hr2Err (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : |(r2.toNat : ℝ) / (2 * 2 ^ 54 : ℝ) - ((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 * 2 ^ 54 : ℝ) := by
      have hq := Nat.div_add_mod r2.toNat 2
      have hqR : 2 * ((r2.toNat / 2 : ℕ) : ℝ) + ((r2.toNat % 2 : ℕ) : ℝ) = (r2.toNat : ℝ) := by exact_mod_cast hq
      have hmR' : ((r2.toNat % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : r2.toNat % 2 ≤ 1)
      have heq : (r2.toNat : ℝ) / (2 * 2 ^ 54 : ℝ) - ((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ) =
          ((r2.toNat % 2 : ℕ) : ℝ) / (2 * 2 ^ 54 : ℝ) := by rw [← hqR]; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmR']
    have htri := abs_sub_le (δ ^ 2 / 2) ((r2.toNat : ℝ) / (2 * 2 ^ 54 : ℝ)) (((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ))
    linarith only [htri, h1, h2]
  have hc4Err : |Real.cos δ - (c4.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 24 / (10 * (2 ^ 54 : ℝ)) := by
    have hc4Eq : (c4.toInt : ℝ) / (2 ^ 54 : ℝ) =
        1 - ((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ) + ((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by
      rw [hc4I, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; push_cast; ring
    have h1 := cos4_err δ hδAbs
    have h2 : |(1 - δ ^ 2 / 2 + δ ^ 4 / 24) - (c4.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 23 / (10 * (2 ^ 54 : ℝ)) := by
      rw [hc4Eq, show (1 - δ ^ 2 / 2 + δ ^ 4 / 24) - (1 - ((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ) +
          ((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) =
          -(δ ^ 2 / 2 - ((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) +
          (δ ^ 4 / 24 - ((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) by ring]
      have htri := abs_add_le (-(δ ^ 2 / 2 - ((r2.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ)))
        (δ ^ 4 / 24 - ((r4.toNat / 24 : ℕ) : ℝ) / (2 ^ 54 : ℝ))
      rw [abs_neg] at htri
      linarith only [htri, hr2HalfErr, hr4Err]
    have htri := abs_sub_le (Real.cos δ) (1 - δ ^ 2 / 2 + δ ^ 4 / 24) ((c4.toInt : ℝ) / (2 ^ 54 : ℝ))
    linarith only [htri, h1, h2, show (1 : ℝ) / (2 ^ 60 : ℝ) ≤ 1 / (10 * (2 ^ 54 : ℝ)) by norm_num]
  have hr3DivErr : abs (|δ| ^ 3 / 6 - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) ≤ 12 / (10 * (2 ^ 54 : ℝ)) := by
    have hsh := Nat.div_add_mod r2.toNat 16
    have hm := Nat.mod_lt r2.toNat (by positivity : 0 < 16)
    have hshR : 16 * ((r2.toNat / 16 : ℕ) : ℝ) + ((r2.toNat % 16 : ℕ) : ℝ) = (r2.toNat : ℝ) := by exact_mod_cast hsh
    have hmR : ((r2.toNat % 16 : ℕ) : ℝ) < 16 := by exact_mod_cast hm
    have hA : |δ ^ 2 - ((r2.toNat / 16 : ℕ) : ℝ) / (2 ^ 50 : ℝ)| ≤ 17 / (2 ^ 54 : ℝ) := by
      have hB : |(r2.toNat : ℝ) / (2 ^ 54 : ℝ) - ((r2.toNat / 16 : ℕ) : ℝ) / (2 ^ 50 : ℝ)| ≤ 16 / (2 ^ 54 : ℝ) := by
        have heq : (r2.toNat : ℝ) / (2 ^ 54 : ℝ) - ((r2.toNat / 16 : ℕ) : ℝ) / (2 ^ 50 : ℝ) =
            ((r2.toNat % 16 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by rw [← hshR]; ring
        rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmR]
      have := abs_sub_le (δ ^ 2) ((r2.toNat : ℝ) / (2 ^ 54 : ℝ)) (((r2.toNat / 16 : ℕ) : ℝ) / (2 ^ 50 : ℝ))
      linarith only [this, hr2Err, hB]
    have h1 : abs (|δ| ^ 3 - (((r2.toNat / 16) * r.toNat : ℕ) : ℝ) / (2 ^ 36 * 2 ^ 54 : ℝ)) ≤ 1 / (10 * (2 ^ 54 : ℝ)) := by
      have heq : |δ| ^ 3 - (((r2.toNat / 16) * r.toNat : ℕ) : ℝ) / (2 ^ 36 * 2 ^ 54 : ℝ) =
          (δ ^ 2 - ((r2.toNat / 16 : ℕ) : ℝ) / (2 ^ 50 : ℝ)) * |δ| := by
        rw [show |δ| ^ 3 = δ ^ 2 * |δ| by rw [pow_succ, sq_abs], hδAbsEq]
        push_cast; ring
      rw [heq, abs_mul, abs_abs]
      calc _ ≤ (17 / (2 ^ 54 : ℝ)) * (1 / 512) := mul_le_mul hA hδAbs (abs_nonneg _) (by positivity)
        _ ≤ 1 / (10 * (2 ^ 54 : ℝ)) := by norm_num
    have h2 : |(((r2.toNat / 16) * r.toNat : ℕ) : ℝ) / (2 ^ 36 * 2 ^ 54 : ℝ) - (r3.toNat : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 ^ 54 : ℝ) := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by decide
      rw [h16, hr3N]
      set P := (r2.toNat / 2 ^ 4) * r.toNat
      have hq := Nat.div_add_mod P (2 ^ 36)
      have hm' := Nat.mod_lt P (by positivity : 0 < 2 ^ 36)
      have hqR : (2 ^ 36 : ℝ) * ((P / 2 ^ 36 : ℕ) : ℝ) + ((P % 2 ^ 36 : ℕ) : ℝ) = (P : ℝ) := by exact_mod_cast hq
      have hmR' : ((P % 2 ^ 36 : ℕ) : ℝ) < 2 ^ 36 := by exact_mod_cast hm'
      have heq : (P : ℝ) / (2 ^ 36 * 2 ^ 54 : ℝ) - ((P / 2 ^ 36 : ℕ) : ℝ) / (2 ^ 54 : ℝ) =
          ((P % 2 ^ 36 : ℕ) : ℝ) / (2 ^ 36 * 2 ^ 54 : ℝ) := by rw [← hqR]; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmR']
    have h3 : abs (|δ| ^ 3 - (r3.toNat : ℝ) / (2 ^ 54 : ℝ)) ≤ 11 / (10 * (2 ^ 54 : ℝ)) := by
      have := abs_sub_le (|δ| ^ 3) ((((r2.toNat / 16) * r.toNat : ℕ) : ℝ) / (2 ^ 36 * 2 ^ 54 : ℝ)) ((r3.toNat : ℝ) / (2 ^ 54 : ℝ))
      linarith only [this, h1, h2]
    have h3d : abs (|δ| ^ 3 / 6 - (r3.toNat : ℝ) / (6 * 2 ^ 54 : ℝ)) ≤ 11 / (60 * (2 ^ 54 : ℝ)) := by
      rw [show |δ| ^ 3 / 6 - (r3.toNat : ℝ) / (6 * 2 ^ 54 : ℝ) = (|δ| ^ 3 - (r3.toNat : ℝ) / (2 ^ 54 : ℝ)) / 6 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith only [div_le_div_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 6)]
    have h4 : |(r3.toNat : ℝ) / (6 * 2 ^ 54 : ℝ) - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)| ≤ 1 / (2 ^ 54 : ℝ) := by
      have hq := Nat.div_add_mod r3.toNat 6
      have hm' := Nat.mod_lt r3.toNat (by positivity : 0 < 6)
      have hqR : 6 * ((r3.toNat / 6 : ℕ) : ℝ) + ((r3.toNat % 6 : ℕ) : ℝ) = (r3.toNat : ℝ) := by exact_mod_cast hq
      have hmR' : ((r3.toNat % 6 : ℕ) : ℝ) < 6 := by exact_mod_cast hm'
      have heq : (r3.toNat : ℝ) / (6 * 2 ^ 54 : ℝ) - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ) =
          ((r3.toNat % 6 : ℕ) : ℝ) / (6 * 2 ^ 54 : ℝ) := by rw [← hqR]; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hmR']
    have htri := abs_sub_le (|δ| ^ 3 / 6) ((r3.toNat : ℝ) / (6 * 2 ^ 54 : ℝ)) (((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ))
    linarith only [htri, h3d, h4, show (11 : ℝ) / (60 * (2 ^ 54 : ℝ)) + 1 / (2 ^ 54 : ℝ) ≤ 12 / (10 * (2 ^ 54 : ℝ)) by norm_num]
  have hs5Err : |Real.sin δ - (s5.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 56 / (10 * (2 ^ 54 : ℝ)) := by
    have h1 := sin5_err δ hδAbs
    have hδ5 : |δ ^ 5 / 120| ≤ 43 / (10 * (2 ^ 54 : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120), abs_pow]
      calc |δ| ^ 5 / 120 ≤ (1 / 512 : ℝ) ^ 5 / 120 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hδAbs 5) (by norm_num)
        _ ≤ 43 / (10 * (2 ^ 54 : ℝ)) := by norm_num
    have h2 : |(δ - δ ^ 3 / 6) - (s5.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 12 / (10 * (2 ^ 54 : ℝ)) := by
      have hsubCast : (((r.toNat * 2 ^ 14 - r3.toNat / 6 : ℕ) : ℤ) : ℝ) =
          (r.toNat : ℝ) * 2 ^ 14 - ((r3.toNat / 6 : ℕ) : ℝ) := by
        rw [Int.cast_natCast, Nat.cast_sub hs5SubLe]; push_cast; ring
      by_cases hneg : rem < 0
      · have hremN : rem.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
        have hδNeg : δ = -|δ| := by
          have : δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hremN.le) (by positivity)
          rw [abs_of_nonpos this, neg_neg]
        have hs5Eq : (s5.toInt : ℝ) / (2 ^ 54 : ℝ) = -|δ| + ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by
          rw [hs5I, ite_eq_left hneg, Int.cast_neg, hsubCast, hδAbsEq]; ring
        rw [hs5Eq]
        have hrew : (δ - δ ^ 3 / 6) - (-|δ| + ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) =
            |δ| ^ 3 / 6 - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by
          calc (δ - δ ^ 3 / 6) - (-|δ| + ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ))
              = (-|δ| - (-|δ|) ^ 3 / 6) - (-|δ| + ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) := by rw [← hδNeg]
            _ = |δ| ^ 3 / 6 - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by ring
        rw [hrew]
        exact hr3DivErr
      · have hremP : 0 ≤ rem.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hneg; simp at this; omega
        have hδPos : δ = |δ| := by
          have : 0 ≤ δ := div_nonneg (by exact_mod_cast hremP) (by positivity)
          rw [abs_of_nonneg this]
        have hs5Eq : (s5.toInt : ℝ) / (2 ^ 54 : ℝ) = |δ| - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by
          rw [hs5I, ite_eq_right hneg, hsubCast, hδAbsEq]; ring
        rw [hs5Eq]
        have hrew : (δ - δ ^ 3 / 6) - (|δ| - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) =
            -(|δ| ^ 3 / 6 - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) := by
          calc (δ - δ ^ 3 / 6) - (|δ| - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ))
              = (|δ| - |δ| ^ 3 / 6) - (|δ| - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) := by rw [← hδPos]
            _ = -(|δ| ^ 3 / 6 - ((r3.toNat / 6 : ℕ) : ℝ) / (2 ^ 54 : ℝ)) := by ring
        rw [hrew, abs_neg]
        exact hr3DivErr
    have htri1 := abs_sub_le (Real.sin δ) (δ - δ ^ 3 / 6 + δ ^ 5 / 120) (δ - δ ^ 3 / 6)
    have htri2 := abs_sub_le (Real.sin δ) (δ - δ ^ 3 / 6) ((s5.toInt : ℝ) / (2 ^ 54 : ℝ))
    rw [show (δ - δ ^ 3 / 6 + δ ^ 5 / 120) - (δ - δ ^ 3 / 6) = δ ^ 5 / 120 by ring] at htri1
    linarith [htri1, htri2, h1, hδ5, h2, show (1 : ℝ) / (2 ^ 60 : ℝ) ≤ 1 / (10 * (2 ^ 54 : ℝ)) by norm_num]
  have hcKAbs : |(cK.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 101 / 100 := by
    have := abs_sub_abs_le_abs_sub ((cK.toInt : ℝ) / (2 ^ 54 : ℝ)) (Real.cos θ)
    rw [abs_sub_comm] at this
    linarith [this, hcKErr, Real.abs_cos_le_one θ, show (11 : ℝ) / (10 * (2 ^ 54 : ℝ)) ≤ 1 / 100 by norm_num]
  have hsKAbs : |(sK.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 101 / 100 := by
    have := abs_sub_abs_le_abs_sub ((sK.toInt : ℝ) / (2 ^ 54 : ℝ)) (Real.sin θ)
    rw [abs_sub_comm] at this
    linarith [this, hsKErr, Real.abs_sin_le_one θ, show (11 : ℝ) / (10 * (2 ^ 54 : ℝ)) ≤ 1 / 100 by norm_num]
  have hsinAbs : |Real.sin δ| ≤ 1 / 512 := (Real.abs_sin_le_abs).trans hδAbs
  have hprod1 : |Real.cos θ * Real.cos δ - ((cK.toInt : ℝ) / (2 ^ 54 : ℝ)) * ((c4.toInt : ℝ) / (2 ^ 54 : ℝ))| ≤
      36 / (10 * (2 ^ 54 : ℝ)) := by
    rw [show Real.cos θ * Real.cos δ - ((cK.toInt : ℝ) / (2 ^ 54 : ℝ)) * ((c4.toInt : ℝ) / (2 ^ 54 : ℝ)) =
        (Real.cos θ - (cK.toInt : ℝ) / (2 ^ 54 : ℝ)) * Real.cos δ +
        ((cK.toInt : ℝ) / (2 ^ 54 : ℝ)) * (Real.cos δ - (c4.toInt : ℝ) / (2 ^ 54 : ℝ)) by ring]
    apply (abs_add_le _ _).trans; rw [abs_mul, abs_mul]
    have p1 := mul_le_mul hcKErr (Real.abs_cos_le_one δ) (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hcKAbs hc4Err (abs_nonneg _) (by positivity)
    linarith
  have hprod2 : |Real.sin θ * Real.sin δ - ((sK.toInt : ℝ) / (2 ^ 54 : ℝ)) * ((s5.toInt : ℝ) / (2 ^ 54 : ℝ))| ≤
      57 / (10 * (2 ^ 54 : ℝ)) := by
    rw [show Real.sin θ * Real.sin δ - ((sK.toInt : ℝ) / (2 ^ 54 : ℝ)) * ((s5.toInt : ℝ) / (2 ^ 54 : ℝ)) =
        (Real.sin θ - (sK.toInt : ℝ) / (2 ^ 54 : ℝ)) * Real.sin δ +
        ((sK.toInt : ℝ) / (2 ^ 54 : ℝ)) * (Real.sin δ - (s5.toInt : ℝ) / (2 ^ 54 : ℝ)) by ring]
    apply (abs_add_le _ _).trans; rw [abs_mul, abs_mul]
    have p1 := mul_le_mul hsKErr hsinAbs (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hsKAbs hs5Err (abs_nonneg _) (by positivity)
    linarith
  have hm1 := (mul54_bounds hcKOk hc4Ok).2
  have hm2 := (mul54_bounds hsKOk hs5Ok).1
  have hm1R : ((cK.toInt : ℝ) / (2 ^ 54 : ℝ)) * ((c4.toInt : ℝ) / (2 ^ 54 : ℝ)) ≤
      ((mul54Hi64 cK c4).toInt : ℝ) / (2 ^ 54 : ℝ) := by
    have hcast : (cK.toInt : ℝ) * (c4.toInt : ℝ) ≤ ((mul54Hi64 cK c4).toInt : ℝ) * (2 ^ 54 : ℝ) := by exact_mod_cast hm1
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS54 hS54) hS54]; linarith
  have hm2R : ((mul54Lo64 sK s5).toInt : ℝ) / (2 ^ 54 : ℝ) ≤
      ((sK.toInt : ℝ) / (2 ^ 54 : ℝ)) * ((s5.toInt : ℝ) / (2 ^ 54 : ℝ)) := by
    have hcast : ((mul54Lo64 sK s5).toInt : ℝ) * (2 ^ 54 : ℝ) ≤ (sK.toInt : ℝ) * (s5.toInt : ℝ) := by exact_mod_cast hm2
    rw [div_mul_div_comm, div_le_div_iff₀ hS54 (mul_pos hS54 hS54)]; linarith
  have hm1Bd : -(2 ^ 57 : ℤ) < (mul54Hi64 cK c4).toInt ∧ (mul54Hi64 cK c4).toInt < 2 ^ 57 := by
    obtain ⟨_, _⟩ := ok55_iff.mp hcKOk; obtain ⟨_, _⟩ := ok55_iff.mp hc4Ok
    unfold mul54Hi64
    obtain ⟨hax, haxLt⟩ := absU64_spec hcKOk; obtain ⟨hay, hayLt⟩ := absU64_spec hc4Ok
    set p := mulU54Lo (absU64 cK) (absU64 c4)
    have hp : p.toNat = (cK.toInt.natAbs * c4.toInt.natAbs) / 2 ^ 54 := by
      rw [mulU54Lo_toNat (le_of_lt haxLt) (le_of_lt hayLt), hax, hay]
    have hpLt : p.toNat < 2 ^ 56 := by
      rw [hp]; have : cK.toInt.natAbs * c4.toInt.natAbs < 2 ^ 55 * 2 ^ 55 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega); omega
    have hp1N : (p + 1).toNat = p.toNat + 1 := by
      rw [UInt64.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = p.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
    split_ifs
    · rw [int64_neg_toInt (by rw [int64_toInt_of_toUInt64 (by omega)]; omega), int64_toInt_of_toUInt64 (by omega)]; omega
    · rw [int64_toInt_of_toUInt64 (by rw [hp1N]; omega), hp1N]; omega
  have hm2Bd : -(2 ^ 57 : ℤ) < (mul54Lo64 sK s5).toInt ∧ (mul54Lo64 sK s5).toInt < 2 ^ 57 := by
    obtain ⟨_, _⟩ := ok55_iff.mp hsKOk; obtain ⟨_, _⟩ := ok55_iff.mp hs5Ok
    unfold mul54Lo64
    obtain ⟨hax, haxLt⟩ := absU64_spec hsKOk; obtain ⟨hay, hayLt⟩ := absU64_spec hs5Ok
    set p := mulU54Lo (absU64 sK) (absU64 s5)
    have hp : p.toNat = (sK.toInt.natAbs * s5.toInt.natAbs) / 2 ^ 54 := by
      rw [mulU54Lo_toNat (le_of_lt haxLt) (le_of_lt hayLt), hax, hay]
    have hpLt : p.toNat < 2 ^ 56 := by
      rw [hp]; have : sK.toInt.natAbs * s5.toInt.natAbs < 2 ^ 55 * 2 ^ 55 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega); omega
    have hp1N : (p + 1).toNat = p.toNat + 1 := by
      rw [UInt64.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = p.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
    split_ifs
    · rw [int64_neg_toInt (by rw [int64_toInt_of_toUInt64 (by rw [hp1N]; omega), hp1N]; omega),
          int64_toInt_of_toUInt64 (by rw [hp1N]; omega), hp1N]; omega
    · rw [int64_toInt_of_toUInt64 (by omega)]; omega
  have hcosHiI : (mul54Hi64 cK c4 - mul54Lo64 sK s5 + 12).toInt =
      (mul54Hi64 cK c4).toInt - (mul54Lo64 sK s5).toInt + 12 := by
    have hsub : (mul54Hi64 cK c4 - mul54Lo64 sK s5).toInt = (mul54Hi64 cK c4).toInt - (mul54Lo64 sK s5).toInt :=
      int64_sub_toInt (by omega) (by omega)
    have h12 : (12 : Int64).toInt = 12 := by decide
    rw [int64_add_toInt (by rw [hsub, h12]; omega) (by rw [hsub, h12]; omega), hsub, h12]
  have hloShN : (lo54 >>> 1).toNat = lo54.toNat / 2 := by simpa using uint64_shiftRight_toNat lo54 1 1 rfl (by decide)
  have hloShI : (lo54 >>> 1).toInt64.toInt = (lo54.toNat / 2 : ℕ) := by
    rw [int64_toInt_of_toUInt64 (by rw [hloShN]; omega), hloShN]
  have hcmpZ : (mul54Hi64 cK c4).toInt - (mul54Lo64 sK s5).toInt + 12 ≤ (lo54.toNat / 2 : ℕ) := by
    have h := Int64.le_iff_toInt_le.mp (of_decide_eq_true hok)
    rwa [hcosHiI, hloShI] at h
  rw [Real.cos_add]
  have h1 := (_root_.abs_le.mp hprod1).2
  have h2 := (_root_.abs_le.mp hprod2).1
  have hcmpR : (((mul54Hi64 cK c4).toInt - (mul54Lo64 sK s5).toInt + 12 : ℤ) : ℝ) / (2 ^ 54 : ℝ) ≤
      ((lo54.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ) := by
    have hcmpR' : (((mul54Hi64 cK c4).toInt - (mul54Lo64 sK s5).toInt + 12 : ℤ) : ℝ) ≤
        (((lo54.toNat / 2 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hcmpZ
    rw [Int.cast_natCast] at hcmpR'
    exact div_le_div_of_nonneg_right hcmpR' hS54.le
  have hhalfR : ((lo54.toNat / 2 : ℕ) : ℝ) / (2 ^ 54 : ℝ) ≤ (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) / 2 := by
    have hle2 : 2 * (lo54.toNat / 2) ≤ lo54.toNat := by omega
    have hle2R : 2 * ((lo54.toNat / 2 : ℕ) : ℝ) ≤ (lo54.toNat : ℝ) := by exact_mod_cast hle2
    rw [div_div, div_le_div_iff₀ hS54 (by positivity)]; linarith
  push_cast at hcmpR
  linarith only [h1, h2, hm1R, hm2R, hcmpR, hhalfR, hlo]

theorem ite_true_false_elim {b e : Bool} (h : (if b = true then e else false) = true) :
    b = true ∧ e = true := by
  cases b <;> simp at h ⊢; exact h

theorem acosCheck40U64_step {rem : Int64} {lo54 : UInt64} {cs : Int64 × Int64} {θ s : ℝ}
    (hremLo : -(2 ^ 31 : ℤ) ≤ rem.toInt) (hremHi : rem.toInt ≤ 2 ^ 31)
    (hlo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hloHi : lo54.toNat ≤ 2 * 2 ^ 54)
    (hcs : |Real.cos θ - (cs.1.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)) ∧
           |Real.sin θ - (cs.2.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)))
    (hok :
      (let r := absU64 rem
       let r2 := (r * r) >>> 26
       let r3 := ((r2 >>> 4) * r) >>> 36
       let r4 := ((r2 >>> 18) * (r2 >>> 18)) >>> 18
       let c4 : Int64 := (s54U - (r2 >>> 1) + r4 / 24).toInt64
       let s5Mag : UInt64 := (r <<< 14) - r3 / 6
       let s5 : Int64 := if rem < 0 then -s5Mag.toInt64 else s5Mag.toInt64
       let (cK, sK) := cs
       if ok55 cK && ok55 sK then
         let cosHi : Int64 := mul54Hi64 cK c4 - mul54Lo64 sK s5 + 12
         decide (cosHi ≤ (lo54 >>> 1).toInt64)
       else false) = true) :
    Real.cos (θ + (rem.toInt : ℝ) / (2 ^ 40 : ℝ)) ≤ s / 2 := by
  extract_lets r r2 r3 r4 c4 s5Mag s5 at hok
  have hrDef : absU64 rem = r := rfl
  have hr2Def : (r * r) >>> 26 = r2 := rfl
  have hr3Def : ((r2 >>> 4) * r) >>> 36 = r3 := rfl
  have hr4Def : ((r2 >>> 18) * (r2 >>> 18)) >>> 18 = r4 := rfl
  have hc4Def : (s54U - (r2 >>> 1) + r4 / 24).toInt64 = c4 := rfl
  have hs5MagDef : (r <<< 14) - r3 / 6 = s5Mag := rfl
  have hs5Def : (if rem < 0 then -s5Mag.toInt64 else s5Mag.toInt64) = s5 := rfl
  clear_value r r2 r3 r4 c4 s5Mag s5
  rcases cs with ⟨cK, sK⟩
  dsimp only at hcs hok
  obtain ⟨hcsOk, hle⟩ := ite_true_false_elim hok
  obtain ⟨hcKOk, hsKOk⟩ := Bool.and_eq_true_iff.mp hcsOk
  exact acosCheck40U64_taylor hremLo hremHi hlo hloHi hcs.1 hcs.2 hcKOk hsKOk
    hrDef hr2Def hr3Def hr4Def hc4Def hs5MagDef hs5Def hle

theorem shift32_lt406 (k : ℕ) (hk : k < 406) :
    (k.toUInt64.toInt64 <<< 32).toInt = (k : ℤ) * 2 ^ 32 := by
  have hkU : k.toUInt64.toNat = k := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hshN : (k.toUInt64 <<< 32).toNat = k * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft, hkU]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hbv : (k.toUInt64.toInt64 <<< 32).toBitVec = (k.toUInt64 <<< 32).toBitVec := by
    rw [Int64.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft]
    have h32m : (32 : Int64).toBitVec.smod 64 = (32 : UInt64).toBitVec % 64 := by
      apply BitVec.eq_of_toInt_eq; simp
    rw [h32m]; rfl
  have hEq : (k.toUInt64.toInt64 <<< 32).toInt = (k.toUInt64 <<< 32).toInt64.toInt := by
    change (k.toUInt64.toInt64 <<< 32).toBitVec.toInt = (k.toUInt64 <<< 32).toBitVec.toInt
    rw [hbv]
  rw [hEq, int64_toInt_of_toUInt64 (by rw [hshN]; omega), hshN]
  push_cast; ring

theorem acosCheck40U64_body (tbl : Array (Int64 × Int64))
    (htbl : ∀ {k : ℕ}, k < 406 →
      let p := tbl.getD k (0, 0)
      |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.1.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)) ∧
      |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.2.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)))
    {lo54 u40 : UInt64} {k : ℕ} {rem : Int64} {s : ℝ}
    (hk : k < 406)
    (huLe : u40.toNat ≤ 1759218604441)
    (hremDef : u40.toInt64 - (k.toUInt64.toInt64 <<< 32) = rem)
    (hlo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s)
    (hloHi : lo54.toNat ≤ 2 * 2 ^ 54)
    (hok :
      (if (-lim31I) ≤ rem && rem ≤ lim31I then
         let r := absU64 rem
         let r2 := (r * r) >>> 26
         let r3 := ((r2 >>> 4) * r) >>> 36
         let r4 := ((r2 >>> 18) * (r2 >>> 18)) >>> 18
         let c4 : Int64 := (s54U - (r2 >>> 1) + r4 / 24).toInt64
         let s5Mag : UInt64 := (r <<< 14) - r3 / 6
         let s5 : Int64 := if rem < 0 then -s5Mag.toInt64 else s5Mag.toInt64
         let (cK, sK) := tbl.getD k (0, 0)
         if ok55 cK && ok55 sK then
           let cosHi : Int64 := mul54Hi64 cK c4 - mul54Lo64 sK s5 + 12
           decide (cosHi ≤ (lo54 >>> 1).toInt64)
         else false
       else false) = true) :
    Real.arccos (s / 2) ≤ (u40.toNat : ℝ) / (scale40Z : ℝ) := by
  have hS40 : (0 : ℝ) < (scale40Z : ℝ) := by norm_num [scale40Z]
  obtain ⟨hremB, hok⟩ := ite_true_false_elim hok
  obtain ⟨hrL, hrH⟩ := Bool.and_eq_true_iff.mp hremB
  have hremLo : -(2 ^ 31 : ℤ) ≤ rem.toInt := by
    have := Int64.le_iff_toInt_le.mp (of_decide_eq_true hrL); rwa [neg_lim31I_toInt] at this
  have hremHi : rem.toInt ≤ 2 ^ 31 := by
    have := Int64.le_iff_toInt_le.mp (of_decide_eq_true hrH); rwa [lim31I_toInt] at this
  have huI : u40.toInt64.toInt = (u40.toNat : ℤ) := int64_toInt_of_toUInt64 (by omega)
  have hkShI : (k.toUInt64.toInt64 <<< 32).toInt = (k : ℤ) * 2 ^ 32 := shift32_lt406 k hk
  have hremEq : rem.toInt = (u40.toNat : ℤ) - (k : ℤ) * 2 ^ 32 := by
    rw [← hremDef, int64_sub_toInt (by rw [huI, hkShI]; omega) (by rw [huI, hkShI]; omega), huI, hkShI]
  have hangle : (u40.toNat : ℝ) / (scale40Z : ℝ) =
      ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) + (rem.toInt : ℝ) / (2 ^ 40 : ℝ) := by
    have hS40' : (scale40Z : ℝ) = (2 ^ 40 : ℝ) := by norm_num [scale40Z]
    have hq : ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) = (k : ℝ) / 256 := by push_cast; rfl
    have hrR : (rem.toInt : ℝ) = (u40.toNat : ℝ) - (k : ℝ) * 2 ^ 32 := by
      rw [hremEq, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    have hpow : (2 ^ 40 : ℝ) = 256 * (2 ^ 32 : ℝ) := by norm_num
    have hp : (2 ^ 32 : ℝ) ≠ 0 := by positivity
    rw [hS40', hq, hrR, hpow]
    generalize (2 ^ 32 : ℝ) = P at hp ⊢
    field_simp
    ring
  have htb := htbl hk
  have hcosLe : Real.cos ((u40.toNat : ℝ) / (scale40Z : ℝ)) ≤ s / 2 := by
    rw [hangle]
    exact acosCheck40U64_step hremLo hremHi hlo hloHi htb hok
  have hlo0 : (0 : ℝ) ≤ (u40.toNat : ℝ) / (scale40Z : ℝ) := by positivity
  have hhiPi : (u40.toNat : ℝ) / (scale40Z : ℝ) ≤ Real.pi := by
    have huR : (u40.toNat : ℝ) ≤ 1759218604441 := by
      have h : (u40.toNat : ℝ) ≤ ((1759218604441 : ℕ) : ℝ) := Nat.cast_le.mpr huLe
      simpa using h
    have h85 : (u40.toNat : ℝ) / (scale40Z : ℝ) ≤ 8 / 5 := by
      rw [div_le_iff₀ hS40]; norm_num [scale40Z]; linarith only [huR]
    linarith only [h85, Real.pi_gt_three]
  have hanti := Real.antitone_arccos hcosLe
  rwa [Real.arccos_cos hlo0 hhiPi] at hanti

theorem acosCheck40U64_sound_gen (tbl : Array (Int64 × Int64))
    (htbl : ∀ {k : ℕ}, k < 406 →
      let p := tbl.getD k (0, 0)
      |Real.cos ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.1.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)) ∧
      |Real.sin ((((k : ℤ) : ℚ) / 256 : ℚ) : ℝ) - (p.2.toInt : ℝ) / (2 ^ 54 : ℝ)| ≤ 11 / (10 * (2 ^ 54 : ℝ)))
    {lo54 u40 : UInt64} {s : ℝ}
    (hlo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s)
    (hloHi : lo54.toNat ≤ 2 * 2 ^ 54)
    (hok : acosCheck40U64 tbl lo54 u40 = true) :
    Real.arccos (s / 2) ≤ (u40.toNat : ℝ) / (scale40Z : ℝ) := by
  have hS54 : (0 : ℝ) < (2 ^ 54 : ℝ) := by positivity
  unfold acosCheck40U64 at hok
  by_cases hbig : 2 * s54U ≤ lo54
  · have hloGe : 2 * 2 ^ 54 ≤ lo54.toNat := by
      have := UInt64.le_iff_toNat_le.mp hbig
      have h2s : (2 * s54U).toNat = 2 * 2 ^ 54 := by
        rw [UInt64.toNat_mul, s54U_toNat]; norm_num
      omega
    have hs2 : 1 ≤ s / 2 := by
      have h1 : (2 : ℝ) ≤ (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) := by
        rw [le_div_iff₀ hS54]
        have h : ((2 * 2 ^ 54 : ℕ) : ℝ) ≤ (lo54.toNat : ℝ) := Nat.cast_le.mpr hloGe
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
      linarith
    rw [Real.arccos_of_one_le hs2]
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num [scale40Z])
  · rw [ite_eq_right hbig] at hok
    by_cases huMax : maxU40U < u40
    · rw [ite_eq_left huMax] at hok; cases hok
    · rw [ite_eq_right huMax] at hok
      have huLe : u40.toNat ≤ 1759218604441 := by
        have := mt UInt64.lt_iff_toNat_lt.mpr huMax
        rw [maxU40U_toNat] at this; omega
      extract_lets k rem at hok
      have hkDef : min 405 (((u40 + ((1 : UInt64) <<< 31)) >>> 32).toNat) = k := rfl
      have hremDef : u40.toInt64 - (k.toUInt64.toInt64 <<< 32) = rem := rfl
      clear_value k rem
      have hk : k < 406 := by rw [← hkDef]; exact Nat.lt_succ_of_le (Nat.min_le_left _ _)
      exact acosCheck40U64_body tbl htbl hk huLe hremDef hlo hloHi hok


theorem sqrtCheck_sound {radIn : Int64 × Int64} {radLoU radHiU : UInt64} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hIn : IContains64 radIn (x * (scale48Z : ℝ)))
    (hLoOk : (radLoU == 0 ||
      (radLoU ≤ s48U && 0 < radIn.1 &&
        (if radLoU == s48U then s48I ≤ radIn.1 else mulU48Lo radLoU radLoU + 1 ≤ radIn.1.toUInt64))) = true)
    (hHiOk : (if radIn.2 ≤ 0 then radHiU == 0
      else if s48I ≤ radIn.2 then radHiU == s48U
      else radHiU ≤ s48U + 4 && radIn.2.toUInt64 ≤ mulU48Lo radHiU radHiU) = true) :
    okI55 (radLoU.toInt64, radHiU.toInt64) = true ∧
    IContains64 (radLoU.toInt64, radHiU.toInt64) (Real.sqrt x * (scale48Z : ℝ)) := by
  have hS : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS2 : ((2 ^ 48 : ℕ) : ℝ) = (scale48Z : ℝ) := by norm_num [scale48Z]
  have hLoBd : radLoU.toNat ≤ 2 ^ 48 := by
    rcases Bool.or_eq_true_iff.mp hLoOk with hz | hpos
    · have : radLoU = 0 := beq_iff_eq.mp hz; subst this; decide
    · obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp hpos
      obtain ⟨hle, _⟩ := Bool.and_eq_true_iff.mp h1
      have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hle)
      rwa [s48U_toNat] at this
  have hHiBd : radHiU.toNat ≤ 2 ^ 48 + 4 := by
    by_cases h2 : radIn.2 ≤ 0
    · rw [ite_eq_left h2] at hHiOk
      have : radHiU = 0 := beq_iff_eq.mp hHiOk; subst this; decide
    · rw [ite_eq_right h2] at hHiOk
      by_cases h1 : s48I ≤ radIn.2
      · rw [ite_eq_left h1] at hHiOk
        have : radHiU = s48U := beq_iff_eq.mp hHiOk; subst this; rw [s48U_toNat]; omega
      · rw [ite_eq_right h1] at hHiOk
        have hle := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hHiOk).1)
        have h4 : (s48U + 4).toNat = 2 ^ 48 + 4 := by
          rw [UInt64.toNat_add, s48U_toNat]; norm_num
        omega
  have hLoI : radLoU.toInt64.toInt = (radLoU.toNat : ℤ) := int64_toInt_of_toUInt64 (by omega)
  have hHiI : radHiU.toInt64.toInt = (radHiU.toNat : ℤ) := int64_toInt_of_toUInt64 (by omega)
  refine ⟨okI55_iff.mpr ⟨ok55_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ok55_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_, ?_⟩
  · -- Lower bound: radLoU ≤ sqrt x * 2^48
    rw [hLoI, Int.cast_natCast]
    rcases Bool.or_eq_true_iff.mp hLoOk with hz | hpos
    · have : radLoU = 0 := beq_iff_eq.mp hz; subst this; simp; positivity
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpos
      obtain ⟨_, hpos1⟩ := Bool.and_eq_true_iff.mp h1
      have hr1Pos : 0 < radIn.1.toInt := by
        have := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hpos1); simpa using this
      by_cases heq : radLoU == s48U
      · rw [ite_eq_left heq] at h2
        have hrad1 : (2 ^ 48 : ℤ) ≤ radIn.1.toInt := by
          have := Int64.le_iff_toInt_le.mp (of_decide_eq_true h2); rwa [s48I_toInt] at this
        have h1x : 1 ≤ x := by
          have : (scale48Z : ℝ) ≤ x * (scale48Z : ℝ) := by
            have h' : ((2 ^ 48 : ℤ) : ℝ) ≤ (radIn.1.toInt : ℝ) := by exact_mod_cast hrad1
            have hS2' : ((2 ^ 48 : ℤ) : ℝ) = (scale48Z : ℝ) := by norm_num [scale48Z]
            linarith [hIn.1]
          nlinarith
        have hsq1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1x
        have hru : radLoU = s48U := beq_iff_eq.mp heq
        subst hru; rw [s48U_toNat, hS2]; nlinarith
      · rw [ite_eq_right heq] at h2
        have hmulN : (mulU48Lo radLoU radLoU).toNat = (radLoU.toNat * radLoU.toNat) / 2 ^ 48 :=
          mulU48Lo_toNat (by omega) (by omega)
        have hmulLe : (mulU48Lo radLoU radLoU).toNat ≤ 2 ^ 48 := by
          rw [hmulN]; have : radLoU.toNat * radLoU.toNat ≤ 2 ^ 48 * 2 ^ 48 := Nat.mul_le_mul hLoBd hLoBd; omega
        have haddN : (mulU48Lo radLoU radLoU + 1).toNat = (radLoU.toNat * radLoU.toNat) / 2 ^ 48 + 1 := by
          rw [UInt64.toNat_add, hmulN]
          change ((radLoU.toNat * radLoU.toNat) / 2 ^ 48 + 1) % 2 ^ 64 = _
          exact Nat.mod_eq_of_lt (by omega)
        have hleU := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h2)
        rw [haddN] at hleU
        have hr1U : (radIn.1.toUInt64.toNat : ℤ) = radIn.1.toInt :=
          int64_toUInt64_toNat_of_nonneg hr1Pos.le
        have hsqN : radLoU.toNat * radLoU.toNat ≤ radIn.1.toUInt64.toNat * 2 ^ 48 := by
          have hlt := Nat.lt_div_mul_add (a := radLoU.toNat * radLoU.toNat) (b := 2 ^ 48) (by positivity)
          nlinarith
        have hsqR : ((radLoU.toNat : ℝ) / (scale48Z : ℝ)) ^ 2 ≤ x := by
          have h1 : (radLoU.toNat : ℝ) ^ 2 ≤ (radIn.1.toInt : ℝ) * (scale48Z : ℝ) := by
            rw [← hS2, ← hr1U, Int.cast_natCast]; exact_mod_cast (by simpa [sq] using hsqN)
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
          nlinarith [h1, hIn.1]
        have hsqrt := Real.le_sqrt_of_sq_le hsqR
        exact (div_le_iff₀ hS).mp hsqrt
  · -- Upper bound: sqrt x * 2^48 ≤ radHiU
    rw [hHiI, Int.cast_natCast]
    by_cases h2 : radIn.2 ≤ 0
    · rw [ite_eq_left h2] at hHiOk
      have hru : radHiU = 0 := beq_iff_eq.mp hHiOk; subst hru
      have hr2 : (radIn.2.toInt : ℝ) ≤ 0 := by exact_mod_cast Int64.le_iff_toInt_le.mp h2
      have hxzero : x = 0 := by nlinarith [hIn.2, hr2, hx0, hS]
      subst hxzero; simp
    · rw [ite_eq_right h2] at hHiOk
      have hr2Pos : 0 < radIn.2.toInt := by
        have := mt Int64.le_iff_toInt_le.mpr h2; simp at this; omega
      by_cases h1 : s48I ≤ radIn.2
      · rw [ite_eq_left h1] at hHiOk
        have hru : radHiU = s48U := beq_iff_eq.mp hHiOk; subst hru
        rw [s48U_toNat, hS2]
        have hsq1 : Real.sqrt x ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
        nlinarith
      · rw [ite_eq_right h1] at hHiOk
        obtain ⟨_, hgeU⟩ := Bool.and_eq_true_iff.mp hHiOk
        have hleU := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hgeU)
        have hmulN : (mulU48Lo radHiU radHiU).toNat = (radHiU.toNat * radHiU.toNat) / 2 ^ 48 :=
          mulU48Lo_toNat (by omega) (by omega)
        rw [hmulN] at hleU
        have hr2U : (radIn.2.toUInt64.toNat : ℤ) = radIn.2.toInt :=
          int64_toUInt64_toNat_of_nonneg hr2Pos.le
        have hsqN : radIn.2.toUInt64.toNat * 2 ^ 48 ≤ radHiU.toNat * radHiU.toNat := by
          have hle := Nat.div_mul_le_self (radHiU.toNat * radHiU.toNat) (2 ^ 48)
          nlinarith
        have hsqR : x ≤ ((radHiU.toNat : ℝ) / (scale48Z : ℝ)) ^ 2 := by
          have h1 : (radIn.2.toInt : ℝ) * (scale48Z : ℝ) ≤ (radHiU.toNat : ℝ) ^ 2 := by
            rw [← hS2, ← hr2U, Int.cast_natCast]; exact_mod_cast (by simpa [sq] using hsqN)
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
          nlinarith [h1, hIn.2]
        have hsqrt := Real.sqrt_le_iff.mpr ⟨by positivity, hsqR⟩
        exact (le_div_iff₀ hS).mp hsqrt

theorem invCheck_sound {lo54 hi54 invLoU invHiU : UInt64} {s : ℝ}
    (hloPos : 0 < lo54.toNat) (hhiLe : hi54.toNat ≤ 2 * 2 ^ 54)
    (hsLo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hsHi : s ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ))
    (hInvOk : (invLoU < lim54U && invHiU < lim54U &&
      (invLoU == 0 || mulU48Lo invLoU hi54 + 1 ≤ s54U) &&
      s54U ≤ mulU48Lo invHiU lo54) = true) :
    okI55 (invLoU.toInt64, invHiU.toInt64) = true ∧
    IContains64 (invLoU.toInt64, invHiU.toInt64) ((1 / s) * (scale48Z : ℝ)) := by
  have hS : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS2 : ((2 ^ 48 : ℕ) : ℝ) = (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS54 : (0 : ℝ) < (2 ^ 54 : ℝ) := by positivity
  have hsPos : 0 < s := lt_of_lt_of_le (div_pos (by exact_mod_cast hloPos) hS54) hsLo
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hInvOk
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  have hLoLt : invLoU.toNat < 2 ^ 54 := by
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true h1); rwa [lim54U_toNat] at this
  have hHiLt : invHiU.toNat < 2 ^ 54 := by
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true h2); rwa [lim54U_toNat] at this
  have hLoI : invLoU.toInt64.toInt = (invLoU.toNat : ℤ) := int64_toInt_of_toUInt64 (by omega)
  have hHiI : invHiU.toInt64.toInt = (invHiU.toNat : ℤ) := int64_toInt_of_toUInt64 (by omega)
  refine ⟨okI55_iff.mpr ⟨ok55_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ok55_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_, ?_⟩
  · rw [hLoI, Int.cast_natCast]
    rcases Bool.or_eq_true_iff.mp h3 with hz | hmul
    · have : invLoU = 0 := beq_iff_eq.mp hz; subst this; simp; positivity
    · have hmulN : (mulU48Lo invLoU hi54).toNat = (invLoU.toNat * hi54.toNat) / 2 ^ 48 :=
        mulU48Lo_toNat (by omega) (by omega)
      have hmulLt : (mulU48Lo invLoU hi54).toNat < 2 ^ 61 := by
        rw [hmulN]
        have : invLoU.toNat * hi54.toNat < 2 ^ 109 := by nlinarith
        omega
      have haddN : (mulU48Lo invLoU hi54 + 1).toNat = (invLoU.toNat * hi54.toNat) / 2 ^ 48 + 1 := by
        rw [UInt64.toNat_add, hmulN]
        change ((invLoU.toNat * hi54.toNat) / 2 ^ 48 + 1) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have hleU := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hmul)
      rw [haddN, s54U_toNat] at hleU
      have hprodN : invLoU.toNat * hi54.toNat ≤ 2 ^ 54 * 2 ^ 48 := by
        have hlt := Nat.lt_div_mul_add (a := invLoU.toNat * hi54.toNat) (b := 2 ^ 48) (by positivity)
        nlinarith
      have hprodR : (invLoU.toNat : ℝ) * (hi54.toNat : ℝ) ≤ (2 ^ 54 : ℝ) * (scale48Z : ℝ) := by
        rw [← hS2]
        have h : ((invLoU.toNat * hi54.toNat : ℕ) : ℝ) ≤ ((2 ^ 54 * 2 ^ 48 : ℕ) : ℝ) := Nat.cast_le.mpr hprodN
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
      rw [one_div_mul_eq_div, le_div_iff₀ hsPos]
      have hsM : (invLoU.toNat : ℝ) * s ≤ (invLoU.toNat : ℝ) * ((hi54.toNat : ℝ) / (2 ^ 54 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsHi (by positivity)
      have hdiv : (invLoU.toNat : ℝ) * ((hi54.toNat : ℝ) / (2 ^ 54 : ℝ)) ≤ (scale48Z : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hS54]; linarith
      exact hsM.trans hdiv
  · rw [hHiI, Int.cast_natCast]
    have hloLe : lo54.toNat ≤ hi54.toNat := by
      have : (lo54.toNat : ℝ) ≤ (hi54.toNat : ℝ) := (div_le_div_iff_of_pos_right hS54).mp (hsLo.trans hsHi)
      exact_mod_cast this
    have hmulN : (mulU48Lo invHiU lo54).toNat = (invHiU.toNat * lo54.toNat) / 2 ^ 48 :=
      mulU48Lo_toNat (by omega) (by omega)
    have hleU := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h4)
    rw [hmulN, s54U_toNat] at hleU
    have hprodN : 2 ^ 54 * 2 ^ 48 ≤ invHiU.toNat * lo54.toNat := by
      have hle := Nat.div_mul_le_self (invHiU.toNat * lo54.toNat) (2 ^ 48)
      nlinarith
    have hprodR : (2 ^ 54 : ℝ) * (scale48Z : ℝ) ≤ (invHiU.toNat : ℝ) * (lo54.toNat : ℝ) := by
      rw [← hS2]
      have h : ((2 ^ 54 * 2 ^ 48 : ℕ) : ℝ) ≤ ((invHiU.toNat * lo54.toNat : ℕ) : ℝ) := Nat.cast_le.mpr hprodN
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    rw [one_div_mul_eq_div, div_le_iff₀ hsPos]
    have hsM : (invHiU.toNat : ℝ) * ((lo54.toNat : ℝ) / (2 ^ 54 : ℝ)) ≤ (invHiU.toNat : ℝ) * s :=
      mul_le_mul_of_nonneg_left hsLo (by positivity)
    have hdiv : (scale48Z : ℝ) ≤ (invHiU.toNat : ℝ) * ((lo54.toNat : ℝ) / (2 ^ 54 : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hS54]; linarith
    exact hdiv.trans hsM

/-! ### 5. Helper for `sI`, `s2I`, `radIn` from `[lo54, hi54]` -/

theorem sI_from_54 {lo54 hi54 : UInt64} {s : ℝ}
    (hloPos : 0 < lo54.toNat) (hle : lo54.toNat ≤ hi54.toNat) (hhiLe : hi54.toNat ≤ 2 * 2 ^ 54)
    (hsLo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hsHi : s ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ)) :
    let sI : Int64 × Int64 := ((lo54 >>> 6).toInt64, ((hi54 >>> 6) + 1).toInt64)
    let s2I := isq48_64 sI
    let radIn := isub64 (s48I, s48I) (idiv4_64 s2I)
    okI55 sI = true ∧ okI55 s2I = true ∧ 0 ≤ sI.1.toInt ∧
    IContains64 sI (s * (scale48Z : ℝ)) ∧
    IContains64 s2I (s ^ 2 * (scale48Z : ℝ)) ∧
    IContains64 radIn ((1 - s ^ 2 / 4) * (scale48Z : ℝ)) := by
  intro sI s2I radIn
  have hS : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS54 : (0 : ℝ) < (2 ^ 54 : ℝ) := by positivity
  have hloSh : (lo54 >>> 6).toNat = lo54.toNat / 64 := uint64_shiftRight_toNat lo54 6 6 rfl (by decide)
  have hhiSh : (hi54 >>> 6).toNat = hi54.toNat / 64 := uint64_shiftRight_toNat hi54 6 6 rfl (by decide)
  have hhiAdd : ((hi54 >>> 6) + 1).toNat = hi54.toNat / 64 + 1 := by
    rw [UInt64.toNat_add, hhiSh]
    change (hi54.toNat / 64 + 1) % 2 ^ 64 = hi54.toNat / 64 + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hs1I : sI.1.toInt = (lo54.toNat / 64 : ℕ) := by
    dsimp only [sI]; rw [int64_toInt_of_toUInt64 (by rw [hloSh]; omega), hloSh]
  have hs2I : sI.2.toInt = (hi54.toNat / 64 + 1 : ℕ) := by
    dsimp only [sI]; rw [int64_toInt_of_toUInt64 (by rw [hhiAdd]; omega), hhiAdd]
  have hsOk : okI55 sI = true :=
    okI55_iff.mpr ⟨ok55_iff.mpr ⟨by omega, by omega⟩, ok55_iff.mpr ⟨by omega, by omega⟩⟩
  have hsCont : IContains64 sI (s * (scale48Z : ℝ)) := by
    unfold IContains64; rw [hs1I, hs2I]
    have hrel : (scale48Z : ℝ) / (2 ^ 54 : ℝ) = 1 / 64 := by norm_num [scale48Z]
    constructor
    · have h1 : 64 * (lo54.toNat / 64) ≤ lo54.toNat := by omega
      have h1R : 64 * ((lo54.toNat / 64 : ℕ) : ℝ) ≤ (lo54.toNat : ℝ) := by exact_mod_cast h1
      have h2 := mul_le_mul_of_nonneg_right hsLo hS.le
      rw [div_mul_eq_mul_div, mul_div_assoc, hrel] at h2
      rw [Int.cast_natCast]; linarith
    · have h1 : hi54.toNat ≤ 64 * (hi54.toNat / 64 + 1) := by omega
      have h1R : (hi54.toNat : ℝ) ≤ 64 * ((hi54.toNat / 64 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2 := mul_le_mul_of_nonneg_right hsHi hS.le
      rw [div_mul_eq_mul_div, mul_div_assoc, hrel] at h2
      rw [Int.cast_natCast]; linarith
  have hs2Cont : IContains64 s2I (s ^ 2 * (scale48Z : ℝ)) := isq48_64_sound hsOk hsCont
  have hs2Ok : okI55 s2I = true := by
    have hs1Ge : (0 : Int64) ≤ sI.1 := Int64.le_iff_toInt_le.mpr (by change (0 : ℤ) ≤ sI.1.toInt; omega)
    have hs2Eq : s2I = (mul48Lo64 sI.1 sI.1, mul48Hi64 sI.2 sI.2) := by
      dsimp only [s2I, isq48_64]; rw [ite_eq_left hs1Ge]
    rw [hs2Eq, okI55_iff, ok55_iff, ok55_iff]
    obtain ⟨hs1Ok, hs2Ok'⟩ := okI55_iff.mp hsOk
    have hb1 := mul48_bounds hs1Ok hs1Ok
    have hb2 := mul48_bounds hs2Ok' hs2Ok'
    have h1Lo : 0 ≤ (mul48Lo64 sI.1 sI.1).toInt := by
      unfold mul48Lo64
      have hnot : ¬(sI.1 < 0) := by intro h; have := Int64.lt_iff_toInt_lt.mp h; change sI.1.toInt < 0 at this; omega
      simp only [hnot, bne_self_eq_false, Bool.false_eq_true, ite_false]
      obtain ⟨hax, haxLt⟩ := absU64_spec hs1Ok
      set p := mulU48Lo (absU64 sI.1) (absU64 sI.1)
      have hp : p.toNat = (sI.1.toInt.natAbs * sI.1.toInt.natAbs) / 2 ^ 48 := by
        rw [mulU48Lo_toNat haxLt (le_of_lt haxLt), hax]
      have hpLt : p.toNat < 2 ^ 62 := by
        rw [hp]; have : sI.1.toInt.natAbs * sI.1.toInt.natAbs < 2 ^ 55 * 2 ^ 55 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega); omega
      rw [int64_toInt_of_toUInt64 (by omega)]; omega
    have h2Hi : (mul48Hi64 sI.2 sI.2).toInt < 2 ^ 55 := by
      unfold mul48Hi64
      have hnot : ¬(sI.2 < 0) := by intro h; have := Int64.lt_iff_toInt_lt.mp h; change sI.2.toInt < 0 at this; omega
      simp only [hnot, bne_self_eq_false, Bool.false_eq_true, ite_false]
      obtain ⟨hax, haxLt⟩ := absU64_spec hs2Ok'
      set p := mulU48Lo (absU64 sI.2) (absU64 sI.2)
      have hp : p.toNat = (sI.2.toInt.natAbs * sI.2.toInt.natAbs) / 2 ^ 48 := by
        rw [mulU48Lo_toNat haxLt (le_of_lt haxLt), hax]
      have hpLe : p.toNat ≤ 2 ^ 52 := by
        rw [hp]; have : sI.2.toInt.natAbs ≤ 2 ^ 50 := by omega
        have : sI.2.toInt.natAbs * sI.2.toInt.natAbs ≤ 2 ^ 50 * 2 ^ 50 := Nat.mul_le_mul this this
        omega
      have hp1N : (p + 1).toNat = p.toNat + 1 := by
        rw [UInt64.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = p.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
      rw [int64_toInt_of_toUInt64 (by rw [hp1N]; omega), hp1N]; omega
    have hs1sq : sI.1.toInt * sI.1.toInt ≤ (2 ^ 50 : ℤ) * (2 ^ 50 : ℤ) := by
      have : 0 ≤ sI.1.toInt := by omega
      have : sI.1.toInt ≤ 2 ^ 50 := by omega
      nlinarith
    have h1Hi : (mul48Lo64 sI.1 sI.1).toInt < 2 ^ 55 := by nlinarith [hb1.1, hs1sq]
    have h2Lo : 0 ≤ (mul48Hi64 sI.2 sI.2).toInt := by
      have : 0 ≤ sI.2.toInt * sI.2.toInt := mul_self_nonneg _
      nlinarith [hb2.2]
    exact ⟨⟨by linarith [h1Lo], h1Hi⟩, ⟨by linarith [h2Lo], h2Hi⟩⟩
  have hd4Ok : okI55 (idiv4_64 s2I) = true := by
    obtain ⟨ha1, ha2⟩ := okI55_iff.mp hs2Ok
    obtain ⟨_, _⟩ := ok55_iff.mp ha1; obtain ⟨_, _⟩ := ok55_iff.mp ha2
    have h4I : (4 : Int64).toInt = 4 := by decide
    have h3I : (3 : Int64).toInt = 3 := by decide
    rw [okI55_iff, ok55_iff, ok55_iff]
    unfold idiv4_64
    constructor
    · by_cases h1 : s2I.1 < 0
      · rw [ite_eq_left h1]
        have ha1n : s2I.1.toInt < 0 := Int64.lt_iff_toInt_lt.mp h1
        have hsub : (s2I.1 - 3).toInt = s2I.1.toInt - 3 := by rw [int64_sub_toInt (by rw [h3I]; omega) (by rw [h3I]; omega), h3I]
        rw [int64_div_pos_toInt (by rw [hsub]; omega) (by rw [h4I]; omega), hsub, h4I]
        have hb := tdiv_pos_neg (a := s2I.1.toInt - 3) (d := 4) (by omega) (by decide); omega
      · rw [ite_eq_right h1, int64_div_pos_toInt (by omega) (by rw [h4I]; omega), h4I]
        have ha1p : 0 ≤ s2I.1.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h1; simp at this; omega
        have hb := tdiv_pos_nonneg ha1p (by decide : (0 : ℤ) < 4); omega
    · by_cases h2 : s2I.2 < 0
      · rw [ite_eq_left h2, int64_div_pos_toInt (by omega) (by rw [h4I]; omega), h4I]
        have ha2n : s2I.2.toInt < 0 := Int64.lt_iff_toInt_lt.mp h2
        have hb := tdiv_pos_neg ha2n.le (by decide : (0 : ℤ) < 4); omega
      · rw [ite_eq_right h2]
        have ha2p : 0 ≤ s2I.2.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr h2; simp at this; omega
        have hadd : (s2I.2 + 3).toInt = s2I.2.toInt + 3 := by rw [int64_add_toInt (by rw [h3I]; omega) (by rw [h3I]; omega), h3I]
        rw [int64_div_pos_toInt (by rw [hadd]; omega) (by rw [h4I]; omega), hadd, h4I]
        have hb := tdiv_pos_nonneg (a := s2I.2.toInt + 3) (d := 4) (by omega) (by decide); omega
  have h1Ok : okI55 (s48I, s48I) = true :=
    okI55_iff.mpr ⟨ok55_iff.mpr (by rw [s48I_toInt]; omega), ok55_iff.mpr (by rw [s48I_toInt]; omega)⟩
  have h1Cont : IContains64 (s48I, s48I) (scale48Z : ℝ) := by
    unfold IContains64; rw [s48I_toInt]; norm_num [scale48Z]
  have hd4Cont : IContains64 (idiv4_64 s2I) ((s ^ 2 / 4) * (scale48Z : ℝ)) := by
    have h := idiv4_64_sound hs2Ok hs2Cont
    rwa [show s ^ 2 * (scale48Z : ℝ) / 4 = (s ^ 2 / 4) * (scale48Z : ℝ) by ring] at h
  have hradInCont : IContains64 radIn ((1 - s ^ 2 / 4) * (scale48Z : ℝ)) := by
    rw [show (1 - s ^ 2 / 4) * (scale48Z : ℝ) = (scale48Z : ℝ) - (s ^ 2 / 4) * (scale48Z : ℝ) by ring]
    exact isub64_sound h1Ok hd4Ok h1Cont hd4Cont
  exact ⟨hsOk, hs2Ok, by omega, hsCont, hs2Cont, hradInCont⟩

/-! ### 6. `momentBrCheckU64_sound`, `momentLeaf48U64_sound`, `checkMomCertU64_sound` -/


end DiskCovering.N29.Lower.B17.K11.U64ProofBase
