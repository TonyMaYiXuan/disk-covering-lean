module

public import DiskCovering.N29.Lower.B17.K11.U64ProofBase
meta import DiskCovering.N29.Lower.B17.K11.U64ProofBase

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.U64Proof

open DiskCovering.N29.Lower.B17.K11.U64ProofBase
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.NativeKernel.K11FastExt
open DiskCovering.Exact.Interval
open DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification.Eighteen

export DiskCovering.N29.Lower.B17.K11.U64ProofBase (scale48Z scale40Z IContains' TrigTblBound acosCheck40U64_sound_gen)

private theorem momentBrCheckU64_sound
    {linI quadI t2I sI s2I invSI radI yI : Int64 × Int64} {u40 : UInt64} {thresh : Int64}
    {t s y0 : ℝ}
    (hlinO : okI55 linI = true) (hquadO : okI55 quadI = true) (ht2O : okI55 t2I = true)
    (hsO : okI55 sI = true) (hs2O : okI55 s2I = true) (hinvO : okI55 invSI = true)
    (hradO : okI55 radI = true) (hyO : okI55 yI = true)
    (huLe : u40.toNat ≤ 1759218604441) (_hthBd : -(2 ^ 58 : ℤ) ≤ thresh.toInt ∧ thresh.toInt ≤ 2 ^ 58)
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (ht2 : IContains64 t2I (t ^ 2 * (scale48Z : ℝ)))
    (hsI : IContains64 sI (s * (scale48Z : ℝ)))
    (hs2 : IContains64 s2I (s ^ 2 * (scale48Z : ℝ)))
    (hinv : IContains64 invSI ((1 / s) * (scale48Z : ℝ)))
    (hrad : IContains64 radI (Real.sqrt (1 - s ^ 2 / 4) * (scale48Z : ℝ)))
    (hy : IContains64 yI (y0 * (scale48Z : ℝ)))
    (hac : Real.arccos (s / 2) ≤ (u40.toNat : ℝ) / (scale40Z : ℝ))
    (hok : momentBrCheckU64 linI quadI t2I sI s2I invSI radI yI (u40 <<< 8).toInt64 thresh = true) :
    Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y0 ≤
      (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  unfold momentBrCheckU64 at hok
  dsimp only at hok
  obtain ⟨h1O, hok⟩ := guard_false_elim hok
  obtain ⟨h2O, hok⟩ := guard_false_elim hok
  obtain ⟨h3O, hok⟩ := guard_false_elim hok
  obtain ⟨h4O, hok⟩ := guard_false_elim hok
  obtain ⟨h5O, hok⟩ := guard_false_elim hok
  obtain ⟨h6O, hok⟩ := guard_false_elim hok
  obtain ⟨h7O, hok⟩ := guard_false_elim hok
  have h8elim : ∀ {a b c : Bool}, (if !a || !b then false else c) = true → a = true ∧ b = true ∧ c = true := by
    intro a b c h; cases a <;> cases b <;> simp at h ⊢; exact h
  obtain ⟨h8Oa, h8Ob, hok⟩ := h8elim hok
  obtain ⟨h9O, hok⟩ := guard_false_elim hok
  obtain ⟨h10O, hok⟩ := guard_false_elim hok
  set z := (t ^ 2 - s ^ 2 - y0) / (2 * s)
  have hnum1 : IContains64 (isub64 t2I s2I) ((t ^ 2 - s ^ 2) * (scale48Z : ℝ)) := by
    rw [show (t ^ 2 - s ^ 2) * (scale48Z : ℝ) = t ^ 2 * (scale48Z : ℝ) - s ^ 2 * (scale48Z : ℝ) by ring]
    exact isub64_sound ht2O hs2O ht2 hs2
  have hnum : IContains64 (isub64 (isub64 t2I s2I) yI) ((t ^ 2 - s ^ 2 - y0) * (scale48Z : ℝ)) := by
    rw [show (t ^ 2 - s ^ 2 - y0) * (scale48Z : ℝ) = (t ^ 2 - s ^ 2) * (scale48Z : ℝ) - y0 * (scale48Z : ℝ) by ring]
    exact isub64_sound h1O hyO hnum1 hy
  have hprod : IContains64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI) (((t ^ 2 - s ^ 2 - y0) / s) * (scale48Z : ℝ)) := by
    rw [show ((t ^ 2 - s ^ 2 - y0) / s) * (scale48Z : ℝ) = (t ^ 2 - s ^ 2 - y0) * (1 / s) * (scale48Z : ℝ) by ring]
    exact imul48_64_sound h2O hinvO hnum hinv
  have hz : IContains64 (idiv2_64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI)) (z * (scale48Z : ℝ)) := by
    have h := idiv2_64_sound h3O hprod
    rwa [show ((t ^ 2 - s ^ 2 - y0) / s) * (scale48Z : ℝ) / 2 = z * (scale48Z : ℝ) by dsimp [z]; ring] at h
  have hz2 := isq48_64_sound h4O hz
  have hyHalf : IContains64 (idiv2_64 yI) ((y0 / 2) * (scale48Z : ℝ)) := by
    have h := idiv2_64_sound hyO hy
    rwa [show y0 * (scale48Z : ℝ) / 2 = (y0 / 2) * (scale48Z : ℝ) by ring] at h
  have hdiff : IContains64 (isub64 (isq48_64 (idiv2_64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI))) (idiv2_64 yI))
      ((z ^ 2 - y0 / 2) * (scale48Z : ℝ)) := by
    rw [show (z ^ 2 - y0 / 2) * (scale48Z : ℝ) = z ^ 2 * (scale48Z : ℝ) - (y0 / 2) * (scale48Z : ℝ) by ring]
    exact isub64_sound h5O (idiv2_64_ok hyO) hz2 hyHalf
  have hsDiff := imul48_64_sound hsO h6O hsI hdiff
  have ht1 := imul48_64_sound h4O hlinO hz hlin
  have ht2' := imul48_64_sound h7O hquadO hsDiff hquad
  have hbr : IContains64 (iadd64 (imul48_64 (idiv2_64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI)) linI)
      (imul48_64 (imul48_64 sI (isub64 (isq48_64 (idiv2_64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI))) (idiv2_64 yI))) quadI))
      (((linearPart : ℝ) * z + (quadraticPart : ℝ) * s * (z ^ 2 - y0 / 2)) * (scale48Z : ℝ)) := by
    rw [show ((linearPart : ℝ) * z + (quadraticPart : ℝ) * s * (z ^ 2 - y0 / 2)) * (scale48Z : ℝ) =
      z * (linearPart : ℝ) * (scale48Z : ℝ) + s * (z ^ 2 - y0 / 2) * (quadraticPart : ℝ) * (scale48Z : ℝ) by ring]
    exact iadd64_sound h8Oa h8Ob ht1 ht2'
  have hm := (imul48_64_sound hradO h9O hrad hbr).2
  set m := (imul48_64 radI (iadd64 (imul48_64 (idiv2_64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI)) linI)
      (imul48_64 (imul48_64 sI (isub64 (isq48_64 (idiv2_64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI))) (idiv2_64 yI))) quadI))).2
  obtain ⟨hmLo, hmHi⟩ := ok55_iff.mp h10O
  have huShN : (u40 <<< 8).toNat = u40.toNat * 256 := by
    rw [UInt64.toNat_shiftLeft]
    have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
    rw [h8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hu48I : (u40 <<< 8).toInt64.toInt = (u40.toNat : ℤ) * 256 := by
    rw [int64_toInt_of_toUInt64 (by rw [huShN]; omega), huShN]; push_cast; ring
  have hsumI : ((u40 <<< 8).toInt64 + m).toInt = (u40.toNat : ℤ) * 256 + m.toInt := by
    rw [int64_add_toInt (by rw [hu48I]; omega) (by rw [hu48I]; omega), hu48I]
  have hleZ : (u40.toNat : ℤ) * 256 + m.toInt ≤ thresh.toInt := by
    have h := Int64.le_iff_toInt_le.mp (of_decide_eq_true hok)
    rwa [hsumI] at h
  have hprodR : Real.sqrt (1 - s ^ 2 / 4) * ((linearPart : ℝ) * z + (quadraticPart : ℝ) * s * (z ^ 2 - y0 / 2)) ≤
      (m.toInt : ℝ) / (scale48Z : ℝ) :=
    (le_div_iff₀ hSR).mpr (by simpa [mul_assoc] using hm)
  have hsumR : (u40.toNat : ℝ) / (scale40Z : ℝ) + (m.toInt : ℝ) / (scale48Z : ℝ) ≤
      (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
    have hSrel : (scale48Z : ℝ) = (scale40Z : ℝ) * 256 := by norm_num [scale48Z, scale40Z]
    have hleR : ((u40.toNat : ℤ) * 256 + m.toInt : ℤ) ≤ (thresh.toInt : ℝ) := by exact_mod_cast hleZ
    rw [show (u40.toNat : ℝ) / (scale40Z : ℝ) + (m.toInt : ℝ) / (scale48Z : ℝ) =
      (((u40.toNat : ℤ) * 256 + m.toInt : ℤ) : ℝ) / (scale48Z : ℝ) by rw [hSrel]; push_cast; ring]
    exact div_le_div_of_nonneg_right hleR hSR.le
  unfold Geometry.Circle.HarmonicCircleMass.capMass
  exact (add_le_add hac hprodR).trans hsumR

private theorem momentLeaf48U64_sound
    {tI t2I linI quadI ecc2I : Int64 × Int64} {thresh : Int64} {lo54 hi54 u40 : UInt64}
    {t s y : ℝ}
    (htO : okI55 tI = true) (ht2O : okI55 t2I = true) (hlinO : okI55 linI = true)
    (hquadO : okI55 quadI = true) (hecc2O : okI55 ecc2I = true)
    (huLe : u40.toNat ≤ 1759218604441) (hthBd : -(2 ^ 58 : ℤ) ≤ thresh.toInt ∧ thresh.toInt ≤ 2 ^ 58)
    (htI : IContains64 tI (t * (scale48Z : ℝ))) (ht2I : IContains64 t2I (t ^ 2 * (scale48Z : ℝ)))
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hecc2 : IContains64 ecc2I ((eccentricity : ℝ) ^ 2 * (scale48Z : ℝ)))
    (hsLo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hsHi : s ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ))
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hac : Real.arccos (s / 2) ≤ (u40.toNat : ℝ) / (scale40Z : ℝ))
    (hok : momentLeaf48U64 tI t2I linI quadI ecc2I thresh lo54 hi54 u40 = true) :
    Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y ≤
      (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
  unfold momentLeaf48U64 at hok
  dsimp only at hok
  obtain ⟨h1', hok⟩ := guard_false_elim hok
  obtain ⟨h1a, hhiU⟩ := Bool.and_eq_true_iff.mp h1'
  obtain ⟨hloU, hleU⟩ := Bool.and_eq_true_iff.mp h1a
  have hloPos : 0 < lo54.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hloU); simpa using this
  have hleN : lo54.toNat ≤ hi54.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hleU)
  have hhiLe : hi54.toNat ≤ 2 * 2 ^ 54 := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hhiU)
    have h2s : (2 * s54U).toNat = 2 * 2 ^ 54 := by
      rw [UInt64.toNat_mul, s54U_toNat]; norm_num
    omega
  have hsPos : 0 < s := lt_of_lt_of_le (div_pos (by exact_mod_cast hloPos) (by positivity)) hsLo
  have hsLe2 : s ≤ 2 := hsHi.trans (by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 54)]
    have : (hi54.toNat : ℝ) ≤ 2 * 2 ^ 54 := by
      have h : (hi54.toNat : ℝ) ≤ ((2 * 2 ^ 54 : ℕ) : ℝ) := Nat.cast_le.mpr hhiLe
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    linarith)
  have hx0 : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith
  have hx1 : 1 - s ^ 2 / 4 ≤ 1 := by nlinarith
  obtain ⟨hsO, hs2O, _, hsCont, hs2Cont, hradInCont⟩ := sI_from_54 hloPos hleN hhiLe hsLo hsHi
  obtain ⟨h2, hok⟩ := guard_false_elim hok
  have h2' := Bool.and_eq_true_iff.mp h2
  obtain ⟨hradO, hradCont⟩ := sqrtCheck_sound hx0 hx1 hradInCont h2'.1 h2'.2
  obtain ⟨h3', hok⟩ := guard_false_elim hok
  obtain ⟨hinvO, hinvCont⟩ := invCheck_sound hloPos hhiLe hsLo hsHi h3'
  obtain ⟨htsO, hok⟩ := guard_false_elim hok
  obtain ⟨hyLowO, hok⟩ := guard_false_elim hok
  have htsCont : IContains64 (isub64 tI ((lo54 >>> 6).toInt64, ((hi54 >>> 6) + 1).toInt64)) ((t - s) * (scale48Z : ℝ)) := by
    rw [show (t - s) * (scale48Z : ℝ) = t * (scale48Z : ℝ) - s * (scale48Z : ℝ) by ring]
    exact isub64_sound htO hsO htI hsCont
  have hyLowCont := isq48_64_sound htsO htsCont
  obtain ⟨hbr1, hbr2⟩ := Bool.and_eq_true_iff.mp hok
  have lowBound := momentBrCheckU64_sound hlinO hquadO ht2O hsO hs2O hinvO hradO hyLowO
    huLe hthBd hlin hquad ht2I hsCont hs2Cont hinvCont hradCont hyLowCont hac hbr1
  have highBound := momentBrCheckU64_sound hlinO hquadO ht2O hsO hs2O hinvO hradO hecc2O
    huLe hthBd hlin hquad ht2I hsCont hs2Cont hinvCont hradCont hecc2 hac hbr2
  exact Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints
    (by
      change 0 ≤ (((((279412533 : ℚ) / 10 ^ 8) + (3 / 2) * ((170031312 : ℚ) / 10 ^ 8)) /
        (((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8)) : ℚ) : ℝ)
      norm_num) hsPos ⟨low, high⟩ lowBound highBound


private theorem checkMomCertU64Aux_sound (tbl : Array (Int64 × Int64)) (htbl : TrigTblBound tbl)
    {tI t2I linI quadI ecc2I : Int64 × Int64} {thresh : Int64}
    {lo54 hi54 : UInt64} {t s y : ℝ}
    (htO : okI55 tI = true) (ht2O : okI55 t2I = true) (hlinO : okI55 linI = true)
    (hquadO : okI55 quadI = true) (hecc2O : okI55 ecc2I = true)
    (hthBd : -(2 ^ 58 : ℤ) ≤ thresh.toInt ∧ thresh.toInt ≤ 2 ^ 58)
    (htI : IContains64 tI (t * (scale48Z : ℝ))) (ht2I : IContains64 t2I (t ^ 2 * (scale48Z : ℝ)))
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hecc2 : IContains64 ecc2I ((eccentricity : ℝ) ^ 2 * (scale48Z : ℝ)))
    (hloPos : 0 < lo54.toNat) (hle : lo54.toNat ≤ hi54.toNat) (hhiLe : hi54.toNat ≤ 2 * 2 ^ 54)
    (hsLo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hsHi : s ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ))
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (cert : K11Fast.BoundCert)
    (hok : checkMomCertU64Aux tbl tI t2I linI quadI ecc2I thresh lo54 hi54 cert = true) :
    Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y ≤
      (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
  induction cert generalizing lo54 hi54 with
  | leaf u40Z =>
    unfold checkMomCertU64Aux at hok
    by_cases hu : (0 ≤ u40Z && u40Z ≤ (maxU40U.toNat : Int)) = true
    · rw [ite_eq_left hu] at hok
      obtain ⟨hu0, hu1⟩ := Bool.and_eq_true_iff.mp hu
      have hu0' : 0 ≤ u40Z := of_decide_eq_true hu0
      have hu1' : u40Z ≤ (maxU40U.toNat : Int) := of_decide_eq_true hu1
      have huN : (UInt64.ofNat u40Z.toNat).toNat = u40Z.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [maxU40U_toNat] at hu1'; omega)]
      have huLe : (UInt64.ofNat u40Z.toNat).toNat ≤ 1759218604441 := by
        rw [huN]; rw [maxU40U_toNat] at hu1'; omega
      obtain ⟨hacB, hleaf⟩ := Bool.and_eq_true_iff.mp hok
      have hac := acosCheck40U64_sound_gen tbl htbl hsLo (by omega) hacB
      exact momentLeaf48U64_sound htO ht2O hlinO hquadO hecc2O huLe hthBd
        htI ht2I hlin hquad hecc2 hsLo hsHi low high hac hleaf
    · rw [ite_eq_right hu] at hok; cases hok
  | split l r ihl ihr =>
    unfold checkMomCertU64Aux at hok
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hok
    set mid := (lo54 + hi54) >>> 1
    set lHi := if mid < hi54 then mid + 1 else hi54
    have hsumN : (lo54 + hi54).toNat = lo54.toNat + hi54.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hmidN : mid.toNat = (lo54.toNat + hi54.toNat) / 2 := by
      dsimp only [mid]; simpa [hsumN] using uint64_shiftRight_toNat (lo54 + hi54) 1 1 rfl (by decide)
    have hlHiN : lHi.toNat = if mid.toNat < hi54.toNat then mid.toNat + 1 else hi54.toNat := by
      dsimp [lHi]
      by_cases hlt : mid < hi54
      · rw [ite_eq_left hlt, ite_eq_left (UInt64.lt_iff_toNat_lt.mp hlt), UInt64.toNat_add]
        change (mid.toNat + 1) % 2 ^ 64 = mid.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
      · rw [ite_eq_right hlt, ite_eq_right (mt UInt64.lt_iff_toNat_lt.mpr hlt)]
    rcases le_total s ((mid.toNat : ℝ) / (2 ^ 54 : ℝ)) with hsL | hsR
    · have hlHiGe : mid.toNat ≤ lHi.toNat := by rw [hlHiN]; split_ifs <;> omega
      have hsL' : s ≤ (lHi.toNat : ℝ) / (2 ^ 54 : ℝ) :=
        hsL.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlHiGe) (by positivity))
      exact ihl hloPos (by omega) (by rw [hlHiN]; split_ifs <;> omega) hsLo hsL' hl
    · exact ihr (by omega) (by omega) hhiLe hsR hsHi hr


private theorem int64_ofInt_ok {p : ℤ × ℤ}
    (hp : ((-lim55I.toInt) < p.1 && p.1 < lim55I.toInt && (-lim55I.toInt) < p.2 && p.2 < lim55I.toInt) = true) :
    okI55 (Int64.ofInt p.1, Int64.ofInt p.2) = true ∧
    (Int64.ofInt p.1).toInt = p.1 ∧ (Int64.ofInt p.2).toInt = p.2 := by
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  have hp1L : -(2 ^ 55 : ℤ) < p.1 := by have := of_decide_eq_true h1; rwa [lim55I_toInt] at this
  have hp1H : p.1 < 2 ^ 55 := by have := of_decide_eq_true h2; rwa [lim55I_toInt] at this
  have hp2L : -(2 ^ 55 : ℤ) < p.2 := by have := of_decide_eq_true h3; rwa [lim55I_toInt] at this
  have hp2H : p.2 < 2 ^ 55 := by have := of_decide_eq_true h4; rwa [lim55I_toInt] at this
  have he1 : (Int64.ofInt p.1).toInt = p.1 := int64_ofInt_toInt (by omega) (by omega)
  have he2 : (Int64.ofInt p.2).toInt = p.2 := int64_ofInt_toInt (by omega) (by omega)
  exact ⟨okI55_iff.mpr ⟨ok55_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
                        ok55_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, he1, he2⟩

private theorem rat_cast_eq_num_div_den (q : ℚ) : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) :=
  Rat.cast_def q

private theorem s54_interval_bounds {S : Exact.Interval.Bounds} {s : ℝ}
    (hs : Contains S s)
    (hloPos : 0 < S.lo.num) (hhi2 : S.hi.num ≤ 2 * (S.hi.den : ℤ))
    (hlo54 : 0 < (S.lo.num.toNat * TrigFast.S54N) / S.lo.den)
    (hle54 : (S.lo.num.toNat * TrigFast.S54N) / S.lo.den ≤
      min (2 * TrigFast.S54N) ((S.hi.num.toNat * TrigFast.S54N + S.hi.den - 1) / S.hi.den)) :
    let lo54 := UInt64.ofNat ((S.lo.num.toNat * TrigFast.S54N) / S.lo.den)
    let hi54 := UInt64.ofNat (min (2 * TrigFast.S54N) ((S.hi.num.toNat * TrigFast.S54N + S.hi.den - 1) / S.hi.den))
    0 < lo54.toNat ∧ lo54.toNat ≤ hi54.toNat ∧ hi54.toNat ≤ 2 * 2 ^ 54 ∧
    (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s ∧ s ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ) := by
  intro lo54 hi54
  have hS54N : TrigFast.S54N = 2 ^ 54 := by unfold TrigFast.S54N; norm_num
  have hhiLe : min (2 * TrigFast.S54N) ((S.hi.num.toNat * TrigFast.S54N + S.hi.den - 1) / S.hi.den) ≤ 2 * 2 ^ 54 := by
    rw [← hS54N]; exact Nat.min_le_left _ _
  have hloN : lo54.toNat = (S.lo.num.toNat * 2 ^ 54) / S.lo.den := by
    dsimp only [lo54]; rw [hS54N, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hS54N] at hle54 hhiLe; omega)]
  have hhiN : hi54.toNat = min (2 * 2 ^ 54) ((S.hi.num.toNat * 2 ^ 54 + S.hi.den - 1) / S.hi.den) := by
    dsimp only [hi54]; rw [hS54N, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hS54N] at hhiLe; omega)]
  have hS54R : (0 : ℝ) < (2 ^ 54 : ℝ) := by positivity
  have hloD : (0 : ℝ) < (S.lo.den : ℝ) := by exact_mod_cast S.lo.den_pos
  have hhiD : (0 : ℝ) < (S.hi.den : ℝ) := by exact_mod_cast S.hi.den_pos
  have hloR : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ (S.lo : ℝ) := by
    rw [hloN, rat_cast_eq_num_div_den S.lo, div_le_div_iff₀ hS54R hloD]
    have hmul : ((S.lo.num.toNat * 2 ^ 54) / S.lo.den) * S.lo.den ≤ S.lo.num.toNat * 2 ^ 54 :=
      Nat.div_mul_le_self _ _
    have hmulR : (((S.lo.num.toNat * 2 ^ 54) / S.lo.den : ℕ) : ℝ) * (S.lo.den : ℝ) ≤
        (S.lo.num.toNat : ℝ) * (2 ^ 54 : ℝ) := by exact_mod_cast hmul
    have htoNat : (S.lo.num.toNat : ℝ) = (S.lo.num : ℝ) := by
      have : (S.lo.num.toNat : ℤ) = S.lo.num := Int.toNat_of_nonneg hloPos.le
      exact_mod_cast this
    rw [htoNat] at hmulR; exact hmulR
  have hhiPos : 0 < S.hi.num := by
    by_contra h
    have hzero : S.hi.num.toNat = 0 := by omega
    have hdiv0 : (S.hi.num.toNat * TrigFast.S54N + S.hi.den - 1) / S.hi.den = 0 := by
      rw [hzero, zero_mul, zero_add]; exact Nat.div_eq_of_lt (by have := S.hi.den_pos; omega)
    rw [hdiv0] at hle54; omega
  have hhiR : (S.hi : ℝ) ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ) := by
    rw [hhiN, rat_cast_eq_num_div_den S.hi, div_le_div_iff₀ hhiD hS54R]
    have htoNat : (S.hi.num.toNat : ℝ) = (S.hi.num : ℝ) := by
      have : (S.hi.num.toNat : ℤ) = S.hi.num := Int.toNat_of_nonneg hhiPos.le
      exact_mod_cast this
    have hminR : ((min (2 * 2 ^ 54) ((S.hi.num.toNat * 2 ^ 54 + S.hi.den - 1) / S.hi.den) : ℕ) : ℝ) =
        min ((2 * 2 ^ 54 : ℕ) : ℝ) (((S.hi.num.toNat * 2 ^ 54 + S.hi.den - 1) / S.hi.den : ℕ) : ℝ) :=
      Nat.cast_min _ _
    rw [hminR, min_mul_of_nonneg _ _ hhiD.le]
    apply le_min
    · have h2R : (S.hi.num : ℝ) ≤ 2 * (S.hi.den : ℝ) := by exact_mod_cast hhi2
      push_cast; nlinarith
    · have hdPos := S.hi.den_pos
      have hceil : S.hi.num.toNat * 2 ^ 54 ≤ ((S.hi.num.toNat * 2 ^ 54 + S.hi.den - 1) / S.hi.den) * S.hi.den := by
        have hlt := Nat.lt_div_mul_add (a := S.hi.num.toNat * 2 ^ 54 + S.hi.den - 1) (b := S.hi.den) hdPos
        omega
      have hceilR : (S.hi.num.toNat : ℝ) * (2 ^ 54 : ℝ) ≤
          (((S.hi.num.toNat * 2 ^ 54 + S.hi.den - 1) / S.hi.den : ℕ) : ℝ) * (S.hi.den : ℝ) := by
        exact_mod_cast hceil
      rw [htoNat] at hceilR; linarith
  refine ⟨by rw [hloN, ← hS54N]; exact hlo54,
          by rw [hloN, hhiN, ← hS54N]; exact hle54,
          by rw [hhiN]; exact Nat.min_le_left _ _,
          hloR.trans hs.1, hs.2.trans hhiR⟩

private theorem thresh_fdiv_le {rhs ampMul : ℤ} (hamp : 0 < ampMul) :
    Int.fdiv rhs ampMul * ampMul ≤ rhs := by
  rw [Int.fdiv_eq_ediv_of_nonneg rhs hamp.le]
  exact Int.ediv_mul_le rhs (ne_of_gt hamp)


theorem checkMomCertU64_sound_gen (tbl : Array (Int64 × Int64)) (htbl : TrigTblBound tbl)
    {tI t2I linI quadI ecc2I : ℤ × ℤ} {S : Exact.Interval.Bounds} {cap : ℚ} {t s y : ℝ}
    (htI' : IContains' tI (t * (scale48Z : ℝ)))
    (ht2I' : IContains' t2I (t ^ 2 * (scale48Z : ℝ)))
    (hlin' : IContains' linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad' : IContains' quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hecc' : IContains' ecc2I ((eccentricity : ℝ) ^ 2 * (scale48Z : ℝ)))
    (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (cert : K11Fast.BoundCert)
    (ok : checkMomCertU64 tbl tI t2I linI quadI ecc2I
      (amplitude.num * (cap.den : ℤ)) (cap.num * (amplitude.den : ℤ) * scale48Z)
      S.lo.num S.lo.den S.hi.num S.hi.den cert = true) :
    markPay t s y ≤ (cap : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have ampR : (0 : ℝ) < (amplitude : ℝ) := by
    change 0 < ((((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8) : ℚ) : ℝ)
    norm_num
  have haDenR : (0 : ℝ) < (amplitude.den : ℝ) := by exact_mod_cast amplitude.den_pos
  have hcDenR : (0 : ℝ) < (cap.den : ℝ) := by exact_mod_cast cap.den_pos
  unfold checkMomCertU64 at ok
  dsimp only at ok
  obtain ⟨h1', ok⟩ := guard_false_elim ok
  obtain ⟨h1a, hampB⟩ := Bool.and_eq_true_iff.mp h1'
  obtain ⟨h1b, hhi2B⟩ := Bool.and_eq_true_iff.mp h1a
  obtain ⟨h1c, _⟩ := Bool.and_eq_true_iff.mp h1b
  obtain ⟨hloPosB, _⟩ := Bool.and_eq_true_iff.mp h1c
  have hloPos : 0 < S.lo.num := of_decide_eq_true hloPosB
  have hhi2 : S.hi.num ≤ 2 * (S.hi.den : ℤ) := of_decide_eq_true hhi2B
  have hamp : 0 < amplitude.num * (cap.den : ℤ) := of_decide_eq_true hampB
  obtain ⟨h2', ok⟩ := guard_false_elim ok
  obtain ⟨h2a, hthH⟩ := Bool.and_eq_true_iff.mp h2'
  obtain ⟨h2b, hthL⟩ := Bool.and_eq_true_iff.mp h2a
  obtain ⟨h2c, heccF⟩ := Bool.and_eq_true_iff.mp h2b
  obtain ⟨h2d, hquadF⟩ := Bool.and_eq_true_iff.mp h2c
  obtain ⟨h2e, hlinF⟩ := Bool.and_eq_true_iff.mp h2d
  obtain ⟨htF, ht2F⟩ := Bool.and_eq_true_iff.mp h2e
  obtain ⟨htO, htE1, htE2⟩ := int64_ofInt_ok htF
  obtain ⟨ht2O, ht2E1, ht2E2⟩ := int64_ofInt_ok ht2F
  obtain ⟨hlinO, hlinE1, hlinE2⟩ := int64_ofInt_ok hlinF
  obtain ⟨hquadO, hquadE1, hquadE2⟩ := int64_ofInt_ok hquadF
  obtain ⟨heccO, heccE1, heccE2⟩ := int64_ofInt_ok heccF
  set threshZ := Int.fdiv (cap.num * (amplitude.den : ℤ) * scale48Z) (amplitude.num * (cap.den : ℤ))
  have hlim58 : lim58Z = 2 ^ 58 := by unfold lim58Z; norm_num
  have hthLo : -(2 ^ 58 : ℤ) ≤ threshZ := by have := of_decide_eq_true hthL; rwa [hlim58] at this
  have hthHi : threshZ ≤ 2 ^ 58 := by have := of_decide_eq_true hthH; rwa [hlim58] at this
  have hthEq : (Int64.ofInt threshZ).toInt = threshZ := int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨h3', ok⟩ := guard_false_elim ok
  obtain ⟨h3a, _⟩ := Bool.and_eq_true_iff.mp h3'
  obtain ⟨hlo54B, hle54B⟩ := Bool.and_eq_true_iff.mp h3a
  obtain ⟨hlo54Pos, hle54, hhi54Le, hsLo, hsHi⟩ :=
    s54_interval_bounds hs hloPos hhi2 (of_decide_eq_true hlo54B) (of_decide_eq_true hle54B)
  have hcapMass := checkMomCertU64Aux_sound tbl htbl htO ht2O hlinO hquadO heccO
    (by rw [hthEq]; exact ⟨hthLo, hthHi⟩)
    (by unfold IContains64; rw [htE1, htE2]; exact htI')
    (by unfold IContains64; rw [ht2E1, ht2E2]; exact ht2I')
    (by unfold IContains64; rw [hlinE1, hlinE2]; exact hlin')
    (by unfold IContains64; rw [hquadE1, hquadE2]; exact hquad')
    (by unfold IContains64; rw [heccE1, heccE2]; exact hecc')
    hlo54Pos hle54 hhi54Le hsLo hsHi low high cert ok
  rw [hthEq] at hcapMass
  have hfdiv := thresh_fdiv_le (rhs := cap.num * (amplitude.den : ℤ) * scale48Z) hamp
  have hboundR : (threshZ : ℝ) / (scale48Z : ℝ) ≤ (cap : ℝ) / (amplitude : ℝ) := by
    have hcast : (threshZ : ℝ) * ((amplitude.num : ℝ) * (cap.den : ℝ)) ≤
        ((cap.num : ℝ) * (amplitude.den : ℝ)) * (scale48Z : ℝ) := by exact_mod_cast hfdiv
    have hampEq : (amplitude : ℝ) = (amplitude.num : ℝ) / (amplitude.den : ℝ) :=
      rat_cast_eq_num_div_den amplitude
    have hcapEq : (cap : ℝ) = (cap.num : ℝ) / (cap.den : ℝ) :=
      rat_cast_eq_num_div_den cap
    rw [le_div_iff₀ ampR, hampEq, hcapEq, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos hSR haDenR) hcDenR]
    linarith
  rw [combine, mul_comm (amplitude : ℝ) _]
  exact (le_div_iff₀ ampR).mp (hcapMass.trans hboundR)


/-! ### 7. `polyCorner48U64_sound`, `corners48U64_sound`, `coverLeaf48U64_sound`, `checkCovCertU64_sound` -/

private theorem polyCorner48U64_sound
    {linI quadI : Int64 × Int64} {kHalf : Bool} {eLo sPt wPt : Int64} {e : ℝ}
    (hlinO : okI55 linI = true) (hquadO : okI55 quadI = true)
    (heO : ok55 eLo = true) (hsO : ok55 sPt = true)
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hq0 : 0 ≤ quadI.1.toInt) (hsPt : 0 ≤ sPt.toInt) (he : (eLo.toInt : ℝ) ≤ e * (scale48Z : ℝ))
    (hok : (polyCorner48U64 linI quadI kHalf eLo sPt wPt).1 = true) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly
      (linearPart : ℝ) (quadraticPart : ℝ) (if kHalf then (1 / 2 : ℝ) else 1) e
      ((sPt.toInt : ℝ) / (scale48Z : ℝ)) ((wPt.toInt : ℝ) / (scale48Z : ℝ)) * (scale48Z : ℝ) ≤
      ((polyCorner48U64 linI quadI kHalf eLo sPt wPt).2.toInt : ℝ) := by
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS2 : ((2 ^ 48 : ℤ) : ℝ) = (scale48Z : ℝ) := by norm_num [scale48Z]
  obtain ⟨hlin1O, hlin2O⟩ := okI55_iff.mp hlinO
  obtain ⟨hquad1O, hquad2O⟩ := okI55_iff.mp hquadO
  have hquadNN : 0 ≤ (quadraticPart : ℝ) := by
    have h0 : (0 : ℝ) ≤ (quadI.1.toInt : ℝ) := by exact_mod_cast hq0
    nlinarith [h0, hquad.1, hSR]
  have hs0 : 0 ≤ (sPt.toInt : ℝ) / (scale48Z : ℝ) := div_nonneg (by exact_mod_cast hsPt) hSR.le
  unfold polyCorner48U64 at hok ⊢
  dsimp only at hok ⊢
  obtain ⟨hwO, hok⟩ := guard_pair_elim hok
  set tLin := if 0 ≤ wPt then mul48Hi64 linI.2 wPt else mul48Hi64 linI.1 wPt
  set w2 := mul48Hi64 wPt wPt
  have hpair2 : ∀ {a b : Bool} {p : Bool × Int64}, (if !a || !b then (false, (0 : Int64)) else p).1 = true → a = true ∧ b = true ∧ p.1 = true := by
    intro a b p h; cases a <;> cases b <;> simp at h ⊢; exact h
  obtain ⟨htLinO, hw2O, hok⟩ := hpair2 hok
  have h2' : ok55 tLin = true ∧ ok55 w2 = true := ⟨htLinO, hw2O⟩
  set w2Hi := if kHalf then (if w2 < 0 then w2 / 2 else (w2 + 1) / 2) else w2
  set f := w2Hi - eLo
  obtain ⟨hfO, hok⟩ := guard_pair_elim hok
  set qs := if 0 ≤ f then mul48Hi64 quadI.2 sPt else mul48Lo64 quadI.1 sPt
  obtain ⟨hqsO, hok⟩ := guard_pair_elim hok
  set tQuad := mul48Hi64 qs f
  obtain ⟨htqO, hok⟩ := guard_pair_elim hok
  have hresO : ok55 (tLin + tQuad) = true := hok
  have hlinBound : (linearPart : ℝ) * (wPt.toInt : ℝ) ≤ (tLin.toInt : ℝ) := by
    dsimp [tLin]
    by_cases hw : (0 : Int64) ≤ wPt
    · rw [ite_eq_left hw]
      have hwP : (0 : ℝ) ≤ (wPt.toInt : ℝ) := by exact_mod_cast Int64.le_iff_toInt_le.mp hw
      have hmul : (linearPart : ℝ) * (scale48Z : ℝ) * (wPt.toInt : ℝ) ≤ (linI.2.toInt : ℝ) * (wPt.toInt : ℝ) :=
        mul_le_mul_of_nonneg_right hlin.2 hwP
      have hub : (linI.2.toInt : ℝ) * (wPt.toInt : ℝ) ≤ ((mul48Hi64 linI.2 wPt).toInt : ℝ) * (scale48Z : ℝ) := by
        rw [← hS2]; exact_mod_cast (mul48_bounds hlin2O hwO).2
      nlinarith
    · rw [ite_eq_right hw]
      have hwN : (wPt.toInt : ℝ) ≤ 0 := by
        have := mt Int64.le_iff_toInt_le.mpr hw; simp at this; exact_mod_cast (by omega : wPt.toInt ≤ 0)
      have hmul : (linearPart : ℝ) * (scale48Z : ℝ) * (wPt.toInt : ℝ) ≤ (linI.1.toInt : ℝ) * (wPt.toInt : ℝ) :=
        mul_le_mul_of_nonpos_right hlin.1 hwN
      have hub : (linI.1.toInt : ℝ) * (wPt.toInt : ℝ) ≤ ((mul48Hi64 linI.1 wPt).toInt : ℝ) * (scale48Z : ℝ) := by
        rw [← hS2]; exact_mod_cast (mul48_bounds hlin1O hwO).2
      nlinarith
  have hw2ub : (wPt.toInt : ℝ) * (wPt.toInt : ℝ) ≤ (w2.toInt : ℝ) * (scale48Z : ℝ) := by
    rw [← hS2]; exact_mod_cast (mul48_bounds hwO hwO).2
  have hw2HiBd : -(2 ^ 55 : ℤ) < w2Hi.toInt ∧ w2Hi.toInt < 2 ^ 55 := by
    obtain ⟨hw2L, hw2H⟩ := ok55_iff.mp h2'.2
    have h2I : (2 : Int64).toInt = 2 := by decide
    dsimp [w2Hi]
    cases kHalf
    · exact ⟨hw2L, hw2H⟩
    · simp only [ite_true]
      by_cases hneg : w2 < 0
      · rw [ite_eq_left hneg, int64_div_pos_toInt (by omega) (by rw [h2I]; omega), h2I]
        have hwn : w2.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
        have hb := tdiv_pos_neg (d := 2) hwn.le (by decide); omega
      · rw [ite_eq_right hneg]
        have hwp : 0 ≤ w2.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hneg; simp at this; omega
        have hadd : (w2 + 1).toInt = w2.toInt + 1 := by rw [int64_add_toInt (by simp; omega) (by simp; omega)]; simp
        rw [int64_div_pos_toInt (by rw [hadd]; omega) (by rw [h2I]; omega), hadd, h2I]
        have hb := tdiv_pos_nonneg (a := w2.toInt + 1) (d := 2) (by omega) (by decide); omega
  have hw2R : (if kHalf then (1 / 2 : ℝ) else 1) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 * (scale48Z : ℝ) ≤
      (w2Hi.toInt : ℝ) := by
    obtain ⟨hw2L, hw2H⟩ := ok55_iff.mp h2'.2
    have h2I : (2 : Int64).toInt = 2 := by decide
    cases kHalf
    · dsimp [w2Hi]
      rw [show (1 : ℝ) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 * (scale48Z : ℝ) =
        ((wPt.toInt : ℝ) * (wPt.toInt : ℝ)) / (scale48Z : ℝ) by field_simp [hSR.ne']]
      exact (div_le_iff₀ hSR).mpr hw2ub
    · change (1 / 2 : ℝ) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 * (scale48Z : ℝ) ≤
          ((if w2 < 0 then w2 / 2 else (w2 + 1) / 2).toInt : ℝ)
      have hdiv2 : (w2.toInt : ℝ) ≤ 2 * ((if w2 < 0 then w2 / 2 else (w2 + 1) / 2).toInt : ℝ) := by
        by_cases hneg : w2 < 0
        · rw [ite_eq_left hneg, int64_div_pos_toInt (by omega) (by rw [h2I]; omega), h2I]
          have hwn : w2.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
          exact_mod_cast (tdiv_pos_neg hwn.le (by decide)).1
        · rw [ite_eq_right hneg]
          have hwp : 0 ≤ w2.toInt := by have := mt Int64.lt_iff_toInt_lt.mpr hneg; simp at this; omega
          have hadd : (w2 + 1).toInt = w2.toInt + 1 := by rw [int64_add_toInt (by simp; omega) (by simp; omega)]; simp
          rw [int64_div_pos_toInt (by rw [hadd]; omega) (by rw [h2I]; omega), hadd, h2I]
          have hb := (tdiv_pos_nonneg (a := w2.toInt + 1) (d := 2) (by omega) (by decide)).2
          exact_mod_cast (by omega : w2.toInt ≤ 2 * ((w2.toInt + 1).tdiv 2))
      rw [show (1 / 2 : ℝ) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 * (scale48Z : ℝ) =
        ((wPt.toInt : ℝ) * (wPt.toInt : ℝ)) / (2 * (scale48Z : ℝ)) by field_simp [hSR.ne']]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hfEq : f.toInt = w2Hi.toInt - eLo.toInt := by
    obtain ⟨_, _⟩ := ok55_iff.mp heO
    dsimp [f]; exact int64_sub_toInt (by omega) (by omega)
  have hfBound : ((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 - e) *
      (scale48Z : ℝ) ≤ (f.toInt : ℝ) := by
    rw [hfEq]; push_cast; nlinarith [hw2R, he]
  have hqsNN : 0 ≤ (quadraticPart : ℝ) * ((sPt.toInt : ℝ) / (scale48Z : ℝ)) := mul_nonneg hquadNN hs0
  have hqBound : (quadraticPart : ℝ) * ((sPt.toInt : ℝ) / (scale48Z : ℝ)) *
      (((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 - e) * (scale48Z : ℝ)) ≤
      (tQuad.toInt : ℝ) := by
    have step1 := mul_le_mul_of_nonneg_left hfBound hqsNN
    have htqUb : (qs.toInt : ℝ) * (f.toInt : ℝ) ≤ (tQuad.toInt : ℝ) * (scale48Z : ℝ) := by
      rw [← hS2]; exact_mod_cast (mul48_bounds hqsO hfO).2
    by_cases hf : (0 : Int64) ≤ f
    · have hfR : (0 : ℝ) ≤ (f.toInt : ℝ) := by exact_mod_cast Int64.le_iff_toInt_le.mp hf
      have hqsEq : qs = mul48Hi64 quadI.2 sPt := by dsimp [qs]; rw [ite_eq_left hf]
      have hqHi : (quadraticPart : ℝ) * ((sPt.toInt : ℝ) / (scale48Z : ℝ)) ≤ (qs.toInt : ℝ) / (scale48Z : ℝ) := by
        rw [hqsEq]
        have hm1 : (quadraticPart : ℝ) * (scale48Z : ℝ) * (sPt.toInt : ℝ) ≤ (quadI.2.toInt : ℝ) * (sPt.toInt : ℝ) :=
          mul_le_mul_of_nonneg_right hquad.2 (by exact_mod_cast hsPt)
        have hm2 : (quadI.2.toInt : ℝ) * (sPt.toInt : ℝ) ≤ ((mul48Hi64 quadI.2 sPt).toInt : ℝ) * (scale48Z : ℝ) := by
          rw [← hS2]; exact_mod_cast (mul48_bounds hquad2O hsO).2
        rw [← mul_div_assoc, div_le_div_iff₀ hSR hSR]; nlinarith
      have step2 := mul_le_mul_of_nonneg_right hqHi hfR
      have step3 : (qs.toInt : ℝ) / (scale48Z : ℝ) * (f.toInt : ℝ) ≤ (tQuad.toInt : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hSR]; exact htqUb
      exact step1.trans (step2.trans step3)
    · have hfR : (f.toInt : ℝ) ≤ 0 := by
        have := mt Int64.le_iff_toInt_le.mpr hf; simp at this; exact_mod_cast (by omega : f.toInt ≤ 0)
      have hqsEq : qs = mul48Lo64 quadI.1 sPt := by dsimp [qs]; rw [ite_eq_right hf]
      have hqLo : (qs.toInt : ℝ) / (scale48Z : ℝ) ≤ (quadraticPart : ℝ) * ((sPt.toInt : ℝ) / (scale48Z : ℝ)) := by
        rw [hqsEq]
        have hm1 : (quadI.1.toInt : ℝ) * (sPt.toInt : ℝ) ≤ (quadraticPart : ℝ) * (scale48Z : ℝ) * (sPt.toInt : ℝ) :=
          mul_le_mul_of_nonneg_right hquad.1 (by exact_mod_cast hsPt)
        have hm2 : ((mul48Lo64 quadI.1 sPt).toInt : ℝ) * (scale48Z : ℝ) ≤ (quadI.1.toInt : ℝ) * (sPt.toInt : ℝ) := by
          rw [← hS2]; exact_mod_cast (mul48_bounds hquad1O hsO).1
        rw [← mul_div_assoc, div_le_div_iff₀ hSR hSR]; nlinarith
      have step2 := mul_le_mul_of_nonpos_right hqLo hfR
      have step3 : (qs.toInt : ℝ) / (scale48Z : ℝ) * (f.toInt : ℝ) ≤ (tQuad.toInt : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hSR]; exact htqUb
      exact step1.trans (step2.trans step3)
  have hresEq : (tLin + tQuad).toInt = tLin.toInt + tQuad.toInt := by
    obtain ⟨_, _⟩ := ok55_iff.mp h2'.1; obtain ⟨_, _⟩ := ok55_iff.mp htqO
    exact int64_add_toInt (by omega) (by omega)
  simp only [hwO, htLinO, hw2O, hfO, hqsO, htqO, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [show (tLin + tQuad).toInt = tLin.toInt + tQuad.toInt from hresEq, Int.cast_add]
  unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly
  have halg : ((linearPart : ℝ) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) +
      (quadraticPart : ℝ) * ((sPt.toInt : ℝ) / (scale48Z : ℝ)) *
        ((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 - e)) * (scale48Z : ℝ) =
      (linearPart : ℝ) * (wPt.toInt : ℝ) +
      (quadraticPart : ℝ) * ((sPt.toInt : ℝ) / (scale48Z : ℝ)) *
        (((if kHalf then (1 / 2 : ℝ) else 1) * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 - e) * (scale48Z : ℝ)) := by
    field_simp [hSR.ne']
  rw [halg]
  exact add_le_add hlinBound hqBound

private theorem corners48U64_sound
    {linI quadI : Int64 × Int64} {kHalf : Bool} {eLo : Int64} {sI wI : Int64 × Int64} {e s w : ℝ}
    (hlinO : okI55 linI = true) (hquadO : okI55 quadI = true)
    (heO : ok55 eLo = true) (hsO : okI55 sI = true)
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hq0 : 0 ≤ quadI.1.toInt) (hs0 : 0 ≤ sI.1.toInt) (he : (eLo.toInt : ℝ) ≤ e * (scale48Z : ℝ))
    (hs : IContains64 sI (s * (scale48Z : ℝ))) (hw : IContains64 wI (w * (scale48Z : ℝ)))
    (hok : (corners48U64 linI quadI kHalf eLo sI wI).1 = true) :
    DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly
      (linearPart : ℝ) (quadraticPart : ℝ) (if kHalf then (1 / 2 : ℝ) else 1) e s w *
      (scale48Z : ℝ) ≤ ((corners48U64 linI quadI kHalf eLo sI wI).2.toInt : ℝ) := by
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  obtain ⟨hs1O, hs2O⟩ := okI55_iff.mp hsO
  have hquadNN : 0 ≤ (quadraticPart : ℝ) := by
    have h0 : (0 : ℝ) ≤ (quadI.1.toInt : ℝ) := by exact_mod_cast hq0
    nlinarith [h0, hquad.1, hSR]
  have hsHi : 0 ≤ sI.2.toInt := hs0.trans (by exact_mod_cast (hs.1.trans hs.2))
  unfold corners48U64 at hok ⊢
  dsimp only at hok ⊢
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  have hmax := int64_max_toInt
  let b : ℝ := linearPart
  let c : ℝ := quadraticPart
  let k : ℝ := if kHalf then (1 / 2 : ℝ) else 1
  have hk0 : 0 ≤ k := by cases kHalf <;> norm_num [k]
  set mVal := max (max (polyCorner48U64 linI quadI kHalf eLo sI.1 wI.1).2 (polyCorner48U64 linI quadI kHalf eLo sI.2 wI.1).2)
    (max (polyCorner48U64 linI quadI kHalf eLo sI.1 wI.2).2 (polyCorner48U64 linI quadI kHalf eLo sI.2 wI.2).2)
  let cap : ℝ := (mVal.toInt : ℝ) / (scale48Z : ℝ)
  have hsR : Contains ⟨(sI.1.toInt : ℚ) / (scale48Z : ℚ), (sI.2.toInt : ℚ) / (scale48Z : ℚ)⟩ s := by
    constructor <;> push_cast
    · exact (div_le_iff₀ hSR).mpr hs.1
    · exact (le_div_iff₀ hSR).mpr hs.2
  have hwR : Contains ⟨(wI.1.toInt : ℚ) / (scale48Z : ℚ), (wI.2.toInt : ℚ) / (scale48Z : ℚ)⟩ w := by
    constructor <;> push_cast
    · exact (div_le_iff₀ hSR).mpr hw.1
    · exact (le_div_iff₀ hSR).mpr hw.2
  have hs0R : 0 ≤ s := by
    have : (0 : ℝ) ≤ (sI.1.toInt : ℝ) := by exact_mod_cast hs0
    nlinarith [this, hs.1, hSR]
  have ends (wPt : Int64) (hwPt : wPt = wI.1 ∨ wPt = wI.2) :
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly b c k e ((sI.1.toInt : ℝ) / (scale48Z : ℝ)) ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ≤ cap ∧
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly b c k e ((sI.2.toInt : ℝ) / (scale48Z : ℝ)) ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ≤ cap := by
    rcases hwPt with rfl | rfl
    · constructor
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48U64_sound hlinO hquadO heO hs1O hlin hquad hq0 hs0 he h1).trans ?_)
        dsimp [mVal]; rw [hmax, hmax, hmax]; exact (le_max_left _ _).trans (le_max_left _ _)
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48U64_sound hlinO hquadO heO hs2O hlin hquad hq0 hsHi he h2).trans ?_)
        dsimp [mVal]; rw [hmax, hmax, hmax]; exact (le_max_right _ _).trans (le_max_left _ _)
    · constructor
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48U64_sound hlinO hquadO heO hs1O hlin hquad hq0 hs0 he h3).trans ?_)
        dsimp [mVal]; rw [hmax, hmax, hmax]; exact (le_max_left _ _).trans (le_max_right _ _)
      · refine (le_div_iff₀ hSR).mpr ((polyCorner48U64_sound hlinO hquadO heO hs2O hlin hquad hq0 hsHi he h4).trans ?_)
        dsimp [mVal]; rw [hmax, hmax, hmax]; exact (le_max_right _ _).trans (le_max_right _ _)
  have fix (wPt : Int64) (hwPt : wPt = wI.1 ∨ wPt = wI.2) :
      DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly b c k e s ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ≤ cap := by
    obtain ⟨l, h⟩ := ends wPt hwPt
    unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly at l h ⊢
    by_cases sign : 0 ≤ k * ((wPt.toInt : ℝ) / (scale48Z : ℝ)) ^ 2 - e
    · have stop := mul_le_mul_of_nonneg_right hsR.2 (mul_nonneg hquadNN sign)
      dsimp at stop; push_cast at stop; nlinarith only [h, stop]
    · have stop := mul_le_mul_of_nonpos_right hsR.1 (mul_nonpos_of_nonneg_of_nonpos hquadNN (le_of_not_ge sign))
      dsimp at stop; push_cast at stop; nlinarith only [l, stop]
  have low := fix wI.1 (Or.inl rfl)
  have high := fix wI.2 (Or.inr rfl)
  unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly at low high ⊢
  have low' : c * s * k * (((wI.1.toInt : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) ^ 2 + b * (((wI.1.toInt : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) -
      c * s * e ≤ cap := by
    push_cast; linarith only [low]
  have high' : c * s * k * (((wI.2.toInt : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) ^ 2 + b * (((wI.2.toInt : ℚ) / (scale48Z : ℚ) : ℚ) : ℝ) -
      c * s * e ≤ cap := by
    push_cast; linarith only [high]
  have hpeak := Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints (a := c * s * k) (b := b) (c := -(c * s * e))
    (bound := cap) (mul_nonneg (mul_nonneg hquadNN hs0R) hk0) hwR
    (by linarith only [low']) (by linarith only [high'])
  exact (le_div_iff₀ hSR).mp (by linarith only [hpeak])

private theorem coverLeaf48U64_core
    {tI t2me linI quadI eccI sI radI invSI : Int64 × Int64} {e1Lo thresh : Int64} {u40 : UInt64}
    {t s y : ℝ}
    (htO : okI55 tI = true) (ht2meO : okI55 t2me = true) (hlinO : okI55 linI = true)
    (hquadO : okI55 quadI = true) (heccO : okI55 eccI = true) (he1O : ok55 e1Lo = true)
    (hsO : okI55 sI = true) (hradO : okI55 radI = true) (hinvO : okI55 invSI = true)
    (hq0 : 0 ≤ quadI.1.toInt) (hs0 : 0 ≤ sI.1.toInt)
    (huLe : u40.toNat ≤ 1759218604441)
    (hsPos : 0 < s)
    (htI : IContains64 tI (t * (scale48Z : ℝ)))
    (ht2meI : IContains64 t2me ((t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ)))
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hecc : IContains64 eccI ((eccentricity : ℝ) * (scale48Z : ℝ)))
    (he1 : (e1Lo.toInt : ℝ) ≤ ((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ))
    (hsCont : IContains64 sI (s * (scale48Z : ℝ)))
    (hradCont : IContains64 radI (Real.sqrt (1 - s ^ 2 / 4) * (scale48Z : ℝ)))
    (hinvCont : IContains64 invSI ((1 / s) * (scale48Z : ℝ)))
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hac : Real.arccos (s / 2) ≤ (u40.toNat : ℝ) / (scale40Z : ℝ))
    (hok :
      (let w0I : Int64 × Int64 := (max (-eccI.2) (tI.1 - sI.2), min eccI.2 (tI.2 - sI.1))
       if !okI55 w0I then false
       else
         let t2meInv := imul48_64 t2me invSI
         if !okI55 t2meInv then false
         else
           let w1I := isub64 (idiv2_64 t2meInv) (idiv2_64 sI)
           if !okI55 w1I then false
           else
             let c0 := corners48U64 linI quadI true 0 sI w0I
             let c1 := corners48U64 linI quadI false e1Lo sI w1I
             if !(c0.1 && c1.1) then false
             else
               let pk48 := max c0.2 c1.2
               if !ok55 pk48 then false
               else
                 let m48 := if 0 ≤ pk48 then mul48Hi64 radI.2 pk48 else mul48Hi64 radI.1 pk48
                 if !ok55 m48 then false
                 else decide ((u40 <<< 8).toInt64 + m48 ≤ thresh)) = true) :
    Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y ≤
      (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by norm_num [scale48Z]
  have hS2 : ((2 ^ 48 : ℤ) : ℝ) = (scale48Z : ℝ) := by norm_num [scale48Z]
  have quad_nn : 0 ≤ (quadraticPart : ℝ) := by
    have h0 : (0 : ℝ) ≤ (quadI.1.toInt : ℝ) := by exact_mod_cast hq0
    nlinarith [h0, hquad.1, hSR]
  have E0 : 0 ≤ (eccentricity : ℝ) := by norm_num [eccentricity, B18.Classification.Eighteen.Chord.q]
  dsimp only at hok
  set w0I : Int64 × Int64 := (max (-eccI.2) (tI.1 - sI.2), min eccI.2 (tI.2 - sI.1))
  obtain ⟨_, hok⟩ := guard_false_elim hok
  obtain ⟨ht2meInvO, hok⟩ := guard_false_elim hok
  obtain ⟨_, hok⟩ := guard_false_elim hok
  obtain ⟨h7, hok⟩ := guard_false_elim hok
  have h7' := Bool.and_eq_true_iff.mp h7
  obtain ⟨hpkO, hok⟩ := guard_false_elim hok
  obtain ⟨hmO, hok⟩ := guard_false_elim hok
  have within : -(eccentricity : ℝ) ≤ t - s ∧ t - s ≤ (eccentricity : ℝ) := by
    constructor
    · by_contra! h
      have bad := mul_self_lt_mul_self E0 (show (eccentricity : ℝ) < -(t - s) by linarith)
      nlinarith only [bad, low, high]
    · by_contra! h
      have bad := mul_self_lt_mul_self E0 h
      nlinarith only [bad, low, high]
  have hw0 : IContains64 w0I ((t - s) * (scale48Z : ℝ)) := by
    have hts := isub64_sound htO hsO htI hsCont
    obtain ⟨_, hecc2O⟩ := okI55_iff.mp heccO
    obtain ⟨_, _⟩ := ok55_iff.mp hecc2O
    have hneg : (-eccI.2).toInt = -eccI.2.toInt := int64_neg_toInt (by omega)
    have hmax := int64_max_toInt
    have hmin := int64_min_toInt
    unfold IContains64; dsimp only [w0I]; rw [hmax, hmin, hneg]
    dsimp only [isub64, IContains64] at hts
    constructor
    · push_cast; exact max_le (by nlinarith [within.1, hecc.2, hSR]) (by linarith [hts.1])
    · exact le_min (by nlinarith [within.2, hecc.2, hSR]) (by linarith [hts.2])
  have hw1 : IContains64 (isub64 (idiv2_64 (imul48_64 t2me invSI)) (idiv2_64 sI))
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s * (scale48Z : ℝ)) := by
    have hm1 : IContains64 (imul48_64 t2me invSI) (((t ^ 2 - (eccentricity : ℝ) ^ 2) / s) * (scale48Z : ℝ)) := by
      rw [show ((t ^ 2 - (eccentricity : ℝ) ^ 2) / s) * (scale48Z : ℝ) =
        (t ^ 2 - (eccentricity : ℝ) ^ 2) * (1 / s) * (scale48Z : ℝ) by ring]
      exact imul48_64_sound ht2meO hinvO ht2meI hinvCont
    have hd1 : IContains64 (idiv2_64 (imul48_64 t2me invSI)) (((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s)) * (scale48Z : ℝ)) := by
      have h := idiv2_64_sound ht2meInvO hm1
      rwa [show ((t ^ 2 - (eccentricity : ℝ) ^ 2) / s) * (scale48Z : ℝ) / 2 =
        ((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s)) * (scale48Z : ℝ) by ring] at h
    have hd2 : IContains64 (idiv2_64 sI) ((s / 2) * (scale48Z : ℝ)) := by
      have h := idiv2_64_sound hsO hsCont
      rwa [show s * (scale48Z : ℝ) / 2 = (s / 2) * (scale48Z : ℝ) by ring] at h
    have hsub := isub64_sound (idiv2_64_ok ht2meInvO) (idiv2_64_ok hsO) hd1 hd2
    have hproj : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s =
        (t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s) - s / 2 := by
      unfold DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection
      field_simp [hsPos.ne']; ring
    rw [hproj, show ((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s) - s / 2) * (scale48Z : ℝ) =
      ((t ^ 2 - (eccentricity : ℝ) ^ 2) / (2 * s)) * (scale48Z : ℝ) - (s / 2) * (scale48Z : ℝ) by ring]
    exact hsub
  have h0O : ok55 (0 : Int64) = true := ok55_iff.mpr (by decide)
  have h0Le : ((0 : Int64).toInt : ℝ) ≤ (0 : ℝ) * (scale48Z : ℝ) := by norm_num
  have H0 := corners48U64_sound (kHalf := true) hlinO hquadO h0O hsO hlin hquad hq0 hs0
    h0Le hsCont hw0 h7'.1
  have H1 := corners48U64_sound (kHalf := false) hlinO hquadO he1O hsO hlin hquad hq0 hs0
    he1 hsCont hw1 h7'.2
  set pk48 := max (corners48U64 linI quadI true 0 sI w0I).2
    (corners48U64 linI quadI false e1Lo sI (isub64 (idiv2_64 (imul48_64 t2me invSI)) (idiv2_64 sI))).2
  have hmax := int64_max_toInt
  have hpk0 : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) (1 / 2 : ℝ) 0 s (t - s) ≤
      (pk48.toInt : ℝ) / (scale48Z : ℝ) := by
    refine (le_div_iff₀ hSR).mpr (le_trans (by simpa only [ite_true] using H0) ?_)
    dsimp only [pk48]; rw [hmax]; exact le_max_left _ _
  have hpk1 : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) 1 ((eccentricity : ℝ) ^ 2 / 2) s
      (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s) ≤ (pk48.toInt : ℝ) / (scale48Z : ℝ) := by
    refine (le_div_iff₀ hSR).mpr (le_trans (by simpa only [Bool.false_eq_true, ite_false] using H1) ?_)
    dsimp only [pk48]; rw [hmax]; exact le_max_right _ _
  set m48 := if 0 ≤ pk48 then mul48Hi64 radI.2 pk48 else mul48Hi64 radI.1 pk48
  obtain ⟨hrad1O, hrad2O⟩ := okI55_iff.mp hradO
  have product {v : ℝ} (hv : v ≤ (pk48.toInt : ℝ) / (scale48Z : ℝ)) :
      Real.sqrt (1 - s ^ 2 / 4) * v ≤ (m48.toInt : ℝ) / (scale48Z : ℝ) := by
    have step := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg (1 - s ^ 2 / 4))
    by_cases sign : (0 : Int64) ≤ pk48
    · have sR : 0 ≤ (pk48.toInt : ℝ) / (scale48Z : ℝ) :=
        div_nonneg (by exact_mod_cast Int64.le_iff_toInt_le.mp sign) hSR.le
      have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hSR).mpr hradCont.2) sR
      have hub : (radI.2.toInt : ℝ) * (pk48.toInt : ℝ) ≤ ((mul48Hi64 radI.2 pk48).toInt : ℝ) * (scale48Z : ℝ) := by
        rw [← hS2]; exact_mod_cast (mul48_bounds hrad2O hpkO).2
      have h3 : ((radI.2.toInt : ℝ) / (scale48Z : ℝ)) * ((pk48.toInt : ℝ) / (scale48Z : ℝ)) ≤ (m48.toInt : ℝ) / (scale48Z : ℝ) := by
        dsimp only [m48]; rw [ite_eq_left sign, div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hub hSR.le
      exact step.trans (h2.trans h3)
    · have sR : (pk48.toInt : ℝ) / (scale48Z : ℝ) ≤ 0 := by
        have := mt Int64.le_iff_toInt_le.mpr sign; simp at this
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : pk48.toInt ≤ 0)) hSR.le
      have h2 := mul_le_mul_of_nonpos_right ((div_le_iff₀ hSR).mpr hradCont.1) sR
      have hub : (radI.1.toInt : ℝ) * (pk48.toInt : ℝ) ≤ ((mul48Hi64 radI.1 pk48).toInt : ℝ) * (scale48Z : ℝ) := by
        rw [← hS2]; exact_mod_cast (mul48_bounds hrad1O hpkO).2
      have h3 : ((radI.1.toInt : ℝ) / (scale48Z : ℝ)) * ((pk48.toInt : ℝ) / (scale48Z : ℝ)) ≤ (m48.toInt : ℝ) / (scale48Z : ℝ) := by
        dsimp only [m48]; rw [ite_eq_right sign, div_mul_div_comm, div_le_div_iff₀ (mul_pos hSR hSR) hSR, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hub hSR.le
      exact step.trans (h2.trans h3)
  let bd : ℝ := (u40.toNat : ℝ) / (scale40Z : ℝ) + (m48.toInt : ℝ) / (scale48Z : ℝ)
  have endpoint {z w k e : ℝ} (eq : (t ^ 2 - s ^ 2 - z) / (2 * s) = w) (alg : w ^ 2 - z / 2 = k * w ^ 2 - e)
      (price : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.poly (linearPart : ℝ) (quadraticPart : ℝ) k e s w ≤ (pk48.toInt : ℝ) / (scale48Z : ℝ)) :
      Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s z ≤ bd := by
    unfold Geometry.Circle.HarmonicCircleMass.capMass; rw [eq, alg]; exact add_le_add hac (product price)
  have E := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (b := (linearPart : ℝ)) (c := (quadraticPart : ℝ))
    quad_nn hsPos ⟨low, high⟩ (bound := bd) (t := t)
  have left := endpoint (w := t - s) (z := (t - s) ^ 2) (k := 1 / 2) (e := 0)
    (by field_simp [hsPos.ne']; ring) (by ring) hpk0
  have right := endpoint (w := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark.projection (eccentricity : ℝ) t s) (z := (eccentricity : ℝ) ^ 2)
    (k := 1) (e := (eccentricity : ℝ) ^ 2 / 2) rfl (by ring) hpk1
  have hbdLe : bd ≤ (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
    obtain ⟨hmLo, hmHi⟩ := ok55_iff.mp hmO
    have huShN : (u40 <<< 8).toNat = u40.toNat * 256 := by
      rw [UInt64.toNat_shiftLeft]
      have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
      rw [h8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hu48I : (u40 <<< 8).toInt64.toInt = (u40.toNat : ℤ) * 256 := by
      rw [int64_toInt_of_toUInt64 (by rw [huShN]; omega), huShN]; push_cast; ring
    have hsumI : ((u40 <<< 8).toInt64 + m48).toInt = (u40.toNat : ℤ) * 256 + m48.toInt := by
      rw [int64_add_toInt (by rw [hu48I]; omega) (by rw [hu48I]; omega), hu48I]
    have hleZ : (u40.toNat : ℤ) * 256 + m48.toInt ≤ thresh.toInt := by
      have h := Int64.le_iff_toInt_le.mp (of_decide_eq_true hok)
      rwa [hsumI] at h
    have hSrel : (scale48Z : ℝ) = (scale40Z : ℝ) * 256 := by norm_num [scale48Z, scale40Z]
    have hleR : (((u40.toNat : ℤ) * 256 + m48.toInt : ℤ) : ℝ) ≤ (thresh.toInt : ℝ) := by exact_mod_cast hleZ
    dsimp only [bd]
    rw [show (u40.toNat : ℝ) / (scale40Z : ℝ) + (m48.toInt : ℝ) / (scale48Z : ℝ) =
      (((u40.toNat : ℤ) * 256 + m48.toInt : ℤ) : ℝ) / (scale48Z : ℝ) by rw [hSrel]; push_cast; ring]
    exact div_le_div_of_nonneg_right hleR hSR.le
  exact (E left right).trans hbdLe

private theorem coverLeaf48U64_sound
    {tI t2me linI quadI eccI : Int64 × Int64} {e1Lo thresh : Int64} {lo54 hi54 u40 : UInt64}
    {t s y : ℝ}
    (htO : okI55 tI = true) (ht2meO : okI55 t2me = true) (hlinO : okI55 linI = true)
    (hquadO : okI55 quadI = true) (heccO : okI55 eccI = true) (he1O : ok55 e1Lo = true)
    (hq0 : 0 ≤ quadI.1.toInt)
    (huLe : u40.toNat ≤ 1759218604441) (_hthBd : -(2 ^ 58 : ℤ) ≤ thresh.toInt ∧ thresh.toInt ≤ 2 ^ 58)
    (htI : IContains64 tI (t * (scale48Z : ℝ)))
    (ht2meI : IContains64 t2me ((t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ)))
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hecc : IContains64 eccI ((eccentricity : ℝ) * (scale48Z : ℝ)))
    (he1 : (e1Lo.toInt : ℝ) ≤ ((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ))
    (hsLo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hsHi : s ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ))
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hac : Real.arccos (s / 2) ≤ (u40.toNat : ℝ) / (scale40Z : ℝ))
    (hok : coverLeaf48U64 tI t2me linI quadI eccI e1Lo thresh lo54 hi54 u40 = true) :
    Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y ≤
      (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
  unfold coverLeaf48U64 at hok
  dsimp only at hok
  obtain ⟨h1', hok⟩ := guard_false_elim hok
  obtain ⟨h1a, hhiU⟩ := Bool.and_eq_true_iff.mp h1'
  obtain ⟨hloU, hleU⟩ := Bool.and_eq_true_iff.mp h1a
  have hloPos : 0 < lo54.toNat := by have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hloU); simpa using this
  have hleN : lo54.toNat ≤ hi54.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hleU)
  have hhiLe : hi54.toNat ≤ 2 * 2 ^ 54 := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hhiU)
    have h2s : (2 * s54U).toNat = 2 * 2 ^ 54 := by
      rw [UInt64.toNat_mul, s54U_toNat]; norm_num
    omega
  have hsPos : 0 < s := lt_of_lt_of_le (div_pos (by exact_mod_cast hloPos) (by positivity)) hsLo
  have hsLe2 : s ≤ 2 := hsHi.trans (by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 54)]
    have : (hi54.toNat : ℝ) ≤ 2 * 2 ^ 54 := by
      have h : (hi54.toNat : ℝ) ≤ ((2 * 2 ^ 54 : ℕ) : ℝ) := Nat.cast_le.mpr hhiLe
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    linarith)
  have hx0 : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith
  have hx1 : 1 - s ^ 2 / 4 ≤ 1 := by nlinarith
  obtain ⟨hsO, _, hs0, hsCont, _, hradInCont⟩ := sI_from_54 hloPos hleN hhiLe hsLo hsHi
  obtain ⟨h2, hok⟩ := guard_false_elim hok
  have h2' := Bool.and_eq_true_iff.mp h2
  obtain ⟨hradO, hradCont⟩ := sqrtCheck_sound hx0 hx1 hradInCont h2'.1 h2'.2
  obtain ⟨h3, hok⟩ := guard_false_elim hok
  obtain ⟨hinvO, hinvCont⟩ := invCheck_sound hloPos hhiLe hsLo hsHi h3
  exact coverLeaf48U64_core htO ht2meO hlinO hquadO heccO he1O hsO hradO hinvO
    hq0 hs0 huLe hsPos htI ht2meI hlin hquad hecc he1 hsCont hradCont hinvCont
    low high hac hok


private theorem checkCovCertU64Aux_sound (tbl : Array (Int64 × Int64)) (htbl : TrigTblBound tbl)
    {tI t2me linI quadI eccI : Int64 × Int64} {e1Lo thresh : Int64}
    {lo54 hi54 : UInt64} {t s y : ℝ}
    (htO : okI55 tI = true) (ht2meO : okI55 t2me = true) (hlinO : okI55 linI = true)
    (hquadO : okI55 quadI = true) (heccO : okI55 eccI = true) (he1O : ok55 e1Lo = true)
    (hq0 : 0 ≤ quadI.1.toInt)
    (hthBd : -(2 ^ 58 : ℤ) ≤ thresh.toInt ∧ thresh.toInt ≤ 2 ^ 58)
    (htI : IContains64 tI (t * (scale48Z : ℝ)))
    (ht2meI : IContains64 t2me ((t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ)))
    (hlin : IContains64 linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad : IContains64 quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hecc : IContains64 eccI ((eccentricity : ℝ) * (scale48Z : ℝ)))
    (he1 : (e1Lo.toInt : ℝ) ≤ ((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ))
    (hloPos : 0 < lo54.toNat) (hle : lo54.toNat ≤ hi54.toNat) (hhiLe : hi54.toNat ≤ 2 * 2 ^ 54)
    (hsLo : (lo54.toNat : ℝ) / (2 ^ 54 : ℝ) ≤ s) (hsHi : s ≤ (hi54.toNat : ℝ) / (2 ^ 54 : ℝ))
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (cert : K11Fast.BoundCert)
    (hok : checkCovCertU64Aux tbl tI t2me linI quadI eccI e1Lo thresh lo54 hi54 cert = true) :
    Geometry.Circle.HarmonicCircleMass.capMass linearPart quadraticPart t s y ≤
      (thresh.toInt : ℝ) / (scale48Z : ℝ) := by
  induction cert generalizing lo54 hi54 with
  | leaf u40Z =>
    unfold checkCovCertU64Aux at hok
    by_cases hu : (0 ≤ u40Z && u40Z ≤ (maxU40U.toNat : Int)) = true
    · rw [ite_eq_left hu] at hok
      obtain ⟨hu0, hu1⟩ := Bool.and_eq_true_iff.mp hu
      have hu0' : 0 ≤ u40Z := of_decide_eq_true hu0
      have hu1' : u40Z ≤ (maxU40U.toNat : Int) := of_decide_eq_true hu1
      have huN : (UInt64.ofNat u40Z.toNat).toNat = u40Z.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [maxU40U_toNat] at hu1'; omega)]
      have huLe : (UInt64.ofNat u40Z.toNat).toNat ≤ 1759218604441 := by
        rw [huN]; rw [maxU40U_toNat] at hu1'; omega
      obtain ⟨hacB, hleaf⟩ := Bool.and_eq_true_iff.mp hok
      have hac := acosCheck40U64_sound_gen tbl htbl hsLo (by omega) hacB
      exact coverLeaf48U64_sound htO ht2meO hlinO hquadO heccO he1O hq0 huLe hthBd
        htI ht2meI hlin hquad hecc he1 hsLo hsHi low high hac hleaf
    · rw [ite_eq_right hu] at hok; cases hok
  | split l r ihl ihr =>
    unfold checkCovCertU64Aux at hok
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hok
    set mid := (lo54 + hi54) >>> 1
    set lHi := if mid < hi54 then mid + 1 else hi54
    have hsumN : (lo54 + hi54).toNat = lo54.toNat + hi54.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hmidN : mid.toNat = (lo54.toNat + hi54.toNat) / 2 := by
      dsimp only [mid]; simpa [hsumN] using uint64_shiftRight_toNat (lo54 + hi54) 1 1 rfl (by decide)
    have hlHiN : lHi.toNat = if mid.toNat < hi54.toNat then mid.toNat + 1 else hi54.toNat := by
      dsimp [lHi]
      by_cases hlt : mid < hi54
      · rw [ite_eq_left hlt, ite_eq_left (UInt64.lt_iff_toNat_lt.mp hlt), UInt64.toNat_add]
        change (mid.toNat + 1) % 2 ^ 64 = mid.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
      · rw [ite_eq_right hlt, ite_eq_right (mt UInt64.lt_iff_toNat_lt.mpr hlt)]
    rcases le_total s ((mid.toNat : ℝ) / (2 ^ 54 : ℝ)) with hsL | hsR
    · have hlHiGe : mid.toNat ≤ lHi.toNat := by rw [hlHiN]; split_ifs <;> omega
      have hsL' : s ≤ (lHi.toNat : ℝ) / (2 ^ 54 : ℝ) :=
        hsL.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlHiGe) (by positivity))
      exact ihl hloPos (by omega) (by rw [hlHiN]; split_ifs <;> omega) hsLo hsL' hl
    · exact ihr (by omega) (by omega) hhiLe hsR hsHi hr


theorem checkCovCertU64_sound_gen (tbl : Array (Int64 × Int64)) (htbl : TrigTblBound tbl)
    {tI t2me linI quadI eccI : ℤ × ℤ} {e1Lo : ℤ} {S : Exact.Interval.Bounds} {sc bound : ℚ} {t s y : ℝ}
    (htI' : IContains' tI (t * (scale48Z : ℝ)))
    (ht2me' : IContains' t2me ((t ^ 2 - (eccentricity : ℝ) ^ 2) * (scale48Z : ℝ)))
    (hlin' : IContains' linI ((linearPart : ℝ) * (scale48Z : ℝ)))
    (hquad' : IContains' quadI ((quadraticPart : ℝ) * (scale48Z : ℝ)))
    (hecc' : IContains' eccI ((eccentricity : ℝ) * (scale48Z : ℝ)))
    (he1' : (e1Lo : ℝ) ≤ ((eccentricity : ℝ) ^ 2 / 2) * (scale48Z : ℝ))
    (hs : Contains S s)
    (low : (t - s) ^ 2 ≤ y) (high : y ≤ (eccentricity : ℝ) ^ 2)
    (hShell : shellPay t ≤ (sc : ℝ)) (cert : K11Fast.BoundCert)
    (ok : checkCovCertU64 tbl tI t2me linI quadI eccI e1Lo
      (amplitude.num * ((bound - sc).den : ℤ))
      ((bound - sc).num * (amplitude.den : ℤ) * scale48Z)
      S.lo.num S.lo.den S.hi.num S.hi.den cert = true) :
    shellPay t + markPay t s y ≤ (bound : ℝ) := by
  have hS : (0 : ℤ) < scale48Z := by norm_num [scale48Z]
  have hSR : (0 : ℝ) < (scale48Z : ℝ) := by exact_mod_cast hS
  have ampR : (0 : ℝ) < (amplitude : ℝ) := by
    change 0 < ((((279412533 : ℚ) / 10 ^ 8) + ((170031312 : ℚ) / 10 ^ 8) : ℚ) : ℝ)
    norm_num
  have haDenR : (0 : ℝ) < (amplitude.den : ℝ) := by exact_mod_cast amplitude.den_pos
  have hremDenR : (0 : ℝ) < ((bound - sc).den : ℝ) := by exact_mod_cast (bound - sc).den_pos
  unfold checkCovCertU64 at ok
  dsimp only at ok
  obtain ⟨h1', ok⟩ := guard_false_elim ok
  obtain ⟨h1a, hq0B⟩ := Bool.and_eq_true_iff.mp h1'
  obtain ⟨h1b, hampB⟩ := Bool.and_eq_true_iff.mp h1a
  obtain ⟨h1c, hhi2B⟩ := Bool.and_eq_true_iff.mp h1b
  obtain ⟨h1d, _⟩ := Bool.and_eq_true_iff.mp h1c
  obtain ⟨hloPosB, _⟩ := Bool.and_eq_true_iff.mp h1d
  have hloPos : 0 < S.lo.num := of_decide_eq_true hloPosB
  have hhi2 : S.hi.num ≤ 2 * (S.hi.den : ℤ) := of_decide_eq_true hhi2B
  have hamp : 0 < amplitude.num * ((bound - sc).den : ℤ) := of_decide_eq_true hampB
  have hq0Z : 0 ≤ quadI.1 := of_decide_eq_true hq0B
  obtain ⟨h2', ok⟩ := guard_false_elim ok
  obtain ⟨h2a, hthH⟩ := Bool.and_eq_true_iff.mp h2'
  obtain ⟨h2b, hthL⟩ := Bool.and_eq_true_iff.mp h2a
  obtain ⟨h2c, he1H⟩ := Bool.and_eq_true_iff.mp h2b
  obtain ⟨h2d, he1L⟩ := Bool.and_eq_true_iff.mp h2c
  obtain ⟨h2e, heccF⟩ := Bool.and_eq_true_iff.mp h2d
  obtain ⟨h2f, hquadF⟩ := Bool.and_eq_true_iff.mp h2e
  obtain ⟨h2g, hlinF⟩ := Bool.and_eq_true_iff.mp h2f
  obtain ⟨htF, ht2meF⟩ := Bool.and_eq_true_iff.mp h2g
  obtain ⟨htO, htE1, htE2⟩ := int64_ofInt_ok htF
  obtain ⟨ht2meO, ht2meE1, ht2meE2⟩ := int64_ofInt_ok ht2meF
  obtain ⟨hlinO, hlinE1, hlinE2⟩ := int64_ofInt_ok hlinF
  obtain ⟨hquadO, hquadE1, hquadE2⟩ := int64_ofInt_ok hquadF
  obtain ⟨heccO, heccE1, heccE2⟩ := int64_ofInt_ok heccF
  have he1Lo : -(2 ^ 55 : ℤ) < e1Lo := by
    have := of_decide_eq_true he1L; rwa [lim55I_toInt] at this
  have he1Hi : e1Lo < 2 ^ 55 := by
    have := of_decide_eq_true he1H; rwa [lim55I_toInt] at this
  have he1Eq : (Int64.ofInt e1Lo).toInt = e1Lo := int64_ofInt_toInt (by omega) (by omega)
  have he1O : ok55 (Int64.ofInt e1Lo) = true :=
    ok55_iff.mpr (by rw [he1Eq]; exact ⟨he1Lo, he1Hi⟩)
  set threshZ := Int.fdiv ((bound - sc).num * (amplitude.den : ℤ) * scale48Z) (amplitude.num * ((bound - sc).den : ℤ))
  have hlim58 : lim58Z = 2 ^ 58 := by unfold lim58Z; norm_num
  have hthLo : -(2 ^ 58 : ℤ) ≤ threshZ := by have := of_decide_eq_true hthL; rwa [hlim58] at this
  have hthHi : threshZ ≤ 2 ^ 58 := by have := of_decide_eq_true hthH; rwa [hlim58] at this
  have hthEq : (Int64.ofInt threshZ).toInt = threshZ := int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨h3', ok⟩ := guard_false_elim ok
  obtain ⟨h3a, _⟩ := Bool.and_eq_true_iff.mp h3'
  obtain ⟨hlo54B, hle54B⟩ := Bool.and_eq_true_iff.mp h3a
  obtain ⟨hlo54Pos, hle54, hhi54Le, hsLo, hsHi⟩ :=
    s54_interval_bounds hs hloPos hhi2 (of_decide_eq_true hlo54B) (of_decide_eq_true hle54B)
  have hcapMass := checkCovCertU64Aux_sound tbl htbl htO ht2meO hlinO hquadO heccO he1O
    (by rw [hquadE1]; exact hq0Z)
    (by rw [hthEq]; exact ⟨hthLo, hthHi⟩)
    (by unfold IContains64; rw [htE1, htE2]; exact htI')
    (by unfold IContains64; rw [ht2meE1, ht2meE2]; exact ht2me')
    (by unfold IContains64; rw [hlinE1, hlinE2]; exact hlin')
    (by unfold IContains64; rw [hquadE1, hquadE2]; exact hquad')
    (by unfold IContains64; rw [heccE1, heccE2]; exact hecc')
    (by rw [he1Eq]; exact he1')
    hlo54Pos hle54 hhi54Le hsLo hsHi low high cert ok
  rw [hthEq] at hcapMass
  have hMark : markPay t s y ≤ (amplitude : ℝ) * ((threshZ : ℝ) / (scale48Z : ℝ)) := by
    rw [combine]; exact mul_le_mul_of_nonneg_left hcapMass ampR.le
  have hfdiv := thresh_fdiv_le (rhs := (bound - sc).num * (amplitude.den : ℤ) * scale48Z) hamp
  have hcost : (amplitude : ℝ) * ((threshZ : ℝ) / (scale48Z : ℝ)) ≤ (bound : ℝ) - (sc : ℝ) := by
    have hcast : (threshZ : ℝ) * ((amplitude.num : ℝ) * ((bound - sc).den : ℝ)) ≤
        (((bound - sc).num : ℝ) * (amplitude.den : ℝ)) * (scale48Z : ℝ) := by exact_mod_cast hfdiv
    have hampEq : (amplitude : ℝ) = (amplitude.num : ℝ) / (amplitude.den : ℝ) :=
      rat_cast_eq_num_div_den amplitude
    have hremEq : ((bound - sc : ℚ) : ℝ) = ((bound - sc).num : ℝ) / ((bound - sc).den : ℝ) :=
      rat_cast_eq_num_div_den (bound - sc)
    have hdiff : ((bound - sc : ℚ) : ℝ) = (bound : ℝ) - (sc : ℝ) := by push_cast; ring
    rw [← hdiff, hampEq, hremEq, div_mul_div_comm, div_le_div_iff₀ (mul_pos haDenR hSR) hremDenR]
    linarith
  linarith only [hShell, hMark, hcost]

end DiskCovering.N29.Lower.B17.K11.U64Proof
