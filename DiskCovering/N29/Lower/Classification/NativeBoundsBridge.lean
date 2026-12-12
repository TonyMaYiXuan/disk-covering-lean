module

public import DiskCovering.N29.Lower.Classification.NativeBridge
public import DiskCovering.N29.Lower.Classification.AnnularRimLeaf
public import DiskCovering.N29.Lower.B17.Bridge.EndpointTerms
public import DiskCovering.N29.Lower.Classification.NativeTrigBridge
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Classification.NativeTrigBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NativeBoundsBridge

open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.Classification.NativeBridge
open DiskCovering.N29.Lower.Classification.NativeTrigBridge


section TrigFastBridges

private theorem approxAngleBracket27_sound {c : Q} (hc : 0 < c.den) (_hc0 : 0 ≤ toRat c)
    {c1 c2 u1 u2 : Nat}
    (hc1 : (c1 : ℚ) ≤ toRat c * (TrigFast.S27N : ℚ))
    (hc2 : toRat c * (TrigFast.S27N : ℚ) ≤ (c2 : ℚ))
    (hres : TrigFast.approxAngleBracket27 c1 c2 = (true, u1, u2)) :
    (u1 : ℚ) ≤ toRat (Trig.approxAngle c) * (TrigFast.S27N : ℚ) ∧
      toRat (Trig.approxAngle c) * (TrigFast.S27N : ℚ) ≤ (u2 : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have hasPos : 0 < Trig.angleScale := by decide
  have hasQ : (0 : ℚ) < (Trig.angleScale : ℚ) := by exact_mod_cast hasPos
  have h1d : 0 < Q.one.den := by decide
  unfold TrigFast.approxAngleBracket27 at hres
  by_cases hc1g : TrigFast.S27N ≤ c1
  · rw [ite_eq_left hc1g] at hres
    cases hres
    have hc_ge1 : 1 ≤ toRat c := by
      have h1 : 1 * (TrigFast.S27N : ℚ) ≤ toRat c * (TrigFast.S27N : ℚ) := by
        simpa [one_mul] using le_trans (by exact_mod_cast hc1g) hc1
      exact le_of_mul_le_mul_right h1 hS27q
    have hq1 : Q.le Q.one c = true := (q_le_iff h1d hc).mpr (by simpa [toRat_one] using hc_ge1)
    unfold Trig.approxAngle
    simp [hq1, toRat_zero]
  · rw [ite_eq_right hc1g] at hres
    dsimp only at hres
    set cMid := min TrigFast.S27N ((c1 + c2) / 2)
    set x0 := TrigFast.guessAngle27 cMid
    set cxLo := (TrigFast.cos10Int27 x0 x0).1
    set cxHi := (TrigFast.cos10Int27 x0 x0).2
    set sxLo := (TrigFast.sin24Int27 x0 x0).1
    set x1 := if sxLo ≤ 1000 then x0 else (max 0 ((x0 : Int) + (((cxLo + cxHi) / 2 - (cMid : Int)) * TrigFast.S27) / sxLo)).toNat
    set xLo := min (2 * TrigFast.S27N) (if x1 > 192 then x1 - 192 else 0)
    set xHi := min (2 * TrigFast.S27N) (x1 + 192)
    set xLo' := if xLo > 0 then xLo - 1 else 0
    set cLo_lo := (TrigFast.cos10Int27 xLo' xLo).1
    set cHi_hi := (TrigFast.cos10Int27 xHi (xHi + 1)).2
    have hcond : ((c2 : Int) < cLo_lo && cHi_hi < (c1 : Int)) = true := by
      by_contra hf
      have hf' : ((c2 : Int) < cLo_lo && cHi_hi < (c1 : Int)) = false := Bool.eq_false_of_not_eq_true hf
      rw [ite_eq_right (by simp [hf'])] at hres
      cases hres
    rw [ite_eq_left hcond] at hres
    have hu1 : u1 = xLo := (Prod.mk.inj (Prod.mk.inj hres).2).1.symm
    have hu2 : u2 = xHi + 1 := (Prod.mk.inj (Prod.mk.inj hres).2).2.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hxLo_le2 : xLo ≤ 2 * TrigFast.S27N := Nat.min_le_left _ _
    have hxHi_le2 : xHi ≤ 2 * TrigFast.S27N := Nat.min_le_left _ _
    have hcLo_le : cLo_lo ≤ (TrigFast.S27N : Int) := by
      by_cases hx0 : xLo = 0
      · have heq' : xLo' = 0 := by dsimp [xLo']; rw [hx0]; decide
        dsimp [cLo_lo]; rw [hx0, heq']; decide
      · set y := (xLo * Trig.angleScale) / TrigFast.S27N
        have hyPos : 0 < y := by
          dsimp [y]
          have : TrigFast.S27N ≤ xLo * Trig.angleScale :=
            le_trans (by decide : TrigFast.S27N ≤ Trig.angleScale) (Nat.le_mul_of_pos_left Trig.angleScale (by omega : 0 < xLo))
          exact Nat.div_pos this hS27pos
        have hyLe2 : y ≤ 2 * Trig.angleScale := by
          dsimp [y]
          exact Nat.div_le_of_le_mul (by
            calc xLo * Trig.angleScale ≤ (2 * TrigFast.S27N) * Trig.angleScale := Nat.mul_le_mul_right _ hxLo_le2
              _ = 2 * Trig.angleScale * TrigFast.S27N := by ring)
        have haxLo : (xLo' : ℚ) * (Trig.angleScale : ℚ) ≤ (y : ℚ) * (TrigFast.S27N : ℚ) := by
          have h1 : xLo * Trig.angleScale < (y + 1) * TrigFast.S27N := nat_lt_div_add_one_mul _ hS27pos
          have h2 : TrigFast.S27N ≤ Trig.angleScale := by decide
          have h3 : xLo' * Trig.angleScale ≤ y * TrigFast.S27N := by
            have hx1 : xLo' = xLo - 1 := by dsimp [xLo']; exact ite_eq_left (by omega : xLo > 0)
            have hsum : xLo' * Trig.angleScale + Trig.angleScale = xLo * Trig.angleScale := by
              rw [hx1]
              calc (xLo - 1) * Trig.angleScale + Trig.angleScale
                  = (xLo - 1 + 1) * Trig.angleScale := by ring
                _ = xLo * Trig.angleScale := by rw [Nat.sub_add_cancel (by omega : 1 ≤ xLo)]
            have hadd1 : (y + 1) * TrigFast.S27N = y * TrigFast.S27N + TrigFast.S27N := by ring
            omega
          exact_mod_cast h3
        have haxHi : (y : ℚ) * (TrigFast.S27N : ℚ) ≤ (xLo : ℚ) * (Trig.angleScale : ℚ) := by
          exact_mod_cast Nat.div_mul_le_self (xLo * Trig.angleScale) TrigFast.S27N
        have h10 := cos10Int27_spec (by omega : (0 : Int) < (y : Int)) hasPos haxLo haxHi
        dsimp only at h10
        have hsum1 := itSumQ_cos_10_le_one hasPos (Int.natCast_nonneg y) (by exact_mod_cast hyLe2)
        have hsum1' : itSumQ false (y : Int) Trig.angleScale 10 * (TrigFast.S27N : ℚ) ≤ 1 * (TrigFast.S27N : ℚ) :=
          mul_le_mul_of_nonneg_right hsum1 (le_of_lt hS27q)
        have : (cLo_lo : ℚ) ≤ (TrigFast.S27N : ℚ) := by linarith only [h10.1, hsum1']
        exact_mod_cast this
    have hc2_lt : c2 < TrigFast.S27N := by omega
    have hc_lt1 : toRat c < 1 := by
      have h1 : toRat c * (TrigFast.S27N : ℚ) ≤ (c2 : ℚ) := hc2
      have h2 : (c2 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hc2_lt
      have h3 : toRat c * (TrigFast.S27N : ℚ) < 1 * (TrigFast.S27N : ℚ) := by linarith only [h1, h2]
      exact lt_of_mul_lt_mul_right h3 (le_of_lt hS27q)
    have hq1 : Q.le Q.one c = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := (q_le_iff h1d hc).mp ht
      rw [toRat_one] at this; linarith only [this, hc_lt1]
    unfold Trig.approxAngle
    simp only [hq1, Bool.false_eq_true, ↓reduceIte, toRat_mkNorm _ _ hasPos]
    set bn := Trig.bisectAngle c.num c.den 0 (2 * Trig.angleScale) 42
    have hbn_le2 : bn ≤ 2 * Trig.angleScale := bisectAngle_le_hi (by decide)
    have hsteps42 : 2 * Trig.angleScale ≤ 2 ^ 42 := by decide
    have hlo_bound : (xLo : ℚ) ≤ ((bn : ℚ) / (Trig.angleScale : ℚ)) * (TrigFast.S27N : ℚ) := by
      by_cases hx0 : xLo = 0
      · rw [hx0]; positivity
      · set y := (xLo * Trig.angleScale) / TrigFast.S27N
        have hyPos : 0 < y := by
          dsimp [y]
          have : TrigFast.S27N ≤ xLo * Trig.angleScale :=
            le_trans (by decide : TrigFast.S27N ≤ Trig.angleScale) (Nat.le_mul_of_pos_left Trig.angleScale (by omega : 0 < xLo))
          exact Nat.div_pos this hS27pos
        have hxLo_lt2 : xLo < 2 * TrigFast.S27N := by
          by_contra hge
          have hxEq : xLo = 2 * TrigFast.S27N := by omega
          have hxEq' : xLo' = 2 * TrigFast.S27N - 1 := by dsimp [xLo']; rw [hxEq]; decide
          have hcneg : (TrigFast.cos10Int27 (2 * TrigFast.S27N - 1) (2 * TrigFast.S27N)).1 ≤ 0 := by decide
          have hcEq : cLo_lo = (TrigFast.cos10Int27 (2 * TrigFast.S27N - 1) (2 * TrigFast.S27N)).1 := by
            dsimp [cLo_lo]; rw [hxEq', hxEq]
          omega
        have hy_lt2 : y < 2 * Trig.angleScale := by
          dsimp [y]
          exact Nat.div_lt_of_lt_mul (by
            calc xLo * Trig.angleScale < (2 * TrigFast.S27N) * Trig.angleScale := Nat.mul_lt_mul_of_pos_right hxLo_lt2 hasPos
              _ = 2 * Trig.angleScale * TrigFast.S27N := by ring)
        have hyLe2 : y ≤ 2 * Trig.angleScale := le_of_lt hy_lt2
        have haxLo : (xLo' : ℚ) * (Trig.angleScale : ℚ) ≤ (y : ℚ) * (TrigFast.S27N : ℚ) := by
          have h1 : xLo * Trig.angleScale < (y + 1) * TrigFast.S27N := nat_lt_div_add_one_mul _ hS27pos
          have h2 : TrigFast.S27N ≤ Trig.angleScale := by decide
          have hx1 : xLo' = xLo - 1 := by dsimp [xLo']; exact ite_eq_left (by omega : xLo > 0)
          have hsum : xLo' * Trig.angleScale + Trig.angleScale = xLo * Trig.angleScale := by
            rw [hx1]
            calc (xLo - 1) * Trig.angleScale + Trig.angleScale
                = (xLo - 1 + 1) * Trig.angleScale := by ring
              _ = xLo * Trig.angleScale := by rw [Nat.sub_add_cancel (by omega : 1 ≤ xLo)]
          have hadd1 : (y + 1) * TrigFast.S27N = y * TrigFast.S27N + TrigFast.S27N := by ring
          exact_mod_cast (by omega : xLo' * Trig.angleScale ≤ y * TrigFast.S27N)
        have haxHi : (y : ℚ) * (TrigFast.S27N : ℚ) ≤ (xLo : ℚ) * (Trig.angleScale : ℚ) := by
          exact_mod_cast Nat.div_mul_le_self (xLo * Trig.angleScale) TrigFast.S27N
        have hcmp := (cos10Int27_of_strict_gt_lt hc hyPos hyLe2 xLo' xLo haxLo haxHi).1 c2 hc2 hcond.1
        have hy_lt : y < bn := bisectAngle_gt_of_all_gt hc (by decide) (Nat.zero_le y) hy_lt2 hcmp
        have hy_nat : xLo * Trig.angleScale < bn * TrigFast.S27N := by
          have h1 : xLo * Trig.angleScale < (y + 1) * TrigFast.S27N := nat_lt_div_add_one_mul _ hS27pos
          have h2 : y + 1 ≤ bn := hy_lt
          have h3 : (y + 1) * TrigFast.S27N ≤ bn * TrigFast.S27N := Nat.mul_le_mul_right _ h2
          omega
        have hq : (xLo : ℚ) * (Trig.angleScale : ℚ) ≤ (bn : ℚ) * (TrigFast.S27N : ℚ) := by
          exact_mod_cast le_of_lt hy_nat
        rw [div_mul_eq_mul_div, le_div_iff₀ hasQ]; exact hq
    have hhi_bound : ((bn : ℚ) / (Trig.angleScale : ℚ)) * (TrigFast.S27N : ℚ) ≤ (xHi + 1 : ℚ) := by
      by_cases hx2 : xHi = 2 * TrigFast.S27N
      · rw [hx2]
        have hbnQ : (bn : ℚ) ≤ 2 * (Trig.angleScale : ℚ) := by exact_mod_cast hbn_le2
        have h1 : ((bn : ℚ) / (Trig.angleScale : ℚ)) * (TrigFast.S27N : ℚ) ≤ 2 * (TrigFast.S27N : ℚ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hasQ]
          calc (bn : ℚ) * (TrigFast.S27N : ℚ) ≤ (2 * (Trig.angleScale : ℚ)) * (TrigFast.S27N : ℚ) :=
                mul_le_mul_of_nonneg_right hbnQ (le_of_lt hS27q)
            _ = 2 * (TrigFast.S27N : ℚ) * (Trig.angleScale : ℚ) := by ring
        push_cast; linarith only [h1]
      · have hxHi_lt : xHi < 2 * TrigFast.S27N := by omega
        have hxHi_pos : 0 < xHi := by
          by_contra hx0
          have hz : xHi = 0 := by omega
          have hc0_ge : (TrigFast.S27N : Int) ≤ (TrigFast.cos10Int27 0 1).2 := by decide
          have hc0_eq : cHi_hi = (TrigFast.cos10Int27 0 1).2 := by dsimp [cHi_hi]; rw [hz]
          omega
        set z := (xHi * Trig.angleScale + TrigFast.S27N - 1) / TrigFast.S27N
        have hzPos : 0 < z := by
          dsimp [z]
          have hmul : TrigFast.S27N ≤ xHi * Trig.angleScale :=
            le_trans (by decide : TrigFast.S27N ≤ Trig.angleScale) (Nat.le_mul_of_pos_left Trig.angleScale hxHi_pos)
          have : TrigFast.S27N ≤ xHi * Trig.angleScale + TrigFast.S27N - 1 := by omega
          exact Nat.div_pos this hS27pos
        have hzLe2 : z ≤ 2 * Trig.angleScale := by
          dsimp [z]
          have hlt : xHi * Trig.angleScale < (2 * Trig.angleScale) * TrigFast.S27N := by
            calc xHi * Trig.angleScale < (2 * TrigFast.S27N) * Trig.angleScale :=
                  Nat.mul_lt_mul_of_pos_right hxHi_lt hasPos
              _ = (2 * Trig.angleScale) * TrigFast.S27N := by ring
          have hlt1 : xHi * Trig.angleScale + TrigFast.S27N - 1 < (2 * Trig.angleScale + 1) * TrigFast.S27N := by
            have heq : (2 * Trig.angleScale + 1) * TrigFast.S27N =
                (2 * Trig.angleScale) * TrigFast.S27N + TrigFast.S27N := by ring
            have : 1 ≤ TrigFast.S27N := hS27pos
            omega
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt1)
        have haxLo : (xHi : ℚ) * (Trig.angleScale : ℚ) ≤ (z : ℚ) * (TrigFast.S27N : ℚ) := by
          exact_mod_cast nat_div_ceil_ge (xHi * Trig.angleScale) hS27pos
        have haxHi : (z : ℚ) * (TrigFast.S27N : ℚ) ≤ ((xHi + 1 : Nat) : ℚ) * (Trig.angleScale : ℚ) := by
          have h1 : z * TrigFast.S27N < xHi * Trig.angleScale + TrigFast.S27N :=
            nat_div_ceil_lt (xHi * Trig.angleScale) hS27pos
          have h2 : TrigFast.S27N ≤ Trig.angleScale := by decide
          have heq : (xHi + 1) * Trig.angleScale = xHi * Trig.angleScale + Trig.angleScale := by ring
          have h3 : z * TrigFast.S27N ≤ (xHi + 1) * Trig.angleScale := by omega
          exact_mod_cast h3
        have hcmp := (cos10Int27_of_strict_gt_lt hc hzPos hzLe2 xHi (xHi + 1) haxLo haxHi).2 c1 hc1 hcond.2
        have hbn_le := bisectAngle_le_of_le hc (by decide) (Nat.zero_le z) hzLe2 hsteps42 hcmp
        have hbn_z1 : bn ≤ z + 1 := le_trans hbn_le (Nat.min_le_right _ _)
        have h1 : z * TrigFast.S27N < xHi * Trig.angleScale + TrigFast.S27N :=
          nat_div_ceil_lt (xHi * Trig.angleScale) hS27pos
        have hgap2 : 2 * TrigFast.S27N ≤ Trig.angleScale := by decide
        have hnat : bn * TrigFast.S27N ≤ (xHi + 1) * Trig.angleScale := by
          calc bn * TrigFast.S27N ≤ (z + 1) * TrigFast.S27N := Nat.mul_le_mul_right _ hbn_z1
            _ = z * TrigFast.S27N + TrigFast.S27N := by ring
            _ ≤ xHi * Trig.angleScale + 2 * TrigFast.S27N := by omega
            _ ≤ xHi * Trig.angleScale + Trig.angleScale := by omega
            _ = (xHi + 1) * Trig.angleScale := by ring
        have hq : (bn : ℚ) * (TrigFast.S27N : ℚ) ≤ ((xHi + 1 : Nat) : ℚ) * (Trig.angleScale : ℚ) := by
          exact_mod_cast hnat
        have hdiv := (div_le_iff₀ hasQ).mpr hq
        push_cast at hdiv ⊢
        linarith only [hdiv, show ((bn : ℚ) * (TrigFast.S27N : ℚ)) / (Trig.angleScale : ℚ) =
          ((bn : ℚ) / (Trig.angleScale : ℚ)) * (TrigFast.S27N : ℚ) by ring]
    rw [hu1, hu2]
    exact ⟨by simpa using hlo_bound, by push_cast; exact hhi_bound⟩

private theorem bisectAngle_ge_hi_sub_one {cNum : Int} {cDen lo hi k : Nat}
    (hDen : 0 < cDen) (hhiB : hi ≤ 2 * Trig.angleScale)
    (hle : lo ≤ hi) (hsteps : hi - lo ≤ 2 ^ k)
    (hgt : Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) < TrigFast.cosProposalFast hi) :
    hi ≤ Trig.bisectAngle cNum cDen lo hi k + 1 := by
  induction k generalizing lo hi with
  | zero =>
    unfold Trig.bisectAngle
    simp only [Nat.pow_zero] at hsteps
    omega
  | succ k ih =>
    unfold Trig.bisectAngle
    by_cases hs : hi ≤ lo + 1
    · rw [ite_eq_left hs]; omega
    · rw [ite_eq_right hs]; dsimp only
      set mid := (lo + hi) / 2
      have hmid_le : mid ≤ hi := by omega
      have hmid_gt : Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) < TrigFast.cosProposalFast mid :=
        lt_of_lt_of_le hgt (cosProposalFast_antitone hmid_le hhiB)
      have hcm : ¬ (Trig.cosProposal mid * (cDen : Int) ≤ cNum * (Trig.cosScale : Int)) := by
        intro hm
        have hm' : TrigFast.cosProposalFast mid ≤ Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) := by
          rw [cosProposalFast_eq mid, fdiv_le_iff hDen]; exact hm
        omega
      rw [ite_eq_right hcm]
      exact ih hhiB hmid_le (by rw [Nat.pow_succ] at hsteps; omega) hgt

private theorem approxAngleLo27_sound {c : Q} (hc : 0 < c.den) (_hc0 : 0 ≤ toRat c)
    {c2 : Nat} (hc2 : toRat c * (TrigFast.S27N : ℚ) ≤ (c2 : ℚ)) :
    (TrigFast.approxAngleLo27 c2 : ℚ) ≤ toRat (Trig.proposeAngle c) * (TrigFast.S27N : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hasPos : 0 < Trig.angleScale := by decide
  have hasQ : (0 : ℚ) < (Trig.angleScale : ℚ) := by exact_mod_cast hasPos
  have h1d : 0 < Q.one.den := by decide
  have hpropose_nn : 0 ≤ toRat (Trig.proposeAngle c) := proposeAngle_nonneg c
  unfold TrigFast.approxAngleLo27
  by_cases hs : TrigFast.S27N ≤ c2 + 64
  · rw [ite_eq_left hs, Nat.cast_zero]; exact mul_nonneg hpropose_nn (Nat.cast_nonneg _)
  · rw [ite_eq_right hs]
    dsimp only
    set x0 := TrigFast.guessAngle27 c2
    set cxLo := (TrigFast.cos10Int27 x0 x0).1
    set cxHi := (TrigFast.cos10Int27 x0 x0).2
    set sxLo := (TrigFast.sin24Int27 x0 x0).1
    set x1 := if sxLo ≤ 1000 then x0 else (max 0 ((x0 : Int) + (((cxLo + cxHi) / 2 - (c2 : Int)) * TrigFast.S27) / sxLo)).toNat
    set sxN := if sxLo ≤ 1000 then 1000 else sxLo.toNat
    set margin := max 512 ((12 * TrigFast.S27N) / sxN)
    set xLo := min (if x1 > margin then x1 - margin else 0) ((3 * TrigFast.S27N) / 2)
    by_cases hx1 : xLo ≤ 1
    · rw [ite_eq_left hx1, Nat.cast_zero]; exact mul_nonneg hpropose_nn (Nat.cast_nonneg _)
    · rw [ite_eq_right hx1]
      set cLo_lo := (TrigFast.cos10Int27 (xLo - 1) xLo).1
      by_cases hgt : (c2 : Int) < cLo_lo
      · rw [ite_eq_left hgt]
        have hc2_lt : c2 < TrigFast.S27N := by omega
        have hc_lt1 : toRat c < 1 := by
          have h1 : toRat c * (TrigFast.S27N : ℚ) ≤ (c2 : ℚ) := hc2
          have h2 : (c2 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hc2_lt
          have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
          have h3 : toRat c * (TrigFast.S27N : ℚ) < 1 * (TrigFast.S27N : ℚ) := by linarith only [h1, h2]
          exact lt_of_mul_lt_mul_right h3 (le_of_lt hS27q)
        have hq1 : Q.le Q.one c = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          have := (q_le_iff h1d hc).mp ht
          rw [toRat_one] at this; linarith only [this, hc_lt1]
        unfold Trig.proposeAngle
        simp only [hq1, Bool.false_eq_true, ↓reduceIte, toRat_mkNorm _ _ hasPos]
        set bn := Trig.bisectAngle c.num c.den 0 (3 * Trig.angleScale / 2) 42
        have hxLo_ub : xLo ≤ (3 * TrigFast.S27N) / 2 := Nat.min_le_right _ _
        set y := (xLo * Trig.angleScale) / TrigFast.S27N
        have hyPos : 0 < y := by
          dsimp [y]
          have : TrigFast.S27N ≤ xLo * Trig.angleScale := le_trans (by decide : TrigFast.S27N ≤ Trig.angleScale)
            (Nat.le_mul_of_pos_left _ (by omega : 0 < xLo))
          exact Nat.div_pos this hS27pos
        have hy_nat : xLo * Trig.angleScale < (bn + 2) * TrigFast.S27N := by
          have haxLo : ((xLo - 1 : Nat) : ℚ) * (Trig.angleScale : ℚ) ≤ (y : ℚ) * (TrigFast.S27N : ℚ) := by
            have h1 : xLo * Trig.angleScale < (y + 1) * TrigFast.S27N := nat_lt_div_add_one_mul _ hS27pos
            have h2 : TrigFast.S27N ≤ Trig.angleScale := by decide
            have hsum : (xLo - 1) * Trig.angleScale + Trig.angleScale = xLo * Trig.angleScale := by
              calc (xLo - 1) * Trig.angleScale + Trig.angleScale
                  = (xLo - 1 + 1) * Trig.angleScale := by ring
                _ = xLo * Trig.angleScale := by rw [Nat.sub_add_cancel (by omega : 1 ≤ xLo)]
            have hadd1 : (y + 1) * TrigFast.S27N = y * TrigFast.S27N + TrigFast.S27N := by ring
            have hx1_lt : (xLo - 1) * Trig.angleScale + TrigFast.S27N < (y + 1) * TrigFast.S27N :=
              lt_of_le_of_lt (Nat.add_le_add_left h2 _) (by rw [hsum]; exact h1)
            have hlt_nat : (xLo - 1) * Trig.angleScale < y * TrigFast.S27N := by
              rw [hadd1] at hx1_lt; exact Nat.lt_of_add_lt_add_right hx1_lt
            exact_mod_cast le_of_lt hlt_nat
          have haxHi : (y : ℚ) * (TrigFast.S27N : ℚ) ≤ (xLo : ℚ) * (Trig.angleScale : ℚ) := by
            exact_mod_cast Nat.div_mul_le_self (xLo * Trig.angleScale) TrigFast.S27N
          have hyLe2 : y ≤ 2 * Trig.angleScale := by
            dsimp [y]
            have h1 : xLo * Trig.angleScale ≤ ((3 * TrigFast.S27N) / 2) * Trig.angleScale :=
              Nat.mul_le_mul_right _ hxLo_ub
            have hconst : ((3 * TrigFast.S27N) / 2) * Trig.angleScale ≤ (2 * Trig.angleScale) * TrigFast.S27N := by decide
            exact Nat.div_le_of_le_mul (le_trans h1 hconst)
          have hcmp := (cos10Int27_of_strict_gt_lt hc hyPos hyLe2 (xLo - 1) xLo haxLo haxHi).1 c2 hc2 hgt
          by_cases hy_eq : y < 3 * Trig.angleScale / 2
          · have hy_lt : y < bn := bisectAngle_gt_of_all_gt hc (by decide) (Nat.zero_le y) hy_eq hcmp
            have h1 : xLo * Trig.angleScale < (y + 1) * TrigFast.S27N := nat_lt_div_add_one_mul _ hS27pos
            have h2 : y + 1 ≤ bn := hy_lt
            have h3 : (y + 1) * TrigFast.S27N ≤ bn * TrigFast.S27N := Nat.mul_le_mul_right _ h2
            have h4 : bn * TrigFast.S27N ≤ (bn + 2) * TrigFast.S27N := Nat.mul_le_mul_right _ (by omega)
            exact lt_of_lt_of_le h1 (le_trans h3 h4)
          · have hhi_ge_y : 3 * Trig.angleScale / 2 ≤ y := Nat.le_of_not_lt hy_eq
            have hy_le_hi : y ≤ 3 * Trig.angleScale / 2 := by
              dsimp [y]
              have h1 : xLo * Trig.angleScale ≤ ((3 * TrigFast.S27N) / 2) * Trig.angleScale :=
                Nat.mul_le_mul_right _ hxLo_ub
              have hconst : ((3 * TrigFast.S27N) / 2) * Trig.angleScale ≤ (3 * Trig.angleScale / 2) * TrigFast.S27N := by decide
              exact Nat.div_le_of_le_mul (le_trans h1 hconst)
            have hy_eq_hi : y = 3 * Trig.angleScale / 2 := le_antisymm hy_le_hi hhi_ge_y
            rw [hy_eq_hi] at hcmp
            have hhi_steps : 3 * Trig.angleScale / 2 ≤ 2 ^ 42 := by decide
            have hhiB2 : 3 * Trig.angleScale / 2 ≤ 2 * Trig.angleScale := by decide
            have hbn1 : 3 * Trig.angleScale / 2 ≤ bn + 1 :=
              bisectAngle_ge_hi_sub_one hc hhiB2 (Nat.zero_le (3 * Trig.angleScale / 2)) hhi_steps hcmp
            have h1 : xLo * Trig.angleScale < (y + 1) * TrigFast.S27N := nat_lt_div_add_one_mul _ hS27pos
            rw [hy_eq_hi] at h1
            have h2 : 3 * Trig.angleScale / 2 + 1 ≤ bn + 2 := by omega
            have h3 : (3 * Trig.angleScale / 2 + 1) * TrigFast.S27N ≤ (bn + 2) * TrigFast.S27N := Nat.mul_le_mul_right _ h2
            exact lt_of_lt_of_le h1 h3
        have hq : (xLo : ℚ) * (Trig.angleScale : ℚ) ≤ ((bn + 2 : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
          exact_mod_cast le_of_lt hy_nat
        push_cast at hq ⊢; rw [div_mul_eq_mul_div, le_div_iff₀ hasQ]; exact hq
      · rw [ite_eq_right hgt, Nat.cast_zero]; exact mul_nonneg hpropose_nn (Nat.cast_nonneg _)

private theorem turnStopFastReject27_sound {extra : Q} {V W T : Bounds}
    (he : 0 < extra.den) (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hrej : TrigFast.turnStopFastReject27 extra (TrigFast.angleCosFast V Interval.chordQ)
      (TrigFast.angleCosFast W Interval.chordQ) T = true) :
    Interval.turnStop extra V W T = false := by
  have hqd : 0 < Interval.chordQ.den := by decide
  have hca_eq : TrigFast.angleCosFast V Interval.chordQ = (Trig.angleRow V Interval.chordQ).1 :=
    congrArg Prod.fst (angleRowFast_eq V Interval.chordQ)
  have hcb_eq : TrigFast.angleCosFast W Interval.chordQ = (Trig.angleRow W Interval.chordQ).1 :=
    congrArg Prod.fst (angleRowFast_eq W Interval.chordQ)
  obtain ⟨hcaD, _⟩ := angleRow_valid hV hqd
  obtain ⟨hcbD, _⟩ := angleRow_valid hW hqd
  set ca := TrigFast.angleCosFast V Interval.chordQ
  set cb := TrigFast.angleCosFast W Interval.chordQ
  have hcaD' : 0 < ca.den := hca_eq ▸ hcaD
  have hcbD' : 0 < cb.den := hcb_eq ▸ hcbD
  unfold TrigFast.turnStopFastReject27 at hrej
  by_cases hg1 : (extra.den == 0 || ca.den == 0 || cb.den == 0 || T.lo.den == 0) = true
  · rw [ite_eq_left hg1] at hrej; cases hrej
  · rw [ite_eq_right hg1] at hrej
    by_cases hg2 : (decide (ca.num < 0) || decide (cb.num < 0)) = true
    · rw [ite_eq_left hg2] at hrej; cases hrej
    · rw [ite_eq_right hg2] at hrej
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg2
      have hca0 : 0 ≤ toRat ca := (q_num_nonneg_iff hcaD').mp hg2.1
      have hcb0 : 0 ≤ toRat cb := (q_num_nonneg_iff hcbD').mp hg2.2
      have hqca := qTo27Nat_spec hcaD' hg2.1
      have hqcb := qTo27Nat_spec hcbD' hg2.2
      have huA := approxAngleLo27_sound hcaD' hca0 (le_of_lt hqca.2)
      have huB := approxAngleLo27_sound hcbD' hcb0 (le_of_lt hqcb.2)
      have hS27pos : (0 : ℚ) < (TrigFast.S27N : ℚ) := by norm_num [TrigFast.S27N]
      have he1 : (((extra.num * TrigFast.S27) / (extra.den : Int) : Int) : ℚ) ≤ toRat extra * (TrigFast.S27N : ℚ) := by
        have := qTo27_spec he
        have heq : (TrigFast.qTo27 extra).1 = (extra.num * TrigFast.S27) / (extra.den : Int) := by
          unfold TrigFast.qTo27; simp [Nat.ne_of_gt he]
        rw [heq] at this; exact this.1
      have ht2 : toRat T.lo * (TrigFast.S27N : ℚ) < (((T.lo.num * TrigFast.S27) / (T.lo.den : Int) : Int) : ℚ) + 1 := by
        have := qTo27_spec hT.1
        have heq : (TrigFast.qTo27 T.lo).2 = (T.lo.num * TrigFast.S27) / (T.lo.den : Int) + 1 := by
          unfold TrigFast.qTo27; simp [Nat.ne_of_gt hT.1]
        rw [heq, Int.cast_add, Int.cast_one] at this; exact this.2
      dsimp only at hrej
      have hleI : (T.lo.num * TrigFast.S27) / (T.lo.den : Int) + 1 ≤
          (TrigFast.approxAngleLo27 (TrigFast.qTo27Nat ca).2 : Int) +
          (TrigFast.approxAngleLo27 (TrigFast.qTo27Nat cb).2 : Int) +
          (extra.num * TrigFast.S27) / (extra.den : Int) := of_decide_eq_true hrej
      have hleQ : (((T.lo.num * TrigFast.S27) / (T.lo.den : Int) : Int) : ℚ) + 1 ≤
          (TrigFast.approxAngleLo27 (TrigFast.qTo27Nat ca).2 : ℚ) +
          (TrigFast.approxAngleLo27 (TrigFast.qTo27Nat cb).2 : ℚ) +
          (((extra.num * TrigFast.S27) / (extra.den : Int) : Int) : ℚ) := by
        have h0 := Int.cast_le (R := ℚ).mpr hleI
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at h0
        exact h0
      have hsum_ge : toRat T.lo < toRat (Trig.proposeAngle ca) + toRat (Trig.proposeAngle cb) + toRat extra := by
        have hmul : toRat T.lo * (TrigFast.S27N : ℚ) <
            (toRat (Trig.proposeAngle ca) + toRat (Trig.proposeAngle cb) + toRat extra) * (TrigFast.S27N : ℚ) := by
          rw [add_mul, add_mul]
          linarith only [huA, huB, he1, ht2, hleQ]
        exact lt_of_mul_lt_mul_right hmul (le_of_lt hS27pos)
      have hts := turnStop_eq he hV hW hT
      have hqr : toRat Interval.chordQ = 3609 / 800 := by norm_num [toRat, Interval.chordQ]
      have hVrow := angleRow_eq hV hqd
      have hWrow := angleRow_eq hW hqd
      have hrow2V : (Trig.angleRow V Interval.chordQ).2 = Trig.proposeAngle (Trig.angleRow V Interval.chordQ).1 := by
        unfold Trig.angleRow; rfl
      have hrow2W : (Trig.angleRow W Interval.chordQ).2 = Trig.proposeAngle (Trig.angleRow W Interval.chordQ).1 := by
        unfold Trig.angleRow; rfl
      have haU : (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds V) (3609 / 800)).upper = toRat (Trig.proposeAngle ca) := by
        rw [← hqr, ← hVrow.2, hrow2V, ← hca_eq]
      have hbU : (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds W) (3609 / 800)).upper = toRat (Trig.proposeAngle cb) := by
        rw [← hqr, ← hWrow.2, hrow2W, ← hcb_eq]
      rw [hts]
      dsimp only
      rw [haU, hbU]
      have hnot : ¬ (toRat (Trig.proposeAngle ca) + toRat (Trig.proposeAngle cb) + toRat extra < (toBounds T).lo) := by
        dsimp [toBounds]; linarith only [hsum_ge]
      simp [hnot]

theorem turnStopFastCached_spec {slope extra : Q} {V W T : Bounds} {C : Interval.VWCached}
    (he : 0 < extra.den) (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hC : VWCachedOk slope V W C) :
    let res := TrigFast.turnStopFastCached extra V W T C
    res.1 = (Interval.turnStopCached extra V W T C).1 ∧ VWCachedOk slope V W res.2 := by
  have hqd : 0 < Interval.chordQ.den := by decide
  obtain ⟨hVa, hVb⟩ := angleRow_valid hV hqd
  obtain ⟨hWa, hWb⟩ := angleRow_valid hW hqd
  have hcEq := turnStopCached_eq (slope := slope) he hV hW hT hC
  dsimp only at hcEq
  unfold TrigFast.turnStopFastCached
  by_cases h0 : (!Q.lt extra T.lo) = true
  · rw [ite_eq_left h0]
    have hOrig0 : Interval.turnStopCached extra V W T C = (false, C) := by
      unfold Interval.turnStopCached; simp [h0]
    rw [hOrig0]; exact ⟨rfl, hC⟩
  · rw [ite_eq_right h0]
    by_cases hst3 : C.angState = 3
    · have hst3b : (C.angState == 3) = true := by simp [hst3]
      rw [ite_eq_left hst3b]
      have hOrig : Interval.turnStopCached extra V W T C = (false, C) := by
        unfold Interval.turnStopCached; simp [h0, hst3b]
      rw [hOrig]; exact ⟨rfl, hC⟩
    · have hst3f : (C.angState == 3) = false := by simp [hst3]
      rw [ite_eq_right (by simp [hst3])]
      by_cases hst2 : C.angState = 2
      · have hst2b : (C.angState == 2) = true := by simp [hst2]
        rw [ite_eq_left hst2b]
        have hOrig : Interval.turnStopCached extra V W T C = (Q.lt (Q.addRaw C.angSum extra) T.lo, C) := by
          unfold Interval.turnStopCached; simp [h0, hst3f, hst2b]
        rw [hOrig]; exact ⟨rfl, hC⟩
      · have hst2f : (C.angState == 2) = false := by simp [hst2]
        rw [ite_eq_right (by simp [hst2])]
        by_cases hst1 : C.angState = 1
        · have hst1b : (C.angState == 1) = true := by simp [hst1]
          rw [ite_eq_left hst1b]
          rcases hC.ang_ok with hst0 | ⟨hca, hua, hcb, hub, hsumD, hsumR, _⟩
          · omega
          have hcaD : 0 < C.ca.den := hca ▸ hVa
          have huaD : 0 < C.ua.den := hua ▸ hVb
          have hcbD : 0 < C.cb.den := hcb ▸ hWa
          have hubD : 0 < C.ub.den := hub ▸ hWb
          unfold Interval.turnStopCached
          simp only [h0, hst3f, hst2f, hst1b, ↓reduceIte, Bool.false_eq_true]
          rw [angleRowCheckFast_eq hcaD huaD, angleRowCheckFast_eq hcbD hubD]
          split_ifs with hlt hchk
          · exact ⟨rfl, hC⟩
          · exact ⟨rfl, { hC with ang_ok := Or.inr ⟨hca, hua, hcb, hub, hsumD, hsumR, Or.inr (Or.inl ⟨rfl, hchk⟩)⟩ }⟩
          · exact ⟨rfl, { hC with ang_ok := Or.inr ⟨hca, hua, hcb, hub, hsumD, hsumR, Or.inr (Or.inr ⟨rfl, by simpa using hchk⟩)⟩ }⟩
        · have hst1f : (C.angState == 1) = false := by simp [hst1]
          rw [ite_eq_right (by simp [hst1])]
          dsimp only
          have hca_eq : TrigFast.angleCosFast V Interval.chordQ = (Trig.angleRow V Interval.chordQ).1 :=
            congrArg Prod.fst (angleRowFast_eq V Interval.chordQ)
          have hcb_eq : TrigFast.angleCosFast W Interval.chordQ = (Trig.angleRow W Interval.chordQ).1 :=
            congrArg Prod.fst (angleRowFast_eq W Interval.chordQ)
          by_cases hrej : TrigFast.turnStopFastReject27 extra (TrigFast.angleCosFast V Interval.chordQ)
              (TrigFast.angleCosFast W Interval.chordQ) T = true
          · rw [ite_eq_left hrej]
            have hfalse := turnStopFastReject27_sound he hV hW hT hrej
            exact ⟨by rw [hcEq.1, hfalse], hC⟩
          · rw [ite_eq_right hrej]
            have hua_eq : TrigFast.proposeAngleFast (TrigFast.angleCosFast V Interval.chordQ) =
                (Trig.angleRow V Interval.chordQ).2 := by
              exact congrArg Prod.snd (angleRowFast_eq V Interval.chordQ)
            have hub_eq : TrigFast.proposeAngleFast (TrigFast.angleCosFast W Interval.chordQ) =
                (Trig.angleRow W Interval.chordQ).2 := by
              exact congrArg Prod.snd (angleRowFast_eq W Interval.chordQ)
            rw [angleRowCheckFast_eq (hca_eq ▸ hVa) (hua_eq ▸ hVb),
                angleRowCheckFast_eq (hcb_eq ▸ hWa) (hub_eq ▸ hWb)]
            unfold Interval.turnStopCached
            simp only [h0, hst3f, hst2f, hst1f, ↓reduceIte, Bool.false_eq_true, ← hca_eq, ← hcb_eq, ← hua_eq, ← hub_eq]
            set s := Q.addRaw (TrigFast.proposeAngleFast (TrigFast.angleCosFast V Interval.chordQ))
              (TrigFast.proposeAngleFast (TrigFast.angleCosFast W Interval.chordQ))
            have hsD : 0 < s.den := addRaw_den_pos (hua_eq ▸ hVb) (hub_eq ▸ hWb)
            have hsR : toRat s = toRat (TrigFast.proposeAngleFast (TrigFast.angleCosFast V Interval.chordQ)) +
                toRat (TrigFast.proposeAngleFast (TrigFast.angleCosFast W Interval.chordQ)) :=
              toRat_addRaw (hua_eq ▸ hVb) (hub_eq ▸ hWb)
            split_ifs with hlt hchk
            · exact ⟨trivial, { hC with ang_ok := Or.inr ⟨hca_eq, hua_eq, hcb_eq, hub_eq, hsD, hsR, Or.inl rfl⟩ }⟩
            · exact ⟨trivial, { hC with ang_ok := Or.inr ⟨hca_eq, hua_eq, hcb_eq, hub_eq, hsD, hsR, Or.inr (Or.inl ⟨rfl, hchk⟩)⟩ }⟩
            · exact ⟨trivial, { hC with ang_ok := Or.inr ⟨hca_eq, hua_eq, hcb_eq, hub_eq, hsD, hsR, Or.inr (Or.inr ⟨rfl, by simpa using hchk⟩)⟩ }⟩

theorem zlFastCached_spec {slope : Q} {V W T : Bounds} {C : Interval.VWCached}
    (hC : VWCachedOk slope V W C) (hT : ValidB T) :
    0 < (TrigFast.zlFastCached C T).den ∧
    toRat (TrigFast.zlFastCached C T) = DiskCovering.N29.Lower.Classification.AnnularPrice.zl (toBounds V) (toBounds W) (toBounds T) := by
  have hLspec := sinSqLoCached_spec (half_den_pos hT.1)
  refine ⟨addRaw_den_pos hC.dlSq_den (mulRaw_den_pos hC.vwLo4_den hLspec.1), ?_⟩
  unfold TrigFast.zlFastCached
  rw [toRat_addRaw hC.dlSq_den (mulRaw_den_pos hC.vwLo4_den hLspec.1),
      toRat_mulRaw hC.vwLo4_den hLspec.1, hLspec.2,
      ← toRat_mulRaw hC.vwLo4_den (sqRaw_den_pos (max_den_pos (by decide) (sinLoRaw_den_pos (half_den_pos hT.1)))),
      ← toRat_addRaw hC.dlSq_den (mulRaw_den_pos hC.vwLo4_den (sqRaw_den_pos (max_den_pos (by decide) (sinLoRaw_den_pos (half_den_pos hT.1)))))]
  exact toRat_zlCached hC hT

theorem zuFastCached_spec {slope : Q} {V W T : Bounds} {C : Interval.VWCached}
    (hC : VWCachedOk slope V W C) (hT : ValidB T) :
    0 < (TrigFast.zuFastCached C T).den ∧
    toRat (TrigFast.zuFastCached C T) = DiskCovering.N29.Lower.Classification.AnnularPrice.zu (toBounds V) (toBounds W) (toBounds T) := by
  have hHspec := sinSqHiCached_spec (half_den_pos hT.2)
  refine ⟨addRaw_den_pos hC.duSq_den (mulRaw_den_pos hC.vwHi4_den hHspec.1), ?_⟩
  unfold TrigFast.zuFastCached
  rw [toRat_addRaw hC.duSq_den (mulRaw_den_pos hC.vwHi4_den hHspec.1),
      toRat_mulRaw hC.vwHi4_den hHspec.1, hHspec.2,
      ← toRat_mulRaw hC.vwHi4_den (sqRaw_den_pos (sinHiRaw_den_pos (half_den_pos hT.2))),
      ← toRat_addRaw hC.duSq_den (mulRaw_den_pos hC.vwHi4_den (sqRaw_den_pos (sinHiRaw_den_pos (half_den_pos hT.2))))]
  exact toRat_zuCached hC hT

theorem basePriceFastCached_spec {slope : Q} {V W T : Bounds} {C : Interval.VWCached}
    (hC : VWCachedOk slope V W C) (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi) (rate intercept : ℚ) :
    0 < (TrigFast.basePriceFastCached C T).den ∧
    toRat (TrigFast.basePriceFastCached C T) =
      DiskCovering.N29.Lower.Classification.AnnularPrice.base ⟨rate, toRat slope, intercept⟩ (toBounds V) (toBounds W) (toBounds T) := by
  have hTspec := sinLoCached_spec hT.2
  refine ⟨addRaw_den_pos (scaleLoRaw_den_pos hT hC.cSlope_den)
    (mulRaw_den_pos hC.vwLoHalf_den (subRaw_den_pos hTspec.1 hT.2)), ?_⟩
  unfold TrigFast.basePriceFastCached
  rw [toRat_addRaw (scaleLoRaw_den_pos hT hC.cSlope_den) (mulRaw_den_pos hC.vwLoHalf_den (subRaw_den_pos hTspec.1 hT.2)),
      toRat_mulRaw hC.vwLoHalf_den (subRaw_den_pos hTspec.1 hT.2),
      toRat_subRaw hTspec.1 hT.2, hTspec.2,
      ← toRat_subRaw (sinLoRaw_den_pos hT.2) hT.2,
      ← toRat_mulRaw hC.vwLoHalf_den (subRaw_den_pos (sinLoRaw_den_pos hT.2) hT.2),
      ← toRat_addRaw (scaleLoRaw_den_pos hT hC.cSlope_den) (mulRaw_den_pos hC.vwLoHalf_den (subRaw_den_pos (sinLoRaw_den_pos hT.2) hT.2))]
  exact toRat_basePriceCached hC hT hTle rate intercept

/-! ### 5. Soundness of `taylorSin80`, `sinLoBracket` / `sinSq*Bracket`, `lowerRootNat_mono`, `validBandFast_mono` -/

private theorem intTaylor_sin_den_pos (xNum : Int) {xDen : Nat} (hxDen : 0 < xDen) (n : Nat) :
    0 < (Trig.integerTaylor true xNum xDen n).2.2 := by
  induction n with
  | zero => unfold Trig.integerTaylor; simp only [↓reduceIte]; exact Int.natCast_pos.mpr hxDen
  | succ n ih =>
    unfold Trig.integerTaylor
    dsimp only
    have hxd : (0 : Int) < (xDen : Int) := Int.natCast_pos.mpr hxDen
    have hfac : (0 : Int) < (Trig.taylorFactor true n : Int) := by
      unfold Trig.taylorFactor; simp only [↓reduceIte]; positivity
    exact mul_pos ih (mul_pos (mul_pos hxd hxd) hfac)

private theorem taylorSin80Aux_sound {xNum : Int} {xDen : Nat} (hxPos : 0 < xNum) (hxDen : 0 < xDen) :
    let scale : Int := (1 : Int) <<< 80
    let xd : Int := (xDen : Int)
    let x1Lo : Int := (xNum * scale) / xd
    let x2Lo : Int := (xNum * xNum * scale) / (xd * xd)
    ∀ n : Nat,
      let (tLo, tHi, sLo, sHi) := TrigFast.taylorSin80Aux x1Lo (x1Lo + 1) x2Lo (x2Lo + 1) n
      let (term, sum, den) := Trig.integerTaylor true xNum xDen n
      (if n % 2 = 0 then 0 ≤ tLo else tHi ≤ 0) ∧
      (tLo : ℚ) * (den : ℚ) ≤ (term : ℚ) * (scale : ℚ) ∧
      (term : ℚ) * (scale : ℚ) ≤ (tHi : ℚ) * (den : ℚ) ∧
      (sLo : ℚ) * (den : ℚ) ≤ (sum : ℚ) * (scale : ℚ) ∧
      (sum : ℚ) * (scale : ℚ) ≤ (sHi : ℚ) * (den : ℚ) := by
  intro scale xd x1Lo x2Lo n
  have hS : (0 : Int) < scale := by decide
  have hSq : (0 : ℚ) < (scale : ℚ) := by exact_mod_cast hS
  have hxd : (0 : Int) < xd := Int.natCast_pos.mpr hxDen
  have hxxd : (0 : Int) < xd * xd := mul_pos hxd hxd
  have hxxdQ : (0 : ℚ) < (xd : ℚ) * (xd : ℚ) := by exact_mod_cast hxxd
  have hx1Lo_nn : 0 ≤ x1Lo := Int.ediv_nonneg (mul_nonneg (le_of_lt hxPos) (le_of_lt hS)) (le_of_lt hxd)
  have hx1Lo_le : (x1Lo : ℚ) * (xd : ℚ) ≤ (xNum : ℚ) * (scale : ℚ) := by
    exact_mod_cast Int.ediv_mul_le (xNum * scale) (ne_of_gt hxd)
  have hx1Hi_ge : (xNum : ℚ) * (scale : ℚ) ≤ ((x1Lo + 1 : Int) : ℚ) * (xd : ℚ) := by
    have h1 := Int.emod_add_mul_ediv (xNum * scale) xd
    have h2 := Int.emod_lt_of_pos (xNum * scale) hxd
    have h3 : xNum * scale ≤ (x1Lo + 1) * xd := by linarith
    exact_mod_cast h3
  have hx2Lo_nn : 0 ≤ x2Lo := Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt hxPos) (le_of_lt hxPos)) (le_of_lt hS)) (le_of_lt hxxd)
  have hx2Lo_le : (x2Lo : ℚ) * ((xd : ℚ) * (xd : ℚ)) ≤ (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) := by
    exact_mod_cast Int.ediv_mul_le (xNum * xNum * scale) (ne_of_gt hxxd)
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) ≤ ((x2Lo + 1 : Int) : ℚ) * ((xd : ℚ) * (xd : ℚ)) := by
    have h1 := Int.emod_add_mul_ediv (xNum * xNum * scale) (xd * xd)
    have h2 := Int.emod_lt_of_pos (xNum * xNum * scale) hxxd
    have h3 : xNum * xNum * scale ≤ (x2Lo + 1) * (xd * xd) := by linarith
    exact_mod_cast h3
  induction n with
  | zero =>
    unfold TrigFast.taylorSin80Aux Trig.integerTaylor
    simp only [↓reduceIte, Nat.zero_mod]
    exact ⟨hx1Lo_nn, hx1Lo_le, hx1Hi_ge, hx1Lo_le, hx1Hi_ge⟩
  | succ n ih =>
    obtain ⟨hsign, htLo, htHi, hsLo, hsHi⟩ := ih
    set stA := TrigFast.taylorSin80Aux x1Lo (x1Lo + 1) x2Lo (x2Lo + 1) n
    set stT := Trig.integerTaylor true xNum xDen n
    set tLo := stA.1; set tHi := stA.2.1; set sLo := stA.2.2.1; set sHi := stA.2.2.2
    set term := stT.1; set sum := stT.2.1; set den := stT.2.2
    have hdenPos : 0 < den := intTaylor_sin_den_pos xNum hxDen n
    have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hdenPos
    set fac : Int := ((2 * n + 2 : Nat) : Int) * ((2 * n + 3 : Nat) : Int)
    have hfacPos : 0 < fac := by positivity
    set D : Int := scale * fac
    have hDpos : 0 < D := mul_pos hS hfacPos
    have hfacEq : (Trig.taylorFactor true n : Int) = fac := by
      unfold Trig.taylorFactor; simp [fac]
    unfold TrigFast.taylorSin80Aux Trig.integerTaylor
    dsimp only
    rw [hfacEq]
    set factor : Int := xd * xd * fac
    have hfactorQ : (0 : ℚ) < (factor : ℚ) := by
      have : 0 < factor := mul_pos hxxd hfacPos; exact_mod_cast this
    have hfloorQ : ∀ a : Int, ((a / D : Int) : ℚ) * (D : ℚ) ≤ (a : ℚ) := fun a => by
      exact_mod_cast Int.ediv_mul_le a (ne_of_gt hDpos)
    have hceilQ : ∀ a : Int, (a : ℚ) ≤ (((a + D - 1) / D : Int) : ℚ) * (D : ℚ) := fun a => by
      exact_mod_cast div_ceil_ge a hDpos
    have hDcast : (D : ℚ) = (scale : ℚ) * (fac : ℚ) := by push_cast [D]; rfl
    have hFcast : (factor : ℚ) = (xd : ℚ) * (xd : ℚ) * (fac : ℚ) := by push_cast [factor]; rfl
    by_cases hpar : n % 2 = 0
    · have hpar' : ¬ (n + 1) % 2 = 0 := by omega
      simp only [beq_self_eq_true, ↓reduceIte, hpar, hpar'] at hsign ⊢
      have htLo_nn : 0 ≤ tLo := hsign
      have htHi_nn : 0 ≤ tHi := by
        have : (tLo : ℚ) ≤ (tHi : ℚ) := le_of_mul_le_mul_right (le_trans htLo htHi) hdenQ
        have : tLo ≤ tHi := by exact_mod_cast this
        omega
      set hiAbs := (tHi * (x2Lo + 1) + D - 1) / D
      set loAbs := (tLo * x2Lo) / D
      have hloAbs_nn : 0 ≤ loAbs := Int.ediv_nonneg (mul_nonneg htLo_nn hx2Lo_nn) (le_of_lt hDpos)
      have hntLo : (-(hiAbs : ℚ)) * ((den : ℚ) * (factor : ℚ)) ≤ (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) := by
        have hhi_q : (tHi : ℚ) * ((x2Lo + 1 : Int) : ℚ) ≤ (hiAbs : ℚ) * ((scale : ℚ) * (fac : ℚ)) := by
          simpa [hDcast, hiAbs] using hceilQ (tHi * (x2Lo + 1))
        have h2 : ((term : ℚ) * (scale : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (scale : ℚ)) ≤
            ((tHi : ℚ) * (den : ℚ)) * (((x2Lo + 1 : Int) : ℚ) * ((xd : ℚ) * (xd : ℚ))) :=
          mul_le_mul htHi hx2Hi_ge (by positivity) (mul_nonneg (by exact_mod_cast htHi_nn) (le_of_lt hdenQ))
        have h3 : (term : ℚ) * (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) * (scale : ℚ) ≤
            (hiAbs : ℚ) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ) * (fac : ℚ))) * (scale : ℚ) := by
          have hhi_m : ((tHi : ℚ) * ((x2Lo + 1 : Int) : ℚ)) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) ≤
              ((hiAbs : ℚ) * ((scale : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) :=
            mul_le_mul_of_nonneg_right hhi_q (by positivity)
          linarith
        have h4 := le_of_mul_le_mul_right h3 hSq
        rw [hFcast]; linarith
      have hntHi : (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) ≤ (-(loAbs : ℚ)) * ((den : ℚ) * (factor : ℚ)) := by
        have hlo_q : (loAbs : ℚ) * ((scale : ℚ) * (fac : ℚ)) ≤ (tLo : ℚ) * (x2Lo : ℚ) := by
          simpa [hDcast, loAbs] using hfloorQ (tLo * x2Lo)
        have h2 : ((tLo : ℚ) * (den : ℚ)) * ((x2Lo : ℚ) * ((xd : ℚ) * (xd : ℚ))) ≤
            ((term : ℚ) * (scale : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (scale : ℚ)) :=
          mul_le_mul htLo hx2Lo_le (mul_nonneg (by exact_mod_cast hx2Lo_nn) (le_of_lt hxxdQ))
            (le_trans (mul_nonneg (by exact_mod_cast htLo_nn) (le_of_lt hdenQ)) htLo)
        have h3 : (loAbs : ℚ) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ) * (fac : ℚ))) * (scale : ℚ) ≤
            (term : ℚ) * (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) * (scale : ℚ) := by
          have hlo_m : ((loAbs : ℚ) * ((scale : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) ≤
              ((tLo : ℚ) * (x2Lo : ℚ)) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) :=
            mul_le_mul_of_nonneg_right hlo_q (by positivity)
          linarith
        have h4 := le_of_mul_le_mul_right h3 hSq
        rw [hFcast]; linarith
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · push_cast; exact hntLo
      · push_cast; exact hntHi
      · push_cast
        have h1 := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
        have h2 : ((sLo : ℚ) + -(hiAbs : ℚ)) * ((den : ℚ) * (factor : ℚ)) =
            (sLo : ℚ) * (den : ℚ) * (factor : ℚ) + (-(hiAbs : ℚ)) * ((den : ℚ) * (factor : ℚ)) := by ring
        have h3 : ((sum : ℚ) * (factor : ℚ) + -(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) =
            (sum : ℚ) * (scale : ℚ) * (factor : ℚ) + (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) := by ring
        linarith
      · push_cast
        have h1 := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
        have h2 : ((sHi : ℚ) + -(loAbs : ℚ)) * ((den : ℚ) * (factor : ℚ)) =
            (sHi : ℚ) * (den : ℚ) * (factor : ℚ) + (-(loAbs : ℚ)) * ((den : ℚ) * (factor : ℚ)) := by ring
        have h3 : ((sum : ℚ) * (factor : ℚ) + -(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) =
            (sum : ℚ) * (scale : ℚ) * (factor : ℚ) + (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) := by ring
        linarith
    · have hbe : (n % 2 == 0) = false := by simp [hpar]
      have hpar' : (n + 1) % 2 = 0 := by omega
      simp only [hbe, Bool.false_eq_true, ↓reduceIte, hpar, hpar'] at hsign ⊢
      have htHi_np : tHi ≤ 0 := hsign
      have htLo_np : tLo ≤ 0 := by
        have : (tLo : ℚ) ≤ (tHi : ℚ) := le_of_mul_le_mul_right (le_trans htLo htHi) hdenQ
        have : tLo ≤ tHi := by exact_mod_cast this
        omega
      set loVal := ((-tHi) * x2Lo) / D
      set hiVal := ((-tLo) * (x2Lo + 1) + D - 1) / D
      have hloVal_nn : 0 ≤ loVal := Int.ediv_nonneg (mul_nonneg (by omega) hx2Lo_nn) (le_of_lt hDpos)
      have hntLo : (loVal : ℚ) * ((den : ℚ) * (factor : ℚ)) ≤ (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) := by
        have hlo_q : (loVal : ℚ) * ((scale : ℚ) * (fac : ℚ)) ≤ (-(tHi : ℚ)) * (x2Lo : ℚ) := by
          simpa [hDcast, loVal] using hfloorQ ((-tHi) * x2Lo)
        have hmt : (-(tHi : ℚ)) * (den : ℚ) ≤ (-(term : ℚ)) * (scale : ℚ) := by linarith
        have hmt_nn : 0 ≤ (-(tHi : ℚ)) * (den : ℚ) := by
          have : (0 : ℚ) ≤ -(tHi : ℚ) := by exact_mod_cast (by omega : 0 ≤ -tHi)
          exact mul_nonneg this (le_of_lt hdenQ)
        have h2 : ((-(tHi : ℚ)) * (den : ℚ)) * ((x2Lo : ℚ) * ((xd : ℚ) * (xd : ℚ))) ≤
            ((-(term : ℚ)) * (scale : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (scale : ℚ)) :=
          mul_le_mul hmt hx2Lo_le (mul_nonneg (by exact_mod_cast hx2Lo_nn) (le_of_lt hxxdQ)) (le_trans hmt_nn hmt)
        have h3 : (loVal : ℚ) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ) * (fac : ℚ))) * (scale : ℚ) ≤
            (-(term : ℚ)) * (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) * (scale : ℚ) := by
          have hlo_m : ((loVal : ℚ) * ((scale : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) ≤
              ((-(tHi : ℚ)) * (x2Lo : ℚ)) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) :=
            mul_le_mul_of_nonneg_right hlo_q (by positivity)
          linarith
        have h4 := le_of_mul_le_mul_right h3 hSq
        rw [hFcast]; linarith
      have hntHi : (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) ≤ (hiVal : ℚ) * ((den : ℚ) * (factor : ℚ)) := by
        have hhi_q : (-(tLo : ℚ)) * ((x2Lo + 1 : Int) : ℚ) ≤ (hiVal : ℚ) * ((scale : ℚ) * (fac : ℚ)) := by
          simpa [hDcast, hiVal] using hceilQ ((-tLo) * (x2Lo + 1))
        have hmt : (-(term : ℚ)) * (scale : ℚ) ≤ (-(tLo : ℚ)) * (den : ℚ) := by linarith
        have htl_nn : 0 ≤ (-(tLo : ℚ)) * (den : ℚ) := by
          have : (0 : ℚ) ≤ -(tLo : ℚ) := by exact_mod_cast (by omega : 0 ≤ -tLo)
          exact mul_nonneg this (le_of_lt hdenQ)
        have h2 : ((-(term : ℚ)) * (scale : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (scale : ℚ)) ≤
            ((-(tLo : ℚ)) * (den : ℚ)) * (((x2Lo + 1 : Int) : ℚ) * ((xd : ℚ) * (xd : ℚ))) :=
          mul_le_mul hmt hx2Hi_ge (by positivity) htl_nn
        have h3 : (-(term : ℚ)) * (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) * (scale : ℚ) ≤
            (hiVal : ℚ) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ) * (fac : ℚ))) * (scale : ℚ) := by
          have hhi_m : ((-(tLo : ℚ)) * ((x2Lo + 1 : Int) : ℚ)) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) ≤
              ((hiVal : ℚ) * ((scale : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xd : ℚ) * (xd : ℚ))) :=
            mul_le_mul_of_nonneg_right hhi_q (by positivity)
          linarith
        have h4 := le_of_mul_le_mul_right h3 hSq
        rw [hFcast]; linarith
      refine ⟨hloVal_nn, ?_, ?_, ?_, ?_⟩
      · push_cast; exact hntLo
      · push_cast; exact hntHi
      · push_cast
        have h1 := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
        have h2 : ((sLo : ℚ) + (loVal : ℚ)) * ((den : ℚ) * (factor : ℚ)) =
            (sLo : ℚ) * (den : ℚ) * (factor : ℚ) + (loVal : ℚ) * ((den : ℚ) * (factor : ℚ)) := by ring
        have h3 : ((sum : ℚ) * (factor : ℚ) + -(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) =
            (sum : ℚ) * (scale : ℚ) * (factor : ℚ) + (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) := by ring
        linarith
      · push_cast
        have h1 := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
        have h2 : ((sHi : ℚ) + (hiVal : ℚ)) * ((den : ℚ) * (factor : ℚ)) =
            (sHi : ℚ) * (den : ℚ) * (factor : ℚ) + (hiVal : ℚ) * ((den : ℚ) * (factor : ℚ)) := by ring
        have h3 : ((sum : ℚ) * (factor : ℚ) + -(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) =
            (sum : ℚ) * (scale : ℚ) * (factor : ℚ) + (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) := by ring
        linarith

private theorem bracket56_lo_le {lo sLo s d sgn : Int} (hd : 0 < d)
    (hsLo : (sLo : ℚ) * (d : ℚ) ≤ (s : ℚ) * ((1 : Int) <<< 80 : ℚ))
    (hlo : lo * (((1 : Int) <<< 24) * Trig.radianErrDen) ≤ sLo * Trig.radianErrDen + sgn * ((1 : Int) <<< 80)) :
    (lo : ℚ) / (TrigFast.scale56 : ℚ) ≤
      ((s : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (d : ℚ)) / ((d : ℚ) * (Trig.radianErrDen : ℚ)) := by
  set scale80 : Int := (1 : Int) <<< 80
  set m : Int := ((1 : Int) <<< 24) * Trig.radianErrDen
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hRq : (0 : ℚ) < (Trig.radianErrDen : ℚ) := by norm_num [Trig.radianErrDen]
  have hS56 : (0 : ℚ) < (TrigFast.scale56 : ℚ) := by norm_num [TrigFast.scale56]
  have hSq : (0 : ℚ) < (scale80 : ℚ) := Int.cast_pos.mpr (by decide : (0 : Int) < (1 : Int) <<< 80)
  have hId : (TrigFast.scale56 : ℚ) * (m : ℚ) = (scale80 : ℚ) * (Trig.radianErrDen : ℚ) := by
    exact_mod_cast (by decide : (TrigFast.scale56 : Int) * (((1 : Int) <<< 24) * Trig.radianErrDen) =
      ((1 : Int) <<< 80) * Trig.radianErrDen)
  have hloQ : (lo : ℚ) * (m : ℚ) ≤ (sLo : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (scale80 : ℚ) := by
    exact_mod_cast hlo
  have hm1 : (lo : ℚ) * (m : ℚ) * (d : ℚ) ≤
      ((sLo : ℚ) * (d : ℚ)) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (scale80 : ℚ) * (d : ℚ) := by
    nlinarith [mul_le_mul_of_nonneg_right hloQ (le_of_lt hdQ)]
  have hm2 : (lo : ℚ) * (m : ℚ) * (d : ℚ) ≤
      ((s : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (d : ℚ)) * (scale80 : ℚ) := by
    have hmr := mul_le_mul_of_nonneg_right hsLo (le_of_lt hRq)
    linarith
  have hm2' := mul_le_mul_of_nonneg_right hm2 (le_of_lt hS56)
  have hswap : (lo : ℚ) * ((d : ℚ) * (Trig.radianErrDen : ℚ)) * (scale80 : ℚ) =
      (lo : ℚ) * (m : ℚ) * (d : ℚ) * (TrigFast.scale56 : ℚ) := by
    linear_combination -(lo : ℚ) * (d : ℚ) * hId
  have hm3 : (lo : ℚ) * ((d : ℚ) * (Trig.radianErrDen : ℚ)) * (scale80 : ℚ) ≤
      (((s : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (d : ℚ)) * (TrigFast.scale56 : ℚ)) * (scale80 : ℚ) := by
    linarith [hm2', hswap]
  rw [div_le_div_iff₀ hS56 (mul_pos hdQ hRq)]
  exact le_of_mul_le_mul_right hm3 hSq

private theorem bracket56_hi_ge {hi sHi s d sgn : Int} (hd : 0 < d)
    (hsHi : (s : ℚ) * ((1 : Int) <<< 80 : ℚ) ≤ (sHi : ℚ) * (d : ℚ))
    (hhi : sHi * Trig.radianErrDen + sgn * ((1 : Int) <<< 80) ≤ hi * (((1 : Int) <<< 24) * Trig.radianErrDen)) :
    ((s : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (d : ℚ)) / ((d : ℚ) * (Trig.radianErrDen : ℚ)) ≤
      (hi : ℚ) / (TrigFast.scale56 : ℚ) := by
  set scale80 : Int := (1 : Int) <<< 80
  set m : Int := ((1 : Int) <<< 24) * Trig.radianErrDen
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hRq : (0 : ℚ) < (Trig.radianErrDen : ℚ) := by norm_num [Trig.radianErrDen]
  have hS56 : (0 : ℚ) < (TrigFast.scale56 : ℚ) := by norm_num [TrigFast.scale56]
  have hSq : (0 : ℚ) < (scale80 : ℚ) := Int.cast_pos.mpr (by decide : (0 : Int) < (1 : Int) <<< 80)
  have hId : (TrigFast.scale56 : ℚ) * (m : ℚ) = (scale80 : ℚ) * (Trig.radianErrDen : ℚ) := by
    exact_mod_cast (by decide : (TrigFast.scale56 : Int) * (((1 : Int) <<< 24) * Trig.radianErrDen) =
      ((1 : Int) <<< 80) * Trig.radianErrDen)
  have hhiQ : (sHi : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (scale80 : ℚ) ≤ (hi : ℚ) * (m : ℚ) := by
    exact_mod_cast hhi
  have hm1 : ((sHi : ℚ) * (d : ℚ)) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (scale80 : ℚ) * (d : ℚ) ≤
      (hi : ℚ) * (m : ℚ) * (d : ℚ) := by
    nlinarith [mul_le_mul_of_nonneg_right hhiQ (le_of_lt hdQ)]
  have hm2 : ((s : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (d : ℚ)) * (scale80 : ℚ) ≤
      (hi : ℚ) * (m : ℚ) * (d : ℚ) := by
    have hmr := mul_le_mul_of_nonneg_right hsHi (le_of_lt hRq)
    linarith
  have hm2' := mul_le_mul_of_nonneg_right hm2 (le_of_lt hS56)
  have hswap : (hi : ℚ) * ((d : ℚ) * (Trig.radianErrDen : ℚ)) * (scale80 : ℚ) =
      (hi : ℚ) * (m : ℚ) * (d : ℚ) * (TrigFast.scale56 : ℚ) := by
    linear_combination -(hi : ℚ) * (d : ℚ) * hId
  have hm3 : (((s : ℚ) * (Trig.radianErrDen : ℚ) + (sgn : ℚ) * (d : ℚ)) * (TrigFast.scale56 : ℚ)) * (scale80 : ℚ) ≤
      (hi : ℚ) * ((d : ℚ) * (Trig.radianErrDen : ℚ)) * (scale80 : ℚ) := by
    linarith [hm2', hswap]
  rw [div_le_div_iff₀ (mul_pos hdQ hRq) hS56]
  exact le_of_mul_le_mul_right hm3 hSq

private theorem sinLoRaw_of_nz (x : Q) (hx : x.num ≠ 0) :
    Trig.sinLoRaw x =
      ⟨(Trig.integerTaylor true x.num x.den 24).2.1 * Trig.radianErrDen - (Trig.integerTaylor true x.num x.den 24).2.2,
        (Trig.integerTaylor true x.num x.den 24).2.2.toNat * 1000000000000000000000⟩ := by
  unfold Trig.sinLoRaw; simp [hx]

private theorem sinHiRaw_of_nz (x : Q) (hx : x.num ≠ 0) :
    Trig.sinHiRaw x =
      ⟨(Trig.integerTaylor true x.num x.den 24).2.1 * Trig.radianErrDen + (Trig.integerTaylor true x.num x.den 24).2.2,
        (Trig.integerTaylor true x.num x.den 24).2.2.toNat * 1000000000000000000000⟩ := by
  unfold Trig.sinHiRaw; simp [hx]

theorem sinLoBracketCore_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinLoBracketCore x).1.den ∧
    0 < (TrigFast.sinLoBracketCore x).2.den ∧
    toRat (TrigFast.sinLoBracketCore x).1 ≤ toRat (Trig.sinLoRaw x) ∧
    toRat (Trig.sinLoRaw x) ≤ toRat (TrigFast.sinLoBracketCore x).2 := by
  unfold TrigFast.sinLoBracketCore
  by_cases h0 : x.num = 0
  · rw [ite_eq_left (by simp [h0])]
    unfold Trig.sinLoRaw; simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact ⟨by decide, by decide, le_refl _, le_refl _⟩
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : (decide (x.num > 0) && decide (x.den > 0)) = true
    · rw [ite_eq_left hpos]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hs56 : 0 < TrigFast.scale56 := by decide
      have hsound := taylorSin80Aux_sound hpos.1 hx 24
      dsimp only at hsound
      unfold TrigFast.taylorSin80
      dsimp only
      set st := Trig.integerTaylor true x.num x.den 24
      set stA := TrigFast.taylorSin80Aux ((x.num * ((1 : Int) <<< 80)) / (x.den : Int))
        ((x.num * ((1 : Int) <<< 80)) / (x.den : Int) + 1)
        ((x.num * x.num * ((1 : Int) <<< 80)) / ((x.den : Int) * (x.den : Int)))
        ((x.num * x.num * ((1 : Int) <<< 80)) / ((x.den : Int) * (x.den : Int)) + 1) 24
      set scale80 : Int := (1 : Int) <<< 80
      obtain ⟨_, _, _, hsLo, hsHi⟩ := hsound
      rw [sinLoRaw_of_nz x h0]
      set m : Int := ((1 : Int) <<< 24) * Trig.radianErrDen
      have hM : 0 < m := by decide
      have hdenPos : 0 < st.2.2 := intTaylor_sin_den_pos x.num hx 24
      have htoNat : (st.2.2.toNat : ℚ) = (st.2.2 : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (le_of_lt hdenPos)
      have hDRcast : ((st.2.2.toNat * 1000000000000000000000 : Nat) : ℚ) =
          (st.2.2 : ℚ) * (Trig.radianErrDen : ℚ) := by
        push_cast [Trig.radianErrDen]; rw [htoNat]
      refine ⟨hs56, hs56, ?_, ?_⟩
      · unfold toRat; dsimp only; rw [hDRcast]
        have h1 : (stA.2.2.1 * Trig.radianErrDen - scale80) / m * m ≤
            stA.2.2.1 * Trig.radianErrDen + (-1 : Int) * scale80 := by
          have := Int.ediv_mul_le (stA.2.2.1 * Trig.radianErrDen - scale80) (ne_of_gt hM); linarith
        have hb := bracket56_lo_le hdenPos hsLo h1
        dsimp only [st, scale80, m] at hb ⊢; push_cast at hb ⊢
        rw [neg_one_mul, ← sub_eq_add_neg] at hb; exact hb
      · unfold toRat; dsimp only; rw [hDRcast]
        have h1 : stA.2.2.2 * Trig.radianErrDen + (-1 : Int) * scale80 ≤
            ((stA.2.2.2 * Trig.radianErrDen - scale80 + m - 1) / m) * m := by
          have := div_ceil_ge (stA.2.2.2 * Trig.radianErrDen - scale80) hM; linarith
        have hb := bracket56_hi_ge hdenPos hsHi h1
        dsimp only [st, scale80, m] at hb ⊢; push_cast at hb ⊢
        rw [neg_one_mul, ← sub_eq_add_neg] at hb; exact hb
    · rw [ite_eq_right hpos]; exact ⟨sinLoRaw_den_pos hx, sinLoRaw_den_pos hx, le_refl _, le_refl _⟩

theorem sinHiBracketCore_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinHiBracketCore x).1.den ∧
    0 < (TrigFast.sinHiBracketCore x).2.den ∧
    toRat (TrigFast.sinHiBracketCore x).1 ≤ toRat (Trig.sinHiRaw x) ∧
    toRat (Trig.sinHiRaw x) ≤ toRat (TrigFast.sinHiBracketCore x).2 := by
  unfold TrigFast.sinHiBracketCore
  by_cases h0 : x.num = 0
  · rw [ite_eq_left (by simp [h0])]
    unfold Trig.sinHiRaw; simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact ⟨by decide, by decide, le_refl _, le_refl _⟩
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : (decide (x.num > 0) && decide (x.den > 0)) = true
    · rw [ite_eq_left hpos]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hs56 : 0 < TrigFast.scale56 := by decide
      unfold TrigFast.taylorSin80
      dsimp only
      have hsound := taylorSin80Aux_sound hpos.1 hx 24
      dsimp only at hsound
      set st := Trig.integerTaylor true x.num x.den 24
      set stA := TrigFast.taylorSin80Aux ((x.num * ((1 : Int) <<< 80)) / (x.den : Int))
        ((x.num * ((1 : Int) <<< 80)) / (x.den : Int) + 1)
        ((x.num * x.num * ((1 : Int) <<< 80)) / ((x.den : Int) * (x.den : Int)))
        ((x.num * x.num * ((1 : Int) <<< 80)) / ((x.den : Int) * (x.den : Int)) + 1) 24
      set scale80 : Int := (1 : Int) <<< 80
      obtain ⟨_, _, _, hsLo, hsHi⟩ := hsound
      rw [sinHiRaw_of_nz x h0]
      set m : Int := ((1 : Int) <<< 24) * Trig.radianErrDen
      have hM : 0 < m := by decide
      have hdenPos : 0 < st.2.2 := intTaylor_sin_den_pos x.num hx 24
      have htoNat : (st.2.2.toNat : ℚ) = (st.2.2 : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (le_of_lt hdenPos)
      have hDRcast : ((st.2.2.toNat * 1000000000000000000000 : Nat) : ℚ) =
          (st.2.2 : ℚ) * (Trig.radianErrDen : ℚ) := by
        push_cast [Trig.radianErrDen]; rw [htoNat]
      refine ⟨hs56, hs56, ?_, ?_⟩
      · unfold toRat; dsimp only; rw [hDRcast]
        have h1 : (stA.2.2.1 * Trig.radianErrDen + scale80) / m * m ≤
            stA.2.2.1 * Trig.radianErrDen + (1 : Int) * scale80 := by
          have := Int.ediv_mul_le (stA.2.2.1 * Trig.radianErrDen + scale80) (ne_of_gt hM); linarith
        have hb := bracket56_lo_le hdenPos hsLo h1
        dsimp only [st, scale80, m] at hb ⊢; push_cast at hb ⊢
        rw [one_mul] at hb; exact hb
      · unfold toRat; dsimp only; rw [hDRcast]
        have h1 : stA.2.2.2 * Trig.radianErrDen + (1 : Int) * scale80 ≤
            ((stA.2.2.2 * Trig.radianErrDen + scale80 + m - 1) / m) * m := by
          have := div_ceil_ge (stA.2.2.2 * Trig.radianErrDen + scale80) hM; linarith
        have hb := bracket56_hi_ge hdenPos hsHi h1
        dsimp only [st, scale80, m] at hb ⊢; push_cast at hb ⊢
        rw [one_mul] at hb; exact hb
    · rw [ite_eq_right hpos]; exact ⟨sinHiRaw_den_pos hx, sinHiRaw_den_pos hx, le_refl _, le_refl _⟩

theorem sinSqBracketCore_spec {a b e : Q} (haD : 0 < a.den) (hbD : 0 < b.den) (heD : 0 < e.den)
    (hle1 : toRat a ≤ toRat e) (hle2 : toRat e ≤ toRat b) :
    0 < (TrigFast.sinSqBracketCore a b).1.den ∧
    0 < (TrigFast.sinSqBracketCore a b).2.den ∧
    toRat (TrigFast.sinSqBracketCore a b).1 ≤ toRat (Q.sqRaw (Q.max Q.zero e)) ∧
    toRat (Q.sqRaw (Q.max Q.zero e)) ≤ toRat (TrigFast.sinSqBracketCore a b).2 := by
  unfold TrigFast.sinSqBracketCore
  set lb0 := Q.max Q.zero a
  set ub0 := Q.max Q.zero b
  set e0 := Q.max Q.zero e
  have h0d : 0 < Q.zero.den := by decide
  have hlbD : 0 < lb0.den := max_den_pos h0d haD
  have hubD : 0 < ub0.den := max_den_pos h0d hbD
  have he0D : 0 < e0.den := max_den_pos h0d heD
  have hlbNN : 0 ≤ toRat lb0 := by rw [toRat_max h0d haD, toRat_zero]; exact le_max_left _ _
  have hlbE : toRat lb0 ≤ toRat e0 := by
    rw [toRat_max h0d haD, toRat_max h0d heD, toRat_zero]; exact max_le_max (le_refl _) hle1
  have hEUb : toRat e0 ≤ toRat ub0 := by
    rw [toRat_max h0d heD, toRat_max h0d hbD, toRat_zero]; exact max_le_max (le_refl _) hle2
  have hsq1 : (toRat lb0) ^ 2 ≤ (toRat e0) ^ 2 := by nlinarith
  have hsq2 : (toRat e0) ^ 2 ≤ (toRat ub0) ^ 2 := by nlinarith [le_trans hlbNN hlbE]
  by_cases hc : (lb0.den == TrigFast.scale56 && ub0.den == TrigFast.scale56 &&
      decide (0 ≤ lb0.num) && decide (lb0.num ≤ ub0.num)) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hlD, huD⟩, _⟩, _⟩
    have hs56 : 0 < TrigFast.scale56 := by decide
    have hS56Z : 0 < TrigFast.scale56Z := by decide
    have hS56q : (0 : ℚ) < (TrigFast.scale56 : ℚ) := by exact_mod_cast hs56
    have hZcast : (TrigFast.scale56Z : ℚ) = (TrigFast.scale56 : ℚ) := by norm_num [TrigFast.scale56Z, TrigFast.scale56]
    have hlCast : toRat lb0 = (lb0.num : ℚ) / (TrigFast.scale56 : ℚ) := by unfold toRat; rw [hlD]
    have huCast : toRat ub0 = (ub0.num : ℚ) / (TrigFast.scale56 : ℚ) := by unfold toRat; rw [huD]
    refine ⟨hs56, hs56, ?_, ?_⟩
    · rw [toRat_sqRaw he0D]
      apply le_trans _ hsq1
      rw [hlCast]
      have hdiv : ((lb0.num * lb0.num / TrigFast.scale56Z : Int) : ℚ) * (TrigFast.scale56 : ℚ) ≤
          (lb0.num : ℚ) * (lb0.num : ℚ) := by
        rw [← hZcast]; exact_mod_cast Int.ediv_mul_le (lb0.num * lb0.num) (ne_of_gt hS56Z)
      unfold toRat; dsimp only
      rw [div_pow, sq (lb0.num : ℚ), sq (TrigFast.scale56 : ℚ), div_le_div_iff₀ hS56q (mul_pos hS56q hS56q)]
      nlinarith
    · rw [toRat_sqRaw he0D]
      apply le_trans hsq2
      rw [huCast]
      have hdiv : (ub0.num : ℚ) * (ub0.num : ℚ) ≤
          (((ub0.num * ub0.num + TrigFast.scale56Z - 1) / TrigFast.scale56Z : Int) : ℚ) * (TrigFast.scale56 : ℚ) := by
        rw [← hZcast]; exact_mod_cast div_ceil_ge (ub0.num * ub0.num) hS56Z
      unfold toRat; dsimp only
      rw [div_pow, sq (ub0.num : ℚ), sq (TrigFast.scale56 : ℚ), div_le_div_iff₀ (mul_pos hS56q hS56q) hS56q]
      nlinarith
  · rw [ite_eq_right hc]
    split_ifs
    · refine ⟨sqRaw_den_pos hlbD, sqRaw_den_pos hubD, ?_, ?_⟩
      · rw [toRat_sqRaw hlbD, toRat_sqRaw he0D]; exact hsq1
      · rw [toRat_sqRaw he0D, toRat_sqRaw hubD]; exact hsq2
    · refine ⟨sqRaw_den_pos hlbD, sqRaw_den_pos hubD, ?_, ?_⟩
      · rw [toRat_sqRaw hlbD, toRat_sqRaw he0D]; exact hsq1
      · rw [toRat_sqRaw he0D, toRat_sqRaw hubD]; exact hsq2

theorem sinSqHiBracketCore_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinSqHiBracketCore x).1.den ∧
    0 < (TrigFast.sinSqHiBracketCore x).2.den ∧
    toRat (TrigFast.sinSqHiBracketCore x).1 ≤ toRat (Q.sqRaw (Trig.sinHiRaw x)) ∧
    toRat (Q.sqRaw (Trig.sinHiRaw x)) ≤ toRat (TrigFast.sinSqHiBracketCore x).2 := by
  unfold TrigFast.sinSqHiBracketCore
  dsimp only
  have hH := sinHiBracketCore_spec hx
  have h0d : 0 < Q.zero.den := by decide
  by_cases hc : (Q.le Q.zero (TrigFast.sinHiBracketCore x).1 &&
      Q.le (TrigFast.sinHiBracketCore x).1 (TrigFast.sinHiBracketCore x).2) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true] at hc
    have h0leA : 0 ≤ toRat (TrigFast.sinHiBracketCore x).1 := by
      simpa [toRat_zero] using (q_le_iff h0d hH.1).mp hc.1
    have h0leE : 0 ≤ toRat (Trig.sinHiRaw x) := le_trans h0leA hH.2.2.1
    have hsq := sinSqBracketCore_spec hH.1 hH.2.1 (sinHiRaw_den_pos hx) hH.2.2.1 hH.2.2.2
    have hmax : toRat (Q.sqRaw (Q.max Q.zero (Trig.sinHiRaw x))) = toRat (Q.sqRaw (Trig.sinHiRaw x)) := by
      rw [toRat_sqRaw (max_den_pos h0d (sinHiRaw_den_pos hx)), toRat_sqRaw (sinHiRaw_den_pos hx),
          toRat_max h0d (sinHiRaw_den_pos hx), toRat_zero, max_eq_right h0leE]
    exact ⟨hsq.1, hsq.2.1, hmax ▸ hsq.2.2.1, hmax ▸ hsq.2.2.2⟩
  · rw [ite_eq_right hc]
    exact ⟨sqRaw_den_pos (sinHiRaw_den_pos hx), sqRaw_den_pos (sinHiRaw_den_pos hx), le_refl _, le_refl _⟩

section SinBracketCacheProofs
attribute [local irreducible] Array.ofFn

private theorem sinBracketCache_lo_get {i : Nat} (hi : i < TrigFast.sinBracketCache512.lo.size) :
    TrigFast.sinBracketCache512.lo[i] = TrigFast.sinLoBracketCore (Q.mkNorm (i : Int) 512) := by
  have hdef : TrigFast.sinBracketCache512.lo =
      Array.ofFn (fun k : Fin 513 => TrigFast.sinLoBracketCore (Q.mkNorm (k.val : Int) 512)) := rfl
  have hi' : i < (Array.ofFn (fun k : Fin 513 => TrigFast.sinLoBracketCore (Q.mkNorm (k.val : Int) 512))).size :=
    hdef ▸ hi
  simpa only [hdef] using Array.getElem_ofFn
    (f := fun k : Fin 513 => TrigFast.sinLoBracketCore (Q.mkNorm (k.val : Int) 512)) (i := i) hi'

private theorem sinBracketCache_sqLo_get {i : Nat} (hi : i < TrigFast.sinBracketCache512.sqLo.size) :
    TrigFast.sinBracketCache512.sqLo[i] =
      let (a, b) := TrigFast.sinLoBracketCore (Q.mkNorm (i : Int) 512)
      TrigFast.sinSqBracketCore a b := by
  have hdef : TrigFast.sinBracketCache512.sqLo =
      Array.ofFn (fun k : Fin 513 =>
        let (a, b) := TrigFast.sinLoBracketCore (Q.mkNorm (k.val : Int) 512)
        TrigFast.sinSqBracketCore a b) := rfl
  have hi' : i < (Array.ofFn (fun k : Fin 513 =>
      let (a, b) := TrigFast.sinLoBracketCore (Q.mkNorm (k.val : Int) 512)
      TrigFast.sinSqBracketCore a b)).size := hdef ▸ hi
  simpa only [hdef] using Array.getElem_ofFn
    (f := fun k : Fin 513 =>
      let (a, b) := TrigFast.sinLoBracketCore (Q.mkNorm (k.val : Int) 512)
      TrigFast.sinSqBracketCore a b) (i := i) hi'

private theorem sinBracketCache_sqHi_get {i : Nat} (hi : i < TrigFast.sinBracketCache512.sqHi.size) :
    TrigFast.sinBracketCache512.sqHi[i] = TrigFast.sinSqHiBracketCore (Q.mkNorm (i : Int) 512) := by
  have hdef : TrigFast.sinBracketCache512.sqHi =
      Array.ofFn (fun k : Fin 513 => TrigFast.sinSqHiBracketCore (Q.mkNorm (k.val : Int) 512)) := rfl
  have hi' : i < (Array.ofFn (fun k : Fin 513 => TrigFast.sinSqHiBracketCore (Q.mkNorm (k.val : Int) 512))).size :=
    hdef ▸ hi
  simpa only [hdef] using Array.getElem_ofFn
    (f := fun k : Fin 513 => TrigFast.sinSqHiBracketCore (Q.mkNorm (k.val : Int) 512)) (i := i) hi'

end SinBracketCacheProofs

theorem sinLoBracket_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinLoBracket x).1.den ∧
    0 < (TrigFast.sinLoBracket x).2.den ∧
    toRat (TrigFast.sinLoBracket x).1 ≤ toRat (Trig.sinLoRaw x) ∧
    toRat (Trig.sinLoRaw x) ≤ toRat (TrigFast.sinLoBracket x).2 := by
  unfold TrigFast.sinLoBracket
  by_cases h1 : (decide (x.num ≥ 0) && decide (x.den > 0) && (512 % x.den == 0)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    by_cases h2 : x.num.toNat * (512 / x.den) < TrigFast.sinBracketCache512.lo.size
    · rw [dite_eq_left h2, sinBracketCache_lo_get h2]
      have hsp := sinLoBracketCore_spec (mkNorm_den_pos ((x.num.toNat * (512 / x.den) : Nat) : Int) 512)
      have heq : toRat (Trig.sinLoRaw (Q.mkNorm ((x.num.toNat * (512 / x.den) : Nat) : Int) 512)) =
          toRat (Trig.sinLoRaw x) := by
        rw [toRat_sinLoRaw (mkNorm_den_pos _ _), toRat_sinLoRaw hx, dyadic_toRat hx h1.1.1 h1.2]
      exact ⟨hsp.1, hsp.2.1, heq ▸ hsp.2.2.1, heq ▸ hsp.2.2.2⟩
    · rw [dite_eq_right h2]; exact sinLoBracketCore_spec hx
  · rw [ite_eq_right h1]; exact sinLoBracketCore_spec hx

theorem sinSqLoBracket_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinSqLoBracket x).1.den ∧
    0 < (TrigFast.sinSqLoBracket x).2.den ∧
    toRat (TrigFast.sinSqLoBracket x).1 ≤ toRat (Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw x))) ∧
    toRat (Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw x))) ≤ toRat (TrigFast.sinSqLoBracket x).2 := by
  unfold TrigFast.sinSqLoBracket
  have h0d : 0 < Q.zero.den := by decide
  by_cases h1 : (decide (x.num ≥ 0) && decide (x.den > 0) && (512 % x.den == 0)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    by_cases h2 : x.num.toNat * (512 / x.den) < TrigFast.sinBracketCache512.sqLo.size
    · rw [dite_eq_left h2, sinBracketCache_sqLo_get h2]
      set qd := Q.mkNorm ((x.num.toNat * (512 / x.den) : Nat) : Int) 512
      have hqd : 0 < qd.den := mkNorm_den_pos _ _
      have hb := sinLoBracketCore_spec hqd
      have hsp := sinSqBracketCore_spec hb.1 hb.2.1 (sinLoRaw_den_pos hqd) hb.2.2.1 hb.2.2.2
      have heq : toRat (Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw qd))) =
          toRat (Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw x))) := by
        rw [toRat_sqRaw (max_den_pos h0d (sinLoRaw_den_pos hqd)),
            toRat_sqRaw (max_den_pos h0d (sinLoRaw_den_pos hx)),
            toRat_max h0d (sinLoRaw_den_pos hqd), toRat_max h0d (sinLoRaw_den_pos hx),
            toRat_sinLoRaw hqd, toRat_sinLoRaw hx, dyadic_toRat hx h1.1.1 h1.2]
      exact ⟨hsp.1, hsp.2.1, heq ▸ hsp.2.2.1, heq ▸ hsp.2.2.2⟩
    · rw [dite_eq_right h2]
      have hb := sinLoBracketCore_spec hx
      exact sinSqBracketCore_spec hb.1 hb.2.1 (sinLoRaw_den_pos hx) hb.2.2.1 hb.2.2.2
  · rw [ite_eq_right h1]
    have hb := sinLoBracketCore_spec hx
    exact sinSqBracketCore_spec hb.1 hb.2.1 (sinLoRaw_den_pos hx) hb.2.2.1 hb.2.2.2

theorem sinSqHiBracket_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinSqHiBracket x).1.den ∧
    0 < (TrigFast.sinSqHiBracket x).2.den ∧
    toRat (TrigFast.sinSqHiBracket x).1 ≤ toRat (Q.sqRaw (Trig.sinHiRaw x)) ∧
    toRat (Q.sqRaw (Trig.sinHiRaw x)) ≤ toRat (TrigFast.sinSqHiBracket x).2 := by
  unfold TrigFast.sinSqHiBracket
  by_cases h1 : (decide (x.num ≥ 0) && decide (x.den > 0) && (512 % x.den == 0)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    by_cases h2 : x.num.toNat * (512 / x.den) < TrigFast.sinBracketCache512.sqHi.size
    · rw [dite_eq_left h2, sinBracketCache_sqHi_get h2]
      set qd := Q.mkNorm ((x.num.toNat * (512 / x.den) : Nat) : Int) 512
      have hqd : 0 < qd.den := mkNorm_den_pos _ _
      have hsp := sinSqHiBracketCore_spec hqd
      have heq : toRat (Q.sqRaw (Trig.sinHiRaw qd)) = toRat (Q.sqRaw (Trig.sinHiRaw x)) := by
        rw [toRat_sqRaw (sinHiRaw_den_pos hqd), toRat_sqRaw (sinHiRaw_den_pos hx),
            toRat_sinHiRaw hqd, toRat_sinHiRaw hx, dyadic_toRat hx h1.1.1 h1.2]
      exact ⟨hsp.1, hsp.2.1, heq ▸ hsp.2.2.1, heq ▸ hsp.2.2.2⟩
    · rw [dite_eq_right h2]; exact sinSqHiBracketCore_spec hx
  · rw [ite_eq_right h1]; exact sinSqHiBracketCore_spec hx

theorem lowerRootNat_mono {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) (hle : toRat a ≤ toRat b) :
    Trig.lowerRootNat a.num a.den ≤ Trig.lowerRootNat b.num b.den := by
  unfold Trig.lowerRootNat
  apply Nat.sqrt_le_sqrt
  apply Int.toNat_le_toNat
  set rs : Int := (Trig.rootScale : Int)
  have haI : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr ha
  have hbI : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr hb
  have haQ : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast hb
  have hnum : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := by
    unfold toRat at hle
    rw [div_le_div_iff₀ haQ hbQ] at hle
    exact_mod_cast hle
  have hm : (a.num * (rs * rs)) * (b.den : Int) ≤ (b.num * (rs * rs)) * (a.den : Int) := by
    have hrs : 0 ≤ rs * rs := mul_self_nonneg rs
    calc
      (a.num * (rs * rs)) * (b.den : Int) = (a.num * (b.den : Int)) * (rs * rs) := by ring
      _ ≤ (b.num * (a.den : Int)) * (rs * rs) := mul_le_mul_of_nonneg_right hnum hrs
      _ = (b.num * (rs * rs)) * (a.den : Int) := by ring
  have hL := Int.ediv_mul_le (a.num * (rs * rs)) (ne_of_gt haI)
  have hR1 := Int.emod_add_mul_ediv (b.num * (rs * rs)) (b.den : Int)
  have hR2 := Int.emod_lt_of_pos (b.num * (rs * rs)) hbI
  have hLt : ((a.num * (rs * rs)) / (a.den : Int)) * ((a.den : Int) * (b.den : Int)) <
      ((b.num * (rs * rs)) / (b.den : Int) + 1) * ((a.den : Int) * (b.den : Int)) := by
    nlinarith
  have habI : 0 < (a.den : Int) * (b.den : Int) := mul_pos haI hbI
  nlinarith

theorem validBandFast_mono {v1 v2 : Interval.Band}
    (hv1 : ValidBand v1) (hv2 : ValidBand v2)
    (hcu : v1.cu = v2.cu) (hcLo : v1.cLo = v2.cLo) (hcHi : v1.cHi = v2.cHi)
    (haLo : v1.aLo = v2.aLo) (haHi : v1.aHi = v2.aHi)
    (hlo : toRat v1.loSq ≤ toRat v2.loSq) (hhi : toRat v2.hiSq ≤ toRat v1.hiSq)
    (hok : TrigFast.validBandFast v1 = true) :
    TrigFast.validBandFast v2 = true := by
  unfold TrigFast.validBandFast at hok ⊢
  have h1d : 0 < Q.one.den := by decide
  by_cases hdom1 : (Q.le Q.zero v1.cu && Q.le v1.hiSq (Q.sqRaw v1.cu) &&
      Q.le Q.zero v1.cLo && Q.le v1.cLo Q.one && Q.le Q.zero v1.cHi &&
      Q.le (Q.sqRaw v1.cLo) (Q.subRaw Q.one (Q.div4Raw v1.hiSq)) &&
      Q.le (Q.subRaw Q.one (Q.div4Raw v1.loSq)) (Q.sqRaw v1.cHi) &&
      Q.le Q.zero v1.aLo && Q.le v1.aLo ⟨3, 1⟩ &&
      Q.le Q.zero v1.aHi && Q.le v1.aHi ⟨3, 1⟩) = false
  · simp [hdom1] at hok
  · have hdom1T : (Q.le Q.zero v1.cu && Q.le v1.hiSq (Q.sqRaw v1.cu) &&
        Q.le Q.zero v1.cLo && Q.le v1.cLo Q.one && Q.le Q.zero v1.cHi &&
        Q.le (Q.sqRaw v1.cLo) (Q.subRaw Q.one (Q.div4Raw v1.hiSq)) &&
        Q.le (Q.subRaw Q.one (Q.div4Raw v1.loSq)) (Q.sqRaw v1.cHi) &&
        Q.le Q.zero v1.aLo && Q.le v1.aLo ⟨3, 1⟩ &&
        Q.le Q.zero v1.aHi && Q.le v1.aHi ⟨3, 1⟩) = true :=
      Bool.eq_true_of_not_eq_false hdom1
    simp only [hdom1T, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true] at hdom1T
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hhiCu⟩, hcl0⟩, hcl1⟩, hch0⟩, hclSq⟩, hchSq⟩, haL0⟩, haL3⟩, haH0⟩, haH3⟩ := hdom1T
    have hhiCu2 : Q.le v2.hiSq (Q.sqRaw v2.cu) = true := by
      rw [q_le_iff hv2.2.1 (sqRaw_den_pos hv2.2.2.1), ← hcu]
      exact le_trans hhi ((q_le_iff hv1.2.1 (sqRaw_den_pos hv1.2.2.1)).mp hhiCu)
    have hclSq2 : Q.le (Q.sqRaw v2.cLo) (Q.subRaw Q.one (Q.div4Raw v2.hiSq)) = true := by
      rw [q_le_iff (sqRaw_den_pos hv2.2.2.2.1) (subRaw_den_pos h1d (div4Raw_den_pos hv2.2.1)),
          toRat_subRaw h1d (div4Raw_den_pos hv2.2.1), toRat_div4Raw hv2.2.1, ← hcLo]
      have hh := (q_le_iff (sqRaw_den_pos hv1.2.2.2.1) (subRaw_den_pos h1d (div4Raw_den_pos hv1.2.1))).mp hclSq
      rw [toRat_subRaw h1d (div4Raw_den_pos hv1.2.1), toRat_div4Raw hv1.2.1] at hh
      linarith
    have hchSq2 : Q.le (Q.subRaw Q.one (Q.div4Raw v2.loSq)) (Q.sqRaw v2.cHi) = true := by
      rw [q_le_iff (subRaw_den_pos h1d (div4Raw_den_pos hv2.1)) (sqRaw_den_pos hv2.2.2.2.2.1),
          toRat_subRaw h1d (div4Raw_den_pos hv2.1), toRat_div4Raw hv2.1, ← hcHi]
      have hh := (q_le_iff (subRaw_den_pos h1d (div4Raw_den_pos hv1.1)) (sqRaw_den_pos hv1.2.2.2.2.1)).mp hchSq
      rw [toRat_subRaw h1d (div4Raw_den_pos hv1.1), toRat_div4Raw hv1.1] at hh
      linarith
    rw [← hcu] at hhiCu2
    rw [← hcLo] at hclSq2
    rw [← hcHi] at hchSq2
    have hdom2 : (!(Q.le Q.zero v2.cu && Q.le v2.hiSq (Q.sqRaw v2.cu) &&
        Q.le Q.zero v2.cLo && Q.le v2.cLo Q.one && Q.le Q.zero v2.cHi &&
        Q.le (Q.sqRaw v2.cLo) (Q.subRaw Q.one (Q.div4Raw v2.hiSq)) &&
        Q.le (Q.subRaw Q.one (Q.div4Raw v2.loSq)) (Q.sqRaw v2.cHi) &&
        Q.le Q.zero v2.aLo && Q.le v2.aLo ⟨3, 1⟩ &&
        Q.le Q.zero v2.aHi && Q.le v2.aHi ⟨3, 1⟩)) = false := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, ← hcu, ← hcLo, ← hcHi, ← haLo, ← haHi]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hhiCu2⟩, hcl0⟩, hcl1⟩, hch0⟩, hclSq2⟩, hchSq2⟩, haL0⟩, haL3⟩, haH0⟩, haH3⟩
    rw [ite_eq_right (by simp [hdom2])]
    simpa only [← hcLo, ← hcHi, ← haLo, ← haHi] using hok

theorem mul27NNLo_le {aLo aHi : Nat} {bLo bHi : Int} {a b : ℚ}
    (ha0 : 0 ≤ a) (haL : (aLo : ℚ) ≤ a * (TrigFast.S27N : ℚ)) (haH : a * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ))
    (hbL : (bLo : ℚ) ≤ b * (TrigFast.S27N : ℚ)) (_hbH : b * (TrigFast.S27N : ℚ) ≤ (bHi : ℚ)) :
    (TrigFast.mul27NNLo aLo aHi bLo bHi : ℚ) ≤ a * b * (TrigFast.S27N : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  unfold TrigFast.mul27NNLo
  dsimp only
  by_cases hneg : bLo < 0
  · rw [ite_eq_left hneg]
    rw [Int.cast_neg, Int.cast_natCast]
    rcases le_total 0 b with hb0 | hb0
    · have hrhs : 0 ≤ a * b * (TrigFast.S27N : ℚ) := mul_nonneg (mul_nonneg ha0 hb0) (le_of_lt hS27q)
      have hlhs : -(((aHi * (-bLo).toNat + TrigFast.S27N - 1) / TrigFast.S27N : Nat) : ℚ) ≤ 0 :=
        neg_nonpos.mpr (Nat.cast_nonneg _)
      linarith only [hlhs, hrhs]
    · have h1 : ((aHi : ℚ) * ((-bLo).toNat : ℚ)) ≤
          (((aHi * (-bLo).toNat + TrigFast.S27N - 1) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
        have h1' : ((aHi * (-bLo).toNat : Nat) : ℚ) ≤
            (((aHi * (-bLo).toNat + TrigFast.S27N - 1) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
          exact_mod_cast nat_div_ceil_ge (aHi * (-bLo).toNat) hS27pos
        rw [Nat.cast_mul] at h1'; exact h1'
      have hbN : ((-bLo).toNat : ℚ) = -(bLo : ℚ) := by
        have : ((-bLo).toNat : Int) = -bLo := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hbm : (-b) * (TrigFast.S27N : ℚ) ≤ (-bLo : ℚ) := by linarith only [hbL]
      have haH' : 0 ≤ (aHi : ℚ) := by exact_mod_cast Nat.zero_le aHi
      have hmb_nn : 0 ≤ (-b) * (TrigFast.S27N : ℚ) := mul_nonneg (neg_nonneg.mpr hb0) (le_of_lt hS27q)
      have hm1 : (a * (TrigFast.S27N : ℚ)) * ((-b) * (TrigFast.S27N : ℚ)) ≤ (aHi : ℚ) * ((-bLo).toNat : ℚ) := by
        rw [hbN]; exact mul_le_mul haH hbm hmb_nn haH'
      have hm_eq : (a * (TrigFast.S27N : ℚ)) * ((-b) * (TrigFast.S27N : ℚ)) = (-b * a * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
      have hchain : (-b * a * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) ≤
          (((aHi * (-bLo).toNat + TrigFast.S27N - 1) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) :=
        le_trans hm_eq.symm.le (le_trans hm1 h1)
      have hpos_le := le_of_mul_le_mul_right hchain hS27q
      linarith only [hpos_le]
  · rw [ite_eq_right hneg]
    rw [Int.cast_natCast]
    have hb0 : 0 ≤ bLo := by omega
    have hbN : (bLo.toNat : ℚ) = (bLo : ℚ) := by
      have : (bLo.toNat : Int) = bLo := Int.toNat_of_nonneg hb0
      exact_mod_cast this
    have h1 : (((aLo * bLo.toNat) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤ (aLo : ℚ) * (bLo : ℚ) := by
      have h1' : (((aLo * bLo.toNat) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤ ((aLo * bLo.toNat : Nat) : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self (aLo * bLo.toNat) TrigFast.S27N
      rw [Nat.cast_mul, hbN] at h1'; exact h1'
    have hb0q : 0 ≤ (bLo : ℚ) := by exact_mod_cast hb0
    have haS : 0 ≤ a * (TrigFast.S27N : ℚ) := mul_nonneg ha0 (le_of_lt hS27q)
    have hm : (aLo : ℚ) * (bLo : ℚ) ≤ (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) :=
      mul_le_mul haL hbL hb0q haS
    have hm_eq : (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) = (a * b * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    exact le_of_mul_le_mul_right (le_trans (le_trans h1 hm) hm_eq.le) hS27q

theorem mul27NNHi_ge {aLo aHi : Nat} {bLo bHi : Int} {a b : ℚ}
    (ha0 : 0 ≤ a) (haL : (aLo : ℚ) ≤ a * (TrigFast.S27N : ℚ)) (haH : a * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ))
    (_hbL : (bLo : ℚ) ≤ b * (TrigFast.S27N : ℚ)) (hbH : b * (TrigFast.S27N : ℚ) ≤ (bHi : ℚ)) :
    a * b * (TrigFast.S27N : ℚ) ≤ (TrigFast.mul27NNHi aLo aHi bLo bHi : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  unfold TrigFast.mul27NNHi
  dsimp only
  by_cases hneg : bHi < 0
  · rw [ite_eq_left hneg]
    rw [Int.cast_neg, Int.cast_natCast]
    have hbN : ((-bHi).toNat : ℚ) = -(bHi : ℚ) := by
      have : ((-bHi).toNat : Int) = -bHi := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have h1 : (((aLo * (-bHi).toNat) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤ (aLo : ℚ) * (-bHi : ℚ) := by
      have h1' : (((aLo * (-bHi).toNat) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤ ((aLo * (-bHi).toNat : Nat) : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self (aLo * (-bHi).toNat) TrigFast.S27N
      rw [Nat.cast_mul, hbN] at h1'; exact h1'
    have hbm : (-bHi : ℚ) ≤ (-b) * (TrigFast.S27N : ℚ) := by linarith only [hbH]
    have haS : 0 ≤ a * (TrigFast.S27N : ℚ) := mul_nonneg ha0 (le_of_lt hS27q)
    have hnb : 0 ≤ (-bHi : ℚ) := by exact_mod_cast (by omega : 0 ≤ -bHi)
    have hm : (aLo : ℚ) * (-bHi : ℚ) ≤ (a * (TrigFast.S27N : ℚ)) * ((-b) * (TrigFast.S27N : ℚ)) :=
      mul_le_mul haL hbm hnb haS
    have hm_eq : (a * (TrigFast.S27N : ℚ)) * ((-b) * (TrigFast.S27N : ℚ)) = (-b * a * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    have hpos_le := le_of_mul_le_mul_right (le_trans (le_trans h1 hm) hm_eq.le) hS27q
    linarith only [hpos_le]
  · rw [ite_eq_right hneg]
    rw [Int.cast_natCast]
    have hb0 : 0 ≤ bHi := by omega
    rcases le_total b 0 with hble | hbge
    · have hlhs : a * b * (TrigFast.S27N : ℚ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha0 hble) (le_of_lt hS27q)
      have hrhs : (0 : ℚ) ≤ (((aHi * bHi.toNat) / TrigFast.S27N + 1 : Nat) : ℚ) := Nat.cast_nonneg _
      linarith only [hlhs, hrhs]
    · have hbN : (bHi.toNat : ℚ) = (bHi : ℚ) := by
        have : (bHi.toNat : Int) = bHi := Int.toNat_of_nonneg hb0
        exact_mod_cast this
      have h1 : (aHi : ℚ) * (bHi : ℚ) < (((aHi * bHi.toNat) / TrigFast.S27N + 1 : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
        have h1' : ((aHi * bHi.toNat : Nat) : ℚ) < (((aHi * bHi.toNat) / TrigFast.S27N + 1 : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
          exact_mod_cast nat_lt_div_add_one_mul (aHi * bHi.toNat) hS27pos
        rw [Nat.cast_mul, hbN] at h1'; exact h1'
      have haH' : 0 ≤ (aHi : ℚ) := by exact_mod_cast Nat.zero_le aHi
      have hbS : 0 ≤ b * (TrigFast.S27N : ℚ) := mul_nonneg hbge (le_of_lt hS27q)
      have hm : (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) ≤ (aHi : ℚ) * (bHi : ℚ) :=
        mul_le_mul haH hbH hbS haH'
      have hm_eq : (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) = (a * b * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
      have hchain : (a * b * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) < (((aHi * bHi.toNat) / TrigFast.S27N + 1 : Nat) : ℚ) * (TrigFast.S27N : ℚ) :=
        lt_of_le_of_lt (le_trans hm_eq.symm.le hm) h1
      exact le_of_lt (lt_of_mul_lt_mul_right hchain (le_of_lt hS27q))

theorem validBandFast_of_27 {L H : Q} (hL : 0 < L.den) (hH : 0 < H.den)
    (hL0 : 0 ≤ toRat L) (hL4 : toRat L ≤ 4) (hH0 : 0 ≤ toRat H)
    {cLo1 cHi2 aLo1 aLo2 aHi1 aHi2 : Nat}
    (hcLo : (cLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cLo * (TrigFast.S27N : ℚ))
    (hcHi : toRat (TrigFast.proposeBandFast L H).cHi * (TrigFast.S27N : ℚ) < (cHi2 : ℚ))
    (haLoL : (aLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ))
    (haLoH : toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ) ≤ (aLo2 : ℚ))
    (haHiL : (aHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ))
    (haHiH : toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ) ≤ (aHi2 : ℚ))
    (_haLo3 : aLo2 ≤ 3 * TrigFast.S27N) (_haHi3 : aHi2 ≤ 3 * TrigFast.S27N)
    (hok1 : (aLo2 == 0 || (cHi2 : Int) + 1 ≤ (TrigFast.cos24Int27 aLo1 aLo2).1) = true)
    (hok2 : (TrigFast.cos24Int27 aHi1 aHi2).2 + 1 ≤ (cLo1 : Int)) :
    TrigFast.validBandFast (TrigFast.proposeBandFast L H) = true := by
  set b := TrigFast.proposeBandFast L H
  obtain ⟨hbV, hbR⟩ := proposeBandFast_spec hL hH
  rw [validBandFast_eq hbV, validBand_eq hbV, hbR]
  have hS27pos : (0 : ℚ) < (TrigFast.S27N : ℚ) := by norm_num [TrigFast.S27N]
  have hrsPos : 0 < Trig.rootScale := by decide
  have hasPos : 0 < Trig.angleScale := by decide
  have hrsQ : (0 : ℚ) < (Trig.rootScale : ℚ) := by exact_mod_cast hrsPos
  have hasQ : (0 : ℚ) < (Trig.angleScale : ℚ) := by exact_mod_cast hasPos
  have hprop_bnd : ∀ (x : Q), 0 < x.den → 0 ≤ toRat x →
      let lr := toRat (Trig.lowerRoot x)
      0 ≤ lr ∧ lr ^ 2 ≤ toRat x ∧ toRat x < (lr + 1 / (Trig.rootScale : ℚ)) ^ 2 := by
    intro x hx hx0
    unfold Trig.lowerRoot
    rw [toRat_mkNorm _ _ hrsPos]
    set W := ((x.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) / (x.den : Int)).toNat
    set N := Trig.lowerRootNat x.num x.den
    have hN : N = Nat.sqrt W := rfl
    have hxdI : (0 : Int) < (x.den : Int) := Int.natCast_pos.mpr hx
    have hxdQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hx
    have hxn : 0 ≤ x.num := (q_num_nonneg_iff hx).mpr hx0
    have hW_nn : 0 ≤ (x.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) / (x.den : Int) :=
      Int.ediv_nonneg (mul_nonneg hxn (by positivity)) (le_of_lt hxdI)
    have hW_int : (W : Int) = (x.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) / (x.den : Int) :=
      Int.toNat_of_nonneg hW_nn
    have hW_le : (W : ℚ) ≤ toRat x * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) := by
      have h1 := Int.ediv_mul_le (x.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) (ne_of_gt hxdI)
      rw [← hW_int] at h1
      have h1q : (W : ℚ) * (x.den : ℚ) ≤ (x.num : ℚ) * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) := by exact_mod_cast h1
      unfold toRat; rw [div_mul_eq_mul_div, le_div_iff₀ hxdQ]; exact h1q
    have hW_lt : toRat x * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) < (W + 1 : ℚ) := by
      have h1 := Int.lt_ediv_add_one_mul_self (x.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) hxdI
      rw [← hW_int] at h1
      have h1q : (x.num : ℚ) * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) < (W + 1 : ℚ) * (x.den : ℚ) := by exact_mod_cast h1
      unfold toRat; rw [div_mul_eq_mul_div, div_lt_iff₀ hxdQ]; exact h1q
    have hN_le : (N : ℚ) ^ 2 ≤ (W : ℚ) := by
      have hsq : N * N ≤ W := Nat.sqrt_le W
      have hq : ((N * N : Nat) : ℚ) ≤ (W : ℚ) := Nat.cast_le.mpr hsq
      push_cast at hq; nlinarith only [hq]
    have hN_lt : (W : ℚ) + 1 ≤ ((N + 1 : Nat) : ℚ) ^ 2 := by
      have hsq : W + 1 ≤ (N + 1) * (N + 1) := Nat.lt_succ_sqrt W
      have hq : ((W + 1 : Nat) : ℚ) ≤ (((N + 1) * (N + 1) : Nat) : ℚ) := Nat.cast_le.mpr hsq
      push_cast at hq ⊢; nlinarith only [hq]
    refine ⟨div_nonneg (by positivity) (le_of_lt hrsQ), ?_, ?_⟩
    · rw [div_pow, div_le_iff₀ (pow_pos hrsQ 2)]
      calc (N : ℚ) ^ 2 ≤ (W : ℚ) := hN_le
        _ ≤ toRat x * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) := hW_le
        _ = toRat x * (Trig.rootScale : ℚ) ^ 2 := by ring
    · rw [← add_div, div_pow, lt_div_iff₀ (pow_pos hrsQ 2)]
      calc toRat x * (Trig.rootScale : ℚ) ^ 2
          = toRat x * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) := by ring
        _ < (W : ℚ) + 1 := hW_lt
        _ ≤ ((N + 1 : Nat) : ℚ) ^ 2 := hN_lt
        _ = ((N : ℚ) + 1) ^ 2 := by push_cast; ring
  have h1d : 0 < Q.one.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  set h := min 4 (toRat H)
  have hh0 : 0 ≤ h := le_min (by norm_num) hH0
  have hh4 : h ≤ 4 := min_le_left _ _
  have hcl_bnd := hprop_bnd (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))) (subRaw_den_pos h1d (div4Raw_den_pos (min_den_pos h4d hH))) (by
    rw [toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    change 0 ≤ 1 - h / 4; linarith)
  have hch_bnd := hprop_bnd (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))) (subRaw_den_pos h1d (div4Raw_den_pos (max_den_pos (by decide) hL))) (by
    rw [toRat_subRaw h1d (div4Raw_den_pos (max_den_pos (by decide) hL)), toRat_one, toRat_div4Raw (max_den_pos (by decide) hL), toRat_max (by decide) hL, toRat_zero]
    linarith [max_eq_right hL0])
  have hcu_bnd := hprop_bnd (Q.min ⟨4, 1⟩ H) (min_den_pos h4d hH) (by
    rw [toRat_min h4d hH, h4r]; exact le_min (by norm_num) hH0)
  have happrox_bnd : ∀ q : Q, 0 < q.den → 0 ≤ DiskCovering.N29.Lower.Classification.AnnularPrice.approx (toRat q) ∧
      DiskCovering.N29.Lower.Classification.AnnularPrice.approx (toRat q) ≤ 2 := by
    intro q hq
    rw [← toRat_approxAngle hq]
    unfold Trig.approxAngle
    split_ifs
    · rw [toRat_zero]; norm_num
    · rw [toRat_mkNorm _ _ hasPos]
      have hle2 := bisectAngle_le_hi (cNum := q.num) (cDen := q.den) (lo := 0) (hi := 2 * Trig.angleScale) (k := 42) (by decide)
      have hleQ : ((Trig.bisectAngle q.num q.den 0 (2 * Trig.angleScale) 42 : Int) : ℚ) ≤ 2 * (Trig.angleScale : ℚ) := by
        exact_mod_cast hle2
      constructor
      · positivity
      · rw [div_le_iff₀ hasQ]; linarith only [hleQ]
  have haLo_r := happrox_bnd (Q.add (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L)))) Interval.invRootScale) (add_den_pos _ _)
  have haHi_r := happrox_bnd (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H)))) (lowerRoot_den_pos _)
  set pr := DiskCovering.N29.Lower.Classification.AnnularPrice.propose (toRat L) (toRat H)
  have hpr_eq : toBand b = pr := hbR
  have hcu0 : 0 ≤ pr.cu := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have heq : toRat (Trig.lowerRoot (Q.min ⟨4, 1⟩ H)) = DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (min 4 (toRat H)) := by
      rw [toRat_lowerRoot (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    have hnn : 0 ≤ DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (min 4 (toRat H)) := heq ▸ hcu_bnd.1
    have hsc : (0 : ℚ) ≤ 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := by positivity
    linarith only [hnn, hsc]
  have hhiCu : pr.hiSq ≤ pr.cu ^ 2 := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have : toRat (Trig.lowerRoot (Q.min ⟨4, 1⟩ H)) = DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (min 4 (toRat H)) := by
      rw [toRat_lowerRoot (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    have heqR : toRat (Q.min ⟨4, 1⟩ H) = min 4 (toRat H) := by rw [toRat_min h4d hH, h4r]
    rw [← this, ← heqR]
    exact le_of_lt hcu_bnd.2.2
  have hcLo0 : 0 ≤ pr.Cℓ := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have : toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H)))) =
        DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4) := by
      rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (min_den_pos h4d hH))),
          toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    rw [← this]; exact hcl_bnd.1
  have hcLo1 : pr.Cℓ ≤ 1 := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have : toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H)))) =
        DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4) := by
      rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (min_den_pos h4d hH))),
          toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    rw [← this]
    have hsq1 : toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H)))) ^ 2 ≤ 1 := by
      have := hcl_bnd.2.1
      rw [toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r] at this
      change _ ≤ 1 - h / 4 at this
      linarith
    nlinarith [hcl_bnd.1]
  have hcHi0 : 0 ≤ pr.Cᵤ := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have : toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L)))) =
        DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - max 0 (toRat L) / 4) := by
      rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (max_den_pos (by decide) hL))),
          toRat_subRaw h1d (div4Raw_den_pos (max_den_pos (by decide) hL)), toRat_one, toRat_div4Raw (max_den_pos (by decide) hL), toRat_max (by decide) hL, toRat_zero]
    rw [← this]; linarith [hch_bnd.1, show (0 : ℚ) ≤ 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) by positivity]
  have hclSq : pr.Cℓ ^ 2 ≤ 1 - pr.hiSq / 4 := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have : toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H)))) =
        DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4) := by
      rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (min_den_pos h4d hH))),
          toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    rw [← this]
    have := hcl_bnd.2.1
    rwa [toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r] at this
  have hchSq : 1 - pr.loSq / 4 ≤ pr.Cᵤ ^ 2 := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have : toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L)))) =
        DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - max 0 (toRat L) / 4) := by
      rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (max_den_pos (by decide) hL))),
          toRat_subRaw h1d (div4Raw_den_pos (max_den_pos (by decide) hL)), toRat_one, toRat_div4Raw (max_den_pos (by decide) hL), toRat_max (by decide) hL, toRat_zero]
    rw [← this]
    have hrtEq : (Trig.rootScale : ℚ) = (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := by
      norm_num [Trig.rootScale, DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale]
    have this2 := hch_bnd.2.2
    rw [toRat_subRaw h1d (div4Raw_den_pos (max_den_pos (by decide) hL)), toRat_one, toRat_div4Raw (max_den_pos (by decide) hL), toRat_max (by decide) hL, toRat_zero, hrtEq] at this2
    exact le_of_lt this2
  have haLo0 : 0 ≤ pr.Aℓ := by dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]; exact le_max_left _ _
  have haLo3' : pr.Aℓ ≤ 3 := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have h1 := haLo_r.2
    have heq : DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - max 0 (toRat L) / 4) + 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ)) =
        DiskCovering.N29.Lower.Classification.AnnularPrice.approx (toRat (Q.add (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L)))) Interval.invRootScale)) := by
      rw [toRat_add (lowerRoot_den_pos _) (by decide : 0 < Interval.invRootScale.den),
          toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (max_den_pos (by decide) hL))),
          toRat_subRaw h1d (div4Raw_den_pos (max_den_pos (by decide) hL)), toRat_one, toRat_div4Raw (max_den_pos (by decide) hL), toRat_max (by decide) hL, toRat_zero]; rfl
    rw [heq]; exact max_le (by norm_num) (by linarith)
  have haHi0 : 0 ≤ pr.Aᵤ := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have heq : DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4)) =
        DiskCovering.N29.Lower.Classification.AnnularPrice.approx (toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))))) := by
      rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (min_den_pos h4d hH))),
          toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    rw [heq]; linarith [haHi_r.1]
  have haHi3' : pr.Aᵤ ≤ 3 := by
    dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have heq : DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4)) =
        DiskCovering.N29.Lower.Classification.AnnularPrice.approx (toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))))) := by
      rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (min_den_pos h4d hH))),
          toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r]
    rw [heq]; linarith [haHi_r.2]
  have herrEq : Exact.Interval.RationalTrig.radianError = 1 / (Trig.radianErrDen : ℚ) := by
    norm_num [Exact.Interval.RationalTrig.radianError, Trig.radianErrDen]
  have hcosLo : pr.Aℓ = 0 ∨ pr.Cᵤ ≤ (Exact.Interval.RationalTrig.cosRadianBounds pr.Aℓ).1 := by
    rw [← hpr_eq]
    dsimp [toBand]
    rcases Bool.or_eq_true_iff.mp hok1 with h0 | hle
    · left
      have haLo2z : aLo2 = 0 := beq_iff_eq.mp h0
      have : toRat b.aLo * (TrigFast.S27N : ℚ) ≤ 0 := by simpa [haLo2z] using haLoH
      have hba0 : 0 ≤ toRat b.aLo := by rwa [← hpr_eq] at haLo0
      have hle0 : toRat b.aLo * (TrigFast.S27N : ℚ) ≤ 0 * (TrigFast.S27N : ℚ) := by simpa using this
      have hle0' := le_of_mul_le_mul_right hle0 hS27pos
      linarith only [hba0, hle0']
    · by_cases ha0 : b.aLo.num = 0
      · left; exact (q_num_eq_zero_iff hbV.2.2.2.2.2.1).mp ha0
      · right
        have haPos : 0 < b.aLo.num := by
          have ha_rat : 0 ≤ toRat b.aLo := by rwa [← hpr_eq] at haLo0
          have ha_nn : 0 ≤ b.aLo.num := (q_num_nonneg_iff hbV.2.2.2.2.2.1).mpr ha_rat
          exact _root_.lt_of_le_of_ne ha_nn (Ne.symm ha0)
        have h24 := cos24Int27_spec haPos hbV.2.2.2.2.2.1
          (by
            have hle3 : toRat b.aLo ≤ 3 := by rwa [← hpr_eq] at haLo3'
            have hdn : (0 : ℚ) < (b.aLo.den : ℚ) := by exact_mod_cast hbV.2.2.2.2.2.1
            unfold toRat at hle3; rw [div_le_iff₀ hdn] at hle3; exact_mod_cast hle3)
          (by
            have hdn : (0 : ℚ) < (b.aLo.den : ℚ) := by exact_mod_cast hbV.2.2.2.2.2.1
            unfold toRat at haLoL; rw [div_mul_eq_mul_div, le_div_iff₀ hdn] at haLoL; exact haLoL)
          (by
            have hdn : (0 : ℚ) < (b.aLo.den : ℚ) := by exact_mod_cast hbV.2.2.2.2.2.1
            unfold toRat at haLoH; rw [div_mul_eq_mul_div, div_le_iff₀ hdn] at haLoH; exact haLoH)
        dsimp only at h24
        have hcos_eq : (Exact.Interval.RationalTrig.cosRadianBounds (toRat b.aLo)).1 =
            itSumQ false b.aLo.num b.aLo.den 24 - 1 / (Trig.radianErrDen : ℚ) := by
          unfold Exact.Interval.RationalTrig.cosRadianBounds Exact.Interval.RationalTrig.cosTaylor
          have h := congrArg Prod.snd (integerTaylor_ratio_eq false b.aLo hbV.2.2.2.2.2.1 24)
          simp only [Bool.false_eq_true, ite_false] at h
          rw [← h, herrEq]; rfl
        rw [hcos_eq]
        have h1 : (cHi2 : ℚ) + 1 ≤ ((TrigFast.cos24Int27 aLo1 aLo2).1 : ℚ) := by
          exact_mod_cast of_decide_eq_true hle
        have hSr : (TrigFast.S27N : ℚ) / (Trig.radianErrDen : ℚ) < 1 := by
          norm_num [TrigFast.S27N, Trig.radianErrDen]
        have hch : toRat b.cHi * (TrigFast.S27N : ℚ) + (TrigFast.S27N : ℚ) / (Trig.radianErrDen : ℚ) ≤
            itSumQ false b.aLo.num b.aLo.den 24 * (TrigFast.S27N : ℚ) := by
          linarith only [hcHi, h1, hSr, h24.1]
        have hmul : (toRat b.cHi + 1 / (Trig.radianErrDen : ℚ)) * (TrigFast.S27N : ℚ) =
            toRat b.cHi * (TrigFast.S27N : ℚ) + (TrigFast.S27N : ℚ) / (Trig.radianErrDen : ℚ) := by ring
        have hch2 : (toRat b.cHi + 1 / (Trig.radianErrDen : ℚ)) * (TrigFast.S27N : ℚ) ≤
            itSumQ false b.aLo.num b.aLo.den 24 * (TrigFast.S27N : ℚ) := by linarith only [hch, hmul]
        have hres_le := le_of_mul_le_mul_right hch2 hS27pos
        linarith only [hres_le]
  have hcosHi : (Exact.Interval.RationalTrig.cosRadianBounds pr.Aᵤ).2 ≤ pr.Cℓ := by
    rw [← hpr_eq]; dsimp [toBand]
    have haHiPos : 0 < b.aHi.num := by
      have : (1 / 100000 : ℚ) ≤ toRat b.aHi := by
        change (1 / 100000 : ℚ) ≤ (toBand b).Aᵤ
        rw [hpr_eq]
        dsimp [pr, DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
        have heq : DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4)) =
            DiskCovering.N29.Lower.Classification.AnnularPrice.approx (toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))))) := by
          rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos (min_den_pos h4d hH))),
              toRat_subRaw h1d (div4Raw_den_pos (min_den_pos h4d hH)), toRat_one, toRat_div4Raw (min_den_pos h4d hH), toRat_min h4d hH, h4r]
        rw [heq]; linarith only [haHi_r.1]
      have hdn : (0 : ℚ) < (b.aHi.den : ℚ) := by exact_mod_cast hbV.2.2.2.2.2.2
      unfold toRat at this; rw [le_div_iff₀ hdn] at this
      have hpos : (0 : ℚ) < (1 / 100000 : ℚ) * (b.aHi.den : ℚ) := mul_pos (by norm_num) hdn
      exact_mod_cast lt_of_lt_of_le hpos this
    have h24 := cos24Int27_spec haHiPos hbV.2.2.2.2.2.2
      (by
        have hle3 : toRat b.aHi ≤ 3 := by rwa [← hpr_eq] at haHi3'
        have hdn : (0 : ℚ) < (b.aHi.den : ℚ) := by exact_mod_cast hbV.2.2.2.2.2.2
        unfold toRat at hle3; rw [div_le_iff₀ hdn] at hle3; exact_mod_cast hle3)
      (by
        have hdn : (0 : ℚ) < (b.aHi.den : ℚ) := by exact_mod_cast hbV.2.2.2.2.2.2
        unfold toRat at haHiL; rw [div_mul_eq_mul_div, le_div_iff₀ hdn] at haHiL; exact haHiL)
      (by
        have hdn : (0 : ℚ) < (b.aHi.den : ℚ) := by exact_mod_cast hbV.2.2.2.2.2.2
        unfold toRat at haHiH; rw [div_mul_eq_mul_div, div_le_iff₀ hdn] at haHiH; exact haHiH)
    dsimp only at h24
    have hcos_eq : (Exact.Interval.RationalTrig.cosRadianBounds (toRat b.aHi)).2 =
        itSumQ false b.aHi.num b.aHi.den 24 + 1 / (Trig.radianErrDen : ℚ) := by
      unfold Exact.Interval.RationalTrig.cosRadianBounds Exact.Interval.RationalTrig.cosTaylor
      have h := congrArg Prod.snd (integerTaylor_ratio_eq false b.aHi hbV.2.2.2.2.2.2 24)
      simp only [Bool.false_eq_true, ite_false] at h
      rw [← h, herrEq]; rfl
    rw [hcos_eq]
    have h1 : ((TrigFast.cos24Int27 aHi1 aHi2).2 : ℚ) + 1 ≤ (cLo1 : ℚ) := by exact_mod_cast hok2
    have hSr : (TrigFast.S27N : ℚ) / (Trig.radianErrDen : ℚ) < 1 := by
      norm_num [TrigFast.S27N, Trig.radianErrDen]
    have hmul : (itSumQ false b.aHi.num b.aHi.den 24 + 1 / (Trig.radianErrDen : ℚ)) * (TrigFast.S27N : ℚ) =
        itSumQ false b.aHi.num b.aHi.den 24 * (TrigFast.S27N : ℚ) + (TrigFast.S27N : ℚ) / (Trig.radianErrDen : ℚ) := by ring
    have hch : (itSumQ false b.aHi.num b.aHi.den 24 + 1 / (Trig.radianErrDen : ℚ)) * (TrigFast.S27N : ℚ) ≤
        toRat b.cLo * (TrigFast.S27N : ℚ) := by
      linarith only [h24.2, h1, hSr, hcLo, hmul]
    exact le_of_mul_le_mul_right hch hS27pos
  unfold DiskCovering.N29.Lower.Classification.AnnularPrice.valid
  rw [decide_eq_true_eq]
  exact ⟨hcu0, hhiCu, hcLo0, hcLo1, hcHi0, hclSq, hchSq, haLo0, haLo3', haHi0, haHi3', hcosLo, hcosHi⟩

private theorem sin24_sq_bounds {aLo aHi : Nat} {x : Q}
    (hx : 0 < x.den) (hx0 : 0 ≤ x.num) (hx3 : x.num ≤ 3 * (x.den : Int)) (haHiPos : 0 < aHi)
    (haLo : (aLo : ℚ) ≤ toRat x * (TrigFast.S27N : ℚ))
    (haHi : toRat x * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ)) :
    let (sql1, sql2) := TrigFast.sin24Int27 aLo aHi
    (sql1 : ℚ) - 1 ≤ toRat (Trig.sinLoRaw x) * (TrigFast.S27N : ℚ) ∧
    toRat (Trig.sinLoRaw x) * (TrigFast.S27N : ℚ) ≤ (sql2 : ℚ) ∧
    (sql1 : ℚ) ≤ toRat (Trig.sinHiRaw x) * (TrigFast.S27N : ℚ) ∧
    toRat (Trig.sinHiRaw x) * (TrigFast.S27N : ℚ) ≤ (sql2 : ℚ) + 1 := by
  dsimp only
  have hS27pos : (0 : ℚ) < (TrigFast.S27N : ℚ) := by norm_num [TrigFast.S27N]
  have hSr : (TrigFast.S27N : ℚ) / (Trig.radianErrDen : ℚ) < 1 := by
    norm_num [TrigFast.S27N, Trig.radianErrDen]
  have hxdQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hx
  have h24 := sin24Int27_spec hx0 hx hx3 haHiPos
    (by unfold toRat at haLo; rw [div_mul_eq_mul_div, le_div_iff₀ hxdQ] at haLo; exact haLo)
    (by unfold toRat at haHi; rw [div_mul_eq_mul_div, div_le_iff₀ hxdQ] at haHi; exact haHi)
  dsimp only at h24
  have hr : ((Trig.integerTaylor true x.num x.den 24).2.1 : ℚ) /
      ((Trig.integerTaylor true x.num x.den 24).2.2 : ℚ) =
      (Exact.Interval.RationalTrig.sinTaylorState (toRat x) 24).2 := by
    have h := congrArg Prod.snd (integerTaylor_ratio_eq true x hx 24)
    simp only [ite_true] at h
    exact h
  have hloEq : toRat (Trig.sinLoRaw x) = itSumQ true x.num x.den 24 - 1 / (Trig.radianErrDen : ℚ) := by
    rw [toRat_sinLoRaw hx]
    unfold Exact.Interval.RationalTrig.sinRadianBounds Exact.Interval.RationalTrig.sinTaylor
    rw [← hr]; unfold itSumQ
    norm_num [Exact.Interval.RationalTrig.radianError, Trig.radianErrDen]
  have hhiEq : toRat (Trig.sinHiRaw x) = itSumQ true x.num x.den 24 + 1 / (Trig.radianErrDen : ℚ) := by
    rw [toRat_sinHiRaw hx]
    unfold Exact.Interval.RationalTrig.sinRadianBounds Exact.Interval.RationalTrig.sinTaylor
    rw [← hr]; unfold itSumQ
    norm_num [Exact.Interval.RationalTrig.radianError, Trig.radianErrDen]
  rw [hloEq, hhiEq, sub_mul, add_mul]
  have h1m : (1 / (Trig.radianErrDen : ℚ)) * (TrigFast.S27N : ℚ) < 1 := by
    rw [one_div_mul_eq_div]; exact hSr
  have h1m0 : 0 ≤ (1 / (Trig.radianErrDen : ℚ)) * (TrigFast.S27N : ℚ) :=
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h24_1 := h24.1
  have h24_2 := h24.2
  refine ⟨by linarith only [h24_1, h1m], by linarith only [h24_2, h1m0],
    by linarith only [h24_1, h1m0], by linarith only [h24_2, h1m]⟩

theorem zl_27_bounds {dlLo dlHi vlLo vlHi tLo1 tLo2 : Nat} {slope : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    (hC1 : VWCachedOk slope V W C1) (hT : ValidB T)
    (ht0 : 0 ≤ T.lo.num) (ht2 : tLo2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hdl : (dlLo : ℚ) ≤ toRat C1.dlSq * (TrigFast.S27N : ℚ) ∧ toRat C1.dlSq * (TrigFast.S27N : ℚ) < (dlHi : ℚ))
    (hvl : (vlLo : ℚ) ≤ toRat C1.vwLo4 * (TrigFast.S27N : ℚ) ∧ toRat C1.vwLo4 * (TrigFast.S27N : ℚ) < (vlHi : ℚ))
    (htl : (tLo1 : ℚ) ≤ toRat T.lo * (TrigFast.S27N : ℚ) ∧ toRat T.lo * (TrigFast.S27N : ℚ) < (tLo2 : ℚ))
    (hvw0 : 0 ≤ C1.vwLo4.num) :
    let (sql1, sql2) := TrigFast.sin24Int27 (tLo1 / 2) (tLo2 / 2 + 1)
    let slLo0 := if sql1 ≤ 1 then 0 else (sql1 - 1).toNat
    let slHi0 := if sql2 ≤ 0 then 0 else sql2.toNat
    let slLo := (slLo0 * slLo0) / TrigFast.S27N
    let slHi := (slHi0 * slHi0) / TrigFast.S27N + 1
    let lowLo := dlLo + (vlLo * slLo) / TrigFast.S27N
    let lowHi := dlHi + (vlHi * slHi) / TrigFast.S27N + 2
    (lowLo : ℚ) ≤ toRat (TrigFast.zlFastCached C1 T) * (TrigFast.S27N : ℚ) ∧
      toRat (TrigFast.zlFastCached C1 T) * (TrigFast.S27N : ℚ) < (lowHi : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have hsin := sinLoCached_spec (half_den_pos hT.1)
  have hhalf_nn : 0 ≤ (Q.half T.lo).num := (q_num_nonneg_iff (half_den_pos hT.1)).mpr (by
    have htq := (q_num_nonneg_iff hT.1).mp ht0
    rw [toRat_half hT.1]; linarith only [htq])
  have hhalf_lo : ((tLo1 / 2 : Nat) : ℚ) ≤ toRat (Q.half T.lo) * (TrigFast.S27N : ℚ) := by
    rw [toRat_half hT.1]
    have h1 : 2 * ((tLo1 / 2 : Nat) : ℚ) ≤ (tLo1 : ℚ) := by exact_mod_cast Nat.mul_div_le tLo1 2
    linarith only [h1, htl.1]
  have hhalf_hi : toRat (Q.half T.lo) * (TrigFast.S27N : ℚ) ≤ ((tLo2 / 2 + 1 : Nat) : ℚ) := by
    rw [toRat_half hT.1]
    have h1 : (tLo2 : ℚ) ≤ 2 * ((tLo2 / 2 + 1 : Nat) : ℚ) := by
      have : tLo2 < 2 * (tLo2 / 2 + 1) := by
        have hlt := nat_lt_div_add_one_mul tLo2 (by decide : 0 < 2)
        omega
      exact_mod_cast le_of_lt this
    linarith only [h1, htl.2]
  have hhalf_le3 : (Q.half T.lo).num ≤ 3 * ((Q.half T.lo).den : Int) := by
    have hS27_ge : 4 ≤ TrigFast.S27N := by decide
    have h1 : toRat (Q.half T.lo) * (TrigFast.S27N : ℚ) < 2 * (TrigFast.S27N : ℚ) := by
      have ht2q : ((tLo2 / 2 + 1 : Nat) : ℚ) < 2 * (TrigFast.S27N : ℚ) := by
        exact_mod_cast (by omega : tLo2 / 2 + 1 < 2 * TrigFast.S27N)
      linarith only [hhalf_hi, ht2q]
    have h2' : toRat (Q.half T.lo) < 2 := lt_of_mul_lt_mul_right h1 (le_of_lt hS27q)
    have h2 : toRat (Q.half T.lo) ≤ 3 := by linarith only [h2']
    have hdn : (0 : ℚ) < ((Q.half T.lo).den : ℚ) := by exact_mod_cast half_den_pos hT.1
    unfold toRat at h2; rw [div_le_iff₀ hdn] at h2; exact_mod_cast h2
  have hs := sin24_sq_bounds (half_den_pos hT.1) hhalf_nn hhalf_le3 (by omega) hhalf_lo hhalf_hi
  dsimp only at hs
  set sql1 := (TrigFast.sin24Int27 (tLo1 / 2) (tLo2 / 2 + 1)).1
  set sql2 := (TrigFast.sin24Int27 (tLo1 / 2) (tLo2 / 2 + 1)).2
  set slLo0 := if sql1 ≤ 1 then 0 else (sql1 - 1).toNat
  set slHi0 := if sql2 ≤ 0 then 0 else sql2.toNat
  set msin := max (0 : ℚ) (toRat (Trig.sinLoRaw (Q.half T.lo)))
  have hms_lo : (slLo0 : ℚ) ≤ msin * (TrigFast.S27N : ℚ) := by
    dsimp [slLo0]
    by_cases h1 : sql1 ≤ 1
    · rw [ite_eq_left h1, Nat.cast_zero]; exact mul_nonneg (le_max_left _ _) (le_of_lt hS27q)
    · rw [ite_eq_right h1]
      have hsub : ((sql1 - 1).toNat : ℚ) = (sql1 : ℚ) - 1 := by
        have : ((sql1 - 1).toNat : Int) = sql1 - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hsub]
      have hposS : 0 ≤ toRat (Trig.sinLoRaw (Q.half T.lo)) * (TrigFast.S27N : ℚ) := by
        have h1' : (1 : ℚ) ≤ (sql1 : ℚ) - 1 := by exact_mod_cast (by omega : 1 ≤ sql1 - 1)
        linarith only [h1', hs.1]
      have hpos : 0 ≤ toRat (Trig.sinLoRaw (Q.half T.lo)) := nonneg_of_mul_nonneg_left hposS hS27q
      have hms_eq : msin = toRat (Trig.sinLoRaw (Q.half T.lo)) := max_eq_right hpos
      rw [hms_eq]; exact hs.1
  have hms_hi : msin * (TrigFast.S27N : ℚ) ≤ (slHi0 : ℚ) := by
    dsimp [slHi0]
    by_cases h2 : sql2 ≤ 0
    · rw [ite_eq_left h2]
      have hnp : toRat (Trig.sinLoRaw (Q.half T.lo)) * (TrigFast.S27N : ℚ) ≤ 0 := by
        have hle0 : (sql2 : ℚ) ≤ 0 := by exact_mod_cast h2
        linarith only [hle0, hs.2.1]
      have hnp' : toRat (Trig.sinLoRaw (Q.half T.lo)) ≤ 0 := nonpos_of_mul_nonpos_left hnp hS27q
      have hms_eq : msin = 0 := max_eq_left hnp'
      rw [hms_eq, zero_mul, Nat.cast_zero]
    · rw [ite_eq_right h2]
      have hsub : (sql2.toNat : ℚ) = (sql2 : ℚ) := by
        have : (sql2.toNat : Int) = sql2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hsub, max_mul_of_nonneg _ _ (le_of_lt hS27q)]
      exact max_le (by exact_mod_cast (by omega : 0 ≤ sql2)) hs.2.1
  have hsl_lo : ((slLo0 * slLo0 / TrigFast.S27N : Nat) : ℚ) ≤ msin ^ 2 * (TrigFast.S27N : ℚ) := by
    have h1 : ((slLo0 * slLo0 / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤ (slLo0 : ℚ) * (slLo0 : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (slLo0 * slLo0) TrigFast.S27N
    have hm1 : (slLo0 : ℚ) * (slLo0 : ℚ) ≤ (msin * (TrigFast.S27N : ℚ)) * (msin * (TrigFast.S27N : ℚ)) :=
      mul_le_mul hms_lo hms_lo (by positivity) (by positivity)
    have hm_eq : (msin * (TrigFast.S27N : ℚ)) * (msin * (TrigFast.S27N : ℚ)) = (msin ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    exact le_of_mul_le_mul_right (le_trans h1 (le_trans hm1 hm_eq.le)) hS27q
  have hsl_hi : msin ^ 2 * (TrigFast.S27N : ℚ) < (((slHi0 * slHi0 / TrigFast.S27N + 1 : Nat) : ℚ)) := by
    have h1 : (slHi0 : ℚ) * (slHi0 : ℚ) < (((slHi0 * slHi0 / TrigFast.S27N + 1 : Nat) : ℚ)) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast nat_lt_div_add_one_mul (slHi0 * slHi0) hS27pos
    have hm1 : (msin * (TrigFast.S27N : ℚ)) * (msin * (TrigFast.S27N : ℚ)) ≤ (slHi0 : ℚ) * (slHi0 : ℚ) :=
      mul_le_mul hms_hi hms_hi (by positivity) (by exact_mod_cast Nat.zero_le slHi0)
    have hm_eq : (msin * (TrigFast.S27N : ℚ)) * (msin * (TrigFast.S27N : ℚ)) = (msin ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hm_eq.symm.le hm1) h1) (le_of_lt hS27q)
  have hsinSq := sinSqLoCached_spec (half_den_pos hT.1)
  have hzl_eq : toRat (TrigFast.zlFastCached C1 T) = toRat C1.dlSq + toRat C1.vwLo4 * msin ^ 2 := by
    unfold TrigFast.zlFastCached
    have h0d : 0 < Q.zero.den := by decide
    rw [toRat_addRaw hC1.dlSq_den (mulRaw_den_pos hC1.vwLo4_den hsinSq.1),
        toRat_mulRaw hC1.vwLo4_den hsinSq.1, hsinSq.2,
        toRat_sqRaw (max_den_pos h0d (sinLoRaw_den_pos (half_den_pos hT.1))),
        toRat_max h0d (sinLoRaw_den_pos (half_den_pos hT.1)), toRat_zero]
  have hvwQ : 0 ≤ toRat C1.vwLo4 := (q_num_nonneg_iff hC1.vwLo4_den).mp hvw0
  rw [hzl_eq, add_mul]
  dsimp only
  constructor
  · have hdiv1 : ((vlLo * ((slLo0 * slLo0) / TrigFast.S27N) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤
        (vlLo : ℚ) * ((slLo0 * slLo0 / TrigFast.S27N : Nat) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (vlLo * ((slLo0 * slLo0) / TrigFast.S27N)) TrigFast.S27N
    have hm : (vlLo : ℚ) * ((slLo0 * slLo0 / TrigFast.S27N : Nat) : ℚ) ≤
        (toRat C1.vwLo4 * (TrigFast.S27N : ℚ)) * (msin ^ 2 * (TrigFast.S27N : ℚ)) :=
      mul_le_mul hvl.1 hsl_lo (by positivity) (by positivity)
    have hm_eq : (toRat C1.vwLo4 * (TrigFast.S27N : ℚ)) * (msin ^ 2 * (TrigFast.S27N : ℚ)) =
        (toRat C1.vwLo4 * msin ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    have hlt1 : ((vlLo * ((slLo0 * slLo0) / TrigFast.S27N) / TrigFast.S27N : Nat) : ℚ) ≤
        toRat C1.vwLo4 * msin ^ 2 * (TrigFast.S27N : ℚ) :=
      le_of_mul_le_mul_right (le_trans hdiv1 (le_trans hm hm_eq.le)) hS27q
    push_cast; linarith only [hdl.1, hlt1]
  · have hdiv1 : (vlHi : ℚ) * ((slHi0 * slHi0 / TrigFast.S27N + 1 : Nat) : ℚ) <
        ((vlHi * (slHi0 * slHi0 / TrigFast.S27N + 1) / TrigFast.S27N + 1 : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast nat_lt_div_add_one_mul (vlHi * (slHi0 * slHi0 / TrigFast.S27N + 1)) hS27pos
    have hm : (toRat C1.vwLo4 * (TrigFast.S27N : ℚ)) * (msin ^ 2 * (TrigFast.S27N : ℚ)) <
        (vlHi : ℚ) * ((slHi0 * slHi0 / TrigFast.S27N + 1 : Nat) : ℚ) := by
      have hvlHi_pos : (0 : ℚ) < (vlHi : ℚ) := lt_of_le_of_lt (mul_nonneg hvwQ (le_of_lt hS27q)) hvl.2
      exact mul_lt_mul' (le_of_lt hvl.2) hsl_hi (by positivity) hvlHi_pos
    have hm_eq : (toRat C1.vwLo4 * (TrigFast.S27N : ℚ)) * (msin ^ 2 * (TrigFast.S27N : ℚ)) =
        (toRat C1.vwLo4 * msin ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    have hlt1 : toRat C1.vwLo4 * msin ^ 2 * (TrigFast.S27N : ℚ) <
        ((vlHi * (slHi0 * slHi0 / TrigFast.S27N + 1) / TrigFast.S27N + 1 : Nat) : ℚ) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hm_eq.symm.le (lt_trans hm hdiv1)) (le_of_lt hS27q)
    push_cast at hlt1 ⊢; linarith only [hdl.2, hlt1]

theorem zu_27_bounds {duLo duHi vhLo vhHi tHi1 tHi2 : Nat} {slope : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    (hC1 : VWCachedOk slope V W C1) (hT : ValidB T)
    (ht0 : 0 ≤ T.hi.num) (ht2 : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hdu : (duLo : ℚ) ≤ toRat C1.duSq * (TrigFast.S27N : ℚ) ∧ toRat C1.duSq * (TrigFast.S27N : ℚ) < (duHi : ℚ))
    (hvh : (vhLo : ℚ) ≤ toRat C1.vwHi4 * (TrigFast.S27N : ℚ) ∧ toRat C1.vwHi4 * (TrigFast.S27N : ℚ) < (vhHi : ℚ))
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hvw0 : 0 ≤ C1.vwHi4.num) :
    let (sqh1, sqh2) := TrigFast.sin24Int27 (tHi1 / 2) (tHi2 / 2 + 1)
    let shLo0 := if sqh1 ≤ 0 then 0 else sqh1.toNat
    let shHi0 := if sqh2 < 0 then 0 else sqh2.toNat + 1
    let shLo := (shLo0 * shLo0) / TrigFast.S27N
    let shHi := (shHi0 * shHi0) / TrigFast.S27N + 1
    let hiLo := duLo + (vhLo * shLo) / TrigFast.S27N
    let hiHi := duHi + (vhHi * shHi) / TrigFast.S27N + 2
    (hiLo : ℚ) ≤ toRat (TrigFast.zuFastCached C1 T) * (TrigFast.S27N : ℚ) ∧
      toRat (TrigFast.zuFastCached C1 T) * (TrigFast.S27N : ℚ) < (hiHi : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have hsin := sinSqHiCached_spec (half_den_pos hT.2)
  have hhalf_nn : 0 ≤ (Q.half T.hi).num := (q_num_nonneg_iff (half_den_pos hT.2)).mpr (by
    have htq := (q_num_nonneg_iff hT.2).mp ht0
    rw [toRat_half hT.2]; linarith only [htq])
  have hhalf_lo : ((tHi1 / 2 : Nat) : ℚ) ≤ toRat (Q.half T.hi) * (TrigFast.S27N : ℚ) := by
    rw [toRat_half hT.2]
    have h1 : 2 * ((tHi1 / 2 : Nat) : ℚ) ≤ (tHi1 : ℚ) := by exact_mod_cast Nat.mul_div_le tHi1 2
    linarith only [h1, hth.1]
  have hhalf_hi : toRat (Q.half T.hi) * (TrigFast.S27N : ℚ) ≤ ((tHi2 / 2 + 1 : Nat) : ℚ) := by
    rw [toRat_half hT.2]
    have h1 : (tHi2 : ℚ) ≤ 2 * ((tHi2 / 2 + 1 : Nat) : ℚ) := by
      have : tHi2 < 2 * (tHi2 / 2 + 1) := by omega
      exact_mod_cast le_of_lt this
    linarith only [h1, hth.2]
  have hhalf_le3 : (Q.half T.hi).num ≤ 3 * ((Q.half T.hi).den : Int) := by
    have hS27_ge : 4 ≤ TrigFast.S27N := by decide
    have h1 : toRat (Q.half T.hi) * (TrigFast.S27N : ℚ) < 2 * (TrigFast.S27N : ℚ) := by
      have ht2q : ((tHi2 / 2 + 1 : Nat) : ℚ) < 2 * (TrigFast.S27N : ℚ) := by
        exact_mod_cast (by omega : tHi2 / 2 + 1 < 2 * TrigFast.S27N)
      linarith only [hhalf_hi, ht2q]
    have h2' : toRat (Q.half T.hi) < 2 := lt_of_mul_lt_mul_right h1 (le_of_lt hS27q)
    have h2 : toRat (Q.half T.hi) ≤ 3 := by linarith only [h2']
    have hdn : (0 : ℚ) < ((Q.half T.hi).den : ℚ) := by exact_mod_cast half_den_pos hT.2
    unfold toRat at h2; rw [div_le_iff₀ hdn] at h2; exact_mod_cast h2
  have hs := sin24_sq_bounds (half_den_pos hT.2) hhalf_nn hhalf_le3 (by omega) hhalf_lo hhalf_hi
  dsimp only at hs
  set sqh1 := (TrigFast.sin24Int27 (tHi1 / 2) (tHi2 / 2 + 1)).1
  set sqh2 := (TrigFast.sin24Int27 (tHi1 / 2) (tHi2 / 2 + 1)).2
  set shLo0 := if sqh1 ≤ 0 then 0 else sqh1.toNat
  set shHi0 := if sqh2 < 0 then 0 else sqh2.toNat + 1
  have hge_it : 0 ≤ itSumQ true (Q.half T.hi).num (Q.half T.hi).den 24 := by
    by_cases hx0 : (Q.half T.hi).num = 0
    · have : itSumQ true 0 (Q.half T.hi).den 24 = 0 := by
        have : ∀ k, (Trig.integerTaylor true 0 (Q.half T.hi).den k).1 = 0 ∧
            (Trig.integerTaylor true 0 (Q.half T.hi).den k).2.1 = 0 := by
          intro k; induction k with | zero => simp [Trig.integerTaylor] | succ k ih => simp [Trig.integerTaylor, ih.1, ih.2]
        unfold itSumQ; rw [(this 24).2]; simp
      rw [hx0, this]
    · have hxPos : 0 < (Q.half T.hi).num := by omega
      have hxd := half_den_pos hT.2
      have h10 := itSumQ_between true hxd hhalf_nn hhalf_le3 (m := 2) (j := 11) (by decide) (by decide)
      rw [show 2 + 2 * 11 = 24 by decide] at h10
      have hxdQ : (0 : ℚ) < ((Q.half T.hi).den : ℚ) := by exact_mod_cast hxd
      set xq := ((Q.half T.hi).num : ℚ) / ((Q.half T.hi).den : ℚ)
      have hxq0 : 0 ≤ xq := div_nonneg (by exact_mod_cast hhalf_nn) (le_of_lt hxdQ)
      have hxq3 : xq ≤ 3 := by dsimp [xq]; rw [div_le_iff₀ hxdQ]; exact_mod_cast hhalf_le3
      have hs0 : itSumQ true (Q.half T.hi).num (Q.half T.hi).den 0 = xq ∧
          itTermQ true (Q.half T.hi).num (Q.half T.hi).den 0 = xq := by
        unfold itSumQ itTermQ Trig.integerTaylor; simp [xq]
      have hs1 : itSumQ true (Q.half T.hi).num (Q.half T.hi).den 1 = xq - xq ^ 3 / 6 ∧
          itTermQ true (Q.half T.hi).num (Q.half T.hi).den 1 = -xq ^ 3 / 6 := by
        rw [itSumQ_succ true _ hxd 0, itTermQ_succ true _ hxd 0, hs0.1, hs0.2]
        have hf0 : (Trig.taylorFactor true 0 : ℚ) = 6 := by unfold Trig.taylorFactor; simp
        rw [hf0]; constructor <;> ring
      have hs2 : itSumQ true (Q.half T.hi).num (Q.half T.hi).den 2 = xq - xq ^ 3 / 6 + xq ^ 5 / 120 ∧
          itTermQ true (Q.half T.hi).num (Q.half T.hi).den 2 = xq ^ 5 / 120 := by
        rw [itSumQ_succ true _ hxd 1, itTermQ_succ true _ hxd 1, hs1.1, hs1.2]
        have hf1 : (Trig.taylorFactor true 1 : ℚ) = 20 := by unfold Trig.taylorFactor; simp
        rw [hf1]; constructor <;> ring
      have hs3 : itSumQ true (Q.half T.hi).num (Q.half T.hi).den 3 = xq - xq ^ 3 / 6 + xq ^ 5 / 120 - xq ^ 7 / 5040 := by
        rw [itSumQ_succ true _ hxd 2, itTermQ_succ true _ hxd 2, hs2.1, hs2.2]
        have hf2 : (Trig.taylorFactor true 2 : ℚ) = 42 := by unfold Trig.taylorFactor; simp
        rw [hf2]; ring
      have hs3_ge : 0 ≤ itSumQ true (Q.half T.hi).num (Q.half T.hi).den 3 := by
        rw [hs3]
        have hsq9 : xq ^ 2 ≤ 9 := by nlinarith only [hxq0, hxq3]
        have hfact : xq - xq ^ 3 / 6 + xq ^ 5 / 120 - xq ^ 7 / 5040 =
            xq * ((9 - xq ^ 2) * ((16 - xq ^ 2) ^ 2 + (287 - xq ^ 2)) + 153) / 5040 := by ring
        rw [hfact]
        have h1 : 0 ≤ 9 - xq ^ 2 := by linarith only [hsq9]
        have h2 : 0 ≤ 287 - xq ^ 2 := by linarith only [hsq9]
        positivity
      linarith only [hs3_ge, h10.1]
  have hsinHi_nn : 0 ≤ toRat (Trig.sinHiRaw (Q.half T.hi)) := by
    rw [toRat_sinHiRaw (half_den_pos hT.2)]
    unfold Exact.Interval.RationalTrig.sinRadianBounds Exact.Interval.RationalTrig.sinTaylor
    have h := congrArg Prod.snd (integerTaylor_ratio_eq true (Q.half T.hi) (half_den_pos hT.2) 24)
    simp only [ite_true] at h
    have hrat_eq : (Exact.Interval.RationalTrig.sinTaylorState (toRat (Q.half T.hi)) 24).2 =
        itSumQ true (Q.half T.hi).num (Q.half T.hi).den 24 := h.symm
    rw [hrat_eq]
    have hrad0 : (0 : ℚ) ≤ Exact.Interval.RationalTrig.radianError := by norm_num [Exact.Interval.RationalTrig.radianError]
    linarith only [hge_it, hrad0]
  set sh := toRat (Trig.sinHiRaw (Q.half T.hi))
  have hsh_lo : (shLo0 : ℚ) ≤ sh * (TrigFast.S27N : ℚ) := by
    dsimp [shLo0]
    by_cases h1 : sqh1 ≤ 0
    · rw [ite_eq_left h1, Nat.cast_zero]; exact mul_nonneg hsinHi_nn (le_of_lt hS27q)
    · rw [ite_eq_right h1]
      have hsub : (sqh1.toNat : ℚ) = (sqh1 : ℚ) := by
        have : (sqh1.toNat : Int) = sqh1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hsub]; exact hs.2.2.1
  have hsh_hi : sh * (TrigFast.S27N : ℚ) ≤ (shHi0 : ℚ) := by
    dsimp [shHi0]
    by_cases h2 : sqh2 < 0
    · rw [ite_eq_left h2]
      exfalso
      have hpos_str : 0 < sh := by
        dsimp [sh]
        rw [show toRat (Trig.sinHiRaw (Q.half T.hi)) =
            itSumQ true (Q.half T.hi).num (Q.half T.hi).den 24 + Exact.Interval.RationalTrig.radianError from by
          rw [toRat_sinHiRaw (half_den_pos hT.2)]; unfold Exact.Interval.RationalTrig.sinRadianBounds Exact.Interval.RationalTrig.sinTaylor
          have h := congrArg Prod.snd (integerTaylor_ratio_eq true (Q.half T.hi) (half_den_pos hT.2) 24)
          simp only [ite_true] at h; rw [← h]; rfl]
        have hradPos : 0 < Exact.Interval.RationalTrig.radianError := by norm_num [Exact.Interval.RationalTrig.radianError]
        linarith only [hge_it, hradPos]
      have hmulP := mul_pos hpos_str hS27q
      have hle0 : (sqh2 : ℚ) + 1 ≤ 0 := by exact_mod_cast (by omega : sqh2 + 1 ≤ 0)
      linarith only [hs.2.2.2, hle0, hmulP]
    · rw [ite_eq_right h2]
      have hsub1 : ((sqh2.toNat + 1 : Nat) : ℚ) = (sqh2 : ℚ) + 1 := by
        have : (sqh2.toNat : Int) = sqh2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (· + (1 : Int)) this
      rw [hsub1]; exact hs.2.2.2
  have hsl_lo : ((shLo0 * shLo0 / TrigFast.S27N : Nat) : ℚ) ≤ sh ^ 2 * (TrigFast.S27N : ℚ) := by
    have h1 : ((shLo0 * shLo0 / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤ (shLo0 : ℚ) * (shLo0 : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (shLo0 * shLo0) TrigFast.S27N
    have hm1 : (shLo0 : ℚ) * (shLo0 : ℚ) ≤ (sh * (TrigFast.S27N : ℚ)) * (sh * (TrigFast.S27N : ℚ)) :=
      mul_le_mul hsh_lo hsh_lo (by positivity) (by positivity)
    have hm_eq : (sh * (TrigFast.S27N : ℚ)) * (sh * (TrigFast.S27N : ℚ)) = (sh ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    exact le_of_mul_le_mul_right (le_trans h1 (le_trans hm1 hm_eq.le)) hS27q
  have hsl_hi : sh ^ 2 * (TrigFast.S27N : ℚ) < (((shHi0 * shHi0 / TrigFast.S27N + 1 : Nat) : ℚ)) := by
    have h1 : (shHi0 : ℚ) * (shHi0 : ℚ) < (((shHi0 * shHi0 / TrigFast.S27N + 1 : Nat) : ℚ)) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast nat_lt_div_add_one_mul (shHi0 * shHi0) hS27pos
    have hm1 : (sh * (TrigFast.S27N : ℚ)) * (sh * (TrigFast.S27N : ℚ)) ≤ (shHi0 : ℚ) * (shHi0 : ℚ) :=
      mul_le_mul hsh_hi hsh_hi (by positivity) (by exact_mod_cast Nat.zero_le shHi0)
    have hm_eq : (sh * (TrigFast.S27N : ℚ)) * (sh * (TrigFast.S27N : ℚ)) = (sh ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hm_eq.symm.le hm1) h1) (le_of_lt hS27q)
  have hzu_eq : toRat (TrigFast.zuFastCached C1 T) = toRat C1.duSq + toRat C1.vwHi4 * sh ^ 2 := by
    unfold TrigFast.zuFastCached
    rw [toRat_addRaw hC1.duSq_den (mulRaw_den_pos hC1.vwHi4_den hsin.1),
        toRat_mulRaw hC1.vwHi4_den hsin.1, hsin.2, toRat_sqRaw (sinHiRaw_den_pos (half_den_pos hT.2))]
  have hvwQ : 0 ≤ toRat C1.vwHi4 := (q_num_nonneg_iff hC1.vwHi4_den).mp hvw0
  rw [hzu_eq, add_mul]
  dsimp only
  constructor
  · have hdiv1 : ((vhLo * ((shLo0 * shLo0) / TrigFast.S27N) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤
        (vhLo : ℚ) * ((shLo0 * shLo0 / TrigFast.S27N : Nat) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (vhLo * ((shLo0 * shLo0) / TrigFast.S27N)) TrigFast.S27N
    have hm : (vhLo : ℚ) * ((shLo0 * shLo0 / TrigFast.S27N : Nat) : ℚ) ≤
        (toRat C1.vwHi4 * (TrigFast.S27N : ℚ)) * (sh ^ 2 * (TrigFast.S27N : ℚ)) :=
      mul_le_mul hvh.1 hsl_lo (by positivity) (by positivity)
    have hm_eq : (toRat C1.vwHi4 * (TrigFast.S27N : ℚ)) * (sh ^ 2 * (TrigFast.S27N : ℚ)) =
        (toRat C1.vwHi4 * sh ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    have hlt1 : ((vhLo * ((shLo0 * shLo0) / TrigFast.S27N) / TrigFast.S27N : Nat) : ℚ) ≤
        toRat C1.vwHi4 * sh ^ 2 * (TrigFast.S27N : ℚ) :=
      le_of_mul_le_mul_right (le_trans hdiv1 (le_trans hm hm_eq.le)) hS27q
    push_cast; linarith only [hdu.1, hlt1]
  · have hdiv1 : (vhHi : ℚ) * ((shHi0 * shHi0 / TrigFast.S27N + 1 : Nat) : ℚ) <
        ((vhHi * (shHi0 * shHi0 / TrigFast.S27N + 1) / TrigFast.S27N + 1 : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast nat_lt_div_add_one_mul (vhHi * (shHi0 * shHi0 / TrigFast.S27N + 1)) hS27pos
    have hm : (toRat C1.vwHi4 * (TrigFast.S27N : ℚ)) * (sh ^ 2 * (TrigFast.S27N : ℚ)) <
        (vhHi : ℚ) * ((shHi0 * shHi0 / TrigFast.S27N + 1 : Nat) : ℚ) := by
      have hvhHi_pos : (0 : ℚ) < (vhHi : ℚ) := lt_of_le_of_lt (mul_nonneg hvwQ (le_of_lt hS27q)) hvh.2
      exact mul_lt_mul' (le_of_lt hvh.2) hsl_hi (by positivity) hvhHi_pos
    have hm_eq : (toRat C1.vwHi4 * (TrigFast.S27N : ℚ)) * (sh ^ 2 * (TrigFast.S27N : ℚ)) =
        (toRat C1.vwHi4 * sh ^ 2 * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    have hlt1 : toRat C1.vwHi4 * sh ^ 2 * (TrigFast.S27N : ℚ) <
        ((vhHi * (shHi0 * shHi0 / TrigFast.S27N + 1) / TrigFast.S27N + 1 : Nat) : ℚ) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hm_eq.symm.le (lt_trans hm hdiv1)) (le_of_lt hS27q)
    push_cast at hlt1 ⊢; linarith only [hdu.2, hlt1]

theorem basePrice_27_bounds {tHi1 tHi2 : Nat} {slope : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    (hC1 : VWCachedOk slope V W C1) (hT : ValidB T) (_hTle : toRat T.lo ≤ toRat T.hi)
    (ht0 : 0 ≤ T.hi.num) (ht2 : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hvw0 : 0 ≤ C1.vwLoHalf.num) :
    let (stLo, stHi) := TrigFast.sin24Int27 tHi1 tHi2
    let sp := Bounds.scaleLoRaw T C1.cSlope
    let (sp1, sp2) := TrigFast.qTo27 sp
    let (vwH1, vwH2) := TrigFast.qTo27Nat C1.vwLoHalf
    let dLo : Int := stLo - 1 - (tHi2 : Int)
    let dHi : Int := stHi - (tHi1 : Int)
    let bpLo : Int := sp1 + TrigFast.mul27NNLo vwH1 vwH2 dLo dHi
    let bpHi : Int := sp2 + TrigFast.mul27NNHi vwH1 vwH2 dLo dHi
    (bpLo : ℚ) ≤ toRat (TrigFast.basePriceFastCached C1 T) * (TrigFast.S27N : ℚ) ∧
      toRat (TrigFast.basePriceFastCached C1 T) * (TrigFast.S27N : ℚ) ≤ (bpHi : ℚ) := by
  have hS27pos : (0 : ℚ) < (TrigFast.S27N : ℚ) := by norm_num [TrigFast.S27N]
  have hsin := sinLoCached_spec hT.2
  have ht_le3 : T.hi.num ≤ 3 * (T.hi.den : Int) := by
    have h1 : toRat T.hi * (TrigFast.S27N : ℚ) < 2 * (TrigFast.S27N : ℚ) := by
      have h32 : (3 * TrigFast.S27N) / 2 + 1 ≤ 2 * TrigFast.S27N := by decide
      have : (tHi2 : ℚ) ≤ 2 * (TrigFast.S27N : ℚ) := by
        exact_mod_cast (by omega : tHi2 ≤ 2 * TrigFast.S27N)
      linarith only [hth.2, this]
    have h2' : toRat T.hi < 2 := lt_of_mul_lt_mul_right h1 (le_of_lt hS27pos)
    have h2 : toRat T.hi ≤ 3 := by linarith only [h2']
    have hdn : (0 : ℚ) < (T.hi.den : ℚ) := by exact_mod_cast hT.2
    unfold toRat at h2; rw [div_le_iff₀ hdn] at h2; exact_mod_cast h2
  have ht2_pos : 0 < tHi2 := by
    have h1 : 0 ≤ toRat T.hi * (TrigFast.S27N : ℚ) := mul_nonneg ((q_num_nonneg_iff hT.2).mp ht0) (le_of_lt hS27pos)
    have h2 : (0 : ℚ) < (tHi2 : ℚ) := lt_of_le_of_lt h1 hth.2
    exact_mod_cast h2
  have hs := sin24_sq_bounds hT.2 ht0 ht_le3 ht2_pos hth.1 (le_of_lt hth.2)
  dsimp only at hs
  set stLo := (TrigFast.sin24Int27 tHi1 tHi2).1
  set stHi := (TrigFast.sin24Int27 tHi1 tHi2).2
  set sp := Bounds.scaleLoRaw T C1.cSlope
  have hspD : 0 < sp.den := scaleLoRaw_den_pos hT hC1.cSlope_den
  have hsp := qTo27_spec hspD
  have hvw := qTo27Nat_spec hC1.vwLoHalf_den hvw0
  have hdLo : ((stLo - 1 - (tHi2 : Int) : Int) : ℚ) ≤
      (toRat (TrigFast.sinLoCached T.hi) - toRat T.hi) * (TrigFast.S27N : ℚ) := by
    rw [hsin.2, sub_mul]; push_cast; linarith only [hs.1, hth.2]
  have hdHi : (toRat (TrigFast.sinLoCached T.hi) - toRat T.hi) * (TrigFast.S27N : ℚ) ≤
      ((stHi - (tHi1 : Int) : Int) : ℚ) := by
    rw [hsin.2, sub_mul]; push_cast; linarith only [hs.2.1, hth.1]
  have hvwQ : 0 ≤ toRat C1.vwLoHalf := (q_num_nonneg_iff hC1.vwLoHalf_den).mp hvw0
  have hmulLo := mul27NNLo_le hvwQ hvw.1 (le_of_lt hvw.2) hdLo hdHi
  have hmulHi := mul27NNHi_ge hvwQ hvw.1 (le_of_lt hvw.2) hdLo hdHi
  have hbp_eq : toRat (TrigFast.basePriceFastCached C1 T) =
      toRat sp + toRat C1.vwLoHalf * (toRat (TrigFast.sinLoCached T.hi) - toRat T.hi) := by
    unfold TrigFast.basePriceFastCached
    rw [toRat_addRaw hspD (mulRaw_den_pos hC1.vwLoHalf_den (subRaw_den_pos hsin.1 hT.2)),
        toRat_mulRaw hC1.vwLoHalf_den (subRaw_den_pos hsin.1 hT.2), toRat_subRaw hsin.1 hT.2]
  rw [hbp_eq, add_mul]
  dsimp only
  push_cast
  exact ⟨by linarith only [hsp.1, hmulLo], by linarith only [hsp.2, hmulHi]⟩

theorem band_27_bounds {lLo lHi hLo hHi : Nat} {L H : Q}
    (hL : 0 < L.den) (hH : 0 < H.den)
    (hl0 : 0 ≤ toRat L) (hl4 : toRat L ≤ 4) (hh0 : 0 ≤ toRat H)
    (hlL : (lLo : ℚ) ≤ toRat L * (TrigFast.S27N : ℚ))
    (hlH : toRat L * (TrigFast.S27N : ℚ) ≤ (lHi : ℚ)) (hl4N : lHi ≤ 4 * TrigFast.S27N) (hlle : lLo ≤ lHi)
    (hhL : (hLo : ℚ) ≤ toRat (Q.min ⟨4, 1⟩ H) * (TrigFast.S27N : ℚ))
    (hhH : toRat (Q.min ⟨4, 1⟩ H) * (TrigFast.S27N : ℚ) ≤ (hHi : ℚ)) (hh4N : hHi ≤ 4 * TrigFast.S27N) (hhle : hLo ≤ hHi)
    {uALo1 uALo2 uAHi1 uAHi2 : Nat}
    (hc1 : (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)) =
      ((TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).1,
       (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).2))
    (hokALo : TrigFast.approxAngleBracket27
      (TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4)).1
      ((TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4)).2 + 1) = (true, uALo1, uALo2))
    (hokAHi : TrigFast.approxAngleBracket27
      (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).1
      (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).2 = (true, uAHi1, uAHi2)) :
    let b := TrigFast.proposeBandFast L H
    let (cLo1, cLo2) := TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)
    let (cHi1, cHi2raw) := TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4)
    let cHi2 := cHi2raw + 1
    let (cu1, cu2raw) := TrigFast.sqrt27Nat hLo hHi
    let cu2 := cu2raw + 1
    let aLo1 := if uALo1 > 1343 then uALo1 - 1343 else 0
    let aLo2 := if uALo2 > 1342 then uALo2 - 1342 else 0
    let aHi1 := uAHi1 + 1342
    let aHi2 := uAHi2 + 1343
    ((cLo1 : ℚ) ≤ toRat b.cLo * (TrigFast.S27N : ℚ) ∧ toRat b.cLo * (TrigFast.S27N : ℚ) < (cLo2 : ℚ) ∧ cLo1 ≤ TrigFast.S27N ∧ toRat b.cLo ≤ 1) ∧
    ((cHi1 : ℚ) ≤ toRat b.cHi * (TrigFast.S27N : ℚ) ∧ toRat b.cHi * (TrigFast.S27N : ℚ) < (cHi2 : ℚ)) ∧
    ((cu1 : ℚ) ≤ toRat b.cu * (TrigFast.S27N : ℚ) ∧ toRat b.cu * (TrigFast.S27N : ℚ) < (cu2 : ℚ)) ∧
    ((aLo1 : ℚ) ≤ toRat b.aLo * (TrigFast.S27N : ℚ) ∧ toRat b.aLo * (TrigFast.S27N : ℚ) ≤ (aLo2 : ℚ)) ∧
    ((aHi1 : ℚ) ≤ toRat b.aHi * (TrigFast.S27N : ℚ) ∧ toRat b.aHi * (TrigFast.S27N : ℚ) ≤ (aHi2 : ℚ)) := by
  have _ := hc1
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have h1d : 0 < Q.one.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  obtain ⟨hbV, hbR⟩ := proposeBandFast_spec hL hH
  set b := TrigFast.proposeBandFast L H
  set hQ := Q.min ⟨4, 1⟩ H
  have hhQ_D : 0 < hQ.den := min_den_pos h4d hH
  have hhQ_nn : 0 ≤ toRat hQ := by rw [toRat_min h4d hH, h4r]; exact le_min (by norm_num) hh0
  have hhQ_4 : toRat hQ ≤ 4 := by rw [toRat_min h4d hH, h4r]; exact min_le_left _ _
  set lQ := Q.max Q.zero L
  have hlQ_D : 0 < lQ.den := max_den_pos (by decide) hL
  have hlQ_eq : toRat lQ = toRat L := by rw [toRat_max (by decide) hL, toRat_zero, max_eq_right hl0]
  set rLo := Q.subRaw Q.one (Q.div4Raw hQ)
  have hrLo_D : 0 < rLo.den := subRaw_den_pos h1d (div4Raw_den_pos hhQ_D)
  have hrLo_nn : 0 ≤ toRat rLo := by
    rw [toRat_subRaw h1d (div4Raw_den_pos hhQ_D), toRat_one, toRat_div4Raw hhQ_D]; linarith only [hhQ_4]
  have hrLo_lo : ((TrigFast.S27N - (hHi + 3) / 4 : Nat) : ℚ) ≤ toRat rLo * (TrigFast.S27N : ℚ) := by
    rw [toRat_subRaw h1d (div4Raw_den_pos hhQ_D), toRat_one, toRat_div4Raw hhQ_D, sub_mul, one_mul]
    have hdiv : ((hHi + 3) / 4 : Nat) ≤ TrigFast.S27N := by omega
    have hsub : ((TrigFast.S27N - (hHi + 3) / 4 : Nat) : ℚ) = (TrigFast.S27N : ℚ) - (((hHi + 3) / 4 : Nat) : ℚ) := by
      rw [Nat.cast_sub hdiv]
    have hceil : (hHi : ℚ) ≤ 4 * (((hHi + 3) / 4 : Nat) : ℚ) := by
      have h := nat_div_ceil_ge hHi (by decide : 0 < 4)
      have h' : hHi ≤ 4 * ((hHi + 3) / 4) := by rw [Nat.mul_comm]; simpa using h
      exact_mod_cast h'
    rw [hsub]; linarith only [hhH, hceil]
  have hrLo_hi : toRat rLo * (TrigFast.S27N : ℚ) ≤ ((TrigFast.S27N - hLo / 4 : Nat) : ℚ) := by
    rw [toRat_subRaw h1d (div4Raw_den_pos hhQ_D), toRat_one, toRat_div4Raw hhQ_D, sub_mul, one_mul]
    have hdiv : hLo / 4 ≤ TrigFast.S27N := by omega
    have hsub : ((TrigFast.S27N - hLo / 4 : Nat) : ℚ) = (TrigFast.S27N : ℚ) - ((hLo / 4 : Nat) : ℚ) := by
      rw [Nat.cast_sub hdiv]
    have hfl : 4 * ((hLo / 4 : Nat) : ℚ) ≤ (hLo : ℚ) := by exact_mod_cast Nat.mul_div_le hLo 4
    rw [hsub]; linarith only [hhL, hfl]
  have hsqrtLo := sqrt27_lowerRoot_spec hrLo_D hrLo_nn (by omega) hrLo_lo hrLo_hi
  dsimp only at hsqrtLo
  set rHi := Q.subRaw Q.one (Q.div4Raw lQ)
  have hrHi_D : 0 < rHi.den := subRaw_den_pos h1d (div4Raw_den_pos hlQ_D)
  have hrHi_nn : 0 ≤ toRat rHi := by
    rw [toRat_subRaw h1d (div4Raw_den_pos hlQ_D), toRat_one, toRat_div4Raw hlQ_D, hlQ_eq]; linarith only [hl4]
  have hrHi_lo : ((TrigFast.S27N - (lHi + 3) / 4 : Nat) : ℚ) ≤ toRat rHi * (TrigFast.S27N : ℚ) := by
    rw [toRat_subRaw h1d (div4Raw_den_pos hlQ_D), toRat_one, toRat_div4Raw hlQ_D, hlQ_eq, sub_mul, one_mul]
    have hdiv : (lHi + 3) / 4 ≤ TrigFast.S27N := by omega
    have hsub : ((TrigFast.S27N - (lHi + 3) / 4 : Nat) : ℚ) = (TrigFast.S27N : ℚ) - (((lHi + 3) / 4 : Nat) : ℚ) := by
      rw [Nat.cast_sub hdiv]
    have hceil : (lHi : ℚ) ≤ 4 * (((lHi + 3) / 4 : Nat) : ℚ) := by
      have h := nat_div_ceil_ge lHi (by decide : 0 < 4)
      have h' : lHi ≤ 4 * ((lHi + 3) / 4) := by rw [Nat.mul_comm]; simpa using h
      exact_mod_cast h'
    rw [hsub]; linarith only [hlH, hceil]
  have hrHi_hi : toRat rHi * (TrigFast.S27N : ℚ) ≤ ((TrigFast.S27N - lLo / 4 : Nat) : ℚ) := by
    rw [toRat_subRaw h1d (div4Raw_den_pos hlQ_D), toRat_one, toRat_div4Raw hlQ_D, hlQ_eq, sub_mul, one_mul]
    have hdiv : lLo / 4 ≤ TrigFast.S27N := by omega
    have hsub : ((TrigFast.S27N - lLo / 4 : Nat) : ℚ) = (TrigFast.S27N : ℚ) - ((lLo / 4 : Nat) : ℚ) := by
      rw [Nat.cast_sub hdiv]
    have hfl : 4 * ((lLo / 4 : Nat) : ℚ) ≤ (lLo : ℚ) := by exact_mod_cast Nat.mul_div_le lLo 4
    rw [hsub]; linarith only [hlL, hfl]
  have hsqrtHi := sqrt27_lowerRoot_spec hrHi_D hrHi_nn (by omega) hrHi_lo hrHi_hi
  dsimp only at hsqrtHi
  have hsqrtCu := sqrt27_lowerRoot_spec hhQ_D hhQ_nn (by omega) hhL hhH
  dsimp only at hsqrtCu
  have hcLo_eq : toRat b.cLo = toRat (Trig.lowerRoot rLo) := by
    have : toRat b.cLo = (toBand b).Cℓ := rfl
    rw [this, hbR]; dsimp [DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    rw [toRat_lowerRoot hrLo_D, toRat_subRaw h1d (div4Raw_den_pos hhQ_D), toRat_one, toRat_div4Raw hhQ_D, toRat_min h4d hH, h4r]
  have hcHi_eq : toRat b.cHi = toRat (Q.add (Trig.lowerRoot rHi) Interval.invRootScale) := by
    have : toRat b.cHi = (toBand b).Cᵤ := rfl
    rw [this, hbR]; dsimp [DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    rw [toRat_add (lowerRoot_den_pos _) (by decide : 0 < Interval.invRootScale.den),
        toRat_lowerRoot hrHi_D, toRat_subRaw h1d (div4Raw_den_pos hlQ_D), toRat_one, toRat_div4Raw hlQ_D,
        toRat_max (by decide) hL, toRat_zero]; rfl
  have hcu_eq : toRat b.cu = toRat (Q.add (Trig.lowerRoot hQ) Interval.invRootScale) := by
    have : toRat b.cu = (toBand b).cu := rfl
    rw [this, hbR]; dsimp [DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    rw [toRat_add (lowerRoot_den_pos _) (by decide : 0 < Interval.invRootScale.den),
        toRat_lowerRoot hhQ_D, toRat_min h4d hH, h4r]; rfl
  have hcLo1_le : (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).1 ≤ TrigFast.S27N := by
    unfold TrigFast.sqrt27Nat
    have h1 : (TrigFast.S27N - (hHi + 3) / 4) * TrigFast.S27N ≤ TrigFast.S27N * TrigFast.S27N :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    by_contra hlt
    have hgt : TrigFast.S27N + 1 ≤ Nat.sqrt ((TrigFast.S27N - (hHi + 3) / 4) * TrigFast.S27N) := by omega
    have hsq := Nat.le_sqrt.mp hgt
    have heq : (TrigFast.S27N + 1) * (TrigFast.S27N + 1) = TrigFast.S27N * TrigFast.S27N + 2 * TrigFast.S27N + 1 := by ring
    omega
  have hcLo_nn : 0 ≤ toRat b.cLo := by
    have : (0 : ℚ) ≤ ((TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).1 : ℚ) := by
      exact_mod_cast Nat.zero_le _
    exact nonneg_of_mul_nonneg_left (le_trans this (hcLo_eq ▸ hsqrtLo.1)) hS27q
  have hcLo_le1 : toRat b.cLo ≤ 1 := by
    rw [hcLo_eq]
    have hrsPos : 0 < Trig.rootScale := by decide
    have hrsQ : (0 : ℚ) < (Trig.rootScale : ℚ) := by exact_mod_cast hrsPos
    unfold Trig.lowerRoot
    rw [toRat_mkNorm _ _ hrsPos]
    set W := ((rLo.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) / (rLo.den : Int)).toNat
    have hrLo_le1 : toRat rLo ≤ 1 := by
      rw [toRat_subRaw h1d (div4Raw_den_pos hhQ_D), toRat_one, toRat_div4Raw hhQ_D]; linarith only [hhQ_nn]
    have hrdI : (0 : Int) < (rLo.den : Int) := Int.natCast_pos.mpr hrLo_D
    have hrdQ : (0 : ℚ) < (rLo.den : ℚ) := by exact_mod_cast hrLo_D
    have hrn : 0 ≤ rLo.num := (q_num_nonneg_iff hrLo_D).mpr hrLo_nn
    have hW_nn : 0 ≤ (rLo.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) / (rLo.den : Int) :=
      Int.ediv_nonneg (mul_nonneg hrn (by positivity)) (le_of_lt hrdI)
    have hW_int : (W : Int) = (rLo.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) / (rLo.den : Int) :=
      Int.toNat_of_nonneg hW_nn
    have hW_le : (W : ℚ) ≤ toRat rLo * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) := by
      have h1 := Int.ediv_mul_le (rLo.num * ((Trig.rootScale : Int) * (Trig.rootScale : Int))) (ne_of_gt hrdI)
      rw [← hW_int] at h1
      have h1q : (W : ℚ) * (rLo.den : ℚ) ≤ (rLo.num : ℚ) * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) := by exact_mod_cast h1
      unfold toRat; rw [div_mul_eq_mul_div, le_div_iff₀ hrdQ]; exact h1q
    have hW_rs : W ≤ Trig.rootScale * Trig.rootScale := by
      have hm : toRat rLo * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) ≤ 1 * ((Trig.rootScale : ℚ) * (Trig.rootScale : ℚ)) :=
        mul_le_mul_of_nonneg_right hrLo_le1 (by positivity)
      have hq : (W : ℚ) ≤ ((Trig.rootScale * Trig.rootScale : Nat) : ℚ) := by push_cast; linarith only [hW_le, hm]
      exact_mod_cast hq
    have hsq_le : Trig.lowerRootNat rLo.num rLo.den ≤ Trig.rootScale := by
      change Nat.sqrt W ≤ Trig.rootScale
      by_contra hlt
      have hsq := Nat.le_sqrt.mp (by omega : Trig.rootScale + 1 ≤ Nat.sqrt W)
      have heq : (Trig.rootScale + 1) * (Trig.rootScale + 1) = Trig.rootScale * Trig.rootScale + 2 * Trig.rootScale + 1 := by ring
      omega
    rw [div_le_one hrsQ]
    exact_mod_cast hsq_le
  have hinv0 : 0 ≤ toRat Interval.invRootScale := by norm_num [toRat, Interval.invRootScale]
  have hcHi_lo : ((TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4)).1 : ℚ) ≤
      toRat b.cHi * (TrigFast.S27N : ℚ) := by
    have hcHi_ge : toRat (Trig.lowerRoot rHi) ≤ toRat b.cHi := by
      rw [hcHi_eq, toRat_add (lowerRoot_den_pos rHi) (by decide : 0 < Interval.invRootScale.den)]
      linarith only [hinv0]
    exact le_trans hsqrtHi.1 (mul_le_mul_of_nonneg_right hcHi_ge (le_of_lt hS27q))
  have hcu_lo : ((TrigFast.sqrt27Nat hLo hHi).1 : ℚ) ≤ toRat b.cu * (TrigFast.S27N : ℚ) := by
    have hcu_ge : toRat (Trig.lowerRoot hQ) ≤ toRat b.cu := by
      rw [hcu_eq, toRat_add (lowerRoot_den_pos hQ) (by decide : 0 < Interval.invRootScale.den)]
      linarith only [hinv0]
    exact le_trans hsqrtCu.1 (mul_le_mul_of_nonneg_right hcu_ge (le_of_lt hS27q))
  have hcHi_nn : 0 ≤ toRat b.cHi := by
    have : (0 : ℚ) ≤ ((TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4)).1 : ℚ) := by
      exact_mod_cast Nat.zero_le _
    exact nonneg_of_mul_nonneg_left (le_trans this hcHi_lo) hS27q
  have hbrLo := approxAngleBracket27_sound hbV.2.2.2.2.1 hcHi_nn
    hcHi_lo (le_of_lt (by push_cast; exact hcHi_eq ▸ hsqrtHi.2.2)) hokALo
  have hbrHi := approxAngleBracket27_sound hbV.2.2.2.1 hcLo_nn
    (hcLo_eq ▸ hsqrtLo.1) (le_of_lt (hcLo_eq ▸ hsqrtLo.2.1)) hokAHi
  have heps_bnd : (1342 : ℚ) < toRat Interval.eps5 * (TrigFast.S27N : ℚ) ∧
      toRat Interval.eps5 * (TrigFast.S27N : ℚ) < 1343 := by
    norm_num [toRat, Interval.eps5, TrigFast.S27N]
  have haLo_eq : toRat b.aLo = max 0 (toRat (Trig.approxAngle b.cHi) - toRat Interval.eps5) := by
    have : toRat b.aLo = (toBand b).Aℓ := rfl
    rw [this, hbR]; dsimp [DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have heq2 : toRat (Trig.approxAngle b.cHi) =
        DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - max 0 (toRat L) / 4) + 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ)) := by
      rw [toRat_approxAngle hbV.2.2.2.2.1, hcHi_eq,
          toRat_add (lowerRoot_den_pos _) (by decide : 0 < Interval.invRootScale.den),
          toRat_lowerRoot hrHi_D, toRat_subRaw h1d (div4Raw_den_pos hlQ_D), toRat_one, toRat_div4Raw hlQ_D,
          toRat_max (by decide) hL, toRat_zero]; rfl
    rw [← heq2]; norm_num [toRat, Interval.eps5]
  have haHi_eq : toRat b.aHi = toRat (Trig.approxAngle b.cLo) + toRat Interval.eps5 := by
    have : toRat b.aHi = (toBand b).Aᵤ := rfl
    rw [this, hbR]; dsimp [DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
    have heq2 : toRat (Trig.approxAngle b.cLo) =
        DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4)) := by
      rw [toRat_approxAngle hbV.2.2.2.1, hcLo_eq, toRat_lowerRoot hrLo_D,
          toRat_subRaw h1d (div4Raw_den_pos hhQ_D), toRat_one, toRat_div4Raw hhQ_D, toRat_min h4d hH, h4r]
    rw [← heq2]; norm_num [toRat, Interval.eps5]
  refine ⟨⟨hcLo_eq ▸ hsqrtLo.1, hcLo_eq ▸ hsqrtLo.2.1, hcLo1_le, hcLo_le1⟩,
    ⟨hcHi_lo, by rw [hcHi_eq, Nat.cast_add, Nat.cast_one]; exact hsqrtHi.2.2⟩,
    ⟨hcu_lo, by rw [hcu_eq, Nat.cast_add, Nat.cast_one]; exact hsqrtCu.2.2⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_cases h1 : uALo1 > 1343
    · rw [ite_eq_left h1, Nat.cast_sub (by omega), haLo_eq, max_mul_of_nonneg _ _ (le_of_lt hS27q)]
      exact le_max_of_le_right (by push_cast; linarith only [hbrLo.1, heps_bnd.2])
    · rw [ite_eq_right h1, Nat.cast_zero, haLo_eq]; exact mul_nonneg (le_max_left _ _) (le_of_lt hS27q)
  · by_cases h2 : uALo2 > 1342
    · rw [ite_eq_left h2, Nat.cast_sub (by omega), haLo_eq, max_mul_of_nonneg _ _ (le_of_lt hS27q), zero_mul]
      exact max_le (sub_nonneg.mpr (by exact_mod_cast (by omega : 1342 ≤ uALo2))) (by push_cast; linarith only [hbrLo.2, heps_bnd.1])
    · rw [ite_eq_right h2, Nat.cast_zero]
      have hle : toRat (Trig.approxAngle b.cHi) * (TrigFast.S27N : ℚ) ≤ 1342 :=
        le_trans hbrLo.2 (by exact_mod_cast (by omega : uALo2 ≤ 1342))
      have hnp : toRat (Trig.approxAngle b.cHi) - toRat Interval.eps5 ≤ 0 := by
        have hmul : (toRat (Trig.approxAngle b.cHi) - toRat Interval.eps5) * (TrigFast.S27N : ℚ) ≤ 0 * (TrigFast.S27N : ℚ) := by
          rw [sub_mul, zero_mul]; linarith only [hle, heps_bnd.1]
        exact le_of_mul_le_mul_right hmul hS27q
      rw [haLo_eq, max_eq_left hnp, zero_mul]
  · rw [haHi_eq]; push_cast; linarith only [hbrHi.1, heps_bnd.1]
  · rw [haHi_eq]; push_cast; linarith only [hbrHi.2, heps_bnd.2]

theorem mul_div27_bounds {a1 a2 b1 b2 : Nat} {a b : ℚ}
    (haL : (a1 : ℚ) ≤ a * (TrigFast.S27N : ℚ)) (haH : a * (TrigFast.S27N : ℚ) ≤ (a2 : ℚ))
    (hbL : (b1 : ℚ) ≤ b * (TrigFast.S27N : ℚ)) (hbH : b * (TrigFast.S27N : ℚ) ≤ (b2 : ℚ)) :
    (((a1 * b1) / TrigFast.S27N : Nat) : ℚ) ≤ a * b * (TrigFast.S27N : ℚ) ∧
      a * b * (TrigFast.S27N : ℚ) < (((a2 * b2) / TrigFast.S27N + 1 : Nat) : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have ha0 : 0 ≤ a * (TrigFast.S27N : ℚ) := le_trans (by positivity) haL
  have hb0 : 0 ≤ b * (TrigFast.S27N : ℚ) := le_trans (by positivity) hbL
  constructor
  · have h1 : (((a1 * b1) / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤ (a1 : ℚ) * (b1 : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (a1 * b1) TrigFast.S27N
    have hm : (a1 : ℚ) * (b1 : ℚ) ≤ (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) :=
      mul_le_mul haL hbL (by positivity) ha0
    have hm_eq : (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) = (a * b * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    exact le_of_mul_le_mul_right (le_trans h1 (le_trans hm hm_eq.le)) hS27q
  · have h1 : (a2 : ℚ) * (b2 : ℚ) < (((a2 * b2) / TrigFast.S27N + 1 : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast nat_lt_div_add_one_mul (a2 * b2) hS27pos
    have hm : (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) ≤ (a2 : ℚ) * (b2 : ℚ) :=
      mul_le_mul haH hbH hb0 (by positivity)
    have hm_eq : (a * (TrigFast.S27N : ℚ)) * (b * (TrigFast.S27N : ℚ)) = (a * b * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hm_eq.symm.le hm) h1) (le_of_lt hS27q)


end TrigFastBridges

end DiskCovering.N29.Lower.Classification.NativeBoundsBridge
