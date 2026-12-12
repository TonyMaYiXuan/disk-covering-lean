module

public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.N27.Root.Constants
meta import DiskCovering.N27.Root.Constants
public import DiskCovering.N27.Lower.Classification.Bundle06
meta import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section

namespace DiskCovering.N27.Lower.B14.OwnerArea.Gate

open scoped BigOperators
open _root_.DiskCovering

def q0Q : ℚ := 1 / DiskCovering.N27.Root.upperRadiusQ
def qMaxQ : ℚ := 9 / 2
def angleCapQ : ℚ := 465791 / 1000000
def slopeQ : ℚ := 97 / 5
def interceptHQ : ℚ := -26539 / 5000
def interceptGQ : ℚ := -307 / 50
def cStarQ : ℚ := 4301 / 2000

def ceilSqrtQ (q : ℚ) : ℚ :=
  if q ≤ 0 then 0
  else
    let n := q.num.toNat
    let d := q.den
    ((Nat.sqrt (n * d * 10 ^ 24) + 1 : ℕ) : ℚ) / ((d : ℚ) * 10 ^ 12)

def capHiQ : ℚ := ceilSqrtQ (qMaxQ ^ 2 - 1)

inductive DyadicCover : Type
  | outLeaf : DyadicCover
  | supLeaf : DyadicCover
  | split : DyadicCover → DyadicCover → DyadicCover
  deriving Repr

def sinLoQ (x : ℚ) : ℚ :=
  max 0 (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds x).1

def cosLoQ (x : ℚ) : ℚ :=
  (DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds x).1

def checkOutLeaf (l : ℚ) : Bool :=
  let sL2 := sinLoQ (l / 2)
  decide (0 ≤ l ∧ l ≤ angleCapQ ∧ 1 < (q0Q * sL2) ^ 2)

def checkSupLeafVals (l r sL2 cL2 sL cL su cu : ℚ) : Bool :=
  let rHi := ceilSqrtQ (1 - (q0Q * sL2) ^ 2)
  let fLo := q0Q * cL2 - rHi
  let pLo := fLo ^ 2 / 2
  let scLo := max 0 (sL + cL - 1)
  let ruHi := ceilSqrtQ (1 - (q0Q * su) ^ 2)
  let spHi := max 0 (capHiQ - qMaxQ * cu + ruHi)
  decide (0 ≤ l ∧ l ≤ r ∧ r ≤ angleCapQ ∧ 0 < fLo ∧
    interceptHQ ≤ pLo * sL - slopeQ * r ∧
    interceptGQ ≤ pLo * scLo - spHi ^ 2 / 4 - slopeQ * r)

def checkSupLeaf (l r : ℚ) : Bool :=
  let u := max 0 (l - angleCapQ / 2)
  checkSupLeafVals l r (sinLoQ (l / 2)) (cosLoQ (l / 2)) (sinLoQ l) (cosLoQ l)
    (sinLoQ u) (cosLoQ u)

def DyadicCover.check : DyadicCover → ℚ → ℚ → Bool
  | .outLeaf, l, r => decide (l ≤ r) && checkOutLeaf l
  | .supLeaf, l, r => checkSupLeaf l r
  | .split a b, l, r =>
    let m := (l + r) / 2
    a.check l m && b.check m r

def tree192 : DyadicCover :=
  (.split .supLeaf (.split (.split .supLeaf .supLeaf) (.split (.split .supLeaf (.split .supLeaf .supLeaf)) (.split (.split (.split .supLeaf .supLeaf) (.split (.split .supLeaf .supLeaf) (.split (.split .supLeaf .supLeaf) (.split .supLeaf (.split .supLeaf .supLeaf))))) (.split (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))))) (.split (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)))) (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf (.split .supLeaf .supLeaf)))) (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)))))) (.split (.split (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)))) (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)))) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))))) (.split (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)))) (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) .supLeaf) (.split .supLeaf .supLeaf))))))) (.split (.split (.split (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)))) (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)))) (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split (.split .supLeaf .supLeaf) .supLeaf) (.split .supLeaf .supLeaf))))) (.split (.split (.split (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf)) (.split (.split .supLeaf .supLeaf) .supLeaf)) (.split (.split .supLeaf .supLeaf) (.split .supLeaf .supLeaf))) (.split (.split .supLeaf .supLeaf) .supLeaf))))))))

theorem tree192_valid : tree192.check 0 angleCapQ = true := by native_decide

noncomputable section

def q0R : ℝ := (q0Q : ℝ)
def qMaxR : ℝ := (qMaxQ : ℝ)
def angleCapR : ℝ := (angleCapQ : ℝ)
def slopeR : ℝ := (slopeQ : ℝ)
def interceptHR : ℝ := (interceptHQ : ℝ)
def interceptGR : ℝ := (interceptGQ : ℝ)
def cStarR : ℝ := (cStarQ : ℝ)

theorem angleCap_lt_pi_div_four : angleCapR < Real.pi / 4 := by
  have hpi := Real.pi_gt_d20
  norm_num [angleCapR, angleCapQ] at hpi ⊢
  linarith

theorem sin_le_sin_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyπ : y ≤ Real.pi / 2) :
    Real.sin x ≤ Real.sin y := by
  rw [← Real.cos_pi_div_two_sub x, ← Real.cos_pi_div_two_sub y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)

theorem sin_pi_div_fourteen_gt : (2 / 9 : ℝ) < Real.sin (Real.pi / 14) := by
  let θ : ℚ := 224399 / 1000000
  have hsin : DiskCovering.Exact.Interval.RationalTrig.checkSinRadian θ (2224 / 10000) 1 = true := by native_decide
  have hs := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound θ (2224 / 10000) 1 hsin).1
  have hpi := Real.pi_gt_d20
  have hθle : (θ : ℝ) ≤ Real.pi / 14 := by
    norm_num [θ] at hpi ⊢
    linarith
  have hmono : Real.sin (θ : ℝ) ≤ Real.sin (Real.pi / 14) :=
    sin_le_sin_Icc (by norm_num [θ]) hθle (by linarith [Real.pi_pos])
  norm_num at hs
  linarith

theorem polygon_margin_gt_36 :
    36 * Classification.Area14.faceCap <
      2 * Real.pi * slopeR + 14 * interceptHR := by
  have hpi := Real.pi_gt_d20
  norm_num [Classification.Area14.faceCap, slopeR, slopeQ,
    interceptHR, interceptHQ] at hpi ⊢
  linarith

theorem deg4_margin (b : Fin 5) :
    ((30 + b.val : ℕ) : ℝ) * Classification.Area14.faceCap +
        ((4 - b.val : ℕ) : ℝ) * cStarR <
      2 * Real.pi * slopeR + ((14 - b.val : ℕ) : ℝ) * interceptHR +
        (b.val : ℝ) * interceptGR := by
  have hpi := Real.pi_gt_d20
  fin_cases b <;>
    norm_num [Classification.Area14.faceCap, slopeR, slopeQ,
      interceptHR, interceptHQ, interceptGR, interceptGQ, cStarR, cStarQ] at hpi ⊢ <;>
    linarith

theorem cstar_quad_bound {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 4) :
    a ^ 2 / 4 + a / 2 + a * b / 4 ≤ cStarR := by
  have hL : (0 : ℝ) ≤
      (167 / 100) * (b - a / (2 * (167 / 100))) ^ 2 +
      ((167 / 100 - 1 - 1 / (4 * (167 / 100))) * a - 1) ^ 2 /
        (167 / 100 - 1 - 1 / (4 * (167 / 100))) := by
    positivity
  have hid :
      4 * cStarR - (a ^ 2 + 2 * a + a * b) + (167 / 100) * (a ^ 2 + b ^ 2 - 4) =
      (167 / 100) * (b - a / (2 * (167 / 100))) ^ 2 +
      ((167 / 100 - 1 - 1 / (4 * (167 / 100))) * a - 1) ^ 2 /
        (167 / 100 - 1 - 1 / (4 * (167 / 100))) +
      (4 * cStarR - 4 * (167 / 100) - 1 / (167 / 100 - 1 - 1 / (4 * (167 / 100)))) := by
    norm_num [cStarR, cStarQ]
    ring
  have hrem : (0 : ℝ) ≤
      4 * cStarR - 4 * (167 / 100) - 1 / (167 / 100 - 1 - 1 / (4 * (167 / 100))) := by
    norm_num [cStarR, cStarQ]
  rw [hab, sub_self, mul_zero, add_zero] at hid
  linarith

theorem ceilSqrtQ_nonneg (q : ℚ) : 0 ≤ (ceilSqrtQ q : ℝ) := by
  unfold ceilSqrtQ
  split_ifs
  · norm_num
  · refine Rat.cast_nonneg.mpr ?_
    positivity

theorem ceilSqrtQ_sound (q : ℚ) :
    Real.sqrt (max 0 (q : ℝ)) ≤ (ceilSqrtQ q : ℝ) := by
  by_cases hq : q ≤ 0
  · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    rw [max_eq_left hqR, Real.sqrt_zero]
    exact ceilSqrtQ_nonneg q
  · have hqpos : 0 < q := lt_of_not_ge hq
    have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hqpos.le
    rw [max_eq_right hqR, ceilSqrtQ, ite_eq_right hq]
    let d : ℕ := q.den
    let n : ℕ := q.num.toNat
    have hd : (0 : ℚ) < (d : ℚ) := by
      have : 0 < q.den := q.pos
      exact_mod_cast this
    refine Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (by positivity)), ?_⟩
    have hn : (n : ℚ) = (q.num : ℚ) := by
      have : 0 < q.num := Rat.num_pos.mpr hqpos
      exact_mod_cast Int.toNat_of_nonneg this.le
    let M : ℕ := n * d * 10 ^ 24
    have hlt : M < (Nat.sqrt M + 1) ^ 2 := by
      simpa [pow_two] using Nat.lt_succ_sqrt M
    have hltQ : (M : ℚ) ≤ ((Nat.sqrt M + 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast hlt.le
    have hq_eq : q = (n : ℚ) / (d : ℚ) := by
      rw [hn]; exact (Rat.num_div_den q).symm
    have hqsq : q ≤ (((Nat.sqrt M + 1 : ℕ) : ℚ) / ((d : ℚ) * 10 ^ 12)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hlhs : q * ((d : ℚ) * 10 ^ 12) ^ 2 = (M : ℚ) := by
        rw [hq_eq]
        simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hd.ne']
      exact hlhs ▸ hltQ
    exact_mod_cast hqsq

theorem sinLoQ_nonneg (x : ℚ) : 0 ≤ (sinLoQ x : ℝ) := by
  unfold sinLoQ
  rw [Rat.cast_max, Rat.cast_zero]
  exact le_max_left _ _

theorem sinLoQ_le {x : ℚ} (hx0 : 0 ≤ x) (hxcap : x ≤ angleCapQ) :
    (sinLoQ x : ℝ) ≤ Real.sin (x : ℝ) := by
  have hx7 : |x| ≤ 7 := by
    rw [abs_of_nonneg hx0]
    exact hxcap.trans (by norm_num [angleCapQ])
  have hxR0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx0
  have hxRπ : (x : ℝ) ≤ Real.pi := by
    have hle : (x : ℝ) ≤ angleCapR := by rw [angleCapR]; exact_mod_cast hxcap
    linarith [angleCap_lt_pi_div_four, Real.pi_pos]
  unfold sinLoQ
  rw [Rat.cast_max, Rat.cast_zero]
  exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi hxR0 hxRπ)
    (DiskCovering.Exact.Interval.RationalTrig.sinRadian_enclosed x hx7).1

theorem cosLoQ_le {x : ℚ} (hx0 : 0 ≤ x) (hxcap : x ≤ angleCapQ) :
    (cosLoQ x : ℝ) ≤ Real.cos (x : ℝ) := by
  have hx7 : |x| ≤ 7 := by
    rw [abs_of_nonneg hx0]
    exact hxcap.trans (by norm_num [angleCapQ])
  exact (DiskCovering.Exact.Interval.RationalTrig.cosRadian_enclosed x hx7).1

def fInward (Q t : ℝ) : ℝ :=
  Q * Real.cos t - Real.sqrt (max 0 (1 - (Q * Real.sin t) ^ 2))

theorem fInward_mono_Q {Q₁ Q₂ t : ℝ} (hQ₁ : 1 < Q₁) (hQ : Q₁ ≤ Q₂)
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi / 2) :
    fInward Q₁ t ≤ fInward Q₂ t := by
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htπ⟩
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
  have h1 : Q₁ * Real.cos t ≤ Q₂ * Real.cos t := mul_le_mul_of_nonneg_right hQ hcos
  have h2 : 1 - (Q₂ * Real.sin t) ^ 2 ≤ 1 - (Q₁ * Real.sin t) ^ 2 := by
    have hqs : Q₁ * Real.sin t ≤ Q₂ * Real.sin t := mul_le_mul_of_nonneg_right hQ hsin
    have hnon : 0 ≤ Q₁ * Real.sin t := mul_nonneg (by linarith) hsin
    nlinarith
  have h3 : Real.sqrt (max 0 (1 - (Q₂ * Real.sin t) ^ 2)) ≤
      Real.sqrt (max 0 (1 - (Q₁ * Real.sin t) ^ 2)) :=
    Real.sqrt_le_sqrt (max_le_max_left 0 h2)
  unfold fInward
  linarith

theorem fInward_mono_t {Q t₁ t₂ : ℝ} (hQ : 1 < Q)
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ Real.pi / 2)
    (hrad : Q * Real.sin t₂ ≤ 1) :
    fInward Q t₁ ≤ fInward Q t₂ := by
  have hcos : Real.cos t₂ ≤ Real.cos t₁ :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht₁ (by linarith [Real.pi_pos]) ht
  have hcos2 : 0 ≤ Real.cos t₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht₂⟩
  have hsin1 : 0 ≤ Real.sin t₁ := Real.sin_nonneg_of_nonneg_of_le_pi ht₁ (by linarith [Real.pi_pos])
  have hsin : Real.sin t₁ ≤ Real.sin t₂ := sin_le_sin_Icc ht₁ ht ht₂
  have hr1 : 0 ≤ 1 - (Q * Real.sin t₁) ^ 2 := by
    have hle : Q * Real.sin t₁ ≤ 1 := (mul_le_mul_of_nonneg_left hsin (by linarith)).trans hrad
    have hge : 0 ≤ Q * Real.sin t₁ := mul_nonneg (by linarith) hsin1
    nlinarith
  have hr2 : 0 ≤ 1 - (Q * Real.sin t₂) ^ 2 := by
    have hge : 0 ≤ Q * Real.sin t₂ := mul_nonneg (by linarith) (hsin1.trans hsin)
    nlinarith
  have hpos2 : 0 < Q * Real.cos t₂ + Real.sqrt (max 0 (1 - (Q * Real.sin t₂) ^ 2)) := by
    have hsr : 0 ≤ Real.sqrt (max 0 (1 - (Q * Real.sin t₂) ^ 2)) := Real.sqrt_nonneg _
    by_cases hc : Real.cos t₂ = 0
    · have hsq : Real.sin t₂ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t₂]
      have hge : 0 ≤ Q * Real.sin t₂ := mul_nonneg (by linarith) (hsin1.trans hsin)
      nlinarith
    · have hcpos : 0 < Real.cos t₂ := lt_of_le_of_ne hcos2 (Ne.symm hc)
      nlinarith
  have hden : Q * Real.cos t₂ + Real.sqrt (max 0 (1 - (Q * Real.sin t₂) ^ 2)) ≤
      Q * Real.cos t₁ + Real.sqrt (max 0 (1 - (Q * Real.sin t₁) ^ 2)) := by
    have hqs1 : 0 ≤ Q * Real.sin t₁ := mul_nonneg (by linarith) hsin1
    have hqs12 : Q * Real.sin t₁ ≤ Q * Real.sin t₂ := mul_le_mul_of_nonneg_left hsin (by linarith)
    have hsr : 1 - (Q * Real.sin t₂) ^ 2 ≤ 1 - (Q * Real.sin t₁) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (max 0 (1 - (Q * Real.sin t₂) ^ 2)) ≤
        Real.sqrt (max 0 (1 - (Q * Real.sin t₁) ^ 2)) :=
      Real.sqrt_le_sqrt (max_le_max_left 0 hsr)
    nlinarith
  have hid (t : ℝ) (hr : 0 ≤ 1 - (Q * Real.sin t) ^ 2) :
      fInward Q t * (Q * Real.cos t + Real.sqrt (max 0 (1 - (Q * Real.sin t) ^ 2))) = Q ^ 2 - 1 := by
    unfold fInward
    rw [max_eq_right hr]
    have hs : Real.sqrt (1 - (Q * Real.sin t) ^ 2) ^ 2 = 1 - (Q * Real.sin t) ^ 2 := Real.sq_sqrt hr
    have hsc := Real.sin_sq_add_cos_sq t
    calc
      (Q * Real.cos t - Real.sqrt (1 - (Q * Real.sin t) ^ 2)) *
          (Q * Real.cos t + Real.sqrt (1 - (Q * Real.sin t) ^ 2))
          = (Q * Real.cos t) ^ 2 - Real.sqrt (1 - (Q * Real.sin t) ^ 2) ^ 2 := by ring
      _ = Q ^ 2 * Real.cos t ^ 2 - (1 - Q ^ 2 * Real.sin t ^ 2) := by rw [hs]; ring
      _ = Q ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) - 1 := by ring
      _ = Q ^ 2 - 1 := by rw [hsc]; ring
  have hid1 := hid t₁ hr1
  have hid2 := hid t₂ hr2
  have hpos1 : 0 < Q * Real.cos t₁ + Real.sqrt (max 0 (1 - (Q * Real.sin t₁) ^ 2)) :=
    lt_of_lt_of_le hpos2 hden
  have hq2m : 0 ≤ Q ^ 2 - 1 := by nlinarith
  rw [show fInward Q t₁ = (Q ^ 2 - 1) / (Q * Real.cos t₁ + Real.sqrt (max 0 (1 - (Q * Real.sin t₁) ^ 2))) from
    eq_div_of_mul_eq hpos1.ne' hid1,
    show fInward Q t₂ = (Q ^ 2 - 1) / (Q * Real.cos t₂ + Real.sqrt (max 0 (1 - (Q * Real.sin t₂) ^ 2))) from
    eq_div_of_mul_eq hpos2.ne' hid2]
  exact div_le_div_of_nonneg_left hq2m hpos2 hden

theorem sqrt_sub_mul_cos_mono_Q {Q M u : ℝ} (hQ : 1 < Q) (hQM : Q ≤ M)
    (_hu0 : 0 ≤ u) (_huπ : u ≤ Real.pi / 2) :
    Real.sqrt (Q ^ 2 - 1) - Q * Real.cos u ≤ Real.sqrt (M ^ 2 - 1) - M * Real.cos u := by
  have hQ2 : 0 ≤ Q ^ 2 - 1 := by nlinarith
  have hM2 : 0 ≤ M ^ 2 - 1 := by nlinarith
  have hsQ : Real.sqrt (Q ^ 2 - 1) < Q := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  have hsM : Real.sqrt (M ^ 2 - 1) < M := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  have hspos : 0 < Real.sqrt (M ^ 2 - 1) + Real.sqrt (Q ^ 2 - 1) := by
    have : 0 ≤ Real.sqrt (Q ^ 2 - 1) := Real.sqrt_nonneg _
    by_contra! hle
    have h0Q : Real.sqrt (Q ^ 2 - 1) = 0 := by nlinarith [Real.sqrt_nonneg (M ^ 2 - 1)]
    have := congrArg (· ^ 2) h0Q
    rw [Real.sq_sqrt hQ2] at this
    nlinarith
  have hdiff : M - Q ≤ Real.sqrt (M ^ 2 - 1) - Real.sqrt (Q ^ 2 - 1) := by
    have hsq : Real.sqrt (M ^ 2 - 1) ^ 2 - Real.sqrt (Q ^ 2 - 1) ^ 2 = (M - Q) * (M + Q) := by
      rw [Real.sq_sqrt hM2, Real.sq_sqrt hQ2]; ring
    have hsum : Real.sqrt (M ^ 2 - 1) + Real.sqrt (Q ^ 2 - 1) < M + Q := by linarith
    nlinarith
  have hcos : Real.cos u ≤ 1 := Real.cos_le_one u
  have hprod : (M - Q) * Real.cos u ≤ M - Q := by nlinarith
  linarith

theorem sin_add_cos_sub_one_mono {l δ : ℝ} (hl : 0 ≤ l) (hld : l ≤ δ)
    (hδ : δ ≤ Real.pi / 4) :
    0 ≤ Real.sin δ + Real.cos δ - 1 ∧
      Real.sin l + Real.cos l - 1 ≤ Real.sin δ + Real.cos δ - 1 := by
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhalf (x : ℝ) : Real.sin (x + Real.pi / 4) * Real.sqrt 2 = Real.sin x + Real.cos x := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination (Real.sin x + Real.cos x) / 2 * hsqrt2
  have hmono1 : Real.sin (Real.pi / 4) ≤ Real.sin (δ + Real.pi / 4) :=
    sin_le_sin_Icc (by positivity) (by linarith) (by linarith)
  have hmono2 : Real.sin (l + Real.pi / 4) ≤ Real.sin (δ + Real.pi / 4) :=
    sin_le_sin_Icc (by linarith) (by linarith) (by linarith)
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hge1 : 1 ≤ Real.sin δ + Real.cos δ := by
    rw [← hhalf δ]
    have h1 := mul_le_mul_of_nonneg_right hmono1 hsqrt
    rw [Real.sin_pi_div_four] at h1
    have hsq : Real.sqrt 2 / 2 * Real.sqrt 2 = 1 := by
      rw [div_mul_eq_mul_div, hsqrt2]; norm_num
    linarith
  have hle : Real.sin l + Real.cos l ≤ Real.sin δ + Real.cos δ := by
    rw [← hhalf l, ← hhalf δ]
    exact mul_le_mul_of_nonneg_right hmono2 hsqrt
  exact ⟨by linarith, by linarith⟩

theorem checkSupLeafVals_sound {l r sL2 cL2 sL cL su cu : ℚ}
    (ht : checkSupLeafVals l r sL2 cL2 sL cL su cu = true)
    (hsL2_0 : 0 ≤ (sL2 : ℝ)) (hsL2_le : (sL2 : ℝ) ≤ Real.sin ((l : ℝ) / 2))
    (hcL2_le : (cL2 : ℝ) ≤ Real.cos ((l : ℝ) / 2))
    (hsL_0 : 0 ≤ (sL : ℝ)) (hsL_le : (sL : ℝ) ≤ Real.sin (l : ℝ))
    (hcL_le : (cL : ℝ) ≤ Real.cos (l : ℝ))
    (hsu_0 : 0 ≤ (su : ℝ))
    (hsu_le : (su : ℝ) ≤ Real.sin ((max 0 (l - angleCapQ / 2) : ℚ) : ℝ))
    (hcu_le : (cu : ℝ) ≤ Real.cos ((max 0 (l - angleCapQ / 2) : ℚ) : ℝ))
    {Q δ θ₀ θ₁ ρ σ : ℝ}
    (hQlo : q0R ≤ Q) (hQhi : Q ≤ qMaxR)
    (hδ : δ ∈ Set.Icc (l : ℝ) (r : ℝ))
    (hδcap : δ ≤ 2 * Real.arcsin (1 / Q))
    (hθ₀0 : 0 ≤ θ₀) (hθ₀cap : θ₀ ≤ angleCapR / 2) (hθ₀arc : θ₀ ≤ Real.arcsin (1 / Q))
    (hθ₁0 : 0 ≤ θ₁) (hθ₁cap : θ₁ ≤ angleCapR / 2) (hθ₁arc : θ₁ ≤ Real.arcsin (1 / Q))
    (hsum : δ ≤ θ₀ + θ₁)
    (hprod : fInward Q (δ / 2) ^ 2 ≤ ρ * σ)
    (hρ : fInward Q θ₀ ≤ ρ ∧ ρ ≤ Real.sqrt (Q ^ 2 - 1))
    (hσ : fInward Q θ₁ ≤ σ ∧ σ ≤ Real.sqrt (Q ^ 2 - 1)) :
    slopeR * δ + interceptHR ≤ (ρ * σ / 2) * Real.sin δ ∧
      slopeR * δ + interceptGR ≤
        (ρ * σ / 2) * (Real.sin δ + Real.cos δ - 1) - (ρ - σ) ^ 2 / 4 := by
  unfold checkSupLeafVals at ht
  simp only [decide_eq_true_eq] at ht
  rcases ht with ⟨hl0, hlr, hrcap, hfLo_pos, hhQ, hgQ⟩
  have hq0gt1 : (1 : ℝ) < q0R := by norm_num [q0R, q0Q, DiskCovering.N27.Root.upperRadiusQ]
  have hQ1 : 1 < Q := hq0gt1.trans_le hQlo
  have hinv_le1 : 1 / Q ≤ 1 := (div_le_one (by linarith)).mpr hQ1.le
  have hinv_neg1 : -1 ≤ 1 / Q := by linarith [show (0 : ℝ) < 1 / Q by positivity]
  have harcsin_lt : Real.arcsin (1 / Q) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (by linarith)).mpr hQ1)
  have mul_sin_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.arcsin (1 / Q)) : Q * Real.sin x ≤ 1 := by
    have hs : Real.sin x ≤ Real.sin (Real.arcsin (1 / Q)) :=
      sin_le_sin_Icc hx0 hx harcsin_lt.le
    rw [Real.sin_arcsin hinv_neg1 hinv_le1] at hs
    calc
      Q * Real.sin x ≤ Q * (1 / Q) := mul_le_mul_of_nonneg_left hs (by linarith)
      _ = 1 := by field_simp [(by linarith : Q ≠ 0)]
  have hQsinθ₀ : Q * Real.sin θ₀ ≤ 1 := mul_sin_le_one hθ₀0 hθ₀arc
  have hQsinθ₁ : Q * Real.sin θ₁ ≤ 1 := mul_sin_le_one hθ₁0 hθ₁arc
  have hl0R : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl0
  have hrcapR : (r : ℝ) ≤ angleCapR := by rw [angleCapR]; exact_mod_cast hrcap
  have hlcapR : (l : ℝ) ≤ angleCapR := by
    rw [angleCapR]; exact_mod_cast (hlr.trans hrcap)
  have hpi4 : angleCapR ≤ Real.pi / 4 := angleCap_lt_pi_div_four.le
  have hδ0 : 0 ≤ δ := hl0R.trans hδ.1
  have hδπ4 : δ ≤ Real.pi / 4 := (hδ.2.trans hrcapR).trans hpi4
  have hQsinδ : Q * Real.sin (δ / 2) ≤ 1 := mul_sin_le_one (by linarith) (by linarith)
  let rHiQ := ceilSqrtQ (1 - (q0Q * sL2) ^ 2)
  let fLoQ := q0Q * cL2 - rHiQ
  let pLoQ := fLoQ ^ 2 / 2
  let scLoQ := max 0 (sL + cL - 1)
  let uQ := max 0 (l - angleCapQ / 2)
  let ruHiQ := ceilSqrtQ (1 - (q0Q * su) ^ 2)
  let spHiQ := max 0 (capHiQ - qMaxQ * cu + ruHiQ)
  have hq0_nonneg : (0 : ℝ) ≤ q0R := by linarith only [hq0gt1]
  have hfLo_le : (fLoQ : ℝ) ≤ fInward Q (δ / 2) := by
    have hr_le : 1 - (q0R * Real.sin ((l : ℝ) / 2)) ^ 2 ≤ 1 - (q0R * (sL2 : ℝ)) ^ 2 := by
      have h1 : q0R * (sL2 : ℝ) ≤ q0R * Real.sin ((l : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hsL2_le hq0_nonneg
      have h2 : 0 ≤ q0R * (sL2 : ℝ) := mul_nonneg hq0_nonneg hsL2_0
      have hsq : (q0R * (sL2 : ℝ)) ^ 2 ≤ (q0R * Real.sin ((l : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ h2 h1 2
      linarith only [hsq]
    have hrHi_ge : Real.sqrt (max 0 (1 - (q0R * Real.sin ((l : ℝ) / 2)) ^ 2)) ≤ (rHiQ : ℝ) := by
      refine (Real.sqrt_le_sqrt (max_le_max_left 0 hr_le)).trans ?_
      have hs := ceilSqrtQ_sound (1 - (q0Q * sL2) ^ 2)
      have heq : 1 - (q0R * (sL2 : ℝ)) ^ 2 = ((1 - (q0Q * sL2) ^ 2 : ℚ) : ℝ) := by
        rw [Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_mul]; rfl
      rw [heq]
      exact hs
    have hfQ0 : (fLoQ : ℝ) ≤ fInward q0R ((l : ℝ) / 2) := by
      dsimp [fInward]
      have heq : (fLoQ : ℝ) = q0R * (cL2 : ℝ) - (rHiQ : ℝ) := by
        dsimp [fLoQ]; rw [Rat.cast_sub, Rat.cast_mul]; rfl
      rw [heq]
      have hc : q0R * (cL2 : ℝ) ≤ q0R * Real.cos ((l : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hcL2_le hq0_nonneg
      linarith only [hc, hrHi_ge]
    have hl2π2 : (l : ℝ) / 2 ≤ Real.pi / 2 := by linarith [hlcapR, hpi4]
    have hδ2π2 : δ / 2 ≤ Real.pi / 2 := by linarith [hδπ4]
    exact hfQ0.trans ((fInward_mono_Q hq0gt1 hQlo (by linarith only [hl0R]) hl2π2).trans
      (fInward_mono_t hQ1 (by linarith only [hl0R]) (by linarith only [hδ.1]) hδ2π2 hQsinδ))
  have hfLoR_pos : 0 < (fLoQ : ℝ) := by exact_mod_cast hfLo_pos
  have hpLo_le : (pLoQ : ℝ) ≤ ρ * σ / 2 := by
    have hf2 : (fLoQ : ℝ) ^ 2 ≤ fInward Q (δ / 2) ^ 2 := pow_le_pow_left₀ hfLoR_pos.le hfLo_le 2
    have heq : (pLoQ : ℝ) = (fLoQ : ℝ) ^ 2 / 2 := by
      dsimp [pLoQ]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    rw [heq]
    linarith only [hf2, hprod]
  have hpLo0 : 0 ≤ (pLoQ : ℝ) := by
    dsimp [pLoQ]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]; positivity
  have hsL_δ : (sL : ℝ) ≤ Real.sin δ :=
    hsL_le.trans (sin_le_sin_Icc hl0R hδ.1 (by linarith only [hδπ4, Real.pi_pos]))
  have hsc_pair := sin_add_cos_sub_one_mono hl0R hδ.1 hδπ4
  have hsc_le : (scLoQ : ℝ) ≤ Real.sin δ + Real.cos δ - 1 := by
    have heq : (scLoQ : ℝ) = max 0 ((sL : ℝ) + (cL : ℝ) - 1) := by
      dsimp [scLoQ]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    rw [heq]
    exact max_le hsc_pair.1 (by linarith only [hsL_le, hcL_le, hsc_pair.2])
  have h0sc : 0 ≤ (scLoQ : ℝ) := by
    dsimp [scLoQ]; rw [Rat.cast_max, Rat.cast_zero]; exact le_max_left _ _
  have huR_eq : (uQ : ℝ) = max 0 ((l : ℝ) - angleCapR / 2) := by
    dsimp [uQ]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]; rfl
  have hu0R : 0 ≤ (uQ : ℝ) := huR_eq ▸ le_max_left _ _
  have hu_le_θ₀ : (uQ : ℝ) ≤ θ₀ := huR_eq ▸ max_le hθ₀0 (by linarith only [hδ.1, hsum, hθ₁cap])
  have hu_le_θ₁ : (uQ : ℝ) ≤ θ₁ := huR_eq ▸ max_le hθ₁0 (by linarith only [hδ.1, hsum, hθ₀cap])
  have hu_le_pi2 : (uQ : ℝ) ≤ Real.pi / 2 :=
    (hu_le_θ₀.trans hθ₀cap).trans (by linarith only [hpi4, Real.pi_pos])
  have hfU_le_ρ : fInward Q (uQ : ℝ) ≤ ρ :=
    (fInward_mono_t hQ1 hu0R hu_le_θ₀ (hθ₀arc.trans harcsin_lt.le) hQsinθ₀).trans hρ.1
  have hfU_le_σ : fInward Q (uQ : ℝ) ≤ σ :=
    (fInward_mono_t hQ1 hu0R hu_le_θ₁ (hθ₁arc.trans harcsin_lt.le) hQsinθ₁).trans hσ.1
  have hcapHi_ge : Real.sqrt (qMaxR ^ 2 - 1) ≤ (capHiQ : ℝ) := by
    have hpos : 0 ≤ qMaxR ^ 2 - 1 := by norm_num [qMaxR, qMaxQ]
    have heq : qMaxR ^ 2 - 1 = ((qMaxQ ^ 2 - 1 : ℚ) : ℝ) := by
      rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_one]; rfl
    rw [← max_eq_right hpos, heq]
    exact ceilSqrtQ_sound (qMaxQ ^ 2 - 1)
  have hruHi_ge : Real.sqrt (max 0 (1 - (q0R * Real.sin (uQ : ℝ)) ^ 2)) ≤ (ruHiQ : ℝ) := by
    have hr_le : 1 - (q0R * Real.sin (uQ : ℝ)) ^ 2 ≤ 1 - (q0R * (su : ℝ)) ^ 2 := by
      have h1 : q0R * (su : ℝ) ≤ q0R * Real.sin (uQ : ℝ) :=
        mul_le_mul_of_nonneg_left hsu_le hq0_nonneg
      have h2 : 0 ≤ q0R * (su : ℝ) := mul_nonneg hq0_nonneg hsu_0
      have hsq : (q0R * (su : ℝ)) ^ 2 ≤ (q0R * Real.sin (uQ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h2 h1 2
      linarith only [hsq]
    refine (Real.sqrt_le_sqrt (max_le_max_left 0 hr_le)).trans ?_
    have heq : 1 - (q0R * (su : ℝ)) ^ 2 = ((1 - (q0Q * su) ^ 2 : ℚ) : ℝ) := by
      rw [Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_mul]; rfl
    rw [heq]
    exact ceilSqrtQ_sound (1 - (q0Q * su) ^ 2)
  have hrad_Q : Real.sqrt (max 0 (1 - (Q * Real.sin (uQ : ℝ)) ^ 2)) ≤
      Real.sqrt (max 0 (1 - (q0R * Real.sin (uQ : ℝ)) ^ 2)) := by
    have hsu0 : 0 ≤ Real.sin (uQ : ℝ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu0R (by linarith only [hu_le_pi2, Real.pi_pos])
    have h1 : q0R * Real.sin (uQ : ℝ) ≤ Q * Real.sin (uQ : ℝ) := mul_le_mul_of_nonneg_right hQlo hsu0
    have h2 : 0 ≤ q0R * Real.sin (uQ : ℝ) := mul_nonneg hq0_nonneg hsu0
    have hsq : (q0R * Real.sin (uQ : ℝ)) ^ 2 ≤ (Q * Real.sin (uQ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h2 h1 2
    exact Real.sqrt_le_sqrt (max_le_max_left 0 (by linarith only [hsq]))
  have hspread_le : Real.sqrt (Q ^ 2 - 1) - fInward Q (uQ : ℝ) ≤ (spHiQ : ℝ) := by
    have h1 : Real.sqrt (Q ^ 2 - 1) - fInward Q (uQ : ℝ) =
        (Real.sqrt (Q ^ 2 - 1) - Q * Real.cos (uQ : ℝ)) +
          Real.sqrt (max 0 (1 - (Q * Real.sin (uQ : ℝ)) ^ 2)) := by
      unfold fInward; ring
    have h2 := sqrt_sub_mul_cos_mono_Q hQ1 hQhi hu0R hu_le_pi2
    have h3 : qMaxR * (cu : ℝ) ≤ qMaxR * Real.cos (uQ : ℝ) :=
      mul_le_mul_of_nonneg_left hcu_le (by norm_num [qMaxR, qMaxQ])
    have heq : (spHiQ : ℝ) = max 0 ((capHiQ : ℝ) - qMaxR * (cu : ℝ) + (ruHiQ : ℝ)) := by
      dsimp [spHiQ]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]; rfl
    rw [heq]
    exact le_max_of_le_right (by linarith only [h1, h2, h3, hcapHi_ge, hruHi_ge, hrad_Q])
  have hdiff_sq : (ρ - σ) ^ 2 ≤ (spHiQ : ℝ) ^ 2 := by
    have habs : |ρ - σ| ≤ (spHiQ : ℝ) :=
      abs_le.mpr ⟨by linarith only [hσ.2, hfU_le_ρ, hspread_le],
        by linarith only [hρ.2, hfU_le_σ, hspread_le]⟩
    have hsq : |ρ - σ| ^ 2 ≤ (spHiQ : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  have hhR : (interceptHQ : ℝ) ≤ (pLoQ : ℝ) * (sL : ℝ) - (slopeQ : ℝ) * (r : ℝ) := by
    exact_mod_cast hhQ
  have hgR : (interceptGQ : ℝ) ≤ (pLoQ : ℝ) * (scLoQ : ℝ) - (spHiQ : ℝ) ^ 2 / 4 - (slopeQ : ℝ) * (r : ℝ) := by
    exact_mod_cast hgQ
  have hmul_sin : (pLoQ : ℝ) * (sL : ℝ) ≤ (ρ * σ / 2) * Real.sin δ :=
    mul_le_mul hpLo_le hsL_δ hsL_0 (hpLo0.trans hpLo_le)
  have hmul_sc : (pLoQ : ℝ) * (scLoQ : ℝ) ≤ (ρ * σ / 2) * (Real.sin δ + Real.cos δ - 1) :=
    mul_le_mul hpLo_le hsc_le h0sc (hpLo0.trans hpLo_le)
  have hslr : slopeR * δ ≤ (slopeQ : ℝ) * (r : ℝ) := by
    have h0 : (0 : ℝ) ≤ (slopeQ : ℝ) := by norm_num [slopeQ]
    simpa [slopeR] using mul_le_mul_of_nonneg_left hδ.2 h0
  constructor
  · dsimp [interceptHR]; linarith only [hhR, hmul_sin, hslr]
  · dsimp [interceptGR]; linarith only [hgR, hmul_sc, hdiff_sq, hslr]

theorem dyadic_sound {t : DyadicCover} {l r : ℚ} (ht : t.check l r = true)
    {Q δ θ₀ θ₁ ρ σ : ℝ}
    (hQlo : q0R ≤ Q) (hQhi : Q ≤ qMaxR)
    (hδ : δ ∈ Set.Icc (l : ℝ) (r : ℝ))
    (hδcap : δ ≤ 2 * Real.arcsin (1 / Q))
    (hθ₀0 : 0 ≤ θ₀) (hθ₀cap : θ₀ ≤ angleCapR / 2) (hθ₀arc : θ₀ ≤ Real.arcsin (1 / Q))
    (hθ₁0 : 0 ≤ θ₁) (hθ₁cap : θ₁ ≤ angleCapR / 2) (hθ₁arc : θ₁ ≤ Real.arcsin (1 / Q))
    (_hsum : δ ≤ θ₀ + θ₁)
    (hprod : fInward Q (δ / 2) ^ 2 ≤ ρ * σ)
    (hρ : fInward Q θ₀ ≤ ρ ∧ ρ ≤ Real.sqrt (Q ^ 2 - 1))
    (hσ : fInward Q θ₁ ≤ σ ∧ σ ≤ Real.sqrt (Q ^ 2 - 1)) :
    slopeR * δ + interceptHR ≤ (ρ * σ / 2) * Real.sin δ ∧
      slopeR * δ + interceptGR ≤
        (ρ * σ / 2) * (Real.sin δ + Real.cos δ - 1) - (ρ - σ) ^ 2 / 4 := by
  have hq0gt1 : (1 : ℝ) < q0R := by norm_num [q0R, q0Q, DiskCovering.N27.Root.upperRadiusQ]
  have hQ1 : 1 < Q := hq0gt1.trans_le hQlo
  have hinv_le1 : 1 / Q ≤ 1 := (div_le_one (by linarith)).mpr hQ1.le
  have hinv_neg1 : -1 ≤ 1 / Q := by linarith [show (0 : ℝ) < 1 / Q by positivity]
  have harcsin_lt : Real.arcsin (1 / Q) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (by linarith)).mpr hQ1)
  induction t generalizing l r with
  | split a b iha ihb =>
    unfold DyadicCover.check at ht
    simp only [Bool.and_eq_true] at ht
    let m : ℚ := (l + r) / 2
    by_cases hdm : δ ≤ (m : ℝ)
    · exact iha ht.1 ⟨hδ.1, hdm⟩
    · exact ihb ht.2 ⟨le_of_not_ge hdm, hδ.2⟩
  | outLeaf =>
    unfold DyadicCover.check checkOutLeaf at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨_, hl0, hlcap, hgt⟩
    have hl0R : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl0
    have hlcapR : (l : ℝ) ≤ angleCapR := by rw [angleCapR]; exact_mod_cast hlcap
    have hpi4 : angleCapR ≤ Real.pi / 4 := angleCap_lt_pi_div_four.le
    have hδ0 : 0 ≤ δ := hl0R.trans hδ.1
    have hQsin : Q * Real.sin (δ / 2) ≤ 1 := by
      have hs : Real.sin (δ / 2) ≤ Real.sin (Real.arcsin (1 / Q)) :=
        sin_le_sin_Icc (by linarith) (by linarith) harcsin_lt.le
      rw [Real.sin_arcsin hinv_neg1 hinv_le1] at hs
      calc
        Q * Real.sin (δ / 2) ≤ Q * (1 / Q) := mul_le_mul_of_nonneg_left hs (by linarith)
        _ = 1 := by field_simp [(by linarith : Q ≠ 0)]
    have hsinL2 : (sinLoQ (l / 2) : ℝ) ≤ Real.sin ((l : ℝ) / 2) := by
      have hs := sinLoQ_le (x := l / 2) (by linarith) (by linarith)
      rwa [Rat.cast_div, Rat.cast_ofNat] at hs
    have hsin_mono : Real.sin ((l : ℝ) / 2) ≤ Real.sin (δ / 2) :=
      sin_le_sin_Icc (by linarith) (by linarith [hδ.1]) (by linarith)
    have hq0_le : q0R * (sinLoQ (l / 2) : ℝ) ≤ 1 :=
      (mul_le_mul hQlo (hsinL2.trans hsin_mono) (sinLoQ_nonneg _) (by linarith)).trans hQsin
    have hgtR : (1 : ℝ) < (q0R * (sinLoQ (l / 2) : ℝ)) ^ 2 := by
      dsimp [q0R]; exact_mod_cast hgt
    have h0non : 0 ≤ q0R * (sinLoQ (l / 2) : ℝ) :=
      mul_nonneg (by linarith) (sinLoQ_nonneg _)
    have hsq : (q0R * (sinLoQ (l / 2) : ℝ)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0non hq0_le 2
    linarith only [hgtR, hsq]
  | supLeaf =>
    unfold DyadicCover.check checkSupLeaf at ht
    have hpars := ht
    unfold checkSupLeafVals at hpars
    simp only [decide_eq_true_eq] at hpars
    rcases hpars with ⟨hl0, hlr, hrcap, _, _, _⟩
    have hlcapQ : l ≤ angleCapQ := hlr.trans hrcap
    let uQ := max 0 (l - angleCapQ / 2)
    have hu0Q : 0 ≤ uQ := le_max_left _ _
    have hucapQ : uQ ≤ angleCapQ := max_le (by norm_num [angleCapQ])
      (by linarith [show (0 : ℚ) ≤ angleCapQ from by norm_num [angleCapQ]])
    have hsL2 : (sinLoQ (l / 2) : ℝ) ≤ Real.sin ((l : ℝ) / 2) := by
      have hs := sinLoQ_le (x := l / 2) (by linarith) (by linarith)
      rwa [Rat.cast_div, Rat.cast_ofNat] at hs
    have hcL2 : (cosLoQ (l / 2) : ℝ) ≤ Real.cos ((l : ℝ) / 2) := by
      have hc := cosLoQ_le (x := l / 2) (by linarith) (by linarith)
      rwa [Rat.cast_div, Rat.cast_ofNat] at hc
    exact checkSupLeafVals_sound ht (sinLoQ_nonneg _) hsL2 hcL2
      (sinLoQ_nonneg _) (sinLoQ_le hl0 hlcapQ) (cosLoQ_le hl0 hlcapQ)
      (sinLoQ_nonneg _) (sinLoQ_le hu0Q hucapQ) (cosLoQ_le hu0Q hucapQ)
      hQlo hQhi hδ hδcap hθ₀0 hθ₀cap hθ₀arc hθ₁0 hθ₁cap hθ₁arc _hsum hprod hρ hσ

theorem tree192_sound {Q δ θ₀ θ₁ ρ σ : ℝ}
    (hQlo : q0R ≤ Q) (hQhi : Q ≤ qMaxR)
    (hδ0 : 0 ≤ δ) (hδcap : δ ≤ angleCapR)
    (hδarc : δ ≤ 2 * Real.arcsin (1 / Q))
    (hθ₀0 : 0 ≤ θ₀) (hθ₀cap : θ₀ ≤ angleCapR / 2) (hθ₀arc : θ₀ ≤ Real.arcsin (1 / Q))
    (hθ₁0 : 0 ≤ θ₁) (hθ₁cap : θ₁ ≤ angleCapR / 2) (hθ₁arc : θ₁ ≤ Real.arcsin (1 / Q))
    (hsum : δ ≤ θ₀ + θ₁)
    (hprod : fInward Q (δ / 2) ^ 2 ≤ ρ * σ)
    (hρ : fInward Q θ₀ ≤ ρ ∧ ρ ≤ Real.sqrt (Q ^ 2 - 1))
    (hσ : fInward Q θ₁ ≤ σ ∧ σ ≤ Real.sqrt (Q ^ 2 - 1)) :
    slopeR * δ + interceptHR ≤ (ρ * σ / 2) * Real.sin δ ∧
      slopeR * δ + interceptGR ≤
        (ρ * σ / 2) * (Real.sin δ + Real.cos δ - 1) - (ρ - σ) ^ 2 / 4 :=
  dyadic_sound tree192_valid hQlo hQhi ⟨by simpa using hδ0, by simpa [angleCapR] using hδcap⟩
    hδarc hθ₀0 hθ₀cap hθ₀arc hθ₁0 hθ₁cap hθ₁arc hsum hprod hρ hσ

end

end DiskCovering.N27.Lower.B14.OwnerArea.Gate
