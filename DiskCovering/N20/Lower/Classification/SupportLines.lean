module

public import DiskCovering.N20.Lower.Classification.CapacityPoints

@[expose] public section

/-! Global capacity support lines by an exhaustive rational interval cover.

This replaces a curvature premise with explicit finite arithmetic.  Values
at left endpoints bound a whole closed cell by monotonicity of the inner
radial branch.  Consecutive closed cells cover the entire physical interval.
The J checker rejects the nonphysical T>3 tail with a radial witness.
-/

namespace DiskCovering.N20.Lower.Classification.SupportLines

open DiskCovering.N20.Lower.Classification.CapacityPoints Exact.Interval.RationalTrig

noncomputable def J (U a : ℝ) : ℝ :=
  (Real.arcsin (1/(DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)) +
    Real.arccos ((DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)/2))/(2*Real.pi)

theorem physical_trig {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi) :
    0 ≤ Real.pi*a ∧ Real.pi*a ≤ Real.pi/2 ∧
    0 ≤ Real.sin (Real.pi*a) ∧ Real.sin (Real.pi*a) ≤ U ∧
    0 ≤ Real.cos (Real.pi*a) ∧ 0 ≤ U^2-Real.sin (Real.pi*a)^2 := by
  have ht0 : 0 ≤ Real.pi*a := mul_nonneg Real.pi_pos.le ha0
  have ht : Real.pi*a ≤ Real.arcsin U := by
    have hh := (le_div_iff₀ Real.pi_pos).mp ha
    nlinarith only [hh]
  have hthalf := ht.trans (Real.arcsin_le_pi_div_two U)
  have hs0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
  have hs : Real.sin (Real.pi*a) ≤ U := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*a)
      (Real.arcsin_le_pi_div_two U) ht
    rwa [Real.sin_arcsin (by linarith : -1 ≤ U) (by linarith : U ≤ 1)] at h
  exact ⟨ht0,hthalf,hs0,hs,
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hthalf⟩,
    by nlinarith⟩

/-- The conjugate-product identity proves monotonicity without derivatives,
including both endpoints of the physical interval. -/
theorem radialT_monotone {U a b : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.arcsin U/Real.pi) :
    DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a ≤ DiskCovering.N20.Lower.Classification.RepeatGap.radialT U b := by
  have ha := physical_trig hU0 hU ha0 (hab.trans hb)
  have hb' := physical_trig hU0 hU (ha0.trans hab) hb
  have hangle : Real.pi*a ≤ Real.pi*b := mul_le_mul_of_nonneg_left hab Real.pi_pos.le
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi ha.1
    (by linarith [hb'.2.1,Real.pi_pos]) hangle
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [ha.1,Real.pi_pos]) hb'.2.1 hangle
  let ca := Real.cos (Real.pi*a)
  let cb := Real.cos (Real.pi*b)
  let qa := Real.sqrt (U^2-Real.sin (Real.pi*a)^2)
  let qb := Real.sqrt (U^2-Real.sin (Real.pi*b)^2)
  have hqa0 : 0 ≤ qa := Real.sqrt_nonneg _
  have hqb0 : 0 ≤ qb := Real.sqrt_nonneg _
  have hqa : qa^2 = U^2-Real.sin (Real.pi*a)^2 := Real.sq_sqrt ha.2.2.2.2.2
  have hqb : qb^2 = U^2-Real.sin (Real.pi*b)^2 := Real.sq_sqrt hb'.2.2.2.2.2
  have hqle : qb ≤ qa := by
    apply Real.sqrt_le_sqrt
    nlinarith [ha.2.2.1,hb'.2.2.1]
  have hca0 : 0 ≤ ca := ha.2.2.2.2.1
  have hcb0 : 0 ≤ cb := hb'.2.2.2.2.1
  have haProd : (ca-qa)*(ca+qa) = 1-U^2 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi*a)
    nlinarith only [hqa,h]
  have hbProd : (cb-qb)*(cb+qb) = 1-U^2 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi*b)
    nlinarith only [hqb,h]
  have hconst : 0 < 1-U^2 := by nlinarith
  have hca : qa < ca := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*a)]
  have hcb : qb < cb := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*b)]
  have hsum : cb+qb ≤ ca+qa := add_le_add hc hqle
  have hdiff : ca-qa ≤ cb-qb := by
    by_contra! hbad
    have hpos := mul_pos (sub_pos.mpr hbad) (show 0 < cb+qb by linarith)
    have hnonneg := mul_nonneg (show 0 ≤ ca-qa by linarith) (sub_nonneg.mpr hsum)
    nlinarith only [haProd,hbProd,hpos,hnonneg]
  exact div_le_div_of_nonneg_right hdiff hU0.le

theorem F_antitone {U a b : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.arcsin U/Real.pi) :
    F U b ≤ F U a := by
  have hm := radialT_monotone hU0 hU ha0 hab hb
  have hTa := DiskCovering.N20.Lower.Classification.RepeatGap.radialT_gt_two hU0 hU ha0 (hab.trans hb)
  have hTb := DiskCovering.N20.Lower.Classification.RepeatGap.radialT_gt_two hU0 hU (ha0.trans hab) hb
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arcsin_le_arcsin
  apply (div_le_div_iff₀ (by linarith : 0 < DiskCovering.N20.Lower.Classification.RepeatGap.radialT U b-1)
    (by linarith : 0 < DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)).2
  simpa using hm

theorem G_antitone {U a b : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.arcsin U/Real.pi) :
    G U b ≤ G U a := by
  have hm := radialT_monotone hU0 hU ha0 hab hb
  have hTa := DiskCovering.N20.Lower.Classification.RepeatGap.radialT_gt_two hU0 hU ha0 (hab.trans hb)
  have hTb := DiskCovering.N20.Lower.Classification.RepeatGap.radialT_gt_two hU0 hU (ha0.trans hab) hb
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arcsin_le_arcsin
  apply (div_le_div_iff₀ (by linarith : 0 < DiskCovering.N20.Lower.Classification.RepeatGap.radialT U b)
    (by linarith : 0 < DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a)).2
  nlinarith

structure Cell where
  hi : ℚ
  radial : ℚ
  fUpper : ℚ
  cosUpper : ℚ
  outside : Bool
  deriving DecidableEq, Repr

def radialWitness (U lo : ℚ) (c : Cell) : ℚ :=
  if lo = 0 then 1-U else c.radial

def point (isJ : Bool) (_U price intercept lo : ℚ) (c : Cell) : PointCertificate :=
  ⟨lo,c.radial,if isJ then c.fUpper else intercept-price*c.hi⟩

def checkCell (isJ : Bool) (U price intercept lo : ℚ) (c : Cell) : Bool :=
  checkPoint U (point isJ U price intercept lo c) &&
    (if isJ then
      if c.outside then decide (3*U < radialWitness U lo c)
      else decide (0 < c.cosUpper ∧ c.cosUpper < 1 ∧
        (cosTurnBounds (c.cosUpper/2)).2 < (radialWitness U lo c-U)/(2*U) ∧
        (c.fUpper+c.cosUpper)/2+price*c.hi < intercept)
    else true)

theorem radialWitness_le {isJ : Bool} {U price intercept lo : ℚ} {c : Cell}
    (hc : checkPoint U (point isJ U price intercept lo c) = true) :
    (radialWitness U lo c : ℝ) ≤ (U : ℝ)*DiskCovering.N20.Lower.Classification.RepeatGap.radialT U lo := by
  unfold checkPoint at hc
  have hh := of_decide_eq_true hc
  obtain ⟨hU0,hU,hlo0,hlo1,hs,hf0,hf1,hbranch⟩ := hh
  change 0 ≤ lo at hlo0
  change lo < 1/2 at hlo1
  have hU0R : (0 : ℝ) < U := by exact_mod_cast hU0
  have hUR : (U : ℝ) < 1/3 := by
    have hh := Rat.cast_lt (K := ℝ).mpr hU
    norm_num at hh ⊢
    exact hh
  by_cases hz : lo = 0
  · rw [radialWitness, ite_eq_left hz, hz, Rat.cast_zero, radialT_zero _ hU0R,
      mul_div_cancel₀ _ hU0R.ne', Rat.cast_sub, Rat.cast_one]
  · have hbranch' : 1-U < c.radial ∧ c.radial^2 < 1-U^2 ∧
        (cosTurnBounds (lo/2)).2 < (c.radial^2+1-U^2)/(2*c.radial) ∧
        U/(c.radial-U) < (sinTurnBounds
          ((point isJ U price intercept lo c).upper/2)).1 := by
      simpa [point,hz] using hbranch
    have hsR : Real.sin (Real.pi*(lo : ℝ)) < (U : ℝ) :=
      (sin_pi_enclosed lo hlo0 (by linarith [hlo1])).2.trans_lt (by exact_mod_cast hs)
    have hcR : Real.cos (Real.pi*(lo : ℝ)) <
        ((c.radial : ℝ)^2+1-(U : ℝ)^2)/(2*(c.radial : ℝ)) :=
      (cos_pi_enclosed lo hlo0 (by linarith [hlo1])).2.trans_lt (by exact_mod_cast hbranch'.2.2.1)
    have hlo1R : (lo : ℝ) < 1/2 := by
      have hh := Rat.cast_lt (K := ℝ).mpr hlo1
      norm_num at hh ⊢
      exact hh
    have hr := radial_lower hU0R hUR (by exact_mod_cast hlo0) hlo1R
      hsR (by exact_mod_cast hbranch'.1) (by exact_mod_cast hbranch'.2.1) hcR
    simpa only [radialWitness,ite_eq_right hz] using hr.le

noncomputable def value (isJ : Bool) (U a : ℝ) : ℝ := if isJ then J U a else F U a

theorem cell_sound {isJ : Bool} {U price intercept lo : ℚ} {c : Cell}
    (hp : 0 ≤ price) (hc : checkCell isJ U price intercept lo c = true)
    (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin (U : ℝ)/Real.pi)
    (hlo : (lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (hJ : isJ = true → DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a ≤ 3) :
    value isJ U a + (price : ℝ)*a < (intercept : ℝ) := by
  unfold checkCell at hc
  obtain ⟨hpoint,hextra⟩ := Bool.and_eq_true_iff.mp hc
  have hpointR := point_sound hpoint
  unfold checkPoint at hpoint
  have hpointQ := of_decide_eq_true hpoint
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hpointQ.1
  have hU : (U : ℝ) < 1/3 := by
    have hh := Rat.cast_lt (K := ℝ).mpr hpointQ.2.1
    norm_num at hh ⊢
    exact hh
  have hmono := F_antitone hU0 hU hpointR.1 hlo ha
  have hprice : (price : ℝ)*a ≤ (price : ℝ)*(c.hi : ℝ) :=
    mul_le_mul_of_nonneg_left hhi (by exact_mod_cast hp)
  cases isJ with
  | false =>
    have hf : F U a < (intercept : ℝ)-(price : ℝ)*(c.hi : ℝ) := by
      have h := hmono.trans_lt hpointR.2.2
      simpa only [point,Bool.false_eq_true,ite_false,Rat.cast_sub,Rat.cast_mul] using h
    change F U a + (price : ℝ)*a < (intercept : ℝ)
    linarith
  | true =>
    have hTa : DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a ≤ 3 := hJ rfl
    have hTgt := DiskCovering.N20.Lower.Classification.RepeatGap.radialT_gt_two hU0 hU ha0 ha
    have hrad := radialWitness_le hpoint
    have hmonoT := radialT_monotone hU0 hU hpointR.1 hlo ha
    have hradA : (radialWitness U lo c : ℝ) ≤ (U : ℝ)*DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a :=
      hrad.trans (mul_le_mul_of_nonneg_left hmonoT hU0.le)
    by_cases hout : c.outside = true
    · have hs : 3*U < radialWitness U lo c := by
        simpa only [hout,ite_true,decide_eq_true_eq] using hextra
      have hsR : 3*(U : ℝ) < (radialWitness U lo c : ℝ) := by exact_mod_cast hs
      nlinarith
    · have hs : 0 < c.cosUpper ∧ c.cosUpper < 1 ∧
          (cosTurnBounds (c.cosUpper/2)).2 < (radialWitness U lo c-U)/(2*U) ∧
          (c.fUpper+c.cosUpper)/2+price*c.hi < intercept := by
        have hf : c.outside = false := Bool.eq_false_iff.mpr hout
        simpa [hf] using hextra
      have hg0 : (0 : ℝ) < c.cosUpper := by exact_mod_cast hs.1
      have hg1 : (c.cosUpper : ℝ) < 1 := by exact_mod_cast hs.2.1
      have hcos : Real.cos (Real.pi*(c.cosUpper : ℝ)) <
          (DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)/2 := by
        have hb : ((cosTurnBounds (c.cosUpper/2)).2 : ℝ) <
            ((radialWitness U lo c : ℝ)-(U : ℝ))/(2*(U : ℝ)) := by
          exact_mod_cast hs.2.2.1
        have hd : ((radialWitness U lo c : ℝ)-(U : ℝ))/(2*(U : ℝ)) ≤
            (DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)/2 := by
          apply (div_le_iff₀ (show 0 < 2*(U : ℝ) by positivity)).2
          nlinarith only [hradA]
        exact ((cos_pi_enclosed c.cosUpper hs.1.le (by linarith)).2.trans_lt hb).trans_le hd
      have hac := Real.arccos_lt_arccos (Real.neg_one_le_cos _)
        hcos (by linarith : (DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)/2 ≤ 1)
      rw [Real.arccos_cos (by positivity : 0 ≤ Real.pi*(c.cosUpper : ℝ))
        (by nlinarith [Real.pi_pos] : Real.pi*(c.cosUpper : ℝ) ≤ Real.pi)] at hac
      have hac' : Real.arccos ((DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)/2)/Real.pi <
          (c.cosUpper : ℝ) := (div_lt_iff₀ Real.pi_pos).2 (by nlinarith only [hac])
      have hf : F U a < (c.fUpper : ℝ) := hmono.trans_lt hpointR.2.2
      have hbound : ((c.fUpper : ℝ)+(c.cosUpper : ℝ))/2+
          (price : ℝ)*(c.hi : ℝ) < (intercept : ℝ) := by exact_mod_cast hs.2.2.2
      have hJvalue : J U a = (F U a+
          Real.arccos ((DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a-1)/2)/Real.pi)/2 := by
        unfold J F
        field_simp [Real.pi_ne_zero]
      change J U a + (price : ℝ)*a < (intercept : ℝ)
      rw [hJvalue]
      linarith

def checkCells (isJ : Bool) (U price intercept stop : ℚ) : ℚ → List Cell → Bool
  | _, [] => false
  | lo, c::cs => decide (lo ≤ c.hi) && checkCell isJ U price intercept lo c &&
      if stop ≤ c.hi then decide (cs = []) else checkCells isJ U price intercept stop c.hi cs

theorem cells_sound {isJ : Bool} {U price intercept stop lo : ℚ} {cells : List Cell}
    (hp : 0 ≤ price) (hc : checkCells isJ U price intercept stop lo cells = true)
    (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin (U : ℝ)/Real.pi)
    (hlo : (lo : ℝ) ≤ a) (hstop : a ≤ (stop : ℝ))
    (hJ : isJ = true → DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a ≤ 3) :
    value isJ U a+(price : ℝ)*a < (intercept : ℝ) := by
  induction cells generalizing lo with
  | nil => simp [checkCells] at hc
  | cons c cs ih =>
    have hh : (lo ≤ c.hi) ∧ checkCell isJ U price intercept lo c = true ∧
        (if stop ≤ c.hi then decide (cs = []) else
          checkCells isJ U price intercept stop c.hi cs) = true := by
      simpa only [checkCells,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    by_cases hai : a ≤ (c.hi : ℝ)
    · exact cell_sound hp hh.2.1 a ha0 ha hlo hai hJ
    · have hnot : ¬stop ≤ c.hi := by
        intro h
        exact hai (hstop.trans (by exact_mod_cast h))
      rw [ite_eq_right hnot] at hh
      exact ih hh.2.2 (le_of_not_ge hai)

structure Line where
  isJ : Bool
  price : ℚ
  intercept : ℚ
  cells : List Cell
  deriving Repr

def check (U stop : ℚ) (line : Line) : Bool :=
  decide (0 ≤ line.price) && checkCells line.isJ U line.price line.intercept stop 0 line.cells

theorem check_sound {U stop : ℚ} {line : Line}
    (hc : check U stop line = true) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.arcsin (U : ℝ)/Real.pi) (hstop : a ≤ (stop : ℝ))
    (hJ : line.isJ = true → DiskCovering.N20.Lower.Classification.RepeatGap.radialT U a ≤ 3) :
    value line.isJ U a+(line.price : ℝ)*a < (line.intercept : ℝ) := by
  unfold check at hc
  obtain ⟨hp,hcells⟩ := Bool.and_eq_true_iff.mp hc
  exact cells_sound (of_decide_eq_true hp) hcells a ha0 ha
    (by simpa using ha0) hstop hJ

end DiskCovering.N20.Lower.Classification.SupportLines
