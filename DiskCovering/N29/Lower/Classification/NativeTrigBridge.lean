module

public import DiskCovering.N29.Lower.Classification.NativeBridge
public import DiskCovering.N29.Lower.Classification.AnnularRimLeaf
public import DiskCovering.N29.Lower.B17.Bridge.EndpointTerms
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NativeTrigBridge

open NativeBridge (toRat ofRat toRat_ofRat ofRat_den_pos toRat_zero toRat_one
  toRat_mkNorm mkNorm_den_pos add_den_pos sub_den_pos mul_den_pos
  toRat_add toRat_sub toRat_mul q_le_iff q_eq_iff)

/-! ### 1. Extra `NativeKernel.Q` & `NativeKernel.Bounds` bridge lemmas -/

theorem div_den_pos (a b : NativeKernel.Q) : 0 < (NativeKernel.Q.div a b).den := by
  unfold NativeKernel.Q.div
  split_ifs
  · decide
  · exact mkNorm_den_pos _ _
  · exact mkNorm_den_pos _ _

theorem toRat_div {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.div a b) = toRat a / toRat b := by
  unfold NativeKernel.Q.div
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  by_cases h0 : b.num = 0
  · simp [h0, toRat, NativeKernel.Q.zero]
  · have hbeq : (b.num == 0) = false := by simp [h0]
    rw [hbeq, ite_eq_right Bool.false_ne_true]
    have hbnz : 0 < b.num.natAbs := Int.natAbs_pos.mpr h0
    by_cases hpos : b.num > 0
    · rw [ite_eq_left hpos, toRat_mkNorm _ _ (Nat.mul_pos ha hbnz), toRat, toRat]
      have hnat : (b.num.natAbs : ℚ) = (b.num : ℚ) := by
        have h1 : (b.num.natAbs : Int) = b.num := Int.natAbs_of_nonneg (le_of_lt hpos)
        rw [← Int.cast_natCast, h1]
      push_cast; rw [hnat]
      have hbn : (b.num : ℚ) ≠ 0 := by exact_mod_cast h0
      field_simp
    · rw [ite_eq_right hpos, toRat_mkNorm _ _ (Nat.mul_pos ha hbnz), toRat, toRat]
      have hneg : b.num < 0 := by omega
      have hnat : (b.num.natAbs : ℚ) = -(b.num : ℚ) := by
        have h1 : (b.num.natAbs : Int) = -b.num := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        rw [← Int.cast_natCast, h1, Int.cast_neg]
      push_cast; rw [hnat]
      have hbn : (b.num : ℚ) ≠ 0 := by exact_mod_cast h0
      field_simp

theorem sq_den_pos (a : NativeKernel.Q) : 0 < (NativeKernel.Q.sq a).den := mul_den_pos a a

theorem toRat_sq {a : NativeKernel.Q} (ha : 0 < a.den) :
    toRat (NativeKernel.Q.sq a) = (toRat a) ^ 2 := by
  unfold NativeKernel.Q.sq; rw [toRat_mul ha ha, sq]

theorem q_lt_iff {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    NativeKernel.Q.lt a b = true ↔ toRat a < toRat b := by
  unfold NativeKernel.Q.lt toRat
  have ha' : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  have hb' : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast hb
  rw [decide_eq_true_eq, div_lt_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

theorem min_den_pos {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (NativeKernel.Q.min a b).den := by
  unfold NativeKernel.Q.min; split_ifs <;> assumption

theorem max_den_pos {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (NativeKernel.Q.max a b).den := by
  unfold NativeKernel.Q.max; split_ifs <;> assumption

theorem toRat_min {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.min a b) = min (toRat a) (toRat b) := by
  unfold NativeKernel.Q.min
  by_cases h : NativeKernel.Q.le a b = true
  · rw [ite_eq_left h, min_eq_left ((q_le_iff ha hb).mp h)]
  · rw [ite_eq_right h]
    have hlt : toRat b < toRat a := lt_of_not_ge (mt (q_le_iff ha hb).mpr h)
    rw [min_eq_right (le_of_lt hlt)]

theorem toRat_max {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.max a b) = max (toRat a) (toRat b) := by
  unfold NativeKernel.Q.max
  by_cases h : NativeKernel.Q.le a b = true
  · rw [ite_eq_left h, max_eq_right ((q_le_iff ha hb).mp h)]
  · rw [ite_eq_right h]
    have hlt : toRat b < toRat a := lt_of_not_ge (mt (q_le_iff ha hb).mpr h)
    rw [max_eq_left (le_of_lt hlt)]

theorem abs_den_pos {a : NativeKernel.Q} (ha : 0 < a.den) : 0 < (NativeKernel.Q.abs a).den := by
  unfold NativeKernel.Q.abs; split_ifs <;> exact ha

theorem toRat_abs {a : NativeKernel.Q} (ha : 0 < a.den) :
    toRat (NativeKernel.Q.abs a) = |toRat a| := by
  unfold NativeKernel.Q.abs toRat
  have hd : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  by_cases h : a.num < 0
  · rw [ite_eq_left h]
    have hq : (a.num : ℚ) / (a.den : ℚ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) hd
    rw [abs_of_neg hq]; push_cast; ring
  · rw [ite_eq_right h]
    have hq : 0 ≤ (a.num : ℚ) / (a.den : ℚ) := div_nonneg (by exact_mod_cast (by omega : 0 ≤ a.num)) (le_of_lt hd)
    rw [abs_of_nonneg hq]

theorem half_den_pos {a : NativeKernel.Q} (ha : 0 < a.den) : 0 < (NativeKernel.Q.half a).den := by
  unfold NativeKernel.Q.half
  split_ifs
  · exact ha
  · exact Nat.mul_pos ha (by decide)

theorem toRat_half {a : NativeKernel.Q} (ha : 0 < a.den) :
    toRat (NativeKernel.Q.half a) = toRat a / 2 := by
  unfold NativeKernel.Q.half toRat
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  by_cases h : a.num % 2 = 0
  · have hb : (a.num % 2 == 0) = true := by simp [h]
    simp only [hb, ite_true]
    have hdvd : (2 : Int) ∣ a.num := Int.dvd_of_emod_eq_zero h
    have ht : a.num.tdiv 2 * 2 = a.num := by
      rw [Int.tdiv_eq_ediv_of_dvd hdvd, Int.ediv_mul_cancel hdvd]
    have hq : ((a.num.tdiv 2 : Int) : ℚ) * 2 = (a.num : ℚ) := by exact_mod_cast ht
    field_simp; linarith
  · have hb : (a.num % 2 == 0) = false := by simp [h]
    simp only [hb, Bool.false_eq_true, ite_false]; push_cast; ring

theorem mid_den_pos (a b : NativeKernel.Q) : 0 < (NativeKernel.Q.mid a b).den :=
  half_den_pos (add_den_pos a b)

theorem toRat_mid {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.mid a b) = (toRat a + toRat b) / 2 := by
  unfold NativeKernel.Q.mid
  rw [toRat_half (add_den_pos a b), toRat_add ha hb]

theorem q_num_nonneg_iff {a : NativeKernel.Q} (ha : 0 < a.den) :
    0 ≤ a.num ↔ 0 ≤ toRat a := by
  unfold toRat
  have hd : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  rw [le_div_iff₀ hd, zero_mul]
  exact_mod_cast Iff.rfl

theorem q_num_eq_zero_iff {a : NativeKernel.Q} (ha : 0 < a.den) :
    a.num = 0 ↔ toRat a = 0 := by
  unfold toRat
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  rw [div_eq_zero_iff]
  constructor
  · intro h; left; exact_mod_cast h
  · rintro (h | h)
    · exact_mod_cast h
    · exact (hd h).elim

def ofBounds (b : Exact.Interval.Bounds) : NativeKernel.Bounds :=
  ⟨ofRat b.lo, ofRat b.hi⟩

def toBounds (b : NativeKernel.Bounds) : Exact.Interval.Bounds :=
  ⟨toRat b.lo, toRat b.hi⟩

def ValidB (b : NativeKernel.Bounds) : Prop :=
  0 < b.lo.den ∧ 0 < b.hi.den

theorem ofBounds_valid (b : Exact.Interval.Bounds) : ValidB (ofBounds b) :=
  ⟨ofRat_den_pos b.lo, ofRat_den_pos b.hi⟩

theorem toBounds_ofBounds (b : Exact.Interval.Bounds) : toBounds (ofBounds b) = b := by
  cases b; simp [toBounds, ofBounds, toRat_ofRat]

theorem leftHalf_valid {b : NativeKernel.Bounds} (hb : ValidB b) : ValidB b.leftHalf :=
  ⟨hb.1, mid_den_pos b.lo b.hi⟩

theorem rightHalf_valid {b : NativeKernel.Bounds} (hb : ValidB b) : ValidB b.rightHalf :=
  ⟨mid_den_pos b.lo b.hi, hb.2⟩

theorem toBounds_leftHalf {b : NativeKernel.Bounds} (hb : ValidB b) :
    toBounds b.leftHalf = Geometry.Circle.HarmonicCapTree.leftHalf (toBounds b) := by
  simp [toBounds, NativeKernel.Bounds.leftHalf, Geometry.Circle.HarmonicCapTree.leftHalf,
    Geometry.Circle.HarmonicCapTree.midpoint, toRat_mid hb.1 hb.2]

theorem toBounds_rightHalf {b : NativeKernel.Bounds} (hb : ValidB b) :
    toBounds b.rightHalf = Geometry.Circle.HarmonicCapTree.rightHalf (toBounds b) := by
  simp [toBounds, NativeKernel.Bounds.rightHalf, Geometry.Circle.HarmonicCapTree.rightHalf,
    Geometry.Circle.HarmonicCapTree.midpoint, toRat_mid hb.1 hb.2]

theorem toRat_width {b : NativeKernel.Bounds} (hb : ValidB b) :
    toRat b.width = (toBounds b).hi - (toBounds b).lo :=
  toRat_sub hb.2 hb.1

theorem scaleLo_den_pos (b : NativeKernel.Bounds) (c : NativeKernel.Q) :
    0 < (b.scaleLo c).den := by
  unfold NativeKernel.Bounds.scaleLo; split_ifs <;> exact mul_den_pos _ _

theorem addRaw_den_pos {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (NativeKernel.Q.addRaw a b).den := by
  unfold NativeKernel.Q.addRaw; split_ifs; exact ha; exact Nat.mul_pos ha hb

theorem toRat_addRaw {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.addRaw a b) = toRat a + toRat b := by
  unfold NativeKernel.Q.addRaw toRat
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  by_cases h : a.den = b.den
  · simp only [h, beq_self_eq_true, ite_true, Int.cast_add]; ring
  · have hbf : (a.den == b.den) = false := by simp [h]
    simp only [hbf, Bool.false_eq_true, ite_false]
    push_cast; field_simp

theorem subRaw_den_pos {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (NativeKernel.Q.subRaw a b).den := by
  unfold NativeKernel.Q.subRaw; split_ifs; exact ha; exact Nat.mul_pos ha hb

theorem toRat_subRaw {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    toRat (NativeKernel.Q.subRaw a b) = toRat a - toRat b := by
  unfold NativeKernel.Q.subRaw toRat
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  by_cases h : a.den = b.den
  · simp only [h, beq_self_eq_true, ite_true, Int.cast_sub]; ring
  · have hbf : (a.den == b.den) = false := by simp [h]
    simp only [hbf, Bool.false_eq_true, ite_false]
    push_cast; field_simp

theorem mulRaw_den_pos {a b : NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (NativeKernel.Q.mulRaw a b).den := by
  unfold NativeKernel.Q.mulRaw; split_ifs; decide; exact Nat.mul_pos ha hb

theorem toRat_mulRaw {a b : NativeKernel.Q} (_ha : 0 < a.den) (_hb : 0 < b.den) :
    toRat (NativeKernel.Q.mulRaw a b) = toRat a * toRat b := by
  unfold NativeKernel.Q.mulRaw toRat NativeKernel.Q.zero
  by_cases h : (a.num == 0 || b.num == 0) = true
  · simp only [h, ite_true, Int.cast_zero, Nat.cast_one, zero_div]
    rcases Bool.or_eq_true_iff.mp h with ha0 | hb0
    · simp [beq_iff_eq.mp ha0]
    · simp [beq_iff_eq.mp hb0]
  · simp only [h, Bool.false_eq_true, ite_false]; push_cast; ring

theorem sqRaw_den_pos {a : NativeKernel.Q} (ha : 0 < a.den) :
    0 < (NativeKernel.Q.sqRaw a).den := mulRaw_den_pos ha ha

theorem toRat_sqRaw {a : NativeKernel.Q} (ha : 0 < a.den) :
    toRat (NativeKernel.Q.sqRaw a) = (toRat a) ^ 2 := by
  unfold NativeKernel.Q.sqRaw; rw [toRat_mulRaw ha ha, sq]

theorem div4Raw_den_pos {a : NativeKernel.Q} (ha : 0 < a.den) :
    0 < (NativeKernel.Q.div4Raw a).den := by
  unfold NativeKernel.Q.div4Raw; split_ifs; decide; exact Nat.mul_pos ha (by decide)

theorem toRat_div4Raw {a : NativeKernel.Q} (_ha : 0 < a.den) :
    toRat (NativeKernel.Q.div4Raw a) = toRat a / 4 := by
  unfold NativeKernel.Q.div4Raw toRat NativeKernel.Q.zero
  by_cases h : a.num = 0
  · simp [h]
  · have hbf : (a.num == 0) = false := by simp [h]
    simp only [hbf, Bool.false_eq_true, ite_false]; push_cast; ring

theorem scaleLoRaw_den_pos {b : NativeKernel.Bounds} {c : NativeKernel.Q}
    (hb : ValidB b) (hc : 0 < c.den) :
    0 < (b.scaleLoRaw c).den := by
  unfold NativeKernel.Bounds.scaleLoRaw; split_ifs
  · exact mulRaw_den_pos hc hb.1
  · exact mulRaw_den_pos hc hb.2

theorem toRat_scaleLoRaw {b : NativeKernel.Bounds} {c : NativeKernel.Q}
    (hb : ValidB b) (hc : 0 < c.den) (hle : toRat b.lo ≤ toRat b.hi) :
    toRat (b.scaleLoRaw c) = (Exact.Interval.scaleBounds (toBounds b) (toRat c)).lo := by
  unfold NativeKernel.Bounds.scaleLoRaw Exact.Interval.scaleBounds
    Exact.Interval.mulBounds Exact.Interval.pointBounds toBounds
  dsimp only
  simp only [min_self]
  by_cases h : c.num ≥ 0
  · rw [ite_eq_left h, toRat_mulRaw hc hb.1]
    have hc0 : 0 ≤ toRat c := (q_num_nonneg_iff hc).mp h
    rw [mul_comm (toRat c), min_eq_left (mul_le_mul_of_nonneg_right hle hc0)]
  · rw [ite_eq_right h, toRat_mulRaw hc hb.2]
    have hc0 : toRat c ≤ 0 := le_of_lt (lt_of_not_ge (mt (q_num_nonneg_iff hc).mpr h))
    rw [mul_comm (toRat c), min_eq_right (mul_le_mul_of_nonpos_right hle hc0)]

theorem toRat_scaleLo {b : NativeKernel.Bounds} {c : NativeKernel.Q}
    (hb : ValidB b) (hc : 0 < c.den) (hle : toRat b.lo ≤ toRat b.hi) :
    toRat (b.scaleLo c) = (Exact.Interval.scaleBounds (toBounds b) (toRat c)).lo := by
  unfold NativeKernel.Bounds.scaleLo Exact.Interval.scaleBounds
    Exact.Interval.mulBounds Exact.Interval.pointBounds toBounds
  dsimp only
  simp only [min_self]
  by_cases h : c.num ≥ 0
  · rw [ite_eq_left h, toRat_mul hc hb.1]
    have hc0 : 0 ≤ toRat c := (q_num_nonneg_iff hc).mp h
    rw [mul_comm (toRat c), min_eq_left (mul_le_mul_of_nonneg_right hle hc0)]
  · rw [ite_eq_right h, toRat_mul hc hb.2]
    have hc0 : toRat c ≤ 0 := le_of_lt (lt_of_not_ge (mt (q_num_nonneg_iff hc).mpr h))
    rw [mul_comm (toRat c), min_eq_right (mul_le_mul_of_nonpos_right hle hc0)]

/-! ### 2. `NativeKernel.Trig` ↔ `RationalTrig` / `InverseTrigUpper` / `TenInnerRadial` -/

private theorem integerTaylor_den_pos (sine : Bool) (n : Int) (d : Nat) (hd : 0 < d) (k : Nat) :
    0 < (NativeKernel.Trig.integerTaylor sine n d k).2.2 := by
  induction k with
  | zero =>
    cases sine
    · change (0 : Int) < 1; decide
    · change (0 : Int) < (d : Int); exact_mod_cast hd
  | succ k ih =>
    unfold NativeKernel.Trig.integerTaylor
    dsimp only
    have hd' : (0 : Int) < (d : Int) := by exact_mod_cast hd
    have hf : (0 : Int) < (NativeKernel.Trig.taylorFactor sine k : Int) := by
      unfold NativeKernel.Trig.taylorFactor; cases sine <;> simp <;> positivity
    exact mul_pos ih (mul_pos (mul_pos hd' hd') hf)

theorem integerTaylor_ratio_eq (sine : Bool) (x : NativeKernel.Q) (hx : 0 < x.den) (k : Nat) :
    let (term, sum, den) := NativeKernel.Trig.integerTaylor sine x.num x.den k
    ((term : ℚ) / (den : ℚ), (sum : ℚ) / (den : ℚ)) =
      if sine then Exact.Interval.RationalTrig.sinTaylorState (toRat x) k
      else Exact.Interval.RationalTrig.cosTaylorState (toRat x) k := by
  induction k with
  | zero =>
    cases sine <;> simp [NativeKernel.Trig.integerTaylor, Exact.Interval.RationalTrig.sinTaylorState,
      Exact.Interval.RationalTrig.cosTaylorState, toRat]
  | succ k ih =>
    set st := NativeKernel.Trig.integerTaylor sine x.num x.den k
    have hden : 0 < st.2.2 := integerTaylor_den_pos sine x.num x.den hx k
    have hden' : (st.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
    have hfpos : 0 < NativeKernel.Trig.taylorFactor sine k := by
      unfold NativeKernel.Trig.taylorFactor; cases sine <;> simp
    have hf' : (NativeKernel.Trig.taylorFactor sine k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hfpos
    have hxn : (x.num : ℚ) = toRat x * (x.den : ℚ) := by
      unfold toRat; field_simp
    have hstep :
        (((-st.1 * (x.num * x.num) : Int) : ℚ) / ((st.2.2 * ((x.den : Int) * (x.den : Int) * (NativeKernel.Trig.taylorFactor sine k : Int)) : Int) : ℚ),
         ((st.2.1 * ((x.den : Int) * (x.den : Int) * (NativeKernel.Trig.taylorFactor sine k : Int)) + -st.1 * (x.num * x.num) : Int) : ℚ) /
           ((st.2.2 * ((x.den : Int) * (x.den : Int) * (NativeKernel.Trig.taylorFactor sine k : Int)) : Int) : ℚ)) =
        (-((st.1 : ℚ) / (st.2.2 : ℚ)) * (toRat x) ^ 2 / (NativeKernel.Trig.taylorFactor sine k : ℚ),
          ((st.2.1 : ℚ) / (st.2.2 : ℚ)) + (-((st.1 : ℚ) / (st.2.2 : ℚ)) * (toRat x) ^ 2 / (NativeKernel.Trig.taylorFactor sine k : ℚ))) := by
      push_cast; rw [hxn]; exact Prod.ext (by field_simp) (by field_simp)
    cases sine
    · simp only [Bool.false_eq_true, ite_false] at ih ⊢
      rw [Exact.Interval.RationalTrig.cosTaylorState, ← ih]
      simpa only [NativeKernel.Trig.integerTaylor, NativeKernel.Trig.taylorFactor,
        Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hstep
    · simp only [ite_true] at ih ⊢
      rw [Exact.Interval.RationalTrig.sinTaylorState, ← ih]
      simpa only [NativeKernel.Trig.integerTaylor, NativeKernel.Trig.taylorFactor,
        ite_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hstep

theorem sinRadianBounds_valid (x : NativeKernel.Q) :
    0 < (NativeKernel.Trig.sinRadianBounds x).1.den ∧ 0 < (NativeKernel.Trig.sinRadianBounds x).2.den :=
  ⟨sub_den_pos _ _, add_den_pos _ _⟩

theorem cosRadianBounds_valid (x : NativeKernel.Q) :
    0 < (NativeKernel.Trig.cosRadianBounds x).1.den ∧ 0 < (NativeKernel.Trig.cosRadianBounds x).2.den :=
  ⟨sub_den_pos _ _, add_den_pos _ _⟩

theorem toRat_sinRadianBounds {x : NativeKernel.Q} (hx : 0 < x.den) :
    (toRat (NativeKernel.Trig.sinRadianBounds x).1, toRat (NativeKernel.Trig.sinRadianBounds x).2) =
      Exact.Interval.RationalTrig.sinRadianBounds (toRat x) := by
  unfold NativeKernel.Trig.sinRadianBounds Exact.Interval.RationalTrig.sinRadianBounds
    Exact.Interval.RationalTrig.sinTaylor
  set st := NativeKernel.Trig.integerTaylor true x.num x.den 24
  have hden : 0 < st.2.2 := integerTaylor_den_pos true x.num x.den hx 24
  have hnat : 0 < st.2.2.toNat := by omega
  have hcast : ((st.2.2.toNat : Nat) : ℚ) = (st.2.2 : ℚ) := by
    have : (st.2.2.toNat : Int) = st.2.2 := Int.toNat_of_nonneg (le_of_lt hden)
    exact_mod_cast this
  have hr : (st.2.1 : ℚ) / (st.2.2 : ℚ) = (Exact.Interval.RationalTrig.sinTaylorState (toRat x) 24).2 := by
    have h := congrArg Prod.snd (integerTaylor_ratio_eq true x hx 24)
    simp only [ite_true] at h
    exact h
  have herr : toRat NativeKernel.Trig.radianError = Exact.Interval.RationalTrig.radianError := by
    norm_num [toRat, NativeKernel.Trig.radianError, Exact.Interval.RationalTrig.radianError]
  have herrPos : 0 < NativeKernel.Trig.radianError.den := by decide
  rw [toRat_sub (mkNorm_den_pos _ _) herrPos, toRat_add (mkNorm_den_pos _ _) herrPos,
      toRat_mkNorm _ _ hnat, hcast, hr, herr]

theorem toRat_cosRadianBounds {x : NativeKernel.Q} (hx : 0 < x.den) :
    (toRat (NativeKernel.Trig.cosRadianBounds x).1, toRat (NativeKernel.Trig.cosRadianBounds x).2) =
      Exact.Interval.RationalTrig.cosRadianBounds (toRat x) := by
  unfold NativeKernel.Trig.cosRadianBounds Exact.Interval.RationalTrig.cosRadianBounds
    Exact.Interval.RationalTrig.cosTaylor
  set st := NativeKernel.Trig.integerTaylor false x.num x.den 24
  have hden : 0 < st.2.2 := integerTaylor_den_pos false x.num x.den hx 24
  have hnat : 0 < st.2.2.toNat := by omega
  have hcast : ((st.2.2.toNat : Nat) : ℚ) = (st.2.2 : ℚ) := by
    have : (st.2.2.toNat : Int) = st.2.2 := Int.toNat_of_nonneg (le_of_lt hden)
    exact_mod_cast this
  have hr : (st.2.1 : ℚ) / (st.2.2 : ℚ) = (Exact.Interval.RationalTrig.cosTaylorState (toRat x) 24).2 := by
    have h := congrArg Prod.snd (integerTaylor_ratio_eq false x hx 24)
    simp only [Bool.false_eq_true, ite_false] at h
    exact h
  have herr : toRat NativeKernel.Trig.radianError = Exact.Interval.RationalTrig.radianError := by
    norm_num [toRat, NativeKernel.Trig.radianError, Exact.Interval.RationalTrig.radianError]
  have herrPos : 0 < NativeKernel.Trig.radianError.den := by decide
  rw [toRat_sub (mkNorm_den_pos _ _) herrPos, toRat_add (mkNorm_den_pos _ _) herrPos,
      toRat_mkNorm _ _ hnat, hcast, hr, herr]

theorem sinLoRaw_den_pos {x : NativeKernel.Q} (hx : 0 < x.den) :
    0 < (NativeKernel.Trig.sinLoRaw x).den := by
  unfold NativeKernel.Trig.sinLoRaw
  split_ifs
  · decide
  · have hd := integerTaylor_den_pos true x.num x.den hx 24
    have hnat : 0 < (NativeKernel.Trig.integerTaylor true x.num x.den 24).2.2.toNat := by
      have : ((NativeKernel.Trig.integerTaylor true x.num x.den 24).2.2.toNat : Int) =
          (NativeKernel.Trig.integerTaylor true x.num x.den 24).2.2 :=
        Int.toNat_of_nonneg (le_of_lt hd)
      omega
    exact Nat.mul_pos hnat (by decide)

theorem sinHiRaw_den_pos {x : NativeKernel.Q} (hx : 0 < x.den) :
    0 < (NativeKernel.Trig.sinHiRaw x).den := by
  unfold NativeKernel.Trig.sinHiRaw
  split_ifs
  · decide
  · have hd := integerTaylor_den_pos true x.num x.den hx 24
    have hnat : 0 < (NativeKernel.Trig.integerTaylor true x.num x.den 24).2.2.toNat := by
      have : ((NativeKernel.Trig.integerTaylor true x.num x.den 24).2.2.toNat : Int) =
          (NativeKernel.Trig.integerTaylor true x.num x.den 24).2.2 :=
        Int.toNat_of_nonneg (le_of_lt hd)
      omega
    exact Nat.mul_pos hnat (by decide)

theorem toRat_sinLoRaw {x : NativeKernel.Q} (hx : 0 < x.den) :
    toRat (NativeKernel.Trig.sinLoRaw x) = (Exact.Interval.RationalTrig.sinRadianBounds (toRat x)).1 := by
  unfold NativeKernel.Trig.sinLoRaw Exact.Interval.RationalTrig.sinRadianBounds
    Exact.Interval.RationalTrig.sinTaylor
  by_cases h0 : x.num = 0
  · have hx0 : toRat x = 0 := (q_num_eq_zero_iff hx).mp h0
    simp only [h0, beq_self_eq_true, ite_true, hx0]
    norm_num [toRat, Exact.Interval.RationalTrig.radianError, Exact.Interval.RationalTrig.sinTaylorState]
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ite_false]
    set st := NativeKernel.Trig.integerTaylor true x.num x.den 24
    have hden : 0 < st.2.2 := integerTaylor_den_pos true x.num x.den hx 24
    have hcast : ((st.2.2.toNat : Nat) : ℚ) = (st.2.2 : ℚ) := by
      have : (st.2.2.toNat : Int) = st.2.2 := Int.toNat_of_nonneg (le_of_lt hden)
      exact_mod_cast this
    have hr : (st.2.1 : ℚ) / (st.2.2 : ℚ) = (Exact.Interval.RationalTrig.sinTaylorState (toRat x) 24).2 := by
      have h := congrArg Prod.snd (integerTaylor_ratio_eq true x hx 24)
      simp only [ite_true] at h; exact h
    have hd' : (st.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden
    rw [← hr]
    unfold toRat NativeKernel.Trig.radianErrDen Exact.Interval.RationalTrig.radianError
    push_cast; rw [hcast]; field_simp

theorem toRat_sinHiRaw {x : NativeKernel.Q} (hx : 0 < x.den) :
    toRat (NativeKernel.Trig.sinHiRaw x) = (Exact.Interval.RationalTrig.sinRadianBounds (toRat x)).2 := by
  unfold NativeKernel.Trig.sinHiRaw Exact.Interval.RationalTrig.sinRadianBounds
    Exact.Interval.RationalTrig.sinTaylor
  by_cases h0 : x.num = 0
  · have hx0 : toRat x = 0 := (q_num_eq_zero_iff hx).mp h0
    simp only [h0, beq_self_eq_true, ite_true, hx0]
    norm_num [toRat, Exact.Interval.RationalTrig.radianError, Exact.Interval.RationalTrig.sinTaylorState]
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ite_false]
    set st := NativeKernel.Trig.integerTaylor true x.num x.den 24
    have hden : 0 < st.2.2 := integerTaylor_den_pos true x.num x.den hx 24
    have hcast : ((st.2.2.toNat : Nat) : ℚ) = (st.2.2 : ℚ) := by
      have : (st.2.2.toNat : Int) = st.2.2 := Int.toNat_of_nonneg (le_of_lt hden)
      exact_mod_cast this
    have hr : (st.2.1 : ℚ) / (st.2.2 : ℚ) = (Exact.Interval.RationalTrig.sinTaylorState (toRat x) 24).2 := by
      have h := congrArg Prod.snd (integerTaylor_ratio_eq true x hx 24)
      simp only [ite_true] at h; exact h
    have hd' : (st.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden
    rw [← hr]
    unfold toRat NativeKernel.Trig.radianErrDen Exact.Interval.RationalTrig.radianError
    push_cast; rw [hcast]; field_simp

theorem cosLoGe_iff {x c : NativeKernel.Q} (hx : 0 < x.den) (hc : 0 < c.den) :
    NativeKernel.Trig.cosLoGe x c = true ↔
      toRat c ≤ (Exact.Interval.RationalTrig.cosRadianBounds (toRat x)).1 := by
  unfold NativeKernel.Trig.cosLoGe Exact.Interval.RationalTrig.cosRadianBounds
    Exact.Interval.RationalTrig.cosTaylor
  have hc' : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
  have herr : (0 : ℚ) < (NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [NativeKernel.Trig.radianErrDen]
  have herrEq : Exact.Interval.RationalTrig.radianError = 1 / (NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [Exact.Interval.RationalTrig.radianError, NativeKernel.Trig.radianErrDen]
  by_cases h0 : x.num = 0
  · have hx0 : toRat x = 0 := (q_num_eq_zero_iff hx).mp h0
    simp only [h0, beq_self_eq_true, ite_true, hx0, decide_eq_true_eq]
    have hcos0 : (Exact.Interval.RationalTrig.cosTaylorState 0 24).2 = 1 := by
      norm_num [Exact.Interval.RationalTrig.cosTaylorState]
    rw [hcos0, herrEq, toRat]
    constructor <;> intro h
    · have hq : ((c.num * NativeKernel.Trig.radianErrDen + (c.den : Int) : Int) : ℚ) ≤
          (((c.den : Int) * NativeKernel.Trig.radianErrDen : Int) : ℚ) := by exact_mod_cast h
      push_cast at hq
      have hmul := mul_pos hc' herr
      rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt hc') (ne_of_gt herr), div_le_iff₀ hmul]
      linarith
    · have hmul := mul_pos hc' herr
      rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt hc') (ne_of_gt herr), div_le_iff₀ hmul] at h
      exact_mod_cast (by linarith : (c.num : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) + (c.den : ℚ) ≤
        (c.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ))
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    set st := NativeKernel.Trig.integerTaylor false x.num x.den 24
    have hden : 0 < st.2.2 := integerTaylor_den_pos false x.num x.den hx 24
    have hden' : (0 : ℚ) < (st.2.2 : ℚ) := by exact_mod_cast hden
    have hr : (st.2.1 : ℚ) / (st.2.2 : ℚ) = (Exact.Interval.RationalTrig.cosTaylorState (toRat x) 24).2 := by
      have h := congrArg Prod.snd (integerTaylor_ratio_eq false x hx 24)
      simp only [Bool.false_eq_true, ite_false] at h; exact h
    rw [← hr, herrEq, toRat]
    have hpos1 : (0 : ℚ) < (c.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) := mul_pos hc' herr
    rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt hc') (ne_of_gt herr), div_le_div_iff₀ hpos1 hden']
    constructor <;> intro h
    · have hq : (((c.num * NativeKernel.Trig.radianErrDen + (c.den : Int)) * st.2.2 : Int) : ℚ) ≤
          ((st.2.1 * ((c.den : Int) * NativeKernel.Trig.radianErrDen) : Int) : ℚ) := by exact_mod_cast h
      push_cast at hq; linarith
    · exact_mod_cast (by linarith :
        ((c.num : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ) ≤
        (st.2.1 : ℚ) * ((c.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ)))

theorem cosHiLe_iff {x c : NativeKernel.Q} (hx : 0 < x.den) (hc : 0 < c.den) :
    NativeKernel.Trig.cosHiLe x c = true ↔
      (Exact.Interval.RationalTrig.cosRadianBounds (toRat x)).2 ≤ toRat c := by
  unfold NativeKernel.Trig.cosHiLe Exact.Interval.RationalTrig.cosRadianBounds
    Exact.Interval.RationalTrig.cosTaylor
  have hc' : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
  have herr : (0 : ℚ) < (NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [NativeKernel.Trig.radianErrDen]
  have herrEq : Exact.Interval.RationalTrig.radianError = 1 / (NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [Exact.Interval.RationalTrig.radianError, NativeKernel.Trig.radianErrDen]
  by_cases h0 : x.num = 0
  · have hx0 : toRat x = 0 := (q_num_eq_zero_iff hx).mp h0
    simp only [h0, beq_self_eq_true, ite_true, hx0, decide_eq_true_eq]
    have hcos0 : (Exact.Interval.RationalTrig.cosTaylorState 0 24).2 = 1 := by
      norm_num [Exact.Interval.RationalTrig.cosTaylorState]
    rw [hcos0, herrEq, toRat]
    constructor <;> intro h
    · have hq : (((c.den : Int) * NativeKernel.Trig.radianErrDen : Int) : ℚ) ≤
          ((c.num * NativeKernel.Trig.radianErrDen - (c.den : Int) : Int) : ℚ) := by exact_mod_cast h
      push_cast at hq
      have hmul := mul_pos hc' herr
      rw [← le_sub_iff_add_le, div_sub_div _ _ (ne_of_gt hc') (ne_of_gt herr), le_div_iff₀ hmul]
      linarith
    · have hmul := mul_pos hc' herr
      rw [← le_sub_iff_add_le, div_sub_div _ _ (ne_of_gt hc') (ne_of_gt herr), le_div_iff₀ hmul] at h
      exact_mod_cast (by linarith : (c.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) ≤
        (c.num : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) - (c.den : ℚ))
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    set st := NativeKernel.Trig.integerTaylor false x.num x.den 24
    have hden : 0 < st.2.2 := integerTaylor_den_pos false x.num x.den hx 24
    have hden' : (0 : ℚ) < (st.2.2 : ℚ) := by exact_mod_cast hden
    have hr : (st.2.1 : ℚ) / (st.2.2 : ℚ) = (Exact.Interval.RationalTrig.cosTaylorState (toRat x) 24).2 := by
      have h := congrArg Prod.snd (integerTaylor_ratio_eq false x hx 24)
      simp only [Bool.false_eq_true, ite_false] at h; exact h
    rw [← hr, herrEq, toRat]
    have hpos1 : (0 : ℚ) < (c.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) := mul_pos hc' herr
    rw [← le_sub_iff_add_le, div_sub_div _ _ (ne_of_gt hc') (ne_of_gt herr), div_le_div_iff₀ hden' hpos1]
    constructor <;> intro h
    · have hq : ((st.2.1 * ((c.den : Int) * NativeKernel.Trig.radianErrDen) : Int) : ℚ) ≤
          (((c.num * NativeKernel.Trig.radianErrDen - (c.den : Int)) * st.2.2 : Int) : ℚ) := by exact_mod_cast h
      push_cast at hq; linarith
    · exact_mod_cast (by linarith :
        (st.2.1 : ℚ) * ((c.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ)) ≤
        ((c.num : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) - (c.den : ℚ)) * (st.2.2 : ℚ))

theorem checkCosRadian_eq {x lo hi : NativeKernel.Q} (hx : 0 < x.den) (hlo : 0 < lo.den) (hhi : 0 < hi.den) :
    NativeKernel.Trig.checkCosRadian x lo hi =
      Exact.Interval.RationalTrig.checkCosRadian (toRat x) (toRat lo) (toRat hi) := by
  apply Bool.eq_iff_iff.mpr
  unfold NativeKernel.Trig.checkCosRadian NativeKernel.Trig.checkTaylorInt
    Exact.Interval.RationalTrig.checkCosRadian Exact.Interval.RationalTrig.cosRadianBounds
    Exact.Interval.RationalTrig.cosTaylor
  have hx' : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hx
  have hlo' : (0 : ℚ) < (lo.den : ℚ) := by exact_mod_cast hlo
  have hhi' : (0 : ℚ) < (hi.den : ℚ) := by exact_mod_cast hhi
  have herr : (0 : ℚ) < (NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [NativeKernel.Trig.radianErrDen]
  have herrEq : Exact.Interval.RationalTrig.radianError = 1 / (NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [Exact.Interval.RationalTrig.radianError, NativeKernel.Trig.radianErrDen]
  have habs : x.num.natAbs ≤ 7 * x.den ↔ |toRat x| ≤ 7 := by
    unfold toRat
    rw [abs_div, abs_of_pos hx', div_le_iff₀ hx', ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Iff.rfl
  by_cases hle : x.num.natAbs ≤ 7 * x.den
  · simp only [hle, ite_true, decide_eq_true_eq, habs.mp hle, true_and]
    set st := NativeKernel.Trig.integerTaylor false x.num x.den 24
    have hden : 0 < st.2.2 := integerTaylor_den_pos false x.num x.den hx 24
    have hden' : (0 : ℚ) < (st.2.2 : ℚ) := by exact_mod_cast hden
    have hr : (st.2.1 : ℚ) / (st.2.2 : ℚ) = (Exact.Interval.RationalTrig.cosTaylorState (toRat x) 24).2 := by
      have h := congrArg Prod.snd (integerTaylor_ratio_eq false x hx 24)
      simp only [Bool.false_eq_true, ite_false] at h; exact h
    rw [← hr, herrEq, toRat, toRat]
    have hpl : (0 : ℚ) < (lo.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) := mul_pos hlo' herr
    have hph : (0 : ℚ) < (hi.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) := mul_pos hhi' herr
    rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt hlo') (ne_of_gt herr), div_le_div_iff₀ hpl hden',
        ← le_sub_iff_add_le, div_sub_div _ _ (ne_of_gt hhi') (ne_of_gt herr), div_le_div_iff₀ hden' hph]
    constructor <;> rintro ⟨h1, h2⟩
    · have h1q : (((lo.num * NativeKernel.Trig.radianErrDen + (lo.den : Int)) * st.2.2 : Int) : ℚ) ≤
          ((st.2.1 * ((lo.den : Int) * NativeKernel.Trig.radianErrDen) : Int) : ℚ) := by exact_mod_cast h1
      have h2q : ((st.2.1 * ((hi.den : Int) * NativeKernel.Trig.radianErrDen) : Int) : ℚ) ≤
          (((hi.num * NativeKernel.Trig.radianErrDen - (hi.den : Int)) * st.2.2 : Int) : ℚ) := by exact_mod_cast h2
      push_cast at h1q h2q; exact ⟨by linarith, by linarith⟩
    · refine ⟨?_, ?_⟩
      · exact_mod_cast (by linarith :
          ((lo.num : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) + (lo.den : ℚ)) * (st.2.2 : ℚ) ≤
          (st.2.1 : ℚ) * ((lo.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ)))
      · exact_mod_cast (by linarith :
          (st.2.1 : ℚ) * ((hi.den : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ)) ≤
          ((hi.num : ℚ) * (NativeKernel.Trig.radianErrDen : ℚ) - (hi.den : ℚ)) * (st.2.2 : ℚ))
  · simp only [hle, ite_false, Bool.false_eq_true, decide_eq_true_eq, false_iff]
    intro hall; exact hle (habs.mpr hall.1)

theorem acosCheck_eq {lower angle : NativeKernel.Q} (hl : 0 < lower.den) (ha : 0 < angle.den) :
    NativeKernel.Trig.acosCheck lower angle =
      Exact.Interval.InverseTrigUpper.acosCheck (toRat lower) (toRat angle) := by
  apply Bool.eq_iff_iff.mpr
  unfold NativeKernel.Trig.acosCheck NativeKernel.Trig.acosCheckInt
    Exact.Interval.InverseTrigUpper.acosCheck
  have hl' : (0 : ℚ) < (lower.den : ℚ) := by exact_mod_cast hl
  have ha' : (0 : ℚ) < (angle.den : ℚ) := by exact_mod_cast ha
  have h1 : (lower.den : Int) ≤ lower.num ↔ 1 ≤ toRat lower := by
    unfold toRat; rw [le_div_iff₀ hl', one_mul]; exact_mod_cast Iff.rfl
  have h0 : 0 ≤ angle.num ↔ 0 ≤ toRat angle := q_num_nonneg_iff ha
  have h32 : 2 * angle.num ≤ 3 * (angle.den : Int) ↔ toRat angle ≤ 3 / 2 := by
    unfold toRat; rw [div_le_div_iff₀ ha' (by norm_num : (0 : ℚ) < 2)]
    rw [mul_comm (angle.num : ℚ) 2]
    exact_mod_cast Iff.rfl
  by_cases h : (lower.den : Int) ≤ lower.num
  · rw [ite_eq_left h, ite_eq_left (h1.mp h), decide_eq_true_eq, decide_eq_true_eq, h0]
  · rw [ite_eq_right h, ite_eq_right (mt h1.mpr h)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hcos := checkCosRadian_eq ha (by decide : 0 < (⟨-1, 1⟩ : NativeKernel.Q).den) hl
    have hm1 : toRat ⟨-1, 1⟩ = -1 := by norm_num [toRat]
    rw [hm1] at hcos
    unfold NativeKernel.Trig.checkCosRadian at hcos
    rw [h0, h32, hcos]

theorem bisectAngle_eq {c : NativeKernel.Q} (hc : 0 < c.den) (lo hi k : Nat) :
    NativeKernel.Trig.bisectAngle c.num c.den lo hi k =
      DiskCovering.N29.Lower.Classification.TenInnerRadial.bisectAngle (toRat c) lo hi k := by
  have hiff : ∀ m : Nat,
      NativeKernel.Trig.cosProposal m * (c.den : Int) ≤ c.num * (NativeKernel.Trig.cosScale : Int) ↔
      NativeKernel.Trig.cosProposal m * ((toRat c).den : Int) ≤ (toRat c).num * (NativeKernel.Trig.cosScale : Int) := by
    intro m
    have hd1 : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
    have hd2 : (0 : ℚ) < ((toRat c).den : ℚ) := by exact_mod_cast (toRat c).den_pos
    have hcs : (0 : ℚ) < (NativeKernel.Trig.cosScale : ℚ) := by
      norm_num [NativeKernel.Trig.cosScale]
    have heq : (c.num : ℚ) / (c.den : ℚ) = ((toRat c).num : ℚ) / ((toRat c).den : ℚ) :=
      ((toRat c).num_div_den).symm
    constructor <;> intro hle
    · have hq : (NativeKernel.Trig.cosProposal m : ℚ) / (NativeKernel.Trig.cosScale : ℚ) ≤ (c.num : ℚ) / (c.den : ℚ) := by
        rw [div_le_div_iff₀ hcs hd1]; exact_mod_cast hle
      rw [heq, div_le_div_iff₀ hcs hd2] at hq; exact_mod_cast hq
    · have hq : (NativeKernel.Trig.cosProposal m : ℚ) / (NativeKernel.Trig.cosScale : ℚ) ≤ ((toRat c).num : ℚ) / ((toRat c).den : ℚ) := by
        rw [div_le_div_iff₀ hcs hd2]; exact_mod_cast hle
      rw [← heq, div_le_div_iff₀ hcs hd1] at hq; exact_mod_cast hq
  unfold DiskCovering.N29.Lower.Classification.TenInnerRadial.bisectAngle
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    unfold NativeKernel.Trig.bisectAngle
    dsimp only
    by_cases h1 : lo + 1 ≥ hi
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : NativeKernel.Trig.cosProposal ((lo + hi) / 2) * (c.den : Int) ≤ c.num * (NativeKernel.Trig.cosScale : Int)
      · rw [ite_eq_left h2, ite_eq_left ((hiff _).mp h2)]; exact ih _ _
      · rw [ite_eq_right h2, ite_eq_right (mt (hiff _).mpr h2)]; exact ih _ _

theorem proposeAngle_den_pos (c : NativeKernel.Q) : 0 < (NativeKernel.Trig.proposeAngle c).den := by
  unfold NativeKernel.Trig.proposeAngle; split_ifs; decide; exact mkNorm_den_pos _ _

theorem toRat_proposeAngle {c : NativeKernel.Q} (hc : 0 < c.den) :
    toRat (NativeKernel.Trig.proposeAngle c) = DiskCovering.N29.Lower.Classification.TenInnerRadial.proposeAngle (toRat c) := by
  unfold NativeKernel.Trig.proposeAngle DiskCovering.N29.Lower.Classification.TenInnerRadial.proposeAngle
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have has : 0 < NativeKernel.Trig.angleScale := by decide
  have hsc : NativeKernel.Trig.angleScale = DiskCovering.N29.Lower.Classification.TenInnerRadial.angleScale := rfl
  by_cases h : NativeKernel.Q.le NativeKernel.Q.one c = true
  · have h' : 1 ≤ toRat c := by simpa [toRat_one] using (q_le_iff h1d hc).mp h
    rw [ite_eq_left h, ite_eq_left h', toRat_zero]
  · have h' : ¬ 1 ≤ toRat c := by simpa [toRat_one] using mt (q_le_iff h1d hc).mpr h
    rw [ite_eq_right h, ite_eq_right h', toRat_mkNorm _ _ has, bisectAngle_eq hc, hsc]
    simp

theorem approxAngle_den_pos (c : NativeKernel.Q) : 0 < (NativeKernel.Trig.approxAngle c).den := by
  unfold NativeKernel.Trig.approxAngle; split_ifs; decide; exact mkNorm_den_pos _ _

theorem toRat_approxAngle {c : NativeKernel.Q} (hc : 0 < c.den) :
    toRat (NativeKernel.Trig.approxAngle c) = DiskCovering.N29.Lower.Classification.AnnularPrice.approx (toRat c) := by
  unfold NativeKernel.Trig.approxAngle DiskCovering.N29.Lower.Classification.AnnularPrice.approx
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have has : 0 < NativeKernel.Trig.angleScale := by decide
  have hsc : NativeKernel.Trig.angleScale = DiskCovering.N29.Lower.Classification.TenInnerRadial.angleScale := rfl
  by_cases h : NativeKernel.Q.le NativeKernel.Q.one c = true
  · have h' : 1 ≤ toRat c := by simpa [toRat_one] using (q_le_iff h1d hc).mp h
    rw [ite_eq_left h, ite_eq_left h', toRat_zero]
  · have h' : ¬ 1 ≤ toRat c := by simpa [toRat_one] using mt (q_le_iff h1d hc).mpr h
    rw [ite_eq_right h, ite_eq_right h', toRat_mkNorm _ _ has, bisectAngle_eq hc, hsc]
    simp

theorem lowerRoot_den_pos (x : NativeKernel.Q) : 0 < (NativeKernel.Trig.lowerRoot x).den :=
  mkNorm_den_pos _ _

theorem lowerRootNat_eq {x : NativeKernel.Q} (hx : 0 < x.den) :
    NativeKernel.Trig.lowerRootNat x.num x.den =
      NativeKernel.Trig.lowerRootNat (toRat x).num (toRat x).den := by
  unfold NativeKernel.Trig.lowerRootNat
  dsimp only
  congr 1; congr 1
  set rs2 : Int := (NativeKernel.Trig.rootScale : Int) * (NativeKernel.Trig.rootScale : Int)
  have hd1 : (0 : Int) < (x.den : Int) := by exact_mod_cast hx
  have hd2 : (0 : Int) < ((toRat x).den : Int) := by exact_mod_cast (toRat x).den_pos
  have hrat : ((x.num * rs2 : Int) : ℚ) / ((x.den : Int) : ℚ) =
      (((toRat x).num * rs2 : Int) : ℚ) / (((toRat x).den : Int) : ℚ) := by
    have heq : (x.num : ℚ) / (x.den : ℚ) = ((toRat x).num : ℚ) / ((toRat x).den : ℚ) :=
      ((toRat x).num_div_den).symm
    push_cast; rw [mul_div_right_comm, heq, mul_div_right_comm]
  have hfl : ∀ (a b : Int), 0 < b → a / b = ⌊(a : ℚ) / (b : ℚ)⌋ := by
    intro a b hb
    have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    symm; rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hb']; exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)
    · rw [div_lt_iff₀ hb']; exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
  rw [hfl _ _ hd1, hfl _ _ hd2, hrat]

theorem toRat_lowerRoot {x : NativeKernel.Q} (hx : 0 < x.den) :
    toRat (NativeKernel.Trig.lowerRoot x) = DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (toRat x) := by
  unfold NativeKernel.Trig.lowerRoot DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot
  have hrs : 0 < NativeKernel.Trig.rootScale := by decide
  rw [toRat_mkNorm _ _ hrs, lowerRootNat_eq hx]
  rfl

theorem angleRow_valid {T : NativeKernel.Bounds} {R : NativeKernel.Q}
    (_hT : ValidB T) (_hR : 0 < R.den) :
    0 < (NativeKernel.Trig.angleRow T R).1.den ∧ 0 < (NativeKernel.Trig.angleRow T R).2.den := by
  unfold NativeKernel.Trig.angleRow
  dsimp only
  constructor
  · split_ifs
    · exact lowerRoot_den_pos _
    · exact min_den_pos (div_den_pos _ _) (div_den_pos _ _)
  · exact proposeAngle_den_pos _

theorem angleRow_eq {T : NativeKernel.Bounds} {R : NativeKernel.Q}
    (hT : ValidB T) (hR : 0 < R.den) :
    let r := NativeKernel.Trig.angleRow T R
    let row := DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds T) (toRat R)
    toRat r.1 = row.cosine ∧ toRat r.2 = row.upper := by
  unfold NativeKernel.Trig.angleRow DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow
  dsimp only
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have h2d : 0 < (⟨2, 1⟩ : NativeKernel.Q).den := by decide
  have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
  have hr2 : toRat (NativeKernel.Q.sq R) = (toRat R) ^ 2 := toRat_sq hR
  have hr2m1 : toRat (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) = (toRat R) ^ 2 - 1 := by
    rw [toRat_sub (sq_den_pos R) h1d, hr2, toRat_one]
  have htlo2 : toRat (NativeKernel.Q.sq T.lo) = (toRat T.lo) ^ 2 := toRat_sq hT.1
  have hthi2 : toRat (NativeKernel.Q.sq T.hi) = (toRat T.hi) ^ 2 := toRat_sq hT.2
  have hcond :
      (NativeKernel.Q.le (NativeKernel.Q.sq T.lo) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) &&
       NativeKernel.Q.le (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) (NativeKernel.Q.sq T.hi)) = true ↔
      (toBounds T).lo ^ 2 ≤ (toRat R) ^ 2 - 1 ∧ (toRat R) ^ 2 - 1 ≤ (toBounds T).hi ^ 2 := by
    rw [Bool.and_eq_true, q_le_iff (sq_den_pos T.lo) (sub_den_pos _ _),
        q_le_iff (sub_den_pos _ _) (sq_den_pos T.hi), htlo2, hthi2, hr2m1]
    rfl
  have hcos : toRat (if NativeKernel.Q.le (NativeKernel.Q.sq T.lo) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) &&
        NativeKernel.Q.le (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) (NativeKernel.Q.sq T.hi) then
      NativeKernel.Trig.lowerRoot (NativeKernel.Q.sub NativeKernel.Q.one (NativeKernel.Q.div NativeKernel.Q.one (NativeKernel.Q.sq R)))
    else
      NativeKernel.Q.min
        (NativeKernel.Q.div (NativeKernel.Q.add (NativeKernel.Q.sq T.lo) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one))
          (NativeKernel.Q.mul ⟨2, 1⟩ (NativeKernel.Q.mul T.lo R)))
        (NativeKernel.Q.div (NativeKernel.Q.add (NativeKernel.Q.sq T.hi) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one))
          (NativeKernel.Q.mul ⟨2, 1⟩ (NativeKernel.Q.mul T.hi R)))) =
      (if (toBounds T).lo ^ 2 ≤ (toRat R) ^ 2 - 1 ∧ (toRat R) ^ 2 - 1 ≤ (toBounds T).hi ^ 2 then
        DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - 1 / (toRat R) ^ 2)
      else
        min (((toBounds T).lo ^ 2 + (toRat R) ^ 2 - 1) / (2 * (toBounds T).lo * toRat R))
            (((toBounds T).hi ^ 2 + (toRat R) ^ 2 - 1) / (2 * (toBounds T).hi * toRat R))) := by
    by_cases hc : (NativeKernel.Q.le (NativeKernel.Q.sq T.lo) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) &&
        NativeKernel.Q.le (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) (NativeKernel.Q.sq T.hi)) = true
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), toRat_lowerRoot (sub_den_pos _ _),
          toRat_sub h1d (div_den_pos _ _), toRat_one, toRat_div h1d (sq_den_pos R), toRat_one, hr2]
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc),
          toRat_min (div_den_pos _ _) (div_den_pos _ _),
          toRat_div (add_den_pos _ _) (mul_den_pos _ _),
          toRat_div (add_den_pos _ _) (mul_den_pos _ _),
          toRat_add (sq_den_pos T.lo) (sub_den_pos _ _),
          toRat_add (sq_den_pos T.hi) (sub_den_pos _ _),
          toRat_mul h2d (mul_den_pos _ _), toRat_mul h2d (mul_den_pos _ _),
          toRat_mul hT.1 hR, toRat_mul hT.2 hR, htlo2, hthi2, hr2m1, h2r]
      simp only [toBounds]; congr 1 <;> ring
  refine ⟨hcos, ?_⟩
  have hcd : 0 < (if NativeKernel.Q.le (NativeKernel.Q.sq T.lo) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) &&
        NativeKernel.Q.le (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one) (NativeKernel.Q.sq T.hi) then
      NativeKernel.Trig.lowerRoot (NativeKernel.Q.sub NativeKernel.Q.one (NativeKernel.Q.div NativeKernel.Q.one (NativeKernel.Q.sq R)))
    else
      NativeKernel.Q.min
        (NativeKernel.Q.div (NativeKernel.Q.add (NativeKernel.Q.sq T.lo) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one))
          (NativeKernel.Q.mul ⟨2, 1⟩ (NativeKernel.Q.mul T.lo R)))
        (NativeKernel.Q.div (NativeKernel.Q.add (NativeKernel.Q.sq T.hi) (NativeKernel.Q.sub (NativeKernel.Q.sq R) NativeKernel.Q.one))
          (NativeKernel.Q.mul ⟨2, 1⟩ (NativeKernel.Q.mul T.hi R)))).den := by
    split_ifs
    · exact lowerRoot_den_pos _
    · exact min_den_pos (div_den_pos _ _) (div_den_pos _ _)
  rw [toRat_proposeAngle hcd, hcos]

theorem angleRowCheck_eq {cosVal upper : NativeKernel.Q} {T : NativeKernel.Bounds} {R : NativeKernel.Q}
    (hc : 0 < cosVal.den) (hu : 0 < upper.den) (hT : ValidB T) (hR : 0 < R.den) :
    NativeKernel.Trig.angleRowCheck cosVal upper T R =
      (TenInnerRadial.AngleRow.mk (toRat cosVal) (toRat upper)).check (toBounds T) (toRat R) := by
  apply Bool.eq_iff_iff.mpr
  unfold NativeKernel.Trig.angleRowCheck TenInnerRadial.AngleRow.check
    DiskCovering.N29.Lower.Classification.TenInnerRadial.vertex DiskCovering.N29.Lower.Classification.TenInnerRadial.tangent
  dsimp only
  have h0d : 0 < NativeKernel.Q.zero.den := by decide
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have h2d : 0 < (⟨2, 1⟩ : NativeKernel.Q).den := by decide
  have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
  by_cases hguard : NativeKernel.Q.lt NativeKernel.Q.zero R = true ∧ NativeKernel.Q.lt NativeKernel.Q.zero T.lo = true
  · have hRpos : 0 < toRat R := by simpa [toRat_zero] using (q_lt_iff h0d hR).mp hguard.1
    have hTpos : 0 < toRat T.lo := by simpa [toRat_zero] using (q_lt_iff h0d hT.1).mp hguard.2
    simp only [hguard.1, hguard.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
    set rc := NativeKernel.Q.mulRaw R cosVal
    have hrcd : 0 < rc.den := mulRaw_den_pos hR hc
    have hrc : toRat rc = toRat R * toRat cosVal := toRat_mulRaw hR hc
    set p := NativeKernel.Q.max T.lo (NativeKernel.Q.min T.hi rc)
    have hpd : 0 < p.den := max_den_pos hT.1 (min_den_pos hT.2 hrcd)
    have hp : toRat p = max (toRat T.lo) (min (toRat T.hi) (toRat R * toRat cosVal)) := by
      rw [toRat_max hT.1 (min_den_pos hT.2 hrcd), toRat_min hT.2 hrcd, hrc]
    set sl := NativeKernel.Q.subRaw (NativeKernel.Q.mulRaw ⟨2, 1⟩ p) (NativeKernel.Q.mulRaw ⟨2, 1⟩ rc)
    have hsld : 0 < sl.den := subRaw_den_pos (mulRaw_den_pos h2d hpd) (mulRaw_den_pos h2d hrcd)
    have hsl : toRat sl = 2 * toRat p - 2 * toRat R * toRat cosVal := by
      rw [toRat_subRaw (mulRaw_den_pos h2d hpd) (mulRaw_den_pos h2d hrcd),
          toRat_mulRaw h2d hpd, toRat_mulRaw h2d hrcd, h2r, hrc]; ring
    set c0 := NativeKernel.Q.subRaw (NativeKernel.Q.subRaw (NativeKernel.Q.sqRaw R) NativeKernel.Q.one) (NativeKernel.Q.sqRaw p)
    have hc0d : 0 < c0.den := subRaw_den_pos (subRaw_den_pos (sqRaw_den_pos hR) h1d) (sqRaw_den_pos hpd)
    have hc0 : toRat c0 = (toRat R) ^ 2 - 1 - (toRat p) ^ 2 := by
      rw [toRat_subRaw (subRaw_den_pos (sqRaw_den_pos hR) h1d) (sqRaw_den_pos hpd),
          toRat_subRaw (sqRaw_den_pos hR) h1d, toRat_sqRaw hR, toRat_one, toRat_sqRaw hpd]
    simp only [Bool.and_eq_true, toBounds]
    rw [q_le_iff h0d (addRaw_den_pos (mulRaw_den_pos hsld hT.1) hc0d),
        q_le_iff h0d (addRaw_den_pos (mulRaw_den_pos hsld hT.2) hc0d), toRat_zero,
        toRat_addRaw (mulRaw_den_pos hsld hT.1) hc0d, toRat_addRaw (mulRaw_den_pos hsld hT.2) hc0d,
        toRat_mulRaw hsld hT.1, toRat_mulRaw hsld hT.2, hsl, hc0, hp, acosCheck_eq hc hu]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨decide_eq_true ⟨hRpos, hTpos, by linarith, by linarith⟩, h3⟩
    · rintro ⟨hd, h3⟩
      obtain ⟨_, _, h1, h2⟩ := of_decide_eq_true hd
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · have hcond : (!NativeKernel.Q.lt NativeKernel.Q.zero R || !NativeKernel.Q.lt NativeKernel.Q.zero T.lo) = true := by
      by_cases h1 : NativeKernel.Q.lt NativeKernel.Q.zero R = true
      · have h2 : NativeKernel.Q.lt NativeKernel.Q.zero T.lo = false := by
          cases hv : NativeKernel.Q.lt NativeKernel.Q.zero T.lo
          · rfl
          · exact (hguard ⟨h1, hv⟩).elim
        simp [h1, h2]
      · simp only [Bool.not_eq_true] at h1; simp [h1]
    rw [ite_eq_left hcond]
    simp only [Bool.false_eq_true, Bool.and_eq_true, false_iff, toBounds]
    intro hall
    obtain ⟨hR', hT', _, _⟩ := of_decide_eq_true hall.1
    exact hguard ⟨(q_lt_iff h0d hR).mpr (by simpa [toRat_zero] using hR'),
      (q_lt_iff h0d hT.1).mpr (by simpa [toRat_zero] using hT')⟩

theorem proposeAngle_nonneg (c : NativeKernel.Q) :
    0 ≤ toRat (NativeKernel.Trig.proposeAngle c) := by
  unfold NativeKernel.Trig.proposeAngle
  split_ifs
  · rw [toRat_zero]
  · rw [toRat_mkNorm _ _ (by decide : 0 < NativeKernel.Trig.angleScale)]
    positivity

/-! ### 3. `NativeKernel.Interval` ↔ `AnnularPrice` / `SeventeenBridgeCorner.Price` -/

theorem dl_den_pos {V W : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) :
    0 < (NativeKernel.Interval.dl V W).den :=
  max_den_pos (by decide) (max_den_pos (subRaw_den_pos hV.1 hW.2) (subRaw_den_pos hW.1 hV.2))

theorem du_den_pos {V W : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) :
    0 < (NativeKernel.Interval.du V W).den :=
  max_den_pos (subRaw_den_pos hV.2 hW.1) (subRaw_den_pos hW.2 hV.1)

theorem zl_den_pos {V W T : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) (hT : ValidB T) :
    0 < (NativeKernel.Interval.zl V W T).den :=
  addRaw_den_pos (sqRaw_den_pos (dl_den_pos hV hW))
    (mulRaw_den_pos (by decide) (mulRaw_den_pos (mulRaw_den_pos hV.1 hW.1)
      (sqRaw_den_pos (max_den_pos (by decide) (sinLoRaw_den_pos (half_den_pos hT.1))))))

theorem zu_den_pos {V W T : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) (hT : ValidB T) :
    0 < (NativeKernel.Interval.zu V W T).den :=
  addRaw_den_pos (sqRaw_den_pos (du_den_pos hV hW))
    (mulRaw_den_pos (by decide) (mulRaw_den_pos (mulRaw_den_pos hV.2 hW.2)
      (sqRaw_den_pos (sinHiRaw_den_pos (half_den_pos hT.2)))))

theorem toRat_dl {V W : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) :
    toRat (NativeKernel.Interval.dl V W) = DiskCovering.N29.Lower.Classification.AnnularPrice.dl (toBounds V) (toBounds W) := by
  unfold NativeKernel.Interval.dl DiskCovering.N29.Lower.Classification.AnnularPrice.dl
  have h0d : 0 < NativeKernel.Q.zero.den := by decide
  rw [toRat_max h0d (max_den_pos (subRaw_den_pos hV.1 hW.2) (subRaw_den_pos hW.1 hV.2)),
      toRat_max (subRaw_den_pos hV.1 hW.2) (subRaw_den_pos hW.1 hV.2),
      toRat_subRaw hV.1 hW.2, toRat_subRaw hW.1 hV.2, toRat_zero]
  rfl

theorem toRat_du {V W : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) :
    toRat (NativeKernel.Interval.du V W) = DiskCovering.N29.Lower.Classification.AnnularPrice.du (toBounds V) (toBounds W) := by
  unfold NativeKernel.Interval.du DiskCovering.N29.Lower.Classification.AnnularPrice.du
  rw [toRat_max (subRaw_den_pos hV.2 hW.1) (subRaw_den_pos hW.2 hV.1),
      toRat_subRaw hV.2 hW.1, toRat_subRaw hW.2 hV.1]
  rfl

theorem toRat_zl {V W T : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) (hT : ValidB T) :
    toRat (NativeKernel.Interval.zl V W T) = DiskCovering.N29.Lower.Classification.AnnularPrice.zl (toBounds V) (toBounds W) (toBounds T) := by
  unfold NativeKernel.Interval.zl DiskCovering.N29.Lower.Classification.AnnularPrice.zl
    DiskCovering.N29.Lower.Classification.AnnularPrice.pl DiskCovering.N29.Lower.Classification.AnnularPrice.sl
  have h0d : 0 < NativeKernel.Q.zero.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : NativeKernel.Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  have hsD := sinLoRaw_den_pos (half_den_pos hT.1)
  have hsin : toRat (NativeKernel.Trig.sinLoRaw T.lo.half) =
      (Exact.Interval.RationalTrig.sinRadianBounds ((toBounds T).lo / 2)).1 := by
    rw [toRat_sinLoRaw (half_den_pos hT.1), toRat_half hT.1]; rfl
  rw [toRat_addRaw (sqRaw_den_pos (dl_den_pos hV hW))
        (mulRaw_den_pos h4d (mulRaw_den_pos (mulRaw_den_pos hV.1 hW.1) (sqRaw_den_pos (max_den_pos h0d hsD)))),
      toRat_sqRaw (dl_den_pos hV hW), toRat_dl hV hW,
      toRat_mulRaw h4d (mulRaw_den_pos (mulRaw_den_pos hV.1 hW.1) (sqRaw_den_pos (max_den_pos h0d hsD))),
      toRat_mulRaw (mulRaw_den_pos hV.1 hW.1) (sqRaw_den_pos (max_den_pos h0d hsD)),
      toRat_mulRaw hV.1 hW.1, toRat_sqRaw (max_den_pos h0d hsD),
      toRat_max h0d hsD, toRat_zero, hsin, h4r]
  simp only [toBounds]; ring

theorem toRat_zu {V W T : NativeKernel.Bounds} (hV : ValidB V) (hW : ValidB W) (hT : ValidB T) :
    toRat (NativeKernel.Interval.zu V W T) = DiskCovering.N29.Lower.Classification.AnnularPrice.zu (toBounds V) (toBounds W) (toBounds T) := by
  unfold NativeKernel.Interval.zu DiskCovering.N29.Lower.Classification.AnnularPrice.zu
    DiskCovering.N29.Lower.Classification.AnnularPrice.pu DiskCovering.N29.Lower.Classification.AnnularPrice.su
  have h4d : 0 < (⟨4, 1⟩ : NativeKernel.Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  have hsD := sinHiRaw_den_pos (half_den_pos hT.2)
  have hsin : toRat (NativeKernel.Trig.sinHiRaw T.hi.half) =
      (Exact.Interval.RationalTrig.sinRadianBounds ((toBounds T).hi / 2)).2 := by
    rw [toRat_sinHiRaw (half_den_pos hT.2), toRat_half hT.2]; rfl
  rw [toRat_addRaw (sqRaw_den_pos (du_den_pos hV hW))
        (mulRaw_den_pos h4d (mulRaw_den_pos (mulRaw_den_pos hV.2 hW.2) (sqRaw_den_pos hsD))),
      toRat_sqRaw (du_den_pos hV hW), toRat_du hV hW,
      toRat_mulRaw h4d (mulRaw_den_pos (mulRaw_den_pos hV.2 hW.2) (sqRaw_den_pos hsD)),
      toRat_mulRaw (mulRaw_den_pos hV.2 hW.2) (sqRaw_den_pos hsD),
      toRat_mulRaw hV.2 hW.2, toRat_sqRaw hsD, hsin, h4r]
  simp only [toBounds]; ring

theorem basePrice_den_pos {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    (hs : 0 < slope.den) (hV : ValidB V) (hW : ValidB W) (hT : ValidB T) :
    0 < (NativeKernel.Interval.basePrice slope V W T).den :=
  addRaw_den_pos
    (scaleLoRaw_den_pos hT (subRaw_den_pos (half_den_pos (mulRaw_den_pos hV.1 hW.1)) hs))
    (mulRaw_den_pos (half_den_pos (mulRaw_den_pos hV.1 hW.1)) (subRaw_den_pos (sinLoRaw_den_pos hT.2) hT.2))

theorem toRat_basePrice {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    (hs : 0 < slope.den) (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (rate intercept : ℚ) :
    toRat (NativeKernel.Interval.basePrice slope V W T) =
      DiskCovering.N29.Lower.Classification.AnnularPrice.base ⟨rate, toRat slope, intercept⟩ (toBounds V) (toBounds W) (toBounds T) := by
  unfold NativeKernel.Interval.basePrice DiskCovering.N29.Lower.Classification.AnnularPrice.base DiskCovering.N29.Lower.Classification.AnnularPrice.pl
  have hplD := half_den_pos (mulRaw_den_pos hV.1 hW.1)
  have hcD := subRaw_den_pos hplD hs
  have hsD := sinLoRaw_den_pos hT.2
  rw [toRat_addRaw (scaleLoRaw_den_pos hT hcD) (mulRaw_den_pos hplD (subRaw_den_pos hsD hT.2)),
      toRat_scaleLoRaw hT hcD hTle,
      toRat_subRaw hplD hs,
      toRat_mulRaw hplD (subRaw_den_pos hsD hT.2),
      toRat_half (mulRaw_den_pos hV.1 hW.1), toRat_mulRaw hV.1 hW.1,
      toRat_subRaw hsD hT.2, toRat_sinLoRaw hT.2]
  simp only [toBounds]

def toBand (b : NativeKernel.Interval.Band) : DiskCovering.N29.Lower.Classification.AnnularPrice.Band :=
  ⟨toRat b.loSq, toRat b.hiSq, toRat b.cu, toRat b.cLo, toRat b.cHi, toRat b.aLo, toRat b.aHi⟩

def ValidBand (b : NativeKernel.Interval.Band) : Prop :=
  0 < b.loSq.den ∧ 0 < b.hiSq.den ∧ 0 < b.cu.den ∧ 0 < b.cLo.den ∧
  0 < b.cHi.den ∧ 0 < b.aLo.den ∧ 0 < b.aHi.den

theorem proposeBand_valid {L H : NativeKernel.Q} (hL : 0 < L.den) (hH : 0 < H.den) :
    ValidBand (NativeKernel.Interval.proposeBand L H) :=
  ⟨max_den_pos (by decide) hL, min_den_pos (by decide) hH,
   add_den_pos _ _, lowerRoot_den_pos _, add_den_pos _ _,
   max_den_pos (by decide) (sub_den_pos _ _), add_den_pos _ _⟩

theorem toBand_proposeBand {L H : NativeKernel.Q} (hL : 0 < L.den) (hH : 0 < H.den) :
    toBand (NativeKernel.Interval.proposeBand L H) =
      DiskCovering.N29.Lower.Classification.AnnularPrice.propose (toRat L) (toRat H) := by
  unfold NativeKernel.Interval.proposeBand toBand DiskCovering.N29.Lower.Classification.AnnularPrice.propose Id.run
  dsimp only
  have h0d : 0 < NativeKernel.Q.zero.den := by decide
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : NativeKernel.Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  have hinvd : 0 < NativeKernel.Interval.invRootScale.den := by decide
  have hinvr : toRat NativeKernel.Interval.invRootScale = 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := by
    norm_num [toRat, NativeKernel.Interval.invRootScale, DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale]
  have hepsd : 0 < NativeKernel.Interval.eps5.den := by decide
  have hepsr : toRat NativeKernel.Interval.eps5 = 1 / 100000 := by
    norm_num [toRat, NativeKernel.Interval.eps5]
  have hld : 0 < (NativeKernel.Q.max NativeKernel.Q.zero L).den := max_den_pos h0d hL
  have hhd : 0 < (NativeKernel.Q.min ⟨4, 1⟩ H).den := min_den_pos h4d hH
  have hl : toRat (NativeKernel.Q.max NativeKernel.Q.zero L) = max 0 (toRat L) := by
    rw [toRat_max h0d hL, toRat_zero]
  have hh : toRat (NativeKernel.Q.min ⟨4, 1⟩ H) = min 4 (toRat H) := by
    rw [toRat_min h4d hH, h4r]
  have hlo : toRat (NativeKernel.Trig.lowerRoot (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw (NativeKernel.Q.min ⟨4, 1⟩ H)))) =
      DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4) := by
    rw [toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos hhd)),
        toRat_subRaw h1d (div4Raw_den_pos hhd), toRat_one, toRat_div4Raw hhd, hh]
  have hhi : toRat (NativeKernel.Q.add (NativeKernel.Trig.lowerRoot (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw (NativeKernel.Q.max NativeKernel.Q.zero L)))) NativeKernel.Interval.invRootScale) =
      DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - max 0 (toRat L) / 4) + 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := by
    rw [toRat_add (lowerRoot_den_pos _) hinvd,
        toRat_lowerRoot (subRaw_den_pos h1d (div4Raw_den_pos hld)),
        toRat_subRaw h1d (div4Raw_den_pos hld), toRat_one, toRat_div4Raw hld, hl, hinvr]
  have hcu : toRat (NativeKernel.Q.add (NativeKernel.Trig.lowerRoot (NativeKernel.Q.min ⟨4, 1⟩ H)) NativeKernel.Interval.invRootScale) =
      DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (min 4 (toRat H)) + 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := by
    rw [toRat_add (lowerRoot_den_pos _) hinvd, toRat_lowerRoot hhd, hh, hinvr]
  have haLo : toRat (NativeKernel.Q.max NativeKernel.Q.zero (NativeKernel.Q.sub (NativeKernel.Trig.approxAngle
      (NativeKernel.Q.add (NativeKernel.Trig.lowerRoot (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw (NativeKernel.Q.max NativeKernel.Q.zero L)))) NativeKernel.Interval.invRootScale))
      NativeKernel.Interval.eps5)) =
      max 0 (DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - max 0 (toRat L) / 4) + 1 / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ)) - 1 / 100000) := by
    rw [toRat_max h0d (sub_den_pos _ _), toRat_zero,
        toRat_sub (approxAngle_den_pos _) hepsd, toRat_approxAngle (add_den_pos _ _), hhi, hepsr]
  have haHi : toRat (NativeKernel.Q.add (NativeKernel.Trig.approxAngle
      (NativeKernel.Trig.lowerRoot (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw (NativeKernel.Q.min ⟨4, 1⟩ H)))))
      NativeKernel.Interval.eps5) =
      DiskCovering.N29.Lower.Classification.AnnularPrice.approx (DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot (1 - min 4 (toRat H) / 4)) + 1 / 100000 := by
    rw [toRat_add (approxAngle_den_pos _) hepsd, toRat_approxAngle (lowerRoot_den_pos _), hlo, hepsr]
  simp only [hl, hh, hcu, hlo, hhi, haLo, haHi]; rfl

theorem validBand_eq {b : NativeKernel.Interval.Band} (hb : ValidBand b) :
    NativeKernel.Interval.validBand b = DiskCovering.N29.Lower.Classification.AnnularPrice.valid (toBand b) := by
  obtain ⟨hloSq, hhiSq, hcu, hcLo, hcHi, haLo, haHi⟩ := hb
  apply Bool.eq_iff_iff.mpr
  unfold NativeKernel.Interval.validBand DiskCovering.N29.Lower.Classification.AnnularPrice.valid toBand
  have h0d : 0 < NativeKernel.Q.zero.den := by decide
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have h3d : 0 < (⟨3, 1⟩ : NativeKernel.Q).den := by decide
  have h3r : toRat ⟨3, 1⟩ = 3 := by norm_num [toRat]
  simp only [decide_eq_true_eq]
  have hpre :
      (NativeKernel.Q.le NativeKernel.Q.zero b.cu && NativeKernel.Q.le b.hiSq (NativeKernel.Q.sqRaw b.cu) &&
       NativeKernel.Q.le NativeKernel.Q.zero b.cLo && NativeKernel.Q.le b.cLo NativeKernel.Q.one &&
       NativeKernel.Q.le NativeKernel.Q.zero b.cHi &&
       NativeKernel.Q.le (NativeKernel.Q.sqRaw b.cLo) (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw b.hiSq)) &&
       NativeKernel.Q.le (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw b.loSq)) (NativeKernel.Q.sqRaw b.cHi) &&
       NativeKernel.Q.le NativeKernel.Q.zero b.aLo && NativeKernel.Q.le b.aLo ⟨3, 1⟩ &&
       NativeKernel.Q.le NativeKernel.Q.zero b.aHi && NativeKernel.Q.le b.aHi ⟨3, 1⟩) = true ↔
      (0 ≤ toRat b.cu ∧ toRat b.hiSq ≤ toRat b.cu ^ 2 ∧ 0 ≤ toRat b.cLo ∧ toRat b.cLo ≤ 1 ∧
       0 ≤ toRat b.cHi ∧ toRat b.cLo ^ 2 ≤ 1 - toRat b.hiSq / 4 ∧ 1 - toRat b.loSq / 4 ≤ toRat b.cHi ^ 2 ∧
       0 ≤ toRat b.aLo ∧ toRat b.aLo ≤ 3 ∧ 0 ≤ toRat b.aHi ∧ toRat b.aHi ≤ 3) := by
    simp only [Bool.and_eq_true]
    rw [q_le_iff h0d hcu, q_le_iff hhiSq (sqRaw_den_pos hcu),
        q_le_iff h0d hcLo, q_le_iff hcLo h1d, q_le_iff h0d hcHi,
        q_le_iff (sqRaw_den_pos hcLo) (subRaw_den_pos h1d (div4Raw_den_pos hhiSq)),
        q_le_iff (subRaw_den_pos h1d (div4Raw_den_pos hloSq)) (sqRaw_den_pos hcHi),
        q_le_iff h0d haLo, q_le_iff haLo h3d, q_le_iff h0d haHi, q_le_iff haHi h3d,
        toRat_zero, toRat_one, h3r, toRat_sqRaw hcu, toRat_sqRaw hcLo, toRat_sqRaw hcHi,
        toRat_subRaw h1d (div4Raw_den_pos hhiSq), toRat_subRaw h1d (div4Raw_den_pos hloSq),
        toRat_div4Raw hhiSq, toRat_div4Raw hloSq, toRat_one]
    simp only [and_assoc]
  have hokLo :
      ((b.aLo.num == 0) || NativeKernel.Trig.cosLoGe b.aLo b.cHi) = true ↔
      (toRat b.aLo = 0 ∨ toRat b.cHi ≤ (Exact.Interval.RationalTrig.cosRadianBounds (toRat b.aLo)).1) := by
    rw [Bool.or_eq_true, beq_iff_eq, q_num_eq_zero_iff haLo, cosLoGe_iff haLo hcHi]
  have hokHi :
      NativeKernel.Trig.cosHiLe b.aHi b.cLo = true ↔
      (Exact.Interval.RationalTrig.cosRadianBounds (toRat b.aHi)).2 ≤ toRat b.cLo :=
    cosHiLe_iff haHi hcLo
  by_cases h1 :
      (NativeKernel.Q.le NativeKernel.Q.zero b.cu && NativeKernel.Q.le b.hiSq (NativeKernel.Q.sqRaw b.cu) &&
       NativeKernel.Q.le NativeKernel.Q.zero b.cLo && NativeKernel.Q.le b.cLo NativeKernel.Q.one &&
       NativeKernel.Q.le NativeKernel.Q.zero b.cHi &&
       NativeKernel.Q.le (NativeKernel.Q.sqRaw b.cLo) (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw b.hiSq)) &&
       NativeKernel.Q.le (NativeKernel.Q.subRaw NativeKernel.Q.one (NativeKernel.Q.div4Raw b.loSq)) (NativeKernel.Q.sqRaw b.cHi) &&
       NativeKernel.Q.le NativeKernel.Q.zero b.aLo && NativeKernel.Q.le b.aLo ⟨3, 1⟩ &&
       NativeKernel.Q.le NativeKernel.Q.zero b.aHi && NativeKernel.Q.le b.aHi ⟨3, 1⟩) = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
    have hp1 := hpre.mp h1
    by_cases h2 : ((b.aLo.num == 0) || NativeKernel.Trig.cosLoGe b.aLo b.cHi) = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false, hokHi]
      have hp2 := hokLo.mp h2
      constructor
      · intro h3
        exact ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.1, hp1.2.2.2.2.2.1,
          hp1.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.2.1,
          hp1.2.2.2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.2.2.2, hp2, h3⟩
      · intro hall
        exact hall.2.2.2.2.2.2.2.2.2.2.2.2
    · simp only [Bool.not_eq_true] at h2
      simp only [h2, Bool.not_false, ite_true, Bool.false_eq_true, false_iff]
      intro hall
      have := hokLo.mpr hall.2.2.2.2.2.2.2.2.2.2.2.1
      rw [h2] at this; exact Bool.noConfusion this
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.not_false, ite_true, Bool.false_eq_true, false_iff]
    intro hall
    have := hpre.mpr ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1,
      hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.1,
      hall.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.1⟩
    rw [h1] at this; exact Bool.noConfusion this

theorem costBand_den_pos {rate : NativeKernel.Q} {b : NativeKernel.Interval.Band}
    (hr : 0 < rate.den) (hb : ValidBand b) :
    0 < (NativeKernel.Interval.costBand rate b).den := by
  obtain ⟨_, _, hcu, hcLo, hcHi, haLo, haHi⟩ := hb
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have hpid : 0 < NativeKernel.Interval.piHi.den := by decide
  exact max_den_pos
    (addRaw_den_pos (half_den_pos (mulRaw_den_pos hcu (addRaw_den_pos h1d hcHi))) (mulRaw_den_pos hr haHi))
    (addRaw_den_pos (half_den_pos (mulRaw_den_pos hcu (subRaw_den_pos h1d hcLo))) (mulRaw_den_pos hr (subRaw_den_pos hpid haLo)))

theorem toRat_costBand {rate : NativeKernel.Q} {b : NativeKernel.Interval.Band}
    (hr : 0 < rate.den) (hb : ValidBand b) :
    toRat (NativeKernel.Interval.costBand rate b) =
      DiskCovering.N29.Lower.Classification.AnnularPrice.cost (toRat rate) (toBand b) := by
  obtain ⟨_, _, hcu, hcLo, hcHi, haLo, haHi⟩ := hb
  unfold NativeKernel.Interval.costBand DiskCovering.N29.Lower.Classification.AnnularPrice.cost toBand
  have h1d : 0 < NativeKernel.Q.one.den := by decide
  have hpid : 0 < NativeKernel.Interval.piHi.den := by decide
  have hpir : toRat NativeKernel.Interval.piHi = Exact.Interval.ScalarTrigInterval.piBounds.hi := by
    norm_num [toRat, NativeKernel.Interval.piHi, Exact.Interval.ScalarTrigInterval.piBounds]
  rw [toRat_max
        (addRaw_den_pos (half_den_pos (mulRaw_den_pos hcu (addRaw_den_pos h1d hcHi))) (mulRaw_den_pos hr haHi))
        (addRaw_den_pos (half_den_pos (mulRaw_den_pos hcu (subRaw_den_pos h1d hcLo))) (mulRaw_den_pos hr (subRaw_den_pos hpid haLo))),
      toRat_addRaw (half_den_pos (mulRaw_den_pos hcu (addRaw_den_pos h1d hcHi))) (mulRaw_den_pos hr haHi),
      toRat_addRaw (half_den_pos (mulRaw_den_pos hcu (subRaw_den_pos h1d hcLo))) (mulRaw_den_pos hr (subRaw_den_pos hpid haLo)),
      toRat_half (mulRaw_den_pos hcu (addRaw_den_pos h1d hcHi)),
      toRat_half (mulRaw_den_pos hcu (subRaw_den_pos h1d hcLo)),
      toRat_mulRaw hcu (addRaw_den_pos h1d hcHi), toRat_mulRaw hcu (subRaw_den_pos h1d hcLo),
      toRat_addRaw h1d hcHi, toRat_subRaw h1d hcLo, toRat_one,
      toRat_mulRaw hr haHi, toRat_mulRaw hr (subRaw_den_pos hpid haLo), toRat_subRaw hpid haLo, hpir]

theorem turnStop_eq {extra : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    (he : 0 < extra.den) (hV : ValidB V) (hW : ValidB W) (hT : ValidB T) :
    NativeKernel.Interval.turnStop extra V W T =
      (let a := DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds V) (3609 / 800)
       let b := DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds W) (3609 / 800)
       (a.check (toBounds V) (3609 / 800) && b.check (toBounds W) (3609 / 800)) &&
         decide (a.upper + b.upper + toRat extra < (toBounds T).lo)) := by
  apply Bool.eq_iff_iff.mpr
  unfold NativeKernel.Interval.turnStop
  have hqd : 0 < NativeKernel.Interval.chordQ.den := by decide
  have hqr : toRat NativeKernel.Interval.chordQ = 3609 / 800 := by
    norm_num [toRat, NativeKernel.Interval.chordQ]
  obtain ⟨hVa, hVb⟩ := angleRow_valid hV hqd
  obtain ⟨hWa, hWb⟩ := angleRow_valid hW hqd
  obtain ⟨hV1, hV2⟩ := angleRow_eq hV hqd
  obtain ⟨hW1, hW2⟩ := angleRow_eq hW hqd
  rw [hqr] at hV1 hV2 hW1 hW2
  have hchkV := angleRowCheck_eq hVa hVb hV hqd
  have hchkW := angleRowCheck_eq hWa hWb hW hqd
  rw [hqr, hV1, hV2] at hchkV
  rw [hqr, hW1, hW2] at hchkW
  have hua0 : 0 ≤ (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds V) (3609 / 800)).upper := by
    rw [← hV2]; exact proposeAngle_nonneg _
  have hub0 : 0 ≤ (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds W) (3609 / 800)).upper := by
    rw [← hW2]; exact proposeAngle_nonneg _
  by_cases h0 : NativeKernel.Q.lt extra T.lo = true
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases h1 : NativeKernel.Q.lt (NativeKernel.Q.addRaw (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 extra) T.lo = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false]
      have hlt : NativeKernel.Q.lt (NativeKernel.Q.addRaw (NativeKernel.Q.addRaw (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2
          (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2) extra) T.lo = true ↔
          (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds V) (3609 / 800)).upper +
          (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds W) (3609 / 800)).upper +
          toRat extra < (toBounds T).lo := by
        rw [q_lt_iff (addRaw_den_pos (addRaw_den_pos hVb hWb) he) hT.1,
            toRat_addRaw (addRaw_den_pos hVb hWb) he, toRat_addRaw hVb hWb, hV2, hW2]; rfl
      by_cases h2 : NativeKernel.Q.lt (NativeKernel.Q.addRaw (NativeKernel.Q.addRaw (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2
          (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2) extra) T.lo = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        simp only [hchkV, hchkW, hlt.mp h2, and_true]
      · simp only [Bool.not_eq_true] at h2
        simp only [h2, Bool.not_false, ite_true, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
        intro hall
        have := hlt.mpr hall.2
        rw [h2] at this; exact Bool.noConfusion this
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.not_false, ite_true, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
      intro hall
      have h1' : (DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (toBounds V) (3609 / 800)).upper + toRat extra < (toBounds T).lo := by
        linarith [hall.2]
      have := (q_lt_iff (addRaw_den_pos hVb he) hT.1).mpr (by rw [toRat_addRaw hVb he, hV2]; exact h1')
      rw [h1] at this; exact Bool.noConfusion this
  · simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.not_false, ite_true, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
    intro hall
    have h0' : toRat extra < (toBounds T).lo := by linarith [hall.2]
    have := (q_lt_iff he hT.1).mpr h0'
    rw [h0] at this; exact Bool.noConfusion this

theorem bridgePriceCeiling_den_pos {rate : NativeKernel.Q} {b : NativeKernel.Interval.Band}
    {dlVal : NativeKernel.Q} (hr : 0 < rate.den) (hb : ValidBand b) (hdl : 0 < dlVal.den) :
    0 < (NativeKernel.Interval.bridgePriceCeiling rate b dlVal).den := by
  obtain ⟨_, _, hcu, hcLo, hcHi, haLo, haHi⟩ := hb
  have h2d : 0 < (⟨2, 1⟩ : NativeKernel.Q).den := by decide
  have hpd : 0 < (⟨3927, 1250⟩ : NativeKernel.Q).den := by decide
  unfold NativeKernel.Interval.bridgePriceCeiling
  refine max_den_pos
    (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hcu hcHi)) (mulRaw_den_pos hr (mulRaw_den_pos h2d haHi)))
    (max_den_pos (mulRaw_den_pos hr hpd) ?_)
  split_ifs
  · exact subRaw_den_pos
      (mulRaw_den_pos hr (subRaw_den_pos (mulRaw_den_pos h2d hpd) (mulRaw_den_pos h2d haLo)))
      (half_den_pos (mulRaw_den_pos (mulRaw_den_pos (subRaw_den_pos hdl h2d) hdl) hcLo))
  · exact mulRaw_den_pos hr (mulRaw_den_pos h2d hpd)

theorem toRat_bridgePriceCeiling {rate : NativeKernel.Q} {b : NativeKernel.Interval.Band}
    {dlVal : NativeKernel.Q} (hr : 0 < rate.den) (hb : ValidBand b) (hdl : 0 < dlVal.den) :
    toRat (NativeKernel.Interval.bridgePriceCeiling rate b dlVal) =
      B17.Bridge.Classification.SeventeenBridgeCorner.Price.ceiling (toRat rate) (toBand b) (toRat dlVal) := by
  obtain ⟨_, _, hcu, hcLo, hcHi, haLo, haHi⟩ := hb
  unfold NativeKernel.Interval.bridgePriceCeiling B17.Bridge.Classification.SeventeenBridgeCorner.Price.ceiling toBand
  dsimp only
  have h2d : 0 < (⟨2, 1⟩ : NativeKernel.Q).den := by decide
  have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
  have hpd : 0 < (⟨3927, 1250⟩ : NativeKernel.Q).den := by decide
  have hpr : toRat ⟨3927, 1250⟩ = 3927 / 1250 := by norm_num [toRat]
  have hbackD : 0 < (if NativeKernel.Q.lt ⟨2, 1⟩ dlVal then
      NativeKernel.Q.subRaw (NativeKernel.Q.mulRaw rate (NativeKernel.Q.subRaw (NativeKernel.Q.mulRaw ⟨2, 1⟩ ⟨3927, 1250⟩) (NativeKernel.Q.mulRaw ⟨2, 1⟩ b.aLo)))
        (NativeKernel.Q.half (NativeKernel.Q.mulRaw (NativeKernel.Q.mulRaw (NativeKernel.Q.subRaw dlVal ⟨2, 1⟩) dlVal) b.cLo))
    else NativeKernel.Q.mulRaw rate (NativeKernel.Q.mulRaw ⟨2, 1⟩ ⟨3927, 1250⟩)).den := by
    split_ifs
    · exact subRaw_den_pos
        (mulRaw_den_pos hr (subRaw_den_pos (mulRaw_den_pos h2d hpd) (mulRaw_den_pos h2d haLo)))
        (half_den_pos (mulRaw_den_pos (mulRaw_den_pos (subRaw_den_pos hdl h2d) hdl) hcLo))
    · exact mulRaw_den_pos hr (mulRaw_den_pos h2d hpd)
  have hback : toRat (if NativeKernel.Q.lt ⟨2, 1⟩ dlVal then
      NativeKernel.Q.subRaw (NativeKernel.Q.mulRaw rate (NativeKernel.Q.subRaw (NativeKernel.Q.mulRaw ⟨2, 1⟩ ⟨3927, 1250⟩) (NativeKernel.Q.mulRaw ⟨2, 1⟩ b.aLo)))
        (NativeKernel.Q.half (NativeKernel.Q.mulRaw (NativeKernel.Q.mulRaw (NativeKernel.Q.subRaw dlVal ⟨2, 1⟩) dlVal) b.cLo))
    else NativeKernel.Q.mulRaw rate (NativeKernel.Q.mulRaw ⟨2, 1⟩ ⟨3927, 1250⟩)) =
    if 2 < toRat dlVal then
      toRat rate * (2 * (3927 / 1250) - 2 * toRat b.aLo) - (toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2
    else toRat rate * (2 * (3927 / 1250)) := by
    by_cases h : NativeKernel.Q.lt ⟨2, 1⟩ dlVal = true
    · have h' : 2 < toRat dlVal := by simpa [h2r] using (q_lt_iff h2d hdl).mp h
      rw [ite_eq_left h, ite_eq_left h',
          toRat_subRaw (mulRaw_den_pos hr (subRaw_den_pos (mulRaw_den_pos h2d hpd) (mulRaw_den_pos h2d haLo)))
            (half_den_pos (mulRaw_den_pos (mulRaw_den_pos (subRaw_den_pos hdl h2d) hdl) hcLo)),
          toRat_mulRaw hr (subRaw_den_pos (mulRaw_den_pos h2d hpd) (mulRaw_den_pos h2d haLo)),
          toRat_subRaw (mulRaw_den_pos h2d hpd) (mulRaw_den_pos h2d haLo),
          toRat_mulRaw h2d hpd, toRat_mulRaw h2d haLo,
          toRat_half (mulRaw_den_pos (mulRaw_den_pos (subRaw_den_pos hdl h2d) hdl) hcLo),
          toRat_mulRaw (mulRaw_den_pos (subRaw_den_pos hdl h2d) hdl) hcLo,
          toRat_mulRaw (subRaw_den_pos hdl h2d) hdl, toRat_subRaw hdl h2d, h2r, hpr]
    · have h' : ¬ 2 < toRat dlVal := by simpa [h2r] using mt (q_lt_iff h2d hdl).mpr h
      rw [ite_eq_right h, ite_eq_right h', toRat_mulRaw hr (mulRaw_den_pos h2d hpd), toRat_mulRaw h2d hpd, h2r, hpr]
  rw [toRat_max (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hcu hcHi)) (mulRaw_den_pos hr (mulRaw_den_pos h2d haHi)))
        (max_den_pos (mulRaw_den_pos hr hpd) hbackD),
      toRat_max (mulRaw_den_pos hr hpd) hbackD,
      toRat_addRaw (mulRaw_den_pos h2d (mulRaw_den_pos hcu hcHi)) (mulRaw_den_pos hr (mulRaw_den_pos h2d haHi)),
      toRat_mulRaw h2d (mulRaw_den_pos hcu hcHi), toRat_mulRaw hcu hcHi,
      toRat_mulRaw hr (mulRaw_den_pos h2d haHi), toRat_mulRaw h2d haHi,
      toRat_mulRaw hr hpd, h2r, hpr, hback]
  congr 1; ring

theorem bridgePriceCheck_eq {rate dlVal fee : NativeKernel.Q} {b : NativeKernel.Interval.Band}
    (hr : 0 < rate.den) (hdl : 0 < dlVal.den) (hf : 0 < fee.den) (hb : ValidBand b) :
    NativeKernel.Interval.bridgePriceCheck rate dlVal fee b =
      B17.Bridge.Classification.SeventeenBridgeCorner.Price.check (toRat rate) (toRat dlVal) (toRat fee) (toBand b) := by
  apply Bool.eq_iff_iff.mpr
  unfold NativeKernel.Interval.bridgePriceCheck B17.Bridge.Classification.SeventeenBridgeCorner.Price.check
  have h0d : 0 < NativeKernel.Q.zero.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : NativeKernel.Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  have hceilD := bridgePriceCeiling_den_pos hr hb hdl
  have hpre :
      (NativeKernel.Q.le NativeKernel.Q.zero rate && NativeKernel.Q.le NativeKernel.Q.zero dlVal &&
       NativeKernel.Q.le (NativeKernel.Q.sqRaw dlVal) (NativeKernel.Q.mulRaw ⟨4, 1⟩ b.loSq) &&
       NativeKernel.Q.le (NativeKernel.Interval.bridgePriceCeiling rate b dlVal) fee) = true ↔
      (0 ≤ toRat rate ∧ 0 ≤ toRat dlVal ∧ toRat dlVal ^ 2 ≤ 4 * (toBand b).loSq ∧
       B17.Bridge.Classification.SeventeenBridgeCorner.Price.ceiling (toRat rate) (toBand b) (toRat dlVal) ≤ toRat fee) := by
    simp only [Bool.and_eq_true, q_le_iff, h0d, h4d, hr, hdl, hf, hb.1, sqRaw_den_pos, mulRaw_den_pos,
      hceilD, toRat_zero, toRat_sqRaw, toRat_mulRaw, h4r,
      toRat_bridgePriceCeiling hr hb hdl, toBand]
    tauto
  by_cases h :
      (NativeKernel.Q.le NativeKernel.Q.zero rate && NativeKernel.Q.le NativeKernel.Q.zero dlVal &&
       NativeKernel.Q.le (NativeKernel.Q.sqRaw dlVal) (NativeKernel.Q.mulRaw ⟨4, 1⟩ b.loSq) &&
       NativeKernel.Q.le (NativeKernel.Interval.bridgePriceCeiling rate b dlVal) fee) = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    simp only [validBand_eq hb, hpre.mp h, and_true]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, ite_true, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
    intro hall
    have := hpre.mpr hall.2
    rw [h] at this; exact Bool.noConfusion this

/-! ### 4. `VWCached` invariant and equivalence lemmas -/

structure VWCachedOk (slope : NativeKernel.Q) (V W : NativeKernel.Bounds) (C : NativeKernel.Interval.VWCached) : Prop where
  dlSq_den : 0 < C.dlSq.den
  duSq_den : 0 < C.duSq.den
  vwLo4_den : 0 < C.vwLo4.den
  vwHi4_den : 0 < C.vwHi4.den
  vwLoHalf_den : 0 < C.vwLoHalf.den
  cSlope_den : 0 < C.cSlope.den
  dlSq_eq : toRat C.dlSq = DiskCovering.N29.Lower.Classification.AnnularPrice.dl (toBounds V) (toBounds W) ^ 2
  duSq_eq : toRat C.duSq = DiskCovering.N29.Lower.Classification.AnnularPrice.du (toBounds V) (toBounds W) ^ 2
  vwLo4_eq : toRat C.vwLo4 = 4 * ((toBounds V).lo * (toBounds W).lo)
  vwHi4_eq : toRat C.vwHi4 = 4 * ((toBounds V).hi * (toBounds W).hi)
  vwLoHalf_eq : toRat C.vwLoHalf = (toBounds V).lo * (toBounds W).lo / 2
  cSlope_eq : toRat C.cSlope = (toBounds V).lo * (toBounds W).lo / 2 - toRat slope
  ang_ok : C.angState = 0 ∨
    (C.ca = (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).1 ∧
     C.ua = (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 ∧
     C.cb = (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).1 ∧
     C.ub = (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 ∧
     0 < C.angSum.den ∧
     toRat C.angSum = toRat C.ua + toRat C.ub ∧
     (C.angState = 1 ∨
      (C.angState = 2 ∧
        (NativeKernel.Trig.angleRowCheck C.ca C.ua V NativeKernel.Interval.chordQ &&
         NativeKernel.Trig.angleRowCheck C.cb C.ub W NativeKernel.Interval.chordQ) = true) ∨
      (C.angState = 3 ∧
        (NativeKernel.Trig.angleRowCheck C.ca C.ua V NativeKernel.Interval.chordQ &&
         NativeKernel.Trig.angleRowCheck C.cb C.ub W NativeKernel.Interval.chordQ) = false)))

theorem mkVWCached_ok {slope : NativeKernel.Q} {V W : NativeKernel.Bounds}
    (hs : 0 < slope.den) (hV : ValidB V) (hW : ValidB W) :
    VWCachedOk slope V W (NativeKernel.Interval.mkVWCached slope V W) := by
  have h4d : 0 < (⟨4, 1⟩ : NativeKernel.Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  refine
    { dlSq_den := sqRaw_den_pos (dl_den_pos hV hW)
      duSq_den := sqRaw_den_pos (du_den_pos hV hW)
      vwLo4_den := mulRaw_den_pos h4d (mulRaw_den_pos hV.1 hW.1)
      vwHi4_den := mulRaw_den_pos h4d (mulRaw_den_pos hV.2 hW.2)
      vwLoHalf_den := half_den_pos (mulRaw_den_pos hV.1 hW.1)
      cSlope_den := subRaw_den_pos (half_den_pos (mulRaw_den_pos hV.1 hW.1)) hs
      dlSq_eq := by rw [NativeKernel.Interval.mkVWCached]; dsimp only; rw [toRat_sqRaw (dl_den_pos hV hW), toRat_dl hV hW]
      duSq_eq := by rw [NativeKernel.Interval.mkVWCached]; dsimp only; rw [toRat_sqRaw (du_den_pos hV hW), toRat_du hV hW]
      vwLo4_eq := by rw [NativeKernel.Interval.mkVWCached]; dsimp only; rw [toRat_mulRaw h4d (mulRaw_den_pos hV.1 hW.1), toRat_mulRaw hV.1 hW.1, h4r]; rfl
      vwHi4_eq := by rw [NativeKernel.Interval.mkVWCached]; dsimp only; rw [toRat_mulRaw h4d (mulRaw_den_pos hV.2 hW.2), toRat_mulRaw hV.2 hW.2, h4r]; rfl
      vwLoHalf_eq := by rw [NativeKernel.Interval.mkVWCached]; dsimp only; rw [toRat_half (mulRaw_den_pos hV.1 hW.1), toRat_mulRaw hV.1 hW.1]; rfl
      cSlope_eq := by rw [NativeKernel.Interval.mkVWCached]; dsimp only; rw [toRat_subRaw (half_den_pos (mulRaw_den_pos hV.1 hW.1)) hs, toRat_half (mulRaw_den_pos hV.1 hW.1), toRat_mulRaw hV.1 hW.1]; rfl
      ang_ok := Or.inl rfl }

theorem zlCached_den_pos {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    {C : NativeKernel.Interval.VWCached} (hC : VWCachedOk slope V W C) (hT : ValidB T) :
    0 < (NativeKernel.Interval.zlCached C T).den :=
  addRaw_den_pos hC.dlSq_den (mulRaw_den_pos hC.vwLo4_den (sqRaw_den_pos (max_den_pos (by decide) (sinLoRaw_den_pos (half_den_pos hT.1)))))

theorem zuCached_den_pos {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    {C : NativeKernel.Interval.VWCached} (hC : VWCachedOk slope V W C) (hT : ValidB T) :
    0 < (NativeKernel.Interval.zuCached C T).den :=
  addRaw_den_pos hC.duSq_den (mulRaw_den_pos hC.vwHi4_den (sqRaw_den_pos (sinHiRaw_den_pos (half_den_pos hT.2))))

theorem basePriceCached_den_pos {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    {C : NativeKernel.Interval.VWCached} (hC : VWCachedOk slope V W C) (hT : ValidB T) :
    0 < (NativeKernel.Interval.basePriceCached C T).den :=
  addRaw_den_pos (scaleLoRaw_den_pos hT hC.cSlope_den) (mulRaw_den_pos hC.vwLoHalf_den (subRaw_den_pos (sinLoRaw_den_pos hT.2) hT.2))

theorem toRat_zlCached {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    {C : NativeKernel.Interval.VWCached} (hC : VWCachedOk slope V W C) (hT : ValidB T) :
    toRat (NativeKernel.Interval.zlCached C T) = DiskCovering.N29.Lower.Classification.AnnularPrice.zl (toBounds V) (toBounds W) (toBounds T) := by
  unfold NativeKernel.Interval.zlCached DiskCovering.N29.Lower.Classification.AnnularPrice.zl
    DiskCovering.N29.Lower.Classification.AnnularPrice.pl DiskCovering.N29.Lower.Classification.AnnularPrice.sl
  have h0d : 0 < NativeKernel.Q.zero.den := by decide
  have hsD := sinLoRaw_den_pos (half_den_pos hT.1)
  have hsin : toRat (NativeKernel.Trig.sinLoRaw T.lo.half) =
      (Exact.Interval.RationalTrig.sinRadianBounds ((toBounds T).lo / 2)).1 := by
    rw [toRat_sinLoRaw (half_den_pos hT.1), toRat_half hT.1]; rfl
  rw [toRat_addRaw hC.dlSq_den (mulRaw_den_pos hC.vwLo4_den (sqRaw_den_pos (max_den_pos h0d hsD))),
      hC.dlSq_eq, toRat_mulRaw hC.vwLo4_den (sqRaw_den_pos (max_den_pos h0d hsD)),
      hC.vwLo4_eq, toRat_sqRaw (max_den_pos h0d hsD), toRat_max h0d hsD, toRat_zero, hsin]

theorem toRat_zuCached {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    {C : NativeKernel.Interval.VWCached} (hC : VWCachedOk slope V W C) (hT : ValidB T) :
    toRat (NativeKernel.Interval.zuCached C T) = DiskCovering.N29.Lower.Classification.AnnularPrice.zu (toBounds V) (toBounds W) (toBounds T) := by
  unfold NativeKernel.Interval.zuCached DiskCovering.N29.Lower.Classification.AnnularPrice.zu
    DiskCovering.N29.Lower.Classification.AnnularPrice.pu DiskCovering.N29.Lower.Classification.AnnularPrice.su
  have hsD := sinHiRaw_den_pos (half_den_pos hT.2)
  have hsin : toRat (NativeKernel.Trig.sinHiRaw T.hi.half) =
      (Exact.Interval.RationalTrig.sinRadianBounds ((toBounds T).hi / 2)).2 := by
    rw [toRat_sinHiRaw (half_den_pos hT.2), toRat_half hT.2]; rfl
  rw [toRat_addRaw hC.duSq_den (mulRaw_den_pos hC.vwHi4_den (sqRaw_den_pos hsD)),
      hC.duSq_eq, toRat_mulRaw hC.vwHi4_den (sqRaw_den_pos hsD),
      hC.vwHi4_eq, toRat_sqRaw hsD, hsin]

theorem toRat_basePriceCached {slope : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    {C : NativeKernel.Interval.VWCached} (hC : VWCachedOk slope V W C) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (rate intercept : ℚ) :
    toRat (NativeKernel.Interval.basePriceCached C T) =
      DiskCovering.N29.Lower.Classification.AnnularPrice.base ⟨rate, toRat slope, intercept⟩ (toBounds V) (toBounds W) (toBounds T) := by
  unfold NativeKernel.Interval.basePriceCached DiskCovering.N29.Lower.Classification.AnnularPrice.base DiskCovering.N29.Lower.Classification.AnnularPrice.pl
  have hsD := sinLoRaw_den_pos hT.2
  rw [toRat_addRaw (scaleLoRaw_den_pos hT hC.cSlope_den) (mulRaw_den_pos hC.vwLoHalf_den (subRaw_den_pos hsD hT.2)),
      toRat_scaleLoRaw hT hC.cSlope_den hTle, hC.cSlope_eq,
      toRat_mulRaw hC.vwLoHalf_den (subRaw_den_pos hsD hT.2), hC.vwLoHalf_eq,
      toRat_subRaw hsD hT.2, toRat_sinLoRaw hT.2]
  simp only [toBounds]

theorem turnStopCached_eq {slope extra : NativeKernel.Q} {V W T : NativeKernel.Bounds}
    {C : NativeKernel.Interval.VWCached}
    (he : 0 < extra.den) (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hC : VWCachedOk slope V W C) :
    let res := NativeKernel.Interval.turnStopCached extra V W T C
    res.1 = NativeKernel.Interval.turnStop extra V W T ∧ VWCachedOk slope V W res.2 := by
  have hqd : 0 < NativeKernel.Interval.chordQ.den := by decide
  have hqr : toRat NativeKernel.Interval.chordQ = 3609 / 800 := by
    norm_num [toRat, NativeKernel.Interval.chordQ]
  obtain ⟨hVa, hVb⟩ := angleRow_valid hV hqd
  obtain ⟨hWa, hWb⟩ := angleRow_valid hW hqd
  obtain ⟨hV1, hV2⟩ := angleRow_eq hV hqd
  obtain ⟨hW1, hW2⟩ := angleRow_eq hW hqd
  rw [hqr] at hV1 hV2 hW1 hW2
  have hchkV := angleRowCheck_eq hVa hVb hV hqd
  have hchkW := angleRowCheck_eq hWa hWb hW hqd
  rw [hqr, hV1, hV2] at hchkV
  rw [hqr, hW1, hW2] at hchkW
  have htsSpec := turnStop_eq he hV hW hT
  have hspec :
      NativeKernel.Interval.turnStop extra V W T =
        ((NativeKernel.Trig.angleRowCheck (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).1
            (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 V NativeKernel.Interval.chordQ &&
          NativeKernel.Trig.angleRowCheck (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).1
            (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 W NativeKernel.Interval.chordQ) &&
          decide (toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
                  toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 +
                  toRat extra < (toBounds T).lo)) := by
    rw [htsSpec, hchkV, hchkW, hV2, hW2]
  have hua0 : 0 ≤ toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 := proposeAngle_nonneg _
  have hub0 : 0 ≤ toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 := proposeAngle_nonneg _
  dsimp only
  unfold NativeKernel.Interval.turnStopCached
  by_cases h0 : NativeKernel.Q.lt extra T.lo = true
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ite_false]
    rcases hC.ang_ok with hst0 | ⟨hca, hua, hcb, hub, hsumD, hsumR, hst123⟩
    · simp only [hst0, beq_iff_eq, show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 2 by decide,
        show (0 : Nat) ≠ 1 by decide, ite_false]
      set s := NativeKernel.Q.addRaw (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2
        (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2
      have hsD : 0 < s.den := addRaw_den_pos hVb hWb
      have hsR : toRat s = toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
          toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 := toRat_addRaw hVb hWb
      have hlt : NativeKernel.Q.lt (NativeKernel.Q.addRaw s extra) T.lo = true ↔
          toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
          toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 +
          toRat extra < (toBounds T).lo := by
        rw [q_lt_iff (addRaw_den_pos hsD he) hT.1, toRat_addRaw hsD he, hsR]; rfl
      by_cases hltb : NativeKernel.Q.lt (NativeKernel.Q.addRaw s extra) T.lo = true
      · simp only [hltb, Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases hok : (NativeKernel.Trig.angleRowCheck (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).1
            (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 V NativeKernel.Interval.chordQ &&
          NativeKernel.Trig.angleRowCheck (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).1
            (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 W NativeKernel.Interval.chordQ) = true
        · simp only [hok, ite_true]
          refine ⟨by rw [hspec, hok, decide_eq_true (hlt.mp hltb)]; rfl, ?_⟩
          exact { hC with ang_ok := Or.inr ⟨rfl, rfl, rfl, rfl, hsD, hsR, Or.inr (Or.inl ⟨rfl, hok⟩)⟩ }
        · simp only [Bool.not_eq_true] at hok
          simp only [hok, Bool.false_eq_true, ite_false]
          refine ⟨by rw [hspec, hok]; rfl, ?_⟩
          exact { hC with ang_ok := Or.inr ⟨rfl, rfl, rfl, rfl, hsD, hsR, Or.inr (Or.inr ⟨rfl, hok⟩)⟩ }
      · simp only [Bool.not_eq_true] at hltb
        simp only [hltb, Bool.not_false, ite_true]
        have hnf : ¬ (toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
            toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 +
            toRat extra < (toBounds T).lo) := fun h => by rw [hlt.mpr h] at hltb; exact Bool.noConfusion hltb
        refine ⟨by rw [hspec, decide_eq_false hnf, Bool.and_false], ?_⟩
        exact { hC with ang_ok := Or.inr ⟨rfl, rfl, rfl, rfl, hsD, hsR, Or.inl rfl⟩ }
    · have hlt : NativeKernel.Q.lt (NativeKernel.Q.addRaw C.angSum extra) T.lo = true ↔
          toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
          toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 +
          toRat extra < (toBounds T).lo := by
        rw [q_lt_iff (addRaw_den_pos hsumD he) hT.1, toRat_addRaw hsumD he, hsumR, hua, hub]; rfl
      rcases hst123 with hst1 | ⟨hst2, hok2⟩ | ⟨hst3, hok3⟩
      · simp only [hst1, beq_iff_eq, show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 2 by decide, ite_false, ite_true]
        by_cases hltb : NativeKernel.Q.lt (NativeKernel.Q.addRaw C.angSum extra) T.lo = true
        · simp only [hltb, Bool.not_true, Bool.false_eq_true, ite_false]
          by_cases hok : (NativeKernel.Trig.angleRowCheck C.ca C.ua V NativeKernel.Interval.chordQ &&
              NativeKernel.Trig.angleRowCheck C.cb C.ub W NativeKernel.Interval.chordQ) = true
          · simp only [hok, ite_true]
            refine ⟨by rw [hspec, decide_eq_true (hlt.mp hltb), ← hca, ← hua, ← hcb, ← hub, hok]; rfl, ?_⟩
            exact { hC with ang_ok := Or.inr ⟨hca, hua, hcb, hub, hsumD, hsumR, Or.inr (Or.inl ⟨rfl, hok⟩)⟩ }
          · simp only [Bool.not_eq_true] at hok
            simp only [hok, Bool.false_eq_true, ite_false]
            refine ⟨by rw [hspec, ← hca, ← hua, ← hcb, ← hub, hok]; rfl, ?_⟩
            exact { hC with ang_ok := Or.inr ⟨hca, hua, hcb, hub, hsumD, hsumR, Or.inr (Or.inr ⟨rfl, hok⟩)⟩ }
        · simp only [Bool.not_eq_true] at hltb
          simp only [hltb, Bool.not_false, ite_true]
          have hnf : ¬ (toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
              toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 +
              toRat extra < (toBounds T).lo) := fun h => by rw [hlt.mpr h] at hltb; exact Bool.noConfusion hltb
          exact ⟨by rw [hspec, decide_eq_false hnf, Bool.and_false], hC⟩
      · simp only [hst2, beq_iff_eq, show (2 : Nat) ≠ 3 by decide, ite_false, ite_true]
        refine ⟨?_, hC⟩
        have hd : decide (toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
            toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 +
            toRat extra < (toBounds T).lo) =
            NativeKernel.Q.lt (NativeKernel.Q.addRaw C.angSum extra) T.lo :=
          Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, ← hlt])
        rw [hspec, hd, ← hca, ← hua, ← hcb, ← hub, hok2, Bool.true_and]
      · simp only [hst3, beq_self_eq_true, ite_true]
        exact ⟨by rw [hspec, ← hca, ← hua, ← hcb, ← hub, hok3, Bool.false_and], hC⟩
  · simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.not_false, ite_true]
    have hpropose0 : ∀ c : NativeKernel.Q, 0 ≤ toRat (NativeKernel.Trig.proposeAngle c) := by
      intro c
      unfold NativeKernel.Trig.proposeAngle
      split_ifs
      · rw [toRat_zero]
      · rw [toRat_mkNorm _ _ (by decide : 0 < NativeKernel.Trig.angleScale)]
        exact div_nonneg (by positivity) (by positivity)
    have hua0 : 0 ≤ toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 := by
      unfold NativeKernel.Trig.angleRow; exact hpropose0 _
    have hub0 : 0 ≤ toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 := by
      unfold NativeKernel.Trig.angleRow; exact hpropose0 _
    have hnf : ¬ (toRat (NativeKernel.Trig.angleRow V NativeKernel.Interval.chordQ).2 +
        toRat (NativeKernel.Trig.angleRow W NativeKernel.Interval.chordQ).2 +
        toRat extra < (toBounds T).lo) := by
      intro h
      have h0' : toRat extra < toRat T.lo := by dsimp [toBounds] at h; linarith
      have := (q_lt_iff he hT.1).mpr h0'
      rw [h0] at this; exact Bool.noConfusion this
    exact ⟨by rw [hspec, decide_eq_false hnf, Bool.and_false], hC⟩

section TrigFastBridges

open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.Classification.NativeBridge

/-! ### 1. Exact equivalence and antitonicity of `cosProposalFast` -/

theorem cosProposalFast_eq (x : Nat) :
    TrigFast.cosProposalFast x = Trig.cosProposal x := by
  have h0 : (1000000000000000000000000000000 : Int) * ((x : Int) * (x : Int)) /
      2000000000000000000000000 =
      500000 * ((x : Int) * (x : Int)) := by
    have heq : (1000000000000000000000000000000 : Int) * ((x : Int) * (x : Int)) =
        (500000 * ((x : Int) * (x : Int))) * 2000000000000000000000000 := by ring
    rw [heq, Int.mul_ediv_cancel _ (by decide)]
  unfold TrigFast.cosProposalFast Trig.cosProposal TrigFast.aa24 Trig.cosScale Trig.angleScale
  simp only [Id.run, forIn, Std.Legacy.Range.forIn'_eq_forIn'_range',
    Std.Legacy.Range.size, List.range', List.forIn'_cons, List.forIn'_nil,
    Bind.bind, Pure.pure, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul,
    Nat.reduceMod, ↓reduceIte, beq_self_eq_true]
  norm_num
  simp only [h0, Int.mul_assoc]

private theorem div_mono_nonneg {a b d : Int} (hab : a ≤ b) (hd : 0 < d) :
    a / d ≤ b / d := by
  rw [Int.le_ediv_iff_mul_le hd]
  exact le_trans (Int.ediv_mul_le a (ne_of_gt hd)) hab

theorem div_ceil_ge (a : Int) {d : Int} (hd : 0 < d) :
    a ≤ ((a + d - 1) / d) * d := by
  have h1 := Int.emod_add_mul_ediv (a + d - 1) d
  have h2 := Int.emod_lt_of_pos (a + d - 1) hd
  linarith

private theorem div_sub_bound {a b d : Int} (hd : 0 < d) :
    b / d - a / d ≤ (b - a) / d + 1 := by
  have h1 := Int.emod_add_mul_ediv a d
  have h2 := Int.emod_lt_of_pos a hd
  have h3 : (b / d) * d ≤ b := Int.ediv_mul_le b (ne_of_gt hd)
  have h4 : (b / d - a / d - 1) * d ≤ b - a := by nlinarith
  have h5 : b / d - a / d - 1 ≤ (b - a) / d := (Int.le_ediv_iff_mul_le hd).mpr h4
  omega

private theorem div_le_of_mul {p q d : Int} (hd : 0 < d) (h : p ≤ q * d) : p / d ≤ q := by
  have hlt : p < (q + 1) * d := by linarith
  have h1 := Int.emod_add_mul_ediv p d
  have h2 := Int.emod_nonneg p (ne_of_gt hd)
  nlinarith

private theorem term_step_bounds {A xx yy a b c k K : Int}
    (hA : 0 < A) (hxx0 : 0 ≤ xx) (hxy : xx ≤ yy) (hyy : yy ≤ 4 * A)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) (hck : 4 * k ≤ c)
    (hcond : (b - a) * 4 + a * (yy - xx) / A + 1 ≤ c * K) :
    let a' := a * xx / (A * c)
    let b' := b * yy / (A * c)
    0 ≤ a' ∧ a' ≤ b' ∧ a' * k ≤ a ∧ b' - a' ≤ K + 1 := by
  have hd : 0 < A * c := mul_pos hA hc
  have ha' : 0 ≤ a * xx / (A * c) := Int.ediv_nonneg (mul_nonneg ha hxx0) (le_of_lt hd)
  have hab' : a * xx / (A * c) ≤ b * yy / (A * c) := div_mono_nonneg (by nlinarith) hd
  have hak : a * xx / (A * c) * k ≤ a := by
    have h1 : (a * xx / (A * c)) * (A * c) ≤ a * xx := Int.ediv_mul_le _ (ne_of_gt hd)
    have hxx : xx ≤ 4 * A := le_trans hxy hyy
    have h2 : a * xx ≤ a * (4 * A) := mul_le_mul_of_nonneg_left hxx ha
    have h3 : (a * xx / (A * c)) * (4 * k * A) ≤ (a * xx / (A * c)) * (A * c) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha'
    have h4 : (a * xx / (A * c) * k) * (4 * A) ≤ a * (4 * A) := by linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  have hdiff : b * yy / (A * c) - a * xx / (A * c) ≤ K + 1 := by
    have hs := div_sub_bound (a := a * xx) (b := b * yy) hd
    have h1 := Int.emod_add_mul_ediv (a * (yy - xx)) A
    have h2 := Int.emod_lt_of_pos (a * (yy - xx)) hA
    have hrem : a * (yy - xx) ≤ (a * (yy - xx) / A + 1) * A := by linarith
    have hid : b * yy - a * xx = (b - a) * yy + a * (yy - xx) := by ring
    have hby : (b - a) * yy ≤ (b - a) * (4 * A) := mul_le_mul_of_nonneg_left hyy (by omega)
    have hnum : b * yy - a * xx ≤ K * (A * c) := by rw [hid]; nlinarith
    have hdiv := div_le_of_mul hd hnum
    linarith
  exact ⟨ha', hab', hak, hdiff⟩

private theorem prod_div_le {a dxy A m : Int} (hA : 0 < A) (h : a * dxy ≤ m * A) :
    a * dxy / A ≤ m := div_le_of_mul hA h

private theorem prod_shrink {t t' d m m' k A : Int}
    (hd : 0 ≤ d) (hA : 0 < A) (hk : 0 < k) (hstep : t' * k ≤ t) (hprev : t * d ≤ m * A)
    (hm : m ≤ k * m') : t' * d ≤ m' * A := by
  have h1 : (t' * k) * d ≤ t * d := mul_le_mul_of_nonneg_right hstep hd
  have h2 : m * A ≤ (k * m') * A := mul_le_mul_of_nonneg_right hm (le_of_lt hA)
  have h3 : k * (t' * d) ≤ k * (m' * A) := by linarith
  exact le_of_mul_le_mul_left h3 hk

/-- Step inequality: for `0 ≤ x < 2 * 10^12`, `cosProposalFast (x + 1) ≤ cosProposalFast x`. -/
private theorem cosProposalFast_step (x : Nat) (hx : x < 2 * Trig.angleScale) :
    TrigFast.cosProposalFast (x + 1) ≤ TrigFast.cosProposalFast x := by
  have hx1 : (((x + 1 : Nat) : Int)) = (x : Int) + 1 := by push_cast; rfl
  unfold TrigFast.cosProposalFast
  rw [hx1]
  have hA : TrigFast.aa24 = 1000000000000000000000000 := rfl
  have hApos : 0 < TrigFast.aa24 := by rw [hA]; norm_num
  have hX0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hXlt : (x : Int) < 2000000000000 := by
    have : (x : Int) < (2 * Trig.angleScale : Nat) := by exact_mod_cast hx
    simpa [Trig.angleScale] using this
  let xx : Int := (x : Int) * (x : Int)
  let yy : Int := ((x : Int) + 1) * ((x : Int) + 1)
  have hxx0 : 0 ≤ xx := mul_nonneg hX0 hX0
  have hxy : xx ≤ yy := by dsimp only [xx, yy]; nlinarith
  have hd_nn : 0 ≤ yy - xx := sub_nonneg.mpr hxy
  have hyy_le : yy ≤ 4 * TrigFast.aa24 := by dsimp only [yy]; rw [hA]; nlinarith
  have hxx_le : xx ≤ 4 * TrigFast.aa24 := le_trans hxy hyy_le
  let t0 : Int := 500000 * xx
  let u0 : Int := 500000 * yy
  have h0_nn : 0 ≤ t0 := by dsimp only [t0]; nlinarith
  have h0_le : t0 ≤ u0 := by dsimp only [t0, u0]; nlinarith
  have hD_pos : 500000 ≤ u0 - t0 := by dsimp only [t0, u0, xx, yy]; nlinarith
  have ht0_prod : t0 * (yy - xx) ≤ (4 * (u0 - t0)) * TrigFast.aa24 := by
    have h1 : t0 * (yy - xx) = (u0 - t0) * xx := by dsimp only [t0, u0]; ring
    rw [h1]
    have h2 : (u0 - t0) * xx ≤ (u0 - t0) * (4 * TrigFast.aa24) :=
      mul_le_mul_of_nonneg_left hxx_le (by omega)
    linarith
  -- Step 1 (`c = 12`): special tight bound `u1 - t1 ≤ (u0 - t0) * 2 / 3 + 1`
  let t1 : Int := t0 * xx / (TrigFast.aa24 * 12)
  let u1 : Int := u0 * yy / (TrigFast.aa24 * 12)
  have h12 : 0 < TrigFast.aa24 * 12 := by linarith
  have h1_nn : 0 ≤ t1 := Int.ediv_nonneg (mul_nonneg h0_nn hxx0) (le_of_lt h12)
  have h1_le : t1 ≤ u1 := div_mono_nonneg (mul_le_mul h0_le hxy hxx0 (by omega)) h12
  have ht1_le : t1 * 3 ≤ t0 := by
    have h1 := Int.ediv_mul_le (t0 * xx) (ne_of_gt h12)
    have h2 : t0 * xx ≤ t0 * (4 * TrigFast.aa24) := mul_le_mul_of_nonneg_left hxx_le h0_nn
    have h3 : (t1 * 3) * (4 * TrigFast.aa24) ≤ t0 * (4 * TrigFast.aa24) := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  have hd1 : u1 - t1 ≤ (u0 - t0) * 2 / 3 + 1 := by
    have hs := div_sub_bound (a := t0 * xx) (b := u0 * yy) h12
    have hsum : u0 * yy - t0 * xx = (u0 - t0) * (yy + xx) := by dsimp only [t0, u0]; ring
    have h1 := Int.emod_add_mul_ediv ((u0 - t0) * 2) 3
    have h2 := Int.emod_lt_of_pos ((u0 - t0) * 2) (by norm_num : (0 : Int) < 3)
    have hyx : yy + xx ≤ 8 * TrigFast.aa24 := by linarith
    have hmul : (u0 - t0) * (yy + xx) ≤ (u0 - t0) * (8 * TrigFast.aa24) :=
      mul_le_mul_of_nonneg_left hyx (by omega)
    have hnum : u0 * yy - t0 * xx < ((u0 - t0) * 2 / 3 + 1) * (TrigFast.aa24 * 12) := by
      have h3 : (u0 - t0) * 2 < ((u0 - t0) * 2 / 3 + 1) * 3 := by linarith
      have h4 : ((u0 - t0) * 2) * (4 * TrigFast.aa24) < (((u0 - t0) * 2 / 3 + 1) * 3) * (4 * TrigFast.aa24) :=
        mul_lt_mul_of_pos_right h3 (by linarith)
      linarith
    have hq : (u0 * yy - t0 * xx) / (TrigFast.aa24 * 12) ≤ (u0 - t0) * 2 / 3 := by
      have h3 := Int.emod_add_mul_ediv (u0 * yy - t0 * xx) (TrigFast.aa24 * 12)
      have h4 := Int.emod_nonneg (u0 * yy - t0 * xx) (ne_of_gt h12)
      have hlt_m : (TrigFast.aa24 * 12) * ((u0 * yy - t0 * xx) / (TrigFast.aa24 * 12)) <
          (TrigFast.aa24 * 12) * ((u0 - t0) * 2 / 3 + 1) := by linarith only [h3, h4, hnum]
      have hlt := Int.lt_of_mul_lt_mul_left hlt_m (le_of_lt h12)
      omega
    linarith
  have ht1_prod : t1 * (yy - xx) ≤ (2 * (u0 - t0)) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht1_le ht0_prod (by omega)
  -- Steps 2..9 via `term_step_bounds` + `prod_shrink`
  let t2 : Int := t1 * xx / (TrigFast.aa24 * 30)
  let u2 : Int := u1 * yy / (TrigFast.aa24 * 30)
  obtain ⟨h2_nn, h2_le, ht2_le, hd2⟩ :
      0 ≤ t2 ∧ t2 ≤ u2 ∧ t2 * 7 ≤ t1 ∧ u2 - t2 ≤ (u0 - t0) / 5 + 1 :=
    term_step_bounds (c := 30) (k := 7) (K := (u0 - t0) / 5) hApos hxx0 hxy hyy_le h1_nn h1_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht1_prod; omega)
  have ht2_prod : t2 * (yy - xx) ≤ (u0 - t0) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht2_le ht1_prod (by omega)
  let t3 : Int := t2 * xx / (TrigFast.aa24 * 56)
  let u3 : Int := u2 * yy / (TrigFast.aa24 * 56)
  obtain ⟨h3_nn, h3_le, ht3_le, hd3⟩ :
      0 ≤ t3 ∧ t3 ≤ u3 ∧ t3 * 14 ≤ t2 ∧ u3 - t3 ≤ (u0 - t0) / 25 + 1 :=
    term_step_bounds (c := 56) (k := 14) (K := (u0 - t0) / 25) hApos hxx0 hxy hyy_le h2_nn h2_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht2_prod; omega)
  have ht3_prod : t3 * (yy - xx) ≤ ((u0 - t0) / 10) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht3_le ht2_prod (by omega)
  let t4 : Int := t3 * xx / (TrigFast.aa24 * 90)
  let u4 : Int := u3 * yy / (TrigFast.aa24 * 90)
  obtain ⟨h4_nn, h4_le, ht4_le, hd4⟩ :
      0 ≤ t4 ∧ t4 ≤ u4 ∧ t4 * 22 ≤ t3 ∧ u4 - t4 ≤ (u0 - t0) / 100 + 1 :=
    term_step_bounds (c := 90) (k := 22) (K := (u0 - t0) / 100) hApos hxx0 hxy hyy_le h3_nn h3_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht3_prod; omega)
  have ht4_prod : t4 * (yy - xx) ≤ ((u0 - t0) / 100) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht4_le ht3_prod (by omega)
  let t5 : Int := t4 * xx / (TrigFast.aa24 * 132)
  let u5 : Int := u4 * yy / (TrigFast.aa24 * 132)
  obtain ⟨h5_nn, h5_le, ht5_le, hd5⟩ :
      0 ≤ t5 ∧ t5 ≤ u5 ∧ t5 * 33 ≤ t4 ∧ u5 - t5 ≤ (u0 - t0) / 100 + 1 :=
    term_step_bounds (c := 132) (k := 33) (K := (u0 - t0) / 100) hApos hxx0 hxy hyy_le h4_nn h4_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht4_prod; omega)
  have ht5_prod : t5 * (yy - xx) ≤ ((u0 - t0) / 100) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht5_le ht4_prod (by omega)
  let t6 : Int := t5 * xx / (TrigFast.aa24 * 182)
  let u6 : Int := u5 * yy / (TrigFast.aa24 * 182)
  obtain ⟨h6_nn, h6_le, ht6_le, hd6⟩ :
      0 ≤ t6 ∧ t6 ≤ u6 ∧ t6 * 45 ≤ t5 ∧ u6 - t6 ≤ (u0 - t0) / 100 + 1 :=
    term_step_bounds (c := 182) (k := 45) (K := (u0 - t0) / 100) hApos hxx0 hxy hyy_le h5_nn h5_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht5_prod; omega)
  have ht6_prod : t6 * (yy - xx) ≤ ((u0 - t0) / 100) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht6_le ht5_prod (by omega)
  let t7 : Int := t6 * xx / (TrigFast.aa24 * 240)
  let u7 : Int := u6 * yy / (TrigFast.aa24 * 240)
  obtain ⟨h7_nn, h7_le, ht7_le, hd7⟩ :
      0 ≤ t7 ∧ t7 ≤ u7 ∧ t7 * 60 ≤ t6 ∧ u7 - t7 ≤ (u0 - t0) / 100 + 1 :=
    term_step_bounds (c := 240) (k := 60) (K := (u0 - t0) / 100) hApos hxx0 hxy hyy_le h6_nn h6_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht6_prod; omega)
  have ht7_prod : t7 * (yy - xx) ≤ ((u0 - t0) / 100) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht7_le ht6_prod (by omega)
  let t8 : Int := t7 * xx / (TrigFast.aa24 * 306)
  let u8 : Int := u7 * yy / (TrigFast.aa24 * 306)
  obtain ⟨h8_nn, h8_le, ht8_le, hd8⟩ :
      0 ≤ t8 ∧ t8 ≤ u8 ∧ t8 * 76 ≤ t7 ∧ u8 - t8 ≤ (u0 - t0) / 100 + 1 :=
    term_step_bounds (c := 306) (k := 76) (K := (u0 - t0) / 100) hApos hxx0 hxy hyy_le h7_nn h7_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht7_prod; omega)
  have ht8_prod : t8 * (yy - xx) ≤ ((u0 - t0) / 100) * TrigFast.aa24 :=
    prod_shrink hd_nn hApos (by norm_num) ht8_le ht7_prod (by omega)
  let t9 : Int := t8 * xx / (TrigFast.aa24 * 380)
  let u9 : Int := u8 * yy / (TrigFast.aa24 * 380)
  obtain ⟨_, _, _, hd9⟩ :
      0 ≤ t9 ∧ t9 ≤ u9 ∧ t9 * 95 ≤ t8 ∧ u9 - t9 ≤ (u0 - t0) / 100 + 1 :=
    term_step_bounds (c := 380) (k := 95) (K := (u0 - t0) / 100) hApos hxx0 hxy hyy_le h8_nn h8_le
      (by norm_num) (by norm_num) (by have := prod_div_le hApos ht8_prod; omega)
  have hfinal : (u1 - t1) + (u3 - t3) + (u5 - t5) + (u7 - t7) + (u9 - t9) ≤
      (u0 - t0) + (u2 - t2) + (u4 - t4) + (u6 - t6) + (u8 - t8) := by
    omega
  change (Trig.cosScale : Int) - u0 + u1 - u2 + u3 - u4 + u5 - u6 + u7 - u8 + u9 ≤
    (Trig.cosScale : Int) - t0 + t1 - t2 + t3 - t4 + t5 - t6 + t7 - t8 + t9
  linarith

theorem cosProposalFast_antitone {x y : Nat} (hxy : x ≤ y) (hy : y ≤ 2 * Trig.angleScale) :
    TrigFast.cosProposalFast y ≤ TrigFast.cosProposalFast x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := cosProposalFast_step (x + k) (by omega)
    have h2 := ih (by omega) (by omega)
    exact le_trans h1 h2

/-! ### 2. Exact equivalence of `bisectAngleFast` -/

theorem fdiv_le_iff {a b : Int} {d : Nat} (hd : 0 < d) :
    a ≤ Int.fdiv b (d : Int) ↔ a * (d : Int) ≤ b := by
  have hd' : (0 : Int) < (d : Int) := by exact_mod_cast hd
  rw [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt hd'), Int.le_ediv_iff_mul_le hd']

private theorem bisectAngle_of_bracket {cNum : Int} {cDen lo hi k m : Nat}
    (hDen : 0 < cDen)
    (hhiBound : hi ≤ 2 * Trig.angleScale)
    (hlo : lo < m) (hhi : m ≤ hi)
    (hsteps : hi - lo ≤ 2 ^ k)
    (hle : TrigFast.cosProposalFast m ≤ Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int))
    (hgt : ∀ j : Nat, j < m → Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) < TrigFast.cosProposalFast j) :
    Trig.bisectAngle cNum cDen lo hi k = m := by
  induction k generalizing lo hi with
  | zero =>
    have : hi = m := by omega
    subst this; rfl
  | succ k ih =>
    unfold Trig.bisectAngle
    by_cases hstop : hi ≤ lo + 1
    · rw [ite_eq_left hstop]; omega
    · rw [ite_eq_right hstop]
      dsimp only
      have hmid_le : (lo + hi) / 2 ≤ 2 * Trig.angleScale := by omega
      by_cases hm : m ≤ (lo + hi) / 2
      · have hcm : Trig.cosProposal ((lo + hi) / 2) * (cDen : Int) ≤ cNum * (Trig.cosScale : Int) := by
          rw [← cosProposalFast_eq ((lo + hi) / 2), ← fdiv_le_iff hDen]
          exact le_trans (cosProposalFast_antitone hm hmid_le) hle
        rw [ite_eq_left hcm]
        exact ih (by omega) (by omega) hm (by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega)
      · have hlt : (lo + hi) / 2 < m := by omega
        have hcm : ¬ (Trig.cosProposal ((lo + hi) / 2) * (cDen : Int) ≤ cNum * (Trig.cosScale : Int)) := by
          rw [← cosProposalFast_eq ((lo + hi) / 2), ← fdiv_le_iff hDen]
          exact not_le.mpr (hgt _ hlt)
        rw [ite_eq_right hcm]
        exact ih hhiBound hlt hhi (by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega)

private theorem bisectAngle_of_all_le {cNum : Int} {cDen hi k : Nat}
    (hDen : 0 < cDen) (hhiBound : hi ≤ 2 * Trig.angleScale)
    (hhi : 1 ≤ hi) (hsteps : hi ≤ 2 ^ k)
    (h0 : TrigFast.cosProposalFast 0 ≤ Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int)) :
    Trig.bisectAngle cNum cDen 0 hi k = 1 := by
  induction k generalizing hi with
  | zero =>
    have : hi = 1 := by omega
    subst this; rfl
  | succ n ih =>
    unfold Trig.bisectAngle
    by_cases hs : hi ≤ 0 + 1
    · rw [ite_eq_left hs]; omega
    · rw [ite_eq_right hs]
      dsimp only
      have hcm : Trig.cosProposal ((0 + hi) / 2) * (cDen : Int) ≤ cNum * (Trig.cosScale : Int) := by
        rw [← cosProposalFast_eq ((0 + hi) / 2), ← fdiv_le_iff hDen]
        exact le_trans (cosProposalFast_antitone (Nat.zero_le _) (by omega)) h0
      rw [ite_eq_left hcm]
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      exact ih (by omega) (by omega) (by omega)

private theorem bisectAngle_of_all_gt {cNum : Int} {cDen lo hi k : Nat}
    (hDen : 0 < cDen) (hhiBound : hi ≤ 2 * Trig.angleScale)
    (hlo : lo < hi) (hsteps : hi - lo ≤ 2 ^ k)
    (hhi : Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) < TrigFast.cosProposalFast hi) :
    Trig.bisectAngle cNum cDen lo hi k = hi := by
  induction k generalizing lo with
  | zero => rfl
  | succ k ih =>
    unfold Trig.bisectAngle
    by_cases hs : hi ≤ lo + 1
    · rw [ite_eq_left hs]
    · rw [ite_eq_right hs]
      dsimp only
      have hcm : ¬ (Trig.cosProposal ((lo + hi) / 2) * (cDen : Int) ≤ cNum * (Trig.cosScale : Int)) := by
        rw [← cosProposalFast_eq ((lo + hi) / 2), ← fdiv_le_iff hDen]
        exact not_le.mpr (lt_of_lt_of_le hhi (cosProposalFast_antitone (by omega) hhiBound))
      rw [ite_eq_right hcm]
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      exact ih (by omega) (by omega)

private theorem bisectLocalFast_spec {target : Int} {lo hi k : Nat}
    (hlo : lo < hi) (hhiB : hi ≤ 2 * Trig.angleScale) (hsteps : hi - lo ≤ 2 ^ k)
    (htLo : target < TrigFast.cosProposalFast lo)
    (htHi : TrigFast.cosProposalFast hi ≤ target) :
    let m := TrigFast.bisectLocalFast target lo hi k
    lo < m ∧ m ≤ hi ∧ TrigFast.cosProposalFast m ≤ target ∧ target < TrigFast.cosProposalFast (m - 1) := by
  induction k generalizing lo hi with
  | zero =>
    unfold TrigFast.bisectLocalFast
    have heq : hi = lo + 1 := by simp only [Nat.pow_zero] at hsteps; omega
    subst heq
    exact ⟨by omega, le_refl _, htHi, by simpa using htLo⟩
  | succ k ih =>
    unfold TrigFast.bisectLocalFast
    by_cases hs : hi ≤ lo + 1
    · rw [ite_eq_left hs]
      have heq : hi = lo + 1 := by omega
      subst heq
      exact ⟨by omega, le_refl _, htHi, by simpa using htLo⟩
    · rw [ite_eq_right hs]
      dsimp only
      set mid := (lo + hi) / 2
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      by_cases hcm : TrigFast.cosProposalFast mid ≤ target
      · rw [ite_eq_left hcm]
        obtain ⟨hm1, hm2, hm3, hm4⟩ := ih (by omega) (by omega) (by omega) htLo hcm
        exact ⟨hm1, by omega, hm3, hm4⟩
      · rw [ite_eq_right hcm]
        obtain ⟨hm1, hm2, hm3, hm4⟩ := ih (by omega) hhiB (by omega) (lt_of_not_ge hcm) htHi
        exact ⟨by omega, hm2, hm3, hm4⟩

theorem bisectAngleFast_eq (cNum : Int) (cDen hi : Nat) :
    TrigFast.bisectAngleFast cNum cDen hi = Trig.bisectAngle cNum cDen 0 hi 42 := by
  unfold TrigFast.bisectAngleFast
  by_cases hguard : (cDen == 0 || decide (hi ≤ 1) || decide (hi > 2 * Trig.angleScale)) = true
  · rw [ite_eq_left hguard]
  · rw [ite_eq_right hguard]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le, not_lt] at hguard
    have hDen : 0 < cDen := Nat.pos_of_ne_zero hguard.1.1
    have hhi1 : 1 < hi := hguard.1.2
    have hhiB : hi ≤ 2 * Trig.angleScale := hguard.2
    have hsteps : hi ≤ 2 ^ 42 := by
      have : 2 * Trig.angleScale ≤ 2 ^ 42 := by decide
      omega
    set target := Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int)
    by_cases h0 : TrigFast.cosProposalFast 0 ≤ target
    · rw [ite_eq_left h0]
      exact (bisectAngle_of_all_le hDen hhiB (by omega) hsteps h0).symm
    · rw [ite_eq_right h0]
      by_cases hhi : target < TrigFast.cosProposalFast hi
      · rw [ite_eq_left hhi]
        exact (bisectAngle_of_all_gt hDen hhiB (by omega) (by omega) hhi).symm
      · rw [ite_eq_right hhi]
        set g := min (TrigFast.guessAngle target hi) hi
        have hg_le : g ≤ hi := Nat.min_le_right _ _
        have hgt0 : target < TrigFast.cosProposalFast 0 := lt_of_not_ge h0
        have hle_hi : TrigFast.cosProposalFast hi ≤ target := le_of_not_gt hhi
        have bracket : ∀ m : Nat, 0 < m → m ≤ hi →
            TrigFast.cosProposalFast m ≤ target → target < TrigFast.cosProposalFast (m - 1) →
            m = Trig.bisectAngle cNum cDen 0 hi 42 := fun m hm0 hmhi hle hgt =>
          (bisectAngle_of_bracket hDen hhiB hm0 hmhi (by omega) hle fun j hj =>
            lt_of_lt_of_le hgt (cosProposalFast_antitone (by omega) (by omega))).symm
        by_cases hcg : TrigFast.cosProposalFast g ≤ target
        · rw [ite_eq_left hcg]
          have hg0 : 0 < g := by
            by_contra hle0
            have hz : g = 0 := by omega
            rw [hz] at hcg
            exact h0 hcg
          by_cases hc1 : (decide (g > 0) && decide (target < TrigFast.cosProposalFast (g - 1))) = true
          · rw [ite_eq_left hc1]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            exact bracket g hc1.1 hg_le hcg hc1.2
          · rw [ite_eq_right hc1]
            by_cases hc2 : (decide (g > 1) && decide (TrigFast.cosProposalFast (g - 1) ≤ target) &&
                decide (target < TrigFast.cosProposalFast (g - 2))) = true
            · rw [ite_eq_left hc2]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              have hsub : g - 1 - 1 = g - 2 := by omega
              exact bracket (g - 1) (by omega) (by omega) hc2.1.2 (hsub ▸ hc2.2)
            · rw [ite_eq_right hc2]
              set lo := if g > 16384 then g - 16384 else 0
              by_cases hlo : target < TrigFast.cosProposalFast lo
              · rw [ite_eq_left hlo]
                have hloc := bisectLocalFast_spec (k := 15) (by dsimp [lo]; split_ifs <;> omega)
                  (le_trans hg_le hhiB) (by dsimp [lo]; split_ifs <;> omega) hlo hcg
                exact bracket _ (by omega) (by omega) hloc.2.2.1 hloc.2.2.2
              · rw [ite_eq_right hlo]
        · rw [ite_eq_right hcg]
          have hgt_g : target < TrigFast.cosProposalFast g := lt_of_not_ge hcg
          by_cases hc1 : (decide (g + 1 ≤ hi) && decide (TrigFast.cosProposalFast (g + 1) ≤ target)) = true
          · rw [ite_eq_left hc1]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            exact bracket (g + 1) (by omega) hc1.1 hc1.2 (by simpa using hgt_g)
          · rw [ite_eq_right hc1]
            by_cases hc2 : (decide (g + 2 ≤ hi) && decide (TrigFast.cosProposalFast (g + 2) ≤ target)) = true
            · rw [ite_eq_left hc2]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
              have hgt1 : target < TrigFast.cosProposalFast (g + 1) := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at hc1
                exact hc1 (by omega)
              have hsub : g + 2 - 1 = g + 1 := by omega
              exact bracket (g + 2) (by omega) hc2.1 hc2.2 (hsub ▸ hgt1)
            · rw [ite_eq_right hc2]
              set hi' := min hi (g + 16384)
              by_cases hhi' : TrigFast.cosProposalFast hi' ≤ target
              · rw [ite_eq_left hhi']
                have hg_lt : g < hi' := by
                  by_contra hge
                  have heq : hi' = g := by omega
                  rw [heq] at hhi'
                  exact absurd hhi' (not_le_of_gt hgt_g)
                have hloc := bisectLocalFast_spec (k := 15) hg_lt
                  (le_trans (Nat.min_le_left _ _) hhiB) (by dsimp [hi']; omega) hgt_g hhi'
                exact bracket _ (by omega) (le_trans hloc.2.1 (Nat.min_le_left _ _)) hloc.2.2.1 hloc.2.2.2
              · rw [ite_eq_right hhi']

theorem proposeAngleFast_eq (c : Q) :
    TrigFast.proposeAngleFast c = Trig.proposeAngle c := by
  unfold TrigFast.proposeAngleFast Trig.proposeAngle
  rw [bisectAngleFast_eq]

theorem angleRowFast_eq (T : Bounds) (R : Q) :
    TrigFast.angleRowFast T R = Trig.angleRow T R := by
  unfold TrigFast.angleRowFast TrigFast.angleCosFast Trig.angleRow
  dsimp only
  rw [proposeAngleFast_eq]

/-! ### 3. Soundness of 80-bit `taylorCos80` and `cosLoGeFast` / `cosHiLeFast` -/

private theorem intTaylor_den_pos (xNum : Int) {xDen : Nat} (hxDen : 0 < xDen) (n : Nat) :
    0 < (Trig.integerTaylor false xNum xDen n).2.2 := by
  induction n with
  | zero => unfold Trig.integerTaylor; simp only [Bool.false_eq_true, ↓reduceIte]; decide
  | succ n ih =>
    unfold Trig.integerTaylor
    dsimp only
    have hxd : (0 : Int) < (xDen : Int) := Int.natCast_pos.mpr hxDen
    have hfac : (0 : Int) < (Trig.taylorFactor false n : Int) := by
      unfold Trig.taylorFactor; simp only [Bool.false_eq_true, ↓reduceIte]; positivity
    exact mul_pos ih (mul_pos (mul_pos hxd hxd) hfac)

private theorem taylorCos80Aux_sound {xNum : Int} {xDen : Nat} (hxPos : 0 < xNum) (hxDen : 0 < xDen) :
    let scale : Int := (1 : Int) <<< 80
    let xd : Int := (xDen : Int)
    let x2Lo : Int := (xNum * xNum * scale) / (xd * xd)
    ∀ n : Nat,
      let (tLo, tHi, sLo, sHi) := TrigFast.taylorCos80Aux x2Lo (x2Lo + 1) n
      let (term, sum, den) := Trig.integerTaylor false xNum xDen n
      (if n % 2 = 0 then 0 ≤ tLo else tHi ≤ 0) ∧
      (tLo : ℚ) * (den : ℚ) ≤ (term : ℚ) * (scale : ℚ) ∧
      (term : ℚ) * (scale : ℚ) ≤ (tHi : ℚ) * (den : ℚ) ∧
      (sLo : ℚ) * (den : ℚ) ≤ (sum : ℚ) * (scale : ℚ) ∧
      (sum : ℚ) * (scale : ℚ) ≤ (sHi : ℚ) * (den : ℚ) := by
  intro scale xd x2Lo n
  have hS : (0 : Int) < scale := by decide
  have hSq : (0 : ℚ) < (scale : ℚ) := by exact_mod_cast hS
  have hxd : (0 : Int) < xd := Int.natCast_pos.mpr hxDen
  have hxxd : (0 : Int) < xd * xd := mul_pos hxd hxd
  have hxxdQ : (0 : ℚ) < (xd : ℚ) * (xd : ℚ) := by exact_mod_cast hxxd
  have hx2Lo_nn : 0 ≤ x2Lo := Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt hxPos) (le_of_lt hxPos)) (le_of_lt hS)) (le_of_lt hxxd)
  have hx2Lo_le : (x2Lo : ℚ) * ((xd : ℚ) * (xd : ℚ)) ≤ (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) := by
    have h := Int.ediv_mul_le (xNum * xNum * scale) (ne_of_gt hxxd)
    exact_mod_cast h
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (scale : ℚ) ≤ ((x2Lo + 1 : Int) : ℚ) * ((xd : ℚ) * (xd : ℚ)) := by
    have h1 := Int.emod_add_mul_ediv (xNum * xNum * scale) (xd * xd)
    have h2 := Int.emod_lt_of_pos (xNum * xNum * scale) hxxd
    have h3 : xNum * xNum * scale ≤ (x2Lo + 1) * (xd * xd) := by linarith
    exact_mod_cast h3
  induction n with
  | zero =>
    unfold TrigFast.taylorCos80Aux Trig.integerTaylor
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Int.cast_one, mul_one, one_mul]
    dsimp only [scale]
    exact ⟨le_of_lt (by decide : (0 : Int) < (1 : Int) <<< 80), le_refl _, le_refl _, le_refl _, le_refl _⟩
  | succ n ih =>
    obtain ⟨hsign, htLo, htHi, hsLo, hsHi⟩ := ih
    set stA := TrigFast.taylorCos80Aux x2Lo (x2Lo + 1) n
    set stT := Trig.integerTaylor false xNum xDen n
    set tLo := stA.1; set tHi := stA.2.1; set sLo := stA.2.2.1; set sHi := stA.2.2.2
    set term := stT.1; set sum := stT.2.1; set den := stT.2.2
    have hdenPos : 0 < den := intTaylor_den_pos xNum hxDen n
    have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hdenPos
    set fac : Int := ((2 * n + 1 : Nat) : Int) * ((2 * n + 2 : Nat) : Int)
    have hfacPos : 0 < fac := by positivity
    have hfacQ : (0 : ℚ) < (fac : ℚ) := by exact_mod_cast hfacPos
    set D : Int := scale * fac
    have hDpos : 0 < D := mul_pos hS hfacPos
    have hfacEq : (Trig.taylorFactor false n : Int) = fac := by
      unfold Trig.taylorFactor; simp [fac]
    unfold TrigFast.taylorCos80Aux Trig.integerTaylor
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
      have hloAbs_nn : 0 ≤ loAbs := Int.ediv_nonneg (mul_nonneg htLo_nn hx2Lo_nn) (le_of_lt hDpos)
      have hntLo : (-(hiAbs : ℚ)) * ((den : ℚ) * (factor : ℚ)) ≤ (-(term : ℚ) * ((xNum : ℚ) * (xNum : ℚ))) * (scale : ℚ) := by
        have hhi_q : (tHi : ℚ) * ((x2Lo + 1 : Int) : ℚ) ≤ (hiAbs : ℚ) * ((scale : ℚ) * (fac : ℚ)) := by
          simpa [hDcast, hiAbs] using hceilQ (tHi * (x2Lo + 1))
        have hterm_nn : 0 ≤ (term : ℚ) * (scale : ℚ) :=
          le_trans (mul_nonneg (by exact_mod_cast htLo_nn) (le_of_lt hdenQ)) htLo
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
        have hmt_nn : 0 ≤ (-(term : ℚ)) * (scale : ℚ) := by
          have : (0 : ℚ) ≤ -(tHi : ℚ) := by exact_mod_cast (by omega : 0 ≤ -tHi)
          exact le_trans (mul_nonneg this (le_of_lt hdenQ)) (by linarith)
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

private theorem s54N_pos : 0 < TrigFast.S54N := by decide
private theorem s27N_pos : 0 < TrigFast.S27N := by decide

theorem nat_lt_div_add_one_mul (a : Nat) {b : Nat} (hb : 0 < b) :
    a < (a / b + 1) * b := by
  have h := Nat.lt_div_mul_add hb (a := a)
  rw [Nat.add_mul, Nat.one_mul]
  exact h

private theorem natAbs_cast_rat (a : Int) : ((a.natAbs : Nat) : ℚ) = |(a : ℚ)| := by
  rcases Int.natAbs_eq a with h | h
  · have ha : (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 0 ≤ a)
    rw [abs_of_nonneg ha, ← Int.cast_natCast (R := ℚ) a.natAbs, ← h]
  · have ha : (a : ℚ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
    rw [abs_of_nonpos ha, ← Int.cast_natCast (R := ℚ) a.natAbs, show (a.natAbs : Int) = -a by omega, Int.cast_neg]

private theorem integerTaylor_succ (sine : Bool) (xNum : Int) (xDen k : Nat) :
    Trig.integerTaylor sine xNum xDen (k + 1) =
      let st := Trig.integerTaylor sine xNum xDen k
      let xd : Int := (xDen : Int)
      let factor : Int := xd * xd * (Trig.taylorFactor sine k : Int)
      let next := -st.1 * (xNum * xNum)
      (next, st.2.1 * factor + next, st.2.2 * factor) := rfl

theorem nat_div_ceil_ge (a : Nat) {d : Nat} (hd : 0 < d) :
    a ≤ ((a + d - 1) / d) * d := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

theorem nat_div_ceil_lt (a : Nat) {d : Nat} (hd : 0 < d) :
    ((a + d - 1) / d) * d < a + d := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

def itTermQ (sine : Bool) (xNum : Int) (xDen k : Nat) : ℚ :=
  ((Trig.integerTaylor sine xNum xDen k).1 : ℚ) / ((Trig.integerTaylor sine xNum xDen k).2.2 : ℚ)

def itSumQ (sine : Bool) (xNum : Int) (xDen k : Nat) : ℚ :=
  ((Trig.integerTaylor sine xNum xDen k).2.1 : ℚ) / ((Trig.integerTaylor sine xNum xDen k).2.2 : ℚ)

theorem itTermQ_succ (sine : Bool) (xNum : Int) {xDen : Nat} (hx : 0 < xDen) (k : Nat) :
    itTermQ sine xNum xDen (k + 1) =
      -itTermQ sine xNum xDen k * ((xNum : ℚ) / (xDen : ℚ)) ^ 2 / (Trig.taylorFactor sine k : ℚ) := by
  unfold itTermQ
  rw [integerTaylor_succ]
  dsimp only
  have hd : ((Trig.integerTaylor sine xNum xDen k).2.2 : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (integerTaylor_den_pos sine xNum xDen hx k)
  have hxd : (xDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hf : (Trig.taylorFactor sine k : ℚ) ≠ 0 := by
    unfold Trig.taylorFactor; cases sine <;> positivity
  push_cast; field_simp

theorem itSumQ_succ (sine : Bool) (xNum : Int) {xDen : Nat} (hx : 0 < xDen) (k : Nat) :
    itSumQ sine xNum xDen (k + 1) = itSumQ sine xNum xDen k + itTermQ sine xNum xDen (k + 1) := by
  unfold itSumQ itTermQ
  rw [integerTaylor_succ]
  dsimp only
  have hd : ((Trig.integerTaylor sine xNum xDen k).2.2 : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (integerTaylor_den_pos sine xNum xDen hx k)
  have hxd : (xDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hx
  have hf : (Trig.taylorFactor sine k : ℚ) ≠ 0 := by
    unfold Trig.taylorFactor; cases sine <;> positivity
  push_cast; field_simp

private theorem itTermQ_sign (sine : Bool) {xNum : Int} {xDen : Nat} (hx0 : 0 ≤ xNum) (hx : 0 < xDen) (k : Nat) :
    if k % 2 = 0 then 0 ≤ itTermQ sine xNum xDen k else itTermQ sine xNum xDen k ≤ 0 := by
  induction k with
  | zero =>
    unfold itTermQ Trig.integerTaylor
    cases sine <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_mod]
    · norm_num
    · have hxd : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hx
      exact div_nonneg (by exact_mod_cast hx0) (le_of_lt hxd)
  | succ k ih =>
    rw [itTermQ_succ sine xNum hx k]
    have hfac : (0 : ℚ) ≤ (Trig.taylorFactor sine k : ℚ) := by positivity
    have hsq : (0 : ℚ) ≤ ((xNum : ℚ) / (xDen : ℚ)) ^ 2 := sq_nonneg _
    by_cases hp : k % 2 = 0
    · have hp' : ¬ (k + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp'] at ih ⊢
      rw [neg_mul, neg_div]
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg ih hsq) hfac)
    · have hp' : (k + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp'] at ih ⊢
      exact div_nonneg (mul_nonneg (neg_nonneg.mpr ih) hsq) hfac

private theorem taylorFactor_ge_12 (sine : Bool) {k : Nat} (hk : 1 ≤ k) :
    12 ≤ Trig.taylorFactor sine k := by
  unfold Trig.taylorFactor; cases sine <;> simp <;> nlinarith

private theorem itTermQ_abs_shrink (sine : Bool) {xNum : Int} {xDen k : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx3 : xNum ≤ 3 * (xDen : Int)) (hk : 1 ≤ k) :
    |itTermQ sine xNum xDen (k + 1)| ≤ |itTermQ sine xNum xDen k| := by
  rw [itTermQ_succ sine xNum hx k]
  have hxd : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hx
  have hxq0 : (0 : ℚ) ≤ (xNum : ℚ) / (xDen : ℚ) := div_nonneg (by exact_mod_cast hx0) (le_of_lt hxd)
  have hxq3 : (xNum : ℚ) / (xDen : ℚ) ≤ 3 := by
    rw [div_le_iff₀ hxd]; exact_mod_cast hx3
  have hsq : ((xNum : ℚ) / (xDen : ℚ)) ^ 2 ≤ 9 := by nlinarith
  have hfac12 : (12 : ℚ) ≤ (Trig.taylorFactor sine k : ℚ) := by exact_mod_cast taylorFactor_ge_12 sine hk
  have hfac : (0 : ℚ) < (Trig.taylorFactor sine k : ℚ) := by linarith
  have hdiv : ((xNum : ℚ) / (xDen : ℚ)) ^ 2 / (Trig.taylorFactor sine k : ℚ) ≤ 1 := by
    rw [div_le_one hfac]; linarith
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ((xNum : ℚ) / (xDen : ℚ))), abs_of_pos hfac]
  calc |itTermQ sine xNum xDen k| * ((xNum : ℚ) / (xDen : ℚ)) ^ 2 / (Trig.taylorFactor sine k : ℚ)
      = |itTermQ sine xNum xDen k| * (((xNum : ℚ) / (xDen : ℚ)) ^ 2 / (Trig.taylorFactor sine k : ℚ)) := by ring
    _ ≤ |itTermQ sine xNum xDen k| * 1 := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
    _ = |itTermQ sine xNum xDen k| := mul_one _

private theorem itPair_even_nonneg (sine : Bool) {xNum : Int} {xDen k : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx3 : xNum ≤ 3 * (xDen : Int)) (hk : 1 ≤ k) (hp : k % 2 = 0) :
    0 ≤ itTermQ sine xNum xDen k + itTermQ sine xNum xDen (k + 1) := by
  have hs1 := itTermQ_sign sine hx0 hx k
  have hs2 := itTermQ_sign sine hx0 hx (k + 1)
  have hp2 : ¬ (k + 1) % 2 = 0 := by omega
  simp only [hp, ↓reduceIte, hp2] at hs1 hs2
  have hsh := itTermQ_abs_shrink sine hx hx0 hx3 hk
  rw [abs_of_nonneg hs1, abs_of_nonpos hs2] at hsh
  linarith

private theorem itPair_odd_nonpos (sine : Bool) {xNum : Int} {xDen k : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx3 : xNum ≤ 3 * (xDen : Int)) (hk : 1 ≤ k) (hp : k % 2 = 1) :
    itTermQ sine xNum xDen k + itTermQ sine xNum xDen (k + 1) ≤ 0 := by
  have hs1 := itTermQ_sign sine hx0 hx k
  have hs2 := itTermQ_sign sine hx0 hx (k + 1)
  have hp1 : ¬ k % 2 = 0 := by omega
  have hp2 : (k + 1) % 2 = 0 := by omega
  simp only [hp1, ↓reduceIte, hp2] at hs1 hs2
  have hsh := itTermQ_abs_shrink sine hx hx0 hx3 hk
  rw [abs_of_nonpos hs1, abs_of_nonneg hs2] at hsh
  linarith

private theorem itSumQ_odd_mono (sine : Bool) {xNum : Int} {xDen m : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx3 : xNum ≤ 3 * (xDen : Int)) (hm : 1 ≤ m) (hp : m % 2 = 1) :
    ∀ j : Nat, itSumQ sine xNum xDen m ≤ itSumQ sine xNum xDen (m + 2 * j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : m + 2 * (j + 1) = (m + 2 * j + 1) + 1 := by omega
    rw [heq, itSumQ_succ sine xNum hx, itSumQ_succ sine xNum hx]
    have hpair := itPair_even_nonneg sine hx hx0 hx3 (by omega : 1 ≤ m + 2 * j + 1) (by omega)
    linarith

private theorem itSumQ_even_antimono (sine : Bool) {xNum : Int} {xDen m : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx3 : xNum ≤ 3 * (xDen : Int)) (hm : 2 ≤ m) (hp : m % 2 = 0) :
    ∀ j : Nat, itSumQ sine xNum xDen (m + 2 * j) ≤ itSumQ sine xNum xDen m := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : m + 2 * (j + 1) = (m + 2 * j + 1) + 1 := by omega
    rw [heq, itSumQ_succ sine xNum hx, itSumQ_succ sine xNum hx]
    have hpair := itPair_odd_nonpos sine hx hx0 hx3 (by omega : 1 ≤ m + 2 * j + 1) (by omega)
    linarith

theorem itSumQ_between (sine : Bool) {xNum : Int} {xDen m j : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx3 : xNum ≤ 3 * (xDen : Int)) (hm : 2 ≤ m) (hp : m % 2 = 0) :
    itSumQ sine xNum xDen (m + 1) ≤ itSumQ sine xNum xDen (m + 2 * j) ∧
      itSumQ sine xNum xDen (m + 2 * j) ≤ itSumQ sine xNum xDen m := by
  refine ⟨?_, itSumQ_even_antimono sine hx hx0 hx3 hm hp j⟩
  cases j with
  | zero =>
    rw [show m + 2 * 0 = m by omega, itSumQ_succ sine xNum hx m]
    have hs := itTermQ_sign sine hx0 hx (m + 1)
    have hpo : ¬ (m + 1) % 2 = 0 := by omega
    simp only [hpo, ↓reduceIte] at hs
    linarith
  | succ j =>
    have heq1 : m + 2 * (j + 1) = (m + 1 + 2 * j) + 1 := by omega
    rw [heq1, itSumQ_succ sine xNum hx (m + 1 + 2 * j)]
    have hmo := itSumQ_odd_mono sine hx hx0 hx3 (by omega : 1 ≤ m + 1) (by omega) j
    have hs := itTermQ_sign sine hx0 hx (m + 1 + 2 * j + 1)
    have hpe : (m + 1 + 2 * j + 1) % 2 = 0 := by omega
    simp only [hpe, ↓reduceIte] at hs
    linarith

private theorem itSumQ_cos_ge_3 {xNum : Int} {xDen : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx3 : xNum ≤ 3 * (xDen : Int)) :
    ∀ k : Nat, (3 ≤ k → -(3 / 2 : ℚ) - 1 / 40 ≤ itSumQ false xNum xDen k) := by
  intro k hk
  have hxd : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hx
  have hxq0 : (0 : ℚ) ≤ (xNum : ℚ) / (xDen : ℚ) := div_nonneg (by exact_mod_cast hx0) (le_of_lt hxd)
  have hxq3 : (xNum : ℚ) / (xDen : ℚ) ≤ 3 := by rw [div_le_iff₀ hxd]; exact_mod_cast hx3
  set t : ℚ := ((xNum : ℚ) / (xDen : ℚ)) ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht9 : t ≤ 9 := by dsimp [t]; nlinarith
  have hs0 : itSumQ false xNum xDen 0 = 1 ∧ itTermQ false xNum xDen 0 = 1 := by
    unfold itSumQ itTermQ Trig.integerTaylor; simp
  have hs1 : itSumQ false xNum xDen 1 = 1 - t / 2 ∧ itTermQ false xNum xDen 1 = -t / 2 := by
    rw [itSumQ_succ false xNum hx 0, itTermQ_succ false xNum hx 0, hs0.1, hs0.2]
    have hf0 : (Trig.taylorFactor false 0 : ℚ) = 2 := by unfold Trig.taylorFactor; simp
    rw [hf0]; constructor <;> ring
  have hs2 : itSumQ false xNum xDen 2 = 1 - t / 2 + t ^ 2 / 24 ∧ itTermQ false xNum xDen 2 = t ^ 2 / 24 := by
    rw [itSumQ_succ false xNum hx 1, itTermQ_succ false xNum hx 1, hs1.1, hs1.2]
    have hf1 : (Trig.taylorFactor false 1 : ℚ) = 12 := by unfold Trig.taylorFactor; simp
    rw [hf1]; constructor <;> ring
  have hs3 : itSumQ false xNum xDen 3 = 1 - t / 2 + t ^ 2 / 24 - t ^ 3 / 720 := by
    rw [itSumQ_succ false xNum hx 2, itTermQ_succ false xNum hx 2, hs2.1, hs2.2]
    have hf2 : (Trig.taylorFactor false 2 : ℚ) = 30 := by unfold Trig.taylorFactor; simp
    rw [hf2]; ring
  have h3_lb : -(3 / 2 : ℚ) - 1 / 40 ≤ itSumQ false xNum xDen 3 := by
    rw [hs3]
    have ht2 : 0 ≤ (t - 6) ^ 2 := sq_nonneg _
    have ht3 : t ^ 3 ≤ 729 := by
      have hsq : t ^ 2 ≤ 81 := by nlinarith
      nlinarith
    linarith
  have hk_odd : ∀ j : Nat, k = 3 + 2 * j → -(3 / 2 : ℚ) - 1 / 40 ≤ itSumQ false xNum xDen k := by
    rintro j rfl
    have hmo := itSumQ_odd_mono false hx hx0 hx3 (by omega : 1 ≤ 3) (by decide) j
    linarith
  by_cases hpar : k % 2 = 1
  · exact hk_odd ((k - 3) / 2) (by omega)
  · obtain ⟨j, hj⟩ : ∃ j, k = 3 + 2 * j + 1 := ⟨(k - 4) / 2, by omega⟩
    rw [hj, itSumQ_succ false xNum hx (3 + 2 * j)]
    have hmo := itSumQ_odd_mono false hx hx0 hx3 (by omega : 1 ≤ 3) (by decide) j
    have hsig := itTermQ_sign false hx0 hx (3 + 2 * j + 1)
    have hpe : (3 + 2 * j + 1) % 2 = 0 := by omega
    simp only [hpe, ↓reduceIte] at hsig
    linarith

private theorem mulShift54DivLo_eq (a b fac : Nat) (_hfac : 0 < fac) :
    TrigFast.mulShift54DivLo a b fac = (a * b) / (TrigFast.S54N * fac) := by
  unfold TrigFast.mulShift54DivLo
  dsimp only
  set S27 := TrigFast.S27N
  have hS27 : 0 < S27 := s27N_pos
  have hS54 : TrigFast.S54N = S27 * S27 := by decide
  have ha : S27 * (a / S27) + a % S27 = a := Nat.div_add_mod a S27
  have hb : S27 * (b / S27) + b % S27 = b := Nat.div_add_mod b S27
  have hmodA : a % S27 < S27 := Nat.mod_lt a hS27
  have hmodB : b % S27 < S27 := Nat.mod_lt b hS27
  have hmidDiv : ((a / S27) * (b % S27) + (a % S27) * (b / S27) + ((a % S27) * (b % S27)) / S27) / S27 =
      (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) / (S27 * S27) := by
    rw [← Nat.div_div_eq_div_mul]
    congr 1
    have hc : (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) / S27 =
        ((a / S27) * (b % S27) + (a % S27) * (b / S27)) + ((a % S27) * (b % S27)) / S27 := by
      rw [Nat.add_comm _ ((a % S27) * (b % S27)), Nat.add_mul_div_right _ _ hS27, Nat.add_comm]
    exact hc.symm
  have htop : (a / S27) * (b / S27) +
      ((a / S27) * (b % S27) + (a % S27) * (b / S27) + ((a % S27) * (b % S27)) / S27) / S27 =
      (a * b) / (S27 * S27) := by
    rw [hmidDiv]
    have hab : a * b = (S27 * S27) * ((a / S27) * (b / S27)) +
        (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) := by
      calc a * b = (S27 * (a / S27) + a % S27) * (S27 * (b / S27) + b % S27) := by rw [ha, hb]
        _ = (S27 * S27) * ((a / S27) * (b / S27)) +
            (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) := by ring
    rw [hab, Nat.mul_add_div (mul_pos hS27 hS27)]
  rw [hS54, ← Nat.div_div_eq_div_mul, htop]

private theorem mulShift54DivLo_le (a b fac : Nat) (hfac : 0 < fac) :
    TrigFast.mulShift54DivLo a b fac * (TrigFast.S54N * fac) ≤ a * b := by
  rw [mulShift54DivLo_eq a b fac hfac]
  exact Nat.div_mul_le_self (a * b) (TrigFast.S54N * fac)

private theorem mulShift54DivLo_ge (a b : Nat) :
    a * b < (TrigFast.mulShift54DivLo a b 1 + 1) * TrigFast.S54N := by
  rw [mulShift54DivLo_eq a b 1 (by decide), Nat.mul_one]
  exact nat_lt_div_add_one_mul (a * b) s54N_pos

private theorem mulShift54DivHi_ge (a b fac : Nat) (hfac : 0 < fac) :
    a * b ≤ TrigFast.mulShift54DivHi a b fac * (TrigFast.S54N * fac) := by
  unfold TrigFast.mulShift54DivHi
  dsimp only
  set S27 := TrigFast.S27N
  have hS27 : 0 < S27 := s27N_pos
  have hS54 : TrigFast.S54N = S27 * S27 := by decide
  have ha : S27 * (a / S27) + a % S27 = a := Nat.div_add_mod a S27
  have hb : S27 * (b / S27) + b % S27 = b := Nat.div_add_mod b S27
  set mid := (a / S27) * (b % S27) + (a % S27) * (b / S27) + ((a % S27) * (b % S27) + S27 - 1) / S27
  set Qv := (a / S27) * (b / S27) + (mid + S27 - 1) / S27
  have h1 : (a % S27) * (b % S27) ≤ (((a % S27) * (b % S27) + S27 - 1) / S27) * S27 :=
    nat_div_ceil_ge _ hS27
  have h2 : ((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27) ≤ mid * S27 := by
    dsimp [mid]; nlinarith
  have h3 : mid ≤ ((mid + S27 - 1) / S27) * S27 := nat_div_ceil_ge mid hS27
  have h4 : a * b ≤ Qv * (S27 * S27) := by
    have hab : a * b = (S27 * S27) * ((a / S27) * (b / S27)) +
        (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) := by
      calc a * b = (S27 * (a / S27) + a % S27) * (S27 * (b / S27) + b % S27) := by rw [ha, hb]
        _ = (S27 * S27) * ((a / S27) * (b / S27)) +
            (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) := by ring
    dsimp [Qv]; nlinarith
  have h5 : Qv ≤ ((Qv + fac - 1) / fac) * fac := nat_div_ceil_ge Qv hfac
  rw [hS54]
  calc a * b ≤ Qv * (S27 * S27) := h4
    _ ≤ (((Qv + fac - 1) / fac) * fac) * (S27 * S27) := Nat.mul_le_mul_right _ h5
    _ = ((Qv + fac - 1) / fac) * (S27 * S27 * fac) := by ring

private theorem mulShift54DivHi_lt (a b fac : Nat) (hfac : 0 < fac) :
    TrigFast.mulShift54DivHi a b fac * (TrigFast.S54N * fac) < a * b + (2 + fac) * TrigFast.S54N := by
  unfold TrigFast.mulShift54DivHi
  dsimp only
  set S27 := TrigFast.S27N
  have hS27 : 0 < S27 := s27N_pos
  have hS54 : TrigFast.S54N = S27 * S27 := by decide
  have ha : S27 * (a / S27) + a % S27 = a := Nat.div_add_mod a S27
  have hb : S27 * (b / S27) + b % S27 = b := Nat.div_add_mod b S27
  set mid := (a / S27) * (b % S27) + (a % S27) * (b / S27) + ((a % S27) * (b % S27) + S27 - 1) / S27
  set Qv := (a / S27) * (b / S27) + (mid + S27 - 1) / S27
  have h1 : (((a % S27) * (b % S27) + S27 - 1) / S27) * S27 < (a % S27) * (b % S27) + S27 :=
    nat_div_ceil_lt _ hS27
  have h2 : mid * S27 < ((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27) + S27 := by
    dsimp [mid]; nlinarith
  have h3 : ((mid + S27 - 1) / S27) * S27 < mid + S27 := nat_div_ceil_lt mid hS27
  have h4 : Qv * (S27 * S27) < a * b + 2 * (S27 * S27) := by
    have hab : a * b = (S27 * S27) * ((a / S27) * (b / S27)) +
        (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) := by
      calc a * b = (S27 * (a / S27) + a % S27) * (S27 * (b / S27) + b % S27) := by rw [ha, hb]
        _ = (S27 * S27) * ((a / S27) * (b / S27)) +
            (((a / S27) * (b % S27) + (a % S27) * (b / S27)) * S27 + (a % S27) * (b % S27)) := by ring
    have h3m : ((mid + S27 - 1) / S27) * (S27 * S27) < (mid + S27) * S27 := by
      calc ((mid + S27 - 1) / S27) * (S27 * S27) = (((mid + S27 - 1) / S27) * S27) * S27 := by ring
        _ < (mid + S27) * S27 := Nat.mul_lt_mul_of_pos_right h3 hS27
    dsimp [Qv]; nlinarith
  have h5 : ((Qv + fac - 1) / fac) * fac < Qv + fac := nat_div_ceil_lt Qv hfac
  rw [hS54]
  calc ((Qv + fac - 1) / fac) * (S27 * S27 * fac)
      = (((Qv + fac - 1) / fac) * fac) * (S27 * S27) := by ring
    _ < (Qv + fac) * (S27 * S27) := Nat.mul_lt_mul_of_pos_right h5 (mul_pos hS27 hS27)
    _ = Qv * (S27 * S27) + fac * (S27 * S27) := by ring
    _ < a * b + (2 + fac) * (S27 * S27) := by linarith [show (2 + fac) * (S27 * S27) = 2 * (S27 * S27) + fac * (S27 * S27) by ring]

private theorem mulShift54DivHi_le (a b fac : Nat) (hfac : 0 < fac) :
    TrigFast.mulShift54DivHi a b fac * (TrigFast.S54N * fac) ≤ a * b + 3 * (TrigFast.S54N * fac) := by
  have hlt := mulShift54DivHi_lt a b fac hfac
  have : 2 + fac ≤ 3 * fac := by omega
  nlinarith

private theorem taylorCos54Aux_step
    {xNum xDen x2Lo x2Hi mLo mHi sOffLo sOffHi n : Nat}
    {term sum den : Int}
    (hxDen : 0 < xDen) (hn : n + 1 ≤ 14)
    (hx2Lo_le : (x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) ≤ (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ))
    (hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)))
    (hx2Hi_le : x2Hi ≤ 9 * TrigFast.S54N + 10)
    (hx2Gap : x2Hi - x2Lo ≤ 10)
    (hx2Lo_le_Hi : x2Lo ≤ x2Hi)
    (hdenPos : 0 < den)
    (hsumNext_ge : 2 ≤ n → -(3 / 2 : ℚ) - 1 / 40 ≤
      ((sum * ((xDen : Int) * (xDen : Int) * (((2 * n + 1) * (2 * n + 2) : Nat) : Int)) +
          -term * ((xNum : Int) * (xNum : Int)) : Int) : ℚ) /
        ((den : ℚ) * ((xDen * xDen * ((2 * n + 1) * (2 * n + 2)) : Nat) : ℚ)))
    (hmZero : n = 0 → mLo = TrigFast.S54N ∧ mHi = TrigFast.S54N ∧ sOffLo = 5 * TrigFast.S54N)
    (htermSign : if n % 2 = 0 then 0 ≤ term else term ≤ 0)
    (hmle : mLo ≤ mHi) (hm5 : mHi ≤ 5 * TrigFast.S54N) (hmgap : mHi - mLo ≤ 24 * (n + 1))
    (hsle : sOffLo ≤ sOffHi) (hsgap : sOffHi - sOffLo ≤ 24 * (n + 1) * (n + 1))
    (htLo : (mLo : ℚ) * (den : ℚ) ≤ |(term : ℚ)| * (TrigFast.S54N : ℚ))
    (htHi : |(term : ℚ)| * (TrigFast.S54N : ℚ) ≤ (mHi : ℚ) * (den : ℚ))
    (hsLo : (sOffLo : ℚ) * (den : ℚ) ≤ ((sum : ℚ) + 4 * (den : ℚ)) * (TrigFast.S54N : ℚ))
    (hsHi : ((sum : ℚ) + 4 * (den : ℚ)) * (TrigFast.S54N : ℚ) ≤ (sOffHi : ℚ) * (den : ℚ)) :
    let fac : Nat := (2 * n + 1) * (2 * n + 2)
    let nmLo := TrigFast.mulShift54DivLo mLo x2Lo fac
    let nmHi := TrigFast.mulShift54DivHi mHi x2Hi fac
    let sNextLo := if n % 2 = 0 then sOffLo - nmHi else sOffLo + nmLo
    let sNextHi := if n % 2 = 0 then sOffHi - nmLo else sOffHi + nmHi
    let nextTerm : Int := -term * ((xNum : Int) * (xNum : Int))
    let nextFactor : Int := (xDen : Int) * (xDen : Int) * (fac : Int)
    let nextSum : Int := sum * nextFactor + nextTerm
    let nextDen : Int := den * nextFactor
    nmLo ≤ nmHi ∧ nmHi ≤ 5 * TrigFast.S54N ∧
    nmHi - nmLo ≤ 24 * (n + 2) ∧ sNextLo ≤ sNextHi ∧ sNextHi - sNextLo ≤ 24 * (n + 2) * (n + 2) ∧
    (nmLo : ℚ) * (nextDen : ℚ) ≤ |(nextTerm : ℚ)| * (TrigFast.S54N : ℚ) ∧
    |(nextTerm : ℚ)| * (TrigFast.S54N : ℚ) ≤ (nmHi : ℚ) * (nextDen : ℚ) ∧
    (sNextLo : ℚ) * (nextDen : ℚ) ≤ ((nextSum : ℚ) + 4 * (nextDen : ℚ)) * (TrigFast.S54N : ℚ) ∧
    ((nextSum : ℚ) + 4 * (nextDen : ℚ)) * (TrigFast.S54N : ℚ) ≤ (sNextHi : ℚ) * (nextDen : ℚ) := by
  intro fac nmLo nmHi sNextLo sNextHi nextTerm nextFactor nextSum nextDen
  have hS54pos : 0 < TrigFast.S54N := s54N_pos
  have hS54q : (0 : ℚ) < (TrigFast.S54N : ℚ) := by exact_mod_cast hS54pos
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hdenPos
  have hfacPos : 0 < fac := by positivity
  have hfac2 : 2 ≤ fac := Nat.mul_le_mul (by omega : 1 ≤ 2 * n + 1) (by omega : 2 ≤ 2 * n + 2)
  have hnm_le : nmLo ≤ nmHi := by
    have h1 := mulShift54DivLo_le mLo x2Lo fac hfacPos
    have h2 := mulShift54DivHi_ge mHi x2Hi fac hfacPos
    have hm : mLo * x2Lo ≤ mHi * x2Hi := Nat.mul_le_mul hmle hx2Lo_le_Hi
    exact Nat.le_of_mul_le_mul_right (by linarith) (mul_pos hS54pos hfacPos)
  have hnm5 : nmHi ≤ 5 * TrigFast.S54N := by
    have h1 := mulShift54DivHi_lt mHi x2Hi fac hfacPos
    by_cases hn0 : n = 0
    · obtain ⟨_, hmHiEq, _⟩ := hmZero hn0
      have hfEq : fac = 2 := by dsimp [fac]; rw [hn0]
      have h1' : nmHi * (TrigFast.S54N * 2) < TrigFast.S54N * x2Hi + 4 * TrigFast.S54N := by
        dsimp [nmHi]; rw [hmHiEq, hfEq] at h1 ⊢; exact h1
      have hmBound0 : TrigFast.S54N * x2Hi ≤ TrigFast.S54N * (9 * TrigFast.S54N + 10) :=
        Nat.mul_le_mul_left _ hx2Hi_le
      have h14_lt : 14 < TrigFast.S54N := by decide
      have hltS : 14 * TrigFast.S54N < TrigFast.S54N * TrigFast.S54N :=
        Nat.mul_lt_mul_of_pos_right h14_lt hS54pos
      have hlt3 : nmHi * (TrigFast.S54N * 2) < (5 * TrigFast.S54N) * (TrigFast.S54N * 2) := by
        have hlin : TrigFast.S54N * (9 * TrigFast.S54N + 10) + 4 * TrigFast.S54N =
            9 * (TrigFast.S54N * TrigFast.S54N) + 14 * TrigFast.S54N := by ring
        have hrhs : (5 * TrigFast.S54N) * (TrigFast.S54N * 2) = 10 * (TrigFast.S54N * TrigFast.S54N) := by ring
        omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt3)
    · have hn1 : 1 ≤ n := by omega
      have hfac12 : 12 ≤ fac := Nat.mul_le_mul (by omega : 3 ≤ 2 * n + 1) (by omega : 4 ≤ 2 * n + 2)
      have hmBound : mHi * x2Hi ≤ 5 * TrigFast.S54N * (9 * TrigFast.S54N + 10) :=
        Nat.mul_le_mul hm5 hx2Hi_le
      have hstep1 : nmHi * (TrigFast.S54N * fac) <
          45 * (TrigFast.S54N * TrigFast.S54N) + 50 * TrigFast.S54N + (2 + fac) * TrigFast.S54N := by
        calc nmHi * (TrigFast.S54N * fac) < mHi * x2Hi + (2 + fac) * TrigFast.S54N := h1
          _ ≤ 5 * TrigFast.S54N * (9 * TrigFast.S54N + 10) + (2 + fac) * TrigFast.S54N := by omega
          _ = 45 * (TrigFast.S54N * TrigFast.S54N) + 50 * TrigFast.S54N + (2 + fac) * TrigFast.S54N := by ring
      have h52_le : 52 * TrigFast.S54N < TrigFast.S54N * TrigFast.S54N :=
        Nat.mul_lt_mul_of_pos_right (by decide : 52 < TrigFast.S54N) hS54pos
      have hfac_lt_ss : (2 + fac) * TrigFast.S54N ≤ 5 * (TrigFast.S54N * TrigFast.S54N) := by
        have hfac900 : fac ≤ 900 := by
          have hn13 : n ≤ 13 := by omega
          calc fac = (2 * n + 1) * (2 * n + 2) := rfl
            _ ≤ 27 * 28 := Nat.mul_le_mul (by omega) (by omega)
            _ ≤ 900 := by decide
        have hlt : 2 + fac < TrigFast.S54N := by
          have : 902 < TrigFast.S54N := by decide
          omega
        exact le_trans (le_of_lt (Nat.mul_lt_mul_of_pos_right hlt hS54pos)) (Nat.le_mul_of_pos_left _ (by decide))
      have hfac_ss : 12 * (TrigFast.S54N * TrigFast.S54N) ≤ fac * (TrigFast.S54N * TrigFast.S54N) :=
        Nat.mul_le_mul_right _ hfac12
      have hlt3 : nmHi * (TrigFast.S54N * fac) < (5 * TrigFast.S54N) * (TrigFast.S54N * fac) := by
        have : (5 * TrigFast.S54N) * (TrigFast.S54N * fac) = 5 * (fac * (TrigFast.S54N * TrigFast.S54N)) := by ring
        omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt3)
  have hnmGap : nmHi - nmLo ≤ 24 * (n + 2) := by
    have hhi := mulShift54DivHi_lt mHi x2Hi fac hfacPos
    have hlo_gt : mLo * x2Lo < (nmLo + 1) * (TrigFast.S54N * fac) := by
      dsimp [nmLo]; rw [mulShift54DivLo_eq mLo x2Lo fac hfacPos]
      exact nat_lt_div_add_one_mul (mLo * x2Lo) (mul_pos hS54pos hfacPos)
    have hprodDiff : mHi * x2Hi = mLo * x2Lo + (mHi - mLo) * x2Hi + mLo * (x2Hi - x2Lo) := by
      have h1 : mHi = mLo + (mHi - mLo) := by omega
      have h2 : x2Hi = x2Lo + (x2Hi - x2Lo) := by omega
      calc mHi * x2Hi = (mLo + (mHi - mLo)) * x2Hi := by rw [← h1]
        _ = mLo * x2Hi + (mHi - mLo) * x2Hi := by ring
        _ = mLo * (x2Lo + (x2Hi - x2Lo)) + (mHi - mLo) * x2Hi := by rw [← h2]
        _ = mLo * x2Lo + (mHi - mLo) * x2Hi + mLo * (x2Hi - x2Lo) := by ring
    have hmLo5 : mLo ≤ 5 * TrigFast.S54N := le_trans hmle hm5
    have hdiff_lt : nmHi * (TrigFast.S54N * fac) <
        (nmLo + 1) * (TrigFast.S54N * fac) + (mHi - mLo) * x2Hi + mLo * (x2Hi - x2Lo) + (2 + fac) * TrigFast.S54N := by
      have hhi' : nmHi * (TrigFast.S54N * fac) < mHi * x2Hi + (2 + fac) * TrigFast.S54N := hhi
      rw [hprodDiff] at hhi'
      omega
    by_cases hn0 : n = 0
    · obtain ⟨hmLoEq, hmHiEq, _⟩ := hmZero hn0
      have hfEq : fac = 2 := by dsimp [fac]; rw [hn0]
      have hdiff0 : nmHi * (TrigFast.S54N * 2) <
          (nmLo + 1) * (TrigFast.S54N * 2) + TrigFast.S54N * 10 + 4 * TrigFast.S54N := by
        rw [hmLoEq, hmHiEq, hfEq] at hdiff_lt
        rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hdiff_lt
        have hm1 : TrigFast.S54N * (x2Hi - x2Lo) ≤ TrigFast.S54N * 10 := Nat.mul_le_mul_left _ hx2Gap
        omega
      have hlt2 : nmHi * (TrigFast.S54N * 2) < (nmLo + 14) * (TrigFast.S54N * 2) := by
        have : (nmLo + 14) * (TrigFast.S54N * 2) = (nmLo + 1) * (TrigFast.S54N * 2) + 26 * TrigFast.S54N := by ring
        omega
      have : nmHi < nmLo + 14 := Nat.lt_of_mul_lt_mul_right hlt2
      omega
    · have hn1 : 1 ≤ n := by omega
      have hfac12 : 12 ≤ fac := Nat.mul_le_mul (by omega : 3 ≤ 2 * n + 1) (by omega : 4 ≤ 2 * n + 2)
      have h1 : (mHi - mLo) * x2Hi ≤ (mHi - mLo) * (9 * TrigFast.S54N + 10) := Nat.mul_le_mul_left _ hx2Hi_le
      have h2 : mLo * (x2Hi - x2Lo) ≤ (5 * TrigFast.S54N) * 10 := Nat.mul_le_mul hmLo5 hx2Gap
      have hdiffQ : (nmHi : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) <
          ((nmLo : ℚ) + 1) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) +
          ((mHi - mLo : Nat) : ℚ) * (9 * (TrigFast.S54N : ℚ) + 10) +
          (5 * (TrigFast.S54N : ℚ)) * 10 + (2 + (fac : ℚ)) * (TrigFast.S54N : ℚ) := by
        exact_mod_cast (by omega :
          nmHi * (TrigFast.S54N * fac) <
          (nmLo + 1) * (TrigFast.S54N * fac) + (mHi - mLo) * (9 * TrigFast.S54N + 10) +
          (5 * TrigFast.S54N) * 10 + (2 + fac) * TrigFast.S54N)
      have hS54_big : (1000 : ℚ) ≤ (TrigFast.S54N : ℚ) := by norm_num [TrigFast.S54N]
      have hmgQ : ((mHi - mLo : Nat) : ℚ) ≤ 24 * ((n : ℚ) + 1) := by exact_mod_cast hmgap
      have hfac12Q : (12 : ℚ) ≤ (fac : ℚ) := by exact_mod_cast hfac12
      have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
      have h10_bnd : ((mHi - mLo : Nat) : ℚ) * (9 * (TrigFast.S54N : ℚ) + 10) ≤
          24 * ((n : ℚ) + 1) * (10 * (TrigFast.S54N : ℚ)) := by
        apply mul_le_mul hmgQ (by linarith only [hS54_big]) (by positivity) (by positivity)
      have hm_12 : 24 * ((n : ℚ) + 1) * (10 * (TrigFast.S54N : ℚ)) + 50 * (TrigFast.S54N : ℚ) ≤
          21 * ((n : ℚ) + 2) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) := by
        have hcoeff : 240 * (n : ℚ) + 290 ≤ 21 * ((n : ℚ) + 2) * (fac : ℚ) := by
          have hlin : 240 * (n : ℚ) + 290 ≤ 21 * ((n : ℚ) + 2) * 12 := by linarith only [hnQ]
          have hfac_m := mul_le_mul_of_nonneg_left hfac12Q (by positivity : (0 : ℚ) ≤ 21 * ((n : ℚ) + 2))
          linarith only [hlin, hfac_m]
        have hcm := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hS54q)
        have hlhs_eq : 24 * ((n : ℚ) + 1) * (10 * (TrigFast.S54N : ℚ)) + 50 * (TrigFast.S54N : ℚ) =
            (240 * (n : ℚ) + 290) * (TrigFast.S54N : ℚ) := by ring
        have hrhs_eq : 21 * ((n : ℚ) + 2) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) =
            21 * ((n : ℚ) + 2) * (fac : ℚ) * (TrigFast.S54N : ℚ) := by ring
        rw [hlhs_eq, hrhs_eq]; exact hcm
      have hfacS : (2 + (fac : ℚ)) * (TrigFast.S54N : ℚ) ≤ 2 * ((n : ℚ) + 2) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) := by
        have h1 : (2 : ℚ) + (fac : ℚ) ≤ 2 * (fac : ℚ) := by linarith only [hfac12Q]
        have h2 : 2 * (fac : ℚ) ≤ 2 * ((n : ℚ) + 2) * (fac : ℚ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hnQ]) (by positivity : (0 : ℚ) ≤ (fac : ℚ))
        have hcm := mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hS54q)
        have heq : 2 * ((n : ℚ) + 2) * (fac : ℚ) * (TrigFast.S54N : ℚ) =
            2 * ((n : ℚ) + 2) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) := by ring
        rw [← heq]; exact hcm
      have h23_le : (TrigFast.S54N : ℚ) * (fac : ℚ) ≤ ((n : ℚ) + 2) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by linarith only [hnQ] : (1 : ℚ) ≤ (n : ℚ) + 2)
            (by positivity : (0 : ℚ) ≤ (TrigFast.S54N : ℚ) * (fac : ℚ))
      have h3 : (nmHi : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) <
          ((nmLo : ℚ) + 24 * ((n : ℚ) + 2)) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) := by
        linarith only [hdiffQ, h10_bnd, hm_12, hfacS, h23_le]
      have hltNat : nmHi < nmLo + 24 * (n + 2) := by
        have hdq : (0 : ℚ) < (TrigFast.S54N : ℚ) * (fac : ℚ) := by positivity
        have hltq := lt_of_mul_lt_mul_right h3 (le_of_lt hdq)
        have : (nmHi : ℚ) < ((nmLo + 24 * (n + 2) : Nat) : ℚ) := by push_cast; linarith only [hltq]
        exact_mod_cast this
      omega
  have hfactorPos : 0 < xDen * xDen * fac := mul_pos (mul_pos hxDen hxDen) hfacPos
  have hfactorQ : (0 : ℚ) < ((xDen * xDen * fac : Nat) : ℚ) := by exact_mod_cast hfactorPos
  have hnextFactorQ : (nextFactor : ℚ) = ((xDen * xDen * fac : Nat) : ℚ) := by
    dsimp [nextFactor]; push_cast; rfl
  have hnmLo_q : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) ≤
      |(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S54N : ℚ) := by
    have h1 : (nmLo : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) ≤ (mLo : ℚ) * (x2Lo : ℚ) := by
      exact_mod_cast mulShift54DivLo_le mLo x2Lo fac hfacPos
    have hm2 : (nmLo : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
        ((mLo : ℚ) * (x2Lo : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hm3 : ((mLo : ℚ) * (den : ℚ)) * ((x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
        (|(term : ℚ)| * (TrigFast.S54N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ)) :=
      mul_le_mul htLo hx2Lo_le (by positivity) (by positivity)
    have hm4 : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S54N : ℚ) ≤
        (|(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S54N : ℚ)) * (TrigFast.S54N : ℚ) := by
      calc (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S54N : ℚ)
          = (nmLo : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) := by
              push_cast; ring
        _ ≤ ((mLo : ℚ) * (x2Lo : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) := hm2
        _ = ((mLo : ℚ) * (den : ℚ)) * ((x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) := by ring
        _ ≤ (|(term : ℚ)| * (TrigFast.S54N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ)) := hm3
        _ = (|(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S54N : ℚ)) * (TrigFast.S54N : ℚ) := by ring
    exact le_of_mul_le_mul_right hm4 hS54q
  have hnmHi_q : |(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S54N : ℚ) ≤
      (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) := by
    have h1 : (mHi : ℚ) * (x2Hi : ℚ) ≤ (nmHi : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ)) := by
      exact_mod_cast mulShift54DivHi_ge mHi x2Hi fac hfacPos
    have hm2 : ((mHi : ℚ) * (x2Hi : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
        ((nmHi : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hm3 : (|(term : ℚ)| * (TrigFast.S54N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ)) ≤
        ((mHi : ℚ) * (den : ℚ)) * ((x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
      mul_le_mul htHi hx2Hi_ge (by positivity) (by positivity)
    have hm4 : (|(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S54N : ℚ)) * (TrigFast.S54N : ℚ) ≤
        (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S54N : ℚ) := by
      calc (|(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S54N : ℚ)) * (TrigFast.S54N : ℚ)
          = (|(term : ℚ)| * (TrigFast.S54N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ)) := by ring
        _ ≤ ((mHi : ℚ) * (den : ℚ)) * ((x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) := hm3
        _ = ((mHi : ℚ) * (x2Hi : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) := by ring
        _ ≤ ((nmHi : ℚ) * ((TrigFast.S54N : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) := hm2
        _ = (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S54N : ℚ) := by
              push_cast; ring
    exact le_of_mul_le_mul_right hm4 hS54q
  have hnextAbs : |(nextTerm : ℚ)| = |(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) := by
    dsimp [nextTerm]; push_cast
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (a := (xNum : ℚ)) (by positivity)]
  have hdenSucc : (nextDen : ℚ) = (den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ) := by
    dsimp [nextDen, nextFactor]; push_cast; ring
  have hntLo' : (nmLo : ℚ) * (nextDen : ℚ) ≤ |(nextTerm : ℚ)| * (TrigFast.S54N : ℚ) := by
    rw [hdenSucc, hnextAbs]; exact hnmLo_q
  have hntHi' : |(nextTerm : ℚ)| * (TrigFast.S54N : ℚ) ≤ (nmHi : ℚ) * (nextDen : ℚ) := by
    rw [hdenSucc, hnextAbs]; exact hnmHi_q
  have hfxQ : ((xDen * xDen * fac : Nat) : ℚ) = (xDen : ℚ) * (xDen : ℚ) * (fac : ℚ) := by
    push_cast; rfl
  have hnsQ : (nextSum : ℚ) = (sum : ℚ) * ((xDen * xDen * fac : Nat) : ℚ) - (term : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) := by
    dsimp [nextSum, nextTerm, nextFactor]; push_cast; ring
  by_cases hpar : n % 2 = 0
  · dsimp [sNextLo, sNextHi]
    simp only [hpar, ↓reduceIte] at htermSign ⊢
    have hterm_nn : |(term : ℚ)| = (term : ℚ) := abs_of_nonneg (by exact_mod_cast htermSign)
    have hsNext_lb : (nmHi : ℚ) ≤ (sOffLo : ℚ) := by
      by_cases hn0 : n = 0
      · obtain ⟨_, _, hsOffEq⟩ := hmZero hn0
        rw [hsOffEq]
        exact_mod_cast hnm5
      · have hn2 : 2 ≤ n := by omega
        have hge3 := hsumNext_ge hn2
        have hge3' : (-(3 / 2 : ℚ) - 1 / 40 + 4) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) ≤
            (nextSum : ℚ) + 4 * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) := by
          have h1 := (le_div_iff₀ (mul_pos hdenQ hfactorQ)).mp hge3
          have hns_cast : (((sum * ((xDen : Int) * (xDen : Int) * (fac : Int)) +
              -term * ((xNum : Int) * (xNum : Int)) : Int)) : ℚ) = (nextSum : ℚ) := rfl
          rw [hns_cast] at h1
          linarith only [h1]
        have hs3 : (-(3 / 2 : ℚ) - 1 / 40 + 4) * (TrigFast.S54N : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) ≤
            ((nextSum : ℚ) + 4 * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ))) * (TrigFast.S54N : ℚ) := by
          have h1 := mul_le_mul_of_nonneg_right hge3' (le_of_lt hS54q)
          linarith only [h1]
        have hsHiM := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
        have hsum_rel : ((nextSum : ℚ) + 4 * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ))) * (TrigFast.S54N : ℚ) ≤
            ((sOffHi : ℚ) - (nmLo : ℚ)) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) := by
          rw [hnsQ]
          rw [hterm_nn] at hnmLo_q
          linarith only [hsHiM, hnmLo_q]
        have hs_diff : (-(3 / 2 : ℚ) - 1 / 40 + 4) * (TrigFast.S54N : ℚ) ≤ (sOffHi : ℚ) - (nmLo : ℚ) :=
          le_of_mul_le_mul_right (le_trans hs3 hsum_rel) (mul_pos hdenQ hfactorQ)
        have hgap1 : (sOffHi : ℚ) - (sOffLo : ℚ) ≤ 24 * ((n : ℚ) + 1) * ((n : ℚ) + 1) := by exact_mod_cast hsgap
        have hgap2 : (nmHi : ℚ) - (nmLo : ℚ) ≤ 24 * ((n : ℚ) + 2) := by exact_mod_cast hnmGap
        have hn14Q : (n : ℚ) ≤ 13 := by exact_mod_cast (by omega : n ≤ 13)
        have hgap1' : (sOffHi : ℚ) - (sOffLo : ℚ) ≤ 24 * 14 * 14 := by nlinarith only [hgap1, hn14Q]
        have hgap2' : (nmHi : ℚ) - (nmLo : ℚ) ≤ 24 * 15 := by linarith only [hgap2, hn14Q]
        have hS54_big : (100000 : ℚ) ≤ (TrigFast.S54N : ℚ) := by norm_num [TrigFast.S54N]
        linarith only [hs_diff, hgap1', hgap2', hS54_big]
    have hsNext_le : sOffLo - nmHi ≤ sOffHi - nmLo := by omega
    have hsNext_gap : (sOffHi - nmLo) - (sOffLo - nmHi) ≤ 24 * (n + 2) * (n + 2) := by
      have : (sOffHi - nmLo) - (sOffLo - nmHi) ≤ (sOffHi - sOffLo) + (nmHi - nmLo) := by omega
      nlinarith only [this, hsgap, hnmGap]
    refine ⟨hnm_le, hnm5, hnmGap, hsNext_le, hsNext_gap, hntLo', hntHi', ?_, ?_⟩
    · have hnmHi_le : nmHi ≤ sOffLo := by exact_mod_cast hsNext_lb
      rw [Nat.cast_sub hnmHi_le, hdenSucc, hnsQ]
      have hsLoM := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
      rw [hterm_nn] at hnmHi_q
      linarith only [hsLoM, hnmHi_q]
    · have hnmLo_le : nmLo ≤ sOffHi := le_trans hnm_le (le_trans (by exact_mod_cast hsNext_lb) hsle)
      rw [Nat.cast_sub hnmLo_le, hdenSucc, hnsQ]
      have hsHiM := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
      rw [hterm_nn] at hnmLo_q
      linarith only [hsHiM, hnmLo_q]
  · dsimp [sNextLo, sNextHi]
    simp only [hpar, ↓reduceIte] at htermSign ⊢
    have hterm_np : |(term : ℚ)| = -(term : ℚ) := abs_of_nonpos (by exact_mod_cast htermSign)
    have hsNext_le : sOffLo + nmLo ≤ sOffHi + nmHi := by omega
    have hsNext_gap : (sOffHi + nmHi) - (sOffLo + nmLo) ≤ 24 * (n + 2) * (n + 2) := by
      have hsub : (sOffHi + nmHi) - (sOffLo + nmLo) = (sOffHi - sOffLo) + (nmHi - nmLo) := by omega
      nlinarith only [hsub, hsgap, hnmGap]
    refine ⟨hnm_le, hnm5, hnmGap, hsNext_le, hsNext_gap, hntLo', hntHi', ?_, ?_⟩
    · rw [Nat.cast_add, hdenSucc, hnsQ]
      have hsLoM := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
      rw [hterm_np] at hnmLo_q
      linarith only [hsLoM, hnmLo_q]
    · rw [Nat.cast_add, hdenSucc, hnsQ]
      have hsHiM := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
      rw [hterm_np] at hnmHi_q
      linarith only [hsHiM, hnmHi_q]

private theorem taylorCos54Aux_sound {xNum xDen : Nat} (hxPos : 0 < xNum) (hxDen : 0 < xDen) (hx3 : xNum ≤ 3 * xDen) :
    let x1Lo : Nat := (xNum * TrigFast.S54N) / xDen
    let x1Hi : Nat := x1Lo + 1
    let x2Lo : Nat := TrigFast.mulShift54DivLo x1Lo x1Lo 1
    let x2Hi : Nat := TrigFast.mulShift54DivHi x1Hi x1Hi 1
    ∀ n : Nat, n ≤ 14 →
      let (mLo, mHi, sOffLo, sOffHi) := TrigFast.taylorCos54Aux x2Lo x2Hi n
      let (term, sum, den) := Trig.integerTaylor false (xNum : Int) xDen n
      mLo ≤ mHi ∧ mHi ≤ 5 * TrigFast.S54N ∧
      mHi - mLo ≤ 24 * (n + 1) ∧ sOffLo ≤ sOffHi ∧ sOffHi - sOffLo ≤ 24 * (n + 1) * (n + 1) ∧
      (mLo : ℚ) * (den : ℚ) ≤ |(term : ℚ)| * (TrigFast.S54N : ℚ) ∧
      |(term : ℚ)| * (TrigFast.S54N : ℚ) ≤ (mHi : ℚ) * (den : ℚ) ∧
      (sOffLo : ℚ) * (den : ℚ) ≤ ((sum : ℚ) + 4 * (den : ℚ)) * (TrigFast.S54N : ℚ) ∧
      ((sum : ℚ) + 4 * (den : ℚ)) * (TrigFast.S54N : ℚ) ≤ (sOffHi : ℚ) * (den : ℚ) := by
  intro x1Lo x1Hi x2Lo x2Hi n hn
  have hS54pos : 0 < TrigFast.S54N := s54N_pos
  have hS54q : (0 : ℚ) < (TrigFast.S54N : ℚ) := by exact_mod_cast hS54pos
  have hxd : 0 < (xDen : Int) := Int.natCast_pos.mpr hxDen
  have hxdQ : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hxDen
  have hx1Lo_le3 : x1Lo ≤ 3 * TrigFast.S54N := by
    dsimp [x1Lo]; exact (Nat.div_le_iff_le_mul_add_pred hxDen).mpr (by nlinarith)
  have hx1Lo_le : (x1Lo : ℚ) * (xDen : ℚ) ≤ (xNum : ℚ) * (TrigFast.S54N : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (xNum * TrigFast.S54N) xDen
  have hx1Hi_ge : (xNum : ℚ) * (TrigFast.S54N : ℚ) ≤ (x1Hi : ℚ) * (xDen : ℚ) := by
    have hlt : xNum * TrigFast.S54N < x1Hi * xDen := nat_lt_div_add_one_mul (xNum * TrigFast.S54N) hxDen
    exact_mod_cast le_of_lt hlt
  have hx2Lo_le : (x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) ≤ (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ) := by
    have h1 : (x2Lo : ℚ) * (TrigFast.S54N : ℚ) ≤ (x1Lo : ℚ) * (x1Lo : ℚ) := by
      have := mulShift54DivLo_le x1Lo x1Lo 1 (by decide)
      rw [Nat.mul_one] at this; exact_mod_cast this
    have h2 : (x1Lo : ℚ) * (x1Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) ≤
        ((xNum : ℚ) * (TrigFast.S54N : ℚ)) * ((xNum : ℚ) * (TrigFast.S54N : ℚ)) := by
      have hm := mul_le_mul hx1Lo_le hx1Lo_le (by positivity) (by positivity)
      linarith
    have h3 : (x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) * (TrigFast.S54N : ℚ) ≤
        ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ)) * (TrigFast.S54N : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
      linarith
    exact le_of_mul_le_mul_right h3 hS54q
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
    have h1 : (x1Hi : ℚ) * (x1Hi : ℚ) ≤ (x2Hi : ℚ) * (TrigFast.S54N : ℚ) := by
      have := mulShift54DivHi_ge x1Hi x1Hi 1 (by decide)
      rw [Nat.mul_one] at this; exact_mod_cast this
    have h2 : ((xNum : ℚ) * (TrigFast.S54N : ℚ)) * ((xNum : ℚ) * (TrigFast.S54N : ℚ)) ≤
        (x1Hi : ℚ) * (x1Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
      have hm := mul_le_mul hx1Hi_ge hx1Hi_ge (by positivity) (by positivity)
      linarith
    have h3 : ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ)) * (TrigFast.S54N : ℚ) ≤
        ((x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) * (TrigFast.S54N : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
      linarith
    exact le_of_mul_le_mul_right h3 hS54q
  have hx2Hi_le : x2Hi ≤ 9 * TrigFast.S54N + 10 := by
    have h1 := mulShift54DivHi_lt x1Hi x1Hi 1 (by decide)
    rw [Nat.mul_one, show 2 + 1 = 3 by decide] at h1
    have h2 : x1Hi * x1Hi ≤ (3 * TrigFast.S54N + 1) * (3 * TrigFast.S54N + 1) := by
      have : x1Hi ≤ 3 * TrigFast.S54N + 1 := Nat.add_le_add_right hx1Lo_le3 1
      exact Nat.mul_le_mul this this
    have h3 : x2Hi * TrigFast.S54N < (9 * TrigFast.S54N + 10) * TrigFast.S54N + 1 := by
      have heq1 : (3 * TrigFast.S54N + 1) * (3 * TrigFast.S54N + 1) + 3 * TrigFast.S54N =
          9 * TrigFast.S54N * TrigFast.S54N + 9 * TrigFast.S54N + 1 := by ring
      have heq2 : (9 * TrigFast.S54N + 10) * TrigFast.S54N + 1 =
          9 * TrigFast.S54N * TrigFast.S54N + 10 * TrigFast.S54N + 1 := by ring
      linarith only [h1, h2, heq1, heq2, hS54pos]
    have h4 : x2Hi * TrigFast.S54N ≤ (9 * TrigFast.S54N + 10) * TrigFast.S54N := by omega
    exact Nat.le_of_mul_le_mul_right h4 hS54pos
  have hx2Gap : x2Hi - x2Lo ≤ 10 := by
    have hlo := mulShift54DivLo_ge x1Lo x1Lo
    have hhi := mulShift54DivHi_lt x1Hi x1Hi 1 (by decide)
    rw [Nat.mul_one, show 2 + 1 = 3 by decide] at hhi
    have hsq : x1Hi * x1Hi ≤ x1Lo * x1Lo + 6 * TrigFast.S54N + 1 := by
      have heq : x1Hi * x1Hi = x1Lo * x1Lo + 2 * x1Lo + 1 := by dsimp [x1Hi]; ring
      omega
    have hprod : x2Hi * TrigFast.S54N < (x2Lo + 11) * TrigFast.S54N := by
      have heq : (x2Lo + 11) * TrigFast.S54N = (x2Lo + 1) * TrigFast.S54N + 10 * TrigFast.S54N := by ring
      linarith only [hlo, hhi, hsq, heq, hS54pos]
    have hxle : x2Hi < x2Lo + 11 := Nat.lt_of_mul_lt_mul_right hprod
    omega
  have hx2Lo_le_Hi : x2Lo ≤ x2Hi := by
    have h1 := mulShift54DivLo_le x1Lo x1Lo 1 (by decide)
    have h2 := mulShift54DivHi_ge x1Hi x1Hi 1 (by decide)
    rw [Nat.mul_one] at h1 h2
    have hxle : x1Lo * x1Lo ≤ x1Hi * x1Hi := by
      have : x1Lo ≤ x1Hi := by dsimp [x1Hi]; omega
      exact Nat.mul_le_mul this this
    exact Nat.le_of_mul_le_mul_right (le_trans h1 (le_trans hxle h2)) hS54pos
  induction n with
  | zero =>
    unfold TrigFast.taylorCos54Aux Trig.integerTaylor
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.sub_self, Nat.zero_le,
      Int.cast_one, one_mul, mul_one, abs_one]
    refine ⟨le_refl _, by decide, by decide, le_refl _, by decide, le_refl _, le_refl _, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  | succ n ih =>
    obtain ⟨hmle, hm5, hmgap, hsle, hsgap, htLo, htHi, hsLo, hsHi⟩ := ih (by omega)
    have hdenPos := integerTaylor_den_pos false (xNum : Int) xDen hxDen n
    have hfacEq : Trig.taylorFactor false n = (2 * n + 1) * (2 * n + 2) := by
      unfold Trig.taylorFactor; simp
    have hsgn := itTermQ_sign false (Int.natCast_nonneg xNum) hxDen n
    have hdenQ : (0 : ℚ) < ((Trig.integerTaylor false (xNum : Int) xDen n).2.2 : ℚ) := by
      exact_mod_cast hdenPos
    have htermSign : if n % 2 = 0 then 0 ≤ (Trig.integerTaylor false (xNum : Int) xDen n).1
        else (Trig.integerTaylor false (xNum : Int) xDen n).1 ≤ 0 := by
      by_cases hp : n % 2 = 0
      · simp only [hp, ↓reduceIte] at hsgn ⊢
        unfold itTermQ at hsgn
        exact_mod_cast (div_nonneg_iff.mp hsgn).elim (fun h => h.1) (fun h => by linarith [hdenQ, h.2])
      · simp only [hp, ↓reduceIte] at hsgn ⊢
        unfold itTermQ at hsgn
        exact_mod_cast (div_nonpos_iff.mp hsgn).elim (fun h => by linarith [hdenQ, h.2]) (fun h => h.1)
    have hsumNext_ge : 2 ≤ n → -(3 / 2 : ℚ) - 1 / 40 ≤
        (((Trig.integerTaylor false (xNum : Int) xDen n).2.1 *
            ((xDen : Int) * (xDen : Int) * (((2 * n + 1) * (2 * n + 2) : Nat) : Int)) +
            -(Trig.integerTaylor false (xNum : Int) xDen n).1 * ((xNum : Int) * (xNum : Int)) : Int) : ℚ) /
          (((Trig.integerTaylor false (xNum : Int) xDen n).2.2 : ℚ) *
            ((xDen * xDen * ((2 * n + 1) * (2 * n + 2)) : Nat) : ℚ)) := by
      intro hn2
      have hge3 := itSumQ_cos_ge_3 hxDen (Int.natCast_nonneg xNum) (by exact_mod_cast hx3) (n + 1) (by omega)
      have heq : itSumQ false (xNum : Int) xDen (n + 1) =
          (((Trig.integerTaylor false (xNum : Int) xDen n).2.1 *
              ((xDen : Int) * (xDen : Int) * (((2 * n + 1) * (2 * n + 2) : Nat) : Int)) +
              -(Trig.integerTaylor false (xNum : Int) xDen n).1 * ((xNum : Int) * (xNum : Int)) : Int) : ℚ) /
            (((Trig.integerTaylor false (xNum : Int) xDen n).2.2 : ℚ) *
              ((xDen * xDen * ((2 * n + 1) * (2 * n + 2)) : Nat) : ℚ)) := by
        unfold itSumQ; rw [integerTaylor_succ]; dsimp only; rw [hfacEq]; push_cast; rfl
      rw [← heq]; exact hge3
    have hmZero : n = 0 → (TrigFast.taylorCos54Aux x2Lo x2Hi n).1 = TrigFast.S54N ∧
        (TrigFast.taylorCos54Aux x2Lo x2Hi n).2.1 = TrigFast.S54N ∧
        (TrigFast.taylorCos54Aux x2Lo x2Hi n).2.2.1 = 5 * TrigFast.S54N := by
      rintro rfl; exact ⟨rfl, rfl, rfl⟩
    have hstep := taylorCos54Aux_step hxDen hn hx2Lo_le hx2Hi_ge hx2Hi_le hx2Gap hx2Lo_le_Hi
      hdenPos hsumNext_ge hmZero htermSign hmle hm5 hmgap hsle hsgap htLo htHi hsLo hsHi
    have haEq : TrigFast.taylorCos54Aux x2Lo x2Hi (n + 1) =
        let st := TrigFast.taylorCos54Aux x2Lo x2Hi n
        let fac := (2 * n + 1) * (2 * n + 2)
        let nmLo := TrigFast.mulShift54DivLo st.1 x2Lo fac
        let nmHi := TrigFast.mulShift54DivHi st.2.1 x2Hi fac
        (nmLo, nmHi, if n % 2 = 0 then st.2.2.1 - nmHi else st.2.2.1 + nmLo,
          if n % 2 = 0 then st.2.2.2 - nmLo else st.2.2.2 + nmHi) := by
      conv_lhs => unfold TrigFast.taylorCos54Aux
      by_cases hp : n % 2 = 0 <;> simp [hp]
    have htEq : Trig.integerTaylor false (xNum : Int) xDen (n + 1) =
        let st := Trig.integerTaylor false (xNum : Int) xDen n
        let fac := (2 * n + 1) * (2 * n + 2)
        let nextFactor := (xDen : Int) * (xDen : Int) * (fac : Int)
        let nextTerm := -st.1 * ((xNum : Int) * (xNum : Int))
        (nextTerm, st.2.1 * nextFactor + nextTerm, st.2.2 * nextFactor) := by
      rw [integerTaylor_succ]; dsimp only; rw [hfacEq]
    rw [haEq, htEq]
    exact hstep

private theorem cos54Off_spec {xNum xDen : Nat} (hxPos : 0 < xNum) (hxDen : 0 < xDen) (hx3 : xNum ≤ 3 * xDen) :
    let (sOffLo, sOffHi) := TrigFast.cos54Off xNum xDen
    let (_, sum24, den24) := Trig.integerTaylor false (xNum : Int) xDen 24
    (sOffLo : ℚ) * (den24 : ℚ) ≤ ((sum24 : ℚ) + 4 * (den24 : ℚ)) * (TrigFast.S54N : ℚ) ∧
    ((sum24 : ℚ) + 4 * (den24 : ℚ)) * (TrigFast.S54N : ℚ) ≤ (sOffHi : ℚ) * (den24 : ℚ) := by
  have hS54pos : 0 < TrigFast.S54N := s54N_pos
  have hS54q : (0 : ℚ) < (TrigFast.S54N : ℚ) := by exact_mod_cast hS54pos
  have hxdQ : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hxDen
  set x1Lo : Nat := (xNum * TrigFast.S54N) / xDen
  set x1Hi : Nat := x1Lo + 1
  set x2Lo : Nat := TrigFast.mulShift54DivLo x1Lo x1Lo 1
  set x2Hi : Nat := TrigFast.mulShift54DivHi x1Hi x1Hi 1
  have h14 := taylorCos54Aux_sound hxPos hxDen hx3 14 (by decide)
  dsimp only at h14
  obtain ⟨hmle, hm5, hmgap, hsle, hsgap, htLo, htHi, hsLo, hsHi⟩ := h14
  set stA := TrigFast.taylorCos54Aux x2Lo x2Hi 14
  set stT := Trig.integerTaylor false (xNum : Int) xDen 14
  have hden14pos : 0 < stT.2.2 := integerTaylor_den_pos false (xNum : Int) xDen hxDen 14
  have hden14Q : (0 : ℚ) < (stT.2.2 : ℚ) := by exact_mod_cast hden14pos
  have hden24pos : 0 < (Trig.integerTaylor false (xNum : Int) xDen 24).2.2 :=
    integerTaylor_den_pos false (xNum : Int) xDen hxDen 24
  have hden24Q : (0 : ℚ) < ((Trig.integerTaylor false (xNum : Int) xDen 24).2.2 : ℚ) := by
    exact_mod_cast hden24pos
  have hq14 : itSumQ false (xNum : Int) xDen 14 * (stT.2.2 : ℚ) = (stT.2.1 : ℚ) := by
    unfold itSumQ; exact div_mul_cancel₀ _ (ne_of_gt hden14Q)
  have h14_div_lo : (stA.2.2.1 : ℚ) / (TrigFast.S54N : ℚ) ≤ itSumQ false (xNum : Int) xDen 14 + 4 := by
    rw [div_le_iff₀ hS54q]
    have hmul : (stA.2.2.1 : ℚ) * (stT.2.2 : ℚ) ≤
        (itSumQ false (xNum : Int) xDen 14 + 4) * (TrigFast.S54N : ℚ) * (stT.2.2 : ℚ) := by
      have : (itSumQ false (xNum : Int) xDen 14 + 4) * (TrigFast.S54N : ℚ) * (stT.2.2 : ℚ) =
          (itSumQ false (xNum : Int) xDen 14 * (stT.2.2 : ℚ) + 4 * (stT.2.2 : ℚ)) * (TrigFast.S54N : ℚ) := by ring
      rw [this, hq14]; exact hsLo
    exact le_of_mul_le_mul_right hmul hden14Q
  have h14_div_hi : itSumQ false (xNum : Int) xDen 14 + 4 ≤ (stA.2.2.2 : ℚ) / (TrigFast.S54N : ℚ) := by
    rw [le_div_iff₀ hS54q]
    have hmul : (itSumQ false (xNum : Int) xDen 14 + 4) * (TrigFast.S54N : ℚ) * (stT.2.2 : ℚ) ≤
        (stA.2.2.2 : ℚ) * (stT.2.2 : ℚ) := by
      have : (itSumQ false (xNum : Int) xDen 14 + 4) * (TrigFast.S54N : ℚ) * (stT.2.2 : ℚ) =
          (itSumQ false (xNum : Int) xDen 14 * (stT.2.2 : ℚ) + 4 * (stT.2.2 : ℚ)) * (TrigFast.S54N : ℚ) := by ring
      rw [this, hq14]; exact hsHi
    exact le_of_mul_le_mul_right hmul hden14Q
  have hx1Hi_ge : (xNum : ℚ) * (TrigFast.S54N : ℚ) ≤ (x1Hi : ℚ) * (xDen : ℚ) := by
    exact_mod_cast le_of_lt (nat_lt_div_add_one_mul (xNum * TrigFast.S54N) hxDen)
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
    have h1 : (x1Hi : ℚ) * (x1Hi : ℚ) ≤ (x2Hi : ℚ) * (TrigFast.S54N : ℚ) := by
      have := mulShift54DivHi_ge x1Hi x1Hi 1 (by decide)
      rw [Nat.mul_one] at this; exact_mod_cast this
    have h2 : ((xNum : ℚ) * (TrigFast.S54N : ℚ)) * ((xNum : ℚ) * (TrigFast.S54N : ℚ)) ≤
        (x1Hi : ℚ) * (x1Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
      have hm := mul_le_mul hx1Hi_ge hx1Hi_ge (by positivity) (by positivity)
      linarith
    have h3 : ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S54N : ℚ)) * (TrigFast.S54N : ℚ) ≤
        (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) * (TrigFast.S54N : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
      linarith
    exact le_of_mul_le_mul_right h3 hS54q
  set nmHi15 := TrigFast.mulShift54DivHi stA.2.1 x2Hi 870
  have h15_ge : -itTermQ false (xNum : Int) xDen 15 ≤ (nmHi15 : ℚ) / (TrigFast.S54N : ℚ) := by
    rw [itTermQ_succ false (xNum : Int) hxDen 14]
    have hfac14 : (Trig.taylorFactor false 14 : ℚ) = 870 := by unfold Trig.taylorFactor; simp
    rw [hfac14, neg_mul, neg_div, neg_neg]
    have hsgn14 := itTermQ_sign false (Int.natCast_nonneg xNum) hxDen 14
    simp only [show 14 % 2 = 0 by decide, ↓reduceIte] at hsgn14
    have ht14_nn : 0 ≤ stT.1 := by
      unfold itTermQ at hsgn14
      exact_mod_cast (div_nonneg_iff.mp hsgn14).elim (fun h => h.1) (fun h => by linarith [hden14Q, h.2])
    have ht14_abs : |(stT.1 : ℚ)| = (stT.1 : ℚ) := abs_of_nonneg (by exact_mod_cast ht14_nn)
    have htHi' : (stT.1 : ℚ) * (TrigFast.S54N : ℚ) ≤ (stA.2.1 : ℚ) * (stT.2.2 : ℚ) := by
      simpa [ht14_abs] using htHi
    have ht14_le : itTermQ false (xNum : Int) xDen 14 ≤ (stA.2.1 : ℚ) / (TrigFast.S54N : ℚ) := by
      unfold itTermQ
      rw [div_le_div_iff₀ hden14Q hS54q]; exact htHi'
    have hxq2_le : ((xNum : ℚ) / (xDen : ℚ)) ^ 2 ≤ (x2Hi : ℚ) / (TrigFast.S54N : ℚ) := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hxdQ 2) hS54q]
      have : ((xNum : ℚ) ^ 2) * (TrigFast.S54N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) ^ 2) := by
        simpa [sq] using hx2Hi_ge
      exact this
    have hmul_hi : (stA.2.1 : ℚ) * (x2Hi : ℚ) ≤ (nmHi15 : ℚ) * ((TrigFast.S54N : ℚ) * 870) := by
      exact_mod_cast mulShift54DivHi_ge stA.2.1 x2Hi 870 (by decide)
    have hm1 : itTermQ false (xNum : Int) xDen 14 * ((xNum : ℚ) / (xDen : ℚ)) ^ 2 ≤
        ((stA.2.1 : ℚ) / (TrigFast.S54N : ℚ)) * ((x2Hi : ℚ) / (TrigFast.S54N : ℚ)) :=
      mul_le_mul ht14_le hxq2_le (sq_nonneg _) (by positivity)
    have hm2 : ((stA.2.1 : ℚ) * (x2Hi : ℚ)) / ((TrigFast.S54N : ℚ) * (TrigFast.S54N : ℚ) * 870) ≤
        (nmHi15 : ℚ) / (TrigFast.S54N : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) hS54q]
      have hmul_hi' := mul_le_mul_of_nonneg_right hmul_hi (le_of_lt hS54q)
      linarith
    have heq : ((stA.2.1 : ℚ) / (TrigFast.S54N : ℚ)) * ((x2Hi : ℚ) / (TrigFast.S54N : ℚ)) / 870 =
        ((stA.2.1 : ℚ) * (x2Hi : ℚ)) / ((TrigFast.S54N : ℚ) * (TrigFast.S54N : ℚ) * 870) := by ring
    exact le_trans (div_le_div_of_nonneg_right hm1 (by norm_num : (0 : ℚ) ≤ 870)) (heq ▸ hm2)
  have h15_le_14 : nmHi15 ≤ stA.2.2.1 := by
    have hnm_up : nmHi15 < TrigFast.S54N := by
      have hx1 : x1Hi ≤ 3 * TrigFast.S54N + 1 := Nat.add_le_add_right
        (by dsimp [x1Lo]; exact (Nat.div_le_iff_le_mul_add_pred hxDen).mpr (by nlinarith)) 1
      have hx2lt : x2Hi ≤ 10 * TrigFast.S54N := by
        have hlt := mulShift54DivHi_lt x1Hi x1Hi 1 (by decide)
        rw [Nat.mul_one, show 2 + 1 = 3 by decide] at hlt
        have hsq : x1Hi * x1Hi ≤ (3 * TrigFast.S54N + 1) * (3 * TrigFast.S54N + 1) := Nat.mul_le_mul hx1 hx1
        have h4 : 10 < TrigFast.S54N := by decide
        have h10s : 10 * TrigFast.S54N < TrigFast.S54N * TrigFast.S54N :=
          Nat.mul_lt_mul_of_pos_right h4 hS54pos
        have hmul : x2Hi * TrigFast.S54N < (10 * TrigFast.S54N) * TrigFast.S54N := by
          have h1e : (3 * TrigFast.S54N + 1) * (3 * TrigFast.S54N + 1) + 3 * TrigFast.S54N =
              9 * (TrigFast.S54N * TrigFast.S54N) + 9 * TrigFast.S54N + 1 := by ring
          have h2e : (10 * TrigFast.S54N) * TrigFast.S54N = 10 * (TrigFast.S54N * TrigFast.S54N) := by ring
          linarith only [hlt, hsq, h10s, h1e, h2e]
        exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)
      have h3 := mulShift54DivHi_lt stA.2.1 x2Hi 870 (by decide)
      have hprod : stA.2.1 * x2Hi ≤ (5 * TrigFast.S54N) * (10 * TrigFast.S54N) :=
        Nat.mul_le_mul hm5 hx2lt
      have h872 : 872 < TrigFast.S54N := by decide
      have h872s : 872 * TrigFast.S54N < TrigFast.S54N * TrigFast.S54N :=
        Nat.mul_lt_mul_of_pos_right h872 hS54pos
      have hmul : nmHi15 * (TrigFast.S54N * 870) < TrigFast.S54N * (TrigFast.S54N * 870) := by
        have h1e : (5 * TrigFast.S54N) * (10 * TrigFast.S54N) = 50 * (TrigFast.S54N * TrigFast.S54N) := by ring
        have h2e : TrigFast.S54N * (TrigFast.S54N * 870) = 870 * (TrigFast.S54N * TrigFast.S54N) := by ring
        have h3e : (2 + 870) * TrigFast.S54N = 872 * TrigFast.S54N := by ring
        linarith only [h3, hprod, h872s, h1e, h2e, h3e]
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hgapQ : (stA.2.2.2 : ℚ) - (stA.2.2.1 : ℚ) ≤ 24 * 15 * 15 := by exact_mod_cast hsgap
    have hs14_big : (-(3 / 2 : ℚ) - 1 / 40 + 4) * (TrigFast.S54N : ℚ) ≤ (stA.2.2.2 : ℚ) := by
      have hge := itSumQ_cos_ge_3 hxDen (Int.natCast_nonneg xNum) (by exact_mod_cast hx3) 14 (by decide)
      have h14' : (-(3 / 2 : ℚ) - 1 / 40 + 4) * (TrigFast.S54N : ℚ) ≤
          (itSumQ false (xNum : Int) xDen 14 + 4) * (TrigFast.S54N : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hge]) (le_of_lt hS54q)
      have hhi' : (itSumQ false (xNum : Int) xDen 14 + 4) * (TrigFast.S54N : ℚ) ≤ (stA.2.2.2 : ℚ) :=
        (le_div_iff₀ hS54q).mp h14_div_hi
      linarith only [h14', hhi']
    have hS54_big : (1000000 : ℚ) ≤ (TrigFast.S54N : ℚ) := by norm_num [TrigFast.S54N]
    have hnm_q : (nmHi15 : ℚ) < (TrigFast.S54N : ℚ) := by exact_mod_cast hnm_up
    have : (nmHi15 : ℚ) ≤ (stA.2.2.1 : ℚ) := by linarith only [hs14_big, hgapQ, hS54_big, hnm_q]
    exact_mod_cast this
  have hbt := itSumQ_between false hxDen (Int.natCast_nonneg xNum) (by exact_mod_cast hx3)
    (m := 14) (j := 5) (by decide) (by decide)
  rw [show 14 + 2 * 5 = 24 by decide] at hbt
  have hs15 := itSumQ_succ false (xNum : Int) hxDen 14
  have h24lo : ((stA.2.2.1 - nmHi15 : Nat) : ℚ) / (TrigFast.S54N : ℚ) ≤ itSumQ false (xNum : Int) xDen 24 + 4 := by
    rw [Nat.cast_sub h15_le_14, sub_div]
    linarith only [hbt.1, h14_div_lo, h15_ge, hs15]
  have h24hi : itSumQ false (xNum : Int) xDen 24 + 4 ≤ (stA.2.2.2 : ℚ) / (TrigFast.S54N : ℚ) := by
    linarith only [hbt.2, h14_div_hi]
  unfold TrigFast.cos54Off
  dsimp only
  set st24 := Trig.integerTaylor false (xNum : Int) xDen 24
  have hsum24_eq : (st24.2.1 : ℚ) = itSumQ false (xNum : Int) xDen 24 * (st24.2.2 : ℚ) := by
    unfold itSumQ; exact (div_mul_cancel₀ _ (ne_of_gt hden24Q)).symm
  constructor
  · change ((stA.2.2.1 - nmHi15 : Nat) : ℚ) * (st24.2.2 : ℚ) ≤ ((st24.2.1 : ℚ) + 4 * (st24.2.2 : ℚ)) * (TrigFast.S54N : ℚ)
    rw [hsum24_eq]
    calc ((stA.2.2.1 - nmHi15 : Nat) : ℚ) * (st24.2.2 : ℚ)
        = (((stA.2.2.1 - nmHi15 : Nat) : ℚ) / (TrigFast.S54N : ℚ)) * ((TrigFast.S54N : ℚ) * (st24.2.2 : ℚ)) := by
          field_simp
      _ ≤ (itSumQ false (xNum : Int) xDen 24 + 4) * ((TrigFast.S54N : ℚ) * (st24.2.2 : ℚ)) := by
          exact mul_le_mul_of_nonneg_right h24lo (by positivity)
      _ = (itSumQ false (xNum : Int) xDen 24 * (st24.2.2 : ℚ) + 4 * (st24.2.2 : ℚ)) * (TrigFast.S54N : ℚ) := by ring
  · change ((st24.2.1 : ℚ) + 4 * (st24.2.2 : ℚ)) * (TrigFast.S54N : ℚ) ≤ (stA.2.2.2 : ℚ) * (st24.2.2 : ℚ)
    rw [hsum24_eq]
    calc (itSumQ false (xNum : Int) xDen 24 * (st24.2.2 : ℚ) + 4 * (st24.2.2 : ℚ)) * (TrigFast.S54N : ℚ)
        = (itSumQ false (xNum : Int) xDen 24 + 4) * ((TrigFast.S54N : ℚ) * (st24.2.2 : ℚ)) := by ring
      _ ≤ ((stA.2.2.2 : ℚ) / (TrigFast.S54N : ℚ)) * ((TrigFast.S54N : ℚ) * (st24.2.2 : ℚ)) :=
          mul_le_mul_of_nonneg_right h24hi (by positivity)
      _ = (stA.2.2.2 : ℚ) * (st24.2.2 : ℚ) := by field_simp

private theorem cos54_c_lt {cNum : Int} {cDen : Nat} (hc0 : 0 ≤ cNum) (hc : 0 < cDen) :
    let cLo54 := (cNum.toNat * TrigFast.S54N) / cDen + 4 * TrigFast.S54N
    let cHi54 := cLo54 + 1
    ((cLo54 : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (cDen : ℚ) ≤ (cNum : ℚ) * (TrigFast.S54N : ℚ) ∧
    (cNum : ℚ) * (TrigFast.S54N : ℚ) + ((TrigFast.S54N : ℚ) * (cDen : ℚ)) / (Trig.radianErrDen : ℚ) <
      ((cHi54 + 1 : Nat) : ℚ) * (cDen : ℚ) - 4 * (TrigFast.S54N : ℚ) * (cDen : ℚ) := by
  have hcdQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hc
  have hcn : (cNum.toNat : Int) = cNum := Int.toNat_of_nonneg hc0
  have hcnQ : ((cNum.toNat : Nat) : ℚ) = (cNum : ℚ) := by
    have hcn' : ((cNum.toNat : Nat) : ℚ) = ((cNum.toNat : Int) : ℚ) := by push_cast; rfl
    rw [hcn', hcn]
  have h1 : ((cNum.toNat * TrigFast.S54N) / cDen) * cDen ≤ cNum.toNat * TrigFast.S54N :=
    Nat.div_mul_le_self _ _
  have h2 : cNum.toNat * TrigFast.S54N < ((cNum.toNat * TrigFast.S54N) / cDen + 1) * cDen :=
    nat_lt_div_add_one_mul _ hc
  have h1q : (((cNum.toNat * TrigFast.S54N) / cDen : Nat) : ℚ) * (cDen : ℚ) ≤ (cNum : ℚ) * (TrigFast.S54N : ℚ) := by
    rw [← hcnQ]; exact_mod_cast h1
  have h2q : (cNum : ℚ) * (TrigFast.S54N : ℚ) < (((cNum.toNat * TrigFast.S54N) / cDen + 1 : Nat) : ℚ) * (cDen : ℚ) := by
    rw [← hcnQ]; exact_mod_cast h2
  have hSr : (TrigFast.S54N : ℚ) / (Trig.radianErrDen : ℚ) < 1 := by
    norm_num [TrigFast.S54N, Trig.radianErrDen]
  have hlo54 : (((cNum.toNat * TrigFast.S54N / cDen + 4 * TrigFast.S54N : Nat) : ℚ)) =
      (((cNum.toNat * TrigFast.S54N) / cDen : Nat) : ℚ) + 4 * (TrigFast.S54N : ℚ) := by
    push_cast; rfl
  constructor
  · rw [hlo54]; linarith
  · have hhi54 : (((cNum.toNat * TrigFast.S54N / cDen + 4 * TrigFast.S54N + 1 + 1 : Nat) : ℚ)) =
        (((cNum.toNat * TrigFast.S54N) / cDen + 1 : Nat) : ℚ) + 4 * (TrigFast.S54N : ℚ) + 1 := by
      push_cast; ring
    have hmul : ((TrigFast.S54N : ℚ) * (cDen : ℚ)) / (Trig.radianErrDen : ℚ) < (cDen : ℚ) := by
      have : ((TrigFast.S54N : ℚ) * (cDen : ℚ)) / (Trig.radianErrDen : ℚ) =
          ((TrigFast.S54N : ℚ) / (Trig.radianErrDen : ℚ)) * (cDen : ℚ) := by ring
      rw [this]; nlinarith
    rw [hhi54]; nlinarith only [h2q, hmul, hcdQ]

theorem cosLoGeFast_eq {x c : Q} (hx : 0 < x.den) (hc : 0 < c.den) :
    TrigFast.cosLoGeFast x c = Trig.cosLoGe x c := by
  unfold TrigFast.cosLoGeFast
  by_cases h0 : x.num = 0
  · unfold Trig.cosLoGe; simp [h0]
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : (x.num > 0 && x.den > 0 && x.num ≤ 3 * (x.den : Int) &&
        c.den > 0 && c.num ≥ 0 && c.num ≤ 2 * (c.den : Int)) = true
    · rw [ite_eq_left hr]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨hxPos, _⟩, hx3⟩, _⟩, hc0⟩, _⟩ := hr
      have hxNumEq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (le_of_lt hxPos)
      have hcNumEq : (c.num.toNat : Int) = c.num := Int.toNat_of_nonneg hc0
      have h54 := cos54Off_spec (by omega : 0 < x.num.toNat) hx (by omega : x.num.toNat ≤ 3 * x.den)
      dsimp only at h54
      rw [hxNumEq] at h54
      set sp := TrigFast.cos54Off x.num.toNat x.den
      set st := Trig.integerTaylor false x.num x.den 24
      have hS54pos : (0 : ℚ) < (TrigFast.S54N : ℚ) := by norm_num [TrigFast.S54N]
      have hden : (0 : ℚ) < (st.2.2 : ℚ) := by exact_mod_cast integerTaylor_den_pos false x.num x.den hx 24
      have herr : (0 : ℚ) < (Trig.radianErrDen : ℚ) := by norm_num [Trig.radianErrDen]
      have hcdQ : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
      have hBq : (0 : ℚ) < ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) := mul_pos hcdQ herr
      set cLo54 := (c.num.toNat * TrigFast.S54N) / c.den + 4 * TrigFast.S54N
      set cHi54 := cLo54 + 1
      have hcc := cos54_c_lt hc0 hc
      by_cases h54_1 : cHi54 + 1 ≤ sp.1
      · rw [ite_eq_left h54_1]
        unfold Trig.cosLoGe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        symm; apply decide_eq_true
        have hsp1 : ((cHi54 + 1 : Nat) : ℚ) ≤ (sp.1 : ℚ) := by exact_mod_cast h54_1
        have hlhs : ((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ) ≤
            (st.2.1 : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) := by
          have hm1 : ((c.num : ℚ) * (TrigFast.S54N : ℚ) + ((TrigFast.S54N : ℚ) * (c.den : ℚ)) / (Trig.radianErrDen : ℚ)) * (st.2.2 : ℚ) ≤
              (((cHi54 + 1 : Nat) : ℚ) * (c.den : ℚ) - 4 * (TrigFast.S54N : ℚ) * (c.den : ℚ)) * (st.2.2 : ℚ) :=
            mul_le_mul_of_nonneg_right (le_of_lt hcc.2) (le_of_lt hden)
          have hm2 : (((cHi54 + 1 : Nat) : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ) ≤ (st.2.1 : ℚ) * (TrigFast.S54N : ℚ) := by
            have := mul_le_mul_of_nonneg_right hsp1 (le_of_lt hden)
            linarith only [this, h54.1]
          have hm3 : ((((cHi54 + 1 : Nat) : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ)) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) ≤
              ((st.2.1 : ℚ) * (TrigFast.S54N : ℚ)) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) :=
            mul_le_mul_of_nonneg_right hm2 (le_of_lt hBq)
          have hdiv : ((Trig.radianErrDen : ℚ) * ((c.num : ℚ) * (TrigFast.S54N : ℚ) + ((TrigFast.S54N : ℚ) * (c.den : ℚ)) / (Trig.radianErrDen : ℚ))) =
              ((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (TrigFast.S54N : ℚ) := by
            have hne : (Trig.radianErrDen : ℚ) ≠ 0 := ne_of_gt herr
            field_simp
          have hm1' := mul_le_mul_of_nonneg_right hm1 (le_of_lt herr)
          have hscale_eq : (((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ)) * (TrigFast.S54N : ℚ) =
              (((c.num : ℚ) * (TrigFast.S54N : ℚ) + ((TrigFast.S54N : ℚ) * (c.den : ℚ)) / (Trig.radianErrDen : ℚ)) * (st.2.2 : ℚ)) * (Trig.radianErrDen : ℚ) := by
            have hr : (((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ) =
                (((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ)) * (TrigFast.S54N : ℚ) := by ring
            rw [← hr, ← hdiv]; ring
          have hmid_eq : ((((cHi54 + 1 : Nat) : ℚ) * (c.den : ℚ) - 4 * (TrigFast.S54N : ℚ) * (c.den : ℚ)) * (st.2.2 : ℚ)) * (Trig.radianErrDen : ℚ) =
              ((((cHi54 + 1 : Nat) : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ)) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) := by
            ring
          have hrhs_eq : ((st.2.1 : ℚ) * (TrigFast.S54N : ℚ)) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) =
              ((st.2.1 : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ))) * (TrigFast.S54N : ℚ) := by ring
          have hlhs_raw : (((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ)) * (TrigFast.S54N : ℚ) ≤
              ((st.2.1 : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ))) * (TrigFast.S54N : ℚ) := by
            linarith only [hm1', hm3, hscale_eq, hmid_eq, hrhs_eq]
          exact le_of_mul_le_mul_right hlhs_raw hS54pos
        have hI : ((c.num * Trig.radianErrDen + (c.den : Int)) * st.2.2 : Int) ≤
            st.2.1 * ((c.den : Int) * Trig.radianErrDen) := by
          exact_mod_cast hlhs
        exact hI
      · rw [ite_eq_right h54_1]
        by_cases h54_2 : sp.2 + 1 ≤ cLo54
        · rw [ite_eq_left h54_2]
          unfold Trig.cosLoGe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          symm; apply decide_eq_false
          intro hle
          have hleq : ((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ) ≤
              (st.2.1 : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) := by exact_mod_cast hle
          have hsp2 : (sp.2 : ℚ) + 1 ≤ (cLo54 : ℚ) := by exact_mod_cast h54_2
          have hlo1 : (st.2.1 : ℚ) * (TrigFast.S54N : ℚ) < ((cLo54 : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ) := by
            have := mul_lt_mul_of_pos_right (by linarith only [hsp2] : (sp.2 : ℚ) < (cLo54 : ℚ)) hden
            linarith only [this, h54.2]
          have hlo2 : ((st.2.1 : ℚ) * (TrigFast.S54N : ℚ)) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) <
              (((cLo54 : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ)) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) :=
            mul_lt_mul_of_pos_right hlo1 hBq
          have hcc1 : (((cLo54 : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (c.den : ℚ)) * ((st.2.2 : ℚ) * (Trig.radianErrDen : ℚ)) ≤
              ((c.num : ℚ) * (TrigFast.S54N : ℚ)) * ((st.2.2 : ℚ) * (Trig.radianErrDen : ℚ)) :=
            mul_le_mul_of_nonneg_right hcc.1 (by positivity)
          have hleq' : (((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ)) * (TrigFast.S54N : ℚ) ≤
              ((st.2.1 : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ))) * (TrigFast.S54N : ℚ) :=
            mul_le_mul_of_nonneg_right hleq (le_of_lt hS54pos)
          have hpos_d : (0 : ℚ) < (TrigFast.S54N : ℚ) * (st.2.2 : ℚ) * (c.den : ℚ) := by positivity
          have heq1 : (((cLo54 : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ)) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) =
              (((cLo54 : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (c.den : ℚ)) * ((st.2.2 : ℚ) * (Trig.radianErrDen : ℚ)) := by ring
          have heq2 : ((c.num : ℚ) * (TrigFast.S54N : ℚ)) * ((st.2.2 : ℚ) * (Trig.radianErrDen : ℚ)) ≤
              (((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ)) * (TrigFast.S54N : ℚ) := by
            have hd : (c.num : ℚ) * (TrigFast.S54N : ℚ) * ((st.2.2 : ℚ) * (Trig.radianErrDen : ℚ)) +
                (TrigFast.S54N : ℚ) * (st.2.2 : ℚ) * (c.den : ℚ) =
                (((c.num : ℚ) * (Trig.radianErrDen : ℚ) + (c.den : ℚ)) * (st.2.2 : ℚ)) * (TrigFast.S54N : ℚ) := by ring
            linarith only [hd, hpos_d]
          linarith only [hlo2, hcc1, hleq', heq1, heq2]
        · rw [ite_eq_right h54_2]
          have hsound := taylorCos80Aux_sound hxPos hx 24
          dsimp only at hsound
          obtain ⟨_, _, _, hsLo, hsHi⟩ := hsound
          unfold TrigFast.taylorCos80
          dsimp only
          set scale : Int := (1 : Int) <<< 80
          set stA := TrigFast.taylorCos80Aux ((x.num * x.num * scale) / ((x.den : Int) * (x.den : Int)))
            ((x.num * x.num * scale) / ((x.den : Int) * (x.den : Int)) + 1) 24
          have hS : (0 : ℚ) < (scale : ℚ) := by
            have hSi : (0 : Int) < scale := by decide
            exact_mod_cast hSi
          set A : Int := c.num * Trig.radianErrDen + (c.den : Int)
          set B : Int := (c.den : Int) * Trig.radianErrDen
          have hBq' : (0 : ℚ) < (B : ℚ) := by dsimp [B]; push_cast; exact hBq
          by_cases h1 : A * scale ≤ stA.2.2.1 * B
          · rw [ite_eq_left h1]
            unfold Trig.cosLoGe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            symm; apply decide_eq_true
            have h1q : (A : ℚ) * (scale : ℚ) ≤ (stA.2.2.1 : ℚ) * (B : ℚ) := by exact_mod_cast h1
            have hm1 : ((A : ℚ) * (scale : ℚ)) * (st.2.2 : ℚ) ≤ ((stA.2.2.1 : ℚ) * (B : ℚ)) * (st.2.2 : ℚ) :=
              mul_le_mul_of_nonneg_right h1q (le_of_lt hden)
            have hm2 : ((stA.2.2.1 : ℚ) * (st.2.2 : ℚ)) * (B : ℚ) ≤ ((st.2.1 : ℚ) * (scale : ℚ)) * (B : ℚ) :=
              mul_le_mul_of_nonneg_right hsLo (le_of_lt hBq')
            have hmul : ((A : ℚ) * (st.2.2 : ℚ)) * (scale : ℚ) ≤ ((st.2.1 : ℚ) * (B : ℚ)) * (scale : ℚ) := by
              have heq1 : ((A : ℚ) * (st.2.2 : ℚ)) * (scale : ℚ) = ((A : ℚ) * (scale : ℚ)) * (st.2.2 : ℚ) := by ring
              have heq2 : ((stA.2.2.1 : ℚ) * (B : ℚ)) * (st.2.2 : ℚ) = ((stA.2.2.1 : ℚ) * (st.2.2 : ℚ)) * (B : ℚ) := by ring
              have heq3 : ((st.2.1 : ℚ) * (scale : ℚ)) * (B : ℚ) = ((st.2.1 : ℚ) * (B : ℚ)) * (scale : ℚ) := by ring
              linarith only [hm1, hm2, heq1, heq2, heq3]
            exact_mod_cast le_of_mul_le_mul_right hmul hS
          · rw [ite_eq_right h1]
            by_cases h2 : stA.2.2.2 * B < A * scale
            · rw [ite_eq_left h2]
              unfold Trig.cosLoGe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              symm; apply decide_eq_false
              intro hle
              have h2q : (stA.2.2.2 : ℚ) * (B : ℚ) < (A : ℚ) * (scale : ℚ) := by exact_mod_cast h2
              have hleq : (A : ℚ) * (st.2.2 : ℚ) ≤ (st.2.1 : ℚ) * (B : ℚ) := by exact_mod_cast hle
              have hm1 : ((stA.2.2.2 : ℚ) * (B : ℚ)) * (st.2.2 : ℚ) < ((A : ℚ) * (scale : ℚ)) * (st.2.2 : ℚ) :=
                mul_lt_mul_of_pos_right h2q hden
              have hm2 : ((st.2.1 : ℚ) * (scale : ℚ)) * (B : ℚ) ≤ ((stA.2.2.2 : ℚ) * (st.2.2 : ℚ)) * (B : ℚ) :=
                mul_le_mul_of_nonneg_right hsHi (le_of_lt hBq')
              have hm3 : ((A : ℚ) * (st.2.2 : ℚ)) * (scale : ℚ) ≤ ((st.2.1 : ℚ) * (B : ℚ)) * (scale : ℚ) :=
                mul_le_mul_of_nonneg_right hleq (le_of_lt hS)
              have heq1 : ((stA.2.2.2 : ℚ) * (B : ℚ)) * (st.2.2 : ℚ) = ((stA.2.2.2 : ℚ) * (st.2.2 : ℚ)) * (B : ℚ) := by ring
              have heq2 : ((A : ℚ) * (scale : ℚ)) * (st.2.2 : ℚ) = ((A : ℚ) * (st.2.2 : ℚ)) * (scale : ℚ) := by ring
              have heq3 : ((st.2.1 : ℚ) * (scale : ℚ)) * (B : ℚ) = ((st.2.1 : ℚ) * (B : ℚ)) * (scale : ℚ) := by ring
              linarith only [hm1, hm2, hm3, heq1, heq2, heq3]
            · rw [ite_eq_right h2]
    · rw [ite_eq_right hr]

theorem cosHiLeFast_eq {x c : Q} (hx : 0 < x.den) (hc : 0 < c.den) :
    TrigFast.cosHiLeFast x c = Trig.cosHiLe x c := by
  unfold TrigFast.cosHiLeFast
  by_cases h0 : x.num = 0
  · unfold Trig.cosHiLe; simp [h0]
  · have hbf : (x.num == 0) = false := by simp [h0]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : (x.num > 0 && x.den > 0 && x.num ≤ 3 * (x.den : Int) &&
        c.den > 0 && c.num ≥ 0 && c.num ≤ 2 * (c.den : Int)) = true
    · rw [ite_eq_left hr]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨hxPos, _⟩, hx3⟩, _⟩, hc0⟩, _⟩ := hr
      have hxNumEq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (le_of_lt hxPos)
      have hcNumEq : (c.num.toNat : Int) = c.num := Int.toNat_of_nonneg hc0
      have h54 := cos54Off_spec (by omega : 0 < x.num.toNat) hx (by omega : x.num.toNat ≤ 3 * x.den)
      dsimp only at h54
      rw [hxNumEq] at h54
      set sp := TrigFast.cos54Off x.num.toNat x.den
      set st := Trig.integerTaylor false x.num x.den 24
      have hS54pos : (0 : ℚ) < (TrigFast.S54N : ℚ) := by norm_num [TrigFast.S54N]
      have hden : (0 : ℚ) < (st.2.2 : ℚ) := by exact_mod_cast integerTaylor_den_pos false x.num x.den hx 24
      have herr : (0 : ℚ) < (Trig.radianErrDen : ℚ) := by norm_num [Trig.radianErrDen]
      have hcdQ : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
      have hBq : (0 : ℚ) < ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) := mul_pos hcdQ herr
      set cLo54 := (c.num.toNat * TrigFast.S54N) / c.den + 4 * TrigFast.S54N
      set cHi54 := cLo54 + 1
      have hcc := cos54_c_lt hc0 hc
      have hS54lt : ((c.den : ℚ) * (TrigFast.S54N : ℚ)) / (Trig.radianErrDen : ℚ) < (c.den : ℚ) := by
        have hsr : (TrigFast.S54N : ℚ) / (Trig.radianErrDen : ℚ) < 1 := by norm_num [TrigFast.S54N, Trig.radianErrDen]
        have : ((c.den : ℚ) * (TrigFast.S54N : ℚ)) / (Trig.radianErrDen : ℚ) =
            (c.den : ℚ) * ((TrigFast.S54N : ℚ) / (Trig.radianErrDen : ℚ)) := by ring
        rw [this]; nlinarith
      by_cases h54_1 : sp.2 + 1 ≤ cLo54
      · rw [ite_eq_left h54_1]
        unfold Trig.cosHiLe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        symm; apply decide_eq_true
        have hsp2 : (sp.2 : ℚ) + 1 ≤ (cLo54 : ℚ) := by exact_mod_cast h54_1
        have h24 : (st.2.1 : ℚ) * (TrigFast.S54N : ℚ) ≤
            ((cLo54 : ℚ) - 1 - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ) := by
          have := mul_le_mul_of_nonneg_right hsp2 (le_of_lt hden)
          linarith [h54.2]
        have hc_sub : ((cLo54 : ℚ) - 1 - 4 * (TrigFast.S54N : ℚ)) * (c.den : ℚ) * (Trig.radianErrDen : ℚ) ≤
            ((c.num : ℚ) * (Trig.radianErrDen : ℚ) - (c.den : ℚ)) * (TrigFast.S54N : ℚ) := by
          have hcc1 := mul_le_mul_of_nonneg_right hcc.1 (le_of_lt herr)
          have hS54_rad : (c.den : ℚ) * (TrigFast.S54N : ℚ) < (c.den : ℚ) * (Trig.radianErrDen : ℚ) :=
            (div_lt_iff₀ herr).mp hS54lt
          linarith
        have hmul : (st.2.1 : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) * (TrigFast.S54N : ℚ) ≤
            ((c.num : ℚ) * (Trig.radianErrDen : ℚ) - (c.den : ℚ)) * (st.2.2 : ℚ) * (TrigFast.S54N : ℚ) := by
          have h1 := mul_le_mul_of_nonneg_right h24 (le_of_lt hBq)
          have h2 := mul_le_mul_of_nonneg_right hc_sub (le_of_lt hden)
          linarith
        exact_mod_cast le_of_mul_le_mul_right hmul hS54pos
      · rw [ite_eq_right h54_1]
        by_cases h54_2 : cHi54 + 1 ≤ sp.1
        · rw [ite_eq_left h54_2]
          unfold Trig.cosHiLe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          symm; apply decide_eq_false
          intro hle
          have hleq : (st.2.1 : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) ≤
              ((c.num : ℚ) * (Trig.radianErrDen : ℚ) - (c.den : ℚ)) * (st.2.2 : ℚ) := by exact_mod_cast hle
          have hsp1 : ((cHi54 + 1 : Nat) : ℚ) ≤ (sp.1 : ℚ) := by exact_mod_cast h54_2
          have hcc2 : ((c.num : ℚ) * (TrigFast.S54N : ℚ)) * (Trig.radianErrDen : ℚ) <
              (((cHi54 + 1 : Nat) : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (c.den : ℚ) * (Trig.radianErrDen : ℚ) := by
            have h0 : 0 ≤ ((TrigFast.S54N : ℚ) * (c.den : ℚ)) / (Trig.radianErrDen : ℚ) := by positivity
            have hlt' := mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_add_of_nonneg_right h0) hcc.2) herr
            linarith
          have hm1 : (((cHi54 + 1 : Nat) : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ) *
              ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) ≤
              (st.2.1 : ℚ) * (TrigFast.S54N : ℚ) * ((c.den : ℚ) * (Trig.radianErrDen : ℚ)) := by
            have hmul1 := mul_le_mul_of_nonneg_right hsp1 (le_of_lt hden)
            have hmul2 := mul_le_mul_of_nonneg_right (by linarith [h54.1] :
              (((cHi54 + 1 : Nat) : ℚ) - 4 * (TrigFast.S54N : ℚ)) * (st.2.2 : ℚ) ≤ (st.2.1 : ℚ) * (TrigFast.S54N : ℚ))
              (le_of_lt hBq)
            linarith
          have hleq' := mul_le_mul_of_nonneg_right hleq (le_of_lt hS54pos)
          have hcc2' := mul_lt_mul_of_pos_right hcc2 hden
          have hcst_nn : 0 ≤ (st.2.2 : ℚ) * (c.den : ℚ) * (TrigFast.S54N : ℚ) := by positivity
          linarith
        · rw [ite_eq_right h54_2]
          have hsound := taylorCos80Aux_sound hxPos hx 24
          dsimp only at hsound
          obtain ⟨_, _, _, hsLo, hsHi⟩ := hsound
          unfold TrigFast.taylorCos80
          dsimp only
          set scale : Int := (1 : Int) <<< 80
          set stA := TrigFast.taylorCos80Aux ((x.num * x.num * scale) / ((x.den : Int) * (x.den : Int)))
            ((x.num * x.num * scale) / ((x.den : Int) * (x.den : Int)) + 1) 24
          have hS : (0 : ℚ) < (scale : ℚ) := by
            have hSi : (0 : Int) < scale := by decide
            exact_mod_cast hSi
          set A : Int := c.num * Trig.radianErrDen - (c.den : Int)
          set B : Int := (c.den : Int) * Trig.radianErrDen
          have hBq' : (0 : ℚ) < (B : ℚ) := by dsimp [B]; push_cast; exact hBq
          by_cases h1 : stA.2.2.2 * B ≤ A * scale
          · rw [ite_eq_left h1]
            unfold Trig.cosHiLe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            symm; apply decide_eq_true
            have h1q : (stA.2.2.2 : ℚ) * (B : ℚ) ≤ (A : ℚ) * (scale : ℚ) := by exact_mod_cast h1
            have hm1 : ((stA.2.2.2 : ℚ) * (B : ℚ)) * (st.2.2 : ℚ) ≤ ((A : ℚ) * (scale : ℚ)) * (st.2.2 : ℚ) :=
              mul_le_mul_of_nonneg_right h1q (le_of_lt hden)
            have hm2 : ((st.2.1 : ℚ) * (scale : ℚ)) * (B : ℚ) ≤ ((stA.2.2.2 : ℚ) * (st.2.2 : ℚ)) * (B : ℚ) :=
              mul_le_mul_of_nonneg_right hsHi (le_of_lt hBq')
            have hmul : ((st.2.1 : ℚ) * (B : ℚ)) * (scale : ℚ) ≤ ((A : ℚ) * (st.2.2 : ℚ)) * (scale : ℚ) := by
              linarith
            exact_mod_cast le_of_mul_le_mul_right hmul hS
          · rw [ite_eq_right h1]
            by_cases h2 : A * scale < stA.2.2.1 * B
            · rw [ite_eq_left h2]
              unfold Trig.cosHiLe; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              symm; apply decide_eq_false
              intro hle
              have h2q : (A : ℚ) * (scale : ℚ) < (stA.2.2.1 : ℚ) * (B : ℚ) := by exact_mod_cast h2
              have hleq : (st.2.1 : ℚ) * (B : ℚ) ≤ (A : ℚ) * (st.2.2 : ℚ) := by exact_mod_cast hle
              have hm1 : ((A : ℚ) * (scale : ℚ)) * (st.2.2 : ℚ) < ((stA.2.2.1 : ℚ) * (B : ℚ)) * (st.2.2 : ℚ) :=
                mul_lt_mul_of_pos_right h2q hden
              have hm2 : ((stA.2.2.1 : ℚ) * (st.2.2 : ℚ)) * (B : ℚ) ≤ ((st.2.1 : ℚ) * (scale : ℚ)) * (B : ℚ) :=
                mul_le_mul_of_nonneg_right hsLo (le_of_lt hBq')
              have hm3 : ((st.2.1 : ℚ) * (B : ℚ)) * (scale : ℚ) ≤ ((A : ℚ) * (st.2.2 : ℚ)) * (scale : ℚ) :=
                mul_le_mul_of_nonneg_right hleq (le_of_lt hS)
              linarith
            · rw [ite_eq_right h2]
    · rw [ite_eq_right hr]

theorem acosCheckFast_eq {c u : Q} (hc : 0 < c.den) (hu : 0 < u.den) :
    TrigFast.acosCheckFast c u = Trig.acosCheck c u := by
  unfold TrigFast.acosCheckFast
  by_cases h1 : Q.le Q.one c = true
  · rw [ite_eq_left h1]
    unfold Trig.acosCheck Trig.acosCheckInt
    have h1' : (c.den : Int) ≤ c.num := by
      have := (q_le_iff (by decide : 0 < Q.one.den) hc).mp h1
      rw [toRat_one, toRat] at this
      have hcdQ : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
      rw [le_div_iff₀ hcdQ, one_mul] at this
      exact_mod_cast this
    rw [ite_eq_left h1']
  · rw [ite_eq_right h1]
    have h1' : ¬ ((c.den : Int) ≤ c.num) := by
      intro hle
      have hcdQ : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
      have : Q.le Q.one c = true := (q_le_iff (by decide : 0 < Q.one.den) hc).mpr
        (by rw [toRat_one, toRat, le_div_iff₀ hcdQ, one_mul]; exact_mod_cast hle)
      exact h1 this
    by_cases hdom : (!(0 ≤ u.num && 2 * u.num ≤ 3 * (u.den : Int))) = true
    · rw [ite_eq_left hdom]
      unfold Trig.acosCheck Trig.acosCheckInt
      rw [ite_eq_right h1']
      have hnd : decide (0 ≤ u.num ∧ 2 * u.num ≤ 3 * (u.den : Int)) = false := by
        by_cases hu0 : 0 ≤ u.num <;> by_cases hu3 : 2 * u.num ≤ 3 * (u.den : Int) <;> simp_all
      simp [hnd]
    · rw [ite_eq_right hdom]
      have hdomT : 0 ≤ u.num ∧ 2 * u.num ≤ 3 * (u.den : Int) := by
        simpa [Bool.not_eq_true, Bool.and_eq_true] using hdom
      by_cases hg : (u.den == 0 || c.den == 0 || u.num == 0 || c.num < 0) = true
      · rw [ite_eq_left hg]
      · rw [ite_eq_right hg]
        dsimp only
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hg
        have huPos : 0 < u.num := by omega
        have hc0 : 0 ≤ c.num := hg.2
        have hcLt : c.num ≤ 2 * (c.den : Int) := by omega
        have hu3 : u.num ≤ 3 * (u.den : Int) := by omega
        have huNumEq : (u.num.toNat : Int) = u.num := Int.toNat_of_nonneg (le_of_lt huPos)
        have hcNumEq : (c.num.toNat : Int) = c.num := Int.toNat_of_nonneg hc0
        have huAbs : u.num.natAbs ≤ 7 * u.den := by omega
        have hcos54 := cos54Off_spec (by omega : 0 < u.num.toNat) hu (by omega : u.num.toNat ≤ 3 * u.den)
        dsimp only at hcos54
        rw [huNumEq] at hcos54
        set sp := TrigFast.cos54Off u.num.toNat u.den
        set st := Trig.integerTaylor false u.num u.den 24
        set cLo54 := (c.num.toNat * TrigFast.S54N) / c.den + 4 * TrigFast.S54N
        set cHi54 := cLo54 + 1
        have hdenPos : 0 < st.2.2 := integerTaylor_den_pos false u.num u.den hu 24
        have hdenQ : (0 : ℚ) < (st.2.2 : ℚ) := by exact_mod_cast hdenPos
        have hS54pos : (0 : ℚ) < (TrigFast.S54N : ℚ) := by norm_num [TrigFast.S54N]
        have herr : (0 : ℚ) < (Trig.radianErrDen : ℚ) := by norm_num [Trig.radianErrDen]
        have hlow_of_4 : 4 * TrigFast.S54N ≤ sp.1 →
            ((-1 : Int) * Trig.radianErrDen + (1 : Int)) * st.2.2 ≤ st.2.1 * Trig.radianErrDen := by
          intro h4
          have h4q : 4 * (TrigFast.S54N : ℚ) ≤ (sp.1 : ℚ) := by exact_mod_cast h4
          have hsum_nn : 0 ≤ (st.2.1 : ℚ) := by
            have := mul_le_mul_of_nonneg_right h4q (le_of_lt hdenQ)
            have : 0 ≤ (st.2.1 : ℚ) * (TrigFast.S54N : ℚ) := by linarith [hcos54.1]
            exact le_of_mul_le_mul_right (by linarith) hS54pos
          have hsumI : 0 ≤ st.2.1 := by exact_mod_cast hsum_nn
          have hposR : 0 ≤ st.2.1 * Trig.radianErrDen := mul_nonneg hsumI (by decide)
          have hneg1 : (-1 : Int) * Trig.radianErrDen + (1 : Int) ≤ 0 := by decide
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg1 (le_of_lt hdenPos)) hposR
        have hcosHiEq : TrigFast.cosHiLeFast u c = Trig.cosHiLe u c := cosHiLeFast_eq hu hc
        have hu0bf : (u.num == 0) = false := by simp [ne_of_gt huPos]
        have hAcosEq : Trig.acosCheck c u =
            (decide (((-1 : Int) * Trig.radianErrDen + 1) * st.2.2 ≤ st.2.1 * Trig.radianErrDen) &&
             Trig.cosHiLe u c) := by
          unfold Trig.acosCheck Trig.acosCheckInt Trig.checkTaylorInt Trig.cosHiLe
          rw [ite_eq_right h1']
          simp [hdomT.1, hdomT.2, huAbs, hu0bf]
          rfl
        have hcosHiFalse_of : cHi54 + 1 ≤ sp.1 → TrigFast.cosHiLeFast u c = false := by
          intro hgt
          unfold TrigFast.cosHiLeFast
          dsimp only
          have hrm : (u.num > 0 && u.den > 0 && u.num ≤ 3 * (u.den : Int) &&
              c.den > 0 && c.num ≥ 0 && c.num ≤ 2 * (c.den : Int)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨⟨huPos, hu⟩, hu3⟩, hc⟩, hc0⟩, hcLt⟩
          simp only [hu0bf, Bool.false_eq_true, ↓reduceIte, hrm]
          have hnot : ¬ (sp.2 + 1 ≤ cLo54) := by
            have hle_sp : sp.1 ≤ sp.2 := by
              have h1 := le_trans hcos54.1 hcos54.2
              have : (sp.1 : ℚ) ≤ (sp.2 : ℚ) := le_of_mul_le_mul_right h1 hdenQ
              exact_mod_cast this
            omega
          dsimp only [sp, cLo54, cHi54] at hnot hgt
          rw [ite_eq_right hnot, ite_eq_left hgt]
        have hcosHiTrue_of : sp.2 + 1 ≤ cLo54 → TrigFast.cosHiLeFast u c = true := by
          intro hle
          unfold TrigFast.cosHiLeFast
          dsimp only
          have hrm : (u.num > 0 && u.den > 0 && u.num ≤ 3 * (u.den : Int) &&
              c.den > 0 && c.num ≥ 0 && c.num ≤ 2 * (c.den : Int)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨⟨huPos, hu⟩, hu3⟩, hc⟩, hc0⟩, hcLt⟩
          simp only [hu0bf, Bool.false_eq_true, ↓reduceIte, hrm]
          dsimp only [sp, cLo54] at hle
          rw [ite_eq_left hle]
        change (if (4 * TrigFast.S54N ≤ sp.1 && sp.2 + 1 ≤ cLo54) = true then true
          else if cHi54 + 1 ≤ sp.1 then false
          else if 4 * TrigFast.S54N ≤ sp.1 then TrigFast.cosHiLeFast u c
          else Trig.acosCheck c u) = Trig.acosCheck c u
        by_cases h1b : (4 * TrigFast.S54N ≤ sp.1 && sp.2 + 1 ≤ cLo54) = true
        · rw [ite_eq_left h1b]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1b
          rw [hAcosEq, decide_eq_true (hlow_of_4 h1b.1), Bool.true_and, ← hcosHiEq, hcosHiTrue_of h1b.2]
        · rw [ite_eq_right h1b]
          by_cases h2b : cHi54 + 1 ≤ sp.1
          · rw [ite_eq_left h2b, hAcosEq, ← hcosHiEq, hcosHiFalse_of h2b, Bool.and_false]
          · rw [ite_eq_right h2b]
            by_cases h3b : 4 * TrigFast.S54N ≤ sp.1
            · rw [ite_eq_left h3b, hAcosEq, decide_eq_true (hlow_of_4 h3b), Bool.true_and, ← hcosHiEq]
            · rw [ite_eq_right h3b]

theorem angleRowCheckFast_eq {cosVal upper : Q} {T : Bounds} {R : Q}
    (hc : 0 < cosVal.den) (hu : 0 < upper.den) :
    TrigFast.angleRowCheckFast cosVal upper T R = Trig.angleRowCheck cosVal upper T R := by
  unfold TrigFast.angleRowCheckFast Trig.angleRowCheck
  simp only [acosCheckFast_eq hc hu]

theorem validBandFast_eq {v : Interval.Band} (hv : ValidBand v) :
    TrigFast.validBandFast v = Interval.validBand v := by
  unfold TrigFast.validBandFast Interval.validBand
  split_ifs with hdom
  · rfl
  · rw [cosLoGeFast_eq hv.2.2.2.2.2.1 hv.2.2.2.2.1, cosHiLeFast_eq hv.2.2.2.2.2.2 hv.2.2.2.1]

/-! ### 4. `SinCache`, `proposeBandFast`, `turnStopFastCached`, and `matrixRunFast` bridge -/

section SinCacheProofs
attribute [local irreducible] Array.ofFn

private theorem sinCache_lo_get {i : Nat} (hi : i < TrigFast.sinCache512.lo.size) :
    TrigFast.sinCache512.lo[i] = Trig.sinLoRaw (Q.mkNorm (i : Int) 512) := by
  have hdef : TrigFast.sinCache512.lo =
      Array.ofFn (fun k : Fin 513 => Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512)) := rfl
  have hi' : i < (Array.ofFn (fun k : Fin 513 => Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512))).size :=
    hdef ▸ hi
  simpa only [hdef] using Array.getElem_ofFn (f := fun k : Fin 513 => Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512)) (i := i) hi'

private theorem sinCache_sqLo_get {i : Nat} (hi : i < TrigFast.sinCache512.sqLo.size) :
    TrigFast.sinCache512.sqLo[i] = Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw (Q.mkNorm (i : Int) 512))) := by
  have hdef : TrigFast.sinCache512.sqLo =
      Array.ofFn (fun k : Fin 513 => Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512)))) := rfl
  have hi' : i < (Array.ofFn (fun k : Fin 513 => Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512))))).size :=
    hdef ▸ hi
  simpa only [hdef] using Array.getElem_ofFn (f := fun k : Fin 513 => Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512)))) (i := i) hi'

private theorem sinCache_sqHi_get {i : Nat} (hi : i < TrigFast.sinCache512.sqHi.size) :
    TrigFast.sinCache512.sqHi[i] = Q.sqRaw (Trig.sinHiRaw (Q.mkNorm (i : Int) 512)) := by
  have hdef : TrigFast.sinCache512.sqHi =
      Array.ofFn (fun k : Fin 513 => Q.sqRaw (Trig.sinHiRaw (Q.mkNorm (k.val : Int) 512))) := rfl
  have hi' : i < (Array.ofFn (fun k : Fin 513 => Q.sqRaw (Trig.sinHiRaw (Q.mkNorm (k.val : Int) 512)))).size :=
    hdef ▸ hi
  simpa only [hdef] using Array.getElem_ofFn (f := fun k : Fin 513 => Q.sqRaw (Trig.sinHiRaw (Q.mkNorm (k.val : Int) 512))) (i := i) hi'

end SinCacheProofs

theorem dyadic_toRat {x : Q} (hx : 0 < x.den) (hnn : 0 ≤ x.num) (hdvd : 512 % x.den = 0) :
    toRat (Q.mkNorm ((x.num.toNat * (512 / x.den) : Nat) : Int) 512) = toRat x := by
  rw [toRat_mkNorm _ _ (by decide : 0 < 512), toRat]
  have hd : x.den ∣ 512 := Nat.dvd_of_mod_eq_zero hdvd
  have h512 : (512 / x.den) * x.den = 512 := Nat.div_mul_cancel hd
  have hnum : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg hnn
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have h512q : ((512 / x.den : Nat) : ℚ) * (x.den : ℚ) = 512 := by exact_mod_cast h512
  have hq_ne : ((512 / x.den : Nat) : ℚ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h512q; norm_num at h512q
  have hnumq : (x.num.toNat : ℚ) = (x.num : ℚ) := by exact_mod_cast hnum
  have hmulq : (((x.num.toNat * (512 / x.den) : Nat) : Int) : ℚ) =
      (x.num : ℚ) * ((512 / x.den : Nat) : ℚ) := by
    rw [Int.cast_natCast, Nat.cast_mul, hnumq]
  rw [hmulq]
  change (x.num : ℚ) * ((512 / x.den : Nat) : ℚ) / (512 : ℚ) = (x.num : ℚ) / (x.den : ℚ)
  rw [← h512q]; field_simp

theorem sinLoCached_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinLoCached x).den ∧
    toRat (TrigFast.sinLoCached x) = toRat (Trig.sinLoRaw x) := by
  unfold TrigFast.sinLoCached
  by_cases h1 : (decide (x.num ≥ 0) && decide (x.den > 0) && (512 % x.den == 0)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    by_cases h2 : x.num.toNat * (512 / x.den) < TrigFast.sinCache512.lo.size
    · rw [dite_eq_left h2, sinCache_lo_get h2]
      refine ⟨sinLoRaw_den_pos (mkNorm_den_pos _ _), ?_⟩
      rw [toRat_sinLoRaw (mkNorm_den_pos _ _), toRat_sinLoRaw hx, dyadic_toRat hx h1.1.1 h1.2]
    · rw [dite_eq_right h2]; exact ⟨sinLoRaw_den_pos hx, rfl⟩
  · rw [ite_eq_right h1]; exact ⟨sinLoRaw_den_pos hx, rfl⟩

theorem sinSqLoCached_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinSqLoCached x).den ∧
    toRat (TrigFast.sinSqLoCached x) = toRat (Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw x))) := by
  unfold TrigFast.sinSqLoCached
  have h0d : 0 < Q.zero.den := by decide
  by_cases h1 : (decide (x.num ≥ 0) && decide (x.den > 0) && (512 % x.den == 0)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    by_cases h2 : x.num.toNat * (512 / x.den) < TrigFast.sinCache512.sqLo.size
    · rw [dite_eq_left h2, sinCache_sqLo_get h2]
      refine ⟨sqRaw_den_pos (max_den_pos h0d (sinLoRaw_den_pos (mkNorm_den_pos _ _))), ?_⟩
      rw [toRat_sqRaw (max_den_pos h0d (sinLoRaw_den_pos (mkNorm_den_pos _ _))),
          toRat_sqRaw (max_den_pos h0d (sinLoRaw_den_pos hx)),
          toRat_max h0d (sinLoRaw_den_pos (mkNorm_den_pos _ _)),
          toRat_max h0d (sinLoRaw_den_pos hx),
          toRat_sinLoRaw (mkNorm_den_pos _ _), toRat_sinLoRaw hx, dyadic_toRat hx h1.1.1 h1.2]
    · rw [dite_eq_right h2]; exact ⟨sqRaw_den_pos (max_den_pos h0d (sinLoRaw_den_pos hx)), rfl⟩
  · rw [ite_eq_right h1]; exact ⟨sqRaw_den_pos (max_den_pos h0d (sinLoRaw_den_pos hx)), rfl⟩

theorem sinSqHiCached_spec {x : Q} (hx : 0 < x.den) :
    0 < (TrigFast.sinSqHiCached x).den ∧
    toRat (TrigFast.sinSqHiCached x) = toRat (Q.sqRaw (Trig.sinHiRaw x)) := by
  unfold TrigFast.sinSqHiCached
  by_cases h1 : (decide (x.num ≥ 0) && decide (x.den > 0) && (512 % x.den == 0)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    by_cases h2 : x.num.toNat * (512 / x.den) < TrigFast.sinCache512.sqHi.size
    · rw [dite_eq_left h2, sinCache_sqHi_get h2]
      refine ⟨sqRaw_den_pos (sinHiRaw_den_pos (mkNorm_den_pos _ _)), ?_⟩
      rw [toRat_sqRaw (sinHiRaw_den_pos (mkNorm_den_pos _ _)),
          toRat_sqRaw (sinHiRaw_den_pos hx),
          toRat_sinHiRaw (mkNorm_den_pos _ _), toRat_sinHiRaw hx, dyadic_toRat hx h1.1.1 h1.2]
    · rw [dite_eq_right h2]; exact ⟨sqRaw_den_pos (sinHiRaw_den_pos hx), rfl⟩
  · rw [ite_eq_right h1]; exact ⟨sqRaw_den_pos (sinHiRaw_den_pos hx), rfl⟩

theorem proposeBandFast_spec {L H : Q} (hL : 0 < L.den) (hH : 0 < H.den) :
    ValidBand (TrigFast.proposeBandFast L H) ∧
    toBand (TrigFast.proposeBandFast L H) = DiskCovering.N29.Lower.Classification.AnnularPrice.propose (toRat L) (toRat H) := by
  have h0d : 0 < Q.zero.den := by decide
  have h1d : 0 < Q.one.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  have hrs : 0 < Trig.rootScale := by decide
  have has : 0 < Trig.angleScale := by decide
  have hlD : 0 < (Q.max Q.zero L).den := max_den_pos h0d hL
  have hhD : 0 < (Q.min ⟨4, 1⟩ H).den := min_den_pos h4d hH
  have hvalid : ValidBand (TrigFast.proposeBandFast L H) := by
    unfold TrigFast.proposeBandFast
    refine ⟨hlD, hhD, hrs, hrs, hrs, ?_, has⟩
    dsimp only; split_ifs
    · exact has
    · exact h0d
  refine ⟨hvalid, ?_⟩
  rw [← toBand_proposeBand hL hH]
  unfold TrigFast.proposeBandFast Interval.proposeBand toBand
  dsimp only
  have hcu : toRat (⟨((Trig.lowerRootNat (Q.min ⟨4, 1⟩ H).num (Q.min ⟨4, 1⟩ H).den + 1 : Nat) : Int), Trig.rootScale⟩ : Q) =
      toRat (Q.add (Trig.lowerRoot (Q.min ⟨4, 1⟩ H)) Interval.invRootScale) := by
    unfold Trig.lowerRoot
    rw [toRat_add (mkNorm_den_pos _ _) (by decide : 0 < Interval.invRootScale.den),
        toRat_mkNorm _ _ hrs]
    unfold Interval.invRootScale toRat
    push_cast [Trig.rootScale]; ring
  have hcLo : toRat (⟨(Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))).num
      (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))).den : Int), Trig.rootScale⟩ : Q) =
      toRat (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H)))) := by
    unfold Trig.lowerRoot; rw [toRat_mkNorm _ _ hrs]; rfl
  have hcHi : toRat (⟨((Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).num
      (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).den + 1 : Nat) : Int), Trig.rootScale⟩ : Q) =
      toRat (Q.add (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L)))) Interval.invRootScale) := by
    unfold Trig.lowerRoot
    rw [toRat_add (mkNorm_den_pos _ _) (by decide : 0 < Interval.invRootScale.den),
        toRat_mkNorm _ _ hrs]
    unfold Interval.invRootScale toRat
    push_cast [Trig.rootScale]; ring
  have haLo : toRat (if TrigFast.approxAngleNat ⟨((Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).num
        (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).den + 1 : Nat) : Int), Trig.rootScale⟩ > 10000000 then
        (⟨((TrigFast.approxAngleNat ⟨((Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).num
          (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).den + 1 : Nat) : Int), Trig.rootScale⟩ - 10000000 : Nat) : Int),
          Trig.angleScale⟩ : Q) else Q.zero) =
      toRat (Q.max Q.zero (Q.sub (Trig.approxAngle (Q.add (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))))
        Interval.invRootScale)) Interval.eps5)) := by
    set hi1 : Q := ⟨((Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).num
      (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L))).den + 1 : Nat) : Int), Trig.rootScale⟩
    set hi2 : Q := Q.add (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.max Q.zero L)))) Interval.invRootScale
    have hhi2D : 0 < hi2.den := add_den_pos _ _
    have happrox : (TrigFast.approxAngleNat hi1 : ℚ) / (Trig.angleScale : ℚ) =
        toRat (Trig.approxAngle hi2) := by
      unfold TrigFast.approxAngleNat Trig.approxAngle
      have hle_iff : Q.le Q.one hi1 = Q.le Q.one hi2 := by
        apply Bool.eq_iff_iff.mpr
        rw [q_le_iff h1d hrs, q_le_iff h1d hhi2D, hcHi]
      rw [hle_iff]
      by_cases h1 : Q.le Q.one hi2 = true
      · simp [h1, toRat_zero]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        rw [bisectAngleFast_eq, bisectAngle_eq hrs, bisectAngle_eq hhi2D, hcHi,
            toRat_mkNorm _ _ has]
        push_cast; rfl
    rw [toRat_max h0d (sub_den_pos _ _), toRat_zero,
        toRat_sub (by unfold Trig.approxAngle; split_ifs; decide; exact mkNorm_den_pos _ _) (by decide : 0 < Interval.eps5.den),
        ← happrox]
    have heps : toRat Interval.eps5 = (10000000 : ℚ) / (Trig.angleScale : ℚ) := by
      norm_num [toRat, Interval.eps5, Trig.angleScale]
    rw [heps]
    by_cases hgt : TrigFast.approxAngleNat hi1 > 10000000
    · rw [ite_eq_left hgt]
      have hsub : (((TrigFast.approxAngleNat hi1 - 10000000 : Nat) : Int) : ℚ) =
          (TrigFast.approxAngleNat hi1 : ℚ) - 10000000 := by
        have : (TrigFast.approxAngleNat hi1 - 10000000 : Nat) + 10000000 = TrigFast.approxAngleNat hi1 := by omega
        have hq : ((TrigFast.approxAngleNat hi1 - 10000000 : Nat) : ℚ) + 10000000 = (TrigFast.approxAngleNat hi1 : ℚ) := by
          exact_mod_cast this
        push_cast; linarith
      unfold toRat; rw [hsub]
      have hpos : (0 : ℚ) ≤ ((TrigFast.approxAngleNat hi1 : ℚ) - 10000000) / (Trig.angleScale : ℚ) := by
        have : (10000000 : ℚ) ≤ (TrigFast.approxAngleNat hi1 : ℚ) := by exact_mod_cast (le_of_lt hgt)
        have hasq : (0 : ℚ) < (Trig.angleScale : ℚ) := by exact_mod_cast has
        exact div_nonneg (by linarith) (le_of_lt hasq)
      rw [sub_div] at hpos
      rw [sub_div, max_eq_right hpos]
    · rw [ite_eq_right hgt, toRat_zero]
      have hle : (TrigFast.approxAngleNat hi1 : ℚ) ≤ 10000000 := by exact_mod_cast (not_lt.mp hgt)
      have hasq : (0 : ℚ) < (Trig.angleScale : ℚ) := by exact_mod_cast has
      have hnp : ((TrigFast.approxAngleNat hi1 : ℚ) - 10000000) / (Trig.angleScale : ℚ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hasq)
      rw [← sub_div, max_eq_left hnp]
  have haHi : toRat (⟨((TrigFast.approxAngleNat ⟨(Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))).num
        (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))).den : Int), Trig.rootScale⟩ + 10000000 : Nat) : Int),
        Trig.angleScale⟩ : Q) =
      toRat (Q.add (Trig.approxAngle (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))))) Interval.eps5) := by
    set lo1 : Q := ⟨(Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))).num
      (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H))).den : Int), Trig.rootScale⟩
    set lo2 : Q := Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw (Q.min ⟨4, 1⟩ H)))
    have hlo2D : 0 < lo2.den := mkNorm_den_pos _ _
    have happrox : (TrigFast.approxAngleNat lo1 : ℚ) / (Trig.angleScale : ℚ) =
        toRat (Trig.approxAngle lo2) := by
      unfold TrigFast.approxAngleNat Trig.approxAngle
      have hle_iff : Q.le Q.one lo1 = Q.le Q.one lo2 := by
        apply Bool.eq_iff_iff.mpr
        rw [q_le_iff h1d hrs, q_le_iff h1d hlo2D, hcLo]
      rw [hle_iff]
      by_cases h1 : Q.le Q.one lo2 = true
      · simp [h1, toRat_zero]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        rw [bisectAngleFast_eq, bisectAngle_eq hrs, bisectAngle_eq hlo2D, hcLo,
            toRat_mkNorm _ _ has]
        push_cast; rfl
    rw [toRat_add (by unfold Trig.approxAngle; split_ifs; decide; exact mkNorm_den_pos _ _) (by decide : 0 < Interval.eps5.den),
        ← happrox]
    have heps : toRat Interval.eps5 = (10000000 : ℚ) / (Trig.angleScale : ℚ) := by
      norm_num [toRat, Interval.eps5, Trig.angleScale]
    rw [heps]; unfold toRat; push_cast; ring
  rw [hcu, hcLo, hcHi, haLo, haHi]

private theorem pow_two_sq_dvd : ∀ k a : Nat, 2 ^ (2 * k) ∣ a * a → 2 ^ k ∣ a := by
  intro k
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a h
    have h4 : 4 ∣ a * a := dvd_trans (by
      have hp : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
      rw [hp]; exact dvd_mul_right _ _) h
    have h2 : 2 ∣ a := by
      have hm : (a * a) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4
      have : a % 2 = 0 := by
        have hdiv2 := Nat.div_add_mod a 2
        have hm2 : a % 2 < 2 := Nat.mod_lt a (by decide)
        by_contra hne
        have h1 : a % 2 = 1 := by omega
        have ha_eq : a = 2 * (a / 2) + 1 := by omega
        have hsq : a * a = 4 * ((a / 2) * (a / 2) + (a / 2)) + 1 := by
          (conv_lhs => rw [ha_eq]); ring
        omega
      exact Nat.dvd_of_mod_eq_zero this
    rcases h2 with ⟨b, rfl⟩
    have hb : 2 ^ (2 * k) ∣ b * b := by
      have hp : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
      have heq : (2 * b) * (2 * b) = 4 * (b * b) := by ring
      rw [hp, heq] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h
    rcases ih b hb with ⟨c, rfl⟩
    exact ⟨c, by ring⟩

theorem qTo27_spec {q : Q} (hq : 0 < q.den) :
    ((TrigFast.qTo27 q).1 : ℚ) ≤ toRat q * (TrigFast.S27N : ℚ) ∧
      toRat q * (TrigFast.S27N : ℚ) < ((TrigFast.qTo27 q).2 : ℚ) := by
  unfold TrigFast.qTo27 toRat
  have hqd_ne : q.den ≠ 0 := Nat.ne_of_gt hq
  have hbf : (q.den == 0) = false := by simp [hqd_ne]
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have hqdI : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr hq
  have hqdQ : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
  have hS : (TrigFast.S27 : Int) = (TrigFast.S27N : Int) := rfl
  have h1 : ((q.num * TrigFast.S27) / (q.den : Int)) * (q.den : Int) ≤ q.num * TrigFast.S27 :=
    Int.ediv_mul_le _ (ne_of_gt hqdI)
  have h2 : q.num * TrigFast.S27 < ((q.num * TrigFast.S27) / (q.den : Int) + 1) * (q.den : Int) :=
    Int.lt_ediv_add_one_mul_self _ hqdI
  have h1q : (((q.num * TrigFast.S27) / (q.den : Int) : Int) : ℚ) * (q.den : ℚ) ≤ (q.num : ℚ) * (TrigFast.S27N : ℚ) := by
    have : (TrigFast.S27 : ℚ) = (TrigFast.S27N : ℚ) := by exact_mod_cast hS
    rw [← this]; exact_mod_cast h1
  have h2q : (q.num : ℚ) * (TrigFast.S27N : ℚ) < (((q.num * TrigFast.S27) / (q.den : Int) + 1 : Int) : ℚ) * (q.den : ℚ) := by
    have : (TrigFast.S27 : ℚ) = (TrigFast.S27N : ℚ) := by exact_mod_cast hS
    rw [← this]; exact_mod_cast h2
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hqdQ]; exact h1q
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hqdQ]; exact h2q

theorem qTo27Nat_spec {q : Q} (hq : 0 < q.den) (hn : 0 ≤ q.num) :
    ((TrigFast.qTo27Nat q).1 : ℚ) ≤ toRat q * (TrigFast.S27N : ℚ) ∧
      toRat q * (TrigFast.S27N : ℚ) < ((TrigFast.qTo27Nat q).2 : ℚ) := by
  unfold TrigFast.qTo27Nat toRat
  have hqd_ne : q.den ≠ 0 := Nat.ne_of_gt hq
  have hbf : (q.den == 0 || decide (q.num < 0)) = false := by simp [hqd_ne, hn]
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have hqdQ : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hq
  have hcn : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg hn
  have hcnQ : ((q.num.toNat : Nat) : ℚ) = (q.num : ℚ) := by exact_mod_cast hcn
  have h1 : (((q.num.toNat * TrigFast.S27N) / q.den : Nat) : ℚ) * (q.den : ℚ) ≤
      (q.num : ℚ) * (TrigFast.S27N : ℚ) := by
    rw [← hcnQ]; exact_mod_cast Nat.div_mul_le_self (q.num.toNat * TrigFast.S27N) q.den
  have h2 : (q.num : ℚ) * (TrigFast.S27N : ℚ) <
      (((q.num.toNat * TrigFast.S27N) / q.den + 1 : Nat) : ℚ) * (q.den : ℚ) := by
    rw [← hcnQ]; exact_mod_cast nat_lt_div_add_one_mul (q.num.toNat * TrigFast.S27N) hq
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hqdQ]; exact h1
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hqdQ]; exact h2

theorem sqrt27_lowerRoot_spec {lo hi : Nat} {x : Q}
    (hx : 0 < x.den) (hxnn : 0 ≤ toRat x) (hhiB : hi ≤ 16 * TrigFast.S27N)
    (hlo : (lo : ℚ) ≤ toRat x * (TrigFast.S27N : ℚ))
    (hhi : toRat x * (TrigFast.S27N : ℚ) ≤ (hi : ℚ)) :
    let (r1, r2) := TrigFast.sqrt27Nat lo hi
    (r1 : ℚ) ≤ toRat (Trig.lowerRoot x) * (TrigFast.S27N : ℚ) ∧
      toRat (Trig.lowerRoot x) * (TrigFast.S27N : ℚ) < (r2 : ℚ) ∧
      toRat (Q.add (Trig.lowerRoot x) Interval.invRootScale) * (TrigFast.S27N : ℚ) < (r2 + 1 : ℚ) := by
  unfold TrigFast.sqrt27Nat
  dsimp only
  set S27 := TrigFast.S27N
  have hS27pos : 0 < S27 := by decide
  have hS27q : (0 : ℚ) < (S27 : ℚ) := by exact_mod_cast hS27pos
  set rs := Trig.rootScale
  have hrsPos : 0 < rs := by decide
  have hrsQ : (0 : ℚ) < (rs : ℚ) := by exact_mod_cast hrsPos
  have hxdI : (0 : Int) < (x.den : Int) := Int.natCast_pos.mpr hx
  have hxdQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hx
  have hxn : 0 ≤ x.num := (q_num_nonneg_iff hx).mpr hxnn
  set W : Nat := ((x.num * ((rs : Int) * (rs : Int))) / (x.den : Int)).toNat
  set L : Nat := Trig.lowerRootNat x.num x.den
  have hL_eq : L = Nat.sqrt W := rfl
  have hW_nn : 0 ≤ (x.num * ((rs : Int) * (rs : Int))) / (x.den : Int) :=
    Int.ediv_nonneg (mul_nonneg hxn (by positivity)) (le_of_lt hxdI)
  have hW_int : (W : Int) = (x.num * ((rs : Int) * (rs : Int))) / (x.den : Int) :=
    Int.toNat_of_nonneg hW_nn
  have hW_le : (W : ℚ) ≤ toRat x * ((rs : ℚ) * (rs : ℚ)) := by
    have h1 := Int.ediv_mul_le (x.num * ((rs : Int) * (rs : Int))) (ne_of_gt hxdI)
    rw [← hW_int] at h1
    have h1q : (W : ℚ) * (x.den : ℚ) ≤ (x.num : ℚ) * ((rs : ℚ) * (rs : ℚ)) := by exact_mod_cast h1
    unfold toRat; rw [div_mul_eq_mul_div, le_div_iff₀ hxdQ]; exact h1q
  have hW_lt : toRat x * ((rs : ℚ) * (rs : ℚ)) < (W + 1 : ℚ) := by
    have h1 := Int.lt_ediv_add_one_mul_self (x.num * ((rs : Int) * (rs : Int))) hxdI
    rw [← hW_int] at h1
    have h1q : (x.num : ℚ) * ((rs : ℚ) * (rs : ℚ)) < (W + 1 : ℚ) * (x.den : ℚ) := by exact_mod_cast h1
    unfold toRat; rw [div_mul_eq_mul_div, div_lt_iff₀ hxdQ]; exact h1q
  have htoRat_root : toRat (Trig.lowerRoot x) = (L : ℚ) / (rs : ℚ) := by
    unfold Trig.lowerRoot
    rw [toRat_mkNorm _ _ hrsPos]; rfl
  set N1 := Nat.sqrt (lo * S27)
  have hN1_sq : N1 * N1 ≤ lo * S27 := Nat.sqrt_le (lo * S27)
  have hlo_le : lo ≤ hi := by
    have : (lo : ℚ) ≤ (hi : ℚ) := le_trans hlo hhi
    exact_mod_cast this
  have hN1_ub : N1 ≤ 4 * S27 := by
    have h1 : N1 * N1 ≤ (4 * S27) * (4 * S27) := by
      calc N1 * N1 ≤ lo * S27 := hN1_sq
        _ ≤ (16 * S27) * S27 := Nat.mul_le_mul_right S27 (le_trans hlo_le hhiB)
        _ = (4 * S27) * (4 * S27) := by ring
    by_contra hlt
    have hgt : 4 * S27 < N1 := by omega
    have : (4 * S27) * (4 * S27) < N1 * N1 := Nat.mul_lt_mul'' hgt hgt
    omega
  have hN1_le_L : N1 * rs ≤ L * S27 := by
    by_cases hdiv : 512 ∣ N1
    · rcases hdiv with ⟨q, hN1_eq⟩
      set K : Nat := q * 3814697265625
      have hK_eq : K * S27 = (512 * q) * rs := by
        dsimp [K, S27, TrigFast.S27N, rs, Trig.rootScale]; ring
      have hK_sq : (K : ℚ) ^ 2 ≤ toRat x * ((rs : ℚ) * (rs : ℚ)) := by
        have h1 : ((512 * q : Nat) : ℚ) * ((512 * q : Nat) : ℚ) ≤ (lo : ℚ) * (S27 : ℚ) := by
          exact_mod_cast (hN1_eq ▸ hN1_sq)
        have h2 : (K : ℚ) ^ 2 * ((S27 : ℚ) * (S27 : ℚ)) =
            ((512 * q : Nat) : ℚ) * ((512 * q : Nat) : ℚ) * ((rs : ℚ) * (rs : ℚ)) := by
          have : (K : ℚ) * (S27 : ℚ) = ((512 * q : Nat) : ℚ) * (rs : ℚ) := by exact_mod_cast hK_eq
          linear_combination ((K : ℚ) * (S27 : ℚ) + ((512 * q : Nat) : ℚ) * (rs : ℚ)) * this
        have h3 : (K : ℚ) ^ 2 * ((S27 : ℚ) * (S27 : ℚ)) ≤ toRat x * ((rs : ℚ) * (rs : ℚ)) * ((S27 : ℚ) * (S27 : ℚ)) := by
          have hm1 : ((512 * q : Nat) : ℚ) * ((512 * q : Nat) : ℚ) * ((rs : ℚ) * (rs : ℚ)) ≤
              ((lo : ℚ) * (S27 : ℚ)) * ((rs : ℚ) * (rs : ℚ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          have hm2 : (lo : ℚ) * ((S27 : ℚ) * ((rs : ℚ) * (rs : ℚ))) ≤
              (toRat x * (S27 : ℚ)) * ((S27 : ℚ) * ((rs : ℚ) * (rs : ℚ))) :=
            mul_le_mul_of_nonneg_right hlo (by positivity)
          linarith
        exact le_of_mul_le_mul_right h3 (mul_pos hS27q hS27q)
      have hKW : K * K ≤ W := by
        have h1 : (K * K : ℚ) < (W + 1 : ℚ) := by
          have : (K * K : ℚ) = (K : ℚ) ^ 2 := by ring
          linarith
        have h2 : K * K < W + 1 := by exact_mod_cast h1
        omega
      have hKL : K ≤ L := by rw [hL_eq]; exact Nat.le_sqrt.mpr hKW
      rw [hN1_eq, ← hK_eq]
      exact Nat.mul_le_mul_right S27 hKL
    · have hndvd : ¬ (2 ^ 27 ∣ N1 * N1) := by
        intro hd
        have h26 : 2 ^ (2 * 13) ∣ N1 * N1 := dvd_trans (by decide : 2 ^ 26 ∣ 2 ^ 27) hd
        have h13 := pow_two_sq_dvd 13 N1 h26
        exact hdiv (dvd_trans (by decide : 512 ∣ 2 ^ 13) h13)
      have hS27_27 : S27 = 2 ^ 27 := by decide
      have hlt_sq : N1 * N1 < lo * S27 := by
        rcases eq_or_lt_of_le hN1_sq with heq | hlt
        · exact (hndvd (hS27_27 ▸ heq ▸ dvd_mul_left _ _)).elim
        · exact hlt
      have hsucc_sq : N1 * N1 + 1 ≤ lo * S27 := hlt_sq
      set K : Nat := (N1 * rs + S27 - 1) / S27
      have hK_ge : N1 * rs ≤ K * S27 := nat_div_ceil_ge (N1 * rs) hS27pos
      have hK_le : K * S27 < N1 * rs + S27 := nat_div_ceil_lt (N1 * rs) hS27pos
      have hbig : 2 * (4 * S27) * S27 * rs + S27 * S27 ≤ rs * rs := by decide
      have hK_sq_nat : K * K * (S27 * S27) ≤ (N1 * N1 + 1) * (rs * rs) := by
        have hK1 : K * S27 ≤ N1 * rs + S27 := by omega
        have h2ub : 2 * N1 * S27 * rs ≤ 2 * (4 * S27) * S27 * rs := by
          have : 2 * N1 ≤ 2 * (4 * S27) := Nat.mul_le_mul_left 2 hN1_ub
          exact Nat.mul_le_mul_right rs (Nat.mul_le_mul_right S27 this)
        calc K * K * (S27 * S27) = (K * S27) * (K * S27) := by ring
          _ ≤ (N1 * rs + S27) * (N1 * rs + S27) := Nat.mul_le_mul hK1 hK1
          _ = N1 * N1 * (rs * rs) + 2 * N1 * S27 * rs + S27 * S27 := by ring
          _ ≤ N1 * N1 * (rs * rs) + 2 * (4 * S27) * S27 * rs + S27 * S27 := by omega
          _ ≤ N1 * N1 * (rs * rs) + rs * rs := by omega
          _ = (N1 * N1 + 1) * (rs * rs) := by ring
      have hK_sq : (K : ℚ) ^ 2 ≤ toRat x * ((rs : ℚ) * (rs : ℚ)) := by
        have h1' : ((K * K * (S27 * S27) : Nat) : ℚ) ≤ (((N1 * N1 + 1) * (rs * rs) : Nat) : ℚ) :=
          Nat.cast_le.mpr hK_sq_nat
        have h1 : (K : ℚ) ^ 2 * ((S27 : ℚ) * (S27 : ℚ)) ≤
            ((N1 * N1 + 1 : Nat) : ℚ) * ((rs : ℚ) * (rs : ℚ)) := by
          push_cast at h1' ⊢; linear_combination h1'
        have h2 : ((N1 * N1 + 1 : Nat) : ℚ) ≤ (lo : ℚ) * (S27 : ℚ) := Nat.cast_le.mpr hsucc_sq |>.trans (by push_cast; rfl)
        have h2m : ((N1 * N1 + 1 : Nat) : ℚ) * ((rs : ℚ) * (rs : ℚ)) ≤
            ((lo : ℚ) * (S27 : ℚ)) * ((rs : ℚ) * (rs : ℚ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have hlo_m : (lo : ℚ) * ((S27 : ℚ) * ((rs : ℚ) * (rs : ℚ))) ≤
            (toRat x * (S27 : ℚ)) * ((S27 : ℚ) * ((rs : ℚ) * (rs : ℚ))) :=
          mul_le_mul_of_nonneg_right hlo (by positivity)
        have h3 : (K : ℚ) ^ 2 * ((S27 : ℚ) * (S27 : ℚ)) ≤
            toRat x * ((rs : ℚ) * (rs : ℚ)) * ((S27 : ℚ) * (S27 : ℚ)) := by linarith
        exact le_of_mul_le_mul_right h3 (mul_pos hS27q hS27q)
      have hKW : K * K ≤ W := by
        have h1 : (K * K : ℚ) < (W + 1 : ℚ) := by
          have : (K * K : ℚ) = (K : ℚ) ^ 2 := by ring
          linarith
        have h2 : K * K < W + 1 := by exact_mod_cast h1
        omega
      have hKL : K ≤ L := by rw [hL_eq]; exact Nat.le_sqrt.mpr hKW
      exact le_trans hK_ge (Nat.mul_le_mul_right S27 hKL)
  set N2 := Nat.sqrt (hi * S27) + 1
  have hN2_sq : hi * S27 < N2 * N2 := by
    have := Nat.lt_succ_sqrt (hi * S27)
    dsimp [N2]; omega
  have hL_lt_N2 : L * S27 < N2 * rs := by
    have hL_sq : L * L ≤ W := Nat.sqrt_le W
    have h1 : ((L * S27 : Nat) : ℚ) * ((L * S27 : Nat) : ℚ) ≤ ((N2 * rs : Nat) : ℚ) * ((N2 * rs : Nat) : ℚ) - 1 := by
      have hLW : (L : ℚ) * (L : ℚ) ≤ toRat x * ((rs : ℚ) * (rs : ℚ)) := by
        have : (L * L : ℚ) ≤ (W : ℚ) := by exact_mod_cast hL_sq
        linarith
      have hN2q : (hi : ℚ) * (S27 : ℚ) + 1 ≤ (N2 : ℚ) * (N2 : ℚ) := by
        have : hi * S27 + 1 ≤ N2 * N2 := hN2_sq
        exact_mod_cast this
      have hrs2 : (1 : ℚ) ≤ (rs : ℚ) * (rs : ℚ) := by norm_num [rs, Trig.rootScale]
      have hm1 := mul_le_mul_of_nonneg_right hLW (by positivity : (0 : ℚ) ≤ (S27 : ℚ) * (S27 : ℚ))
      have hm2 := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℚ) ≤ (S27 : ℚ) * ((rs : ℚ) * (rs : ℚ)))
      have hm3 := mul_le_mul_of_nonneg_right hN2q (by positivity : (0 : ℚ) ≤ (rs : ℚ) * (rs : ℚ))
      have heqL : ((L * S27 : Nat) : ℚ) * ((L * S27 : Nat) : ℚ) = ((L : ℚ) * (L : ℚ)) * ((S27 : ℚ) * (S27 : ℚ)) := by
        push_cast; ring
      have heqMid1 : toRat x * ((rs : ℚ) * (rs : ℚ)) * ((S27 : ℚ) * (S27 : ℚ)) =
          (toRat x * (S27 : ℚ)) * ((S27 : ℚ) * ((rs : ℚ) * (rs : ℚ))) := by ring
      have heqMid2 : (hi : ℚ) * ((S27 : ℚ) * ((rs : ℚ) * (rs : ℚ))) + ((rs : ℚ) * (rs : ℚ)) =
          ((hi : ℚ) * (S27 : ℚ) + 1) * ((rs : ℚ) * (rs : ℚ)) := by ring
      have heqR : ((N2 * rs : Nat) : ℚ) * ((N2 * rs : Nat) : ℚ) = ((N2 : ℚ) * (N2 : ℚ)) * ((rs : ℚ) * (rs : ℚ)) := by
        push_cast; ring
      linarith only [hrs2, hm1, hm2, hm3, heqL, heqMid1, heqMid2, heqR]
    have h2 : (L * S27) * (L * S27) < (N2 * rs) * (N2 * rs) := by
      have : ((L * S27 : Nat) : ℚ) * ((L * S27 : Nat) : ℚ) < ((N2 * rs : Nat) : ℚ) * ((N2 * rs : Nat) : ℚ) := by
        linarith
      exact_mod_cast this
    by_contra hge
    have : (N2 * rs) * (N2 * rs) ≤ (L * S27) * (L * S27) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpart1 : (N1 : ℚ) ≤ toRat (Trig.lowerRoot x) * (S27 : ℚ) := by
    rw [htoRat_root, div_mul_eq_mul_div, le_div_iff₀ hrsQ]
    exact_mod_cast hN1_le_L
  have hpart2 : toRat (Trig.lowerRoot x) * (S27 : ℚ) < (N2 : ℚ) := by
    rw [htoRat_root, div_mul_eq_mul_div, div_lt_iff₀ hrsQ]
    exact_mod_cast hL_lt_N2
  have hpart3 : toRat (Q.add (Trig.lowerRoot x) Interval.invRootScale) * (S27 : ℚ) < (N2 + 1 : ℚ) := by
    rw [toRat_add (lowerRoot_den_pos x) (by decide : 0 < Interval.invRootScale.den)]
    have hinv : toRat Interval.invRootScale * (S27 : ℚ) < 1 := by
      norm_num [toRat, Interval.invRootScale, S27, TrigFast.S27N]
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

private theorem taylorCos27Aux_sound {xNum : Int} {xDen aLo aHi : Nat}
    (hxPos : 0 < xNum) (hxDen : 0 < xDen)
    (haLo : (aLo : ℚ) * (xDen : ℚ) ≤ (xNum : ℚ) * (TrigFast.S27N : ℚ))
    (haHi : (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ) * (xDen : ℚ)) :
    let x2Lo : Nat := (aLo * aLo) / TrigFast.S27N
    let x2Hi : Nat := (aHi * aHi) / TrigFast.S27N + 1
    ∀ n : Nat,
      let (mLo, mHi, sLo, sHi) := TrigFast.taylorCos27Aux x2Lo x2Hi n
      let (term, sum, den) := Trig.integerTaylor false xNum xDen n
      mLo ≤ mHi ∧
      (mLo : ℚ) * (den : ℚ) ≤ (|term| : ℚ) * (TrigFast.S27N : ℚ) ∧
      (|term| : ℚ) * (TrigFast.S27N : ℚ) ≤ (mHi : ℚ) * (den : ℚ) ∧
      (sLo : ℚ) * (den : ℚ) ≤ (sum : ℚ) * (TrigFast.S27N : ℚ) ∧
      (sum : ℚ) * (TrigFast.S27N : ℚ) ≤ (sHi : ℚ) * (den : ℚ) := by
  intro x2Lo x2Hi n
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have hxdQ : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hxDen
  have hx2Lo_le : (x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) ≤ (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ) := by
    have h1 : (x2Lo : ℚ) * (TrigFast.S27N : ℚ) ≤ (aLo : ℚ) * (aLo : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aLo * aLo) TrigFast.S27N
    have h2 : (aLo : ℚ) * (aLo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) ≤
        ((xNum : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (TrigFast.S27N : ℚ)) := by
      have hm := mul_le_mul haLo haLo (by positivity) (by positivity)
      linarith
    have h3 : (x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) * (TrigFast.S27N : ℚ) ≤
        ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
      linarith
    exact le_of_mul_le_mul_right h3 hS27q
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
    have h1 : (aHi : ℚ) * (aHi : ℚ) ≤ (x2Hi : ℚ) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast le_of_lt (nat_lt_div_add_one_mul (aHi * aHi) hS27pos)
    have h2 : ((xNum : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (TrigFast.S27N : ℚ)) ≤
        (aHi : ℚ) * (aHi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
      have hm := mul_le_mul haHi haHi (by positivity) (by positivity)
      linarith
    have h3 : ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) ≤
        ((x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) * (TrigFast.S27N : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
      linarith
    exact le_of_mul_le_mul_right h3 hS27q
  have hx2LeHi : x2Lo ≤ x2Hi := by
    have haLe : aLo ≤ aHi := by
      have : (aLo : ℚ) * (xDen : ℚ) ≤ (aHi : ℚ) * (xDen : ℚ) := le_trans haLo haHi
      exact_mod_cast le_of_mul_le_mul_right this hxdQ
    have : x2Lo * TrigFast.S27N ≤ x2Hi * TrigFast.S27N := by
      have h1 := Nat.div_mul_le_self (aLo * aLo) TrigFast.S27N
      have h2 := le_of_lt (nat_lt_div_add_one_mul (aHi * aHi) hS27pos)
      have h3 : aLo * aLo ≤ aHi * aHi := Nat.mul_le_mul haLe haLe
      dsimp [x2Lo, x2Hi]; omega
    exact Nat.le_of_mul_le_mul_right this hS27pos
  induction n with
  | zero =>
    unfold TrigFast.taylorCos27Aux Trig.integerTaylor
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul, mul_one, abs_one]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _, le_refl _⟩
  | succ n ih =>
    obtain ⟨hmle, htLo, htHi, hsLo, hsHi⟩ := ih
    set stA := TrigFast.taylorCos27Aux x2Lo x2Hi n
    set stT := Trig.integerTaylor false xNum xDen n
    set mLo := stA.1; set mHi := stA.2.1; set sLo := stA.2.2.1; set sHi := stA.2.2.2
    set term := stT.1; set sum := stT.2.1; set den := stT.2.2
    have hdenPos : 0 < den := integerTaylor_den_pos false xNum xDen hxDen n
    have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hdenPos
    set fac : Nat := (2 * n + 1) * (2 * n + 2)
    have hfacPos : 0 < fac := by positivity
    have hfacEq : Trig.taylorFactor false n = fac := by unfold Trig.taylorFactor; simp [fac]
    set denN : Nat := TrigFast.S27N * fac
    have hdenNpos : 0 < denN := mul_pos hS27pos hfacPos
    set nmLo := (mLo * x2Lo) / denN
    set nmHi := (mHi * x2Hi + denN - 1) / denN
    have hnm_le : nmLo ≤ nmHi := by
      have h1 : nmLo * denN ≤ mLo * x2Lo := Nat.div_mul_le_self (mLo * x2Lo) denN
      have h2 : mHi * x2Hi ≤ nmHi * denN := nat_div_ceil_ge (mHi * x2Hi) hdenNpos
      have hm : mLo * x2Lo ≤ mHi * x2Hi := Nat.mul_le_mul hmle hx2LeHi
      exact Nat.le_of_mul_le_mul_right (le_trans h1 (le_trans hm h2)) hdenNpos
    have hfactorPos : 0 < xDen * xDen * fac := mul_pos (mul_pos hxDen hxDen) hfacPos
    have hfactorQ : (0 : ℚ) < ((xDen * xDen * fac : Nat) : ℚ) := by exact_mod_cast hfactorPos
    have hnmLo_q : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) ≤
        (|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ) := by
      have h1 : (nmLo : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ)) ≤ (mLo : ℚ) * (x2Lo : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self (mLo * x2Lo) denN
      have hm2 : (nmLo : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
          ((mLo : ℚ) * (x2Lo : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hm3 : ((mLo : ℚ) * (den : ℚ)) * ((x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
          ((|term| : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) :=
        mul_le_mul htLo hx2Lo_le (by positivity) (by positivity)
      have hm4 : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S27N : ℚ) ≤
          ((|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by
        push_cast; linarith
      exact le_of_mul_le_mul_right hm4 hS27q
    have hnmHi_q : (|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ) ≤
        (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) := by
      have h1 : (mHi : ℚ) * (x2Hi : ℚ) ≤ (nmHi : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ)) := by
        exact_mod_cast nat_div_ceil_ge (mHi * x2Hi) hdenNpos
      have hm2 : ((mHi : ℚ) * (x2Hi : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
          ((nmHi : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hm3 : ((|term| : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) ≤
          ((mHi : ℚ) * (den : ℚ)) * ((x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
        mul_le_mul htHi hx2Hi_ge (by positivity) (by positivity)
      have hm4 : ((|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) ≤
          (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S27N : ℚ) := by
        push_cast; linarith
      exact le_of_mul_le_mul_right hm4 hS27q
    rw [integerTaylor_succ]
    conv_lhs => unfold TrigFast.taylorCos27Aux
    dsimp only
    rw [hfacEq]
    have hnextAbs : |((-term * (xNum * xNum) : Int) : ℚ)| =
        |(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) := by
      push_cast
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (a := (xNum : ℚ)) (by exact_mod_cast le_of_lt hxPos)]
    have hdenSucc : ((den * ((xDen : Int) * (xDen : Int) * (fac : Int)) : Int) : ℚ) =
        (den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ) := by push_cast; ring
    have hntLo' : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) ≤
        |((-term * (xNum * xNum) : Int) : ℚ)| * (TrigFast.S27N : ℚ) := by
      rw [hnextAbs]; exact hnmLo_q
    have hntHi' : |((-term * (xNum * xNum) : Int) : ℚ)| * (TrigFast.S27N : ℚ) ≤
        (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) := by
      rw [hnextAbs]; exact hnmHi_q
    have hsgn := itTermQ_sign false (le_of_lt hxPos) hxDen n
    have hnextSign_eq : (if n % 2 = 0 then |(term : ℚ)| else -|(term : ℚ)|) = (term : ℚ) := by
      by_cases hp : n % 2 = 0
      · simp only [hp, ↓reduceIte]
        have hpos : 0 ≤ term := by
          unfold itTermQ at hsgn; simp only [hp, ↓reduceIte] at hsgn
          exact_mod_cast (div_nonneg_iff.mp hsgn).elim (fun h => h.1) (fun h => by linarith [hdenQ, h.2])
        rw [abs_of_nonneg (by exact_mod_cast hpos)]
      · simp only [hp, ↓reduceIte]
        have hneg : term ≤ 0 := by
          unfold itTermQ at hsgn; simp only [hp, ↓reduceIte] at hsgn
          exact_mod_cast (div_nonpos_iff.mp hsgn).elim (fun h => by linarith [hdenQ, h.2]) (fun h => h.1)
        rw [abs_of_nonpos (by exact_mod_cast hneg)]; ring
    have hfxQ : ((xDen * xDen * fac : Nat) : ℚ) = (xDen : ℚ) * (xDen : ℚ) * (fac : ℚ) := by
      push_cast; rfl
    have hnsQ : ((sum * ((xDen : Int) * (xDen : Int) * (fac : Int)) + -term * (xNum * xNum) : Int) : ℚ) =
        (sum : ℚ) * ((xDen * xDen * fac : Nat) : ℚ) - (term : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) := by
      push_cast; rw [← hfxQ]; ring
    by_cases hpar : n % 2 = 0
    · simp only [beq_iff_eq, hpar, ↓reduceIte]
      have hterm_nn : |(term : ℚ)| = (term : ℚ) := by simpa [hpar] using hnextSign_eq
      refine ⟨hnm_le, ?_, ?_, ?_, ?_⟩
      · rw [hdenSucc]; exact hntLo'
      · rw [hdenSucc]; exact hntHi'
      · have hsLoM := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
        have hsubQ : ((sLo - (nmHi : Int) : Int) : ℚ) = (sLo : ℚ) - (nmHi : ℚ) := by push_cast; rfl
        rw [hdenSucc, hsubQ, hnsQ]
        rw [hterm_nn] at hnmHi_q
        linarith only [hsLoM, hnmHi_q]
      · have hsHiM := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
        have hsubQ : ((sHi - (nmLo : Int) : Int) : ℚ) = (sHi : ℚ) - (nmLo : ℚ) := by push_cast; rfl
        rw [hdenSucc, hsubQ, hnsQ]
        rw [hterm_nn] at hnmLo_q
        linarith only [hsHiM, hnmLo_q]
    · have hbe : (n % 2 == 0) = false := by simp [hpar]
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hterm_np : |(term : ℚ)| = -(term : ℚ) := by
        have := hnextSign_eq; simp only [hpar, ↓reduceIte] at this; linarith
      refine ⟨hnm_le, ?_, ?_, ?_, ?_⟩
      · rw [hdenSucc]; exact hntLo'
      · rw [hdenSucc]; exact hntHi'
      · have hsLoM := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
        have haddQ : ((sLo + (nmLo : Int) : Int) : ℚ) = (sLo : ℚ) + (nmLo : ℚ) := by push_cast; rfl
        rw [hdenSucc, haddQ, hnsQ]
        rw [hterm_np] at hnmLo_q
        linarith only [hsLoM, hnmLo_q]
      · have hsHiM := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
        have haddQ : ((sHi + (nmHi : Int) : Int) : ℚ) = (sHi : ℚ) + (nmHi : ℚ) := by push_cast; rfl
        rw [hdenSucc, haddQ, hnsQ]
        rw [hterm_np] at hnmHi_q
        linarith only [hsHiM, hnmHi_q]

private theorem taylorSin27Aux_sound {xNum : Int} {xDen aLo aHi : Nat}
    (hxNn : 0 ≤ xNum) (hxDen : 0 < xDen)
    (haLo : (aLo : ℚ) * (xDen : ℚ) ≤ (xNum : ℚ) * (TrigFast.S27N : ℚ))
    (haHi : (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ) * (xDen : ℚ)) :
    let x2Lo : Nat := (aLo * aLo) / TrigFast.S27N
    let x2Hi : Nat := (aHi * aHi) / TrigFast.S27N + 1
    ∀ n : Nat,
      let (mLo, mHi, sLo, sHi) := TrigFast.taylorSin27Aux aLo aHi x2Lo x2Hi n
      let (term, sum, den) := Trig.integerTaylor true xNum xDen n
      mLo ≤ mHi ∧
      (mLo : ℚ) * (den : ℚ) ≤ (|term| : ℚ) * (TrigFast.S27N : ℚ) ∧
      (|term| : ℚ) * (TrigFast.S27N : ℚ) ≤ (mHi : ℚ) * (den : ℚ) ∧
      (sLo : ℚ) * (den : ℚ) ≤ (sum : ℚ) * (TrigFast.S27N : ℚ) ∧
      (sum : ℚ) * (TrigFast.S27N : ℚ) ≤ (sHi : ℚ) * (den : ℚ) := by
  intro x2Lo x2Hi n
  have hS27pos : 0 < TrigFast.S27N := s27N_pos
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have hxdQ : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hxDen
  have haLe : aLo ≤ aHi := by
    have : (aLo : ℚ) * (xDen : ℚ) ≤ (aHi : ℚ) * (xDen : ℚ) := le_trans haLo haHi
    exact_mod_cast le_of_mul_le_mul_right this hxdQ
  have hx2Lo_le : (x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) ≤ (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ) := by
    have h1 : (x2Lo : ℚ) * (TrigFast.S27N : ℚ) ≤ (aLo : ℚ) * (aLo : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aLo * aLo) TrigFast.S27N
    have h2 : (aLo : ℚ) * (aLo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) ≤
        ((xNum : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (TrigFast.S27N : ℚ)) := by
      have hm := mul_le_mul haLo haLo (by positivity) (by positivity)
      linarith
    have h3 : (x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) * (TrigFast.S27N : ℚ) ≤
        ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
      linarith
    exact le_of_mul_le_mul_right h3 hS27q
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
    have h1 : (aHi : ℚ) * (aHi : ℚ) ≤ (x2Hi : ℚ) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast le_of_lt (nat_lt_div_add_one_mul (aHi * aHi) hS27pos)
    have h2 : ((xNum : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (TrigFast.S27N : ℚ)) ≤
        (aHi : ℚ) * (aHi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
      have hm := mul_le_mul haHi haHi (by positivity) (by positivity)
      linarith
    have h3 : ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) ≤
        ((x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) * (TrigFast.S27N : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
      linarith
    exact le_of_mul_le_mul_right h3 hS27q
  have hx2LeHi : x2Lo ≤ x2Hi := by
    have : x2Lo * TrigFast.S27N ≤ x2Hi * TrigFast.S27N := by
      have h1 := Nat.div_mul_le_self (aLo * aLo) TrigFast.S27N
      have h2 := le_of_lt (nat_lt_div_add_one_mul (aHi * aHi) hS27pos)
      have h3 : aLo * aLo ≤ aHi * aHi := Nat.mul_le_mul haLe haLe
      dsimp [x2Lo, x2Hi]; omega
    exact Nat.le_of_mul_le_mul_right this hS27pos
  induction n with
  | zero =>
    unfold TrigFast.taylorSin27Aux Trig.integerTaylor
    simp only [↓reduceIte]
    have habs : |(xNum : ℚ)| = (xNum : ℚ) := abs_of_nonneg (by exact_mod_cast hxNn)
    push_cast
    rw [habs]
    exact ⟨haLe, haLo, haHi, haLo, haHi⟩
  | succ n ih =>
    obtain ⟨hmle, htLo, htHi, hsLo, hsHi⟩ := ih
    set stA := TrigFast.taylorSin27Aux aLo aHi x2Lo x2Hi n
    set stT := Trig.integerTaylor true xNum xDen n
    set mLo := stA.1; set mHi := stA.2.1; set sLo := stA.2.2.1; set sHi := stA.2.2.2
    set term := stT.1; set sum := stT.2.1; set den := stT.2.2
    have hdenPos : 0 < den := integerTaylor_den_pos true xNum xDen hxDen n
    have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hdenPos
    set fac : Nat := (2 * n + 2) * (2 * n + 3)
    have hfacPos : 0 < fac := by positivity
    have hfacEq : Trig.taylorFactor true n = fac := by unfold Trig.taylorFactor; simp [fac]
    set denN : Nat := TrigFast.S27N * fac
    have hdenNpos : 0 < denN := mul_pos hS27pos hfacPos
    set nmLo := (mLo * x2Lo) / denN
    set nmHi := (mHi * x2Hi + denN - 1) / denN
    have hnm_le : nmLo ≤ nmHi := by
      have h1 : nmLo * denN ≤ mLo * x2Lo := Nat.div_mul_le_self (mLo * x2Lo) denN
      have h2 : mHi * x2Hi ≤ nmHi * denN := nat_div_ceil_ge (mHi * x2Hi) hdenNpos
      have hm : mLo * x2Lo ≤ mHi * x2Hi := Nat.mul_le_mul hmle hx2LeHi
      exact Nat.le_of_mul_le_mul_right (le_trans h1 (le_trans hm h2)) hdenNpos
    have hfactorPos : 0 < xDen * xDen * fac := mul_pos (mul_pos hxDen hxDen) hfacPos
    have hfactorQ : (0 : ℚ) < ((xDen * xDen * fac : Nat) : ℚ) := by exact_mod_cast hfactorPos
    have hnmLo_q : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) ≤
        (|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ) := by
      have h1 : (nmLo : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ)) ≤ (mLo : ℚ) * (x2Lo : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self (mLo * x2Lo) denN
      have hm2 : (nmLo : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
          ((mLo : ℚ) * (x2Lo : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hm3 : ((mLo : ℚ) * (den : ℚ)) * ((x2Lo : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
          ((|term| : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) :=
        mul_le_mul htLo hx2Lo_le (by positivity) (by positivity)
      have hm4 : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S27N : ℚ) ≤
          ((|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by
        push_cast; linarith
      exact le_of_mul_le_mul_right hm4 hS27q
    have hnmHi_q : (|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ) ≤
        (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) := by
      have h1 : (mHi : ℚ) * (x2Hi : ℚ) ≤ (nmHi : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ)) := by
        exact_mod_cast nat_div_ceil_ge (mHi * x2Hi) hdenNpos
      have hm2 : ((mHi : ℚ) * (x2Hi : ℚ)) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) ≤
          ((nmHi : ℚ) * ((TrigFast.S27N : ℚ) * (fac : ℚ))) * ((den : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hm3 : ((|term| : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ)) ≤
          ((mHi : ℚ) * (den : ℚ)) * ((x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ))) :=
        mul_le_mul htHi hx2Hi_ge (by positivity) (by positivity)
      have hm4 : ((|term| : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) ≤
          (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) * (TrigFast.S27N : ℚ) := by
        push_cast; linarith
      exact le_of_mul_le_mul_right hm4 hS27q
    rw [integerTaylor_succ]
    conv_lhs => unfold TrigFast.taylorSin27Aux
    dsimp only
    rw [hfacEq]
    have hnextAbs : |((-term * (xNum * xNum) : Int) : ℚ)| =
        |(term : ℚ)| * ((xNum : ℚ) * (xNum : ℚ)) := by
      push_cast
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (a := (xNum : ℚ)) (by exact_mod_cast hxNn)]
    have hdenSucc : ((den * ((xDen : Int) * (xDen : Int) * (fac : Int)) : Int) : ℚ) =
        (den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ) := by push_cast; ring
    have hntLo' : (nmLo : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) ≤
        |((-term * (xNum * xNum) : Int) : ℚ)| * (TrigFast.S27N : ℚ) := by
      rw [hnextAbs]; exact hnmLo_q
    have hntHi' : |((-term * (xNum * xNum) : Int) : ℚ)| * (TrigFast.S27N : ℚ) ≤
        (nmHi : ℚ) * ((den : ℚ) * ((xDen * xDen * fac : Nat) : ℚ)) := by
      rw [hnextAbs]; exact hnmHi_q
    have hsgn := itTermQ_sign true hxNn hxDen n
    have hnextSign_eq : (if n % 2 = 0 then |(term : ℚ)| else -|(term : ℚ)|) = (term : ℚ) := by
      by_cases hp : n % 2 = 0
      · simp only [hp, ↓reduceIte]
        have hpos : 0 ≤ term := by
          unfold itTermQ at hsgn; simp only [hp, ↓reduceIte] at hsgn
          exact_mod_cast (div_nonneg_iff.mp hsgn).elim (fun h => h.1) (fun h => by linarith [hdenQ, h.2])
        rw [abs_of_nonneg (by exact_mod_cast hpos)]
      · simp only [hp, ↓reduceIte]
        have hneg : term ≤ 0 := by
          unfold itTermQ at hsgn; simp only [hp, ↓reduceIte] at hsgn
          exact_mod_cast (div_nonpos_iff.mp hsgn).elim (fun h => by linarith [hdenQ, h.2]) (fun h => h.1)
        rw [abs_of_nonpos (by exact_mod_cast hneg)]; ring
    have hfxQ : ((xDen * xDen * fac : Nat) : ℚ) = (xDen : ℚ) * (xDen : ℚ) * (fac : ℚ) := by
      push_cast; rfl
    have hnsQ : ((sum * ((xDen : Int) * (xDen : Int) * (fac : Int)) + -term * (xNum * xNum) : Int) : ℚ) =
        (sum : ℚ) * ((xDen * xDen * fac : Nat) : ℚ) - (term : ℚ) * ((xNum : ℚ) * (xNum : ℚ)) := by
      push_cast; rw [← hfxQ]; ring
    by_cases hpar : n % 2 = 0
    · simp only [beq_iff_eq, hpar, ↓reduceIte]
      have hterm_nn : |(term : ℚ)| = (term : ℚ) := by simpa [hpar] using hnextSign_eq
      refine ⟨hnm_le, ?_, ?_, ?_, ?_⟩
      · rw [hdenSucc]; exact hntLo'
      · rw [hdenSucc]; exact hntHi'
      · have hsLoM := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
        have hsubQ : ((sLo - (nmHi : Int) : Int) : ℚ) = (sLo : ℚ) - (nmHi : ℚ) := by push_cast; rfl
        rw [hdenSucc, hsubQ, hnsQ]
        rw [hterm_nn] at hnmHi_q
        linarith only [hsLoM, hnmHi_q]
      · have hsHiM := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
        have hsubQ : ((sHi - (nmLo : Int) : Int) : ℚ) = (sHi : ℚ) - (nmLo : ℚ) := by push_cast; rfl
        rw [hdenSucc, hsubQ, hnsQ]
        rw [hterm_nn] at hnmLo_q
        linarith only [hsHiM, hnmLo_q]
    · have hbe : (n % 2 == 0) = false := by simp [hpar]
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hterm_np : |(term : ℚ)| = -(term : ℚ) := by
        have := hnextSign_eq; simp only [hpar, ↓reduceIte] at this; linarith
      refine ⟨hnm_le, ?_, ?_, ?_, ?_⟩
      · rw [hdenSucc]; exact hntLo'
      · rw [hdenSucc]; exact hntHi'
      · have hsLoM := mul_le_mul_of_nonneg_right hsLo (le_of_lt hfactorQ)
        have haddQ : ((sLo + (nmLo : Int) : Int) : ℚ) = (sLo : ℚ) + (nmLo : ℚ) := by push_cast; rfl
        rw [hdenSucc, haddQ, hnsQ]
        rw [hterm_np] at hnmLo_q
        linarith only [hsLoM, hnmLo_q]
      · have hsHiM := mul_le_mul_of_nonneg_right hsHi (le_of_lt hfactorQ)
        have haddQ : ((sHi + (nmHi : Int) : Int) : ℚ) = (sHi : ℚ) + (nmHi : ℚ) := by push_cast; rfl
        rw [hdenSucc, haddQ, hnsQ]
        rw [hterm_np] at hnmHi_q
        linarith only [hsHiM, hnmHi_q]

theorem cos10Int27_spec {xNum : Int} {xDen aLo aHi : Nat}
    (hxPos : 0 < xNum) (hxDen : 0 < xDen)
    (haLo : (aLo : ℚ) * (xDen : ℚ) ≤ (xNum : ℚ) * (TrigFast.S27N : ℚ))
    (haHi : (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ) * (xDen : ℚ)) :
    let (sLo, sHi) := TrigFast.cos10Int27 aLo aHi
    (sLo : ℚ) ≤ itSumQ false xNum xDen 10 * (TrigFast.S27N : ℚ) ∧
      itSumQ false xNum xDen 10 * (TrigFast.S27N : ℚ) ≤ (sHi : ℚ) := by
  have h10 := taylorCos27Aux_sound hxPos hxDen haLo haHi 10
  dsimp only at h10
  unfold TrigFast.cos10Int27 itSumQ
  dsimp only
  have hdenPos : 0 < (Trig.integerTaylor false xNum xDen 10).2.2 := integerTaylor_den_pos false xNum xDen hxDen 10
  have hdenQ : (0 : ℚ) < ((Trig.integerTaylor false xNum xDen 10).2.2 : ℚ) := by exact_mod_cast hdenPos
  have h1 : ((TrigFast.taylorCos27Aux ((aLo * aLo) / TrigFast.S27N) ((aHi * aHi) / TrigFast.S27N + 1) 10).2.2.1 : ℚ) ≤
      ((Trig.integerTaylor false xNum xDen 10).2.1 : ℚ) / ((Trig.integerTaylor false xNum xDen 10).2.2 : ℚ) * (TrigFast.S27N : ℚ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenQ]; exact h10.2.2.2.1
  have h2 : ((Trig.integerTaylor false xNum xDen 10).2.1 : ℚ) / ((Trig.integerTaylor false xNum xDen 10).2.2 : ℚ) * (TrigFast.S27N : ℚ) ≤
      ((TrigFast.taylorCos27Aux ((aLo * aLo) / TrigFast.S27N) ((aHi * aHi) / TrigFast.S27N + 1) 10).2.2.2 : ℚ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenQ]; exact h10.2.2.2.2
  exact ⟨h1, h2⟩

theorem cos24Int27_spec {xNum : Int} {xDen aLo aHi : Nat}
    (hxPos : 0 < xNum) (hxDen : 0 < xDen) (hx3 : xNum ≤ 3 * (xDen : Int))
    (haLo : (aLo : ℚ) * (xDen : ℚ) ≤ (xNum : ℚ) * (TrigFast.S27N : ℚ))
    (haHi : (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ) * (xDen : ℚ)) :
    let (sLo, sHi) := TrigFast.cos24Int27 aLo aHi
    (sLo : ℚ) ≤ itSumQ false xNum xDen 24 * (TrigFast.S27N : ℚ) ∧
      itSumQ false xNum xDen 24 * (TrigFast.S27N : ℚ) ≤ (sHi : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have hxdQ : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hxDen
  have h10 := taylorCos27Aux_sound hxPos hxDen haLo haHi 10
  dsimp only at h10
  obtain ⟨hmle, htLo, htHi, hsLo, hsHi⟩ := h10
  set x2Lo := (aLo * aLo) / TrigFast.S27N
  set x2Hi := (aHi * aHi) / TrigFast.S27N + 1
  set stA := TrigFast.taylorCos27Aux x2Lo x2Hi 10
  set stT := Trig.integerTaylor false xNum xDen 10
  have hden10pos : 0 < stT.2.2 := integerTaylor_den_pos false xNum xDen hxDen 10
  have hden10Q : (0 : ℚ) < (stT.2.2 : ℚ) := by exact_mod_cast hden10pos
  set nmHi11 := (stA.2.1 * x2Hi + TrigFast.S27N * 462 - 1) / (TrigFast.S27N * 462)
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
    have h1 : (aHi : ℚ) * (aHi : ℚ) ≤ (x2Hi : ℚ) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast le_of_lt (nat_lt_div_add_one_mul (aHi * aHi) hS27pos)
    have h2 : ((xNum : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (TrigFast.S27N : ℚ)) ≤
        (aHi : ℚ) * (aHi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
      have hm := mul_le_mul haHi haHi (by positivity) (by positivity)
      linarith
    have hm3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
    exact le_of_mul_le_mul_right (by linarith) hS27q
  have h11_ge : -itTermQ false xNum xDen 11 ≤ (nmHi11 : ℚ) / (TrigFast.S27N : ℚ) := by
    rw [itTermQ_succ false xNum hxDen 10]
    have hfac10 : (Trig.taylorFactor false 10 : ℚ) = 462 := by unfold Trig.taylorFactor; simp
    rw [hfac10, neg_mul, neg_div, neg_neg]
    have hsgn10 := itTermQ_sign false (le_of_lt hxPos) hxDen 10
    simp only [show 10 % 2 = 0 by decide, ↓reduceIte] at hsgn10
    have ht10_nn : 0 ≤ stT.1 := by
      unfold itTermQ at hsgn10
      exact_mod_cast (div_nonneg_iff.mp hsgn10).elim (fun h => h.1) (fun h => by linarith [hden10Q, h.2])
    have ht10_abs : |(stT.1 : ℚ)| = (stT.1 : ℚ) := abs_of_nonneg (by exact_mod_cast ht10_nn)
    have ht10_le : itTermQ false xNum xDen 10 ≤ (stA.2.1 : ℚ) / (TrigFast.S27N : ℚ) := by
      unfold itTermQ; rw [div_le_div_iff₀ hden10Q hS27q]; simpa [ht10_abs] using htHi
    have hxq2_le : ((xNum : ℚ) / (xDen : ℚ)) ^ 2 ≤ (x2Hi : ℚ) / (TrigFast.S27N : ℚ) := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hxdQ 2) hS27q]
      simpa [sq] using hx2Hi_ge
    have hmul_hi : (stA.2.1 : ℚ) * (x2Hi : ℚ) ≤ (nmHi11 : ℚ) * ((TrigFast.S27N : ℚ) * 462) := by
      exact_mod_cast nat_div_ceil_ge (stA.2.1 * x2Hi) (mul_pos hS27pos (by decide : 0 < 462))
    have hm1 : itTermQ false xNum xDen 10 * ((xNum : ℚ) / (xDen : ℚ)) ^ 2 ≤
        ((stA.2.1 : ℚ) / (TrigFast.S27N : ℚ)) * ((x2Hi : ℚ) / (TrigFast.S27N : ℚ)) :=
      mul_le_mul ht10_le hxq2_le (sq_nonneg _) (by positivity)
    have hm2 : ((stA.2.1 : ℚ) / (TrigFast.S27N : ℚ)) * ((x2Hi : ℚ) / (TrigFast.S27N : ℚ)) / 462 =
        ((stA.2.1 : ℚ) * (x2Hi : ℚ)) / ((TrigFast.S27N : ℚ) * (TrigFast.S27N : ℚ) * 462) := by ring
    have hm3 : ((stA.2.1 : ℚ) * (x2Hi : ℚ)) / ((TrigFast.S27N : ℚ) * (TrigFast.S27N : ℚ) * 462) ≤
        (nmHi11 : ℚ) / (TrigFast.S27N : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) hS27q]
      have := mul_le_mul_of_nonneg_right hmul_hi (le_of_lt hS27q)
      linarith
    have hm4 := div_le_div_of_nonneg_right hm1 (by norm_num : (0 : ℚ) ≤ 462)
    linarith
  have hbt := itSumQ_between false hxDen (le_of_lt hxPos) hx3 (m := 10) (j := 7) (by decide) (by decide)
  rw [show 10 + 2 * 7 = 24 by decide] at hbt
  have hs11 := itSumQ_succ false xNum hxDen 10
  have hs10_lo : (stA.2.2.1 : ℚ) / (TrigFast.S27N : ℚ) ≤ itSumQ false xNum xDen 10 := by
    unfold itSumQ; rw [div_le_div_iff₀ hS27q hden10Q]; exact hsLo
  have hs10_hi : itSumQ false xNum xDen 10 ≤ (stA.2.2.2 : ℚ) / (TrigFast.S27N : ℚ) := by
    unfold itSumQ; rw [div_le_div_iff₀ hden10Q hS27q]; exact hsHi
  unfold TrigFast.cos24Int27
  dsimp only
  push_cast
  constructor
  · have hlo' : ((stA.2.2.1 : ℚ) - (nmHi11 : ℚ)) / (TrigFast.S27N : ℚ) ≤ itSumQ false xNum xDen 24 := by
      rw [sub_div]; linarith only [hbt.1, hs11, h11_ge, hs10_lo]
    exact (div_le_iff₀ hS27q).mp hlo'
  · have hhi' : itSumQ false xNum xDen 24 ≤ (stA.2.2.2 : ℚ) / (TrigFast.S27N : ℚ) := le_trans hbt.2 hs10_hi
    exact (le_div_iff₀ hS27q).mp hhi'

theorem sin24Int27_spec {xNum : Int} {xDen aLo aHi : Nat}
    (hxNn : 0 ≤ xNum) (hxDen : 0 < xDen) (hx3 : xNum ≤ 3 * (xDen : Int)) (haHiPos : 0 < aHi)
    (haLo : (aLo : ℚ) * (xDen : ℚ) ≤ (xNum : ℚ) * (TrigFast.S27N : ℚ))
    (haHi : (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ) * (xDen : ℚ)) :
    let (sLo, sHi) := TrigFast.sin24Int27 aLo aHi
    (sLo : ℚ) ≤ itSumQ true xNum xDen 24 * (TrigFast.S27N : ℚ) ∧
      itSumQ true xNum xDen 24 * (TrigFast.S27N : ℚ) ≤ (sHi : ℚ) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have hxdQ : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hxDen
  have haHine : aHi ≠ 0 := Nat.ne_of_gt haHiPos
  have haHibe : (aHi == 0) = false := by simp [haHine]
  have h10 := taylorSin27Aux_sound hxNn hxDen haLo haHi 10
  dsimp only at h10
  obtain ⟨hmle, htLo, htHi, hsLo, hsHi⟩ := h10
  set x2Lo := (aLo * aLo) / TrigFast.S27N
  set x2Hi := (aHi * aHi) / TrigFast.S27N + 1
  set stA := TrigFast.taylorSin27Aux aLo aHi x2Lo x2Hi 10
  set stT := Trig.integerTaylor true xNum xDen 10
  have hden10pos : 0 < stT.2.2 := integerTaylor_den_pos true xNum xDen hxDen 10
  have hden10Q : (0 : ℚ) < (stT.2.2 : ℚ) := by exact_mod_cast hden10pos
  set nmHi11 := (stA.2.1 * x2Hi + TrigFast.S27N * 506 - 1) / (TrigFast.S27N * 506)
  have hx2Hi_ge : (xNum : ℚ) * (xNum : ℚ) * (TrigFast.S27N : ℚ) ≤ (x2Hi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
    have h1 : (aHi : ℚ) * (aHi : ℚ) ≤ (x2Hi : ℚ) * (TrigFast.S27N : ℚ) := by
      exact_mod_cast le_of_lt (nat_lt_div_add_one_mul (aHi * aHi) hS27pos)
    have h2 : ((xNum : ℚ) * (TrigFast.S27N : ℚ)) * ((xNum : ℚ) * (TrigFast.S27N : ℚ)) ≤
        (aHi : ℚ) * (aHi : ℚ) * ((xDen : ℚ) * (xDen : ℚ)) := by
      have hm := mul_le_mul haHi haHi (by positivity) (by positivity)
      linarith
    have hm3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (xDen : ℚ) * (xDen : ℚ))
    exact le_of_mul_le_mul_right (by linarith) hS27q
  have h11_ge : -itTermQ true xNum xDen 11 ≤ (nmHi11 : ℚ) / (TrigFast.S27N : ℚ) := by
    rw [itTermQ_succ true xNum hxDen 10]
    have hfac10 : (Trig.taylorFactor true 10 : ℚ) = 506 := by unfold Trig.taylorFactor; simp
    rw [hfac10, neg_mul, neg_div, neg_neg]
    have hsgn10 := itTermQ_sign true hxNn hxDen 10
    simp only [show 10 % 2 = 0 by decide, ↓reduceIte] at hsgn10
    have ht10_nn : 0 ≤ stT.1 := by
      unfold itTermQ at hsgn10
      exact_mod_cast (div_nonneg_iff.mp hsgn10).elim (fun h => h.1) (fun h => by linarith [hden10Q, h.2])
    have ht10_abs : |(stT.1 : ℚ)| = (stT.1 : ℚ) := abs_of_nonneg (by exact_mod_cast ht10_nn)
    have ht10_le : itTermQ true xNum xDen 10 ≤ (stA.2.1 : ℚ) / (TrigFast.S27N : ℚ) := by
      unfold itTermQ; rw [div_le_div_iff₀ hden10Q hS27q]; simpa [ht10_abs] using htHi
    have hxq2_le : ((xNum : ℚ) / (xDen : ℚ)) ^ 2 ≤ (x2Hi : ℚ) / (TrigFast.S27N : ℚ) := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hxdQ 2) hS27q]
      simpa [sq] using hx2Hi_ge
    have hmul_hi : (stA.2.1 : ℚ) * (x2Hi : ℚ) ≤ (nmHi11 : ℚ) * ((TrigFast.S27N : ℚ) * 506) := by
      exact_mod_cast nat_div_ceil_ge (stA.2.1 * x2Hi) (mul_pos hS27pos (by decide : 0 < 506))
    have hm1 : itTermQ true xNum xDen 10 * ((xNum : ℚ) / (xDen : ℚ)) ^ 2 ≤
        ((stA.2.1 : ℚ) / (TrigFast.S27N : ℚ)) * ((x2Hi : ℚ) / (TrigFast.S27N : ℚ)) :=
      mul_le_mul ht10_le hxq2_le (sq_nonneg _) (by positivity)
    have hm2 : ((stA.2.1 : ℚ) / (TrigFast.S27N : ℚ)) * ((x2Hi : ℚ) / (TrigFast.S27N : ℚ)) / 506 =
        ((stA.2.1 : ℚ) * (x2Hi : ℚ)) / ((TrigFast.S27N : ℚ) * (TrigFast.S27N : ℚ) * 506) := by ring
    have hm3 : ((stA.2.1 : ℚ) * (x2Hi : ℚ)) / ((TrigFast.S27N : ℚ) * (TrigFast.S27N : ℚ) * 506) ≤
        (nmHi11 : ℚ) / (TrigFast.S27N : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) hS27q]
      have := mul_le_mul_of_nonneg_right hmul_hi (le_of_lt hS27q)
      linarith
    have hm4 := div_le_div_of_nonneg_right hm1 (by norm_num : (0 : ℚ) ≤ 506)
    linarith
  have hbt := itSumQ_between true hxDen hxNn hx3 (m := 10) (j := 7) (by decide) (by decide)
  rw [show 10 + 2 * 7 = 24 by decide] at hbt
  have hs11 := itSumQ_succ true xNum hxDen 10
  have hs10_lo : (stA.2.2.1 : ℚ) / (TrigFast.S27N : ℚ) ≤ itSumQ true xNum xDen 10 := by
    unfold itSumQ; rw [div_le_div_iff₀ hS27q hden10Q]; exact hsLo
  have hs10_hi : itSumQ true xNum xDen 10 ≤ (stA.2.2.2 : ℚ) / (TrigFast.S27N : ℚ) := by
    unfold itSumQ; rw [div_le_div_iff₀ hden10Q hS27q]; exact hsHi
  unfold TrigFast.sin24Int27
  simp only [haHibe, Bool.false_eq_true, ↓reduceIte]
  push_cast
  constructor
  · have hlo' : ((stA.2.2.1 : ℚ) - (nmHi11 : ℚ)) / (TrigFast.S27N : ℚ) ≤ itSumQ true xNum xDen 24 := by
      rw [sub_div]; linarith only [hbt.1, hs11, h11_ge, hs10_lo]
    exact (div_le_iff₀ hS27q).mp hlo'
  · have hhi' : itSumQ true xNum xDen 24 ≤ (stA.2.2.2 : ℚ) / (TrigFast.S27N : ℚ) := le_trans hbt.2 hs10_hi
    exact (le_div_iff₀ hS27q).mp hhi'

private theorem int_div_err {t u xx D : ℚ} {ti xi di : Int}
    (hdi : 0 < di) (hxq : xx = (xi : ℚ)) (htq : t = (ti : ℚ)) (hDq : D = (di : ℚ))
    (hxy : xx ≤ 4 * (TrigFast.aa24 : ℚ)) (hxx0 : 0 ≤ xx) (hfac : 12 * (TrigFast.aa24 : ℚ) ≤ D)
    (_ht0 : 0 ≤ ti) (hu : 0 ≤ u - t ∧ u - t ≤ 2) :
    0 ≤ u * xx / D - (((ti * xi) / di : Int) : ℚ) ∧
      u * xx / D - (((ti * xi) / di : Int) : ℚ) ≤ 2 := by
  have hdiQ : (0 : ℚ) < (di : ℚ) := by exact_mod_cast hdi
  have hDQ : 0 < D := hDq ▸ hdiQ
  have hxi0 : 0 ≤ xi := by exact_mod_cast (hxq ▸ hxx0)
  have h1 : (((ti * xi) / di : Int) : ℚ) * (di : ℚ) ≤ (ti : ℚ) * (xi : ℚ) := by
    exact_mod_cast Int.ediv_mul_le (ti * xi) (ne_of_gt hdi)
  have h2 : (ti : ℚ) * (xi : ℚ) < ((((ti * xi) / di : Int) : ℚ) + 1) * (di : ℚ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (ti * xi) hdi
  have hdiv_lo : (((ti * xi) / di : Int) : ℚ) ≤ t * xx / D := by
    rw [le_div_iff₀ hDQ, htq, hxq, hDq]; exact h1
  have hdiv_hi : t * xx / D - (((ti * xi) / di : Int) : ℚ) ≤ 1 := by
    have hlt : t * xx / D < (((ti * xi) / di : Int) : ℚ) + 1 := by
      rw [div_lt_iff₀ hDQ, htq, hxq, hDq]; exact h2
    linarith
  have hut_div : 0 ≤ (u - t) * (xx / D) ∧ (u - t) * (xx / D) ≤ 2 * (1 / 3) := by
    have hxd0 : 0 ≤ xx / D := div_nonneg hxx0 (le_of_lt hDQ)
    have hxd3 : xx / D ≤ 1 / 3 := by
      rw [div_le_iff₀ hDQ]
      have : (0 : ℚ) < (TrigFast.aa24 : ℚ) := by decide
      nlinarith
    constructor
    · exact mul_nonneg hu.1 hxd0
    · exact mul_le_mul hu.2 hxd3 hxd0 (by norm_num)
  have heq : u * xx / D - (((ti * xi) / di : Int) : ℚ) =
      (u - t) * (xx / D) + (t * xx / D - (((ti * xi) / di : Int) : ℚ)) := by ring
  have hnn : 0 ≤ t * xx / D - (((ti * xi) / di : Int) : ℚ) := sub_nonneg.mpr hdiv_lo
  constructor <;> linarith

private theorem cosProposalFast_sub_intTaylor10 {y : Nat} (hy : y ≤ 2 * Trig.angleScale) :
    |(TrigFast.cosProposalFast y : ℚ) / (Trig.cosScale : ℚ) - itSumQ false (y : Int) Trig.angleScale 10| ≤
      20 / (Trig.cosScale : ℚ) := by
  have hasPos : 0 < Trig.angleScale := by decide
  have hasQ : (0 : ℚ) < (Trig.angleScale : ℚ) := by exact_mod_cast hasPos
  have hcsPos : 0 < Trig.cosScale := by decide
  have hcsQ : (0 : ℚ) < (Trig.cosScale : ℚ) := by exact_mod_cast hcsPos
  have hApos : 0 < TrigFast.aa24 := by decide
  have hAQ : (0 : ℚ) < (TrigFast.aa24 : ℚ) := by exact_mod_cast hApos
  have hyQ : (y : ℚ) ≤ 2 * (Trig.angleScale : ℚ) := by exact_mod_cast hy
  set xx : Int := (y : Int) * (y : Int)
  have hxxQ : (xx : ℚ) ≤ 4 * (TrigFast.aa24 : ℚ) := by
    have : (TrigFast.aa24 : ℚ) = (Trig.angleScale : ℚ) * (Trig.angleScale : ℚ) := by
      unfold TrigFast.aa24; push_cast; rfl
    have : (xx : ℚ) = (y : ℚ) * (y : ℚ) := by dsimp [xx]; push_cast; rfl
    nlinarith
  have hxx0 : 0 ≤ (xx : ℚ) := by dsimp [xx]; positivity
  set t0 : Int := 500000 * xx
  set t1 : Int := t0 * xx / (TrigFast.aa24 * 12)
  set t2 : Int := t1 * xx / (TrigFast.aa24 * 30)
  set t3 : Int := t2 * xx / (TrigFast.aa24 * 56)
  set t4 : Int := t3 * xx / (TrigFast.aa24 * 90)
  set t5 : Int := t4 * xx / (TrigFast.aa24 * 132)
  set t6 : Int := t5 * xx / (TrigFast.aa24 * 182)
  set t7 : Int := t6 * xx / (TrigFast.aa24 * 240)
  set t8 : Int := t7 * xx / (TrigFast.aa24 * 306)
  set t9 : Int := t8 * xx / (TrigFast.aa24 * 380)
  have ht0_nn : 0 ≤ t0 := by dsimp [t0, xx]; positivity
  have ht1_nn : 0 ≤ t1 := Int.ediv_nonneg (mul_nonneg ht0_nn (by dsimp [xx]; positivity)) (by decide)
  have ht2_nn : 0 ≤ t2 := Int.ediv_nonneg (mul_nonneg ht1_nn (by dsimp [xx]; positivity)) (by decide)
  have ht3_nn : 0 ≤ t3 := Int.ediv_nonneg (mul_nonneg ht2_nn (by dsimp [xx]; positivity)) (by decide)
  have ht4_nn : 0 ≤ t4 := Int.ediv_nonneg (mul_nonneg ht3_nn (by dsimp [xx]; positivity)) (by decide)
  have ht5_nn : 0 ≤ t5 := Int.ediv_nonneg (mul_nonneg ht4_nn (by dsimp [xx]; positivity)) (by decide)
  have ht6_nn : 0 ≤ t6 := Int.ediv_nonneg (mul_nonneg ht5_nn (by dsimp [xx]; positivity)) (by decide)
  have ht7_nn : 0 ≤ t7 := Int.ediv_nonneg (mul_nonneg ht6_nn (by dsimp [xx]; positivity)) (by decide)
  have ht8_nn : 0 ≤ t8 := Int.ediv_nonneg (mul_nonneg ht7_nn (by dsimp [xx]; positivity)) (by decide)
  set u0 : ℚ := -itTermQ false (y : Int) Trig.angleScale 1 * (Trig.cosScale : ℚ)
  set u1 : ℚ := itTermQ false (y : Int) Trig.angleScale 2 * (Trig.cosScale : ℚ)
  set u2 : ℚ := -itTermQ false (y : Int) Trig.angleScale 3 * (Trig.cosScale : ℚ)
  set u3 : ℚ := itTermQ false (y : Int) Trig.angleScale 4 * (Trig.cosScale : ℚ)
  set u4 : ℚ := -itTermQ false (y : Int) Trig.angleScale 5 * (Trig.cosScale : ℚ)
  set u5 : ℚ := itTermQ false (y : Int) Trig.angleScale 6 * (Trig.cosScale : ℚ)
  set u6 : ℚ := -itTermQ false (y : Int) Trig.angleScale 7 * (Trig.cosScale : ℚ)
  set u7 : ℚ := itTermQ false (y : Int) Trig.angleScale 8 * (Trig.cosScale : ℚ)
  set u8 : ℚ := -itTermQ false (y : Int) Trig.angleScale 9 * (Trig.cosScale : ℚ)
  set u9 : ℚ := itTermQ false (y : Int) Trig.angleScale 10 * (Trig.cosScale : ℚ)
  have hAA_eq : (TrigFast.aa24 : ℚ) = (Trig.angleScale : ℚ) ^ 2 := by
    unfold TrigFast.aa24; push_cast; ring
  have hcs_eq : (Trig.cosScale : ℚ) / (2 * (Trig.angleScale : ℚ) ^ 2) = 500000 := by
    norm_num [Trig.cosScale, Trig.angleScale]
  have hu0_eq : u0 = (t0 : ℚ) := by
    dsimp [u0, t0]
    rw [itTermQ_succ false (y : Int) hasPos 0]
    have ht0 : itTermQ false (y : Int) Trig.angleScale 0 = 1 := by unfold itTermQ Trig.integerTaylor; simp
    have hf0 : (Trig.taylorFactor false 0 : ℚ) = 2 := by unfold Trig.taylorFactor; simp
    rw [ht0, hf0]
    have hxx' : (xx : ℚ) = ((y : Int) : ℚ) ^ 2 := by dsimp [xx]; push_cast; ring
    have : -((-1 : ℚ) * (((y : Int) : ℚ) / (Trig.angleScale : ℚ)) ^ 2 / 2) * (Trig.cosScale : ℚ) =
        ((Trig.cosScale : ℚ) / (2 * (Trig.angleScale : ℚ) ^ 2)) * (((y : Int) : ℚ) ^ 2) := by ring
    rw [this, hcs_eq, ← hxx']; push_cast; ring
  have hu_step : ∀ k (c : Nat), (Trig.taylorFactor false (k + 1) : ℚ) = (c : ℚ) →
      ∀ uk uk1 : ℚ,
      (if (k + 1) % 2 = 0 then uk = itTermQ false (y : Int) Trig.angleScale (k + 1) * (Trig.cosScale : ℚ)
       else uk = -itTermQ false (y : Int) Trig.angleScale (k + 1) * (Trig.cosScale : ℚ)) →
      (if (k + 2) % 2 = 0 then uk1 = itTermQ false (y : Int) Trig.angleScale (k + 2) * (Trig.cosScale : ℚ)
       else uk1 = -itTermQ false (y : Int) Trig.angleScale (k + 2) * (Trig.cosScale : ℚ)) →
      uk1 = uk * (xx : ℚ) / ((TrigFast.aa24 : ℚ) * (c : ℚ)) := by
    intro k c hc uk uk1 huk huk1
    have hxx' : (xx : ℚ) = ((y : Int) : ℚ) ^ 2 := by dsimp [xx]; push_cast; ring
    rw [itTermQ_succ false (y : Int) hasPos (k + 1), hc] at huk1
    by_cases hp : (k + 1) % 2 = 0
    · have hp2 : ¬ (k + 2) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp2] at huk huk1
      rw [huk1, huk, hAA_eq, hxx']; field_simp
    · have hp2 : (k + 2) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp2] at huk huk1
      rw [huk1, huk, hAA_eq, hxx']; field_simp
  have hu1_eq := hu_step 0 12 (by unfold Trig.taylorFactor; simp) u0 u1 rfl rfl
  have hu2_eq := hu_step 1 30 (by unfold Trig.taylorFactor; simp) u1 u2 rfl rfl
  have hu3_eq := hu_step 2 56 (by unfold Trig.taylorFactor; simp) u2 u3 rfl rfl
  have hu4_eq := hu_step 3 90 (by unfold Trig.taylorFactor; simp) u3 u4 rfl rfl
  have hu5_eq := hu_step 4 132 (by unfold Trig.taylorFactor; simp) u4 u5 rfl rfl
  have hu6_eq := hu_step 5 182 (by unfold Trig.taylorFactor; simp) u5 u6 rfl rfl
  have hu7_eq := hu_step 6 240 (by unfold Trig.taylorFactor; simp) u6 u7 rfl rfl
  have hu8_eq := hu_step 7 306 (by unfold Trig.taylorFactor; simp) u7 u8 rfl rfl
  have hu9_eq := hu_step 8 380 (by unfold Trig.taylorFactor; simp) u8 u9 rfl rfl
  have he0 : 0 ≤ u0 - (t0 : ℚ) ∧ u0 - (t0 : ℚ) ≤ 2 := by rw [hu0_eq]; norm_num
  have he1 : 0 ≤ u1 - (t1 : ℚ) ∧ u1 - (t1 : ℚ) ≤ 2 := by
    rw [hu1_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht0_nn he0
  have he2 : 0 ≤ u2 - (t2 : ℚ) ∧ u2 - (t2 : ℚ) ≤ 2 := by
    rw [hu2_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht1_nn he1
  have he3 : 0 ≤ u3 - (t3 : ℚ) ∧ u3 - (t3 : ℚ) ≤ 2 := by
    rw [hu3_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht2_nn he2
  have he4 : 0 ≤ u4 - (t4 : ℚ) ∧ u4 - (t4 : ℚ) ≤ 2 := by
    rw [hu4_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht3_nn he3
  have he5 : 0 ≤ u5 - (t5 : ℚ) ∧ u5 - (t5 : ℚ) ≤ 2 := by
    rw [hu5_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht4_nn he4
  have he6 : 0 ≤ u6 - (t6 : ℚ) ∧ u6 - (t6 : ℚ) ≤ 2 := by
    rw [hu6_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht5_nn he5
  have he7 : 0 ≤ u7 - (t7 : ℚ) ∧ u7 - (t7 : ℚ) ≤ 2 := by
    rw [hu7_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht6_nn he6
  have he8 : 0 ≤ u8 - (t8 : ℚ) ∧ u8 - (t8 : ℚ) ≤ 2 := by
    rw [hu8_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht7_nn he7
  have he9 : 0 ≤ u9 - (t9 : ℚ) ∧ u9 - (t9 : ℚ) ≤ 2 := by
    rw [hu9_eq]; exact int_div_err (by decide) rfl rfl (by push_cast; rfl) hxxQ hxx0 (by push_cast; linarith) ht8_nn he8
  have hsum10_eq : itSumQ false (y : Int) Trig.angleScale 10 * (Trig.cosScale : ℚ) =
      (Trig.cosScale : ℚ) - u0 + u1 - u2 + u3 - u4 + u5 - u6 + u7 - u8 + u9 := by
    repeat rw [itSumQ_succ false (y : Int) hasPos]
    have hs0 : itSumQ false (y : Int) Trig.angleScale 0 = 1 := by unfold itSumQ Trig.integerTaylor; simp
    rw [hs0]; dsimp [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9]; ring
  have hprop_eq : (TrigFast.cosProposalFast y : ℚ) =
      (Trig.cosScale : ℚ) - (t0 : ℚ) + (t1 : ℚ) - (t2 : ℚ) + (t3 : ℚ) - (t4 : ℚ) +
      (t5 : ℚ) - (t6 : ℚ) + (t7 : ℚ) - (t8 : ℚ) + (t9 : ℚ) := by
    have hpi : TrigFast.cosProposalFast y =
        (Trig.cosScale : Int) - t0 + t1 - t2 + t3 - t4 + t5 - t6 + t7 - t8 + t9 := rfl
    rw [hpi]; push_cast; ring
  have hbound : |(TrigFast.cosProposalFast y : ℚ) - itSumQ false (y : Int) Trig.angleScale 10 * (Trig.cosScale : ℚ)| ≤ 20 := by
    rw [hprop_eq, hsum10_eq]
    rw [abs_le]; constructor <;> linarith
  have hdiv := div_le_div_of_nonneg_right hbound (le_of_lt hcsQ)
  have hdiv_eq : ((TrigFast.cosProposalFast y : ℚ) - itSumQ false (y : Int) Trig.angleScale 10 * (Trig.cosScale : ℚ)) / (Trig.cosScale : ℚ) =
      (TrigFast.cosProposalFast y : ℚ) / (Trig.cosScale : ℚ) - itSumQ false (y : Int) Trig.angleScale 10 := by
    field_simp
  have hdiv2 : |(TrigFast.cosProposalFast y : ℚ) - itSumQ false (y : Int) Trig.angleScale 10 * (Trig.cosScale : ℚ)| / |(Trig.cosScale : ℚ)| ≤
      20 / (Trig.cosScale : ℚ) := by
    rwa [abs_of_pos hcsQ]
  rw [← abs_div, hdiv_eq] at hdiv2
  exact hdiv2

theorem cos10Int27_of_strict_gt_lt {c : Q} {x : Nat} (hc : 0 < c.den)
    (hxPos : 0 < x) (hx : x ≤ 2 * Trig.angleScale)
    (aLo aHi : Nat) (haxLo : (aLo : ℚ) * (Trig.angleScale : ℚ) ≤ (x : ℚ) * (TrigFast.S27N : ℚ))
    (haxHi : (x : ℚ) * (TrigFast.S27N : ℚ) ≤ (aHi : ℚ) * (Trig.angleScale : ℚ)) :
    let (cLo, cHi) := TrigFast.cos10Int27 aLo aHi
    (∀ c2 : Nat, toRat c * (TrigFast.S27N : ℚ) ≤ (c2 : ℚ) → (c2 : Int) < cLo →
      Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) < TrigFast.cosProposalFast x) ∧
    (∀ c1 : Nat, (c1 : ℚ) ≤ toRat c * (TrigFast.S27N : ℚ) → cHi < (c1 : Int) →
      TrigFast.cosProposalFast x ≤ Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int)) := by
  dsimp only
  have hS27pos : (0 : ℚ) < (TrigFast.S27N : ℚ) := by norm_num [TrigFast.S27N]
  have hcsPos : (0 : ℚ) < (Trig.cosScale : ℚ) := by norm_num [Trig.cosScale]
  have hcdI : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr hc
  have hcdQ : (0 : ℚ) < (c.den : ℚ) := by exact_mod_cast hc
  have herr := cosProposalFast_sub_intTaylor10 hx
  rw [abs_le] at herr
  have htarget_le : (Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) : ℚ) / (Trig.cosScale : ℚ) ≤ toRat c := by
    have h1 : Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) * (c.den : Int) ≤ c.num * (Trig.cosScale : Int) := by
      have := Int.ediv_mul_le (c.num * (Trig.cosScale : Int)) (ne_of_gt hcdI)
      rwa [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt hcdI)]
    have h1q : (Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) : ℚ) * (c.den : ℚ) ≤ (c.num : ℚ) * (Trig.cosScale : ℚ) := by
      exact_mod_cast h1
    unfold toRat; rw [div_le_div_iff₀ hcsPos hcdQ]; linarith
  have htarget_gt : toRat c - 1 / (Trig.cosScale : ℚ) <
      (Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) : ℚ) / (Trig.cosScale : ℚ) := by
    have h1 : c.num * (Trig.cosScale : Int) < (Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) + 1) * (c.den : Int) := by
      have := Int.lt_ediv_add_one_mul_self (c.num * (Trig.cosScale : Int)) hcdI
      rwa [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt hcdI)]
    have h1q : (c.num : ℚ) * (Trig.cosScale : ℚ) <
        ((Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) : ℚ) + 1) * (c.den : ℚ) := by
      exact_mod_cast h1
    unfold toRat
    rw [div_sub_div _ _ (ne_of_gt hcdQ) (ne_of_gt hcsPos)]
    have hmul : 0 < (c.den : ℚ) * (Trig.cosScale : ℚ) := mul_pos hcdQ hcsPos
    rw [div_lt_div_iff₀ hmul hcsPos]
    nlinarith
  have hgap : 21 / (Trig.cosScale : ℚ) < 1 / (TrigFast.S27N : ℚ) := by
    norm_num [Trig.cosScale, TrigFast.S27N]
  have h21 : (21 : ℚ) / (Trig.cosScale : ℚ) = 20 / (Trig.cosScale : ℚ) + 1 / (Trig.cosScale : ℚ) := by ring
  have h10 := cos10Int27_spec (by omega : (0 : Int) < (x : Int)) (by decide : 0 < Trig.angleScale) haxLo haxHi
  dsimp only at h10
  constructor
  · intro c2 hc2 hgt
    have hc2' : (c2 : ℚ) + 1 ≤ ((TrigFast.cos10Int27 aLo aHi).1 : ℚ) := by
      exact_mod_cast (by omega : (c2 : Int) + 1 ≤ (TrigFast.cos10Int27 aLo aHi).1)
    have hit_ge : toRat c + 1 / (TrigFast.S27N : ℚ) ≤ itSumQ false (x : Int) Trig.angleScale 10 := by
      have : (c2 : ℚ) + 1 ≤ itSumQ false (x : Int) Trig.angleScale 10 * (TrigFast.S27N : ℚ) := le_trans hc2' h10.1
      rw [← div_le_iff₀ hS27pos] at this
      have h1 : toRat c + 1 / (TrigFast.S27N : ℚ) ≤ ((c2 : ℚ) + 1) / (TrigFast.S27N : ℚ) := by
        have h1m := (le_div_iff₀ hS27pos).mpr hc2
        rw [add_div]; linarith only [h1m]
      exact le_trans h1 (by simpa [add_div] using this)
    have hprop_gt : (Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) : ℚ) / (Trig.cosScale : ℚ) <
        (TrigFast.cosProposalFast x : ℚ) / (Trig.cosScale : ℚ) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right ((div_lt_div_iff₀ hcsPos hcsPos).mp hprop_gt) (le_of_lt hcsPos)
  · intro c1 hc1 hlt
    have hc1' : ((TrigFast.cos10Int27 aLo aHi).2 : ℚ) + 1 ≤ (c1 : ℚ) := by
      exact_mod_cast (by omega : (TrigFast.cos10Int27 aLo aHi).2 + 1 ≤ (c1 : Int))
    have hit_le : itSumQ false (x : Int) Trig.angleScale 10 ≤ toRat c - 1 / (TrigFast.S27N : ℚ) := by
      have h1 : itSumQ false (x : Int) Trig.angleScale 10 * (TrigFast.S27N : ℚ) ≤ (c1 : ℚ) - 1 := by
        linarith [h10.2, hc1']
      rw [← le_div_iff₀ hS27pos] at h1
      have h2 : ((c1 : ℚ) - 1) / (TrigFast.S27N : ℚ) ≤ toRat c - 1 / (TrigFast.S27N : ℚ) := by
        have h2m := (div_le_iff₀ hS27pos).mpr hc1
        rw [sub_div]; linarith only [h2m]
      exact le_trans h1 h2
    have hprop_lt : (TrigFast.cosProposalFast x : ℚ) / (Trig.cosScale : ℚ) ≤
        (Int.fdiv (c.num * (Trig.cosScale : Int)) (c.den : Int) : ℚ) / (Trig.cosScale : ℚ) := by linarith
    exact_mod_cast le_of_mul_le_mul_right ((div_le_div_iff₀ hcsPos hcsPos).mp hprop_lt) hcsPos

private theorem bisectAngle_ge_lo {cNum : Int} {cDen lo hi k : Nat} (hle : lo ≤ hi) :
    lo ≤ Trig.bisectAngle cNum cDen lo hi k := by
  induction k generalizing lo hi with
  | zero => unfold Trig.bisectAngle; exact hle
  | succ k ih =>
    unfold Trig.bisectAngle
    by_cases hs : hi ≤ lo + 1
    · rw [ite_eq_left hs]; exact hle
    · rw [ite_eq_right hs]; dsimp only
      split_ifs
      · exact ih (by omega)
      · exact le_trans (by omega : lo ≤ (lo + hi) / 2) (ih (by omega))

theorem bisectAngle_le_hi {cNum : Int} {cDen lo hi k : Nat} (hle : lo ≤ hi) :
    Trig.bisectAngle cNum cDen lo hi k ≤ hi := by
  induction k generalizing lo hi with
  | zero => unfold Trig.bisectAngle; exact le_refl _
  | succ k ih =>
    unfold Trig.bisectAngle
    by_cases hs : hi ≤ lo + 1
    · rw [ite_eq_left hs]
    · rw [ite_eq_right hs]; dsimp only
      split_ifs
      · exact le_trans (ih (by omega)) (by omega)
      · exact ih (by omega)

theorem bisectAngle_gt_of_all_gt {cNum : Int} {cDen lo hi k y : Nat}
    (hDen : 0 < cDen) (hhiB : hi ≤ 2 * Trig.angleScale)
    (hlo : lo ≤ y) (hy : y < hi)
    (hgt : Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) < TrigFast.cosProposalFast y) :
    y < Trig.bisectAngle cNum cDen lo hi k := by
  induction k generalizing lo hi with
  | zero => unfold Trig.bisectAngle; exact hy
  | succ k ih =>
    unfold Trig.bisectAngle
    by_cases hs : hi ≤ lo + 1
    · rw [ite_eq_left hs]; exact hy
    · rw [ite_eq_right hs]
      dsimp only
      set mid := (lo + hi) / 2
      by_cases hcm : Trig.cosProposal mid * (cDen : Int) ≤ cNum * (Trig.cosScale : Int)
      · rw [ite_eq_left hcm]
        have hmid_le : TrigFast.cosProposalFast mid ≤ Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) := by
          rw [cosProposalFast_eq mid, fdiv_le_iff hDen]; exact hcm
        have hym : y < mid := by
          by_contra hle
          have hmle : mid ≤ y := by omega
          have hanti := cosProposalFast_antitone hmle (by omega)
          linarith
        exact ih (by omega) hlo hym
      · rw [ite_eq_right hcm]
        by_cases hmy : mid ≤ y
        · exact ih hhiB hmy hy
        · exact lt_of_lt_of_le (by omega : y < mid) (bisectAngle_ge_lo (by omega))

theorem bisectAngle_le_of_le {cNum : Int} {cDen lo hi k z : Nat}
    (hDen : 0 < cDen) (hhiB : hi ≤ 2 * Trig.angleScale)
    (hlo : lo ≤ z) (hz : z ≤ hi) (hsteps : hi - lo ≤ 2 ^ k)
    (hle : TrigFast.cosProposalFast z ≤ Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int)) :
    Trig.bisectAngle cNum cDen lo hi k ≤ min hi (z + 1) := by
  induction k generalizing lo hi with
  | zero =>
    unfold Trig.bisectAngle
    have h1 : hi ≤ lo + 1 := by simp only [Nat.pow_zero] at hsteps; omega
    have h2 : hi ≤ z + 1 := by omega
    exact le_min (le_refl _) h2
  | succ k ih =>
    unfold Trig.bisectAngle
    by_cases hs : hi ≤ lo + 1
    · rw [ite_eq_left hs]
      exact le_min (le_refl _) (by omega)
    · rw [ite_eq_right hs]
      dsimp only
      set mid := (lo + hi) / 2
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      by_cases hcm : Trig.cosProposal mid * (cDen : Int) ≤ cNum * (Trig.cosScale : Int)
      · rw [ite_eq_left hcm]
        by_cases hmz : z ≤ mid
        · exact le_trans (ih (by omega) hlo hmz (by omega))
            (le_min (le_trans (Nat.min_le_left _ _) (by omega)) (Nat.min_le_right _ _))
        · exact le_trans (bisectAngle_le_hi (by omega)) (le_min (by omega) (by omega))
      · rw [ite_eq_right hcm]
        have hmid_gt : Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int) < TrigFast.cosProposalFast mid := by
          rw [cosProposalFast_eq mid]
          by_contra hle_f
          exact hcm ((fdiv_le_iff hDen).mp (not_lt.mp hle_f))
        have hmz : mid ≤ z := by
          by_contra hgt
          have hzm : z ≤ mid := by omega
          have hanti := cosProposalFast_antitone hzm (by omega)
          linarith
        exact le_trans (ih hhiB hmz hz (by omega))
          (le_min (Nat.min_le_left _ _) (Nat.min_le_right _ _))

theorem itSumQ_cos_10_le_one {xNum : Int} {xDen : Nat}
    (hx : 0 < xDen) (hx0 : 0 ≤ xNum) (hx2 : xNum ≤ 2 * (xDen : Int)) :
    itSumQ false xNum xDen 10 ≤ 1 := by
  have hx3 : xNum ≤ 3 * (xDen : Int) := by omega
  have hbt := itSumQ_even_antimono false hx hx0 hx3 (m := 2) (by decide) (by decide) 4
  rw [show 2 + 2 * 4 = 10 by decide] at hbt
  have hxdQ : (0 : ℚ) < (xDen : ℚ) := by exact_mod_cast hx
  set t : ℚ := ((xNum : ℚ) / (xDen : ℚ)) ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht4 : t ≤ 4 := by
    have : (xNum : ℚ) / (xDen : ℚ) ≤ 2 := by rw [div_le_iff₀ hxdQ]; exact_mod_cast hx2
    have : 0 ≤ (xNum : ℚ) / (xDen : ℚ) := div_nonneg (by exact_mod_cast hx0) (le_of_lt hxdQ)
    dsimp [t]; nlinarith
  have hs0 : itSumQ false xNum xDen 0 = 1 ∧ itTermQ false xNum xDen 0 = 1 := by
    unfold itSumQ itTermQ Trig.integerTaylor; simp
  have hs1 : itSumQ false xNum xDen 1 = 1 - t / 2 ∧ itTermQ false xNum xDen 1 = -t / 2 := by
    rw [itSumQ_succ false xNum hx 0, itTermQ_succ false xNum hx 0, hs0.1, hs0.2]
    have hf0 : (Trig.taylorFactor false 0 : ℚ) = 2 := by unfold Trig.taylorFactor; simp
    rw [hf0]; constructor <;> ring
  have hs2 : itSumQ false xNum xDen 2 = 1 - t / 2 + t ^ 2 / 24 := by
    rw [itSumQ_succ false xNum hx 1, itTermQ_succ false xNum hx 1, hs1.1, hs1.2]
    have hf1 : (Trig.taylorFactor false 1 : ℚ) = 12 := by unfold Trig.taylorFactor; simp
    rw [hf1]; ring
  nlinarith


end TrigFastBridges

end DiskCovering.N29.Lower.Classification.NativeTrigBridge
