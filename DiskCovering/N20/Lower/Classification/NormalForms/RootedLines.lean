module

public import DiskCovering.N20.Lower.Classification.ActualEntrance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The ten rooted-lens lines are certified on their entire physical radial
interval.  For a line (P,Q), maximize delta(r)+(Q+1)alpha(r).  Its derivative
has the sign of one explicit quartic polynomial in r².  Two degree-four
Bernstein sign certificates leave one tiny rational radial box, whose value
is bounded by exact cosine checks.  No concavity premise, numerical maximum,
or external scalar acceptance is assumed. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.RootedLines

def alphaArg {K : Type*} [Field K] (U r : K) : K := (1+r^2-U^2)/(2*r)
def deltaArg {K : Type*} [Field K] (U r : K) : K := (r^2-3*U^2)/(2*U*r)

def radA {K : Type*} [Ring K] (U x : K) : K := 4*x-(1+x-U^2)^2
def radD {K : Type*} [Ring K] (U x : K) : K := (9*U^2-x)*(x-U^2)

def stationary {K : Type*} [Ring K] (U Q x : K) : K :=
  (Q+1)^2*(1-U^2-x)^2*radD U x-(x+3*U^2)^2*radA U x

/-- Bernstein coefficients recovered exactly from the five equidistant
values of the quartic; the identity below is checked by `ring`. -/
def bernstein {K : Type*} [Field K] (U Q lo hi : K) : Fin 5 → K :=
  let a := stationary U Q lo
  let b := stationary U Q (lo+(hi-lo)/4)
  let c := stationary U Q (lo+(hi-lo)/2)
  let d := stationary U Q (lo+3*(hi-lo)/4)
  let e := stationary U Q hi
  ![a,(-13*a+48*b-36*c+16*d-3*e)/12,
    (13*a-64*b+120*c-64*d+13*e)/18,
    (-3*a+16*b-36*c+48*d-13*e)/12,e]

theorem bernstein_identity (U Q lo hi t : ℝ) :
    stationary U Q (lo+(hi-lo)*t) =
      bernstein U Q lo hi 0*(1-t)^4+
      4*bernstein U Q lo hi 1*t*(1-t)^3+
      6*bernstein U Q lo hi 2*t^2*(1-t)^2+
      4*bernstein U Q lo hi 3*t^3*(1-t)+
      bernstein U Q lo hi 4*t^4 := by
  norm_num [bernstein,stationary,radA,radD]
  ring

theorem bernstein_nonneg {U Q lo hi x : ℝ} (hspan : lo < hi)
    (hx : x ∈ Set.Icc lo hi) (hb : ∀ i, 0 ≤ bernstein U Q lo hi i) :
    0 ≤ stationary U Q x := by
  let t := (x-lo)/(hi-lo)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hspan).le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ (sub_pos.mpr hspan)).2
    linarith [hx.2]
  have htm : 0 ≤ 1-t := sub_nonneg.mpr ht1
  have he : lo+(hi-lo)*t=x := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hspan)]
    ring
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  rw [← he,bernstein_identity]
  positivity

theorem bernstein_nonpos {U Q lo hi x : ℝ} (hspan : lo < hi)
    (hx : x ∈ Set.Icc lo hi) (hb : ∀ i, bernstein U Q lo hi i ≤ 0) :
    stationary U Q x ≤ 0 := by
  let t := (x-lo)/(hi-lo)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hspan).le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ (sub_pos.mpr hspan)).2
    linarith [hx.2]
  have htm : 0 ≤ 1-t := sub_nonneg.mpr ht1
  have he : lo+(hi-lo)*t=x := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hspan)]
    ring
  have h0 := mul_nonpos_of_nonpos_of_nonneg (hb 0) (pow_nonneg (by linarith : 0 ≤ 1-t) 4)
  have h1 : 4*bernstein U Q lo hi 1*t*(1-t)^3 ≤ 0 := by
    have h := mul_nonpos_of_nonpos_of_nonneg (hb 1)
      (show 0 ≤ 4*t*(1-t)^3 by positivity)
    nlinarith only [h]
  have h2 : 6*bernstein U Q lo hi 2*t^2*(1-t)^2 ≤ 0 := by
    have h := mul_nonpos_of_nonpos_of_nonneg (hb 2)
      (show 0 ≤ 6*t^2*(1-t)^2 by positivity)
    nlinarith only [h]
  have h3 : 4*bernstein U Q lo hi 3*t^3*(1-t) ≤ 0 := by
    have h := mul_nonpos_of_nonpos_of_nonneg (hb 3)
      (show 0 ≤ 4*t^3*(1-t) by positivity)
    nlinarith only [h]
  have h4 := mul_nonpos_of_nonpos_of_nonneg (hb 4) (pow_nonneg ht0 4)
  rw [← he,bernstein_identity]
  linarith

theorem bernstein_cast (U Q lo hi : ℚ) (i : Fin 5) :
    ((bernstein U Q lo hi i : ℚ) : ℝ) = bernstein (U : ℝ) Q lo hi i := by
  fin_cases i <;> norm_num [bernstein,stationary,radA,radD]

structure Certificate where
  price : ℚ
  slope : ℚ
  lo : ℚ
  hi : ℚ
  alphaUpper : ℚ
  deltaUpper : ℚ
  deriving Repr

def check (c : Certificate) : Bool := decide (
  0 ≤ c.slope ∧ 1-radiusUpperQ < c.lo ∧ c.lo < c.hi ∧ c.hi < 3*radiusUpperQ ∧
  (∀ i : Fin 5, 0 ≤ bernstein radiusUpperQ c.slope ((1-radiusUpperQ)^2) (c.lo^2) i) ∧
  (∀ i : Fin 5, bernstein radiusUpperQ c.slope (c.hi^2) (9*radiusUpperQ^2) i ≤ 0) ∧
  0 ≤ c.alphaUpper ∧ c.alphaUpper ≤ 1 ∧ 0 ≤ c.deltaUpper ∧ c.deltaUpper ≤ 1 ∧
  (Exact.Interval.RationalTrig.cosTurnBounds (c.alphaUpper/2)).2 ≤ alphaArg radiusUpperQ c.hi ∧
  (Exact.Interval.RationalTrig.cosTurnBounds (c.deltaUpper/2)).2 ≤ deltaArg radiusUpperQ c.lo ∧
  (c.slope+1)*c.alphaUpper+c.deltaUpper ≤ c.price)

noncomputable section

abbrev U : ℝ := radiusUpper
def alpha (r : ℝ) : ℝ := Real.arccos (alphaArg U r)
def delta (r : ℝ) : ℝ := Real.arccos (deltaArg U r)
def weighted (Q r : ℝ) : ℝ := (Q+1)*alpha r+delta r

theorem parameter_facts : 0 < U ∧ U < 1/3 ∧ 10*U^2 < 1 ∧ 4*U^2+2*U < 1 := by
  norm_num [U,radiusUpper,radiusUpperQ]

theorem radial_facts {r : ℝ} (hr : r ∈ Set.Icc (1-U) (3*U)) :
    0 < r ∧ U < r ∧ 0 < 1-U^2-r^2 ∧ 0 < r^2+3*U^2 := by
  rcases parameter_facts with ⟨hU0,hU,hsmall,_⟩
  have hr0 : 0 < r := by linarith [hr.1]
  have hsq : r^2 ≤ 9*U^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 3*U+r by positivity)]
  exact ⟨hr0,by linarith [hr.1],by linarith,by positivity⟩

theorem interior_facts {r : ℝ} (hr : r ∈ Set.Ioo (1-U) (3*U)) :
    alphaArg U r ∈ Set.Ioo 0 1 ∧ deltaArg U r ∈ Set.Ioo 0 1 ∧
      0 < radA U (r^2) ∧ 0 < radD U (r^2) := by
  rcases parameter_facts with ⟨hU0,hU,hsmall,_⟩
  have hrf := radial_facts ⟨hr.1.le,hr.2.le⟩
  have hr0 := hrf.1
  have hrU := hrf.2.1
  have hal : 0 < 1+r^2-U^2 := by nlinarith [sq_nonneg r]
  have hah : 1+r^2-U^2 < 2*r := by
    have h := mul_pos (show 0 < r-(1-U) by linarith [hr.1])
      (show 0 < 1+U-r by linarith [hr.2])
    nlinarith
  have hdl : 0 < r^2-3*U^2 := by
    have h := mul_pos (show 0 < r-(1-U) by linarith [hr.1])
      (show 0 < r+(1-U) by linarith)
    nlinarith [sq_nonneg U]
  have hdh : r^2-3*U^2 < 2*U*r := by
    have h := mul_pos (show 0 < 3*U-r by linarith [hr.2])
      (show 0 < r+U by positivity)
    nlinarith
  have ha : alphaArg U r ∈ Set.Ioo 0 1 :=
    ⟨div_pos hal (by positivity),(div_lt_one (by positivity)).2 hah⟩
  have hd : deltaArg U r ∈ Set.Ioo 0 1 :=
    ⟨div_pos hdl (by positivity),(div_lt_one (by positivity)).2 hdh⟩
  have hA : 0 < radA U (r^2) := by
    have hp := mul_pos (show 0 < 2*r-(1+r^2-U^2) by linarith)
      (show 0 < 2*r+(1+r^2-U^2) by linarith)
    dsimp [radA]
    nlinarith
  have hD : 0 < radD U (r^2) := by
    unfold radD
    apply mul_pos
    · have hp := mul_pos (sub_pos.mpr hr.2) (show 0 < 3*U+r by positivity)
      nlinarith
    · have hp := mul_pos (sub_pos.mpr hrU) (show 0 < r+U by positivity)
      nlinarith
  exact ⟨ha,hd,hA,hD⟩

private theorem sqrt_argument {r : ℝ} (hr : r ∈ Set.Ioo (1-U) (3*U)) :
    Real.sqrt (1-alphaArg U r^2) = Real.sqrt (radA U (r^2))/(2*r) ∧
    Real.sqrt (1-deltaArg U r^2) = Real.sqrt (radD U (r^2))/(2*U*r) := by
  have hf := interior_facts hr
  have hr0 := (radial_facts ⟨hr.1.le,hr.2.le⟩).1
  have hU0 := parameter_facts.1
  have hA := Real.sq_sqrt hf.2.2.1.le
  have hD := Real.sq_sqrt hf.2.2.2.le
  have ha0 : 0 ≤ 1-alphaArg U r^2 := by nlinarith [hf.1.1,hf.1.2]
  have hd0 : 0 ≤ 1-deltaArg U r^2 := by nlinarith [hf.2.1.1,hf.2.1.2]
  have ha := Real.sq_sqrt ha0
  have hd := Real.sq_sqrt hd0
  have heA : (Real.sqrt (radA U (r^2))/(2*r))^2 = 1-alphaArg U r^2 := by
    rw [div_pow,hA]
    unfold alphaArg radA
    field_simp [hr0.ne']
    ring
  have heD : (Real.sqrt (radD U (r^2))/(2*U*r))^2 = 1-deltaArg U r^2 := by
    rw [div_pow,hD]
    unfold deltaArg radD
    field_simp [hr0.ne',hU0.ne']
    ring
  have hnA : 0 ≤ Real.sqrt (radA U (r^2))/(2*r) := by positivity
  have hnD : 0 ≤ Real.sqrt (radD U (r^2))/(2*U*r) := by positivity
  exact ⟨by nlinarith [Real.sqrt_nonneg (1-alphaArg U r^2)],
    by nlinarith [Real.sqrt_nonneg (1-deltaArg U r^2)]⟩

theorem alpha_hasDerivAt {r : ℝ} (hr : r ∈ Set.Ioo (1-U) (3*U)) :
    HasDerivAt alpha ((1-U^2-r^2)/(r*Real.sqrt (radA U (r^2)))) r := by
  have hf := interior_facts hr
  have hr0 := (radial_facts ⟨hr.1.le,hr.2.le⟩).1
  have harg : HasDerivAt (alphaArg U) ((r^2+U^2-1)/(2*r^2)) r := by
    convert (((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).pow 2)).sub_const
      (U^2)).div ((hasDerivAt_id r).const_mul 2) (mul_ne_zero (by norm_num) hr0.ne') using 1
    · funext x; rfl
    · dsimp
      field_simp [hr0.ne']
      ring
  have hh := (Real.hasDerivAt_arccos
    (show alphaArg U r ≠ -1 by linarith [hf.1.1])
    (ne_of_lt hf.1.2)).comp r harg
  convert hh using 1
  · rfl
  · rw [(sqrt_argument hr).1]
    field_simp [hr0.ne',ne_of_gt (Real.sqrt_pos.mpr hf.2.2.1)]
    ring

theorem delta_hasDerivAt {r : ℝ} (hr : r ∈ Set.Ioo (1-U) (3*U)) :
    HasDerivAt delta (-(r^2+3*U^2)/(r*Real.sqrt (radD U (r^2)))) r := by
  have hf := interior_facts hr
  have hr0 := (radial_facts ⟨hr.1.le,hr.2.le⟩).1
  have hU0 := parameter_facts.1
  have harg : HasDerivAt (deltaArg U) ((r^2+3*U^2)/(2*U*r^2)) r := by
    convert (((hasDerivAt_id r).pow 2).sub_const (3*U^2)).div
      ((hasDerivAt_id r).const_mul (2*U))
      (mul_ne_zero (mul_ne_zero (by norm_num) hU0.ne') hr0.ne') using 1
    · funext x; rfl
    · dsimp
      field_simp [hr0.ne',hU0.ne']
      ring
  have hh := (Real.hasDerivAt_arccos
    (show deltaArg U r ≠ -1 by linarith [hf.2.1.1])
    (ne_of_lt hf.2.1.2)).comp r harg
  convert hh using 1
  · rfl
  · rw [(sqrt_argument hr).2]
    field_simp [hr0.ne',hU0.ne',ne_of_gt (Real.sqrt_pos.mpr hf.2.2.2)]

def weightedDerivative (Q r : ℝ) : ℝ :=
  ((Q+1)*(1-U^2-r^2)*Real.sqrt (radD U (r^2))-
    (r^2+3*U^2)*Real.sqrt (radA U (r^2))) /
    (r*Real.sqrt (radA U (r^2))*Real.sqrt (radD U (r^2)))

theorem weighted_hasDerivAt (Q : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (1-U) (3*U)) :
    HasDerivAt (weighted Q) (weightedDerivative Q r) r := by
  have hf := interior_facts hr
  have hr0 := (radial_facts ⟨hr.1.le,hr.2.le⟩).1
  convert ((alpha_hasDerivAt hr).const_mul (Q+1)).add (delta_hasDerivAt hr) using 1
  · rfl
  · unfold weightedDerivative
    field_simp [hr0.ne',ne_of_gt (Real.sqrt_pos.mpr hf.2.2.1),
      ne_of_gt (Real.sqrt_pos.mpr hf.2.2.2)]
    ring

theorem weightedDerivative_sign {Q r : ℝ} (hQ : 0 ≤ Q)
    (hr : r ∈ Set.Ioo (1-U) (3*U)) :
    (0 ≤ stationary U Q (r^2) → 0 ≤ weightedDerivative Q r) ∧
    (stationary U Q (r^2) ≤ 0 → weightedDerivative Q r ≤ 0) := by
  have hf := interior_facts hr
  have hrf := radial_facts ⟨hr.1.le,hr.2.le⟩
  let a := (Q+1)*(1-U^2-r^2)*Real.sqrt (radD U (r^2))
  let b := (r^2+3*U^2)*Real.sqrt (radA U (r^2))
  have hY := hrf.2.2.1
  have hZ := hrf.2.2.2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 < r*Real.sqrt (radA U (r^2))*Real.sqrt (radD U (r^2)) := by
    exact mul_pos (mul_pos hrf.1 (Real.sqrt_pos.mpr hf.2.2.1))
      (Real.sqrt_pos.mpr hf.2.2.2)
  have he : a^2-b^2 = stationary U Q (r^2) := by
    dsimp [a,b]
    simp only [mul_pow,Real.sq_sqrt hf.2.2.1.le,Real.sq_sqrt hf.2.2.2.le]
    unfold stationary
    ring
  constructor
  · intro h
    apply div_nonneg (show 0 ≤ a-b by nlinarith) hd.le
  · intro h
    apply div_nonpos_of_nonpos_of_nonneg (show a-b ≤ 0 by nlinarith) hd.le

theorem weighted_continuous (Q : ℝ) :
    ContinuousOn (weighted Q) (Set.Icc (1-U) (3*U)) := by
  have ha : ContinuousOn (alphaArg U) (Set.Icc (1-U) (3*U)) := by
    apply ((continuous_const.add (continuous_id.pow 2)).sub continuous_const).continuousOn.div
      (continuous_const.mul continuous_id).continuousOn
    intro r hr
    exact mul_ne_zero (by norm_num) (radial_facts hr).1.ne'
  have hd : ContinuousOn (deltaArg U) (Set.Icc (1-U) (3*U)) := by
    apply ((continuous_id.pow 2).sub continuous_const).continuousOn.div
      (continuous_const.mul continuous_id).continuousOn
    intro r hr
    exact mul_ne_zero (mul_ne_zero (by norm_num) parameter_facts.1.ne')
      (radial_facts hr).1.ne'
  exact ((Real.continuous_arccos.comp_continuousOn ha).const_mul (Q+1)).add
    (Real.continuous_arccos.comp_continuousOn hd)

theorem alpha_monotone : MonotoneOn alpha (Set.Icc (1-U) (3*U)) := by
  intro a ha b hb hab
  have ha' := radial_facts ha
  have hb' := radial_facts hb
  have ha0 := ha'.1
  have hb0 := hb'.1
  have hU0 := parameter_facts.1
  apply Real.arccos_le_arccos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*b) (by positivity : 0 < 2*a)).2
  have hp : 0 ≤ (b-a)*(1-U^2-a*b) := by
    apply mul_nonneg (sub_nonneg.mpr hab)
    have hm := mul_le_mul ha.2 hb.2 hb'.1.le (by positivity : 0 ≤ 3*U)
    nlinarith [parameter_facts.2.2.1]
  nlinarith only [hp]

theorem delta_antitone : AntitoneOn delta (Set.Icc (1-U) (3*U)) := by
  intro a ha b hb hab
  have ha' := radial_facts ha
  have hb' := radial_facts hb
  have ha0 := ha'.1
  have hb0 := hb'.1
  have hU0 := parameter_facts.1
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab
  apply Real.arccos_le_arccos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*U*a) (by positivity : 0 < 2*U*b)).2
  have hp : 0 ≤ (b-a)*(a*b+3*U^2) := by positivity
  nlinarith [mul_nonneg parameter_facts.1.le hp]

private theorem acos_upper (a : ℚ) (ha : 0 ≤ a ∧ a ≤ 1) (z : ℝ)
    (hz : ((Exact.Interval.RationalTrig.cosTurnBounds (a/2)).2 : ℝ) ≤ z) :
    Real.arccos z ≤ Real.pi*(a : ℝ) := by
  have hcos := (Exact.Interval.RationalTrig.cosTurn_enclosed (a/2) ⟨by linarith,by linarith⟩).2
  have he : 2*Real.pi*((a/2 : ℚ) : ℝ) = Real.pi*(a : ℝ) := by push_cast; ring
  rw [he] at hcos
  have h := Real.arccos_le_arccos (hcos.trans hz)
  have ha0 : 0 ≤ Real.pi*(a : ℝ) := mul_nonneg Real.pi_pos.le (by exact_mod_cast ha.1)
  have ha1 : Real.pi*(a : ℝ) ≤ Real.pi := by
    have h : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2
    nlinarith [Real.pi_pos]
  rwa [Real.arccos_cos ha0 ha1] at h

theorem check_sound (c : Certificate) (hc : check c = true) :
    ∀ r ∈ Set.Icc (1-U) (3*U), weighted (c.slope : ℝ) r ≤ Real.pi*c.price := by
  unfold check at hc
  obtain ⟨hQ,hlo,hord,hhi,hbL,hbH,ha0,ha1,hd0,hd1,hca,hcd,hprice⟩ := of_decide_eq_true hc
  have hQR : 0 ≤ (c.slope : ℝ) := by exact_mod_cast hQ
  have hloR : 1-U < (c.lo : ℝ) := by
    simpa only [U, radiusUpper, Rat.cast_sub, Rat.cast_one] using (Rat.cast_lt (K := ℝ).mpr hlo)
  have hordR : (c.lo : ℝ) < c.hi := by exact_mod_cast hord
  have hhiR : (c.hi : ℝ) < 3*U := by
    simpa only [U, radiusUpper, Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ).mpr hhi)
  have hlo0 : 0 < (c.lo : ℝ) := by linarith [parameter_facts.2.1]
  have hhi0 : 0 < (c.hi : ℝ) := lt_trans hlo0 hordR
  have hdomainLo : (c.lo : ℝ) ∈ Set.Icc (1-U) (3*U) := ⟨hloR.le,by linarith⟩
  have hdomainHi : (c.hi : ℝ) ∈ Set.Icc (1-U) (3*U) := ⟨by linarith,hhiR.le⟩
  have hBL : ∀ i, 0 ≤ bernstein U (c.slope : ℝ) ((1-U)^2) ((c.lo : ℝ)^2) i := by
    intro i
    have h : (0 : ℝ) ≤ ((bernstein radiusUpperQ c.slope ((1-radiusUpperQ)^2) (c.lo^2) i : ℚ) : ℝ) := by
      simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ).mpr (hbL i))
    simpa only [U,radiusUpper,bernstein_cast,Rat.cast_pow,Rat.cast_sub,Rat.cast_one] using h
  have hBH : ∀ i, bernstein U (c.slope : ℝ) ((c.hi : ℝ)^2) (9*U^2) i ≤ 0 := by
    intro i
    have h : ((bernstein radiusUpperQ c.slope (c.hi^2) (9*radiusUpperQ^2) i : ℚ) : ℝ) ≤ 0 := by
      simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ).mpr (hbH i))
    simpa only [U,radiusUpper,bernstein_cast,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat] using h
  have hPL {r : ℝ} (hr : r ∈ Set.Icc (1-U) c.lo) :
      0 ≤ stationary U (c.slope : ℝ) (r^2) := by
    apply bernstein_nonneg (by nlinarith [parameter_facts.2.1]) ?_ hBL
    have hr0 : 0 ≤ r := by linarith [parameter_facts.2.1,hr.1]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.1) (show 0 ≤ r+(1-U) by linarith [parameter_facts.2.1])]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ (c.lo : ℝ)+r by positivity)]
  have hPH {r : ℝ} (hr : r ∈ Set.Icc (c.hi : ℝ) (3*U)) :
      stationary U (c.slope : ℝ) (r^2) ≤ 0 := by
    apply bernstein_nonpos (by nlinarith [parameter_facts.1]) ?_ hBH
    have hr0 : 0 ≤ r := by linarith [hr.1]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.1) (show 0 ≤ r+(c.hi : ℝ) by positivity)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 3*U+r by linarith [parameter_facts.1])]
  have hinc : MonotoneOn (weighted (c.slope : ℝ)) (Set.Icc (1-U) c.lo) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((weighted_continuous c.slope).mono (by intro r hr; exact ⟨hr.1,by linarith [hr.2]⟩))
      (fun r hr => (weighted_hasDerivAt c.slope (by
        have h : 1-U < r ∧ r < (c.lo : ℝ) := by simpa using hr
        exact ⟨h.1,by linarith [h.2]⟩)).hasDerivWithinAt)
    intro r hr
    have h : 1-U < r ∧ r < (c.lo : ℝ) := by simpa using hr
    exact (weightedDerivative_sign hQR ⟨h.1,by linarith [h.2]⟩).1 (hPL ⟨h.1.le,h.2.le⟩)
  have hdec : AntitoneOn (weighted (c.slope : ℝ)) (Set.Icc (c.hi : ℝ) (3*U)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((weighted_continuous c.slope).mono (by intro r hr; exact ⟨by linarith [hr.1],hr.2⟩))
      (fun r hr => (weighted_hasDerivAt c.slope (by
        have h : (c.hi : ℝ) < r ∧ r < 3*U := by simpa using hr
        exact ⟨by linarith [h.1],h.2⟩)).hasDerivWithinAt)
    intro r hr
    have h : (c.hi : ℝ) < r ∧ r < 3*U := by simpa using hr
    exact (weightedDerivative_sign hQR ⟨by linarith [h.1],h.2⟩).2 (hPH ⟨h.1.le,h.2.le⟩)
  have hAlpha : alpha (c.hi : ℝ) ≤ Real.pi*c.alphaUpper := by
    apply acos_upper c.alphaUpper ⟨ha0,ha1⟩
    have h : ((Exact.Interval.RationalTrig.cosTurnBounds (c.alphaUpper/2)).2 : ℝ) ≤
        ((alphaArg radiusUpperQ c.hi : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hca
    simpa [alphaArg,U,radiusUpper] using h
  have hDelta : delta (c.lo : ℝ) ≤ Real.pi*c.deltaUpper := by
    apply acos_upper c.deltaUpper ⟨hd0,hd1⟩
    have h : ((Exact.Interval.RationalTrig.cosTurnBounds (c.deltaUpper/2)).2 : ℝ) ≤
        ((deltaArg radiusUpperQ c.lo : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hcd
    simpa [deltaArg,U,radiusUpper] using h
  have hcritical {r : ℝ} (hr : r ∈ Set.Icc (c.lo : ℝ) (c.hi : ℝ)) :
      weighted (c.slope : ℝ) r ≤ Real.pi*c.price := by
    have hdomain : r ∈ Set.Icc (1-U) (3*U) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have ha := alpha_monotone hdomain hdomainHi hr.2
    have hd := delta_antitone hdomainLo hdomain hr.1
    have hp : ((c.slope : ℝ)+1)*c.alphaUpper+c.deltaUpper ≤ c.price := by
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_one] using (Rat.cast_le (K := ℝ).mpr hprice)
    have hm := mul_le_mul_of_nonneg_left (ha.trans hAlpha) (by linarith : 0 ≤ (c.slope : ℝ)+1)
    have hmp := mul_le_mul_of_nonneg_left hp Real.pi_pos.le
    unfold weighted
    nlinarith [hd.trans hDelta]
  intro r hr
  by_cases hl : r ≤ (c.lo : ℝ)
  · exact (hinc ⟨hr.1,hl⟩ ⟨hloR.le,le_rfl⟩ hl).trans (hcritical ⟨le_rfl,hordR.le⟩)
  · by_cases hh : (c.hi : ℝ) ≤ r
    · exact (hdec ⟨le_rfl,hhiR.le⟩ ⟨hh,hr.2⟩ hh).trans (hcritical ⟨hordR.le,le_rfl⟩)
    · exact hcritical ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hh).le⟩

end
end DiskCovering.N20.Lower.Classification.NormalForms.RootedLines
