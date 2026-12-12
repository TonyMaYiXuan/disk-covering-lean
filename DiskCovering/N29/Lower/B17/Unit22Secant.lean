module

public import DiskCovering.N29.Lower.B17.Unit22
meta import DiskCovering.N29.Lower.B17.Unit22

@[expose] public section

/-! Pointwise centered-winding estimates at all four step lengths used by the
two physical switch matrices of the single-ear unit. Angles are in radians. -/

namespace DiskCovering.N29.Lower.B17.B17Unit22

private def curvature (w : CenteredForm) : ℚ :=
  match w.step with
  | 1 => 11/400
  | 2 => 27/500
  | 3 => 33/400
  | _ => 11/100

private def meanTurn (w : CenteredForm) : ℚ := (w.step : ℚ) / 17

private def width (w : CenteredForm) : ℚ := 79/1000*(w.step : ℚ)

private def eps : ℚ := 1/10^12

/-- Pure rational comparisons using the frozen 25-term Taylor interval at k/17.
Both signs are checked, including the negative imaginary coefficient for k=4. -/
private def checked (w : CenteredForm) : Bool := Id.run do
  let c := curvature w
  let u := meanTurn w
  let b := width w
  let dc := (w.step : ℚ)*turnCap-u
  let co := Exact.Interval.RationalTrig.cosTurnBounds u
  let si := Exact.Interval.RationalTrig.sinTurnBounds u
  return decide (0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ c ∧ 0 ≤ dc ∧
    2*(16/5)*dc ≤ b ∧ b ≤ 8/25 ∧ b/6 ≤ 2*c*(497/1000)^2 ∧
    w.diag = -c/2-4*eps ∧ 4*(w.re-eps) ≤ c*co.1+si.1 ∧
    c*co.2+si.2 ≤ 4*(w.re+eps) ∧ 4*(w.im-eps) ≤ co.1-c*si.2 ∧
    co.2-c*si.1 ≤ 4*(w.im+eps))

private theorem checked_four (w : CenteredForm)
    (h : w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4) : checked w = true := by
  rcases h with rfl | rfl | rfl | rfl <;> native_decide

private theorem support {b c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ b) (hb : b ≤ 8/25)
    (hcovers : b/6 ≤ 2*c*(497/1000)^2) :
    x ≤ Real.sin x + c*(1-Real.cos x) := by
  by_cases hneg : x ≤ 0
  · linarith [Real.le_sin hneg, mul_nonneg hc (sub_nonneg.mpr (Real.cos_le_one x))]
  have h0 : 0 ≤ x := le_of_not_ge hneg
  have hsmall := hx.trans hb
  have hdiff := mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 8/25+x by linarith)
  have hcube := mul_nonneg h0 hdiff
  have hhalf := Real.sin_ge_sub_cube (show 0 ≤ x/2 by linarith)
  have hlo : (497/1000 : ℝ)*x ≤ Real.sin (x/2) := by nlinarith only [hhalf, hcube, h0]
  have hsq := pow_le_pow_left₀ (show 0 ≤ (497/1000 : ℝ)*x by positivity) hlo 2
  have hcos := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2)=x by ring] at hcos
  have hquadratic : 2*(497/1000*x)^2 ≤ 1-Real.cos x := by nlinarith only [hsq, hcos]
  have hturn := mul_le_mul_of_nonneg_left hquadratic hc
  have hwidth := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  have hprice := mul_le_mul_of_nonneg_right hcovers (sq_nonneg x)
  nlinarith only [Real.sin_ge_sub_cube h0, hwidth, hprice, hturn]

private theorem rounded (t m c re im d e : ℝ)
    (hd : d = -c/2 - 4*e)
    (ha : |re-(c*Real.cos m+Real.sin m)/4| ≤ e)
    (hb : |im-(Real.cos m-c*Real.sin m)/4| ≤ e) :
    d + 2*re*Real.cos t - 2*im*Real.sin t ≤
      -(Real.sin (t-m)+c*(1-Real.cos (t-m)))/2 := by
  let a := (c*Real.cos m+Real.sin m)/4
  let b := (Real.cos m-c*Real.sin m)/4
  have hRe : |(re-a)*Real.cos t| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)).trans ha
  have hIm : |(im-b)*Real.sin t| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)).trans hb
  have hid : -(Real.sin (t-m)+c*(1-Real.cos (t-m)))/2 =
      -c/2+2*a*Real.cos t-2*b*Real.sin t := by
    rw [Real.sin_sub, Real.cos_sub]
    dsimp [a,b]
    ring
  rw [hid, hd]
  nlinarith only [(abs_le.mp hRe).2, (abs_le.mp hIm).1]

/-- A single directed pair from either actual switch packet. The mean is its
degree-one winding angle, with the same sign as the matrix imaginary part. -/
theorem centered_term_le (w : CenteredForm) (h : w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4)
    (t : ℝ) (ht : t ≤ 2*Real.pi*((w.step : ℝ)*(turnCap : ℝ))) :
    (w.diag : ℝ)+2*(w.re : ℝ)*Real.cos t-2*(w.im : ℝ)*Real.sin t ≤
      -(t-2*Real.pi*((w.step : ℝ)/17))/2 := by
  let c := curvature w
  let u := meanTurn w
  let b := width w
  let co := Exact.Interval.RationalTrig.cosTurnBounds u
  let si := Exact.Interval.RationalTrig.sinTurnBounds u
  let m : ℝ := 2*Real.pi*(u : ℝ)
  have hh := checked_four w h
  change decide (0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ c ∧ 0 ≤ (w.step : ℚ)*turnCap-u ∧
    2*(16/5)*((w.step : ℚ)*turnCap-u) ≤ b ∧ b ≤ 8/25 ∧ b/6 ≤ 2*c*(497/1000)^2 ∧
    w.diag = -c/2-4*eps ∧ 4*(w.re-eps) ≤ c*co.1+si.1 ∧
    c*co.2+si.2 ≤ 4*(w.re+eps) ∧ 4*(w.im-eps) ≤ co.1-c*si.2 ∧
    co.2-c*si.1 ≤ 4*(w.im+eps)) = true at hh
  obtain ⟨hu0, hu1, hcq, hdcq, hwq, hbq, hpq, hdq, hrlo, hrhi, hilo, hihi⟩ := of_decide_eq_true hh
  have hc : 0 ≤ (c : ℝ) := by exact_mod_cast hcq
  have hdc : 0 ≤ (w.step : ℝ)*(turnCap : ℝ)-(u : ℝ) := by exact_mod_cast hdcq
  have hw : 2*(16/5)*((w.step : ℝ)*(turnCap : ℝ)-(u : ℝ)) ≤ (b : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]
      using (show (_ : ℝ) ≤ _ from Rat.cast_le.mpr hwq)
  have hb : (b : ℝ) ≤ 8/25 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (show (_ : ℝ) ≤ _ from Rat.cast_le.mpr hbq)
  have hp : (b : ℝ)/6 ≤ 2*(c : ℝ)*(497/1000)^2 := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      using (show (_ : ℝ) ≤ _ from Rat.cast_le.mpr hpq)
  have hd : (w.diag : ℝ) = -(c : ℝ)/2-4*(eps : ℝ) := by exact_mod_cast hdq
  have hπ : 2*Real.pi ≤ 2*(16/5) := by linarith [Real.pi_lt_d2]
  have hx₀ := mul_le_mul_of_nonneg_right hπ hdc
  have hx : t-m ≤ (b : ℝ) := by dsimp [m]; nlinarith only [ht, hx₀, hw]
  have hsup := support hc hx hb hp
  have hs := Exact.Interval.RationalTrig.sinTurn_enclosed u ⟨hu0,hu1⟩
  have hco := Exact.Interval.RationalTrig.cosTurn_enclosed u ⟨hu0,hu1⟩
  change (si.1 : ℝ) ≤ Real.sin m ∧ Real.sin m ≤ (si.2 : ℝ) at hs
  change (co.1 : ℝ) ≤ Real.cos m ∧ Real.cos m ≤ (co.2 : ℝ) at hco
  have r₁ : 4*((w.re : ℝ)-(eps : ℝ)) ≤ (c : ℝ)*(co.1 : ℝ)+(si.1 : ℝ) := by exact_mod_cast hrlo
  have r₂ : (c : ℝ)*(co.2 : ℝ)+(si.2 : ℝ) ≤ 4*((w.re : ℝ)+(eps : ℝ)) := by exact_mod_cast hrhi
  have i₁ : 4*((w.im : ℝ)-(eps : ℝ)) ≤ (co.1 : ℝ)-(c : ℝ)*(si.2 : ℝ) := by exact_mod_cast hilo
  have i₂ : (co.2 : ℝ)-(c : ℝ)*(si.1 : ℝ) ≤ 4*((w.im : ℝ)+(eps : ℝ)) := by exact_mod_cast hihi
  have ha : |(w.re : ℝ)-((c : ℝ)*Real.cos m+Real.sin m)/4| ≤ (eps : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith only [r₁, r₂, hs.1, hs.2,
      mul_le_mul_of_nonneg_left hco.1 hc, mul_le_mul_of_nonneg_left hco.2 hc]
  have hi : |(w.im : ℝ)-(Real.cos m-(c : ℝ)*Real.sin m)/4| ≤ (eps : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith only [i₁, i₂, hco.1, hco.2,
      mul_le_mul_of_nonneg_left hs.1 hc, mul_le_mul_of_nonneg_left hs.2 hc]
  have hform := rounded t m c w.re w.im w.diag eps hd ha hi
  have hm : m = 2*Real.pi*((w.step : ℝ)/17) := by simp [m,u,meanTurn]
  rw [← hm]
  linarith only [hform, hsup]

end DiskCovering.N29.Lower.B17.B17Unit22
