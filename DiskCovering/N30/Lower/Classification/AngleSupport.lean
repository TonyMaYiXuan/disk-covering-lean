module

public import DiskCovering.N30.Root.Comparison
meta import DiskCovering.N30.Root.Comparison
public import DiskCovering.N30.Configuration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.N30.Configuration

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.AngleSupport
open Root (upperRadius upperRadiusQ)

/-- Coefficient in the bound for twice the oriented area of an actual face. -/
def charge : ℚ := 13 / 5 * upperRadiusQ ^ 2

def slope : ℚ := 1063 / 1000

def cosBound (l : ℚ) : ℚ := 1 - l^2/8 + l^4/384

/-- Rational search only supplies a candidate lower bound for the geometric mean of
neighbor radii. All its required properties are rechecked by `leaf`. -/
def lowerRoot (c : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    let m := (lo + hi) / 2
    if 2*c*m < m^2 + 1 - upperRadiusQ^2 then lowerRoot c n m hi
    else lowerRoot c n lo m

def leaf (m q l u : ℚ) : Bool :=
  let c := cosBound l
  let k := lowerRoot c 18 0 c
  decide (m*u ≤ q ∨ c^2 < 1-upperRadiusQ^2 ∨
    (0 ≤ k ∧ k ≤ c ∧ 2*c*k < k^2+1-upperRadiusQ^2 ∧ 0 ≤ l-u^3/6 ∧
      m*u ≤ k^2 * (l-u^3/6) + q))

def check (m q : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, l, u => leaf m q l u
  | n+1, l, u => leaf m q l u || (check m q n l ((l+u)/2) && check m q n ((l+u)/2) u)

theorem checked : check slope charge 10 0 (1/2) = true := by native_decide

def fifteenSlope : ℚ := 183/100

def fifteenCharge : ℚ := 8571/20000

theorem fifteen_checked : check fifteenSlope fifteenCharge 13 0 (1/2) = true := by native_decide

theorem cos_half_upper {g : ℝ} (hg : 0 ≤ g) (hmax : g ≤ 1/2) :
    Real.cos (g/2) ≤ 1 - (1243/10000 : ℝ) * g^2 := by
  have hsmall : (g/4)^2 ≤ (1/8 : ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hs := Real.sin_ge_sub_cube (x := g/4) (by linarith)
  have hm := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ g / 4 by linarith)
  have hl : (383/1536 : ℝ)*g ≤ Real.sin (g/4) := by nlinarith only [hs,hm]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (383/1536 : ℝ)*g) hl 2
  have he := Real.cos_two_mul (g/4)
  have hcircle := Real.sin_sq_add_cos_sq (g/4)
  rw [show 2*(g/4) = g/2 by ring] at he
  nlinarith only [hp,he,hcircle,sq_nonneg g]

theorem interval_cos {l : ℚ} {g : ℝ} (hl : 0≤l) (hg : (l:ℝ)≤g) (hmax : g≤1/2) :
    Real.cos (g/2) ≤ (cosBound l:ℝ) := by
  let x:ℝ:=(l:ℝ)/4
  have hl' : (0 : ℝ) ≤ (l : ℝ) := Rat.cast_nonneg.mpr hl
  have hx : 0≤x := by dsimp [x]; linarith
  have hx1 : x≤1 := by dsimp [x]; linarith
  have hx2 : x^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hx hx1 2
  have hp : 0≤x-x^3/6 := by nlinarith only [hx,mul_le_mul_of_nonneg_left hx2 hx]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤x by linarith [Real.pi_pos])
    (show g/4≤Real.pi/2 by linarith [Real.pi_gt_three])
    (show x≤g/4 by dsimp [x]; linarith)
  have H := pow_le_pow_left₀ hp ((Real.sin_ge_sub_cube hx).trans hsin) 2
  have he := Real.cos_two_mul (g/4)
  rw [show 2*(g/4)=g/2 by ring] at he
  have hc := Real.sin_sq_add_cos_sq (g/4)
  dsimp [cosBound]; push_cast
  dsimp only [x] at H
  nlinarith only [H,he,hc,sq_nonneg ((l:ℝ)^3)]

private theorem leaf_sound {m q l u : ℚ} (hm0 : 1 ≤ m) {h g : ℝ} (hc : leaf m q l u = true)
    (hl0 : 0 ≤ l) (hlu : (l : ℝ) ≤ g) (hgu : g ≤ (u : ℝ)) (hmax : g ≤ 1/2)
    (hh : 0 ≤ h) (hgeo : h^2 + 1 - upperRadius^2 ≤ 2*h*Real.cos (g/2)) :
    (m : ℝ)*g ≤ h^2*Real.sin g + (q : ℝ) := by
  let c := cosBound l
  let k := lowerRoot c 18 0 c
  have hrow : m*u ≤ q ∨ c^2 < 1-upperRadiusQ^2 ∨
      (0 ≤ k ∧ k ≤ c ∧ 2*c*k < k^2+1-upperRadiusQ^2 ∧ 0 ≤ l-u^3/6 ∧
        m*u ≤ k^2*(l-u^3/6)+q) := of_decide_eq_true hc
  have hl : (0 : ℝ) ≤ (l : ℝ) := Rat.cast_nonneg.mpr hl0
  have hg := hl.trans hlu
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hg (by linarith [Real.pi_gt_d2])
  have hsg := mul_le_mul_of_nonneg_left hgu (Rat.cast_nonneg.mpr (by linarith : 0 ≤ m))
  rcases hrow with hcheap | himpossible | ⟨hk0,hkc,hroot,hsl,hprice⟩
  · have hcost : (m : ℝ)*(u : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcheap
    linarith [mul_nonneg (sq_nonneg h) hsin]
  all_goals
    have hcos : Real.cos (g/2) ≤ (c : ℝ) := by
      exact interval_cos hl0 hlu hmax
    have hq := hgeo.trans (mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*h by linarith))
  · have he : (c : ℝ)^2 < 1-upperRadius^2 := by
      change (c : ℝ)^2 < 1-(upperRadiusQ : ℝ)^2
      exact_mod_cast himpossible
    nlinarith only [he,hq,sq_nonneg (h-(c : ℝ))]
  · have hk : (0 : ℝ) ≤ (k : ℝ) := Rat.cast_nonneg.mpr hk0
    have hkc' : (k : ℝ) ≤ (c : ℝ) := Rat.cast_le.mpr hkc
    have hp : 2*(c : ℝ)*(k : ℝ) < (k : ℝ)^2+1-upperRadius^2 := by
      change 2*(c : ℝ)*(k : ℝ) < (k : ℝ)^2+1-(upperRadiusQ : ℝ)^2
      exact_mod_cast hroot
    have hkh : (k : ℝ) ≤ h := by
      by_contra! hlt
      have hprod := mul_nonneg (sub_nonneg.mpr hlt.le)
        (show 0 ≤ 2*(c : ℝ)-h-(k : ℝ) by linarith)
      nlinarith only [hprod,hp,hq]
    have hsl' : (0 : ℝ) ≤ (l : ℝ) - (u : ℝ)^3/6 := by exact_mod_cast hsl
    have hsine : (l : ℝ) - (u : ℝ)^3/6 ≤ Real.sin g := by
      linarith [pow_le_pow_left₀ hg hgu 3, Real.sin_ge_sub_cube hg]
    have hm := mul_le_mul (pow_le_pow_left₀ hk hkh 2) hsine hsl' (sq_nonneg h)
    have hp' : (m : ℝ)*(u : ℝ) ≤ (k : ℝ)^2*((l : ℝ)-(u : ℝ)^3/6)+(q : ℝ) := by
      exact_mod_cast hprice
    linarith only [hp',hm,hsg]

private theorem check_sound {m q : ℚ} (hm0 : 1 ≤ m) (depth : ℕ) {l u : ℚ} {h g : ℝ}
    (hc : check m q depth l u = true) (hl : 0 ≤ l) (hlu : (l : ℝ) ≤ g) (hgu : g ≤ (u : ℝ))
    (hmax : g ≤ 1/2) (hh : 0 ≤ h) (hgeo : h^2+1-upperRadius^2 ≤ 2*h*Real.cos (g/2)) :
    (m : ℝ)*g ≤ h^2*Real.sin g+(q : ℝ) := by
  induction depth generalizing l u with
  | zero => exact leaf_sound hm0 hc hl hlu hgu hmax hh hgeo
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp hc with hleaf | hsplit
    · exact leaf_sound hm0 hleaf hl hlu hgu hmax hh hgeo
    obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp hsplit
    by_cases hmid : g ≤ (((l+u)/2 : ℚ) : ℝ)
    · exact ih hleft hl hlu hmid
    · have hl' : (l : ℝ) ≤ (u : ℝ) := hlu.trans hgu
      have hu' : l ≤ u := Rat.cast_le.mp hl'
      exact ih hright (by linarith : 0 ≤ (l+u)/2) (le_of_not_ge hmid) hgu

theorem affine_support {m q : ℚ} {d : ℕ} (hc : check m q d 0 (1/2) = true)
    (hm0 : 1 ≤ m) (hq0 : 0 ≤ q) {h g : ℝ} (hgap : |g| ≤ 1/2) (hh : 0 ≤ h) (hunit : h ≤ 1)
    (hgeo : h^2+1-upperRadius^2 ≤ 2*h*Real.cos (g/2)) :
    (m : ℝ)*g ≤ h^2*Real.sin g+(q : ℝ) := by
  rcases le_total 0 g with hg | hg
  · exact check_sound hm0 d hc (by norm_num) (by simpa using hg)
      (by simpa using (abs_le.mp hgap).2) (abs_le.mp hgap).2 hh hgeo
  · have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hg (by linarith [(abs_le.mp hgap).1, Real.pi_gt_d2])
    have hle := Real.sin_le (neg_nonneg.mpr hg)
    rw [Real.sin_neg] at hle
    have hs : h^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hunit) (show 0 ≤ 1+h by linarith)]
    have hp := mul_le_mul_of_nonpos_right hs hsin
    have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hprice : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
    linarith [mul_le_mul_of_nonpos_right hm hg]

end DiskCovering.N30.Lower.Classification.AngleSupport
