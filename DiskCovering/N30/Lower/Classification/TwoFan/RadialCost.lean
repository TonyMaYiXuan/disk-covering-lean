module

public import DiskCovering.N30.Lower.Classification.TwoFan.ShortFan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
open scoped BigOperators

def Q : ℚ := 10^9 / 218039432
def L : ℚ := Q-2
def M : ℚ := Q-1
def apertureCap : ℚ := 109903 / 500000

def load {α : Type*} [CommSemiring α] (a : α) : α := 8*a^2+50*a^4+500*a^6
def slope {α : Type*} [CommSemiring α] (a : α) : α := 16*a+200*a^3+3000*a^5

theorem radial_polynomial (a : ℝ) (ha : 0 ≤ a) (hc : a ≤ (apertureCap : ℝ))
    (hr : 0 ≤ 1-((Q : ℝ)*Real.sin a)^2) :
    load a ≤ (Q : ℝ)*Real.cos a - Real.sqrt (1-((Q : ℝ)*Real.sin a)^2) - M := by
  have hs := Real.sin_ge_sub_cube ha
  have hcap : a ≤ 0.219806 := by norm_num [apertureCap] at hc ⊢; exact hc
  have ha2 := mul_self_le_mul_self ha hcap
  have hlow : 0.9919*a ≤ Real.sin a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha2)]
  let v := (Q : ℝ)*Real.sin a
  let t := Real.sqrt (1-v^2)
  have hq : 0 < (Q : ℝ) := by norm_num [Q]
  have hbase : 0 ≤ ((Q : ℝ)*0.9919)*a := by positivity
  have hv : ((Q : ℝ)*0.9919)*a ≤ v := by
    dsimp [v]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlow hq.le
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 1-v^2 := Real.sq_sqrt hr
  have hid : 1-t - (v^2/2+v^4/8+v^6/16) =
      (t-1)^4*(t^2+4*t+5)/16 := by
    have hv2 : v^2 = 1-t^2 := by linarith
    rw [show v^4 = (v^2)^2 by ring, show v^6 = (v^2)^3 by ring, hv2]
    ring
  have hdiff : v^2/2+v^4/8+v^6/16 ≤ 1-t := by
    have hn : 0 ≤ (t-1)^4*(t^2+4*t+5)/16 := by positivity
    linarith
  have hpower (k : ℕ) := pow_le_pow_left₀ hbase hv k
  have hco := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=a)) hq.le
  have comp : load a ≤
      (((Q : ℝ)*0.9919)*a)^2/2 + (((Q : ℝ)*0.9919)*a)^4/8 +
      (((Q : ℝ)*0.9919)*a)^6/16 - (Q : ℝ)*a^2/2 := by
    dsimp [Q,load]
    push_cast
    nlinarith only [sq_nonneg a, show 0 ≤ a^4 by positivity, show 0 ≤ a^6 by positivity]
  change load a ≤ (Q : ℝ)*Real.cos a-t-(M : ℝ)
  have hm : (M : ℝ) = (Q : ℝ)-1 := by simp [M]
  rw [hm]
  linarith only [comp,hpower 2,hpower 4,hpower 6,hco,hdiff]

theorem tangent (a v : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    load v + slope v*(a-v) ≤ load a := by
  have hid : load a-load v-slope v*(a-v) =
      (a-v)^2*(8+50*(a^2+2*a*v+3*v^2)+
        500*(a^4+2*a^3*v+3*a^2*v^2+4*a*v^3+5*v^4)) := by unfold slope load; ring
  have hnon : 0 ≤ (a-v)^2*(8+50*(a^2+2*a*v+3*v^2)+
        500*(a^4+2*a^3*v+3*a^2*v^2+4*a*v^3+5*v^4)) := by positivity
  linarith

def intercept {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (k μ v A : α) : α := k*(load v-v*slope v) + min 0 (k*slope v-μ)*A

theorem priced (k μ v a A : ℝ) (hk : 0 ≤ k) (hv : 0 ≤ v) (ha : 0 ≤ a) (hA : a ≤ A) :
    μ*a+intercept k μ v A ≤ k*load a := by
  have htan := mul_le_mul_of_nonneg_left (tangent a v ha hv) hk
  unfold intercept
  rcases le_total 0 (k*slope v-μ) with hp|hn
  · rw [min_eq_left hp]
    nlinarith [mul_nonneg hp ha]
  · rw [min_eq_right hn]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hA)]

end DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
