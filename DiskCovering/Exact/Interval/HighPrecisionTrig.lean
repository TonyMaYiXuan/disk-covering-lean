module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Interval.Interval
public import Mathlib.Tactic



@[expose] public section

/-!
Forty-decimal rational pi bounds certified by the signs of cosine at two
rational arguments near pi/2.  The scalar sign check is pure arithmetic;
the continuous theorem uses cosine monotonicity on [0,pi].  The same 25
Taylor pairs already used by RationalTrig have remainder at most
`2*2^50/50!` for |x|≤2.  No decimal constant is assumed to equal pi.

The old RationalTrig acceptance functions are unchanged.  These sharper
small-angle checks are used only when a source row needs their precision.
-/

namespace DiskCovering.Exact.Interval.HighPrecisionTrig



def taylorError : ℚ := 2*(2:ℚ)^50/(Nat.factorial 50:ℚ)

structure PiCertificate where
  lower : ℚ
  upper : ℚ
  deriving Repr,DecidableEq

def checkPi (p : PiCertificate) : Bool :=
  decide (3<p.lower ∧ p.lower<p.upper ∧ p.upper<4 ∧
    taylorError<DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.lower/2) ∧
    DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.upper/2)< -taylorError)

def actualPi : PiCertificate :=
  ⟨31415926535897932384626433832795028841971/10^40,
   31415926535897932384626433832795028841972/10^40⟩

set_option maxRecDepth 100000 in
theorem actual_pi_check : checkPi actualPi=true := by native_decide

def piBounds : Bounds := ⟨actualPi.lower,actualPi.upper⟩
def piApprox : ℚ := (actualPi.lower+actualPi.upper)/2
def piError : ℚ := (actualPi.upper-actualPi.lower)/2

def error (a : ℚ) : ℚ := |a| * piError+taylorError
def sinCenter (a : ℚ) : ℚ := DiskCovering.Exact.Interval.RationalTrig.sinTaylor (piApprox*a)
def cosCenter (a : ℚ) : ℚ := DiskCovering.Exact.Interval.RationalTrig.cosTaylor (piApprox*a)

def checkSinPi (a : ℚ) (b : Bounds) : Bool :=
  if a=0 then decide (b.lo≤0 ∧ 0≤b.hi)
  else decide (|a|≤1/2 ∧ b.lo≤sinCenter a-error a ∧ sinCenter a+error a≤b.hi)

def checkCosPi (a : ℚ) (b : Bounds) : Bool :=
  if a=0 then decide (b.lo≤1 ∧ 1≤b.hi)
  else decide (|a|≤1/2 ∧ b.lo≤cosCenter a-error a ∧ cosCenter a+error a≤b.hi)

noncomputable section

theorem pi_sound {p : PiCertificate} (h:checkPi p=true) :
    (p.lower:ℝ)<Real.pi ∧ Real.pi<(p.upper:ℝ) := by
  obtain ⟨hlo,hord,hhi,hcoslo,hcoshi⟩ := of_decide_eq_true h
  have h₀ : |p.lower/2|≤(2:ℚ) := by rw [abs_of_pos (by linarith)]; linarith
  have h₁ : |p.upper/2|≤(2:ℚ) := by rw [abs_of_pos (by linarith)]; linarith
  have hc₀ := DiskCovering.Exact.Interval.RationalTrig.cosTaylor_error_bound (p.lower/2) 2
    (by norm_num) (by norm_num) h₀
  have hc₁ := DiskCovering.Exact.Interval.RationalTrig.cosTaylor_error_bound (p.upper/2) 2
    (by norm_num) (by norm_num) h₁
  change |Real.cos ((p.lower/2:ℚ):ℝ)-
    (DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.lower/2):ℝ)|≤(taylorError:ℝ) at hc₀
  change |Real.cos ((p.upper/2:ℚ):ℝ)-
    (DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.upper/2):ℝ)|≤(taylorError:ℝ) at hc₁
  have hp₀ : 0<Real.cos ((p.lower/2:ℚ):ℝ) := by
    have hb := (_root_.abs_le.mp hc₀).1
    have hs : (taylorError:ℝ)<(DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.lower/2):ℝ) := by exact_mod_cast hcoslo
    linarith
  have hp₁ : Real.cos ((p.upper/2:ℚ):ℝ)<0 := by
    have hb := (_root_.abs_le.mp hc₁).2
    have hs : (DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.upper/2):ℝ)< -(taylorError:ℝ) := by exact_mod_cast hcoshi
    linarith
  have hloR : (3:ℝ)<p.lower := by exact_mod_cast hlo
  have hordR : (p.lower:ℝ)<p.upper := by exact_mod_cast hord
  have hhiR : (p.upper:ℝ)<4 := by exact_mod_cast hhi
  have hπ := Real.pi_gt_three
  have hleft : ((p.lower/2:ℚ):ℝ)<Real.pi/2 := by
    by_contra hn
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi
      (show (0:ℝ)≤Real.pi/2 by positivity)
      (show ((p.lower/2:ℚ):ℝ)≤Real.pi by push_cast; linarith)
      (le_of_not_gt hn)
    rw [Real.cos_pi_div_two] at hh
    linarith
  have hright : Real.pi/2<((p.upper/2:ℚ):ℝ) := by
    by_contra hn
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi
      (show (0:ℝ)≤((p.upper/2:ℚ):ℝ) by push_cast; linarith)
      (show Real.pi/2≤Real.pi by linarith [Real.pi_pos]) (le_of_not_gt hn)
    rw [Real.cos_pi_div_two] at hh
    linarith
  push_cast at hleft hright
  constructor <;> linarith

theorem piBounds_contains : Contains piBounds Real.pi :=
  ⟨(pi_sound actual_pi_check).1.le,(pi_sound actual_pi_check).2.le⟩

theorem piApprox_error : |Real.pi-(piApprox:ℝ)|≤(piError:ℝ) := by
  have hh := pi_sound actual_pi_check
  rw [_root_.abs_le]
  dsimp only [piApprox,piError]
  push_cast
  constructor <;> linarith [hh.1,hh.2]

private theorem argument_error (a : ℚ) :
    |Real.pi*(a:ℝ)-((piApprox*a:ℚ):ℝ)|≤((|a| * piError:ℚ):ℝ) := by
  push_cast
  rw [←sub_mul,abs_mul]
  have hh := mul_le_mul_of_nonneg_right piApprox_error (abs_nonneg (a:ℝ))
  simpa only [mul_comm] using hh

private theorem argument_small {a : ℚ} (ha:|a|≤1/2) : |piApprox*a|≤2 := by
  have hp : |piApprox|≤4 := by norm_num [piApprox,actualPi]
  rw [abs_mul]
  have hh := mul_le_mul hp ha (abs_nonneg a) (by norm_num:0≤(4:ℚ))
  norm_num at hh
  exact hh

theorem sin_error {a : ℚ} (ha:|a|≤1/2) :
    |Real.sin (Real.pi*(a:ℝ))-(sinCenter a:ℝ)|≤(error a:ℝ) := by
  have ht := DiskCovering.Exact.Interval.RationalTrig.sinTaylor_error_bound (piApprox*a) 2
    (by norm_num) (by norm_num) (argument_small ha)
  have hl := Real.abs_sin_sub_sin_le (Real.pi*(a:ℝ)) ((piApprox*a:ℚ):ℝ)
  have hh := (abs_sub_le (Real.sin (Real.pi*(a:ℝ)))
    (Real.sin ((piApprox*a:ℚ):ℝ)) (sinCenter a:ℝ)).trans
      (add_le_add (hl.trans (argument_error a)) ht)
  simpa [sinCenter,error,taylorError] using hh

theorem cos_error {a : ℚ} (ha:|a|≤1/2) :
    |Real.cos (Real.pi*(a:ℝ))-(cosCenter a:ℝ)|≤(error a:ℝ) := by
  have ht := DiskCovering.Exact.Interval.RationalTrig.cosTaylor_error_bound (piApprox*a) 2
    (by norm_num) (by norm_num) (argument_small ha)
  have hl := Real.abs_cos_sub_cos_le (Real.pi*(a:ℝ)) ((piApprox*a:ℚ):ℝ)
  have hh := (abs_sub_le (Real.cos (Real.pi*(a:ℝ)))
    (Real.cos ((piApprox*a:ℚ):ℝ)) (cosCenter a:ℝ)).trans
      (add_le_add (hl.trans (argument_error a)) ht)
  simpa [cosCenter,error,taylorError] using hh

theorem checkSinPi_sound {a : ℚ} {b : Bounds} (h:checkSinPi a b=true) :
    Contains b (Real.sin (Real.pi*(a:ℝ))) := by
  by_cases ha:a=0
  · subst a
    have hh : b.lo≤0 ∧ 0≤b.hi := of_decide_eq_true (by simpa [checkSinPi] using h)
    simp only [Rat.cast_zero,mul_zero,Real.sin_zero]
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  · have hh : |a|≤1/2 ∧ b.lo≤sinCenter a-error a ∧ sinCenter a+error a≤b.hi :=
      of_decide_eq_true (by simpa [checkSinPi,ha] using h)
    have hs := _root_.abs_le.mp (sin_error hh.1)
    have hlo : (b.lo:ℝ)≤(sinCenter a:ℝ)-(error a:ℝ) := by exact_mod_cast hh.2.1
    have hhi : (sinCenter a:ℝ)+(error a:ℝ)≤(b.hi:ℝ) := by exact_mod_cast hh.2.2
    constructor <;> linarith [hs.1,hs.2]

theorem checkCosPi_sound {a : ℚ} {b : Bounds} (h:checkCosPi a b=true) :
    Contains b (Real.cos (Real.pi*(a:ℝ))) := by
  by_cases ha:a=0
  · subst a
    have hh : b.lo≤1 ∧ 1≤b.hi := of_decide_eq_true (by simpa [checkCosPi] using h)
    simp only [Rat.cast_zero,mul_zero,Real.cos_zero]
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  · have hh : |a|≤1/2 ∧ b.lo≤cosCenter a-error a ∧ cosCenter a+error a≤b.hi :=
      of_decide_eq_true (by simpa [checkCosPi,ha] using h)
    have hs := _root_.abs_le.mp (cos_error hh.1)
    have hlo : (b.lo:ℝ)≤(cosCenter a:ℝ)-(error a:ℝ) := by exact_mod_cast hh.2.1
    have hhi : (cosCenter a:ℝ)+(error a:ℝ)≤(b.hi:ℝ) := by exact_mod_cast hh.2.2
    constructor <;> linarith [hs.1,hs.2]

end
end DiskCovering.Exact.Interval.HighPrecisionTrig
