module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Tactic



@[expose] public section

/-!
Fifty-decimal pi bounds and signed, periodic rational trigonometric bounds.
The same fifty exponential Taylor terms are used with the sharper bound
|x|≤8/5.  Both pi endpoints are certified by their cosine signs.  Integer
periods and a possible pi shift reduce every rational angle to this small
argument domain; the checker rejects a failed reduction.  This precision
is sufficient to bind existing endpoint values with 1/40! error allowances.
-/

namespace DiskCovering.Exact.Interval.RationalTrig50



def taylorError : ℚ := 2*(8/5:ℚ)^50/(Nat.factorial 50:ℚ)

structure PiCertificate where
  lower : ℚ
  upper : ℚ
  deriving Repr,DecidableEq

def checkPi (p : PiCertificate) : Bool :=
  decide (3<p.lower ∧ p.lower<p.upper ∧ p.upper<16/5 ∧
    taylorError<DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.lower/2) ∧
    DiskCovering.Exact.Interval.RationalTrig.cosTaylor (p.upper/2)< -taylorError)

def actualPi : PiCertificate :=
  ⟨314159265358979323846264338327950288419716939937510/10^50,
   314159265358979323846264338327950288419716939937511/10^50⟩

set_option maxRecDepth 100000 in
theorem actual_pi_check : checkPi actualPi=true := by native_decide

def piBounds : Bounds := ⟨actualPi.lower,actualPi.upper⟩
def piApprox : ℚ := (actualPi.lower+actualPi.upper)/2
def piError : ℚ := (actualPi.upper-actualPi.lower)/2

def error (a : ℚ) : ℚ := |a| * piError+taylorError
def sinCenter (a : ℚ) : ℚ := DiskCovering.Exact.Interval.RationalTrig.sinTaylor (piApprox*a)
def cosCenter (a : ℚ) : ℚ := DiskCovering.Exact.Interval.RationalTrig.cosTaylor (piApprox*a)

def checkSmallSinPi (a : ℚ) (b : Bounds) : Bool :=
  if a=0 then decide (b.lo≤0 ∧ 0≤b.hi)
  else decide (|a|≤1/2 ∧ b.lo≤sinCenter a-error a ∧ sinCenter a+error a≤b.hi)

def checkSmallCosPi (a : ℚ) (b : Bounds) : Bool :=
  if a=0 then decide (b.lo≤1 ∧ 1≤b.hi)
  else decide (|a|≤1/2 ∧ b.lo≤cosCenter a-error a ∧ cosCenter a+error a≤b.hi)

noncomputable section

theorem pi_sound {p : PiCertificate} (h:checkPi p=true) :
    (p.lower:ℝ)<Real.pi ∧ Real.pi<(p.upper:ℝ) := by
  obtain ⟨hlo,hord,hhi,hcoslo,hcoshi⟩ := of_decide_eq_true h
  have h₀ : |p.lower/2|≤(8/5:ℚ) := by rw [abs_of_pos (by linarith)]; linarith
  have h₁ : |p.upper/2|≤(8/5:ℚ) := by rw [abs_of_pos (by linarith)]; linarith
  have hc₀ := DiskCovering.Exact.Interval.RationalTrig.cosTaylor_error_bound (p.lower/2) (8/5)
    (by norm_num) (by norm_num) h₀
  have hc₁ := DiskCovering.Exact.Interval.RationalTrig.cosTaylor_error_bound (p.upper/2) (8/5)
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
  have hhiR : (p.upper:ℝ)<16/5 := by
    have hc : (p.upper : ℝ) < ((16/5 : ℚ) : ℝ) := Rat.cast_lt.mpr hhi
    norm_num at hc
    exact hc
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

private theorem argument_small {a : ℚ} (ha:|a|≤1/2) : |piApprox*a|≤8/5 := by
  have hp : |piApprox|≤16/5 := by norm_num [piApprox,actualPi]
  rw [abs_mul]
  have hh := mul_le_mul hp ha (abs_nonneg a) (by norm_num:0≤(16/5:ℚ))
  norm_num at hh
  exact hh

theorem sin_error {a : ℚ} (ha:|a|≤1/2) :
    |Real.sin (Real.pi*(a:ℝ))-(sinCenter a:ℝ)|≤(error a:ℝ) := by
  have ht := DiskCovering.Exact.Interval.RationalTrig.sinTaylor_error_bound (piApprox*a) (8/5)
    (by norm_num) (by norm_num) (argument_small ha)
  have hl := Real.abs_sin_sub_sin_le (Real.pi*(a:ℝ)) ((piApprox*a:ℚ):ℝ)
  have hh := (abs_sub_le (Real.sin (Real.pi*(a:ℝ)))
    (Real.sin ((piApprox*a:ℚ):ℝ)) (sinCenter a:ℝ)).trans
      (add_le_add (hl.trans (argument_error a)) ht)
  simpa [sinCenter,error,taylorError] using hh

theorem cos_error {a : ℚ} (ha:|a|≤1/2) :
    |Real.cos (Real.pi*(a:ℝ))-(cosCenter a:ℝ)|≤(error a:ℝ) := by
  have ht := DiskCovering.Exact.Interval.RationalTrig.cosTaylor_error_bound (piApprox*a) (8/5)
    (by norm_num) (by norm_num) (argument_small ha)
  have hl := Real.abs_cos_sub_cos_le (Real.pi*(a:ℝ)) ((piApprox*a:ℚ):ℝ)
  have hh := (abs_sub_le (Real.cos (Real.pi*(a:ℝ)))
    (Real.cos ((piApprox*a:ℚ):ℝ)) (cosCenter a:ℝ)).trans
      (add_le_add (hl.trans (argument_error a)) ht)
  simpa [cosCenter,error,taylorError] using hh

theorem checkSmallSinPi_sound {a : ℚ} {b : Bounds} (h:checkSmallSinPi a b=true) :
    Contains b (Real.sin (Real.pi*(a:ℝ))) := by
  by_cases ha:a=0
  · subst a
    have hh : b.lo≤0 ∧ 0≤b.hi := of_decide_eq_true (by simpa [checkSmallSinPi] using h)
    simp only [Rat.cast_zero,mul_zero,Real.sin_zero]
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  · have hh : |a|≤1/2 ∧ b.lo≤sinCenter a-error a ∧ sinCenter a+error a≤b.hi :=
      of_decide_eq_true (by simpa [checkSmallSinPi,ha] using h)
    have hs := _root_.abs_le.mp (sin_error hh.1)
    have hlo : (b.lo:ℝ)≤(sinCenter a:ℝ)-(error a:ℝ) := by exact_mod_cast hh.2.1
    have hhi : (sinCenter a:ℝ)+(error a:ℝ)≤(b.hi:ℝ) := by exact_mod_cast hh.2.2
    constructor <;> linarith [hs.1,hs.2]

theorem checkSmallCosPi_sound {a : ℚ} {b : Bounds} (h:checkSmallCosPi a b=true) :
    Contains b (Real.cos (Real.pi*(a:ℝ))) := by
  by_cases ha:a=0
  · subst a
    have hh : b.lo≤1 ∧ 1≤b.hi := of_decide_eq_true (by simpa [checkSmallCosPi] using h)
    simp only [Rat.cast_zero,mul_zero,Real.cos_zero]
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  · have hh : |a|≤1/2 ∧ b.lo≤cosCenter a-error a ∧ cosCenter a+error a≤b.hi :=
      of_decide_eq_true (by simpa [checkSmallCosPi,ha] using h)
    have hs := _root_.abs_le.mp (cos_error hh.1)
    have hlo : (b.lo:ℝ)≤(cosCenter a:ℝ)-(error a:ℝ) := by exact_mod_cast hh.2.1
    have hhi : (cosCenter a:ℝ)+(error a:ℝ)≤(b.hi:ℝ) := by exact_mod_cast hh.2.2
    constructor <;> linarith [hs.1,hs.2]

end

/-- The chosen period is computed, while the small-angle check verifies
its actual range.  No theorem about the floor implementation is trusted. -/
def period (a : ℚ) : ℤ := ⌊(a+1/2)/2⌋
def oddShift (a : ℚ) : Bool := decide (1/2<a-2*(period a:ℚ))
def reduced (a : ℚ) : ℚ := a-2*(period a:ℚ)-(if oddShift a then 1 else 0)

def checkSinPi (a : ℚ) (b : Bounds) : Bool :=
  checkSmallSinPi (reduced a) (if oddShift a then negBounds b else b)
def checkCosPi (a : ℚ) (b : Bounds) : Bool :=
  checkSmallCosPi (reduced a) (if oddShift a then negBounds b else b)

noncomputable section

private theorem angle_reduction (a : ℚ) :
    Real.pi*(a:ℝ)=(Real.pi*(reduced a:ℝ)+(if oddShift a then Real.pi else 0))+
      (period a:ℝ)*(2*Real.pi) := by
  unfold reduced
  cases oddShift a <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    <;> push_cast <;> ring

private theorem sin_reduction (a : ℚ) :
    Real.sin (Real.pi*(a:ℝ))=
      if oddShift a then -Real.sin (Real.pi*(reduced a:ℝ))
      else Real.sin (Real.pi*(reduced a:ℝ)) := by
  rw [angle_reduction,Real.sin_add_int_mul_two_pi]
  cases oddShift a <;> simp [Real.sin_add]

private theorem cos_reduction (a : ℚ) :
    Real.cos (Real.pi*(a:ℝ))=
      if oddShift a then -Real.cos (Real.pi*(reduced a:ℝ))
      else Real.cos (Real.pi*(reduced a:ℝ)) := by
  rw [angle_reduction,Real.cos_add_int_mul_two_pi]
  cases oddShift a <;> simp [Real.cos_add]

theorem checkSinPi_sound {a : ℚ} {b : Bounds} (h:checkSinPi a b=true) :
    Contains b (Real.sin (Real.pi*(a:ℝ))) := by
  have hh:=checkSmallSinPi_sound h
  rw [sin_reduction]
  cases hs:oddShift a
  · simpa only [hs,Bool.false_eq_true,ite_false] using hh
  · have hn:=negBounds_contains (by simpa only [hs,ite_true] using hh)
    simpa [hs,negBounds] using hn

theorem checkCosPi_sound {a : ℚ} {b : Bounds} (h:checkCosPi a b=true) :
    Contains b (Real.cos (Real.pi*(a:ℝ))) := by
  have hh:=checkSmallCosPi_sound h
  rw [cos_reduction]
  cases hs:oddShift a
  · simpa only [hs,Bool.false_eq_true,ite_false] using hh
  · have hn:=negBounds_contains (by simpa only [hs,ite_true] using hh)
    simpa [hs,negBounds] using hn


end
end DiskCovering.Exact.Interval.RationalTrig50
