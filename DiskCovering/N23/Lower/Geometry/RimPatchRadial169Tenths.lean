module

public import DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial

@[expose] public section

/-! Coefficient 169/10 on the entire original physical radial square.

The earlier 33/2 argument discarded a useful positive quartic. Retain
that term before completing the quadratic in d=13*u-7*v, s=u+v. The
resulting scalar cofactor has one negative fifth-degree term. The proved
physical bound s<=7/4 replaces it by a fourth-degree term, and one exact
completion at s=2/3 leaves a strictly positive rational constant.

There is no subdivision, parameter search, optimizer or numerical gate.
The upper radial bound is explicit; no all-quadrant claim is made.
-/
namespace DiskCovering.N23.Lower.Geometry.RimPatchRadial169Tenths

open DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial
noncomputable section

def coefficient (s : ℝ) : ℝ :=
  169/800+(2633/16000)*s-(1343/64000)*s^2

def linear (s : ℝ) : ℝ := -8719/6400+(4029/32000)*s

def constant (s : ℝ) : ℝ :=
  33/10-(6961/800)*s+(178381/32000)*s^2+(122213/64000)*s^3

def quadratic (s d : ℝ) : ℝ :=
  coefficient s*d^2+linear s*s^2*d+s*constant s

def remainder (u v : ℝ) : ℝ :=
  (169/1600)*v*(13*u-7*v)^2+
    u*v*((1521/160)*(u-v)^2+(169/40)*v^2)+
    (169/40)*u^2*v^2*(u+v)

def cofactor (s : ℝ) : ℝ :=
  5577/2000-(828853/160000)*s-(8282997/6400000)*s^2+
    (4257102959/1024000000)*s^3+(57965223/51200000)*s^4-
    (1803649/10240000)*s^5

def completion (x : ℝ) : ℝ :=
  (1026702301/192000000)*x^2-(2670711569/6912000000)*x+
    1599601207/10368000000

def quartic (s : ℝ) : ℝ :=
  (s-2/3)^2*((168733177/204800000)*s^2+
    (16145972417/3072000000)*s)+completion (s-2/3)

/-- The retained quartic and every other omitted term are displayed
as nonnegative expressions in the SAME two radial excesses. -/
theorem radial_decomposition (u v : ℝ) :
    cleared (169/10) u v=
      4*(quadratic (u+v) (13*u-7*v)+remainder u v) := by
  unfold cleared correction quadratic coefficient linear constant remainder
  ring

theorem cofactor_identity (s d : ℝ) :
    4*coefficient s*quadratic s d=
      (2*coefficient s*d+linear s*s^2)^2+s*cofactor s := by
  unfold quadratic coefficient linear constant cofactor
  ring

/-- This is where the actual physical upper bound is paid. -/
theorem cofactor_decomposition (s : ℝ) :
    cofactor s=quartic s+(1803649/10240000)*(7/4-s)*s^4 := by
  unfold cofactor quartic completion
  ring

/-- A single fixed rational completion; the last numerator is positive. -/
theorem completion_identity (x : ℝ) :
    4*(1026702301/192000000 : ℝ)*completion x=
      (2*(1026702301/192000000 : ℝ)*x-2670711569/6912000000)^2+
        150529466746500179711/47775744000000000000 := by
  unfold completion
  ring

theorem completion_pos (x : ℝ) : 0<completion x := by
  have hp : 0<4*(1026702301/192000000 : ℝ)*completion x := by
    rw [completion_identity]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by norm_num)
  have hc : 0≤4*(1026702301/192000000 : ℝ) := by norm_num
  by_contra! hn
  have hnonpos:=mul_nonpos_of_nonneg_of_nonpos hc hn
  linarith only [hp,hnonpos]

theorem quartic_pos {s : ℝ} (hs : 0≤s) : 0<quartic s := by
  have ht : 0≤(168733177/204800000 : ℝ)*s^2+
      (16145972417/3072000000)*s := by positivity
  unfold quartic
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) ht) (completion_pos _)

theorem cofactor_pos {s : ℝ} (hs : s∈Set.Icc (0 : ℝ) (7/4)) :
    0<cofactor s := by
  have ht : 0≤(1803649/10240000 : ℝ)*(7/4-s)*s^4 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2)) (pow_nonneg hs.1 4)
  rw [cofactor_decomposition]
  exact add_pos_of_pos_of_nonneg (quartic_pos hs.1) ht

theorem coefficient_pos {s : ℝ} (hs : s∈Set.Icc (0 : ℝ) (7/4)) :
    0<coefficient s := by
  have hlinear : 0≤(2633/16000 : ℝ)-(1343/64000)*s := by
    linarith only [hs.2]
  have hp:=mul_nonneg hs.1 hlinear
  unfold coefficient
  nlinarith only [hp]

theorem quadratic_nonneg {s : ℝ} (hs : s∈Set.Icc (0 : ℝ) (7/4)) (d : ℝ) :
    0≤quadratic s d := by
  have hc : 0<4*coefficient s:=mul_pos (by norm_num) (coefficient_pos hs)
  have hp : 0≤4*coefficient s*quadratic s d := by
    rw [cofactor_identity]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hs.1 (cofactor_pos hs).le)
  by_contra hn
  have hneg:=mul_neg_of_pos_of_neg hc (lt_of_not_ge hn)
  linarith only [hp,hneg]

theorem remainder_nonneg {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    0≤remainder u v := by
  unfold remainder
  positivity

/-- The whole original physical radial square, including its boundary. -/
theorem cleared_nonneg {u v : ℝ}
    (hu : u∈Set.Icc (0 : ℝ) (7/8)) (hv : v∈Set.Icc (0 : ℝ) (7/8)) :
    0≤cleared (169/10) u v := by
  have hs : u+v∈Set.Icc (0 : ℝ) (7/4) := by
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  rw [radial_decomposition]
  exact mul_nonneg (by norm_num)
    (add_nonneg (quadratic_nonneg hs _) (remainder_nonneg hu.1 hv.1))

/-- Denominator-cleared transport retains the same original t and s.
Both upper bounds are explicit and are supplied by closed_radial in
the physical consumer. -/
theorem normalized_half_sine_lower {t s : ℝ}
    (ht : t∈Set.Icc (3 : ℝ) (31/8)) (hs : s∈Set.Icc (3 : ℝ) (31/8)) :
    (169/10)*(radialHalfSine t+radialHalfSine s)≤
      complementaryHalfSine t s := by
  have hu : t-3∈Set.Icc (0 : ℝ) (7/8) := by
    constructor <;> linarith only [ht.1,ht.2]
  have hv : s-3∈Set.Icc (0 : ℝ) (7/8) := by
    constructor <;> linarith only [hs.1,hs.2]
  have ht0 : 0<t:=by linarith only [ht.1]
  have hs0 : 0<s:=by linarith only [hs.1]
  have ht1 : 0<t-1:=by linarith only [ht.1]
  have hs2 : 0<s-2:=by linarith only [hs.1]
  have hden : 0<16*(t-1)*(s-2)*t*s:=by positivity
  have h:=div_nonneg (cleared_nonneg hu hv) hden.le
  rw [←normalized_difference_identity (169/10) ht.1 hs.1] at h
  linarith only [h]

theorem normalized_half_sine_lower_of_bounds {t s a b : ℝ}
    (ht : t∈Set.Icc (3 : ℝ) (31/8)) (hs : s∈Set.Icc (3 : ℝ) (31/8))
    (ha : a≤radialHalfSine t) (hb : b≤radialHalfSine s) :
    (169/10)*(a+b)≤complementaryHalfSine t s := by
  have h:=normalized_half_sine_lower ht hs
  linarith only [h,ha,hb]

end
end DiskCovering.N23.Lower.Geometry.RimPatchRadial169Tenths
