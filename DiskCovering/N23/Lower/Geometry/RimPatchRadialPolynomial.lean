module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! A structural coefficient-16 radial inequality for one original
rim/patch chord of normalized length at most three. The denominator
clearing polynomial has a seven-term positive decomposition valid on
the whole nonnegative quadrant. Regrouping its cubic terms retains a
linear positive margin. On the original fixed square this proves the
stronger coefficient 3253/200. There is no interval subdivision,
numerical optimization or native acceptance gate.

Coefficient 17 was proposed during the derivation and is explicitly
rejected below by one exact negative point. It is not an accepted bound.
-/
namespace DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial

noncomputable section

def correction (u v : ℝ) : ℝ :=
  (u+2)*(v+1)*(u*(2-u)*(v+3)+v*(2-v)*(u+3))

def cleared (k u v : ℝ) : ℝ :=
  4*(u+v)*(u+v+6)*(u+3)*(v+3)-
    k*correction u v

/-- Seven nonnegative terms. The final term retains a strictly
positive residual coefficient; no upper bound on u or v is needed.
-/
def positiveTerms (u v : ℝ) : ℝ :=
  4*u^2*v^2*(u+v)+
    u*v*((u-v)^2+16*u^2+20*v^2)+
    (13*u+20*v)*(u-v)^2+7*u^2*v+5*v^3+
    (13*u-7*v)^2/5+(u+v)*((10*(u+v)-17)^2+11)/50

theorem sixteen_identity (u v : ℝ) : cleared 16 u v=4*positiveTerms u v := by
  unfold cleared correction positiveTerms
  ring

theorem sixteen_nonneg {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    0≤cleared 16 u v := by
  rw [sixteen_identity]
  unfold positiveTerms
  positivity

theorem sixteen_pos {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (hs : 0<u+v) :
    0<cleared 16 u v := by
  have hlast : 0<(u+v)*((10*(u+v)-17)^2+11)/50 := by positivity
  have hrest : 0≤4*u^2*v^2*(u+v)+
      u*v*((u-v)^2+16*u^2+20*v^2)+(13*u+20*v)*(u-v)^2+
        7*u^2*v+5*v^3+(13*u-7*v)^2/5 := by positivity
  rw [sixteen_identity]
  unfold positiveTerms
  linarith only [hlast,hrest]

/-- The same polynomial, regrouped to expose a linear margin. This
identity is valid over all real inputs; its right side is nonnegative
on the original nonnegative quadrant.
-/
theorem sixteen_residual_identity (u v : ℝ) :
    cleared 16 u v-(644/75)*(u+v)=
      4*(4*u^2*v^2*(u+v)+
        u*v*((u-v)^2+16*u^2+20*v^2)+
        (12*u+22*v)*(u-v)^2+2*v^2*(u+v)+
        (13*u-7*v)^2/5+(u+v)*(15*(u+v)-17)^2/75) := by
  unfold cleared correction
  ring

theorem sixteen_linear_margin {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    (644/75)*(u+v)≤cleared 16 u v := by
  apply sub_nonneg.mp
  rw [sixteen_residual_identity]
  positivity

/-- The correction term is bounded by a linear quantity on the fixed
box. The inner estimate needs only nonnegativity, because its deficit
from 6*(u+v) is 3*(u-v)^2+2*u*v+(u+v)*u*v.
-/
theorem correction_le {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
    (huhi : u≤7/8) (hvhi : v≤7/8) :
    correction u v≤(1035/32)*(u+v) := by
  have hinner : u*(2-u)*(v+3)+v*(2-v)*(u+3)≤6*(u+v) := by
    calc
      u*(2-u)*(v+3)+v*(2-v)*(u+3)=
          6*(u+v)-(3*(u-v)^2+2*u*v+(u+v)*u*v) := by ring
      _≤6*(u+v) := sub_le_self _ (by positivity)
  have hprod : (u+2)*(v+1)≤345/64 := by
    calc
      (u+2)*(v+1)≤(23/8)*(v+1) :=
        mul_le_mul_of_nonneg_right (by linarith only [huhi]) (by positivity)
      _≤(23/8)*(15/8) :=
        mul_le_mul_of_nonneg_left (by linarith only [hvhi]) (by norm_num)
      _=345/64 := by norm_num
  unfold correction
  calc
    (u+2)*(v+1)*(u*(2-u)*(v+3)+v*(2-v)*(u+3))≤
        (u+2)*(v+1)*(6*(u+v)) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _≤(345/64)*(6*(u+v)) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    _=(1035/32)*(u+v) := by ring

theorem enhanced_identity (u v : ℝ) :
    cleared (3253/200) u v=cleared 16 u v-(53/200)*correction u v := by
  unfold cleared
  ring

/-- The fixed rational improvement is extracted from the margin:
644/75-(53/200)*(1035/32)=299/19200. No division by u+v is used,
so this includes the origin of the fixed square.
-/
theorem enhanced_linear_margin {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
    (huhi : u≤7/8) (hvhi : v≤7/8) :
    (299/19200)*(u+v)≤cleared (3253/200) u v := by
  have h16:=sixteen_linear_margin hu hv
  have hK:=correction_le hu hv huhi hvhi
  rw [enhanced_identity]
  linarith only [h16,hK]

theorem enhanced_nonneg {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
    (huhi : u≤7/8) (hvhi : v≤7/8) :
    0≤cleared (3253/200) u v :=
  (show 0≤(299/19200)*(u+v) by positivity).trans
    (enhanced_linear_margin hu hv huhi hvhi)

/-- Exact refusal of the coefficient-17 proposal, at an interior
point of the originally proposed square [0,7/8]^2.
-/
theorem seventeen_rejected : cleared 17 (1/4) (3/8)=-(1215/8192 : ℝ) := by
  norm_num [cleared,correction]

/-- Radial upper bound for the squared original half-angle sine. -/
def radialHalfSine (t : ℝ) : ℝ := (t-3)*(5-t)/(16*t)

/-- The squared sine of half of the complementary angle with radii
t-1 and s-2 and normalized chord three, in cosine-law form.
-/
def complementaryHalfSine (t s : ℝ) : ℝ :=
  (1+((t-1)^2+(s-2)^2-9)/(2*(t-1)*(s-2)))/2

theorem normalized_difference_identity (k : ℝ) {t s : ℝ}
    (ht : 3≤t) (hs : 3≤s) :
    complementaryHalfSine t s-k*(radialHalfSine t+radialHalfSine s)=
      cleared k (t-3) (s-3)/(16*(t-1)*(s-2)*t*s) := by
  have ht0 : t≠0:=by linarith only [ht]
  have hs0 : s≠0:=by linarith only [hs]
  have ht1 : t-1≠0:=by linarith only [ht]
  have hs2 : s-2≠0:=by linarith only [hs]
  unfold complementaryHalfSine radialHalfSine cleared correction
  field_simp [ht0,hs0,ht1,hs2]
  ring

private theorem radial_denominator_pos {t s : ℝ} (ht : 3≤t) (hs : 3≤s) :
    0<16*(t-1)*(s-2)*t*s := by
  have ht0 : 0<t:=by linarith only [ht]
  have hs0 : 0<s:=by linarith only [hs]
  have ht1 : 0<t-1:=by linarith only [ht]
  have hs2 : 0<s-2:=by linarith only [hs]
  positivity

/-- Denominator-cleared interface in the SAME two physical radial
coordinates. The upper radial cap is unnecessary for this algebra.
-/
theorem normalized_half_sine_lower {t s : ℝ} (ht : 3≤t) (hs : 3≤s) :
    16*(radialHalfSine t+radialHalfSine s)≤complementaryHalfSine t s := by
  have hu : 0≤t-3:=by linarith only [ht]
  have hv : 0≤s-3:=by linarith only [hs]
  have h:=div_nonneg (sixteen_nonneg hu hv) (radial_denominator_pos ht hs).le
  rw [←normalized_difference_identity 16 ht hs] at h
  linarith only [h]

def radialMargin (t s : ℝ) : ℝ :=
  (644/75)*((t-3)+(s-3))/(16*(t-1)*(s-2)*t*s)

/-- The original coefficient-16 inequality with its explicit positive
radial remainder retained. This also has no upper radial cap.
-/
theorem normalized_half_sine_margin {t s : ℝ} (ht : 3≤t) (hs : 3≤s) :
    16*(radialHalfSine t+radialHalfSine s)+radialMargin t s≤
      complementaryHalfSine t s := by
  have hu : 0≤t-3:=by linarith only [ht]
  have hv : 0≤s-3:=by linarith only [hs]
  have h : radialMargin t s≤
      cleared 16 (t-3) (s-3)/(16*(t-1)*(s-2)*t*s) :=
    div_le_div_of_nonneg_right (sixteen_linear_margin hu hv)
      (radial_denominator_pos ht hs).le
  rw [←normalized_difference_identity 16 ht hs] at h
  linarith only [h]

/-- The stronger constant on the original fixed radial square. -/
theorem normalized_half_sine_enhanced {t s : ℝ} (ht : 3≤t) (hs : 3≤s)
    (hthi : t≤31/8) (hshi : s≤31/8) :
    (3253/200)*(radialHalfSine t+radialHalfSine s)≤
      complementaryHalfSine t s := by
  have hu : 0≤t-3:=by linarith only [ht]
  have hv : 0≤s-3:=by linarith only [hs]
  have huhi : t-3≤7/8:=by linarith only [hthi]
  have hvhi : s-3≤7/8:=by linarith only [hshi]
  have h:=div_nonneg (enhanced_nonneg hu hv huhi hvhi)
    (radial_denominator_pos ht hs).le
  rw [←normalized_difference_identity (3253/200) ht hs] at h
  linarith only [h]

/-- The actual trigonometric consumer supplies its two original
half-sine-square upper bounds. No root, angle or owner is replaced here.
-/
theorem normalized_half_sine_lower_of_bounds {t s a b : ℝ}
    (ht : 3≤t) (hs : 3≤s)
    (ha : a≤radialHalfSine t) (hb : b≤radialHalfSine s) :
    16*(a+b)≤complementaryHalfSine t s := by
  have h:=normalized_half_sine_lower ht hs
  linarith only [h,ha,hb]

theorem normalized_half_sine_margin_of_bounds {t s a b : ℝ}
    (ht : 3≤t) (hs : 3≤s)
    (ha : a≤radialHalfSine t) (hb : b≤radialHalfSine s) :
    16*(a+b)+radialMargin t s≤complementaryHalfSine t s := by
  have h:=normalized_half_sine_margin ht hs
  linarith only [h,ha,hb]

theorem normalized_half_sine_enhanced_of_bounds {t s a b : ℝ}
    (ht : 3≤t) (hs : 3≤s) (hthi : t≤31/8) (hshi : s≤31/8)
    (ha : a≤radialHalfSine t) (hb : b≤radialHalfSine s) :
    (3253/200)*(a+b)≤complementaryHalfSine t s := by
  have h:=normalized_half_sine_enhanced ht hs hthi hshi
  linarith only [h,ha,hb]

end
end DiskCovering.N23.Lower.Geometry.RimPatchRadialPolynomial
