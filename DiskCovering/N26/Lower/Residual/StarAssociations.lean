module

public import DiskCovering.N26.Lower.Residual.StarEnvelope
public import DiskCovering.N26.Lower.Residual.ShellTurns
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Envelope
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length)
open Geometry.Radial (sqDist_swap)

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical Geometry.Wheel.RelativeBoundaryAngle Energy.Analytic.RadialEndpointCapacity Energy.Analytic.TriangleCapacity Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

abbrev Q : ℚ := 1000000000/234700091
abbrev pOuter : ℚ := 729/1000
abbrev pStar : ℚ := 459/1000
abbrev pTest : ℚ := 301/2000
abbrev testR : ℚ := 14/5
abbrev ordinaryNear : ℚ := 7677/10000
abbrev ordinaryFar : ℚ := 6209/10000
abbrev unused : ℚ := 17282/100000
abbrev repeatFix : ℚ := -857/10000

def shellLimit (near : Bool) : ℚ := if near then ordinaryNear else ordinaryFar
def ownerCost (o : ℝ) : ℝ := (pOuter:ℝ)*testAperture (Q:ℝ) o+(pTest:ℝ)*testAperture (testR:ℝ) o

def circleCos (R t : ℚ) : ℚ := (R^2+t^2-1)/(2*R*t)

private theorem mono_cos {R u v : ℝ} (hr : 0<R) (hu : 0<u) (hv : 0<v)
    (sign : 0≤(v-u)*(u*v-(R^2-1))) :
    (R^2+u^2-1)/(2*R*u)≤(R^2+v^2-1)/(2*R*v) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hr.le) sign]

def tangentCos (R : ℚ) : ℚ := (rootI (pointBounds (1-1/R^2))).lo

theorem tangentCos_sound {R : ℚ} (_hr : 1<R) : (tangentCos R:ℝ)≤Real.cos (Real.arcsin (1/(R:ℝ))) := by
  rw [Real.cos_arcsin]
  have inside := rootI_sound (pointBounds_contains (1-1/R^2))
  dsimp only [tangentCos]
  convert inside.1 using 1
  push_cast
  ring_nf

def testUp (R : ℚ) (t : Bounds) : ℚ := arccosUp
  (if t.hi^2 ≤ R^2-1 then circleCos R t.hi else if R^2-1 ≤ t.lo^2 then circleCos R t.lo
    else tangentCos R)

theorem testUp_sound {R : ℚ} (hr : 1<R) {t : Bounds} (hp : 0<t.lo) {T : ℝ}
    (ht : Contains t T) : testAperture (R:ℝ) T≤(testUp R t:ℝ) := by
  have rpos : (0:ℝ)<R := by exact_mod_cast (lt_trans zero_lt_one hr)
  have tpos : (0:ℝ)<t.lo := by exact_mod_cast hp
  have Tpos := tpos.trans_le ht.1
  rw [testAperture,ite_eq_right Tpos.ne']
  apply arccosUp_sound
  split_ifs with upper lower
  · have h := mul_le_mul_of_nonneg_right ht.2 (Tpos.le.trans ht.2)
    have d : (t.hi:ℝ)^2≤(R:ℝ)^2-1 := by exact_mod_cast upper
    have cmp := mono_cos (u:=(t.hi:ℝ)) (v:=T) rpos (Tpos.trans_le ht.2) Tpos
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) (by nlinarith only [h,d]))
    simpa only [circleCos,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_mul,
      Rat.cast_one,Rat.cast_ofNat] using cmp
  · have h := mul_le_mul_of_nonneg_left ht.1 tpos.le
    have d : (R:ℝ)^2-1≤(t.lo:ℝ)^2 := by exact_mod_cast lower
    have cmp := mono_cos rpos tpos Tpos
      (mul_nonneg (sub_nonneg.mpr ht.1) (by nlinarith only [h,d]))
    simpa only [circleCos,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_mul,
      Rat.cast_one,Rat.cast_ofNat] using cmp
  · let v := Real.sqrt ((R:ℝ)^2-1)
    have r1 : (1:ℝ)<R := by exact_mod_cast hr
    have pv : 0<v := Real.sqrt_pos.mpr (by nlinarith only [mul_self_lt_mul_self zero_le_one r1])
    have sq : v^2=(R:ℝ)^2-1 := Real.sq_sqrt (by nlinarith only [mul_self_lt_mul_self zero_le_one r1])
    have e : Real.cos (Real.arcsin (1/(R:ℝ)))=v/(R:ℝ) := by
      rw [Real.cos_arcsin]
      have hs : (v/(R:ℝ))^2=1-(1/(R:ℝ))^2 := by field_simp [rpos.ne']; nlinarith only [sq]
      rw [←hs,Real.sqrt_sq (div_pos pv rpos).le]
    apply (tangentCos_sound hr).trans
    rw [e]
    apply (div_le_div_iff₀ rpos (by positivity)).2
    nlinarith only [mul_nonneg rpos.le (sq_nonneg (T-v)),congrArg (fun x : ℝ => (R:ℝ)*x) sq]

def radiusCap (r : ℚ) : ℚ := arccosUp (tangentCos r)

theorem radiusCap_sound {r : ℚ} (hr : 1<r) : Real.arcsin (1/(r:ℝ))≤(radiusCap r:ℝ) := by
  have pos : (0:ℝ)<r := by exact_mod_cast (lt_trans zero_lt_one hr)
  have v := arccosUp_sound (tangentCos_sound hr)
  rw [Real.arccos_cos (Real.arcsin_nonneg.mpr (by positivity))
    ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos]))] at v
  exact v

def endpointUp (o t : Bounds) : ℚ :=
  let u := o.lo-1
  min (radiusCap t.lo)
    (if t.hi^2≤u^2+1 then testUp u t else radiusCap u)

theorem endpointUp_sound {o t : Bounds} (ho : 2<o.lo) (ht : 1<t.lo)
    {w x : Point} (hw : workingUpper*((o.lo:ℝ)-1)≤length w)
    (hx : Contains t (length x/workingUpper)) (rod : sqDist x w≤workingUpper^2) :
    angle w x ≤ (endpointUp o t:ℝ) := by
  have U := workingUpper_pos
  have o1 : (1:ℝ)<(o.lo:ℝ)-1 := by exact_mod_cast (show (1:ℚ)<o.lo-1 by linarith)
  have t1 : (1:ℝ)<t.lo := by exact_mod_cast ht
  have tLo := (le_div_iff₀ U).1 hx.1
  have tHi := (div_le_iff₀ U).1 hx.2
  have ltX : workingUpper<length x := by nlinarith only [tLo,mul_pos U (sub_pos.mpr t1)]
  have tHip := (lt_trans zero_lt_one t1).trans_le (hx.1.trans hx.2)
  have uw : (o.lo:ℝ)-1 ≤ length w/workingUpper := (le_div_iff₀ U).2 (by linarith)
  have wp : 0<length w := by nlinarith only [hw,mul_pos U (lt_trans zero_lt_one o1)]
  have ro := cosine_rod U wp (U.trans ltX) rod
  unfold endpointUp
  push_cast
  apply le_min
  · rw [angle_symm]
    have H := rod_angle_cap U.le ltX (sqDist_swap _ _ ▸ rod)
    have pos : (0:ℝ)<t.lo := by linarith
    have rat : workingUpper/length x≤1/(t.lo:ℝ) := by
      apply (div_le_div_iff₀ (U.trans ltX) pos).2; nlinarith only [tLo]
    exact (H.trans (Real.arcsin_le_arcsin rat)).trans (radiusCap_sound ht)
  · split_ifs with sat
    · let u : ℚ := o.lo-1
      let T := length x/workingUpper
      let W := length w/workingUpper
      have Tpos : 0<T := div_pos (U.trans ltX) U
      have Ttop : T^2≤(u:ℝ)^2+1 := by
        have top : (t.hi:ℝ)^2≤(u:ℝ)^2+1 := by exact_mod_cast sat
        nlinarith only [top,mul_self_le_mul_self Tpos.le hx.2]
      have ureal : (u:ℝ)=(o.lo:ℝ)-1 := by simp [u]
      have bound : (u:ℝ)≤W := ureal.symm ▸ uw
      have up : 0<(u:ℝ) := by rw [ureal]; linarith
      have monot := mono_cos (R:=T) Tpos up (up.trans_le bound)
        (mul_nonneg (sub_nonneg.mpr bound) (by
          nlinarith only [Ttop,mul_le_mul_of_nonneg_left bound up.le]))
      have lower : ((u:ℝ)^2+T^2-1)/(2*(u:ℝ)*T)≤cosine W T := by
        unfold cosine
        convert monot using 1 <;> ring
      have ang : angle w x≤testAperture (u:ℝ) T := by
        rw [testAperture,ite_eq_right Tpos.ne']
        exact Real.antitone_arccos (lower.trans ro)
      exact ang.trans (testUp_sound (R:=u) (by dsimp [u]; linarith) (by linarith) hx)
    · have far : workingUpper<length w := by nlinarith only [hw,mul_pos U (sub_pos.mpr o1)]
      have rr := rod_angle_cap U.le far rod
      have rat : workingUpper/length w≤1/((o.lo:ℝ)-1) := by
        apply (div_le_div_iff₀ wp (by linarith)).2; nlinarith only [hw]
      exact (rr.trans (Real.arcsin_le_arcsin rat)).trans
        (by simpa only [Rat.cast_sub,Rat.cast_one] using radiusCap_sound (show (1:ℚ)<o.lo-1 by linarith))

end
end DiskCovering.N26.Lower.Residual.Star.Envelope
