module

public import DiskCovering.N30.Lower.B15.PositiveCells.PaidEnds
meta import DiskCovering.N30.Lower.B15.PositiveCells.PaidEnds

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open Root (upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows DiskCovering.N30.Lower.B15.Endpoint
open scoped BigOperators
noncomputable section

theorem alpha_bound {r : ℝ} (hr : 0<r) (hU : r<upperRadius) :
    Real.arcsin r≤11/50 := by
  have gate : Exact.Interval.RationalTrig.checkSinRadian (11/50) (21804/100000) 1=true := by native_decide
  have h:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ gate).1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  have hu : upperRadius<21804/100000 := by norm_num [upperRadius,upperRadiusQ]
  apply (Real.arcsin_le_iff_le_sin ⟨by linarith,by linarith⟩ ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩).mpr
  linarith

private theorem beta_bound {q v : ℝ} (hq : 9/2≤q) (hv : 0≤v) (hV : v≤Real.pi/2) :
    0≤beta q v ∧ beta q v≤2*v/7 ∧ beta q v≤2/7 := by
  have hsin:=Real.sin_nonneg_of_mem_Icc ⟨hv,by linarith [Real.pi_pos]⟩
  have hd : 7/2≤q-Real.cos v := by linarith [Real.cos_le_one v]
  have hp : 0<q-Real.cos v := by linarith
  have hn : 0≤beta q v := Real.arctan_nonneg.mpr (div_nonneg hsin hp.le)
  have hb:=Real.le_tan hn (Real.arctan_lt_pi_div_two _)
  rw [show Real.tan (beta q v)=Real.sin v/(q-Real.cos v) from Real.tan_arctan _] at hb
  refine ⟨hn,hb.trans ((div_le_iff₀ hp).mpr ?_),hb.trans ((div_le_iff₀ hp).mpr ?_)⟩
  · nlinarith only [Real.sin_le hv,mul_le_mul_of_nonneg_left hd hv]
  · linarith only [Real.sin_le_one v,hd]

private theorem projection_cos {q θ v : ℝ} {m : ℕ} (hθ : 0<θ) (hv : 0≤v)
    (hw : θ+v≤Real.pi/2) (proj : (m:ℝ)*Real.sin (θ+v)≤q*Real.sin θ) :
    (m:ℝ)≤q*Real.cos v := by
  have hpos:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc:=Real.cos_nonneg_of_mem_Icc (x:=v) ⟨by linarith [Real.pi_pos],by linarith⟩
  have hd:=Real.cos_nonneg_of_mem_Icc (x:=θ+v) ⟨by linarith [Real.pi_pos],hw⟩
  have hs:=Real.sin_nonneg_of_mem_Icc (x:=v) ⟨hv,by linarith [Real.pi_pos]⟩
  have he:=Real.sin_sub (θ+v) v
  rw [add_sub_cancel_right] at he
  have hdir : Real.sin θ≤Real.cos v*Real.sin (θ+v) := by nlinarith only [he,mul_nonneg hd hs]
  apply (mul_le_mul_iff_left₀ hpos).mp
  nlinarith only [mul_le_mul_of_nonneg_left hdir (Nat.cast_nonneg m : (0:ℝ)≤m),
    mul_le_mul_of_nonneg_left proj hc]

/-- With no remaining owner, the two end disks alone cannot pay a long
chain. The determinant below retains the common radius and angle. -/
private theorem not_zero_owners {q θ v : ℝ} {m : ℕ} (hq : 9/2≤q) (hm : 2≤m)
    (hθ : 0<θ) (hv : 0<v) (hw : θ+v≤Real.pi/2) (paid : θ≤2*beta q v)
    (proj : (m:ℝ)*Real.sin (θ+v)≤q*Real.sin θ) : False := by
  let c:=Real.cos v
  let y:=Real.sin v
  let t:=q-c
  let B:=beta q v
  let C:=Real.cos B
  have hY : 0<y := Real.sin_pos_of_pos_of_lt_pi hv (by linarith [Real.pi_pos])
  have ht : 0<t := by dsimp [t,c]; linarith [Real.cos_le_one v]
  have hC : 0<C := Real.cos_arctan_pos _
  have hratio : Real.sin B=(y/t)*C := by
    have htan : Real.tan B=y/t := Real.tan_arctan _
    exact (div_eq_iff hC.ne').mp (by simpa only [Real.tan_eq_sin_div_cos] using htan)
  let F:=C^2/t^2
  have hf : 0<F:=div_pos (sq_pos_of_pos hC) (sq_pos_of_pos ht)
  have c2 : Real.cos (2*B)=(t^2-y^2)*F := by
    rw [Real.cos_two_mul',hratio]
    change C^2-(y/t*C)^2=(t^2-y^2)*(C^2/t^2)
    field_simp [ht.ne']
  have s2 : Real.sin (2*B)=2*y*t*F := by
    rw [Real.sin_two_mul,hratio]
    change 2*(y/t*C)*C=2*y*t*(C^2/t^2)
    field_simp [ht.ne']
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  have hmc : 2≤q*c := hm'.trans (projection_cos hθ hv.le hw proj)
  have hp : 0<2*y*(q*c-1) := mul_pos (by positivity) (by linarith)
  have hsum : y^2+c^2=1 := Real.sin_sq_add_cos_sq _
  have id : 2*y*Real.cos (2*B)-(q-2*c)*Real.sin (2*B)=2*y*(q*c-1)*F := by
    rw [c2,s2]
    dsimp only [t]
    linear_combination -(2*y*F)*hsum
  have hgate : 0<2*y*Real.cos (2*B)-(q-2*c)*Real.sin (2*B) := by rw [id]; exact mul_pos hp hf
  have hsmall : 2*B≤Real.pi/2 := by
    have h:=(beta_bound hq hv.le (by linarith)).2.2
    dsimp [B]; linarith [Real.pi_gt_three]
  have co:=Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [hsmall,Real.pi_pos]) paid
  have si:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hsmall paid
  have hpos : 0≤q-2*c := by dsimp [c]; linarith [Real.cos_le_one v]
  have hsw:=Real.sin_nonneg_of_mem_Icc (x:=θ+v) ⟨by linarith,by linarith [Real.pi_pos]⟩
  have hpr:=(mul_le_mul_of_nonneg_right hm' hsw).trans proj
  rw [Real.sin_add] at hpr
  change 2*(Real.sin θ*c+Real.cos θ*y)≤q*Real.sin θ at hpr
  change 0<2*y*Real.cos (2*B)-(q-2*c)*Real.sin (2*B) at hgate
  nlinarith only [hpr,hgate,mul_le_mul_of_nonneg_left co (by positivity : 0≤2*y),
    mul_le_mul_of_nonneg_left si hpos]

private theorem chord_cap {q r θ : ℝ} (l : LengthBand) (hU : r<upperRadius)
    (_hq : 0<q) (hr : 0<r) (hqr : q*r=1) (hθ : 0<θ) (ht : θ≤Real.pi/2)
    (hchord : q*Real.sin θ≤(l.steps:ℝ)/2) : θ<Real.pi*(l.cap:ℝ) := by
  have hm:=margin l
  have hsteps : (0:ℝ)<l.steps := by cases l <;> norm_num [Classification.OwnerWindows.LengthBand.steps]
  have sm : Real.sin θ≤(l.steps:ℝ)*r/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hchord hr.le,congrArg (fun x : ℝ => x*Real.sin θ) hqr]
  have hs : Real.sin θ<Real.sin (Real.pi*(l.cap:ℝ)) := by
    linarith only [hm,sm,mul_lt_mul_of_pos_left hU hsteps]
  by_contra! h
  have cap : (0:ℝ)≤(l.cap:ℝ) := by cases l <;> norm_num [Classification.OwnerWindows.LengthBand.cap]
  exact (not_le.mpr hs) (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by nlinarith [mul_nonneg Real.pi_pos.le cap,Real.pi_pos]) ht h)

/-- Every possible integer length is included. The chord is the upper
triangle bound of the physical rods, while the projection comes from their
common end window. All costs attach to the same optimal radius. -/
theorem no_long_window {q r θ v : ℝ} (m s : ℕ) (hm : 2≤m) (hs : s≤13)
    (hq : 9/2≤q) (hq' : q<5) (hr : 0<r) (hqr : q*r=1) (hU : r<upperRadius)
    (hv : 0<v) (hw : θ+v≤Real.pi/2)
    (paid : θ≤2*beta q v+s*Real.arcsin r)
    (circle : Real.pi≤θ+(13-(s:ℝ))*Real.arcsin r)
    (chord : q*Real.sin θ≤m)
    (proj : (m:ℝ)*Real.sin (θ+v)≤q*Real.sin θ) : False := by
  have hα:=alpha_bound hr hU
  have hS : (s:ℝ)≤13 := by exact_mod_cast hs
  have circ : Real.pi ≤ θ + (13 - (s : ℝ)) * (11 / 50) := by
    linarith only [circle, mul_le_mul_of_nonneg_left hα (show 0 ≤ 13 - (s : ℝ) by linarith only [hS])]
  have sn : (0:ℝ)≤s := Nat.cast_nonneg _
  have ht : 0<θ := by linarith only [circ,sn,Real.pi_gt_three]
  have capθ : θ≤Real.pi/2 := by linarith
  have mp:=projection_cos ht hv.le hw proj
  have mq : (m:ℝ)<5 := by
    linarith only [mp,mul_le_mul_of_nonneg_left (Real.cos_le_one v) (by linarith : 0≤q),hq']
  have mh : m≤4 := by
    have hn : m<5 := by exact_mod_cast mq
    omega
  have sp : 0<s := by
    by_contra! h
    have hz : s=0:=by omega
    exact not_zero_owners hq hm ht hv hw (by simpa [hz] using paid) proj
  have tail (l : LengthBand) (hsteps : l.steps=2*m) :
      θ<Real.pi*(l.cap:ℝ) := chord_cap l hU (by linarith) hr hqr ht capθ (by rw [hsteps]; push_cast; linarith)
  have hcase : m=3 ∧ s=1 ∨ m=4 ∧ s≤3 := by
    interval_cases m
    · have h:=tail .four rfl
      norm_num [Classification.OwnerWindows.LengthBand.cap] at h
      have sh : (1:ℝ)≤s := by exact_mod_cast sp
      exfalso
      linarith only [h,circ,sh,Real.pi_lt_d4,Real.pi_gt_d2]
    · left; refine ⟨rfl,?_⟩
      by_contra hne
      have sh : (2:ℝ)≤s := by exact_mod_cast (show 2≤s by omega)
      have h:=tail .six rfl
      norm_num [Classification.OwnerWindows.LengthBand.cap] at h
      linarith only [h,circ,sh,Real.pi_lt_d4,Real.pi_gt_d2]
    · right; refine ⟨rfl,?_⟩
      by_contra! hgt
      have sh : (4:ℝ)≤s := by exact_mod_cast hgt
      have h:=tail .eight rfl
      norm_num [Classification.OwnerWindows.LengthBand.cap] at h
      linarith only [h,circ,sh,Real.pi_lt_d4,Real.pi_gt_d2]
  have vm : v<1/3 := by
    rcases hcase with ⟨rfl,rfl⟩|⟨rfl,h⟩
    · exact mean_angle_small hq hq'.le hr hqr hU ht hv.le hw 3 1 (Or.inl rfl) (by norm_num) paid proj
    · exact mean_angle_small hq hq'.le hr hqr hU ht hv.le hw 4 s (Or.inr rfl)
        (by norm_num; exact_mod_cast h) paid proj
  have b := (beta_bound hq hv.le (by linarith)).2.1
  have tend:=mul_le_mul_of_nonneg_left hα sn
  linarith only [paid,b,circ,tend,vm,Real.pi_gt_d2]

end
end DiskCovering.N30.Lower.B15.PositiveCells
