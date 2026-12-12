module

public import DiskCovering.N30.Lower.B18.Fans.Three.Angles

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds
open Root (upperRadiusQ)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles

/-- The integer square root proposes an upper endpoint. Its defining rational
comparison remains in the checker, and a valid fallback covers every input. -/
def root (x : ℚ) : ℚ :=
  let k:=((⌈x*(scale:ℚ)^2⌉ : ℤ).toNat).sqrt+1
  let u:=(k:ℚ)/(scale:ℚ)
  if 0≤u ∧ x≤u^2 then u else max 1 x

theorem root_ok (x : ℚ) : 0≤root x ∧ x≤(root x)^2:=by
  unfold root
  dsimp only
  split
  next h=>exact h
  next _=>
    have p:=le_max_left 1 x
    have h:=le_max_right 1 x
    exact ⟨by linarith only [p],by nlinarith only [p,h,mul_nonneg (sub_nonneg.mpr p) (show 0≤max 1 x by linarith only [p])]⟩

theorem root_upper {x : ℝ} {b : ℚ} (h : x≤(b:ℝ)) : Real.sqrt x≤(root b:ℝ):=by
  have r:=root_ok b
  rcases le_total x 0 with neg|pos
  · rw [Real.sqrt_eq_zero_of_nonpos neg];exact Rat.cast_nonneg.mpr r.1
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Rat.cast_nonneg.mpr r.1)).mp
    rw [Real.sq_sqrt pos];exact h.trans (by exact_mod_cast r.2)

def rate : ℚ:=0.9958
def foot (x : ℚ): ℚ :=
  if 0<x ∧ x≤Classification.B17Profile.Switch.SeventeenProfile.q-rate*Classification.B17Profile.Switch.SeventeenProfile.q*0.22^2/2 then
    min 0.22 (root ((1-(Classification.B17Profile.Switch.SeventeenProfile.q-x)^2)/(rate*Classification.B17Profile.Switch.SeventeenProfile.q*x))) else 0.22

theorem toe {r t : ℝ} (F : Ears.B18Actual.TwoEars.Fan.Single.Foot r t) {x : ℚ}
    (fit : r≤(x:ℝ)) : t≤(foot x:ℝ):=by
  obtain ⟨t0,t1,live⟩:=F
  unfold foot
  split
  next hit=>
    have pp : 0<(x:ℝ):=Rat.cast_pos.mpr hit.1
    have q0 : 0<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
    have lim : (x:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*0.22^2/2:=by
      have h : (x:ℝ)≤((Classification.B17Profile.Switch.SeventeenProfile.q-rate*Classification.B17Profile.Switch.SeventeenProfile.q*0.22^2/2:ℚ):ℝ):=Rat.cast_le.mpr hit.2
      have hr : (rate:ℝ)=0.9958:=by norm_num [rate]
      push_cast at h; rw [hr] at h; norm_num at h ⊢; linarith only [h]
    have tp:=pow_le_pow_left₀ t0 t1 2
    have step : r+(x:ℝ)-2*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)+0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*t^2≤0:=by
      nlinarith only [fit,lim,mul_le_mul_of_nonneg_left tp q0.le]
    have s:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr fit) step
    have needed : t^2≤(1-((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-(x:ℝ))^2)/(0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*(x:ℝ)):=by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [live,s]
    have pos:=root_ok ((1-(Classification.B17Profile.Switch.SeventeenProfile.q-x)^2)/(rate*Classification.B17Profile.Switch.SeventeenProfile.q*x))
    rw [Rat.cast_min,Rat.cast_ofScientific]
    refine le_min t1 ((sq_le_sq₀ t0 (Rat.cast_nonneg.mpr pos.1)).mp (needed.trans ?_))
    have h : (((1-(Classification.B17Profile.Switch.SeventeenProfile.q-x)^2)/(rate*Classification.B17Profile.Switch.SeventeenProfile.q*x):ℚ):ℝ) ≤ (root ((1-(Classification.B17Profile.Switch.SeventeenProfile.q-x)^2)/(rate*Classification.B17Profile.Switch.SeventeenProfile.q*x)):ℝ)^2 := by
      exact_mod_cast pos.2
    have hr : (rate:ℝ)=0.9958:=by norm_num [rate]
    push_cast at h; rw [hr] at h; exact h
  next _=>exact t1

end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanBounds
