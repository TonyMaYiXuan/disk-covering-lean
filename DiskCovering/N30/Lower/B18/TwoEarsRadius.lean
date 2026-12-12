module

public import DiskCovering.N30.Lower.B18.TwoEarsBudget

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
noncomputable section

variable {t : Tariff}

def axisGap (r : Strip t true) := max 0 (max (r.d-q*Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true r.B) (r.w-r.D))
def radiusTest (u : ℚ) (r : Strip t true) : Prop := r.h^2+(axisGap r)^2>u^2

instance (u : ℚ) (r : Strip t true) : Decidable (radiusTest u r):=by unfold radiusTest;infer_instance

def clipped (u : ℚ) : ℕ→Bool→Strip t true→Bool
  | 0,_,r=>decide (radiusTest u r ∨ r.ok)
  | n+1,s,r=>if radiusTest u r ∨ r.ok then true else if s then
      clipped u n false {r with A:=smallerA r} && clipped u n false {r with a:=smallerA r}
    else clipped u n true {r with B:=smallerB r} && clipped u n true {r with b:=smallerB r}

theorem strip_radius_bounds {d g A : ℝ} (S : Domain d g A) (r : Strip t true) (fit : Fits r S.a S.b) :
    ((r.h^2+(axisGap r)^2:ℚ):ℝ)≤S.floorRadius ∧ ((r.h^2+(r.w+r.d)^2:ℚ):ℝ)≤S.peakRadius:=by
  obtain ⟨dlo,dhi,_,chi⟩:=Classification.B17Profile.Switch.SeventeenProfile.Grid.enclosesAt true fit.a0 fit.a1 S.a_range fit.al fit.au
  rw [←S.d_eq] at dlo dhi
  change (r.d:ℝ)≤d at dlo
  change d≤(r.D:ℝ) at dhi
  change Real.cos S.a≤(r.v:ℝ) at chi
  obtain ⟨wl,wu,cl,_⟩:=Classification.B17Profile.Switch.SeventeenProfile.Grid.enclosesAt true fit.b0 fit.b1 S.b_range fit.bl fit.bu
  have q0 : 0≤(q:ℝ):=by norm_num [q,upperRadiusQ]
  let w:=(q:ℝ)*Real.sin S.b
  have low : (r.w:ℝ)≤w:=by simpa [Classification.B17Profile.Switch.SeventeenProfile.Strip.w,w] using mul_le_mul_of_nonneg_left wl q0
  have high : w≤(q:ℝ)*(Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true r.B:ℝ):=mul_le_mul_of_nonneg_left wu q0
  have hle : (r.h:ℝ)≤S.h:=by
    rw [Classification.B17Profile.Switch.SeventeenProfile.Strip.h,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul]
    exact max_le S.h_nonneg ((sub_le_sub (mul_le_mul_of_nonneg_left cl q0) chi).trans S.h_lower)
  have away : (axisGap r:ℝ)≤|w-d|:=by
    rw [axisGap,Rat.cast_max,Rat.cast_zero,Rat.cast_max,Rat.cast_sub,Rat.cast_mul,Rat.cast_sub]
    exact max_le (abs_nonneg _) (max_le ((sub_le_sub dlo high).trans (by simpa only [abs_sub_comm d w] using le_abs_self (d-w)))
      ((sub_le_sub low dhi).trans (le_abs_self _)))
  have a2:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤axisGap r)) away 2
  have h2:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤r.h)) hle 2
  rw [sq_abs] at a2
  have d0 : 0≤(r.d:ℝ):=Rat.cast_nonneg.mpr (Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt_nonneg true r.a)
  have w0 : 0≤(r.w:ℝ):=by rw [Classification.B17Profile.Switch.SeventeenProfile.Strip.w,Rat.cast_mul];exact mul_nonneg q0 (Rat.cast_nonneg.mpr (Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt_nonneg true r.b))
  have other:=pow_le_pow_left₀ (add_nonneg w0 d0) (add_le_add low dlo) 2
  unfold Classification.B17Profile.Switch.SeventeenProfile.Domain.floorRadius Classification.B17Profile.Switch.SeventeenProfile.Domain.peakRadius
  push_cast
  exact ⟨by linarith only [a2,h2],by linarith only [other,h2]⟩

private theorem rejected {d g A : ℝ} (S : Domain d g A) (r : Strip t true) (fit : Fits r S.a S.b)
    {u : ℚ} (hu : S.floorRadius≤(u:ℝ)^2) : ¬radiusTest u r :=by
  intro conflict
  change u^2<r.h^2+(axisGap r)^2 at conflict
  have cap : ((r.h^2+(axisGap r)^2:ℚ):ℝ)≤(u:ℝ)^2:=(strip_radius_bounds S r fit).1.trans hu
  have fail : (u:ℝ)^2<((r.h^2+(axisGap r)^2:ℚ):ℝ):=by exact_mod_cast conflict
  exact (not_lt_of_ge cap) fail

theorem ordinary_at {d g A : ℝ} (S : Domain d g A) {u : ℚ} (ceiling : S.floorRadius≤(u:ℝ)^2)
    (w : 0≤t.angle) (sl : 0<t.m) (check : clipped u 30 true (⟨0,32768,0,32768⟩ : Strip t true)=true) :
    (t.m:ℝ)*g-(t.b:ℝ)≤A-chordCapacity (t.angle:ℝ) d :=by
  let goal:=(t.m:ℝ)*g-(t.b:ℝ)≤A-chordCapacity (t.angle:ℝ) d
  have verify (n : ℕ) (s : Bool) (r : Strip t true) (yes : clipped u n s r=true)
      (fit : Fits r S.a S.b) : goal:=by
    induction n generalizing s r with
    | zero=>exact accepted S w sl r fit ((of_decide_eq_true yes).resolve_left (rejected S r fit ceiling))
    | succ n ih=>
      by_cases ok : radiusTest u r ∨ r.ok
      · exact accepted S w sl r fit (ok.resolve_left (rejected S r fit ceiling))
      cases s
      · simp only [clipped,ite_eq_right ok,Bool.false_eq_true,ite_false,Bool.and_eq_true] at yes
        have m : smallerB r≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have a:=fit.b0;have b:=fit.b1;dsimp only [smallerB];omega
        rcases le_total S.b (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerB r):ℝ) with l|h
        · exact ih true _ yes.1 ⟨fit.a0,fit.a1,fit.b0,m,fit.al,fit.au,fit.bl,l⟩
        · exact ih true _ yes.2 ⟨fit.a0,fit.a1,m,fit.b1,fit.al,fit.au,h,fit.bu⟩
      · simp only [clipped,ite_eq_right ok,ite_true,Bool.and_eq_true] at yes
        have m : smallerA r≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have a:=fit.a0;have b:=fit.a1;dsimp only [smallerA];omega
        rcases le_total S.a (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerA r):ℝ) with l|h
        · exact ih false _ yes.1 ⟨fit.a0,m,fit.b0,fit.b1,fit.al,l,fit.bl,fit.bu⟩
        · exact ih false _ yes.2 ⟨m,fit.a1,fit.b0,fit.b1,h,fit.au,fit.bl,fit.bu⟩
  apply verify 30 true _ check
  exact ⟨by norm_num,by norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks],by norm_num,by norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks],by simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using S.a_range.1,
    by norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt];linarith only [S.a_range.2,Real.pi_lt_d6],
    by simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using S.b_range.1,
    by norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt];linarith only [S.b_range.2,Real.pi_lt_d6]⟩

end
end DiskCovering.N30.Lower.B18.TwoEars
