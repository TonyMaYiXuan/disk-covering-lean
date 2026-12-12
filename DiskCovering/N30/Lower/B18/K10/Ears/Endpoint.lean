module

public import DiskCovering.N30.Lower.B18.K10.Ears.Box
meta import DiskCovering.N30.Lower.B18.K10.Ears.Box

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarEndpoint
open Root (upperRadiusQ)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox

def prune (k : Nat) (l u : ℚ) := decide (
  max (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 k l) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 k u)≤0.0762 ∨
  3.75^2<(Classification.B17Profile.Switch.SeventeenProfile.q-1)*low l ∨ high u<3.714)

def check (k : Nat) : Nat→ℚ→ℚ→Bool
  | 0,l,u=>prune k l u
  | n+1,l,u=>prune k l u || (check k n l ((l+u)/2) && check k n ((l+u)/2) u)

private theorem checked : ∀k : Fin 79,check k.val 12 (k.val/50) ((k.val+1)/50)=true:=by native_decide

noncomputable section
/-- At the very same endpoint of a touching ordinary triple, the shared-edge
price and the product of the two measured endpoint radii force its radius. -/
theorem physical {x y : ℝ} (x0:(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x) (x1:x≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) (y0:(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤y)
    (joint:x*y≤3.75^2) (priced:0.0762<potential 3 x) : x<3.714:=by
  let z:=coordinate x
  let k:=⌊50*z⌋₊
  have bounds:=original x0 x1
  have L:(k:ℝ)≤50*z:=Nat.floor_le (mul_nonneg (by norm_num) bounds.1)
  have H:50*z<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have less:(k:ℝ)<79:=by linarith only [L,bounds.2.1,Real.pi_lt_d6]
  have valid:k<79:=by exact_mod_cast less
  have finish (l u : ℚ) (lo:0≤l) (up:u≤2) (left:(l:ℝ)≤z) (right:z≤(u:ℝ))
      (h:prune k l u=true):x<3.714:=by
      have b:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.radius x0 x1 lo up left right
      rcases of_decide_eq_true h with fee|high|small
      · have a:=(blade (i:=k) (j:=3) left right).2
        have q:(max (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 k l) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 k u):ℝ)≤0.0762:=by
          have h' : ((max (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 k l) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 k u):ℚ):ℝ)≤((0.0762:ℚ):ℝ):=Rat.cast_le.mpr fee
          push_cast at h'; norm_num at h' ⊢; exact h'
        exact False.elim ((not_lt_of_ge (a.trans q)) priced)
      · have q0:0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
        have non:0≤(low l:ℝ):=by
          simp only [low,Rat.cast_max,Rat.cast_sub,Rat.cast_one];exact q0.trans (le_max_left _ _)
        have mult:=mul_le_mul b.1 y0 q0 (non.trans b.1)
        have flag:(3.75:ℝ)^2<((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)*(low l:ℝ):=by
          have h' : ((3.75^2:ℚ):ℝ)<(((Classification.B17Profile.Switch.SeventeenProfile.q-1)*low l:ℚ):ℝ):=Rat.cast_lt.mpr high
          push_cast at h'; norm_num at h' ⊢; linarith only [h']
        nlinarith only [flag,mult,joint]
      · have h' : (high u:ℝ)<((3.714:ℚ):ℝ):=Rat.cast_lt.mpr small
        norm_num at h' ⊢; linarith only [b.2,h']
  have visit (depth : Nat) (l u : ℚ) (ok:check k depth l u=true) (lo:0≤l) (up:u≤2)
      (left:(l:ℝ)≤z) (right:z≤(u:ℝ)) : x<3.714:=by
    induction depth generalizing l u with
    | zero=>exact finish l u lo up left right ok
    | succ d ih=>
      simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
      rcases ok with yes|⟨a,b⟩
      · exact finish l u lo up left right yes
      have ord:l≤u:=Rat.cast_le.mp (left.trans right)
      have l0:0≤(l+u)/2:=by linarith only [lo,ord]
      have u1:(l+u)/2≤2:=by linarith only [up,ord]
      rcases le_total z (((l+u)/2:ℚ):ℝ) with h|h
      · exact ih l ((l+u)/2) a lo u1 left h
      · exact ih ((l+u)/2) u b l0 up h right
  apply visit 12 (k/50) ((k+1)/50) (checked ⟨k,valid⟩) (by positivity)
  · have tmp:(k:ℚ)<79:=by exact_mod_cast valid
    linarith only [tmp]
  · push_cast;linarith only [L]
  · push_cast;linarith only [H]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarEndpoint
