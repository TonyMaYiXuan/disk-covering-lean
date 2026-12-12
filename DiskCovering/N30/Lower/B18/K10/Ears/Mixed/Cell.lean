module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Bounds
public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Cap

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBounds DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites

def lo (t : K9.Shell.Ears.TwoEars.Fan.Double.Box):=Fans.Three.B18Actual.ThreeFanWitnessCell.lowerRoot (lowSq t/4)
def hi (t : K9.Shell.Ears.TwoEars.Fan.Double.Box):=min 2 (Fans.Three.B18Actual.ThreeFanBounds.root (highSq t/4))
def surplus (a b t : K9.Shell.Ears.TwoEars.Fan.Double.Box):=detHi t-detLo a-detLo b
def smallCap (a b : K9.Shell.Ears.TwoEars.Fan.Double.Box):=Fans.Three.B18Actual.ThreeFanBounds.root (1-max (lowSq a) (lowSq b)/4)
def maxHeight (t : K9.Shell.Ears.TwoEars.Fan.Double.Box):=Fans.Three.B18Actual.ThreeFanBounds.root (4-(lo t)^2)
def height (a b t : K9.Shell.Ears.TwoEars.Fan.Double.Box):=
  let L:=lo t;let R:=hi t;let d:=surplus a b t
  if 0<L ∧ 0<R then max 0 (min (maxHeight t) (1+d/(4*(if 0≤d then L else R))+smallCap a b))
  else maxHeight t
def tariff : ℚ:=-4.06
def target (t : K9.Shell.Ears.TwoEars.Fan.Double.Box) (v : ℚ):=net t-tariff+v
def angleTree9 := Fans.Three.B18Actual.ThreeFanAngles.build 9 0 6.2832
def angleTree13 := Fans.Three.B18Actual.ThreeFanAngles.build 13 0 6.2832
def angleTree (k : Nat) :=
  if k = 9 then angleTree9
  else if k = 13 then angleTree13
  else Fans.Three.B18Actual.ThreeFanAngles.build k 0 6.2832

private theorem angleTree_eq (k : Nat) :
    angleTree k = Fans.Three.B18Actual.ThreeFanAngles.build k 0 6.2832 := by
  unfold angleTree
  split_ifs with h9 h13
  · subst h9; rfl
  · subst h13; rfl
  · rfl

def angles (a b t : K9.Shell.Ears.TwoEars.Fan.Double.Box) (v : ℚ) (k : Nat):=
  Fans.Three.B18Actual.ThreeFanAngles.test (9/20) (lo t) (hi t) (height a b t) (target t v) (angleTree k)

noncomputable section
variable {A B C S : Point} {z θ fee e f : ℝ} (F : Original A B C S z θ fee)
variable (a b t : K9.Shell.Ears.TwoEars.Fan.Double.Box) (left : Encloses a A B e) (right : Encloses b B C f) (ends : Encloses t A C (e+f))

include ends in
theorem abscissa : 0≤lo t ∧ (lo t:ℝ)≤F.x ∧ F.x≤(hi t:ℝ):=by
  have pos:=F.xpos.le
  have low:((lowSq t/4:ℚ):ℝ)≤F.x^2:=by push_cast;linarith only [F.chord,ends.sl]
  have top:F.x^2≤((highSq t/4:ℚ):ℝ):=by push_cast;linarith only [F.chord,ends.sh]
  have upper:=Fans.Three.B18Actual.ThreeFanBounds.root_upper top
  rw [Real.sqrt_sq pos] at upper
  refine ⟨?_,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.lower_bound _ pos low,?_⟩
  · unfold lo Fans.Three.B18Actual.ThreeFanWitnessCell.lowerRoot
    dsimp only
    split <;> positivity
  · simp only [hi,Rat.cast_min,Rat.cast_ofNat,le_min_iff]
    exact ⟨by nlinarith only [F.outerLegs,sq_nonneg F.h,F.xpos],upper⟩

include left right ends in
theorem height_bound : 0≤height a b t ∧ F.h≤(height a b t:ℝ):=by
  obtain ⟨positive,loX,hiX⟩:=abscissa F t ends
  have L0:=(Rat.cast_nonneg (K:=ℝ)).mpr positive
  have coarse : F.h≤(maxHeight t:ℝ):=by
    have sq:=pow_le_pow_left₀ L0 loX 2
    have cap:F.h^2≤((4-(lo t)^2:ℚ):ℝ):=by push_cast;linarith only [sq,F.outerLegs]
    have h:=Fans.Three.B18Actual.ThreeFanBounds.root_upper cap
    rw [Real.sqrt_sq_eq_abs] at h
    exact (le_abs_self _).trans h
  have normal:= (Fans.Three.B18Actual.ThreeFanBounds.root_ok (4-(lo t)^2)).1
  unfold height
  dsimp only
  split
  next ok=>
    refine ⟨le_max_left _ _,?_⟩
    rw [Rat.cast_max]
    refine le_trans ?_ (le_max_right _ _)
    rw [Rat.cast_min,le_min_iff]
    refine ⟨coarse,?_⟩
    have cap : min (Real.sqrt (1-sqDist A B/4)) (Real.sqrt (1-sqDist B C/4))≤(smallCap a b:ℝ):=by
      unfold smallCap
      rcases le_total (lowSq a) (lowSq b) with h|h
      · rw [max_eq_right h]
        apply (min_le_right _ _).trans
        apply Fans.Three.B18Actual.ThreeFanBounds.root_upper;push_cast;linarith only [right.sl]
      · rw [max_eq_left h]
        apply (min_le_left _ _).trans
        apply Fans.Three.B18Actual.ThreeFanBounds.root_upper;push_cast;linarith only [left.sl]
    have H : 2*F.x*F.heightB≤(surplus a b t:ℝ):=by
      dsimp only [surplus];push_cast;linarith only [F.middle,ends.dh,left.dl,right.dl]
    have half : F.heightB/2≤((surplus a b t/(4*(if 0≤surplus a b t then lo t else hi t)):ℚ):ℝ):=by
      by_cases posd : 0≤surplus a b t
      · rw [ite_eq_left posd];push_cast
        apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (Rat.cast_pos.mpr ok.1))).mpr
        rcases le_total F.heightB 0 with h|h
        · have v:=mul_nonpos_of_nonpos_of_nonneg h L0
          nlinarith only [v,(Rat.cast_nonneg (K:=ℝ)).mpr posd]
        · nlinarith only [mul_le_mul_of_nonneg_right loX h,H]
      · rw [ite_eq_right posd];push_cast
        apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) ((Rat.cast_pos (K:=ℝ)).mpr ok.2))).mpr
        have neg:F.heightB≤0:=by
          by_contra! bad
          exact (not_le_of_gt ((show (surplus a b t:ℝ)<0 from by exact_mod_cast lt_of_not_ge posd).trans (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) F.xpos) bad))) H
        nlinarith only [mul_le_mul_of_nonpos_right hiX neg,H]
    push_cast at half ⊢
    linarith only [F.diskHeight,cap,half]
  next _=>exact ⟨normal,coarse⟩

include F left right ends in
theorem paid (v : ℚ) (k : Nat) (yes : angles a b t v k=true) :
    (tariff:ℝ)≤fee-0.45*θ-7.85*(e+f)+v:=by
  obtain ⟨a0,al,au⟩:=abscissa F t ends
  obtain ⟨h0,hu⟩:=height_bound F a b t left right ends
  rw [angles, angleTree_eq] at yes
  have H:=Fans.Three.B18Actual.ThreeFanAngles.sound (by norm_num : (0:ℚ)≤9/20) F.angles a0 al au hu h0 F.shell.1 F.shell.2 k yes
  unfold target at H
  push_cast at H
  nlinarith only [H,ends.wedge,F.endpoints]
end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell
