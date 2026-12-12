module

public import DiskCovering.N29.Lower.B18.FanWindows
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial

def coneProposal (V : Bounds) := proposeAngle (lowerRoot (1-(2/V.lo)^2))
def gain (j : Fin 3) : ℚ := 716/1000-premium j
def lowArea (S T : Bounds) : ℚ := (103/1000)*S.lo*T.lo
def highArea (S T : Bounds) : ℚ := (103/1000)*S.hi*T.hi
def tangentPlace (d K g : ℚ) := max 0 (min d (proposeAngle (g/K)))
def forwardPrice (d k g : ℚ) := max 0 (g*d-k*(Exact.Interval.RationalTrig.sinRadianBounds d).1)
def backwardPrice (d K g : ℚ) :=
  let z := tangentPlace d K g
  let C := Exact.Interval.RationalTrig.cosRadianBounds z
  K*(Exact.Interval.RationalTrig.sinRadianBounds z).2-g*z+max (z*(g-K*C.1)) ((d-z)*(K*C.2-g))

def localPrice (S T V : Bounds) (d c : ℚ) (j : Fin 3) :=
  offset S T V c j + max (forwardPrice d (lowArea S T) (gain j)) (backwardPrice d (highArea S T) (gain j))

def tangentCheck (S T V : Bounds) : Bool :=
  let d := window S T V
  let c := coneProposal V
  ((((massCheck S && massCheck T) && massCheck V) && Exact.Interval.InverseTrigUpper.asinCheck (2/V.lo) c) &&
    windowCheck S T V) && decide (0<S.lo ∧ 0<T.lo ∧ 0<V.lo ∧ 0≤d ∧ d≤1 ∧
      ∀ j,localPrice S T V d c j≤213/1000)

noncomputable section

theorem forward {x : ℝ} (d k g : ℚ) (k0 : 0≤(k:ℝ))
    (hd : 0≤d ∧ d≤1) (hx : 0≤x ∧ x≤(d:ℝ)) :
    (g:ℝ)*x-(k:ℝ)*Real.sin x≤(forwardPrice d k g:ℝ) := by
  have d0 : 0≤(d:ℝ) := by exact_mod_cast hd.1
  have d1 : (d:ℝ)≤1 := by exact_mod_cast hd.2
  have hsin := (Exact.Interval.RationalTrig.sinRadian_enclosed d (by rw [abs_of_nonneg hd.1]; linarith [hd.2])).1
  unfold forwardPrice; push_cast
  by_cases zero : (d:ℝ)=0
  · have e : x=0 := by linarith [hx.1,hx.2]
    rw [e]; simp
  have pos : 0<(d:ℝ) := lt_of_le_of_ne d0 (Ne.symm zero)
  let w := x/(d:ℝ)
  have non : 0≤w := div_nonneg hx.1 pos.le
  have atMost : w≤1 := (div_le_one pos).mpr hx.2
  have take : w*(d:ℝ)=x := div_mul_cancel₀ _ pos.ne'
  have sec := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 (x:=(0:ℝ)) (y:=(d:ℝ))
    ⟨le_rfl,Real.pi_pos.le⟩ ⟨d0,by linarith [Real.pi_gt_three]⟩ (sub_nonneg.mpr atMost) non (sub_add_cancel 1 w)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero,take] at sec
  have ep : (g:ℝ)*d-(k:ℝ)*Real.sin d≤(g:ℝ)*d-(k:ℝ)*(Exact.Interval.RationalTrig.sinRadianBounds d).1 := by
    linarith only [mul_le_mul_of_nonneg_left hsin k0]
  let M := max 0 ((g:ℝ)*d-(k:ℝ)*(Exact.Interval.RationalTrig.sinRadianBounds d).1)
  have base : (g:ℝ)*d-(k:ℝ)*Real.sin d≤M := ep.trans (le_max_right _ _)
  have bound := (mul_le_mul_of_nonneg_left base non).trans
    (show w*M≤M by simpa only [one_mul] using mul_le_mul_of_nonneg_right atMost (le_max_left 0 _))
  change _ ≤ M
  nlinarith only [bound,mul_le_mul_of_nonneg_left sec k0,congrArg (fun y : ℝ => (g:ℝ)*y) take]

theorem backward {x : ℝ} (d K g : ℚ) (K0 : 0≤(K:ℝ))
    (hd : 0≤d ∧ d≤1) (hx : 0≤x ∧ x≤(d:ℝ)) :
    (K:ℝ)*Real.sin x-(g:ℝ)*x≤(backwardPrice d K g:ℝ) := by
  let z := tangentPlace d K g
  have hz : 0≤z ∧ z≤d := ⟨le_max_left _ _,max_le hd.1 (min_le_left _ _)⟩
  have hz0 : 0≤(z:ℝ) := by exact_mod_cast hz.1
  have hzd : (z:ℝ)≤d := by exact_mod_cast hz.2
  have d1 : (d:ℝ)≤1 := by exact_mod_cast hd.2
  have range : |z|≤7 := by rw [abs_of_nonneg hz.1]; linarith [hz.2,hd.2]
  have cs := Exact.Interval.RationalTrig.cosRadian_enclosed z range
  have sn := (Exact.Interval.RationalTrig.sinRadian_enclosed z range).2
  let h := (K:ℝ)*Real.cos z-(g:ℝ)
  let lo : ℝ := (Exact.Interval.RationalTrig.cosRadianBounds z).1
  let hi : ℝ := (Exact.Interval.RationalTrig.cosRadianBounds z).2
  let M := max ((z:ℝ)*((g:ℝ)-(K:ℝ)*lo)) (((d:ℝ)-z)*((K:ℝ)*hi-g))
  have slope : h*(x-z)≤M := by
    by_cases non : 0≤h
    · apply le_trans _ (le_max_right _ _)
      have upper : h≤(K:ℝ)*hi-g := sub_le_sub_right (mul_le_mul_of_nonneg_left cs.2 K0) _
      nlinarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 (z:ℝ)) non,
        mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr hzd)]
    · apply le_trans _ (le_max_left _ _)
      have lower : (K:ℝ)*lo-g≤h := sub_le_sub_right (mul_le_mul_of_nonneg_left cs.1 K0) _
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge non) hx.1,mul_le_mul_of_nonneg_right lower hz0]
  have tang := Geometry.Wheel.FiniteWheelArea.sin_le_tangent (a:=(z:ℝ)) (x:=x) ⟨hz0,by linarith [Real.pi_gt_three]⟩
    ⟨hx.1,by linarith [hx.2,Real.pi_gt_three]⟩
  change _ ≤ ((K*(Exact.Interval.RationalTrig.sinRadianBounds z).2-g*z+max (z*(g-K*(Exact.Interval.RationalTrig.cosRadianBounds z).1))
    ((d-z)*(K*(Exact.Interval.RationalTrig.cosRadianBounds z).2-g)):ℚ):ℝ)
  push_cast
  change _≤(K:ℝ)*(Exact.Interval.RationalTrig.sinRadianBounds z).2-(g:ℝ)*z+M
  dsimp only [h] at slope
  nlinarith only [mul_le_mul_of_nonneg_left tang K0,mul_le_mul_of_nonneg_left sn K0,slope]

/-- Soundness of a fast scalar leaf. The forward envelope is the endpoint
chord of sine on [0,d]. The backward envelope uses a tangent to the same
sine, with rigorously rounded sine and cosine at its rational abscissa. -/
theorem tangent_sound {S T V : Bounds} {s t v δ : ℝ}
    (H : EdgeDomain s t v δ) (hs : Contains S s) (ht : Contains T t) (hv : Contains V v)
    (ok : tangentCheck S T V=true) (j : Fin 3) : charge j s t v δ≤213/1000 := by
  obtain ⟨checks,raw⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨checks,ap⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨hm,asin⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨lr,hmv⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨hml,hmr⟩ := Bool.and_eq_true_iff.mp lr
  obtain ⟨s0,t0,v0,d0,d1,pay⟩ := of_decide_eq_true raw
  let d := window S T V
  let c := coneProposal V
  have dv : |δ|≤(d:ℝ) := window_sound H hs ht hv ap
  have sd : 0<(S.lo:ℝ) := by exact_mod_cast s0
  have td : 0<(T.lo:ℝ) := by exact_mod_cast t0
  have vd : 0<(V.lo:ℝ) := by exact_mod_cast v0
  have K0 : 0≤(premium j:ℝ) := by fin_cases j <;> norm_num [premium]
  have m0 : 0<(mult j:ℝ) := by dsimp [mult]; positivity
  have cap := Exact.Interval.InverseTrigUpper.asin_sound asin (x:=2/v) (by push_cast; exact div_le_div_of_nonneg_left (by norm_num) vd hv.1)
  have fees : (mass s+mass t)/2+(mass v+(premium j:ℝ)*cone v-181/1000)/(mult j:ℝ)≤(offset S T V c j:ℝ) := by
    unfold cone offset; push_cast
    apply add_le_add (by linarith [upperMass_sound hml hs,upperMass_sound hmr ht])
    apply div_le_div_of_nonneg_right _ m0.le
    linarith only [upperMass_sound hmv hv,mul_le_mul_of_nonneg_left (show 2*Real.arcsin (2/v)≤2*(c:ℝ) by linarith) K0]
  have L : (lowArea S T:ℝ)≤(103/1000)*(s*t) := by
    unfold lowArea; push_cast; nlinarith only [mul_le_mul hs.1 ht.1 td.le (sd.le.trans hs.1)]
  have U : (103/1000)*(s*t)≤(highArea S T:ℝ) := by
    unfold highArea; push_cast; nlinarith only [mul_le_mul hs.2 ht.2 (td.le.trans ht.1) (sd.le.trans (hs.1.trans hs.2))]
  have l0 : 0≤(lowArea S T:ℝ) := by unfold lowArea; push_cast; positivity
  have u0 : 0≤(highArea S T:ℝ) := (show 0≤(103/1000)*(s*t) by nlinarith only [mul_nonneg (sd.le.trans hs.1) (td.le.trans ht.1)]).trans U
  have lim : (localPrice S T V d c j:ℝ)≤213/1000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (pay j)
  apply le_trans _ lim
  unfold localPrice charge; push_cast
  have gain_eq : (gain j:ℝ)=716/1000-(premium j:ℝ) := by unfold gain; push_cast; rfl
  have d1' : (d:ℝ)≤1 := by exact_mod_cast d1
  rcases le_total 0 δ with pos|neg
  · have hx : δ≤(d:ℝ) := (le_abs_self _).trans dv
    have h := forward d (lowArea S T) (gain j) l0 ⟨d0,d1⟩ ⟨pos,hx⟩
    have sn := Real.sin_nonneg_of_nonneg_of_le_pi pos (by linarith [Real.pi_gt_three])
    rw [gain_eq] at h
    nlinarith only [h,fees,mul_le_mul_of_nonneg_right L sn,le_max_left
      (forwardPrice d (lowArea S T) (gain j):ℝ) (backwardPrice d (highArea S T) (gain j):ℝ)]
  · have hx : -δ≤(d:ℝ) := by simpa only [abs_of_nonpos neg] using dv
    have h := backward d (highArea S T) (gain j) u0 ⟨d0,d1⟩ ⟨neg_nonneg.mpr neg,hx⟩
    have sn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr neg) (by linarith [Real.pi_gt_three])
    have cmp := mul_le_mul_of_nonneg_right U sn
    rw [Real.sin_neg] at cmp h
    rw [gain_eq] at h
    nlinarith only [h,fees,cmp,le_max_right
      (forwardPrice d (lowArea S T) (gain j):ℝ) (backwardPrice d (highArea S T) (gain j):ℝ)]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
