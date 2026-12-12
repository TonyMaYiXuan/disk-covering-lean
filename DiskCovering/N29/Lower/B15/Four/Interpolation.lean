module

public import DiskCovering.N29.Lower.B15.Four.AnglePhysical
public import DiskCovering.Energy.Analytic.ThreeArcsinComparison

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
open Set

/-- Taylor support with a Lipschitz first derivative, in either direction. -/
theorem support (f d : ℝ→ℝ) (K : ℝ) (der : ∀ x,HasDerivAt f (d x) x)
    (lip : ∀ x y,|d y-d x|≤K*|y-x|) (x y : ℝ) :
    f x+d x*(y-x)≤f y+K/2*(y-x)^2 := by
  let G:=fun t=>f t-f x-d x*(t-x)+K/2*(t-x)^2
  have dg (t : ℝ) : HasDerivAt G (d t-d x+K*(t-x)) t:=by
    have lin:=(hasDerivAt_id t).sub_const x
    have ds:=(((der t).sub_const (f x)).sub (lin.const_mul (d x))).add ((lin.pow 2).const_mul (K/2))
    convert ds using 1
    · funext s
      simp only [G, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat]
      ring
  have atx : G x=0:=by simp [G]
  rcases le_total x y with xy|yx
  · have mon : MonotoneOn G (Icc x y):=by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun t _=>(dg t).continuousAt.continuousWithinAt
      · exact fun t _=>(dg t).differentiableAt.differentiableWithinAt
      · intro t tm
        have h : t∈Icc x y:=interior_subset tm
        have bound:=lip x t
        rw [abs_of_nonneg (sub_nonneg.mpr h.1)] at bound
        rw [(dg t).deriv]
        linarith only [(abs_le.mp bound).1]
    have h:=mon ⟨le_rfl,xy⟩ ⟨xy,le_rfl⟩ xy
    rw [atx] at h
    dsimp only [G] at h;linarith only [h]
  · have mon : MonotoneOn (fun t=>-G t) (Icc y x):=by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun t _=>(dg t).neg.continuousAt.continuousWithinAt
      · exact fun t _=>(dg t).neg.differentiableAt.differentiableWithinAt
      · intro t tm
        have h : t∈Icc y x:=interior_subset tm
        have bound:=lip x t
        rw [abs_of_nonpos (sub_nonpos.mpr h.2)] at bound
        change 0 ≤ deriv (-G) t
        rw [(dg t).neg.deriv]
        linarith only [(abs_le.mp bound).2]
    have h:=mon ⟨le_rfl,yx⟩ ⟨yx,le_rfl⟩ yx
    change -G y≤-G x at h
    rw [atx] at h
    dsimp only [G] at h;linarith only [h]

theorem line (f d : ℝ→ℝ) {K : ℝ} (K0 : 0≤K) (df : ∀ t,HasDerivAt f (d t) t)
    (lip : ∀ x y,|d y-d x|≤K*|y-x|) (a h q : ℝ) (ql : 0≤q) (qh : q≤1) :
    f (a+q*h)≤(1-q)*f a+q*f (a+h)+K*h^2/8 := by
  let x:=a+q*h
  have low:=mul_le_mul_of_nonneg_left (support f d K df lip x a) (sub_nonneg.mpr qh)
  have high:=mul_le_mul_of_nonneg_left (support f d K df lip x (a+h)) ql
  have id : (1-q)*(a-x)^2+q*(a+h-x)^2=q*(1-q)*h^2:=by dsimp [x];ring
  have variance:=mul_nonneg (mul_nonneg K0 (sq_nonneg h)) (sq_nonneg (q-1/2))
  change f x≤_
  dsimp [x] at low high ⊢
  nlinarith only [low,high,variance]

theorem triangle_term (u : ℝ) (a h q : ℝ) (zero : 0≤q) (one : q≤1) :
    let f:=fun t=>Real.sin (2*t)/2+u*t
    f (a+q*h)≤(1-q)*f a+q*f (a+h)+h^2/4 := by
  let f:=fun t=>Real.sin (2*t)/2+u*t
  let d:=fun t=>Real.cos (2*t)+u
  have df (t) : HasDerivAt f (d t) t:=by
    have der:=(Real.hasDerivAt_sin (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
    convert (der.div_const 2).add ((hasDerivAt_id t).const_mul u) using 1
    · funext s
      simp only [f, Pi.add_apply, Function.comp_apply, id_eq]
    · simp only [d, mul_one]
      ring
  have lip (x y) : |d y-d x|≤2*|y-x|:=by
    change |Real.cos (2*y)+u-(Real.cos (2*x)+u)|≤_
    rw [show Real.cos (2*y)+u-(Real.cos (2*x)+u)=Real.cos (2*y)-Real.cos (2*x) by ring]
    have l:=Real.abs_cos_sub_cos_le (2*y) (2*x)
    rwa [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at l
  have v:=line f d (K:=2) (by norm_num) df lip a h q zero one
  change f (a+q*h)≤(1-q)*f a+q*f (a+h)+h^2/4
  linarith only [v]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
