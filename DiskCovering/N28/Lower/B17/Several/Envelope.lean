module

public import DiskCovering.N28.Lower.B17.Several.Ledger
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open DiskCovering.N28.Lower.B17.OneEar (Angle t next sn lowerBox upperBox legFee)
open Minimality.ThreeFan (L sine_at)
open Minimality.OwnerEdgeTax (A)
noncomputable section

/-- On the comparison interval, the signed edge minus its positive angle
price decreases even when both endpoint radii take their common lower bounds. -/
theorem right_edge (l k p : ℚ) {u v x y : ℝ}
    (gl : (0:ℝ)≤l) (gk : (0:ℝ)≤k) (ul : (l:ℝ)≤u) (vk : (k:ℝ)≤v)
    (cap : (l:ℝ)*k≤2*(p:ℝ)) (x0 : 0≤x) (xy : x≤y) (yp : y≤5/4) :
    (l:ℝ)*k*Real.sin y/2-(p:ℝ)*y≤u*v*Real.sin x/2-(p:ℝ)*x :=by
  have step:=Real.abs_sin_sub_sin_le y x
  rw [abs_of_nonneg (sub_nonneg.mpr xy)] at step
  have ri:=mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) step) (mul_nonneg gl gk)
  have arm:=mul_le_mul_of_nonneg_right (mul_le_mul ul vk gk (gl.trans ul))
    (Real.sin_nonneg_of_mem_Icc ⟨x0,by linarith only [xy,yp,Real.pi_gt_three]⟩)
  have spare:=mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr xy)
  linarith only [ri,arm,spare]

theorem edge_window (leg : DiskCovering.N28.Lower.B17.FourCut.Leg) (l h k g p : ℚ) {u v x : ℝ}
    (l0 : (0:ℝ)≤l) (k0 : (0:ℝ)≤k) (ul : (l:ℝ)≤u) (uh : u≤(h:ℝ))
    (vk : (k:ℝ)≤v) (vg : v≤(g:ℝ)) (cap : (l:ℝ)*k≤2*(p:ℝ))
    (x0 : 0≤x) (x1 : x≤5/4)
    (chord : leg.squared=(u-v)^2+4*(u*v)*(Real.sin (x/2))^2) :
    ∃ a : Angle,(t a:ℝ)≤x ∧ (lowerBox l h k g a:ℝ)≤leg.squared ∧
      (l*k*L (next a)/2+legFee (lowerBox l h k g a) (upperBox l h k g a)-p*next a:ℝ)≤
        u*v*Real.sin x/2+(A-leg.area)-(p:ℝ)*x :=by
  obtain ⟨a,lo,hi,sq,_,tax,_⟩:=DiskCovering.N28.Lower.B17.OneEar.box_envelope leg l h k g l0 k0 ul uh vk vg x0 x1 chord
  refine ⟨a,lo,sq,?_⟩
  have yi : (next a:ℝ)≤5/4 := by
    have rat := (DiskCovering.N28.Lower.B17.OneEar.trig a).2.2.2.2.2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 rat
  have rr:=right_edge l k p l0 k0 ul vk cap x0 hi yi
  have s:=sine_at (a:=next a) (v:=(next a:ℝ)) (x0.trans hi) (le_refl _) yi
  have e:=mul_le_mul_of_nonneg_left s (mul_nonneg l0 k0)
  linarith only [rr,tax,e]
end
end DiskCovering.N28.Lower.B17.Several
