module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordCapacity

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
noncomputable section

def quartic (t : ℝ) := (2-t)*(2+t)^3

private theorem square {z : ℝ} (hz : 0≤z) (h4 : z≤4) :
    16*(capacity z)^2=quartic (Real.sqrt (4-z)) := by
  have t2:=Real.sq_sqrt (by linarith : 0≤4-z)
  have z2:=Real.sq_sqrt hz
  have e:4*z-z^2=z*(4-z) := by ring
  rw [capacity,e,Real.sqrt_mul hz]
  calc
    _=(Real.sqrt z)^2*(2+Real.sqrt (4-z))^2 := by ring
    _=z*(2+Real.sqrt (4-z))^2 := by rw [z2]
    _=(4-(Real.sqrt (4-z))^2)*(2+Real.sqrt (4-z))^2 := by rw [t2];ring
    _=quartic _ := by unfold quartic;ring

private theorem slope {t u : ℝ} : quartic t-quartic u=(u-t)*
    (t^3+t^2*u+t*u^2+u^3+4*(t^2+t*u+u^2)-16) := by unfold quartic;ring

private theorem right {t u : ℝ} (h : 1≤t) (le : t≤u) : quartic u≤quartic t := by
  have hu : 1≤u := h.trans le
  have rem : 0≤t^3+t^2*u+t*u^2+u^3+4*(t^2+t*u+u^2)-16 := by
    obtain ⟨a,ha,ta⟩ : ∃ a : ℝ,0≤a ∧ t=1+a := ⟨t-1,by linarith,by ring⟩
    obtain ⟨b,hb,ub⟩ : ∃ b : ℝ,0≤b ∧ u=1+b := ⟨u-1,by linarith,by ring⟩
    rw [ta,ub];ring_nf;positivity
  linarith only [slope (t:=t) (u:=u),mul_nonneg (sub_nonneg.mpr le) rem]

private theorem left {t u : ℝ} (ht : 0≤t) (le : t≤u) (hu : u≤1) : quartic t≤quartic u := by
  have hh : t≤1 := le.trans hu
  have uu : 0≤u := ht.trans le
  have t2 : t^2≤1 := pow_le_one₀ ht hh
  have t3 : t^3≤1 := pow_le_one₀ ht hh
  have u2 : u^2≤1 := pow_le_one₀ uu hu
  have u3 : u^3≤1 := pow_le_one₀ uu hu
  have prod {a b : ℝ} (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1) : a*b≤1 := by
    calc
      a*b ≤ 1*b := mul_le_mul_of_nonneg_right a1 b0
      _ ≤ 1 := by simpa only [one_mul] using b1
  have tu := prod hh uu hu
  have t2u := prod t2 uu hu
  have tu2 := prod hh (sq_nonneg u) u2
  have rem : t^3+t^2*u+t*u^2+u^3+4*(t^2+t*u+u^2)-16≤0 := by linarith
  linarith only [slope (t:=t) (u:=u),mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) rem]

theorem cap_mono {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤3) : capacity x≤capacity y := by
  have le:=Real.sqrt_le_sqrt (sub_le_sub_left xy 4)
  have one : 1≤Real.sqrt (4-y) := Real.one_le_sqrt.mpr (by linarith)
  have H:=right one le
  rw [←square hx (by linarith),←square (hx.trans xy) (by linarith)] at H
  have n : 0≤capacity y := by unfold capacity;positivity
  exact le_of_sq_le_sq (by linarith only [H]) n

theorem cap_anti {x y : ℝ} (hx : 3≤x) (xy : x≤y) (hy : y≤4) : capacity y≤capacity x := by
  have le:=Real.sqrt_le_sqrt (sub_le_sub_left xy 4)
  have small : Real.sqrt (4-x)≤1 := by rw [Real.sqrt_le_one];linarith
  have H:=left (Real.sqrt_nonneg _) le small
  rw [←square (by linarith : 0≤y) hy,←square (by linarith : 0≤x) (xy.trans hy)] at H
  have n : 0≤capacity x := by unfold capacity;positivity
  exact le_of_sq_le_sq (by linarith only [H]) n

theorem cap_three {x : ℝ} (hx : 0≤x) (h4 : x≤4) : capacity x≤3*Real.sqrt 3/4 := by
  have H : capacity x≤capacity 3 := by rcases le_total x 3 with l|g;exact cap_mono hx l (by norm_num);exact cap_anti (by norm_num) g h4
  have val : capacity 3=3*Real.sqrt 3/4 := by unfold capacity;rw [show (4:ℝ)*3-3^2=3 by norm_num];ring
  rwa [val] at H

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
