module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Actual one-variable derivatives of asin(c/(T−j))/π. The outer profile
is decreasing and convex; its exact derivative ratio is what the radial
curvature theorem dominates. -/
namespace DiskCovering.Energy.SupportCapacity

noncomputable section

def profile (j c T : ℝ) : ℝ := Real.arcsin (c/(T-j))/Real.pi
def profileRoot (j c T : ℝ) : ℝ := Real.sqrt ((T-j)^2-c^2)
def profileFirst (j c T : ℝ) : ℝ := -c/(Real.pi*(T-j)*profileRoot j c T)
def profileSecond (j c T : ℝ) : ℝ := -profileFirst j c T*profileRatio j c T

theorem profile_radicand_pos {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    0 < (T-j)^2-c^2 := by
  have hp := mul_pos (sub_pos.mpr hT) (show 0 < T-j+c by linarith)
  nlinarith

theorem profileRoot_pos {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    0 < profileRoot j c T := Real.sqrt_pos.2 (profile_radicand_pos hc hT)

theorem profileFirst_neg {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    profileFirst j c T < 0 := by
  have hy : 0 < T-j := hc.trans hT
  have hq := profileRoot_pos hc hT
  unfold profileFirst
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity)

theorem arcsin_root_normalize {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    Real.sqrt (1-(c/(T-j))^2) = profileRoot j c T/(T-j) := by
  have hy : 0 < T-j := hc.trans hT
  have hq := profileRoot_pos hc hT
  have hq2 : (profileRoot j c T)^2=(T-j)^2-c^2 :=
    Real.sq_sqrt (profile_radicand_pos hc hT).le
  have hid : 1-(c/(T-j))^2=(profileRoot j c T/(T-j))^2 := by
    field_simp [hy.ne']
    nlinarith
  rw [hid,Real.sqrt_sq_eq_abs,abs_of_pos (div_pos hq hy)]

theorem hasDerivAt_profile {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    HasDerivAt (profile j c) (profileFirst j c T) T := by
  have hy : 0 < T-j := hc.trans hT
  have hx0 : 0 < c/(T-j) := div_pos hc hy
  have hx1 : c/(T-j) < 1 := (div_lt_one hy).2 hT
  have hinner : HasDerivAt (fun x : ℝ => c/(x-j)) (-c/(T-j)^2) T := by
    convert (hasDerivAt_const T c).div ((hasDerivAt_id T).sub_const j) hy.ne' using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hArc := (Real.hasDerivAt_arcsin
    (by linarith : c/(T-j) ≠ -1) (by linarith : c/(T-j) ≠ 1)).comp T hinner
  have hq := profileRoot_pos hc hT
  convert hArc.div_const Real.pi using 1 <;> try rfl
  rw [arcsin_root_normalize hc hT]
  unfold profileFirst
  field_simp [hy.ne',hq.ne',Real.pi_ne_zero]

theorem hasDerivAt_profileRoot {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    HasDerivAt (profileRoot j c) ((T-j)/profileRoot j c T) T := by
  have h := ((((hasDerivAt_id T).sub_const j).pow 2).sub_const (c^2)).sqrt
    (profile_radicand_pos hc hT).ne'
  convert h using 1 <;> first | rfl | (dsimp [profileRoot]; ring)

theorem profileRatio_alternative {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    profileRatio j c T = 1/(T-j)+(T-j)/((T-j)^2-c^2) := by
  have hy : T-j ≠ 0 := (hc.trans hT).ne'
  have hminus : T-j-c ≠ 0 := (sub_pos.mpr hT).ne'
  have hplus : T-j+c ≠ 0 := by linarith
  have hrad : (T-j)^2-c^2 ≠ 0 := (profile_radicand_pos hc hT).ne'
  unfold profileRatio
  field_simp [hy,hminus,hplus,hrad]
  ring

theorem hasDerivAt_profileFirst {j c T : ℝ} (hc : 0 < c) (hT : c < T-j) :
    HasDerivAt (profileFirst j c) (profileSecond j c T) T := by
  have hy : 0 < T-j := hc.trans hT
  have hq := profileRoot_pos hc hT
  have hq2 : (profileRoot j c T)^2=(T-j)^2-c^2 :=
    Real.sq_sqrt (profile_radicand_pos hc hT).le
  have hd := ((((hasDerivAt_id T).sub_const j).mul
    (hasDerivAt_profileRoot hc hT)).const_mul Real.pi)
  have hden : Real.pi*(T-j)*profileRoot j c T ≠ 0 := by positivity
  have h := (hasDerivAt_const T (-c)).div hd (by
    simpa only [Pi.mul_apply,id_eq,mul_assoc] using hden)
  have hratio : profileRatio j c T = 1/(T-j)+(T-j)/(profileRoot j c T)^2 := by
    rw [profileRatio_alternative hc hT,hq2]
  change HasDerivAt (fun x : ℝ =>
    -c/(Real.pi*((x-j)*profileRoot j c x))) _ T at h
  have hfun : (fun x : ℝ =>
      -c/(Real.pi*((x-j)*profileRoot j c x))) = profileFirst j c := by
    funext x
    simp only [profileFirst,mul_assoc]
  rw [hfun] at h
  apply h.congr_deriv
  simp only [Pi.mul_apply,id_eq]
  unfold profileSecond profileFirst
  rw [hratio]
  field_simp [hy.ne',hq.ne',Real.pi_ne_zero]
  ring

end
end DiskCovering.Energy.SupportCapacity
