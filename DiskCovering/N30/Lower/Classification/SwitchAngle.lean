module

public import DiskCovering.N30.Root.Comparison
public import DiskCovering.N30.Configuration
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.Radial.BoundaryDirectionCap
public import DiskCovering.Geometry.Basic.SignedAngle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open Geometry.Basic (Rotation cross length length_sq sqDist_eq sqNorm)

open Geometry.Wheel.PolarChordDistance

theorem axis_switch_bounds (p : Point) (hd : sqDist (1,0) p ≤ upperRadius^2) :
    0 < length p ∧ |Geometry.Basic.SignedAngle.axisPhase p| ≤ 11/50 ∧
    (length p)^2 + 1 - upperRadius^2 ≤ 2*length p*Real.cos (Geometry.Basic.SignedAngle.axisPhase p) := by
  have hsmall : upperRadius^2 < 1 := by norm_num [upperRadius, upperRadiusQ]
  have hx : 0 < p.1 := by
    by_contra! h
    dsimp [sqDist] at hd
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hlen : 0 < length p := by
    apply Real.sqrt_pos.mpr
    dsimp [sqNorm]
    nlinarith [sq_pos_of_pos hx, sq_nonneg p.2]
  have hp := Geometry.Basic.SignedAngle.axisPhase_rep hx
  have he : ((1,0) : Point) = polarPoint 1 0 := by simp [polarPoint]
  have hphase := Geometry.Basic.SignedAngle.axisPhase_mem p
  have heq : sqDist (1,0) p = 1 + (length p)^2 - 2 * length p * Real.cos (Geometry.Basic.SignedAngle.axisPhase p) := by
    calc
      _ = sqDist (polarPoint 1 0) (polarPoint (length p) (Geometry.Basic.SignedAngle.axisPhase p)) :=
        congrArg₂ sqDist he hp
      _ = _ := by rw [sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,sub_zero]; ring
  have hclose : sqDist p (1,0) ≤ 4*(upperRadius/2)^2 := by
    rw [sqDist_swap p (1,0)]
    simpa only [show 4*(upperRadius/2)^2 = upperRadius^2 by ring] using hd
  have hcap := Geometry.Radial.BoundaryDirectionCap.angle_abs_le_arcsin_two_mul
    (eta := Geometry.Basic.SignedAngle.axisPhase p) (r := upperRadius/2) hp he (by simp)
    hlen.le (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ])
    ⟨by linarith [hphase.1,Real.pi_pos],by linarith [hphase.2,Real.pi_pos]⟩ hclose
  rw [show 2*(upperRadius/2)=upperRadius by ring] at hcap
  have htrig : Real.arcsin upperRadius ≤ 11/50 := by
    apply (Real.arcsin_le_iff_le_sin (x := upperRadius) (y := (11/50 : ℝ)) (by constructor <;> norm_num [upperRadius,upperRadiusQ])
      (by constructor <;> linarith [Real.pi_gt_three])).2
    have hs := Real.sin_gt_sub_cube (show 0 < (11/50 : ℝ) by norm_num)
    have hr : upperRadius ≤ (11/50 : ℝ) - (11/50 : ℝ)^3/6 := by
      norm_num [upperRadius,upperRadiusQ]
    exact (hr.trans hs.le)
  exact ⟨hlen,hcap.trans htrig,by linarith⟩

theorem mean_radius_budget {a b α β : ℝ} (ha : 0<a) (hb : 0<b)
    (hα : |α| ≤ 1/4) (hβ : |β| ≤ 1/4)
    (h₁ : a^2+1-upperRadius^2 ≤ 2*a*Real.cos α)
    (h₂ : b^2+1-upperRadius^2 ≤ 2*b*Real.cos β) :
    (Real.sqrt (a*b))^2+1-upperRadius^2 ≤
      2*Real.sqrt (a*b)*Real.cos ((β-α)/2) := by
  let h := Real.sqrt (a*b)
  have hh : 0<h := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hsq : h^2=a*b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have ham : 2*h ≤ a+b := by
    by_contra! bad
    have hpos := mul_pos (by linarith : 0<2*h-(a+b)) (by linarith : 0<2*h+(a+b))
    nlinarith [sq_nonneg (a-b)]
  have hp₀ : 0 ≤ 1-upperRadius^2 := by norm_num [upperRadius,upperRadiusQ]
  have hprod : 0 ≤ a*b+1-upperRadius^2 := by linarith [mul_pos ha hb]
  obtain ⟨hal,hau⟩ := abs_le.mp hα
  obtain ⟨hbl,hbu⟩ := abs_le.mp hβ
  have hcos : 0 ≤ Real.cos ((β-α)/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsum : Real.cos β+Real.cos α ≤ 2*Real.cos ((β-α)/2) := by
    rw [Real.cos_add_cos]
    have h := mul_le_mul_of_nonneg_right (Real.cos_le_one ((β+α)/2)) hcos
    linarith
  have hbudget : (a+b)*(a*b+1-upperRadius^2) ≤ 2*(a*b)*(Real.cos β+Real.cos α) := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_left h₂ ha.le]
  have hbound := (mul_le_mul_of_nonneg_right ham hprod).trans
    (hbudget.trans (mul_le_mul_of_nonneg_left hsum (show 0≤2*(a*b) by positivity)))
  simp only [← hsq] at hbound
  change h^2+1-upperRadius^2 ≤ 2*h*Real.cos ((β-α)/2)
  apply (mul_le_mul_iff_right₀ (show 0<2*h by positivity)).mp
  nlinarith only [hbound]

/-- The signed chart phases at one genuine ownership switch, with separate radial
inequalities for both original owners. -/
theorem switch_phases {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (i : Fin D.B) :
    let u := D.center (D.boundary.owner i)
    let v := D.center (D.boundary.owner (D.boundary.next i))
    ∃ α β : ℝ, Geometry.Basic.SignedAngle.value u v=β-α ∧ 0<length u ∧ 0<length v ∧
      |α| ≤ 11/50 ∧ |β| ≤ 11/50 ∧
      (length u)^2+1-upperRadius^2 ≤ 2*length u*Real.cos α ∧
      (length v)^2+1-upperRadius^2 ≤ 2*length v*Real.cos β := by
  let u := D.center (D.boundary.owner i)
  let v := D.center (D.boundary.owner (D.boundary.next i))
  let q := D.boundary.switch i
  let g := Geometry.Basic.SignedAngle.value u v
  have hunit : sqNorm q=1 := D.boundary.switch_unit i
  have hq : 0<sqNorm q := by rw [hunit]; norm_num
  let rot := Geometry.Basic.Rotation.align q hq
  have halign : rot.apply q = (1,0) := by
    simpa only [rot, hunit, Real.sqrt_one] using Geometry.Basic.Rotation.align_axis q hq
  have hdu : sqDist q u ≤ upperRadius^2 := (D.boundary.switch_distance_lt D.covering hU i).le
  have hdv : sqDist q v ≤ upperRadius^2 := calc
    sqDist q v = sqDist q u := (D.boundary.switch_equidistant i).symm
    _ ≤ upperRadius^2 := hdu
  have rod (p : Point) (hd : sqDist q p ≤ upperRadius^2) :
      sqDist (1,0) (rot.apply p) ≤ upperRadius^2 := by
    rw [← halign,rot.sqDist_apply]; exact hd
  have len (p : Point) : length (rot.apply p)=length p := by
    simp only [length,rot.sqNorm_apply]
  obtain ⟨hu, hα, huBudget⟩ := axis_switch_bounds (rot.apply u) (rod u hdu)
  obtain ⟨hv, hβ, hvBudget⟩ := axis_switch_bounds (rot.apply v) (rod v hdv)
  rw [len] at hu huBudget hv hvBudget
  have hx (p : Point) (hd : sqDist (1,0) p ≤ upperRadius^2) : 0<p.1 := by
    by_contra! hh
    have hsmall : upperRadius^2<1 := by norm_num [upperRadius,upperRadiusQ]
    dsimp [sqDist] at hd
    nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  have hg : g = Geometry.Basic.SignedAngle.axisPhase (rot.apply v)-Geometry.Basic.SignedAngle.axisPhase (rot.apply u) := by
    change Geometry.Basic.SignedAngle.value u v = _
    rw [← Geometry.Basic.SignedAngle.rotation_value rot u v]
    exact Geometry.Basic.SignedAngle.value_eq_axisPhase_sub (hx _ (rod u hdu)) (hx _ (rod v hdv))
  exact ⟨_,_,hg,hu,hv,hα,hβ,huBudget,hvBudget⟩

/-- The common unit switch and both actual owner rods give a half-angle
inequality at the geometric mean radius. It includes clockwise turns. -/
theorem switch_angle_budget_sharp {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (i : Fin D.B) :
    let u := D.center (D.boundary.owner i)
    let v := D.center (D.boundary.owner (D.boundary.next i))
    let g := Geometry.Basic.SignedAngle.value u v
    let h := Real.sqrt (length u * length v)
    |g| ≤ 11/25 ∧ 0 ≤ h ∧ h ≤ 1 ∧ h^2+1-upperRadius^2 ≤ 2*h*Real.cos (g/2) ∧
      cross u v = h^2*Real.sin g := by
  let u := D.center (D.boundary.owner i)
  let v := D.center (D.boundary.owner (D.boundary.next i))
  let g := Geometry.Basic.SignedAngle.value u v
  let h := Real.sqrt (length u*length v)
  change |g| ≤ 11/25 ∧ 0 ≤ h ∧ h ≤ 1 ∧ h^2+1-upperRadius^2 ≤ 2*h*Real.cos (g/2) ∧
    cross u v = h^2*Real.sin g
  obtain ⟨α,β,hg,hu,hv,hα,hβ,huBudget,hvBudget⟩ := switch_phases D hU i
  change g=β-α at hg
  have hs : h^2=length u*length v := Real.sq_sqrt (mul_nonneg hu.le hv.le)
  have upper (j : Fin D.m) : length (D.center j) ≤ 1 := by
    nlinarith [D.radial_wall j, length_sq (D.center j), sq_nonneg D.rho,
      sq_nonneg (length (D.center j)-1)]
  have hul : length u ≤ 1 := upper _
  have hvl : length v ≤ 1 := upper _
  have h₁ : h ≤ 1 := by
    have hp := mul_le_mul hul hvl hv.le (by norm_num : 0 ≤ (1 : ℝ))
    nlinarith [sq_nonneg (h-1)]
  refine ⟨?_,Real.sqrt_nonneg _,h₁,?_,?_⟩
  · rw [hg]
    obtain ⟨hal,hau⟩ := abs_le.mp hα
    obtain ⟨hbl,hbu⟩ := abs_le.mp hβ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [hg]
    exact mean_radius_budget hu hv (hα.trans (by norm_num)) (hβ.trans (by norm_num)) huBudget hvBudget
  · rw [hs]
    exact Geometry.Basic.SignedAngle.cross_value u v

theorem switch_angle_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (i : Fin D.B) :
    let u := D.center (D.boundary.owner i)
    let v := D.center (D.boundary.owner (D.boundary.next i))
    let g := Geometry.Basic.SignedAngle.value u v
    let h := Real.sqrt (length u * length v)
    |g| ≤ 1/2 ∧ 0 ≤ h ∧ h ≤ 1 ∧ h^2+1-upperRadius^2 ≤ 2*h*Real.cos (g/2) ∧
      cross u v = h^2*Real.sin g := by
  have H := switch_angle_budget_sharp D hU i
  exact ⟨H.1.trans (by norm_num), H.2⟩

end DiskCovering.N30.Lower.Classification
