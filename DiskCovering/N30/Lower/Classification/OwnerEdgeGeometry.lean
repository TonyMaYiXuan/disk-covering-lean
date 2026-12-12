module

public import DiskCovering.N30.Lower.Classification.OwnerAreaBudget

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open Geometry.Basic (Rotation cross length length_sq sqDist_eq sqNorm vsub)
open Geometry.UnitDiskVoronoi Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

private theorem axis_positive {a b : Point} {r : ℝ}
    (ha : sqNorm a<1-r^2) (hb : sqNorm b<1-r^2)
    (he : sqDist (1,0) a=sqDist (1,0) b) (hd : sqDist (1,0) a≤r^2)
    (ht : a.2<b.2) : 0<cross a b := by
  let x:=1-a.1
  let y:=a.2
  let z:=1-b.1
  let t:=b.2
  let d:=x^2+y^2
  have heq : d=z^2+t^2 := by simpa [d,x,y,z,t,sqDist,sub_zero,zero_sub] using he
  have hsmall : d≤r^2 := by simpa [d,x,y,sqDist] using hd
  have d0 : 0≤d := by dsimp [d]; positivity
  have hx : d<x := by dsimp [d,x,y,sqNorm] at *; nlinarith only [ha,hsmall]
  have hz : d<z := by dsimp [z,t,sqNorm] at hb heq ⊢; nlinarith only [hb,heq,hsmall]
  have hgram : x*z+y*t≤d := by
    have h₁ : x^2+y^2=d := rfl
    nlinarith only [sq_nonneg (x-z),sq_nonneg (y-t),h₁,heq]
  have prod := mul_pos (show 0<t-y by exact sub_pos.mpr ht)
    (show 0<x+z-d-(x*z+y*t) by linarith)
  have identity : (x+z)*((1-x)*t-(1-z)*y) =
      (t-y)*(x+z-d-(x*z+y*t)) := by
    have he₁ : x^2+y^2=d := rfl
    linear_combination -t*he₁-y*heq
  have H : 0<(1-x)*t-(1-z)*y := (mul_pos_iff_of_pos_left (show 0<x+z by linarith)).mp
    (identity.symm ▸ prod)
  simpa [x,z,y,t,cross,mul_comm] using H

theorem owner_gap_positive {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.B) :
    0 < cross (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (D.boundary.next i))) := by
  let q:=D.boundary.switch i
  let a:=D.center (D.boundary.owner i)
  let b:=D.center (D.boundary.owner (D.boundary.next i))
  have hu : sqNorm q=1 := D.boundary.switch_unit i
  have hn : 0<sqNorm q := by rw [hu]; norm_num
  let rot:=Geometry.Basic.Rotation.align q hn
  have hq : rot.apply q=(1,0) := by simpa [rot,hu] using Geometry.Basic.Rotation.align_axis q hn
  have hdir := Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative D.boundary D.normalizedCover D.rho_half i
  change cross (vsub b a) q<0 at hdir
  rw [←Geometry.Basic.SignedAngle.rotation_cross rot] at hdir
  have hsub : rot.apply (vsub b a)=vsub (rot.apply b) (rot.apply a) := by
    ext <;> dsimp [Geometry.Basic.Rotation.apply,vsub] <;> ring
  rw [hsub,hq] at hdir
  have ht : (rot.apply a).2<(rot.apply b).2 := by dsimp [cross,vsub] at hdir; linarith only [hdir]
  have hEq : sqDist q a=sqDist q b := D.boundary.switch_equidistant i
  have hrod : sqDist q a≤D.rho^2 := (D.anchor_rods i).2
  rw [←rot.sqDist_apply q a,←rot.sqDist_apply q b,hq] at hEq
  rw [←rot.sqDist_apply q a,hq] at hrod
  rw [←Geometry.Basic.SignedAngle.rotation_cross rot]
  exact axis_positive (by rw [rot.sqNorm_apply]; exact D.radial_wall _)
    (by rw [rot.sqNorm_apply]; exact D.radial_wall _) hEq hrod ht

/-- The same switch controls the difference of its two owner radii. -/
private theorem radial_difference {a b α β : ℝ} (ha : 0<a) (hb : 0<b) (hau : a≤1) (hbu : b≤1)
    (hal : |α|≤11/50) (hbe : |β|≤11/50)
    (h₁ : a^2+1-upperRadius^2≤2*a*Real.cos α) (h₂ : b^2+1-upperRadius^2≤2*b*Real.cos β) :
    let h:=Real.sqrt (a*b)
    (a-b)^2 ≤ 17/4*(2*h*Real.cos ((β-α)/2)-h^2-1+upperRadius^2) := by
  let h:=Real.sqrt (a*b)
  let c:=Real.cos ((β-α)/2)
  let v:=h^2+1-upperRadius^2
  have hp : 0<h := Real.sqrt_pos.mpr (mul_pos ha hb)
  have he : h^2=a*b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hav : 2*h≤a+b := by
    by_contra! hn
    nlinarith only [sq_nonneg (a-b),he,mul_pos (sub_pos.mpr hn)
      (show 0<2*h+(a+b) by linarith)]
  have hc : 0≤c := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_le.mp hal).1,(abs_le.mp hbe).2,(abs_le.mp hal).2,(abs_le.mp hbe).1,Real.pi_gt_three],
     by linarith [(abs_le.mp hal).1,(abs_le.mp hbe).2,Real.pi_gt_three]⟩
  have H : Real.cos β+Real.cos α≤2*c := by
    rw [Real.cos_add_cos]
    dsimp only [c]
    nlinarith only [mul_le_mul_of_nonneg_right (Real.cos_le_one ((β+α)/2)) hc]
  have H₀ : (a+b)*v≤4*h^2*c := by
    dsimp only [v]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hb.le,mul_le_mul_of_nonneg_left h₂ ha.le,
      mul_le_mul_of_nonneg_left H (mul_nonneg ha.le hb.le)]
  have hv : (32/17)*h ≤ v := by
    have U : upperRadius^2≤1-(16/17:ℝ)^2 := by norm_num [upperRadius,upperRadiusQ]
    dsimp only [v]
    nlinarith only [sq_nonneg (h-16/17),U]
  have H₁ := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hav)
  have H₂ : h*((32/17)*(a+b-2*h)) ≤ h*(2*(2*h*c-v)) := by linarith only [H₀,H₁]
  have H₃ := (mul_le_mul_iff_right₀ hp).mp H₂
  have H₄ := mul_le_mul_of_nonneg_left (show a+b+2*h≤4 by linarith)
    (sub_nonneg.mpr hav)
  change (a-b)^2≤17/4*(2*h*c-h^2-1+upperRadius^2)
  dsimp only [v] at H₃
  nlinarith only [H₃,H₄,he]

theorem edge_bounds_exact {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho<upperRadius) (i : Fin D.B) :
    let a := D.center (D.boundary.owner i)
    let b := D.center (D.boundary.owner (D.boundary.next i))
    let h := Real.sqrt (length a*length b)
    let g := Geometry.Basic.SignedAngle.value a b
    0≤g ∧ g≤1/2 ∧ 0≤h ∧ h≤1 ∧ h^2+1-upperRadius^2≤2*h*Real.cos (g/2) ∧
    cross a b=h^2*Real.sin g ∧
    sqDist a b≤2*h^2*(1-Real.cos g)+17/4*(2*h*Real.cos (g/2)-h^2-1+upperRadius^2) ∧ sqDist a b≤4*upperRadius^2 := by
  let a := D.center (D.boundary.owner i)
  let b := D.center (D.boundary.owner (D.boundary.next i))
  let q := D.boundary.switch i
  let g := Geometry.Basic.SignedAngle.value a b
  let h := Real.sqrt (length a*length b)
  obtain ⟨hg,hs,h₁,hgeo,hcross⟩ := switch_angle_budget D hU i
  have hpos := owner_gap_positive D i
  have hg0 : 0≤g := by
    change 0 ≤ Geometry.Basic.SignedAngle.value a b
    unfold Geometry.Basic.SignedAngle.value
    split_ifs with hc
    · exact (Geometry.Basic.VectorAngle.angle_mem_Icc a b).1
    · exact (hc (show 0 ≤ cross a b from hpos.le)).elim
  refine ⟨hg0,(le_abs_self _).trans hg,hs,h₁,hgeo,hcross,?_,?_⟩
  all_goals
    have ha : sqDist q a≤upperRadius^2 := (D.anchor_rods i).2.trans (pow_le_pow_left₀ D.radius_nonneg hU.le 2)
    have hb : sqDist q b≤upperRadius^2 := (D.boundary.switch_equidistant i).symm.trans_le ha
  · have hu : sqNorm q=1 := D.boundary.switch_unit i
    have hq : 0<sqNorm q := by rw [hu]; norm_num
    let rot:=Geometry.Basic.Rotation.align q hq
    have hAxis : rot.apply q=(1,0) := by simpa [rot,hu] using Geometry.Basic.Rotation.align_axis q hq
    have lens (u : Point) (H : sqDist q u≤upperRadius^2) : sqDist (1,0) (rot.apply u)≤upperRadius^2 := by
      rw [←hAxis,rot.sqDist_apply]; exact H
    have positive (u : Point) (H : sqDist (1,0) u≤upperRadius^2) : 0<u.1 := by
      have hU₂ : upperRadius^2<1 := by norm_num [upperRadius,upperRadiusQ]
      by_contra! hn
      dsimp [sqDist] at H
      nlinarith only [H,sq_nonneg u.1,sq_nonneg u.2,hU₂,hn]
    obtain ⟨ha₀,hα,Ra⟩ := axis_switch_bounds (rot.apply a) (lens a ha)
    obtain ⟨hb₀,hβ,Rb⟩ := axis_switch_bounds (rot.apply b) (lens b hb)
    have len (p : Point) : length (rot.apply p)=length p := by simp only [length,rot.sqNorm_apply]
    rw [len] at ha₀ Ra hb₀ Rb
    have upper (j : Fin D.m) : length (D.center j) ≤ 1 := by
      nlinarith [D.radial_wall j,length_sq (D.center j),sq_nonneg D.rho,sq_nonneg (length (D.center j)-1)]
    have gg : g=Geometry.Basic.SignedAngle.axisPhase (rot.apply b)-Geometry.Basic.SignedAngle.axisPhase (rot.apply a) := by
      change Geometry.Basic.SignedAngle.value a b=_
      rw [←Geometry.Basic.SignedAngle.rotation_value rot]
      exact Geometry.Basic.SignedAngle.value_eq_axisPhase_sub (positive _ (lens a ha)) (positive _ (lens b hb))
    have H := radial_difference ha₀ hb₀ (upper _) (upper _) hα hβ Ra Rb
    change (length a-length b)^2 ≤ 17/4*(2*h*Real.cos (_/2)-h^2-1+upperRadius^2) at H
    rw [←gg] at H
    have hsq : h^2=length a*length b := Real.sq_sqrt (mul_nonneg ha₀.le hb₀.le)
    have dist : sqDist a b=(length a-length b)^2+2*h^2*(1-Real.cos g) := by
      rw [sqDist_eq,←length_sq,←length_sq,Geometry.Basic.SignedAngle.gram_value,hsq]
      ring
    rw [dist]
    linarith only [H]
  · exact Geometry.Circle.CircleSampleCount.same_disk_distance (by rwa [sqDist_swap]) (by rwa [sqDist_swap])

theorem edge_bounds {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho<upperRadius) (i : Fin D.B) :
    let a := D.center (D.boundary.owner i)
    let b := D.center (D.boundary.owner (D.boundary.next i))
    let h := Real.sqrt (length a*length b)
    let g := Geometry.Basic.SignedAngle.value a b
    0≤g ∧ g≤1/2 ∧ 0≤h ∧ h≤1 ∧ h^2+1-upperRadius^2≤2*h*Real.cos (g/2) ∧
    cross a b=h^2*Real.sin g ∧
    sqDist a b≤h^2*g^2+17/4*(2*h*Real.cos (g/2)-h^2-1+upperRadius^2) ∧ sqDist a b≤4*upperRadius^2 := by
  let a:=D.center (D.boundary.owner i)
  let b:=D.center (D.boundary.owner (D.boundary.next i))
  let h:=Real.sqrt (length a*length b)
  let g:=Geometry.Basic.SignedAngle.value a b
  obtain ⟨hg,hu,hh,h1,hgeo,cr,ds,short⟩:=edge_bounds_exact D hU i
  refine ⟨hg,hu,hh,h1,hgeo,cr,?_,short⟩
  change sqDist a b≤2*h^2*(1-Real.cos g)+_ at ds
  change sqDist a b≤h^2*g^2+_
  nlinarith only [ds,mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=g)) (sq_nonneg h)]

end
end DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry
