module

public import DiskCovering.N29.Lower.B15.Star
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
open Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section

def triangleValue (t : ℝ) := Real.sin t*(1+Real.cos t)
def slope (a : ℝ) := Real.cos a+Real.cos (2*a)
def areaCost (k : ℕ) : ℝ :=
  (k:ℝ)*triangleValue (2*Real.pi/k)+((10-k:ℕ):ℝ)*(3*Real.sqrt 3/4)

theorem slope_nonnegative {a : ℝ} (ha : 0≤a ∧ a≤Real.pi/3) : 0≤slope a := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi ha.1 (show Real.pi/3≤Real.pi by linarith [Real.pi_pos]) ha.2
  rw [Real.cos_pi_div_three] at h
  unfold slope
  rw [Real.cos_two_mul]
  nlinarith only [h,mul_nonneg (show 0≤2*Real.cos a-1 by linarith) (show 0≤Real.cos a+1 by linarith)]

/-- On the first half circle use the two sine tangents. On its second
half the triangle is at most its value at π/2 and the supporting line
continues to increase. This covers all interior face angles. -/
theorem tangent {a t : ℝ} (ha : 0≤a ∧ a≤Real.pi/3) (ht : t∈Set.Icc (0:ℝ) Real.pi) :
    triangleValue t≤triangleValue a+slope a*(t-a) := by
  have first {t : ℝ} (lo : 0≤t) (hi : t≤Real.pi/2) :
      triangleValue t≤triangleValue a+slope a*(t-a) := by
    have one := Geometry.Wheel.FiniteWheelArea.sin_le_tangent (a:=a) (x:=t)
      ⟨ha.1,by linarith [ha.2,Real.pi_pos]⟩ ⟨lo,by linarith [Real.pi_pos]⟩
    have two := Geometry.Wheel.FiniteWheelArea.sin_le_tangent (a:=2*a) (x:=2*t)
      ⟨by linarith [ha.1],by linarith [ha.2,Real.pi_pos]⟩ ⟨by linarith,by linarith⟩
    rw [Real.sin_two_mul,Real.sin_two_mul] at two
    unfold triangleValue slope
    nlinarith only [one,two]
  by_cases low : t≤Real.pi/2
  · exact first ht.1 low
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge low) (by linarith [ht.2,Real.pi_pos])
  have v : triangleValue t≤1 := by
    dsimp [triangleValue]; nlinarith only [Real.sin_le_one t,
      mul_nonpos_of_nonneg_of_nonpos (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2) hc]
  have mid := first (t:=Real.pi/2) (by linarith [Real.pi_pos]) le_rfl
  simp only [triangleValue,Real.sin_pi_div_two,Real.cos_pi_div_two,add_zero,mul_one] at mid
  nlinarith only [v,show (1:ℝ)≤triangleValue a+slope a*(Real.pi/2-a) from mid,mul_nonneg (slope_nonnegative ha) (show 0≤t-Real.pi/2 by linarith)]

theorem star_bound {n k : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    {x : Fin n} (count : Fintype.card (IncidentFace e x)=k) (low : 6≤k) :
    (∑ f : IncidentFace e x,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f.val)≤2*ρ^2*((k:ℝ)*triangleValue (2*Real.pi/k)) := by
  let a := 2*Real.pi/(k:ℝ)
  have k6 : (6:ℝ)≤k := by exact_mod_cast low
  have kp : 0<(k:ℝ) := by linarith
  have ha : 0≤a ∧ a≤Real.pi/3 := ⟨by dsimp [a]; positivity,by
    apply (div_le_iff₀ kp).mpr; nlinarith only [mul_nonneg (sub_nonneg.mpr k6) Real.pi_pos.le]⟩
  have fb (f : IncidentFace e x) : DiskCovering.N29.Lower.Classification.FifteenStar.flux e f.val≤
      (2*ρ^2)*(triangleValue a+slope a*(faceAngle f-a)) :=
    (B15.Classification.FifteenStar.face_bound h f).trans (mul_le_mul_of_nonneg_left
      (tangent ha (Geometry.Basic.VectorAngle.angle_mem_Icc _ _)) (by positivity))
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => fb f)
  have rep : (∑ f : IncidentFace e x,(2*ρ^2)*(triangleValue a+slope a*(faceAngle f-a))) =
      2*ρ^2*((k:ℝ)*triangleValue a+slope a*((∑ f : IncidentFace e x,faceAngle f)-(k:ℝ)*a)) := by
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,count,nsmul_eq_mul]
  rw [rep] at sum
  have cancel : (k:ℝ)*a=2*Real.pi := by dsimp [a]; field_simp
  have dif := sub_nonpos.mpr (angle_budget h x)
  have below := mul_nonpos_of_nonneg_of_nonpos (slope_nonnegative ha) (cancel.symm ▸ dif)
  exact sum.trans (mul_le_mul_of_nonneg_left (by linarith only [below]) (by positivity))

theorem face_bound {n : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (f : VoronoiFace e) : DiskCovering.N29.Lower.Classification.FifteenStar.flux e f≤2*ρ^2*(3*Real.sqrt 3/4) := by
  let t := positiveTriangle f
  let z := t.a
  have mem : z∈f.val := (positiveTriangle_vertices f) ▸ (by simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] : t.a∈t.vertices)
  let u : IncidentFace e z := ⟨f,mem⟩
  have hθ := tangent (a:=Real.pi/3) (by constructor <;> linarith [Real.pi_pos]) (Geometry.Basic.VectorAngle.angle_mem_Icc (ray₀ u) (ray₁ u))
  have der : slope (Real.pi/3)=0 := by rw [slope,Real.cos_two_mul,Real.cos_pi_div_three]; norm_num
  rw [der,zero_mul,add_zero] at hθ
  have maxval : triangleValue (Real.pi/3)=3*Real.sqrt 3/4 := by rw [triangleValue,Real.sin_pi_div_three,Real.cos_pi_div_three]; ring
  rw [maxval] at hθ
  exact (B15.Classification.FifteenStar.face_bound h u).trans (mul_le_mul_of_nonneg_left hθ (by positivity))

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
