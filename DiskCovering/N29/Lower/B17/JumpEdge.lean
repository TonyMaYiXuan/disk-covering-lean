module

public import DiskCovering.N29.Lower.B17.OrdinaryEdge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! In unit 22 both selected SOO faces are ordinary. Its unique jump can
therefore use a single full angular/base charge and the actual common face. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
open Classification.B17Unit22.OrdinaryFoot (q)
open Geometry.Basic (cross length length_nonneg length_sq sqDist_eq)
open Geometry.Wheel.WheelTriangleGeometry

theorem sine_linear {z h : ℝ} (z0 : 0≤z) (zh : z≤h) :
    (1-h^2/6)*z ≤ Real.sin z := by
  have lim := mul_le_mul_of_nonneg_right ((sq_le_sq₀ z0 (z0.trans zh)).mpr zh) z0
  nlinarith only [lim,Real.sin_ge_sub_cube z0]

theorem chord_turn (a b : Point) (x : ℝ) (x0 : 0≤x) (x1 : x≤1)
    (base : 4*x^2=sqDist a b) (fa : 351/100≤length a) (fb : 351/100≤length b)
    (positive : 0≤Geometry.Basic.SignedAngle.value a b) :
    Geometry.Basic.SignedAngle.value a b≤(29/50:ℝ)*x := by
  let δ := Geometry.Basic.SignedAngle.value a b
  have d0 : 0≤δ := positive
  have dpi : δ≤Real.pi := by
    calc
      δ ≤ |δ| := le_abs_self _
      _ = Geometry.Basic.VectorAngle.angle a b := Geometry.Basic.SignedAngle.abs_value a b
      _ ≤ Real.pi := (Geometry.Basic.VectorAngle.angle_mem_Icc a b).2
  let z := δ/2
  have z0 : 0≤z := by dsimp [z]; linarith
  have zπ : z≤Real.pi/2 := by dsimp [z]; linarith
  have s0 : 0≤Real.sin z := Real.sin_nonneg_of_nonneg_of_le_pi z0 (by linarith [Real.pi_pos])
  have prod : (351/100:ℝ)^2≤length a*length b := by
    simpa only [pow_two] using mul_le_mul fa fb (by norm_num : (0:ℝ)≤351/100) (length_nonneg a)
  have half : Real.cos δ=1-2*(Real.sin z)^2 := by
    rw [show δ=2*z by dsimp [z]; ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq z]
  have chord : 4*x^2=(length a-length b)^2+4*(length a*length b)*(Real.sin z)^2 := by
    rw [base,sqDist_eq,←length_sq,←length_sq,Geometry.Basic.SignedAngle.gram_value]
    rw [show Geometry.Basic.SignedAngle.value a b=δ from rfl,half]
    ring
  have bound : (351/100:ℝ)*Real.sin z≤x := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) s0) x0).mp
    nlinarith only [chord,sq_nonneg (length a-length b),mul_le_mul_of_nonneg_right prod (sq_nonneg (Real.sin z))]
  have z3 : z≤3/10 := by
    by_contra! hz
    have a := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2)≤(3/10:ℝ)) zπ hz.le
    nlinarith only [a,Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤3/10),bound,x1]
  have angle : δ≤(29/50:ℝ)*x := by
    have l := sine_linear z0 z3
    dsimp only [z] at l
    change (351/100:ℝ)*Real.sin (δ/2)≤x at bound
    nlinarith only [l,bound,x0]
  exact angle

private theorem positive_sector (a b : Point) (x : ℝ) (x0 : 0≤x) (x1 : x≤1)
    (base : 4*x^2=sqDist a b) (fa : 351/100≤length a) (fb : 351/100≤length b)
    (positive : 0≤Geometry.Basic.SignedAngle.value a b) :
    -(49/20:ℝ)*x ≤ cross a b/2-10*Geometry.Basic.SignedAngle.value a b := by
  let δ := Geometry.Basic.SignedAngle.value a b
  have d0 : 0≤δ := positive
  have dpi : δ≤Real.pi := by
    calc
      δ ≤ |δ| := le_abs_self _
      _ = Geometry.Basic.VectorAngle.angle a b := Geometry.Basic.SignedAngle.abs_value a b
      _ ≤ Real.pi := (Geometry.Basic.VectorAngle.angle_mem_Icc a b).2
  have prod : (351/100:ℝ)^2≤length a*length b := by
    simpa only [pow_two] using mul_le_mul fa fb (by norm_num : (0:ℝ)≤351/100) (length_nonneg a)
  have angle := chord_turn a b x x0 x1 base fa fb positive
  have small : δ≤3/5 := by linarith
  have hsin := sine_linear d0 small
  have sn0 := Real.sin_nonneg_of_nonneg_of_le_pi d0 dpi
  have ar := mul_le_mul_of_nonneg_right prod sn0
  rw [Geometry.Basic.SignedAngle.cross_value]
  change _ ≤ length a*length b*Real.sin δ/2-10*δ
  nlinarith only [hsin,ar,angle,x0]

theorem bare_jump (a b t o : Point)
    (fa : (351/100:ℝ)≤length a) (fb : (351/100:ℝ)≤length b)
    (za : length a≤(q:ℝ)) (zb : length b≤(q:ℝ))
    (ha : sqDist a o≤1) (hb : sqDist b o≤1) (ht : sqDist t o≤1) :
    -(49/20:ℝ)≤cross a b/2-10*Geometry.Basic.SignedAngle.value a b := by
  obtain ⟨x,y,x0,y0,base,ball,face⟩ := DiskCovering.N29.Lower.B17.B17Unit22.TipArea.midpoint_cap a b t o 1 (by norm_num)
    (by simpa using ha) (by simpa using hb) (by simpa using ht)
  have x1 : x≤1 := by nlinarith only [ball,sq_nonneg y,x0]
  by_cases pos : 0≤Geometry.Basic.SignedAngle.value a b
  · have low := positive_sector a b x x0 x1 base fa fb pos
    linarith only [low,x1]
  · let δ := Geometry.Basic.SignedAngle.value a b
    have neg : δ≤0 := le_of_not_ge pos
    have ad : |δ|≤Real.pi := (Geometry.Basic.SignedAngle.abs_value a b).trans_le (Geometry.Basic.VectorAngle.angle_mem_Icc a b).2
    have d4 : -4≤δ := by linarith [(abs_le.mp ad).1,Real.pi_lt_four]
    have co : length a*length b≤(q:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul za zb (length_nonneg b) (by norm_num [q])
    have sn : δ≤Real.sin δ := by
      have hs := Real.sin_le (neg_nonneg.mpr neg)
      rwa [Real.sin_neg,neg_le_neg_iff] at hs
    have val := mul_le_mul_of_nonneg_left sn (mul_nonneg (length_nonneg a) (length_nonneg b))
    have negprod := mul_le_mul_of_nonpos_right co neg
    rw [Geometry.Basic.SignedAngle.cross_value]
    change _≤length a*length b*Real.sin δ/2-10*δ
    norm_num [q] at negprod
    nlinarith only [negprod,val,d4]

theorem jump_price (a b t o : Point)
    (fa : (351/100:ℝ)≤length a) (fb : (351/100:ℝ)≤length b)
    (za : length a≤(q:ℝ)) (zb : length b≤(q:ℝ))
    (ha : sqDist a o≤1) (hb : sqDist b o≤1) (ht : sqDist t o≤1) :
    -(18/5:ℝ)≤cross a b/2-10*Geometry.Basic.SignedAngle.value a b-triangleArea a b t := by
  obtain ⟨x,y,x0,y0,base,ball,face⟩ := DiskCovering.N29.Lower.B17.B17Unit22.TipArea.midpoint_cap a b t o 1 (by norm_num)
    (by simpa using ha) (by simpa using hb) (by simpa using ht)
  have x1 : x≤1 := by nlinarith only [ball,sq_nonneg y,x0]
  by_cases pos : 0≤Geometry.Basic.SignedAngle.value a b
  · have low := positive_sector a b x x0 x1 base fa fb pos
    nlinarith only [low,face,ball,sq_nonneg (y-x/4),sq_nonneg (x-23/25)]
  · let δ := Geometry.Basic.SignedAngle.value a b
    have neg : δ≤0 := le_of_not_ge pos
    have ad : |δ|≤Real.pi := (Geometry.Basic.SignedAngle.abs_value a b).trans_le (Geometry.Basic.VectorAngle.angle_mem_Icc a b).2
    have d4 : -4≤δ := by linarith [(abs_le.mp ad).1,Real.pi_lt_four]
    have co : length a*length b≤(q:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul za zb (length_nonneg b) (by norm_num [q])
    have sn : δ≤Real.sin δ := by
      have hs := Real.sin_le (neg_nonneg.mpr neg)
      rwa [Real.sin_neg,neg_le_neg_iff] at hs
    have val := mul_le_mul_of_nonneg_left sn (mul_nonneg (length_nonneg a) (length_nonneg b))
    have negprod := mul_le_mul_of_nonpos_right co neg
    have unc := DiskCovering.N29.Lower.B17.B17Unit22.TipArea.face_area a b t o 1 (by norm_num) (by simpa using ha) (by simpa using hb) (by simpa using ht)
    rw [Geometry.Basic.SignedAngle.cross_value]
    change _≤length a*length b*Real.sin δ/2-10*δ-_
    norm_num [q] at negprod unc
    nlinarith only [negprod,val,d4,unc]

end DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
