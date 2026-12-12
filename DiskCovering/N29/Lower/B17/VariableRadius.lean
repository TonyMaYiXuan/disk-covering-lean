module

public import DiskCovering.N29.Lower.B17.SecondMetric

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
open Geometry.Basic (length length_nonneg length_sq sqDist_eq vsmul vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
def floorRadius (grade : Nat) : ℚ := outerRadius-grade
def envelope (A B c : ℚ) : ℚ :=
  let X := max A B
  let Y := min A B
  if X*c≤Y then X^2+Y^2-2*c*X*Y else X^2*(1-c^2)
def cosine (t : ℚ) : ℚ := min 1 (Exact.Interval.RationalTrig.cosTurnBounds t).2
def test (left right hops : Nat) (t : ℚ) := decide (0<floorRadius left ∧ 0<floorRadius right ∧
  0≤t ∧ t≤1/2 ∧ -1≤cosine t ∧ ((hops:ℚ)*maxLeg)^2 < envelope (floorRadius left) (floorRadius right) (cosine t))

private theorem lower {A B c x y : ℝ} (A0 : 0≤A) (B0 : 0≤B) (order : B≤A)
    (cl : -1≤c) (ch : c≤1) (sx : A≤x) (sy : B≤y) :
    (if A*c≤B then A^2+B^2-2*c*A*B else A^2*(1-c^2))≤x^2+y^2-2*c*x*y := by
  have unit : 0≤1-c^2 := by nlinarith only [mul_nonneg (by linarith only [cl] : 0≤1+c) (sub_nonneg.mpr ch)]
  split
  next inside =>
    have g : 0≤A-c*B := by nlinarith only [order,mul_nonneg B0 (sub_nonneg.mpr ch)]
    have h : 0≤B-c*A := by linarith only [inside]
    have xi := sub_nonneg.mpr sx;have yi := sub_nonneg.mpr sy
    nlinarith only [mul_nonneg g xi,mul_nonneg h yi,sq_nonneg ((x-A)-c*(y-B)),mul_nonneg unit (sq_nonneg (y-B))]
  next _ =>
    have sq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A0 sx 2) unit
    nlinarith only [sq,sq_nonneg (y-c*x)]

theorem envelope_sound {A B C : ℚ} {x y : ℝ} (A0 : 0≤A) (B0 : 0≤B) (cl : -1≤C) (ch : C≤1)
    (sx : (A:ℝ)≤x) (sy : (B:ℝ)≤y) : (envelope A B C:ℝ)≤x^2+y^2-2*(C:ℝ)*x*y := by
  by_cases left : B≤A
  · simp only [envelope,max_eq_left left,min_eq_right left]
    have h := lower (A:=A) (B:=B) (c:=C) (by exact_mod_cast A0) (by exact_mod_cast B0)
      (by exact_mod_cast left) (by exact_mod_cast cl) (by exact_mod_cast ch) sx sy
    by_cases k : A*C≤B
    · simpa [k,show (A:ℝ)*C≤B by exact_mod_cast k] using h
    · simpa [k,show ¬(A:ℝ)*C≤B by exact_mod_cast k] using h
  · have right : A≤B := le_of_lt (lt_of_not_ge left)
    simp only [envelope,max_eq_right right,min_eq_left right]
    have h := lower (A:=B) (B:=A) (c:=C) (by exact_mod_cast B0) (by exact_mod_cast A0)
      (by exact_mod_cast right) (by exact_mod_cast cl) (by exact_mod_cast ch) sy sx
    by_cases k : B*C≤A
    · simp [k,show (B:ℝ)*C≤A by exact_mod_cast k] at h ⊢;linarith only [h]
    · simp [k,show ¬(B:ℝ)*C≤A by exact_mod_cast k] at h ⊢;linarith only [h]

theorem principal {i j n : Nat} {t : ℚ} {α β rx ry : ℝ} {x y : Point} (ok : test i j n t=true)
    (lx : (floorRadius i:ℝ)≤rx) (ly : (floorRadius j:ℝ)≤ry)
    (px : x=vsmul rx (boundaryPoint α)) (py : y=vsmul ry (boundaryPoint β))
    (d : length (vsub x y)≤(n:ℝ)*(maxLeg:ℝ)) (half : |β-α|≤1/2) : |β-α|≤(t:ℝ) := by
  obtain ⟨a0,b0,t0,th,cl,positive⟩ := of_decide_eq_true ok
  have realrx : 0≤rx := (show 0≤(floorRadius i:ℝ) by exact_mod_cast a0.le).trans lx
  have realry : 0≤ry := (show 0≤(floorRadius j:ℝ) by exact_mod_cast b0.le).trans ly
  have value := Exact.Interval.RationalTrig.cosTurn_enclosed t (show t∈Set.Icc (0:ℚ) 1 by exact ⟨t0,by linarith only [th]⟩)
  have coslim : Real.cos (2*Real.pi*t)≤(cosine t:ℝ) := by
    unfold cosine;rw [Rat.cast_min,Rat.cast_one];exact le_min (Real.cos_le_one _) value.2
  have fee := envelope_sound a0.le b0.le cl (min_le_left _ _) lx ly
  have sq := (sq_le_sq₀ (length_nonneg _) (mul_nonneg (Nat.cast_nonneg _) leg_nonnegative)).mpr d
  rw [length_sq] at sq
  change sqDist x y≤_ at sq
  change x=Geometry.Wheel.PolarChordDistance.polarPoint rx (2*Real.pi*α) at px
  change y=Geometry.Wheel.PolarChordDistance.polarPoint ry (2*Real.pi*β) at py
  rw [px,py,sqDist_eq,Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint,Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint,
    Geometry.Wheel.PolarChordDistance.dot_polarPoint,show 2*Real.pi*β-2*Real.pi*α=2*Real.pi*(β-α) by ring] at sq
  by_contra! far
  have mul0 : 0≤2*Real.pi := by positivity
  have cmp := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg mul0 (show 0≤(t:ℝ) by exact_mod_cast t0))
      (show 2*Real.pi*|β-α|≤Real.pi by nlinarith only [mul_le_mul_of_nonneg_left half mul0]) (mul_le_mul_of_nonneg_left far.le mul0)
  have eq : 2*Real.pi*|β-α|=|2*Real.pi*(β-α)| := by rw [abs_mul,abs_of_nonneg mul0]
  rw [eq,Real.cos_abs] at cmp
  have scaled := mul_le_mul_of_nonneg_left (cmp.trans coslim) (mul_nonneg realrx realry)
  have realprice : ((n:ℝ)*(maxLeg:ℝ))^2 < (envelope (floorRadius i) (floorRadius j) (cosine t):ℝ) := by exact_mod_cast positive
  nlinarith only [sq,scaled,fee,realprice]

theorem modulo {i j n : Nat} {t : ℚ} {α β rx ry : ℝ} {x y : Point} (ok : test i j n t=true)
    (lx : (floorRadius i:ℝ)≤rx) (ly : (floorRadius j:ℝ)≤ry)
    (px : x=vsmul rx (boundaryPoint α)) (py : y=vsmul ry (boundaryPoint β))
    (d : length (vsub x y)≤(n:ℝ)*(maxLeg:ℝ)) : ∃ k : ℤ, |β-α-k|≤(t:ℝ) := by
  obtain ⟨k,half⟩ := nearest_integer (β-α)
  have shift : boundaryPoint (β-(k:ℝ))=boundaryPoint β := by
    simpa only [Int.cast_neg,sub_eq_add_neg] using Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift β (-k)
  have move : β-(k:ℝ)-α=β-α-k := by ring
  have h := principal (α:=α) (β:=β-k) ok lx ly px (by rwa [shift]) d (by rwa [move])
  exact ⟨k,by rwa [move] at h⟩
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
