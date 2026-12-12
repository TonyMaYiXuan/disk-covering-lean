module

public import DiskCovering.N28.Lower.Classification.OwnerJensen
public import DiskCovering.Geometry.Circle.CircleIntersection

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
open Geometry.Basic (cross dot sqNorm sqNorm_nonneg vsub)

noncomputable section
def A : ℝ := 3*Real.sqrt 3/4
def intercept : ℝ := A - 207/250
def tax (z : ℝ) : ℝ := max 0 (intercept - 19/100*z)
def faceArea (a b c : Point) : ℝ := (cross a b + cross b c + cross c a)/2

theorem area_cycle (a b c : Point) : faceArea a b c = faceArea b c a := by
  dsimp [faceArea]; ring

private theorem norm_cross (d e : Point) : (cross d e)^2 ≤ sqNorm d*sqNorm e := by
  have h : (cross d e)^2+(dot d e)^2=sqNorm d*sqNorm e := by dsimp [dot,cross,sqNorm]; ring
  linarith [sq_nonneg (dot d e)]

/-- Rational quadratic supports for both radicals in the single-edge
capacity, valid on the closed interval including both degenerate endpoints. -/
theorem affine_scalar {x y z : ℝ} (_hz : 0 ≤ z) (h4 : z ≤ 4)
    (hx : x^2 ≤ z) (hy : y^2 ≤ 4*z-z^2) :
    x/2+y/4 ≤ 207/250 + (19/100)*z := by
  have hx' : 2*(13864/10000:ℝ)*x ≤ z+(13864/10000:ℝ)^2 := by
    nlinarith only [hx,sq_nonneg (x-13864/10000)]
  have hy' : 2*(19985/10000:ℝ)*y ≤ (4-2*(961/500:ℝ))*z+
      (961/500:ℝ)^2+(19985/10000:ℝ)^2 := by
    nlinarith only [hy,sq_nonneg (y-19985/10000),sq_nonneg (z-961/500)]
  linarith only [hx',hy',h4]

/-- A shared radius-one witness suffices for the affine capacity at an actual
side. Translating the third vertex relative to the witness and the base midpoint
gives the two squared quantities bounded in the preceding lemma. -/
theorem one_edge_data {a b c w : Point} (ha : sqDist w a ≤ 1) (hb : sqDist w b ≤ 1)
    (hc : sqDist w c ≤ 1) : ∃ x y : ℝ, 0≤sqDist a b ∧ sqDist a b≤4 ∧
      x^2≤sqDist a b ∧ y^2≤4*sqDist a b-(sqDist a b)^2 ∧ faceArea a b c=x/2+y/4 := by
  let d := vsub b a
  let m : Point := ((a.1+b.1)/2,(a.2+b.2)/2)
  let v := vsub c w
  let h := vsub w m
  let z := sqDist a b
  have hzd : sqNorm d = z := by dsimp [sqNorm,d,z,sqDist,vsub]; ring
  have hz : 0 ≤ z := hzd ▸ sqNorm_nonneg d
  have hv : sqNorm v ≤ 1 := by
    calc
      _ = sqDist w c := by dsimp [sqNorm,v,sqDist,vsub]; ring
      _ ≤ _ := hc
  have hm : 4*sqNorm h + z = 2*(sqDist w a+sqDist w b) := by
    dsimp [h,m,z,sqNorm,sqDist,vsub]; ring
  have hn := sqNorm_nonneg h
  have hz4 : z ≤ 4 := by linarith
  have hx : (cross d v)^2 ≤ z := by
    calc
      _ ≤ sqNorm d * sqNorm v := norm_cross _ _
      _ ≤ z*1 := by rw [hzd]; exact mul_le_mul_of_nonneg_left hv hz
      _ = _ := mul_one _
  have hh : 4*sqNorm h ≤ 4-z := by linarith
  have hy : (2*cross d h)^2 ≤ 4*z-z^2 := by
    have hcross := norm_cross d h
    rw [hzd] at hcross
    nlinarith only [hcross,mul_le_mul_of_nonneg_left hh hz]
  have harea : faceArea a b c = cross d v / 2 + (2*cross d h)/4 := by
    dsimp [faceArea,d,h,v,m,cross,vsub]; ring
  exact ⟨_,_,hz,hz4,hx,hy,harea⟩

theorem one_edge {a b c w : Point} (ha : sqDist w a ≤ 1) (hb : sqDist w b ≤ 1)
    (hc : sqDist w c ≤ 1) : faceArea a b c ≤ 207/250 + (19/100)*sqDist a b := by
  obtain ⟨x,y,hz,h4,hx,hy,harea⟩ := one_edge_data ha hb hc
  rw [harea]
  exact affine_scalar hz h4 hx hy

theorem two_edge_area (a b c : Point) : faceArea a b c ≤ (sqDist a b+sqDist b c)/4 := by
  have h := sq_nonneg ((b.1-a.1)-(c.2-b.2))
  have k := sq_nonneg ((b.2-a.2)+(c.1-b.1))
  dsimp [faceArea,sqDist,cross]
  nlinarith only [h,k]

private theorem joint_scalar {area z₁ z₂ : ℝ} (ha : area ≤ A)
    (h₁ : area ≤ 207/250+19/100*z₁) (h₂ : area ≤ 207/250+19/100*z₂)
    (hb : area ≤ (z₁+z₂)/4) : area + tax z₁ + tax z₂ ≤ A := by
  have hA : A < 13/10 := by
    have ht : Real.sqrt 3 < 26/15 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [A]; linarith
  have hp : intercept ≤ 2 * A * (19/100) := by dsimp [intercept]; linarith
  unfold tax
  by_cases h1 : 0 ≤ intercept-19/100*z₁ <;> by_cases h2 : 0 ≤ intercept-19/100*z₂
  · rw [max_eq_right h1,max_eq_right h2]
    dsimp [intercept] at *
    linarith
  · rw [max_eq_right h1,max_eq_left (le_of_not_ge h2)]
    dsimp [intercept]
    linarith
  · rw [max_eq_left (le_of_not_ge h1),max_eq_right h2]
    dsimp [intercept]
    linarith
  · rw [max_eq_left (le_of_not_ge h1),max_eq_left (le_of_not_ge h2)]
    linarith

theorem pays_two {a b c w : Point} (ha : sqDist w a ≤ 1) (hb : sqDist w b ≤ 1)
    (hc : sqDist w c ≤ 1) : faceArea a b c + tax (sqDist a b) + tax (sqDist b c) ≤ A := by
  have hclassic := Classification.FaceBudget.triangle_bound (r := 1)
    (by simpa using ha) (by simpa using hb) (by simpa using hc)
  have ht : faceArea a b c ≤ A := by
    dsimp [faceArea,A]
    norm_num at hclassic
    linarith
  apply joint_scalar ht (one_edge ha hb hc)
  · rw [area_cycle]; exact one_edge hb hc ha
  · exact two_edge_area a b c

theorem pays_rim {a b c w : Point} (ha : sqDist w a ≤ 1) (hb : sqDist w b ≤ 1)
    (hc : sqDist w c ≤ 1) (X Y Z : Prop) [Decidable X] [Decidable Y] [Decidable Z]
    (hnot : ¬ (X ∧ Y ∧ Z)) :
    faceArea a b c + (if X then tax (sqDist a b) else 0) +
      (if Y then tax (sqDist b c) else 0) + (if Z then tax (sqDist c a) else 0) ≤ A := by
  have ab := pays_two ha hb hc
  have bc := pays_two hb hc ha
  have ca := pays_two hc ha hb
  rw [← area_cycle a b c] at bc
  rw [area_cycle c a b] at ca
  have h₁ : 0 ≤ tax (sqDist a b) := le_max_left _ _
  have h₂ : 0 ≤ tax (sqDist b c) := le_max_left _ _
  have h₃ : 0 ≤ tax (sqDist c a) := le_max_left _ _
  by_cases hx : X <;> by_cases hy : Y <;> by_cases hz : Z <;>
    simp_all only [ite_eq_left,ite_false,true_and,and_true,not_true_eq_false] <;> linarith

end
end DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
