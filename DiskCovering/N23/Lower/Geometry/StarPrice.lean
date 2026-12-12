module

public import DiskCovering.N23.Lower.Geometry.TrianglePrice

@[expose] public section

/-! One-angle prices for good faces and complete actual stars. The acute
interval uses two sine tangents; the obtuse interval uses one concave chord.
These estimates suffice for the B13 low-degree losses without enumerating
star shapes or solving a constrained four-angle maximization. -/
namespace DiskCovering.N23.Lower.Geometry.StarPrice
open DiskCovering.Geometry.Basic (cross)

open Set DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N23.Lower.Geometry.TrianglePrice
open scoped BigOperators
noncomputable section

def F (theta : ℝ) : ℝ := Real.sin theta*(1+Real.cos theta)

theorem F_sine (theta : ℝ) :
    F theta=Real.sin theta+Real.sin (2*theta)/2 := by
  rw [F,Real.sin_two_mul]
  ring

def acuteCeiling (eta a : ℝ) : ℝ :=
  F a+eta*a+Real.pi/2*|Real.cos a+Real.cos (2*a)+eta|

theorem acute_price {theta a eta : ℝ}
    (ht : theta∈Icc (0 : ℝ) (Real.pi/2)) (ha : a∈Icc (0 : ℝ) (Real.pi/2)) :
    F theta+eta*theta≤acuteCeiling eta a := by
  have h1 := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    (show a∈Icc (0 : ℝ) Real.pi from ⟨ha.1,by linarith [ha.2,Real.pi_pos]⟩)
    (show theta∈Icc (0 : ℝ) Real.pi from ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩)
  have h2 := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    (show 2*a∈Icc (0 : ℝ) Real.pi by constructor <;> linarith [ha.1,ha.2])
    (show 2*theta∈Icc (0 : ℝ) Real.pi by constructor <;> linarith [ht.1,ht.2])
  have hdiff : |theta-a|≤Real.pi/2 :=
    abs_le.mpr ⟨by linarith [ht.1,ha.2],by linarith [ht.2,ha.1]⟩
  have hmul : (Real.cos a+Real.cos (2*a)+eta)*(theta-a)≤
      |Real.cos a+Real.cos (2*a)+eta| * (Real.pi/2) := by
    calc
      _ ≤ |(Real.cos a+Real.cos (2*a)+eta)*(theta-a)| := le_abs_self _
      _ = |Real.cos a+Real.cos (2*a)+eta| * |theta-a| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  unfold acuteCeiling
  rw [F_sine theta,F_sine a]
  nlinarith

theorem obtuse_price {theta eta : ℝ}
    (ht : theta∈Icc (Real.pi/2) Real.pi) (heta : eta≤3/5) :
    F theta+eta*theta≤1+eta*Real.pi/2 := by
  let d:=Real.pi-theta
  have hd : d∈Icc (0 : ℝ) (Real.pi/2) := by
    constructor <;> dsimp [d] <;> linarith [ht.1,ht.2]
  have he : F theta=Real.sin d*(1-Real.cos d) := by
    have ht' : theta=Real.pi-d := by dsimp [d];ring
    rw [F,ht',Real.sin_pi_sub,Real.cos_pi_sub]
    ring
  have hc := lower_cosine_chord hd
  have hfactor : 0≤1-Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
  have hbound := mul_le_mul_of_nonneg_right (Real.sin_le_one d) hfactor
  have hscaled := mul_le_mul_of_nonneg_left hbound Real.pi_pos.le
  have hcoefficient : 0≤2-Real.pi*eta := by
    have hh := mul_le_mul_of_nonneg_left heta Real.pi_pos.le
    have hp : Real.pi<(10/3 : ℝ) := by linarith [Real.pi_lt_d20]
    linarith
  have hp := mul_nonneg hcoefficient (sub_nonneg.mpr hd.2)
  have hfinal : Real.pi*(F theta+eta*theta)≤Real.pi*(1+eta*Real.pi/2) := by
    rw [he]
    have hdt : d+theta=Real.pi := by dsimp [d];ring
    have hident := congrArg (fun x : ℝ => Real.pi*eta*x) hdt
    nlinarith [hc,hscaled,hp,hident]
  exact le_of_mul_le_mul_left hfinal Real.pi_pos

theorem all_angles {theta a eta C : ℝ}
    (ht : theta∈Icc (0 : ℝ) Real.pi) (ha : a∈Icc (0 : ℝ) (Real.pi/2))
    (heta : eta≤3/5) (hacute : acuteCeiling eta a≤C) (hobtuse : 1+eta*Real.pi/2≤C) :
    F theta+eta*theta≤C := by
  by_cases hhalf : theta≤Real.pi/2
  · exact (acute_price ⟨ht.1,hhalf⟩ ha).trans hacute
  · exact (obtuse_price ⟨(le_of_not_ge hhalf),ht.2⟩ heta).trans hobtuse

/-- The fixed angle belongs to the same geometric triangle. -/
theorem normalizedArea_le_F {a b c : ℝ} (h : angleDomain a b c) :
    normalizedArea a b c≤F a := by
  have he : 2*Real.sin b*Real.sin c=Real.cos (b-c)-Real.cos (b+c) := by
    rw [Real.cos_sub,Real.cos_add]
    ring
  have hs : Real.cos (b+c)= -Real.cos a := by
    rw [show b+c=Real.pi-a by linarith [h.2.2.2],Real.cos_pi_sub]
  have ha := Real.sin_nonneg_of_nonneg_of_le_pi h.1.1 h.1.2
  have hb : 2*Real.sin b*Real.sin c≤1+Real.cos a := by
    rw [he,hs]
    linarith [Real.cos_le_one (b-c)]
  have hm := mul_le_mul_of_nonneg_left hb ha
  unfold normalizedArea F
  nlinarith

theorem actual_face_price {a b c o : Point} {R r eta C : ℝ}
    (hR : 0≤R) (hr : 0≤r) (hRr : R≤r)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)≠0)
    (price : ∀ theta∈Icc (0 : ℝ) Real.pi, F theta+eta*theta≤C) :
    triangleArea a b c+r^2*eta*angle (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)≤r^2*C := by
  have ht : ∀ x y z : ℝ, angleDomain x y z → normalizedArea x y z+eta*x+0*y≤C := by
    intro x y z hd
    have hf := normalizedArea_le_F hd
    have hp := price x hd.1
    linarith
  have h := DiskCovering.N23.Lower.Geometry.TrianglePrice.actual_price hR hr hRr ha hb hc hne ht
  simpa only [zero_mul,add_zero,mul_assoc] using h

/-- Each actual face is counted once. The angular sum is the genuine star
sum of those same vectors; no area conclusion occurs among the premises. -/
theorem actual_star {n : ℕ} (center : Point) (vertex witness : Fin n→Point)
    (next : Fin n→Fin n) (R : Fin n→ℝ) {r eta C : ℝ}
    (hr : 0≤r) (hR : ∀ i,0≤R i) (hRr : ∀ i,R i≤r)
    (hc : ∀ i,sqDist center (witness i)=(R i)^2)
    (hl : ∀ i,sqDist (vertex i) (witness i)=(R i)^2)
    (hh : ∀ i,sqDist (vertex (next i)) (witness i)=(R i)^2)
    (hne : ∀ i,cross (DiskCovering.Geometry.Basic.vsub (vertex i) center) (DiskCovering.Geometry.Basic.vsub (vertex (next i)) center)≠0)
    (hsum : (∑ i,angle (DiskCovering.Geometry.Basic.vsub (vertex i) center) (DiskCovering.Geometry.Basic.vsub (vertex (next i)) center))=2*Real.pi)
    (price : ∀ theta∈Icc (0 : ℝ) Real.pi,F theta+eta*theta≤C) :
    (∑ i,triangleArea center (vertex i) (vertex (next i)))≤
      r^2*((n : ℝ)*C-2*Real.pi*eta) := by
  have hpoint (i : Fin n) := actual_face_price (hR i) hr (hRr i)
    (hc i) (hl i) (hh i) (hne i) price
  have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hpoint i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  nlinarith

end
end DiskCovering.N23.Lower.Geometry.StarPrice
