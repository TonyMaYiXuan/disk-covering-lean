module

public import DiskCovering.N26.Lower.Candidate.Hessian.Matrix
public import DiskCovering.N26.Lower.Exact.RoundedProduct
public import DiskCovering.Energy.Simplex.QuarticSimplex
public import DiskCovering.Energy.Simplex.SimplexBernstein

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
noncomputable section

def tail (α : Anchor → ℝ) (i : Anchor) : ℝ := ∑ j, if i < j then α j else 0

def cappedAngles (A S : ℝ) (x : Anchor → ℝ) (j : Anchor) : ℝ :=
  2*Real.pi*(j.val*A - S * ∑ i, if i < j then x i else 0)

/-- The phase center and half-width use the tail sums of this same frequency. -/
theorem phase_reduction (α x ε : Anchor → ℝ) (A S m r : ℝ)
    (hx : ∑ i, x i = 1) (ht : ∀ i, tail α i = m - (r/2)*ε i) :
    Energy.Analytic.CosinePolynomial.phase α (cappedAngles A S x) =
      2*Real.pi*(A*(∑ j, j.val*α j)-S*m) + (Real.pi*S*r)*(∑ i, x i*ε i) := by
  have exchange : (∑ j, α j * ∑ i, if i < j then x i else 0) =
      ∑ i, x i*tail α i := by
    simp only [tail, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [h,mul_comm]
  have centers : (∑ i, x i*tail α i) = m-r/2*(∑ i, x i*ε i) := by
    calc
      _ = (∑ i, x i*m) - (r/2)*(∑ i, x i*ε i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [ht i]
        ring
      _ = _ := by rw [← Finset.sum_mul, hx, one_mul]
  have expand (j : Anchor) : α j * cappedAngles A S x j =
      (2*Real.pi*A)*(j.val*α j) -
        (2*Real.pi*S)*(α j * (∑ i, if i < j then x i else 0)) := by
    unfold cappedAngles
    ring
  unfold Energy.Analytic.CosinePolynomial.phase
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, exchange, centers]
  ring

theorem phase_coordinate_bound (x ε : Anchor → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1) (he : ∀ i, |ε i| ≤ 1) : |∑ i, x i*ε i| ≤ 1 := by
  calc
    _ ≤ ∑ i, |x i*ε i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, x i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hx i)]
      exact mul_le_of_le_one_right (hx i) (he i)
    _ = 1 := hs

/-- The Taylor/Chebyshev approximation needs only two scalar errors for an
    entire frequency width, with its actual signed phase coefficient. -/
theorem phase_remainder (C μ t p q ec es : ℝ)
    (hc : |Real.cos t-p| ≤ ec) (hs : |Real.sin t-q| ≤ es) :
    -C*Real.cos μ*p + C*Real.sin μ*q -
      |C| * (|Real.cos μ| * ec+|Real.sin μ| * es) ≤ -C*Real.cos (μ+t) := by
  have h₁ : |(-C*Real.cos μ)*(Real.cos t-p)| ≤ |C| * |Real.cos μ| * ec := by
    rw [abs_mul, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hc (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h₂ : |(C*Real.sin μ)*(Real.sin t-q)| ≤ |C| * |Real.sin μ| * es := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [Real.cos_add]
  nlinarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1]

theorem rounding_lower (u v tc ts : ℤ) (mc ms : ℕ) (a b p q : ℝ)
    (hu : |(u:ℝ)/10^11-a| ≤ 1/10^11)
    (hv : |(v:ℝ)/10^11-b| ≤ 1/10^11)
    (hp : |(tc:ℝ)/10^7-p| ≤ 1/10^7) (hq : |(ts:ℝ)/10^7-q| ≤ 1/10^7)
    (hc : |(tc:ℝ)| ≤ (mc:ℝ)) (hs : |(ts:ℝ)| ≤ (ms:ℝ)) :
    ((u:ℝ)*tc+(v:ℝ)*ts)/10^18 -
      ((mc:ℝ)+(ms:ℝ)+2+|(u:ℝ)|+|(v:ℝ)|)/10^18 ≤ a*p+b*q := by
  have h := DiskCovering.N26.Lower.Exact.RoundedProduct.rounded_pair_error (10^11) (10^7) a b p q u v tc ts mc ms
    (by norm_num) (by norm_num) hu hv hp hq hc hs
  have upper := (abs_le.mp h).2
  norm_num at upper ⊢
  linarith

/-- Error paid once per actual frequency in the Hessian directional form. -/
theorem rank_one_lower {I : Type*} [Fintype I] (b f a ε : I → ℝ)
    (h : ∀ i, b i - ε i ≤ f i) :
    (∑ i, b i*(a i)^2) - (∑ i, ε i*(a i)^2) ≤ ∑ i, f i*(a i)^2 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

def faceQuartic (x y a b c d e : ℝ) : ℝ :=
  x^4*a+4*x^3*y*b+6*x^2*y^2*c+4*x*y^3*d+y^4*e

/-- The two exceptional coefficient families are elevated independently on
    their actual two coordinates, including the zero-mass boundary. -/
theorem elevated_nonneg {x y a b c d e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h0 : 0 ≤ 5*a) (h1 : 0 ≤ 4*b+a) (h2 : 0 ≤ 3*c+2*b)
    (h3 : 0 ≤ 2*d+3*c) (h4 : 0 ≤ e+4*d) (h5 : 0 ≤ 5*e) :
    0 ≤ faceQuartic x y a b c d e := by
  by_cases hxy : x+y = 0
  · have hx0 : x=0 := by linarith
    have hy0 : y=0 := by linarith
    simp [hx0,hy0,faceQuartic]
  have positive : 0 < 5*(x+y) := by
    have hh := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    linarith
  have id : (5*(x+y))*faceQuartic x y a b c d e =
      x^5*(5*a)+5*x^4*y*(4*b+a)+10*x^3*y^2*(3*c+2*b)+
      10*x^2*y^3*(2*d+3*c)+5*x*y^4*(e+4*d)+y^5*(5*e) := by
    unfold faceQuartic
    ring
  have hmul : 0 ≤ 5*(x+y)*faceQuartic x y a b c d e := by rw [id]; positivity
  exact nonneg_of_mul_nonneg_right hmul positive

end
end DiskCovering.N26.Lower.Candidate.Hessian
