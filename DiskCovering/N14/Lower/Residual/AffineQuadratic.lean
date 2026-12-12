module

public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Energy.Analytic.CosinePolynomial

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.AffineQuadratic
open scoped BigOperators
noncomputable section

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def linear (a x : I → ℝ) : ℝ := ∑ i, a i*x i

def combine (D : I → J → ℝ) (x : I → ℝ) : J → ℝ :=
  fun j => ∑ i, D i j*x i

def pull (A : J → J → ℝ) (D : I → J → ℝ) (i j : I) : ℝ :=
  ∑ k, ∑ l, A k l*D i k*D j l

theorem sum_four (f : I → J → K → L → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) =
      ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm

theorem linear_combine (a : J → ℝ) (D : I → J → ℝ) (x : I → ℝ) :
    linear a (combine D x) = linear (fun i => linear a (D i)) x := by
  simp only [linear, combine, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_separated (a b x : I → ℝ) :
    Energy.Graph.GramDomination.quad (fun i j => a i*b j) x = linear a x*linear b x := by
  simp only [Energy.Graph.GramDomination.quad, linear, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_pull (A : J → J → ℝ) (D : I → J → ℝ) (x : I → ℝ) :
    Energy.Graph.GramDomination.quad (pull A D) x =
      Energy.Graph.GramDomination.quad A (combine D x) := by
  simp only [Energy.Graph.GramDomination.quad, pull, combine, Finset.sum_mul, Finset.mul_sum]
  rw [sum_four]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_scale (A : I → I → ℝ) (t : ℝ) (x : I → ℝ) :
    Energy.Graph.GramDomination.quad A (fun i => t*x i) =
      t^2*Energy.Graph.GramDomination.quad A x := by
  simp only [Energy.Graph.GramDomination.quad, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem phase_scale (a x : I → ℝ) (t : ℝ) :
    Energy.Analytic.CosinePolynomial.phase a (fun i => t*x i) =
      t*Energy.Analytic.CosinePolynomial.phase a x := by
  simp only [Energy.Analytic.CosinePolynomial.phase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem first_combine (a : K → J → ℝ) (c : K → ℝ)
    (theta : J → ℝ) (D : I → J → ℝ) (x : I → ℝ) (t : ℝ) :
    Energy.Analytic.CosinePolynomial.first a c theta (fun j => t*combine D x j) =
      t*linear (fun i => Energy.Analytic.CosinePolynomial.first a c theta (D i)) x := by
  have hp (k : K) : Energy.Analytic.CosinePolynomial.phase (a k) (combine D x) =
      ∑ i, Energy.Analytic.CosinePolynomial.phase (a k) (D i)*x i :=
    linear_combine (a k) D x
  simp only [Energy.Analytic.CosinePolynomial.first, phase_scale, hp, linear,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Homogenization of a quadratic Taylor lower. The only normalization is
the displayed linear equation, which is Σx=1 for B10 and y₀=1 for B11. -/
theorem representation (v p : ℝ) (g z x : I → ℝ)
    (A : J → J → ℝ) (D : I → J → ℝ)
    (hnormal : linear z x = 1) :
    Energy.Graph.GramDomination.quad (fun i j =>
      v*z i*z j+p*(g i*z j+g j*z i)-2*p^2*pull A D i j) x =
      v+2*p*linear g x-
        Energy.Graph.GramDomination.quad A (fun j => (2*p)*combine D x j)/2 := by
  have he (i j : I) :
      (v*z i*z j+p*(g i*z j+g j*z i)-2*p^2*pull A D i j)*x i*x j =
      v*((z i*z j)*x i*x j)+
        p*(((g i*z j)*x i*x j)+((z i*g j)*x i*x j))-
        2*p^2*(pull A D i j*x i*x j) := by ring
  have hsplit : Energy.Graph.GramDomination.quad (fun i j =>
      v*z i*z j+p*(g i*z j+g j*z i)-2*p^2*pull A D i j) x =
      v*Energy.Graph.GramDomination.quad (fun i j => z i*z j) x+
      p*(Energy.Graph.GramDomination.quad (fun i j => g i*z j) x+
        Energy.Graph.GramDomination.quad (fun i j => z i*g j) x)-
      2*p^2*Energy.Graph.GramDomination.quad (pull A D) x := by
    simp only [Energy.Graph.GramDomination.quad, he]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_add]
  rw [hsplit,quad_separated,quad_separated,quad_separated,hnormal,
    quad_pull,quad_scale]
  ring

end
end DiskCovering.N14.Lower.Residual.AffineQuadratic
