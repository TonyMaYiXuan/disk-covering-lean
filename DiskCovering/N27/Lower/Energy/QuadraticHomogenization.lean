module

public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-! Exact homogenization using one nonzero total mass. -/
namespace DiskCovering.N27.Lower.Energy.QuadraticHomogenization
open scoped BigOperators

theorem double_product {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i, ∑ j, u i*v j)=(∑ i, u i)*(∑ j, v j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem homogenization {n : ℕ} (H : Fin n → Fin n → ℝ)
    (l x : Fin n → ℝ) (constant target D : ℝ)
    (hD : D ≠ 0) (hm : ∑ i, x i = D) :
    DiskCovering.Energy.Graph.GramDomination.quad
      (fun i j => H i j+(l i+l j)/2*D⁻¹+(constant-target)*(D⁻¹*D⁻¹)) x =
      DiskCovering.Energy.Graph.GramDomination.quad H x+(∑ i, l i*x i)+constant-target := by
  have hlinear : (∑ i, ∑ j, ((l i+l j)/2*D⁻¹)*x i*x j) = ∑ i, l i*x i := by
    have he : (∑ i, ∑ j, ((l i+l j)/2*D⁻¹)*x i*x j) =
        (D⁻¹/2)*((∑ i, ∑ j, (l i*x i)*x j)+(∑ i, ∑ j, x i*(l j*x j))) := by
      symm
      calc
        _ = ∑ i, ∑ j, (D⁻¹/2)*((l i*x i)*x j+x i*(l j*x j)) := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [he,double_product,double_product,hm]
    field_simp [hD]
    ring
  have hconstant : (∑ i, ∑ j, ((constant-target)*(D⁻¹*D⁻¹))*x i*x j) = constant-target := by
    have he : (∑ i, ∑ j, ((constant-target)*(D⁻¹*D⁻¹))*x i*x j) =
        (constant-target)*(D⁻¹*D⁻¹)*(∑ i, ∑ j, x i*x j) := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [he,double_product,hm]
    field_simp [hD]
  simp only [DiskCovering.Energy.Graph.GramDomination.quad, add_mul, Finset.sum_add_distrib]
  rw [hlinear,hconstant]
  ring

end DiskCovering.N27.Lower.Energy.QuadraticHomogenization
