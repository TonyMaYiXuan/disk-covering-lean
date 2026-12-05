module

public import DiskCovering.N11.Lower.Residual.Compressed.Schema
public import DiskCovering.Energy.Simplex.QuarticSimplex

@[expose] public section

/-! Finite coefficient checks imply a bound on the actual exported polynomial.
The remaining trigonometric adapter is in ScalarSound11.  No analytic premise
is stored in a finite certificate. -/
namespace DiskCovering.N11.ResidualCompressed11
open scoped BigOperators
open MvPolynomial
noncomputable section

theorem eval_lowerPolynomial {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) (x : Fin B → ℝ) :
    CappedPolynomial.eval x (lowerPolynomial g t) =
      QuarticSimplex.average x (fun β => (tupleCoefficient g t β : ℝ)) := by
  simp [lowerPolynomial, CappedPolynomial.eval,
    QuarticSimplex.average, QuarticSimplex.weight, mul_comm]

theorem checkPolynomial_sound {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) (p : PolynomialCertificate B)
    (hc : checkPolynomial g t p = true)
    (x : Fin B → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hcap : ∀ i, x i ≤ (coordinateCap B : ℝ)) :
    (threshold : ℝ) ≤
      QuarticSimplex.average x (fun β => (tupleCoefficient g t β : ℝ)) := by
  rw [← eval_lowerPolynomial]
  have hc' : CappedPolynomial.check (coordinateCap B) threshold degree
      (lowerPolynomial g t)
      (fun k => semanticPolynomialTerm (p.terms k)) = true := by
    simpa only [checkPolynomial] using hc
  exact CappedPolynomial.check_sound (coordinateCap B) threshold degree
    (lowerPolynomial g t)
    (fun k => semanticPolynomialTerm (p.terms k)) hc' x hx hsum hcap

end
end DiskCovering.N11.ResidualCompressed11
