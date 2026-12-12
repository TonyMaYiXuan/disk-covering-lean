module

public import DiskCovering.N6.Lower.Classification.Fan.ConvexityConditional
public import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate

@[expose] public section

namespace DiskCovering.N6.Lower.Classification.Fan.Convexity
open Root (radius)
open scoped BigOperators
open DiskCovering.N6.Lower.Classification.Fan.FourierData DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
noncomputable section

/-- The actual finite matrices imply the full-domain Hessian bound. -/
theorem hessian_lower (θ : Fin 7 → ℝ) (h : Anchor → ℝ)
    (hcycle : θ 6=θ 0+2*Real.pi) (hzero : θ 0=0)
    (hgap : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap θ i ≤ 59/50) (hh0 : h 0=0) :
    (1/1000 : ℝ)*(∑ i : Fin 5, (h i.succ)^2) ≤
      DiskCovering.Energy.Analytic.CosinePolynomial.second DiskCovering.N6.Lower.Classification.Fan.Fourier.frequencyReal DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient
        (fun i => θ i.castSucc) h-
        2*(49/1000 : ℝ)*(-h 1)*(h 4-h 5) :=
  hessian_lower_of matrix_checks θ h hcycle hzero hgap hh0

/-- The actual finite rod gate implies the full-domain rod bound. -/
theorem rod_bound (θ : Fin 7 → ℝ)
    (hcycle : θ 6=θ 0+2*Real.pi) (hzero : θ 0=0)
    (hgap : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap θ i ≤ 59/50) (e : Edge) :
    sqDist (DiskCovering.N6.Lower.Classification.Fan.Fourier.net (fun i => θ i.castSucc) (edges e).1)
      (DiskCovering.N6.Lower.Classification.Fan.Fourier.net (fun i => θ i.castSucc) (edges e).2) ≤
        (169/100 : ℝ)*radius^2 :=
  rod_bound_of rod_checks θ hcycle hzero hgap e

end
end DiskCovering.N6.Lower.Classification.Fan.Convexity
