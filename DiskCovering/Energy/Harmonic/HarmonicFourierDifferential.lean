module

public import DiskCovering.Energy.Harmonic.HarmonicFourier
public import DiskCovering.Energy.Harmonic.DirichletResponse
public import DiskCovering.Energy.Harmonic.TargetVarianceDifferential

@[expose] public section

/-! Differentiation of one fixed harmonic-response realization along an
arbitrary affine angle path. The matrix is fixed; only its unit-circle
boundary arguments move. -/

namespace DiskCovering.Energy.Harmonic.HarmonicFourier
open DiskCovering.Energy.Graph (divergence weightedForce)
open Geometry.Basic (dot)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I]

def velocity (T : V → I → ℝ) (θ h : I → ℝ) (v : V) : Point :=
  (∑ j, T v j * (-Real.sin (θ j) * h j),
   ∑ j, T v j * (Real.cos (θ j) * h j))

theorem realization_line_deriv_x (T : V → I → ℝ) (θ h : I → ℝ)
    (t : ℝ) (v : V) :
    HasDerivAt
      (fun s => (realization T (Analytic.CosinePolynomial.line θ h s) v).1)
      (velocity T (Analytic.CosinePolynomial.line θ h t) h v).1 t := by
  have hd (j : I) : HasDerivAt (fun s : ℝ => θ j+s*h j) (h j) t := by
    simpa using ((hasDerivAt_id t).mul_const (h j)).const_add (θ j)
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
    ((hd j).cos).const_mul (T v j)) using 1
  all_goals rfl

theorem realization_line_deriv_y (T : V → I → ℝ) (θ h : I → ℝ)
    (t : ℝ) (v : V) :
    HasDerivAt
      (fun s => (realization T (Analytic.CosinePolynomial.line θ h s) v).2)
      (velocity T (Analytic.CosinePolynomial.line θ h t) h v).2 t := by
  have hd (j : I) : HasDerivAt (fun s : ℝ => θ j+s*h j) (h j) t := by
    simpa using ((hasDerivAt_id t).mul_const (h j)).const_add (θ j)
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
    ((hd j).sin).const_mul (T v j)) using 1
  all_goals rfl

theorem realization_line_zero_deriv_x (T : V → I → ℝ) (θ h : I → ℝ)
    (v : V) :
    HasDerivAt
      (fun s => (realization T (Analytic.CosinePolynomial.line θ h s) v).1)
      (velocity T θ h v).1 0 := by
  simpa only [Analytic.CosinePolynomial.line_zero] using realization_line_deriv_x T θ h 0 v

theorem realization_line_zero_deriv_y (T : V → I → ℝ) (θ h : I → ℝ)
    (v : V) :
    HasDerivAt
      (fun s => (realization T (Analytic.CosinePolynomial.line θ h s) v).2)
      (velocity T θ h v).2 0 := by
  simpa only [Analytic.CosinePolynomial.line_zero] using realization_line_deriv_y T θ h 0 v

theorem fullResponse_anchor_velocity {a f : ℕ}
    (T : Fin f → Fin a → ℝ) (θ h : Fin a → ℝ) (i : Fin a) :
    velocity (DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse T) θ h (Fin.castAdd f i)=
      (h i*(-Real.sin (θ i)),h i*Real.cos (θ i)) := by
  simp [velocity,DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse,mul_comm]

/-- Tangency is exactly the scalar determinant condition for a radial
force, in the point-coordinate convention used by the graph theories. -/
theorem dot_tangent (F : Point) (θ d : ℝ) :
    dot F (d*(-Real.sin θ),d*Real.cos θ)=
      d*(Real.cos θ*F.2-Real.sin θ*F.1) := by
  simp only [dot]
  ring

/-- At exact contacts, zero nodal work gives zero derivative of the actual
variance functional. No finite Fourier certificate is involved here. -/
theorem targetVariance_line_zero_deriv
    {E : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (T : V → I → ℝ)
    (θ h : I → ℝ) (r c : ℝ)
    (hcontact : ∀ e, sqDist (realization T θ (edges e).1)
      (realization T θ (edges e).2)=r^2)
    (hwork : ∀ v, dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w (realization T θ)) v) (velocity T θ h v)=0) :
    HasDerivAt
      (fun s => targetVarianceGap edges w (realization T (Analytic.CosinePolynomial.line θ h s)) r c)
      0 0 := by
  apply targetVarianceGap_deriv_of_contacts_zero edges w
    (fun s => realization T (Analytic.CosinePolynomial.line θ h s)) (velocity T θ h) 0 r c
  · exact realization_line_zero_deriv_x T θ h
  · exact realization_line_zero_deriv_y T θ h
  · simpa only [Analytic.CosinePolynomial.line_zero] using hcontact
  · simpa only [Analytic.CosinePolynomial.line_zero] using hwork

end
end DiskCovering.Energy.Harmonic.HarmonicFourier
