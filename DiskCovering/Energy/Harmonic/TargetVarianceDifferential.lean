module

public import DiskCovering.Energy.Harmonic.HarmonicFlow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace DiskCovering.Energy.Harmonic
open DiskCovering.Energy.Graph (divergence force_work_identity weightedEnergy weightedForce)
open Geometry.Basic (dot vsmul vsub)
open scoped BigOperators
noncomputable section

/-- Differentiate the target-variance functional along an arbitrary path.
At an exact-contact configuration the quadratic variance correction has zero
first derivative, and discrete integration by parts identifies the energy
derivative with the nodal divergence work. -/
theorem targetVarianceGap_deriv_of_contacts
    {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ)
    (z : ℝ → V → Point) (velocity : V → Point) (s₀ r c : ℝ)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 s₀)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 s₀)
    (hcontact : ∀ e, sqDist (z s₀ (edges e).1) (z s₀ (edges e).2) = r^2) :
    HasDerivAt (fun s => targetVarianceGap edges w (z s) r c)
      (2 * ∑ v, dot
        (divergence (fun e => (edges e).1) (fun e => (edges e).2)
          (weightedForce edges w (z s₀)) v) (velocity v)) s₀ := by
  let X : E → ℝ → ℝ := fun e s =>
    sqDist (z s (edges e).1) (z s (edges e).2)
  have hX (e : E) : HasDerivAt (X e)
      (2 * dot (vsub (z s₀ (edges e).1) (z s₀ (edges e).2))
        (vsub (velocity (edges e).1) (velocity (edges e).2))) s₀ := by
    have hdx := (hx (edges e).1).sub (hx (edges e).2)
    have hdy := (hy (edges e).1).sub (hy (edges e).2)
    have hsum := (hdx.pow 2).add (hdy.pow 2)
    unfold X
    convert hsum using 1
    all_goals first
    | rfl
    | (simp [vsub, dot]; ring)
  have henergy : HasDerivAt (fun s => weightedEnergy edges w (z s))
      (2 * ∑ e, w e * dot
        (vsub (z s₀ (edges e).1) (z s₀ (edges e).2))
        (vsub (velocity (edges e).1) (velocity (edges e).2))) s₀ := by
    have hsum := HasDerivAt.fun_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
      (hX e).const_mul (w e))
    convert hsum using 1
    all_goals first
    | rfl
    | (rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring)
  have hvariance : HasDerivAt
      (fun s => ∑ e, w e * (X e s - r^2)^2) 0 s₀ := by
    have hterm (e : E) : HasDerivAt (fun s => w e * (X e s - r^2)^2) 0 s₀ := by
      have h := (((hX e).sub_const (r^2)).pow 2).const_mul (w e)
      convert h using 1
      simp [hcontact e, X]
    convert HasDerivAt.fun_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) => hterm e) using 1
    simp
  have hgap : HasDerivAt (fun s => targetVarianceGap edges w (z s) r c)
      (2 * ∑ e, w e * dot
        (vsub (z s₀ (edges e).1) (z s₀ (edges e).2))
        (vsub (velocity (edges e).1) (velocity (edges e).2))) s₀ := by
    have hconst : HasDerivAt (fun _ : ℝ => r^2) 0 s₀ := hasDerivAt_const s₀ (r^2)
    have hvarmul := hvariance.const_mul (c / r^2)
    have h := (henergy.sub hconst).add hvarmul
    convert h using 1
    all_goals first
    | rfl
    | simp
  have hwork := force_work_identity
    (fun e : E => (edges e).1) (fun e => (edges e).2)
    (weightedForce edges w (z s₀)) velocity
  have hforce : (∑ e, w e * dot
      (vsub (z s₀ (edges e).1) (z s₀ (edges e).2))
      (vsub (velocity (edges e).1) (velocity (edges e).2))) =
      ∑ e, dot (weightedForce edges w (z s₀) e)
        (vsub (velocity (edges e).1) (velocity (edges e).2)) := by
    apply Finset.sum_congr rfl
    intro e _
    simp only [weightedForce, dot, vsmul]
    ring
  rw [hforce, ← hwork] at hgap
  exact hgap

/-- The exact-contact derivative vanishes whenever the nodal divergence has
zero work against the chosen velocity at every node. -/
theorem targetVarianceGap_deriv_of_contacts_zero
    {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ)
    (z : ℝ → V → Point) (velocity : V → Point) (s₀ r c : ℝ)
    (hx : ∀ v, HasDerivAt (fun s => (z s v).1) (velocity v).1 s₀)
    (hy : ∀ v, HasDerivAt (fun s => (z s v).2) (velocity v).2 s₀)
    (hcontact : ∀ e, sqDist (z s₀ (edges e).1) (z s₀ (edges e).2) = r^2)
    (hwork : ∀ v, dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w (z s₀)) v) (velocity v) = 0) :
    HasDerivAt (fun s => targetVarianceGap edges w (z s) r c) 0 s₀ := by
  have h := targetVarianceGap_deriv_of_contacts edges w z velocity s₀ r c hx hy hcontact
  convert h using 1
  simp [hwork]

end
end DiskCovering.Energy.Harmonic
