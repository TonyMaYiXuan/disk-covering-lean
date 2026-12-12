module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Tactic

@[expose] public section

/-! Coordinate derivatives and an affine tangent direction in a finite
real product.  The coordinate derivatives are actual one-variable
derivatives; no proposed Jacobian is treated as an assumption. -/
namespace DiskCovering.N29.Root.AffineDirectionalDerivative
noncomputable section

variable {n : ℕ}

theorem affine_hasDerivAt (x d : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • d) d t := by
  have h := HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id t) d)
  rw [one_smul] at h
  exact h

/-- A coordinate update has exactly the corresponding unit tangent. -/
theorem update_hasDerivAt (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t)
      (Pi.single i (1 : ℝ)) (x i) := by
  classical
  have h := HasDerivAt.const_add x
    (HasDerivAt.smul_const (HasDerivAt.sub_const (x i) (hasDerivAt_id (x i)))
      (Pi.single i (1 : ℝ)))
  have heq : (fun t : ℝ => x + (t - x i) • Pi.single i (1 : ℝ)) =
      (fun t => Function.update x i t) := by
    funext t
    ext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  rw [one_smul] at h
  change HasDerivAt (fun t : ℝ => x + (t - x i) • Pi.single i (1 : ℝ))
    (Pi.single i (1 : ℝ)) (x i) at h
  rw [heq] at h
  exact h

theorem coordinate_hasDerivAt
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    HasDerivAt (fun t => f (Function.update x i t))
      ((fderiv ℝ f x) (Pi.single i (1 : ℝ))) (x i) := by
  have ho : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa using hf.hasFDerivAt
  exact ho.comp_hasDerivAt (x i) (update_hasDerivAt x i)

/-- The full derivative is determined by all actual coordinate derivatives. -/
theorem fderiv_apply_eq_sum
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (a d : Fin n → ℝ)
    (ha : ∀ i, HasDerivAt (fun t => f (Function.update x i t)) (a i) (x i)) :
    (fderiv ℝ f x) d = ∑ i, a i * d i := by
  classical
  have hb (i : Fin n) : (fderiv ℝ f x) (Pi.single i (1 : ℝ)) = a i :=
    (coordinate_hasDerivAt hf i).unique (ha i)
  have hd : (∑ i : Fin n, d i • Pi.single i (1 : ℝ)) = d := by
    ext j
    simp [Pi.single_apply]
  calc
    (fderiv ℝ f x) d =
        (fderiv ℝ f x) (∑ i : Fin n, d i • Pi.single i (1 : ℝ)) := by rw [hd]
    _ = ∑ i, a i * d i := by simp [map_sum, hb, mul_comm]

theorem hasDerivAt_affine
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (a d : Fin n → ℝ)
    (ha : ∀ i, HasDerivAt (fun t => f (Function.update x i t)) (a i) (x i)) :
    HasDerivAt (fun t : ℝ => f (x + t • d)) (∑ i, a i * d i) 0 := by
  have ho : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • d) := by
    simpa using hf.hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => f (x + t • d)) ((fderiv ℝ f x) d) 0 := by
    exact ho.comp_hasDerivAt 0 (affine_hasDerivAt x d 0)
  rwa [fderiv_apply_eq_sum hf a d ha] at h

/-- A convenient version that reads the coordinates directly with `deriv`. -/
theorem hasDerivAt_affine_of_differentiable
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (d : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • d))
      (∑ i, deriv (fun t => f (Function.update x i t)) (x i) * d i) 0 := by
  apply hasDerivAt_affine hf _ d
  intro i
  exact (coordinate_hasDerivAt hf i).differentiableAt.hasDerivAt

end
end DiskCovering.N29.Root.AffineDirectionalDerivative
