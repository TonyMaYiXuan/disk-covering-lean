module

public import DiskCovering.Energy.Simplex.QuarticSimplex
public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-!
Whole-simplex quartic cosine bounds with a constant quadratic correction.
The correction is included before the finite matrix test, so a product of
two boundary deficits can be subtracted without losing its mixed curvature.
All finite coefficient premises are explicit; applications must discharge
them with the coefficients of their actual Fourier function.
-/

namespace DiskCovering.N6.Lower.Energy.QuarticCosine

open scoped BigOperators
open DiskCovering.Energy.Simplex.QuarticSimplex
noncomputable section

variable {I M D : Type*} [Fintype I] [Fintype M] [Fintype D]

theorem average_mul_const (x : I → ℝ) (f : (Fin 4 → I) → ℝ) (c : ℝ) :
    average x (fun t => f t * c) = average x f * c := by
  have heq : (fun t => f t * c) = fun t => c * f t := by
    funext t
    ring
  rw [heq, average_smul]
  ring

theorem cosine_lower (x z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (a c R : ℝ) (lower : (Fin 4 → I) → ℝ)
    (hz : ∀ i, |z i| ≤ R)
    (hcoeff : ∀ t, lower t ≤ a * cosinePolar z c R t -
      |a| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error c R) :
    average x lower ≤ a * Real.cos (c + ∑ i, x i * z i) := by
  have hm := average_mono x hx lower
    (fun t => a * cosinePolar z c R t - |a| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error c R)
    hcoeff
  rw [average_sub, average_smul, average_const x hsum,
    cosine_representation x z hsum] at hm
  have he := (abs_le.mp (DiskCovering.Energy.Analytic.TrigonometricQuartic.weighted_cosine_error
    a c R (∑ i, x i * z i) (phase_abs_le x z hx hsum R hz))).1
  linarith

theorem cosine_upper (x z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (a c R : ℝ) (upper : (Fin 4 → I) → ℝ)
    (hz : ∀ i, |z i| ≤ R)
    (hcoeff : ∀ t, a * cosinePolar z c R t +
      |a| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error c R ≤ upper t) :
    a * Real.cos (c + ∑ i, x i * z i) ≤ average x upper := by
  have hm := average_mono x hx
    (fun t => a * cosinePolar z c R t + |a| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error c R)
    upper hcoeff
  rw [average_add, average_smul, average_const x hsum,
    cosine_representation x z hsum] at hm
  have he := (abs_le.mp (DiskCovering.Energy.Analytic.TrigonometricQuartic.weighted_cosine_error
    a c R (∑ i, x i * z i) (phase_abs_le x z hx hsum R hz))).2
  linarith

/-- Finite matrix inequalities imply the Hessian bound at every point of
the simplex.  `constant` includes any constant curvature correction. -/
theorem quadratic_lower
    (freq : M → D → ℝ) (a center R : M → ℝ)
    (vertex : M → I → ℝ) (lower : M → (Fin 4 → I) → ℝ)
    (constant γ : ℝ) (x : I → ℝ) (h : D → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hmode : ∀ m t, lower m t ≤
      a m * cosinePolar (vertex m) (center m) (R m) t -
        |a m| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error (center m) (R m))
    (hcoeff : ∀ t, γ * (∑ d, h d^2) ≤
      constant + ∑ m, lower m t * (∑ d, freq m d * h d)^2) :
    γ * (∑ d, h d^2) ≤ constant +
      ∑ m, a m * Real.cos (center m + ∑ i, x i * vertex m i) *
        (∑ d, freq m d * h d)^2 := by
  let power : M → ℝ := fun m => (∑ d, freq m d * h d)^2
  have havg := average_mono x hx (fun _ : Fin 4 → I => γ * ∑ d, h d^2)
    (fun t => constant + ∑ m, lower m t * power m) hcoeff
  rw [average_const x hsum, average_add, average_const x hsum,
    average_sum] at havg
  simp_rw [average_mul_const] at havg
  have hm (m : M) : average x (lower m) * power m ≤
      a m * Real.cos (center m + ∑ i, x i * vertex m i) * power m :=
    mul_le_mul_of_nonneg_right
      (cosine_lower x (vertex m) hx hsum (a m) (center m) (R m)
        (lower m) (hvertex m) (hmode m)) (sq_nonneg _)
  exact havg.trans (add_le_add_right
    (Finset.sum_le_sum (fun m _ => hm m)) constant)

/-- The scalar companion bounds every squared length of the same harmonic
realization on the whole simplex. -/
theorem scalar_upper
    (a center R : M → ℝ) (vertex : M → I → ℝ)
    (upper : M → (Fin 4 → I) → ℝ) (constant U : ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (hvertex : ∀ m i, |vertex m i| ≤ R m)
    (hmode : ∀ m t,
      a m * cosinePolar (vertex m) (center m) (R m) t +
        |a m| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error (center m) (R m) ≤ upper m t)
    (hcoeff : ∀ t, constant + ∑ m, upper m t ≤ U) :
    constant + ∑ m, a m * Real.cos (center m + ∑ i, x i * vertex m i) ≤ U := by
  have hm (m : M) := cosine_upper x (vertex m) hx hsum
    (a m) (center m) (R m) (upper m) (hvertex m) (hmode m)
  have hc := average_mono x hx (fun t => constant + ∑ m, upper m t)
    (fun _ : Fin 4 → I => U) hcoeff
  rw [average_add, average_const x hsum, average_sum,
    average_const x hsum] at hc
  exact (add_le_add_right (Finset.sum_le_sum (fun m _ => hm m)) constant).trans hc

def coefficientMatrix (freq : M → D → ℚ)
    (lower : M → (Fin 4 → I) → ℚ) (constant : D → D → ℚ)
    (t : Fin 4 → I) (i j : D) : ℚ :=
  constant i j + ∑ m, lower m t * freq m i * freq m j

omit [Fintype I] in
theorem coefficientMatrix_quadratic
    (freq : M → D → ℚ) (lower : M → (Fin 4 → I) → ℚ)
    (constant : D → D → ℚ) (t : Fin 4 → I) (h : D → ℝ) :
    DiskCovering.Energy.Graph.GramDomination.quad
      (fun i j => (coefficientMatrix freq lower constant t i j : ℝ)) h =
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (constant i j : ℝ)) h +
      ∑ m, (lower m t : ℝ) * (∑ d, (freq m d : ℝ) * h d)^2 := by
  have hgram := DiskCovering.Energy.Graph.GramDomination.quad_gram_identity
    (fun i j => ∑ m, (lower m t : ℝ) * (freq m i : ℝ) * (freq m j : ℝ))
    (fun m d => (freq m d : ℝ)) (fun m => (lower m t : ℝ)) (by intros; rfl) h
  have hadd : DiskCovering.Energy.Graph.GramDomination.quad
      (fun i j => (coefficientMatrix freq lower constant t i j : ℝ)) h =
      DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (constant i j : ℝ)) h +
      DiskCovering.Energy.Graph.GramDomination.quad
        (fun i j => ∑ m, (lower m t : ℝ) * (freq m i : ℝ) * (freq m j : ℝ)) h := by
    simp only [coefficientMatrix, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
      DiskCovering.Energy.Graph.GramDomination.quad, add_mul, Finset.sum_add_distrib]
  rw [hadd, hgram]

end
end DiskCovering.N6.Lower.Energy.QuarticCosine
