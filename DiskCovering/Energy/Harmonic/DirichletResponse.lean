module

public import DiskCovering.Exact.Matrix.HarmonicResponse
public import DiskCovering.Energy.Harmonic.HarmonicFourier

@[expose] public section

/-! A shared finite graph gives a harmonic realization once its Dirichlet
matrix equation is solved. All graph identities are proved with abstract
indices, before any actual matrix or coefficient table is substituted. -/

namespace DiskCovering.Energy.Harmonic.DirichletResponse
open DiskCovering.Energy.Graph (divergence scalarDivergence weightedForce)

open scoped BigOperators Matrix
noncomputable section

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

def incidence {R : Type*} [Ring R] (edges : E → V × V) (e : E) (v : V) : R :=
  (if (edges e).1 = v then 1 else 0) - (if (edges e).2 = v then 1 else 0)

def laplacian {R : Type*} [CommRing R]
    (edges : E → V × V) (w : E → R) : Matrix V V R :=
  fun v u => ∑ e, w e * incidence edges e v * incidence edges e u

omit [Fintype E] in
theorem incidence_action (edges : E → V × V) (e : E) (f : V → ℝ) :
    (∑ u, incidence edges e u * f u) = f (edges e).1 - f (edges e).2 := by
  simp [incidence, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem laplacian_action (edges : E → V × V) (w : E → ℝ)
    (f : V → ℝ) (v : V) :
    (∑ u, laplacian edges w v u * f u) = scalarDivergence
      (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e => w e * (f (edges e).1 - f (edges e).2)) v := by
  simp only [laplacian, Finset.sum_mul]
  rw [Finset.sum_comm]
  have ht (e : E) : (∑ u, w e * incidence edges e v * incidence edges e u * f u) =
      incidence edges e v * (w e * (f (edges e).1 - f (edges e).2)) := by
    rw [← incidence_action edges e f, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  simp_rw [ht]
  simp [incidence, scalarDivergence, sub_mul, ite_mul, Finset.sum_sub_distrib]

omit [Fintype V] in
theorem laplacian_ratCast (edges : E → V × V) (w : E → ℚ) :
    laplacian edges (fun e => (w e : ℝ)) = (laplacian edges w).map ((↑) : ℚ → ℝ) := by
  ext v u
  have hcast (e : E) (i : V) : ((incidence edges e i : ℚ) : ℝ) =
      (incidence edges e i : ℝ) := by
    unfold incidence
    split_ifs <;> norm_num
  change (∑ e, (w e : ℝ) * incidence edges e v * incidence edges e u) =
    ((∑ e, w e * incidence edges e v * incidence edges e u : ℚ) : ℝ)
  simp only [Rat.cast_sum, Rat.cast_mul, hcast]

omit [Fintype E] [Fintype V] in
theorem incidence_abs_le (edges : E → V × V) (e : E) (v : V) :
    |(incidence edges e v : ℝ)| ≤ 1 := by
  unfold incidence
  split_ifs <;> norm_num

omit [Fintype E] in
theorem incidence_row_sum (edges : E → V × V) (e : E) :
    ∑ v, |(incidence edges e v : ℝ)| ≤ 2 := by
  calc
    _ ≤ ∑ v, ((if (edges e).1 = v then (1 : ℝ) else 0) +
        (if (edges e).2 = v then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro v _
      unfold incidence
      split_ifs <;> norm_num
    _ = 2 := by simp [Finset.sum_add_distrib]; norm_num

theorem laplacian_perturbation (edges : E → V × V) (w wbar : E → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ) :
    Exact.Matrix.HarmonicResponse.rowNorm (laplacian edges w - laplacian edges wbar) ≤
      (2 * Fintype.card E : ℝ) * δ := by
  apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by positivity)
  intro v
  have hid (u : V) : (laplacian edges w - laplacian edges wbar) v u =
      ∑ e, (w e - wbar e) * incidence edges e v * incidence edges e u := by
    simp only [laplacian, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  simp_rw [hid]
  calc
    _ ≤ ∑ u, ∑ e, |(w e - wbar e) * incidence edges e v * incidence edges e u| :=
      Finset.sum_le_sum (fun u _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e, |w e - wbar e| * |incidence edges e v| *
        ∑ u, |(incidence edges e u : ℝ)| := by
      rw [Finset.sum_comm]
      simp_rw [abs_mul, ← Finset.mul_sum]
    _ ≤ ∑ _e : E, δ * 1 * 2 := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul (mul_le_mul (hw e) (incidence_abs_le edges e v)
        (abs_nonneg _) hδ) (incidence_row_sum edges e)
        (Finset.sum_nonneg (fun u _ => abs_nonneg _)) (by positivity)
    _ = (2 * Fintype.card E : ℝ) * δ := by simp; ring

section Blocks

variable {a f : ℕ}

def freeLaplacian {R : Type*} [CommRing R]
    (edges : E → Fin (a + f) × Fin (a + f)) (w : E → R) :
    Matrix (Fin f) (Fin f) R :=
  fun i j => laplacian edges w (Fin.natAdd a i) (Fin.natAdd a j)

def boundaryBlock {R : Type*} [CommRing R]
    (edges : E → Fin (a + f) × Fin (a + f)) (w : E → R) :
    Matrix (Fin f) (Fin a) R :=
  fun i j => laplacian edges w (Fin.natAdd a i) (Fin.castAdd f j)

def fullResponse (T : Matrix (Fin f) (Fin a) ℝ) : Matrix (Fin (a + f)) (Fin a) ℝ :=
  fun v j => Fin.addCases (fun i => if i = j then 1 else 0) (fun i => T i j) v

def realization (T : Matrix (Fin f) (Fin a) ℝ) (θ : Fin a → ℝ)
    (v : Fin (a + f)) : Point :=
  (∑ j, fullResponse T v j * Real.cos (θ j),
   ∑ j, fullResponse T v j * Real.sin (θ j))

theorem realization_anchor (T : Matrix (Fin f) (Fin a) ℝ) (θ : Fin a → ℝ)
    (i : Fin a) : realization T θ (Fin.castAdd f i) =
      (Real.cos (θ i), Real.sin (θ i)) := by
  simp [realization, fullResponse]

theorem freeLaplacian_perturbation
    (edges : E → Fin (a + f) × Fin (a + f)) (w wbar : E → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ) :
    Exact.Matrix.HarmonicResponse.rowNorm
      (freeLaplacian edges w - freeLaplacian edges wbar) ≤
        (2 * Fintype.card E : ℝ) * δ := by
  apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by positivity)
  intro i
  have h := (Exact.Matrix.HarmonicResponse.row_sum_le
    (laplacian edges w - laplacian edges wbar) (Fin.natAdd a i)).trans
      (laplacian_perturbation edges w wbar hδ hw)
  rw [Fin.sum_univ_add] at h
  have hn : 0 ≤ ∑ j : Fin a, |(laplacian edges w - laplacian edges wbar)
      (Fin.natAdd a i) (Fin.castAdd f j)| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  change (∑ j : Fin f, |(laplacian edges w - laplacian edges wbar)
    (Fin.natAdd a i) (Fin.natAdd a j)|) ≤ _
  linarith

theorem boundaryBlock_perturbation
    (edges : E → Fin (a + f) × Fin (a + f)) (w wbar : E → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ) :
    Exact.Matrix.HarmonicResponse.rowNorm
      (boundaryBlock edges w - boundaryBlock edges wbar) ≤
        (2 * Fintype.card E : ℝ) * δ := by
  apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by positivity)
  intro i
  have h := (Exact.Matrix.HarmonicResponse.row_sum_le
    (laplacian edges w - laplacian edges wbar) (Fin.natAdd a i)).trans
      (laplacian_perturbation edges w wbar hδ hw)
  rw [Fin.sum_univ_add] at h
  have hn : 0 ≤ ∑ j : Fin f, |(laplacian edges w - laplacian edges wbar)
      (Fin.natAdd a i) (Fin.natAdd a j)| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  change (∑ j : Fin a, |(laplacian edges w - laplacian edges wbar)
    (Fin.natAdd a i) (Fin.castAdd f j)|) ≤ _
  linarith

theorem response_balance (edges : E → Fin (a + f) × Fin (a + f)) (w : E → ℝ)
    (T : Matrix (Fin f) (Fin a) ℝ)
    (hT : freeLaplacian edges w * T + boundaryBlock edges w = 0)
    (θ : Fin a → ℝ) (i : Fin f) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges w (realization T θ)) (Fin.natAdd a i) = (0, 0) := by
  have hrow (j : Fin a) : ∑ u, laplacian edges w (Fin.natAdd a i) u *
      fullResponse T u j = 0 := by
    have hj := congrFun (congrFun hT i) j
    rw [Fin.sum_univ_add (a := a) (b := f)
      (fun u => laplacian edges w (Fin.natAdd a i) u * fullResponse T u j)]
    simp only [fullResponse, Fin.addCases_left, Fin.addCases_right]
    simpa [Matrix.mul_apply, freeLaplacian, boundaryBlock,
      Matrix.add_apply, Matrix.zero_apply, add_comm] using hj
  have hcoord (g : Fin a → ℝ) :
      scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => w e * ((∑ j, fullResponse T (edges e).1 j * g j) -
          ∑ j, fullResponse T (edges e).2 j * g j)) (Fin.natAdd a i) = 0 := by
    rw [← laplacian_action edges w (fun u => ∑ j, fullResponse T u j * g j)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc]
    simp_rw [← Finset.sum_mul, hrow, zero_mul]
    simp
  exact Prod.ext (hcoord (fun j => Real.cos (θ j))) (hcoord (fun j => Real.sin (θ j)))

theorem response_row_sum (edges : E → Fin (a + f) × Fin (a + f)) (w : E → ℝ)
    (T : Matrix (Fin f) (Fin a) ℝ)
    (hunit : IsUnit (freeLaplacian edges w))
    (hT : freeLaplacian edges w * T + boundaryBlock edges w = 0) :
    ∀ i, ∑ j, T i j = 1 := by
  have hrows (i : Fin f) :
      (∑ j : Fin a, boundaryBlock edges w i j) +
        ∑ k : Fin f, freeLaplacian edges w i k = 0 := by
    have h := laplacian_action edges w (fun _ => 1) (Fin.natAdd a i)
    rw [Fin.sum_univ_add] at h
    simpa [boundaryBlock, freeLaplacian, scalarDivergence] using h
  have hscalar (i : Fin f) :
      (∑ k, freeLaplacian edges w i k * (∑ j, T k j)) =
        ∑ k, freeLaplacian edges w i k := by
    calc
      _ = ∑ j, ∑ k, freeLaplacian edges w i k * T k j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ j, -boundaryBlock edges w i j := by
        apply Finset.sum_congr rfl
        intro j _
        have h := congrFun (congrFun hT i) j
        change (∑ k, freeLaplacian edges w i k * T k j) +
          boundaryBlock edges w i j = 0 at h
        linarith
      _ = -(∑ j, boundaryBlock edges w i j) := by rw [Finset.sum_neg_distrib]
      _ = ∑ k, freeLaplacian edges w i k := by linarith [hrows i]
  have hx : (freeLaplacian edges w).mulVec (fun k => ∑ j, T k j) =
      (freeLaplacian edges w).mulVec (fun _ => 1) := by
    funext i
    simpa [Matrix.mulVec, dotProduct] using hscalar i
  exact fun i => congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr hunit) hx) i

/-- Uniform response error, with the exact graph and weights retained. -/
theorem response_bound (edges : E → Fin (a + f) × Fin (a + f))
    (w wbar : E → ℝ) (Y : Matrix (Fin f) (Fin f) ℝ)
    (Tbar : Matrix (Fin f) (Fin a) ℝ) (δ y resA resT ε : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ e, |w e - wbar e| ≤ δ)
    (hy : Exact.Matrix.HarmonicResponse.rowNorm Y ≤ y)
    (hresA : Exact.Matrix.HarmonicResponse.rowNorm (1 - Y * freeLaplacian edges wbar) ≤ resA)
    (hresT : Exact.Matrix.HarmonicResponse.rowNorm
      (freeLaplacian edges wbar * Tbar + boundaryBlock edges wbar) ≤ resT)
    (hη : resA + y * ((2 * Fintype.card E : ℝ) * δ) < 1)
    (hbudget : y / (1 - (resA + y * ((2 * Fintype.card E : ℝ) * δ))) *
      (resT + ((2 * Fintype.card E : ℝ) * δ) * Exact.Matrix.HarmonicResponse.rowNorm Tbar +
        (2 * Fintype.card E : ℝ) * δ) ≤ ε) :
    IsUnit (freeLaplacian edges w) ∧
      Exact.Matrix.HarmonicResponse.rowNorm
        (Exact.Matrix.HarmonicResponse.response (freeLaplacian edges w) (boundaryBlock edges w) - Tbar)
        ≤ ε := by
  have hA := freeLaplacian_perturbation edges w wbar hδ hw
  have hF := boundaryBlock_perturbation edges w wbar hδ hw
  have hres := Exact.Matrix.HarmonicResponse.perturbed_inverse_residual
    (freeLaplacian edges w) (freeLaplacian edges wbar) Y hresA hy hA
  exact Exact.Matrix.HarmonicResponse.response_error
    (freeLaplacian edges w) (freeLaplacian edges wbar) Y
    (boundaryBlock edges w) (boundaryBlock edges wbar) Tbar
    hres hη hy hA hF hresT hbudget

end Blocks

theorem rowNorm_ratCast_le {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) {b : ℚ} (hb : 0 ≤ b) (h : ∀ i, ∑ j, |A i j| ≤ b) :
    Exact.Matrix.HarmonicResponse.rowNorm (A.map ((↑) : ℚ → ℝ)) ≤ (b : ℝ) := by
  apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by exact_mod_cast hb)
  intro i
  change ∑ j, |(A i j : ℝ)| ≤ (b : ℝ)
  exact_mod_cast h i

end
end DiskCovering.Energy.Harmonic.DirichletResponse
