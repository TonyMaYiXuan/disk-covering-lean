module

public import DiskCovering.N24.Lower.Candidate.Response

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Energy.Graph (scalarDivergence)
open scoped BigOperators
noncomputable section

/-- The local weighted residual sums only the original edges. -/
def flux (f : Vertex → ℝ) (i : Vertex) : ℝ :=
  ∑ e : Rod, criticalWeight e *
    ((if (edges e).1=i then f i-f (edges e).2 else 0) +
     (if (edges e).2=i then f i-f (edges e).1 else 0))

theorem flux_linear (f g : Vertex → ℝ) (a b : ℝ) (v : Vertex) :
    flux (fun i => a*f i+b*g i) v = a*flux f v+b*flux g v := by
  simp only [flux,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem flux_laplacian (f : Vertex → ℝ) (v : Vertex) :
    flux f v = ∑ u, Energy.Harmonic.DirichletResponse.laplacian edges criticalWeight v u*f u := by
  rw [Energy.Harmonic.DirichletResponse.laplacian_action]
  simp only [flux,scalarDivergence,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with h₁ h₂ <;> simp_all
  ring

theorem flux_nonnegative_at_max (f : Vertex → ℝ) (v : Vertex) (hm : ∀ j, f j ≤ f v) :
    0 ≤ flux f v := by
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg (weight_positive e).le
  apply add_nonneg <;> split_ifs <;> first | exact sub_nonneg.mpr (hm _) | rfl

/-- Strict residual on every free vertex forces the maximum to occur at a
boundary anchor. No matrix inversion enters the error certificate. -/
theorem strict_comparison (f : Vertex → ℝ) (ha : ∀ a : Anchor, f (Fin.castAdd 43 a) ≤ 0)
    (hf : ∀ i : Fin 43, flux f (Fin.natAdd 15 i) < 0) (v : Vertex) : f v ≤ 0 := by
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset Vertex) f Finset.univ_nonempty
  have hmax : ∀ k, f k ≤ f j := fun k => hm k (Finset.mem_univ _)
  refine (hmax v).trans ?_
  have aux : ∀ k : Vertex, (∀ l, f l ≤ f k) → f k ≤ 0 := by
    intro k
    refine Fin.addCases (fun a _ => ha a) (fun i h => ?_) k
    exact False.elim ((not_lt_of_ge (flux_nonnegative_at_max f _ h)) (hf i))
  exact aux j hmax

def responseColumn (a : Anchor) (v : Vertex) : ℝ := Energy.Harmonic.DirichletResponse.fullResponse exactResponse v a

theorem exact_flux (a : Anchor) (i : Fin 43) : flux (responseColumn a) (Fin.natAdd 15 i) = 0 := by
  rw [flux_laplacian,Fin.sum_univ_add]
  have eq := congrFun (congrFun response_equation i) a
  dsimp [Matrix.mul_apply] at eq
  simpa [responseColumn,Energy.Harmonic.DirichletResponse.fullResponse,Energy.Harmonic.DirichletResponse.freeLaplacian,
    Energy.Harmonic.DirichletResponse.boundaryBlock,Matrix.mul_apply,mul_ite,add_comm] using eq

/-- A rational barrier, a high-precision proposed response and small source
residuals yield certified entry errors for the exact harmonic lift. -/
theorem response_error (a : Anchor) (proposed barrier : Vertex → ℝ) (ε : ℝ)
    (he : 0 < ε) (ha : ∀ i : Anchor, proposed (Fin.castAdd 43 i) = responseColumn a (Fin.castAdd 43 i))
    (ba : ∀ i : Anchor, barrier (Fin.castAdd 43 i) = 0)
    (bh : ∀ i : Fin 43, 1 ≤ flux barrier (Fin.natAdd 15 i))
    (res : ∀ i : Fin 43, |flux proposed (Fin.natAdd 15 i)| < ε) (v : Vertex) :
    |responseColumn a v-proposed v| ≤ ε*barrier v := by
  let err := fun v => responseColumn a v-proposed v
  have err_flux (v : Vertex) : flux err v = flux (responseColumn a) v-flux proposed v := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg,err] using flux_linear (responseColumn a) proposed 1 (-1) v
  have single (s : ℝ) (hs : s=1 ∨ s=(-1)) : s*err v + (-ε)*barrier v ≤ 0 := by
    refine strict_comparison (fun j => s*err j + (-ε)*barrier j) ?_ ?_ v
    · intro i; simp [err,ha,ba]
    · intro i
      rw [flux_linear,err_flux,exact_flux]
      obtain ⟨lo,hi⟩ := abs_lt.mp (res i)
      have hb := mul_le_mul_of_nonneg_left (bh i) he.le
      rcases hs with rfl|rfl <;> linarith
  exact abs_le.mpr ⟨by linarith [single (-1) (Or.inr rfl)],by linarith [single 1 (Or.inl rfl)]⟩

end
end DiskCovering.N24.Lower.Candidate
