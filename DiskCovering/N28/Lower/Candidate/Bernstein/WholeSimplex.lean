module

public import DiskCovering.N28.Lower.Candidate.Bernstein.Catalog

@[expose] public section

/-! The pair (i,i) occurs once, each mixed (i,j) twice with weight xᵢxⱼ.
This is precisely the degree-two Bernstein basis on the 16-coordinate simplex.
The quadratic minorant is stored in integer units of 10^(-30). -/
namespace DiskCovering.N28.Lower.Candidate.Bernstein
open scoped BigOperators
open DiskCovering.Energy.Graph.RationalGramRemainder

noncomputable def wholeValue (x : Fin 16 → ℝ) (v : Fin 15 → ℝ) : ℝ :=
  ∑ i, ∑ j, x i*x j * scalarQuad (coefficient actualModes (min i j,max i j)) v / 10^30

theorem whole_margin (x : Fin 16 → ℝ) (v : Fin 15 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    (∑ t, v t^2)/100000 ≤ wholeValue x v := by
  have pair (i j : Fin 16) :
      x i*x j*((∑ t, v t^2)/100000) ≤
      x i*x j*scalarQuad (coefficient actualModes (min i j,max i j)) v / 10^30 := by
    have h := all_coefficients (min i j) (max i j)
      ((min_le_left i j).trans (le_max_left i j)) v
    have hm := mul_le_mul_of_nonneg_left h (mul_nonneg (hx i) (hx j))
    linarith only [hm]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair i j))
  have left : (∑ i, ∑ j, x i*x j*((∑ t, v t^2)/100000)) =
      (∑ t, v t^2)/100000 := by
    simp_rw [mul_assoc]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul]
  rw [left] at hh
  exact hh

/-- The two analytic error bounds are kept separate: the one-sided
mode minorant on the simplex, then the root-versus-dyadic Hessian error. -/
theorem true_hessian_lower (x : Fin 16 → ℝ) (v : Fin 15 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (proposal exact : ℝ)
    (hmode : wholeValue x v ≤ proposal)
    (herror : proposal - exact ≤ (∑ t, v t^2)/10^15) :
    (∑ t, v t^2)/200000 ≤ exact := by
  have h := whole_margin x v hx hs
  have hn : 0 ≤ ∑ t, v t^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

end DiskCovering.N28.Lower.Candidate.Bernstein
