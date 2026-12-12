module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! Concavity on the actual nonnegative arccos branch, including its
continuous endpoint at 1. The endpoint follows by continuity. -/

namespace DiskCovering.Energy.Analytic.ArccosConcavity

noncomputable section

theorem arccos_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.arccos := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    Real.continuous_arccos.continuousOn
  · intro x hx
    have hx' : 0 < x ∧ x < 1 := by
      simpa only [interior_Icc, Set.mem_Ioo] using hx
    exact (Real.hasDerivAt_arccos (by linarith) (by linarith)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : 0 < x ∧ x < 1 := by
      simpa only [interior_Icc, Set.mem_Ioo] using hx
    have hy' : 0 < y ∧ y < 1 := by
      simpa only [interior_Icc, Set.mem_Ioo] using hy
    have hrad : 0 < Real.sqrt (1 - y ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hy'.1, hy'.2])
    have hsq : x ^ 2 ≤ y ^ 2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hxy)
        (show 0 ≤ y + x by linarith [hx'.1, hy'.1])
      nlinarith
    have hroot : Real.sqrt (1 - y ^ 2) ≤ Real.sqrt (1 - x ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    simp only [Real.deriv_arccos]
    exact neg_le_neg (one_div_le_one_div_of_le hrad hroot)

/-- An actual convex argument taking values in [0,1] may be composed with
the decreasing, concave arccos branch.  No extension beyond that physical
range is used. -/
theorem comp_convex {S : Set ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ S g)
    (hrange : ∀ x ∈ S, g x ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ S (fun x => Real.arccos (g x)) := by
  refine ⟨hg.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hconv := hg.2 hx hy ha hb hab
  have hconc := arccos_concaveOn.2 (hrange x hx) (hrange y hy) ha hb hab
  exact hconc.trans (Real.arccos_le_arccos hconv)


end
end DiskCovering.Energy.Analytic.ArccosConcavity
