module

public import DiskCovering.N25.Lower.Candidate.SixthSound
public import DiskCovering.N25.Lower.Candidate.SymmetryActual

@[expose] public section

/-! Instantiate the sixth-order soundness theorem with the actual D8
certificate. The parameterized analytic proof in `SixthSound` can be checked
without evaluating the 3,504 representative matrices. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth

open scoped BigOperators
noncomputable section

/-- Whole-domain curvature of the actual Fourier function, from the
complete D8 family reduction and the replacement bounded scalar witness. -/
theorem actual_second_curvature (θ : Angle) (hθ : CapSimplex θ)
    (h : Angle) (hzero : h 0 = 0) :
    (gamma : ℝ)*(∑ i : Fin 15, h i.succ^2) ≤ fourierSecond actualFourier θ h :=
  second_curvature_of_matrixLower Dihedral.symmetricActual actualFourier
    Dihedral.actual_phase_check Dihedral.actual_trig_check
    Dihedral.actual_tables_check Dihedral.actual_rounded_check
    Dihedral.actual_budget_check Dihedral.actual_matrix_lower θ hθ h hzero

theorem actual_second_nonneg (θ : Angle) (hθ : CapSimplex θ)
    (h : Angle) (hzero : h 0 = 0) : 0 ≤ fourierSecond actualFourier θ h := by
  have hc := actual_second_curvature θ hθ h hzero
  have hleft : 0 ≤ (gamma : ℝ)*(∑ i : Fin 15, h i.succ^2) := by
    apply mul_nonneg
    · norm_num [gamma]
    · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact hleft.trans hc

end
end DiskCovering.N25.Lower.Candidate.Sixth
