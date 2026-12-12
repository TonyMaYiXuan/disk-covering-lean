module

public import DiskCovering.N29.Lower.B16.K11.PhasePatch
meta import DiskCovering.N29.Lower.B16.K11.PhasePatch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct

theorem first_matrix : (anchored 108).isSome = true ∧ schurCheck 108 = true :=
  ⟨first_schur.2.1, all_matrices 108 first_schur.2.1⟩

theorem least_cash_matrix : (anchored 9146).isSome = true ∧ schurCheck 9146 = true := by
  have live : (anchored 9146).isSome = true := by native_decide
  exact ⟨live, all_matrices 9146 live⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
