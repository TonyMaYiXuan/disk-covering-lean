module

public import DiskCovering.N27.Lower.Residual.PhaseSupportGap
meta import DiskCovering.N27.Lower.Residual.PhaseSupportGap

@[expose] public section


/-! The same ray-cap proof at the other owner counts.  These statements
apply for every shell cardinality, with the actual same-label support map. -/
namespace DiskCovering.N27.Lower.Residual.SupportGapExtras
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.PhaseSupportGap

theorem rotation14_check : ∀ base : Fin 14,(rotation base).check=true := by native_decide
theorem rotation15_check : ∀ base : Fin 15,(rotation base).check=true := by native_decide
theorem rotation18_check : ∀ base : Fin 18,(rotation base).check=true := by native_decide
theorem length14_check : lengthCheck 13 4=true := by native_decide
theorem length15_check : lengthCheck 14 5=true := by native_decide
theorem length18_check : lengthCheck 17 8=true := by native_decide

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) {k : ℕ}

theorem b14_hits_every_four (hB : C.owners.card=14) (hk : C.interfaceShell.card=k) :
    HitsEvery 4 (Classification.BoundaryLabels.support C hB hk) :=
  boundary_hits C hB hk (by decide) rotation14_check length14_check

theorem b15_hits_every_five (hB : C.owners.card=15) (hk : C.interfaceShell.card=k) :
    HitsEvery 5 (Classification.BoundaryLabels.support C hB hk) :=
  boundary_hits C hB hk (by decide) rotation15_check length15_check

theorem b18_hits_every_eight (hB : C.owners.card=18) (hk : C.interfaceShell.card=k) :
    HitsEvery 8 (Classification.BoundaryLabels.support C hB hk) :=
  boundary_hits C hB hk (by decide) rotation18_check length18_check

end
end DiskCovering.N27.Lower.Residual.SupportGapExtras
