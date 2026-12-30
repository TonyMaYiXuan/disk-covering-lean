module

public import DiskCovering.N25.Lower.Candidate.SymmetryInput
meta import DiskCovering.N25.Lower.Candidate.SymmetryInput

@[expose] public section

/-! Actual acceptance of the D8-compatible scalar, identity, coverage, and
3,504 representative matrix gates. Input assembly and conditional fact
extraction are checked separately in `SymmetryInput`. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth.Dihedral

theorem actual_gate : actualGate = true := by native_decide

theorem actual_facts :
    ((((checkPhase symmetricActual actualFourier = true ∧
      checkTrig symmetricActual = true) ∧ checkTables symmetricActual = true) ∧
      checkRounded symmetricActual actualFourier = true) ∧
      checkBudget symmetricActual actualFourier = true) ∧
    ((checkSymmetry symmetricActual actualFourier actualTransport = true ∧
      checkCover actualTransport = true) ∧
      checkRepresentatives symmetricActual actualFourier actualTransport = true) := by
  exact actual_facts_of_gate actual_gate

theorem actual_phase_check : checkPhase symmetricActual actualFourier = true :=
  actual_facts.1.1.1.1.1

theorem actual_trig_check : checkTrig symmetricActual = true :=
  actual_facts.1.1.1.1.2

theorem actual_tables_check : checkTables symmetricActual = true :=
  actual_facts.1.1.1.2

theorem actual_rounded_check : checkRounded symmetricActual actualFourier = true :=
  actual_facts.1.1.2

theorem actual_budget_check : checkBudget symmetricActual actualFourier = true :=
  actual_facts.1.2

/-- Obtains the lower bound across all 54,264 sixth-order matrix indices from
the 3,504 D8-representative matrices and gauge transport verified by
`actual_gate`. -/
theorem actual_matrix_lower : MatrixLower symmetricActual actualFourier :=
  matrix_lower_of_gate actual_gate

end DiskCovering.N25.Lower.Candidate.Sixth.Dihedral
