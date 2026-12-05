module

public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical

@[expose] public section

/-! Two inexpensive projections of a checked physical certificate. -/
namespace DiskCovering.N27.Classification.B15SourceRealization
open Residual

theorem checked_data_fields {B : ℕ} (entry : GeneralOrdinaryPhysical.Entry B) {target : ℚ}
    (h : entry.check target = true) :
    entry.certificate.data.check = true ∧ entry.certificate.data.geometry.B = B := by
  simp only [GeneralOrdinaryPhysical.Entry.check, GeneralOrdinaryPhysical.Certificate.check,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.2.1⟩

end DiskCovering.N27.Classification.B15SourceRealization
