module

public import DiskCovering.N17.Lower.Classification.Kernel6FastCertificate
meta import DiskCovering.N17.Lower.Classification.Kernel6FastCertificate

@[expose] public section

/-! The finite six-site classification, evaluated separately from its
soundness and its continuous-geometric consumers. -/

namespace DiskCovering.N17.Lower.Classification.Kernel6Certificate

theorem fastChecked : fastCheck = true := by native_decide

theorem checked : check = true := fast_sound fastChecked

theorem sound (state : State) (h : Admissible state) : IsTemplate state :=
  sound_of_check checked state h

end DiskCovering.N17.Lower.Classification.Kernel6Certificate
