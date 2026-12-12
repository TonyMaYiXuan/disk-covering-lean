module

public import DiskCovering.N27.Lower.B14.RingArea.Bundle01
meta import DiskCovering.N27.Lower.B14.RingArea.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14

theorem prefix_12_0 : ∀ b c : Fin 3, prefixCheck 12 0 b c = true := by native_decide
theorem prefix_12_1 : ∀ b c : Fin 3, prefixCheck 12 1 b c = true := by native_decide
theorem prefix_12_2 : ∀ b c : Fin 3, prefixCheck 12 2 b c = true := by native_decide

theorem prefixes_12 (a b c : Fin 3) : prefixCheck 12 a b c = true := by
  fin_cases a
  · exact prefix_12_0 b c
  · exact prefix_12_1 b c
  · exact prefix_12_2 b c

end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
