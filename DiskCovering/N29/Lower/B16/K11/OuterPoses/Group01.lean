module

public import DiskCovering.N29.Lower.B16.K11.ShiftFaces
meta import DiskCovering.N29.Lower.B16.K11.ShiftFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.OuterPoses.Classification.SixteenRingCore.Eleven.Annular
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular (Stamp g)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem posesGroup01 :
    ∀ j : Fin 1152, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.tariff DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven.input (3235 + j.val) = -1 →
      ∀ b a, Stamp (g ⟨3235 + j.val, by omega⟩) b a := by native_decide

end DiskCovering.N29.Lower.B16.K11.OuterPoses.Classification.SixteenRingCore.Eleven.Annular
