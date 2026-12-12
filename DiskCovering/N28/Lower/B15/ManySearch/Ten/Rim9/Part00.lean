module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker

import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part00.Lower
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part00.Upper

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part00

theorem checked : checkSlice 10 [9] 0 13 6 4 0 = true :=
  checkSlice_refine 10 [9] 0 13 6 4 0 (by decide +kernel)
    LowerPart.checked Upper.checked

end DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part00
