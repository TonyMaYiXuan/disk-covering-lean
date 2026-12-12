module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker

import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part01.Lower
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part01.Upper

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part01

theorem checked : checkSlice 10 [9] 0 13 6 4 1 = true :=
  checkSlice_refine 10 [9] 0 13 6 4 1 (by decide +kernel)
    LowerPart.checked Upper.checked

end DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9.Part01
