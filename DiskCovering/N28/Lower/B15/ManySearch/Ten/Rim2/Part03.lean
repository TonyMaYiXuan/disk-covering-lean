module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker

import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part03.Lower
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part03.Upper

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part03

theorem checked : checkSlice 10 [2] 0 13 6 4 3 = true :=
  checkSlice_refine 10 [2] 0 13 6 4 3 (by decide +kernel)
    LowerPart.checked Upper.checked

end DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part03
