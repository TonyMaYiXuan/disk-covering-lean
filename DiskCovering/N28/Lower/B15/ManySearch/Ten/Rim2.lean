module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker

import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part00
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part01
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part02
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2.Part03

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2

theorem checked : checkBatch 10 [2] 0 13 = true :=
  checkBatch_partition 10 [2] 0 13 6 4 (by decide +kernel) (by
    intro key hk
    interval_cases key
    · exact Part00.checked
    · exact Part01.checked
    · exact Part02.checked
    · exact Part03.checked)

end DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2
