module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker

import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim3.Part00
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim3.Part01
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim3.Part02
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim3.Part03

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim3

theorem checked : checkBatch 10 [3] 0 13 = true :=
  checkBatch_partition 10 [3] 0 13 6 4 (by decide +kernel) (by
    intro key hk
    interval_cases key
    · exact Part0.checked
    · exact Part1.checked
    · exact Part2.checked
    · exact Part3.checked)

end DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim3
