module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker

import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim10.Part00
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim10.Part01
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim10.Part02
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim10.Part03

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim10

theorem checked : checkBatch 11 [10] 0 13 = true :=
  checkBatch_partition 11 [10] 0 13 6 4 (by decide +kernel) (by
    intro key hk
    interval_cases key
    · exact Part0.checked
    · exact Part1.checked
    · exact Part2.checked
    · exact Part3.checked)

end DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim10
