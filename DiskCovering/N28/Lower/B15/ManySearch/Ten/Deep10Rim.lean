module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker

import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Rim.Part00
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Rim.Part01
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Rim.Part02
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Rim.Part03

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Rim

theorem checked : checkBatch 10 [10] 0 10 = true :=
  checkBatch_partition 10 [10] 0 10 6 4 (by decide +kernel) (by
    intro key hk
    interval_cases key
    · exact Part0.checked
    · exact Part1.checked
    · exact Part2.checked
    · exact Part3.checked)

end DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Rim
