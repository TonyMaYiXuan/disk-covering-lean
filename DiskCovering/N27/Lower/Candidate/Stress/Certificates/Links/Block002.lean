module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block002

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b46 : Interval.Bounds := sb46
theorem range46 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b46 (v46 z) :=
  Interval.inv (SC001.sound 23) (range45 z hz)

abbrev b47 : Interval.Bounds := sb47
theorem range47 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b47 (v47 z) :=
  Interval.mul (SC002.sound 0) (range44 z hz) (range46 z hz)

abbrev b48 : Interval.Bounds := sb48
theorem range48 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b48 (v48 z) :=
  Interval.mul (SC002.sound 1) (range16 z hz) (range3 z hz)

abbrev b49 : Interval.Bounds := sb49
theorem range49 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b49 (v49 z) :=
  Interval.mul (SC002.sound 2) (range48 z hz) (range46 z hz)

abbrev b50 : Interval.Bounds := sb50
theorem range50 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b50 (v50 z) :=
  Interval.mul (SC002.sound 3) (range12 z hz) (range2 z hz)

abbrev b51 : Interval.Bounds := sb51
theorem range51 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b51 (v51 z) :=
  Interval.mul (SC002.sound 4) (range50 z hz) (range2 z hz)

abbrev b52 : Interval.Bounds := sb52
theorem range52 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b52 (v52 z) :=
  Interval.neg (SC002.sound 5) (range51 z hz)

abbrev b53 : Interval.Bounds := sb53
theorem range53 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b53 (v53 z) :=
  Interval.add (SC002.sound 6) (range10 z hz) (range52 z hz)

abbrev b54 : Interval.Bounds := sb54
theorem range54 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b54 (v54 z) :=
  Interval.add (SC002.sound 7) (range10 z hz) (range51 z hz)

abbrev b55 : Interval.Bounds := sb55
theorem range55 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b55 (v55 z) :=
  Interval.inv (SC002.sound 8) (range54 z hz)

abbrev b56 : Interval.Bounds := sb56
theorem range56 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b56 (v56 z) :=
  Interval.mul (SC002.sound 9) (range53 z hz) (range55 z hz)

abbrev b57 : Interval.Bounds := sb57
theorem range57 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b57 (v57 z) :=
  Interval.mul (SC002.sound 10) (range16 z hz) (range2 z hz)

abbrev b58 : Interval.Bounds := sb58
theorem range58 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b58 (v58 z) :=
  Interval.mul (SC002.sound 11) (range57 z hz) (range55 z hz)

abbrev b59 : Interval.Bounds := sb59
theorem range59 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b59 (v59 z) :=
  Interval.add (SC002.sound 12) (range21 z hz) (range56 z hz)

abbrev b60 : Interval.Bounds := sb60
theorem range60 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b60 (v60 z) :=
  Interval.mul (SC002.sound 13) (range4 z hz) (range47 z hz)

abbrev b61 : Interval.Bounds := sb61
theorem range61 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b61 (v61 z) :=
  Interval.add (SC002.sound 14) (range10 z hz) (range60 z hz)

abbrev b62 : Interval.Bounds := sb62
theorem range62 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b62 (v62 z) :=
  Interval.mul (SC002.sound 15) (range4 z hz) (range49 z hz)

abbrev b63 : Interval.Bounds := sb63
theorem range63 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b63 (v63 z) :=
  Interval.mul (SC002.sound 16) (range61 z hz) (range61 z hz)

abbrev b64 : Interval.Bounds := sb64
theorem range64 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b64 (v64 z) :=
  Interval.mul (SC002.sound 17) (range12 z hz) (range62 z hz)

abbrev b65 : Interval.Bounds := sb65
theorem range65 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b65 (v65 z) :=
  Interval.mul (SC002.sound 18) (range64 z hz) (range62 z hz)

abbrev b66 : Interval.Bounds := sb66
theorem range66 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b66 (v66 z) :=
  Interval.add (SC002.sound 19) (range63 z hz) (range65 z hz)

abbrev b67 : Interval.Bounds := sb67
theorem range67 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b67 (v67 z) :=
  Interval.mul (SC002.sound 20) (range16 z hz) (range61 z hz)

abbrev b68 : Interval.Bounds := sb68
theorem range68 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b68 (v68 z) :=
  Interval.mul (SC002.sound 21) (range67 z hz) (range61 z hz)

abbrev b69 : Interval.Bounds := sb69
theorem range69 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b69 (v69 z) :=
  Interval.inv (SC002.sound 22) (range66 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
