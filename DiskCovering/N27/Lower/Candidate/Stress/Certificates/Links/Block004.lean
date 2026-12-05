module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block004

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b93 : Interval.Bounds := sb93
theorem range93 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b93 (v93 z) :=
  Interval.mul (SC003.sound 23) (range77 z hz) (range77 z hz)

abbrev b94 : Interval.Bounds := sb94
theorem range94 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b94 (v94 z) :=
  Interval.mul (SC004.sound 0) (range89 z hz) (range82 z hz)

abbrev b95 : Interval.Bounds := sb95
theorem range95 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b95 (v95 z) :=
  Interval.add (SC004.sound 1) (range93 z hz) (range94 z hz)

abbrev b96 : Interval.Bounds := sb96
theorem range96 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b96 (v96 z) :=
  Interval.inv (SC004.sound 2) (range95 z hz)

abbrev b97 : Interval.Bounds := sb97
theorem range97 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b97 (v97 z) :=
  Interval.mul (SC004.sound 3) (range92 z hz) (range96 z hz)

abbrev b98 : Interval.Bounds := sb98
theorem range98 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b98 (v98 z) :=
  Interval.mul (SC004.sound 4) (range97 z hz) (range77 z hz)

abbrev b99 : Interval.Bounds := sb99
theorem range99 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b99 (v99 z) :=
  Interval.neg (SC004.sound 5) (range71 z hz)

abbrev b100 : Interval.Bounds := sb100
theorem range100 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b100 (v100 z) :=
  Interval.add (SC004.sound 6) (range98 z hz) (range99 z hz)

abbrev b101 : Interval.Bounds := sb101
theorem range101 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b101 (v101 z) :=
  Interval.mul (SC004.sound 7) (range97 z hz) (range82 z hz)

abbrev b102 : Interval.Bounds := sb73
theorem range102 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b102 (v102 z) :=
  Interval.neg (SC004.sound 8) (range78 z hz)

abbrev b103 : Interval.Bounds := sb102
theorem range103 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b103 (v103 z) :=
  Interval.add (SC004.sound 9) (range101 z hz) (range102 z hz)

abbrev b112 : Interval.Bounds := sb103
theorem range112 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b112 (v112 z) :=
  Interval.mul (SC004.sound 10) (range16 z hz) (range4 z hz)

abbrev b120 : Interval.Bounds := sb104
theorem range120 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b120 (v120 z) :=
  Interval.add (SC004.sound 11) (range61 z hz) (range85 z hz)

abbrev b121 : Interval.Bounds := sb105
theorem range121 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b121 (v121 z) :=
  Interval.mul (SC004.sound 12) (range4 z hz) (range59 z hz)

abbrev b122 : Interval.Bounds := sb106
theorem range122 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b122 (v122 z) :=
  Interval.neg (SC004.sound 13) (range121 z hz)

abbrev b123 : Interval.Bounds := sb107
theorem range123 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b123 (v123 z) :=
  Interval.add (SC004.sound 14) (range120 z hz) (range122 z hz)

abbrev b124 : Interval.Bounds := sb108
theorem range124 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b124 (v124 z) :=
  Interval.add (SC004.sound 15) (range62 z hz) (range86 z hz)

abbrev b125 : Interval.Bounds := sb109
theorem range125 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b125 (v125 z) :=
  Interval.mul (SC004.sound 16) (range4 z hz) (range58 z hz)

abbrev b126 : Interval.Bounds := sb110
theorem range126 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b126 (v126 z) :=
  Interval.neg (SC004.sound 17) (range125 z hz)

abbrev b127 : Interval.Bounds := sb111
theorem range127 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b127 (v127 z) :=
  Interval.add (SC004.sound 18) (range124 z hz) (range126 z hz)

abbrev b128 : Interval.Bounds := sb112
theorem range128 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b128 (v128 z) :=
  Interval.add (SC004.sound 19) (range83 z hz) (range4 z hz)

abbrev b129 : Interval.Bounds := sb113
theorem range129 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b129 (v129 z) :=
  Interval.neg (SC004.sound 20) (range4 z hz)

abbrev b130 : Interval.Bounds := sb114
theorem range130 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b130 (v130 z) :=
  Interval.add (SC004.sound 21) (range87 z hz) (range129 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
