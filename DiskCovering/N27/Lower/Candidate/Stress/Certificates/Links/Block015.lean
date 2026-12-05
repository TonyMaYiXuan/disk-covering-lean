module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block014
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block011
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block012

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b807 : Interval.Bounds := sb184
theorem range807 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b807 (v807 z) :=
  Interval.add (SC011.sound 19) (range806 z hz) (range740 z hz)

abbrev b808 : Interval.Bounds := sb185
theorem range808 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b808 (v808 z) :=
  Interval.mul (SC011.sound 20) (range742 z hz) (range804 z hz)

abbrev b809 : Interval.Bounds := sb117
theorem range809 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b809 (v809 z) :=
  Interval.mul (SC011.sound 21) (range133 z hz) (range807 z hz)

abbrev b810 : Interval.Bounds := sb185
theorem range810 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b810 (v810 z) :=
  Interval.add (SC011.sound 22) (range808 z hz) (range809 z hz)

abbrev b811 : Interval.Bounds := sb185
theorem range811 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b811 (v811 z) :=
  Interval.add (SC011.sound 22) (range810 z hz) (range212 z hz)

abbrev b812 : Interval.Bounds := sb117
theorem range812 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b812 (v812 z) :=
  Interval.mul (SC011.sound 23) (range133 z hz) (range804 z hz)

abbrev b813 : Interval.Bounds := sb186
theorem range813 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b813 (v813 z) :=
  Interval.mul (SC012.sound 0) (range748 z hz) (range807 z hz)

abbrev b814 : Interval.Bounds := sb186
theorem range814 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b814 (v814 z) :=
  Interval.add (SC012.sound 1) (range812 z hz) (range813 z hz)

abbrev b815 : Interval.Bounds := sb186
theorem range815 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b815 (v815 z) :=
  Interval.add (SC012.sound 2) (range814 z hz) (range212 z hz)

abbrev b816 : Interval.Bounds := sb117
theorem range816 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b816 (v816 z) :=
  Interval.add (SC005.sound 4) (range812 z hz) (range809 z hz)

abbrev b817 : Interval.Bounds := sb117
theorem range817 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b817 (v817 z) :=
  Interval.add (SC005.sound 4) (range816 z hz) (range212 z hz)

abbrev b818 : Interval.Bounds := sb187
theorem range818 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b818 (v818 z) :=
  Interval.mul (SC012.sound 3) (range16 z hz) (range804 z hz)

abbrev b819 : Interval.Bounds := sb187
theorem range819 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b819 (v819 z) :=
  Interval.add (SC012.sound 4) (range818 z hz) (range809 z hz)

abbrev b820 : Interval.Bounds := sb187
theorem range820 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b820 (v820 z) :=
  Interval.add (SC012.sound 4) (range819 z hz) (range212 z hz)

abbrev b821 : Interval.Bounds := sb188
theorem range821 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b821 (v821 z) :=
  Interval.mul (SC012.sound 5) (range757 z hz) (range807 z hz)

abbrev b822 : Interval.Bounds := sb188
theorem range822 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b822 (v822 z) :=
  Interval.add (SC012.sound 6) (range812 z hz) (range821 z hz)

abbrev b823 : Interval.Bounds := sb188
theorem range823 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b823 (v823 z) :=
  Interval.add (SC012.sound 7) (range822 z hz) (range212 z hz)

abbrev b824 : Interval.Bounds := sb168
theorem range824 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b824 (v824 z) :=
  Interval.add (SC010.sound 7) (range816 z hz) (range761 z hz)

abbrev b825 : Interval.Bounds := sb189
theorem range825 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b825 (v825 z) :=
  Interval.add (SC012.sound 8) (range803 z hz) (range763 z hz)

abbrev b826 : Interval.Bounds := sb190
theorem range826 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b826 (v826 z) :=
  Interval.add (SC012.sound 9) (range806 z hz) (range765 z hz)

abbrev b827 : Interval.Bounds := sb117
theorem range827 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b827 (v827 z) :=
  Interval.mul (SC012.sound 10) (range133 z hz) (range825 z hz)

abbrev b828 : Interval.Bounds := sb117
theorem range828 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b828 (v828 z) :=
  Interval.mul (SC012.sound 11) (range133 z hz) (range826 z hz)

abbrev b829 : Interval.Bounds := sb117
theorem range829 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b829 (v829 z) :=
  Interval.add (SC005.sound 4) (range827 z hz) (range828 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
