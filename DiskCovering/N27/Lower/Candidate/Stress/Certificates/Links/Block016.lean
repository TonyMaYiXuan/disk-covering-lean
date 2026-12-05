module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block015
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block012
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block013

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b830 : Interval.Bounds := sb117
theorem range830 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b830 (v830 z) :=
  Interval.add (SC005.sound 4) (range829 z hz) (range212 z hz)

abbrev b831 : Interval.Bounds := sb191
theorem range831 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b831 (v831 z) :=
  Interval.mul (SC012.sound 12) (range742 z hz) (range825 z hz)

abbrev b832 : Interval.Bounds := sb191
theorem range832 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b832 (v832 z) :=
  Interval.add (SC012.sound 13) (range831 z hz) (range828 z hz)

abbrev b833 : Interval.Bounds := sb191
theorem range833 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b833 (v833 z) :=
  Interval.add (SC012.sound 13) (range832 z hz) (range212 z hz)

abbrev b834 : Interval.Bounds := sb192
theorem range834 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b834 (v834 z) :=
  Interval.mul (SC012.sound 14) (range748 z hz) (range826 z hz)

abbrev b835 : Interval.Bounds := sb192
theorem range835 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b835 (v835 z) :=
  Interval.add (SC012.sound 15) (range827 z hz) (range834 z hz)

abbrev b836 : Interval.Bounds := sb192
theorem range836 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b836 (v836 z) :=
  Interval.add (SC012.sound 16) (range835 z hz) (range212 z hz)

abbrev b837 : Interval.Bounds := sb193
theorem range837 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b837 (v837 z) :=
  Interval.mul (SC012.sound 17) (range16 z hz) (range825 z hz)

abbrev b838 : Interval.Bounds := sb193
theorem range838 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b838 (v838 z) :=
  Interval.add (SC012.sound 18) (range837 z hz) (range828 z hz)

abbrev b839 : Interval.Bounds := sb193
theorem range839 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b839 (v839 z) :=
  Interval.add (SC012.sound 18) (range838 z hz) (range212 z hz)

abbrev b840 : Interval.Bounds := sb194
theorem range840 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b840 (v840 z) :=
  Interval.mul (SC012.sound 19) (range757 z hz) (range826 z hz)

abbrev b841 : Interval.Bounds := sb194
theorem range841 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b841 (v841 z) :=
  Interval.add (SC012.sound 20) (range827 z hz) (range840 z hz)

abbrev b842 : Interval.Bounds := sb194
theorem range842 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b842 (v842 z) :=
  Interval.add (SC012.sound 21) (range841 z hz) (range212 z hz)

abbrev b843 : Interval.Bounds := sb168
theorem range843 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b843 (v843 z) :=
  Interval.add (SC010.sound 7) (range829 z hz) (range761 z hz)

abbrev b844 : Interval.Bounds := sb195
theorem range844 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b844 (v844 z) :=
  Interval.mul (SC012.sound 22) (range735 z hz) (range87 z hz)

abbrev b845 : Interval.Bounds := sb196
theorem range845 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b845 (v845 z) :=
  Interval.add (SC013.sound 0) (range803 z hz) (range844 z hz)

abbrev b846 : Interval.Bounds := sb117
theorem range846 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b846 (v846 z) :=
  Interval.mul (SC013.sound 1) (range133 z hz) (range845 z hz)

abbrev b847 : Interval.Bounds := sb117
theorem range847 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b847 (v847 z) :=
  Interval.mul (SC013.sound 2) (range133 z hz) (range806 z hz)

abbrev b848 : Interval.Bounds := sb117
theorem range848 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b848 (v848 z) :=
  Interval.add (SC005.sound 4) (range846 z hz) (range847 z hz)

abbrev b849 : Interval.Bounds := sb117
theorem range849 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b849 (v849 z) :=
  Interval.add (SC005.sound 4) (range848 z hz) (range212 z hz)

abbrev b850 : Interval.Bounds := sb197
theorem range850 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b850 (v850 z) :=
  Interval.mul (SC013.sound 3) (range742 z hz) (range845 z hz)

abbrev b851 : Interval.Bounds := sb197
theorem range851 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b851 (v851 z) :=
  Interval.add (SC013.sound 4) (range850 z hz) (range847 z hz)

abbrev b852 : Interval.Bounds := sb197
theorem range852 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b852 (v852 z) :=
  Interval.add (SC013.sound 4) (range851 z hz) (range212 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
