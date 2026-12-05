module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block012
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b760 : Interval.Bounds := sb167
theorem range760 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b760 (v760 z) :=
  Interval.add (SC010.sound 5) (range759 z hz) (range212 z hz)

abbrev b761 : Interval.Bounds := sb168
theorem range761 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b761 (v761 z) :=
  Interval.neg (SC010.sound 6) (range112 z hz)

abbrev b762 : Interval.Bounds := sb168
theorem range762 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b762 (v762 z) :=
  Interval.add (SC010.sound 7) (range752 z hz) (range761 z hz)

abbrev b763 : Interval.Bounds := sb169
theorem range763 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b763 (v763 z) :=
  Interval.mul (SC010.sound 8) (range735 z hz) (range85 z hz)

abbrev b764 : Interval.Bounds := sb170
theorem range764 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b764 (v764 z) :=
  Interval.add (SC010.sound 9) (range734 z hz) (range763 z hz)

abbrev b765 : Interval.Bounds := sb171
theorem range765 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b765 (v765 z) :=
  Interval.mul (SC010.sound 10) (range735 z hz) (range86 z hz)

abbrev b766 : Interval.Bounds := sb172
theorem range766 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b766 (v766 z) :=
  Interval.add (SC010.sound 11) (range739 z hz) (range765 z hz)

abbrev b767 : Interval.Bounds := sb117
theorem range767 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b767 (v767 z) :=
  Interval.mul (SC010.sound 12) (range133 z hz) (range764 z hz)

abbrev b768 : Interval.Bounds := sb117
theorem range768 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b768 (v768 z) :=
  Interval.mul (SC010.sound 13) (range133 z hz) (range766 z hz)

abbrev b769 : Interval.Bounds := sb117
theorem range769 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b769 (v769 z) :=
  Interval.add (SC005.sound 4) (range767 z hz) (range768 z hz)

abbrev b770 : Interval.Bounds := sb117
theorem range770 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b770 (v770 z) :=
  Interval.add (SC005.sound 4) (range769 z hz) (range212 z hz)

abbrev b771 : Interval.Bounds := sb173
theorem range771 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b771 (v771 z) :=
  Interval.mul (SC010.sound 14) (range742 z hz) (range764 z hz)

abbrev b772 : Interval.Bounds := sb173
theorem range772 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b772 (v772 z) :=
  Interval.add (SC010.sound 15) (range771 z hz) (range768 z hz)

abbrev b773 : Interval.Bounds := sb173
theorem range773 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b773 (v773 z) :=
  Interval.add (SC010.sound 15) (range772 z hz) (range212 z hz)

abbrev b774 : Interval.Bounds := sb174
theorem range774 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b774 (v774 z) :=
  Interval.mul (SC010.sound 16) (range748 z hz) (range766 z hz)

abbrev b775 : Interval.Bounds := sb174
theorem range775 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b775 (v775 z) :=
  Interval.add (SC010.sound 17) (range767 z hz) (range774 z hz)

abbrev b776 : Interval.Bounds := sb174
theorem range776 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b776 (v776 z) :=
  Interval.add (SC010.sound 18) (range775 z hz) (range212 z hz)

abbrev b777 : Interval.Bounds := sb175
theorem range777 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b777 (v777 z) :=
  Interval.mul (SC010.sound 19) (range16 z hz) (range764 z hz)

abbrev b778 : Interval.Bounds := sb175
theorem range778 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b778 (v778 z) :=
  Interval.add (SC010.sound 20) (range777 z hz) (range768 z hz)

abbrev b779 : Interval.Bounds := sb175
theorem range779 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b779 (v779 z) :=
  Interval.add (SC010.sound 20) (range778 z hz) (range212 z hz)

abbrev b780 : Interval.Bounds := sb176
theorem range780 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b780 (v780 z) :=
  Interval.mul (SC010.sound 21) (range757 z hz) (range766 z hz)

abbrev b781 : Interval.Bounds := sb176
theorem range781 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b781 (v781 z) :=
  Interval.add (SC010.sound 22) (range767 z hz) (range780 z hz)

abbrev b782 : Interval.Bounds := sb176
theorem range782 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b782 (v782 z) :=
  Interval.add (SC011.sound 0) (range781 z hz) (range212 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
