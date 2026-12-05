module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block011
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b737 : Interval.Bounds := sb158
theorem range737 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b737 (v737 z) :=
  Interval.add (SC009.sound 10) (range734 z hz) (range736 z hz)

abbrev b738 : Interval.Bounds := sb111
theorem range738 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b738 (v738 z) :=
  Interval.mul (SC009.sound 11) (range10 z hz) (range127 z hz)

abbrev b739 : Interval.Bounds := sb111
theorem range739 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b739 (v739 z) :=
  Interval.add (SC009.sound 12) (range133 z hz) (range738 z hz)

abbrev b740 : Interval.Bounds := sb159
theorem range740 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b740 (v740 z) :=
  Interval.mul (SC009.sound 13) (range735 z hz) (range62 z hz)

abbrev b741 : Interval.Bounds := sb160
theorem range741 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b741 (v741 z) :=
  Interval.add (SC009.sound 14) (range739 z hz) (range740 z hz)

abbrev b742 : Interval.Bounds := sb161
theorem range742 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b742 (v742 z) :=
  Interval.subset (SC009.sound 15) (Interval.constant (-2 : ℚ))

abbrev b743 : Interval.Bounds := sb162
theorem range743 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b743 (v743 z) :=
  Interval.mul (SC009.sound 16) (range742 z hz) (range737 z hz)

abbrev b744 : Interval.Bounds := sb117
theorem range744 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b744 (v744 z) :=
  Interval.mul (SC009.sound 17) (range133 z hz) (range741 z hz)

abbrev b745 : Interval.Bounds := sb162
theorem range745 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b745 (v745 z) :=
  Interval.add (SC009.sound 18) (range743 z hz) (range744 z hz)

abbrev b746 : Interval.Bounds := sb162
theorem range746 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b746 (v746 z) :=
  Interval.add (SC009.sound 18) (range745 z hz) (range212 z hz)

abbrev b747 : Interval.Bounds := sb117
theorem range747 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b747 (v747 z) :=
  Interval.mul (SC009.sound 19) (range133 z hz) (range737 z hz)

abbrev b748 : Interval.Bounds := sb163
theorem range748 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b748 (v748 z) :=
  Interval.subset (SC009.sound 20) (Interval.constant (-6 : ℚ))

abbrev b749 : Interval.Bounds := sb164
theorem range749 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b749 (v749 z) :=
  Interval.mul (SC009.sound 21) (range748 z hz) (range741 z hz)

abbrev b750 : Interval.Bounds := sb164
theorem range750 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b750 (v750 z) :=
  Interval.add (SC009.sound 22) (range747 z hz) (range749 z hz)

abbrev b751 : Interval.Bounds := sb164
theorem range751 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b751 (v751 z) :=
  Interval.add (SC009.sound 23) (range750 z hz) (range212 z hz)

abbrev b752 : Interval.Bounds := sb117
theorem range752 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b752 (v752 z) :=
  Interval.add (SC005.sound 4) (range747 z hz) (range744 z hz)

abbrev b753 : Interval.Bounds := sb117
theorem range753 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b753 (v753 z) :=
  Interval.add (SC005.sound 4) (range752 z hz) (range212 z hz)

abbrev b754 : Interval.Bounds := sb165
theorem range754 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b754 (v754 z) :=
  Interval.mul (SC010.sound 0) (range16 z hz) (range737 z hz)

abbrev b755 : Interval.Bounds := sb165
theorem range755 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b755 (v755 z) :=
  Interval.add (SC010.sound 1) (range754 z hz) (range744 z hz)

abbrev b756 : Interval.Bounds := sb165
theorem range756 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b756 (v756 z) :=
  Interval.add (SC010.sound 1) (range755 z hz) (range212 z hz)

abbrev b757 : Interval.Bounds := sb166
theorem range757 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b757 (v757 z) :=
  Interval.subset (SC010.sound 2) (Interval.constant (6 : ℚ))

abbrev b758 : Interval.Bounds := sb167
theorem range758 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b758 (v758 z) :=
  Interval.mul (SC010.sound 3) (range757 z hz) (range741 z hz)

abbrev b759 : Interval.Bounds := sb167
theorem range759 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b759 (v759 z) :=
  Interval.add (SC010.sound 4) (range747 z hz) (range758 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
