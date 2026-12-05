module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block013
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b783 : Interval.Bounds := sb168
theorem range783 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b783 (v783 z) :=
  Interval.add (SC010.sound 7) (range769 z hz) (range761 z hz)

abbrev b784 : Interval.Bounds := sb177
theorem range784 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b784 (v784 z) :=
  Interval.mul (SC011.sound 1) (range735 z hz) (range77 z hz)

abbrev b785 : Interval.Bounds := sb178
theorem range785 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b785 (v785 z) :=
  Interval.add (SC011.sound 2) (range734 z hz) (range784 z hz)

abbrev b786 : Interval.Bounds := sb82
theorem range786 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b786 (v786 z) :=
  Interval.mul (SC011.sound 3) (range10 z hz) (range82 z hz)

abbrev b787 : Interval.Bounds := sb179
theorem range787 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b787 (v787 z) :=
  Interval.add (SC011.sound 4) (range739 z hz) (range786 z hz)

abbrev b788 : Interval.Bounds := sb117
theorem range788 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b788 (v788 z) :=
  Interval.mul (SC011.sound 5) (range133 z hz) (range785 z hz)

abbrev b789 : Interval.Bounds := sb117
theorem range789 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b789 (v789 z) :=
  Interval.mul (SC011.sound 6) (range133 z hz) (range787 z hz)

abbrev b790 : Interval.Bounds := sb117
theorem range790 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b790 (v790 z) :=
  Interval.add (SC005.sound 4) (range788 z hz) (range789 z hz)

abbrev b791 : Interval.Bounds := sb117
theorem range791 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b791 (v791 z) :=
  Interval.add (SC005.sound 4) (range790 z hz) (range212 z hz)

abbrev b792 : Interval.Bounds := sb180
theorem range792 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b792 (v792 z) :=
  Interval.mul (SC011.sound 7) (range742 z hz) (range785 z hz)

abbrev b793 : Interval.Bounds := sb180
theorem range793 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b793 (v793 z) :=
  Interval.add (SC011.sound 8) (range792 z hz) (range789 z hz)

abbrev b794 : Interval.Bounds := sb180
theorem range794 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b794 (v794 z) :=
  Interval.add (SC011.sound 8) (range793 z hz) (range212 z hz)

abbrev b795 : Interval.Bounds := sb181
theorem range795 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b795 (v795 z) :=
  Interval.mul (SC011.sound 9) (range757 z hz) (range787 z hz)

abbrev b796 : Interval.Bounds := sb181
theorem range796 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b796 (v796 z) :=
  Interval.add (SC011.sound 10) (range788 z hz) (range795 z hz)

abbrev b797 : Interval.Bounds := sb181
theorem range797 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b797 (v797 z) :=
  Interval.add (SC011.sound 11) (range796 z hz) (range212 z hz)

abbrev b798 : Interval.Bounds := sb182
theorem range798 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b798 (v798 z) :=
  Interval.mul (SC011.sound 12) (range16 z hz) (range785 z hz)

abbrev b799 : Interval.Bounds := sb182
theorem range799 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b799 (v799 z) :=
  Interval.add (SC011.sound 13) (range798 z hz) (range789 z hz)

abbrev b800 : Interval.Bounds := sb182
theorem range800 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b800 (v800 z) :=
  Interval.add (SC011.sound 13) (range799 z hz) (range212 z hz)

abbrev b801 : Interval.Bounds := sb168
theorem range801 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b801 (v801 z) :=
  Interval.add (SC010.sound 7) (range790 z hz) (range761 z hz)

abbrev b802 : Interval.Bounds := sb105
theorem range802 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b802 (v802 z) :=
  Interval.mul (SC011.sound 14) (range10 z hz) (range121 z hz)

abbrev b803 : Interval.Bounds := sb105
theorem range803 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b803 (v803 z) :=
  Interval.add (SC011.sound 15) (range133 z hz) (range802 z hz)

abbrev b804 : Interval.Bounds := sb183
theorem range804 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b804 (v804 z) :=
  Interval.add (SC011.sound 16) (range803 z hz) (range736 z hz)

abbrev b805 : Interval.Bounds := sb109
theorem range805 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b805 (v805 z) :=
  Interval.mul (SC011.sound 17) (range10 z hz) (range125 z hz)

abbrev b806 : Interval.Bounds := sb109
theorem range806 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b806 (v806 z) :=
  Interval.add (SC011.sound 18) (range133 z hz) (range805 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
