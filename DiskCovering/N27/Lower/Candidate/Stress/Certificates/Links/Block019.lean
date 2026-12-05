module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block018
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block014
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block015

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b900 : Interval.Bounds := sb218
theorem range900 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b900 (v900 z) :=
  Interval.add (SC014.sound 19) (range898 z hz) (range899 z hz)

abbrev b901 : Interval.Bounds := sb219
theorem range901 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b901 (v901 z) :=
  Interval.mul (SC014.sound 20) (range860 z hz) (range84 z hz)

abbrev b902 : Interval.Bounds := sb219
theorem range902 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b902 (v902 z) :=
  Interval.add (SC014.sound 21) (range133 z hz) (range901 z hz)

abbrev b903 : Interval.Bounds := sb117
theorem range903 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b903 (v903 z) :=
  Interval.mul (SC014.sound 22) (range133 z hz) (range900 z hz)

abbrev b904 : Interval.Bounds := sb117
theorem range904 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b904 (v904 z) :=
  Interval.mul (SC015.sound 0) (range133 z hz) (range902 z hz)

abbrev b905 : Interval.Bounds := sb117
theorem range905 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b905 (v905 z) :=
  Interval.add (SC005.sound 4) (range903 z hz) (range904 z hz)

abbrev b906 : Interval.Bounds := sb117
theorem range906 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b906 (v906 z) :=
  Interval.add (SC005.sound 4) (range905 z hz) (range212 z hz)

abbrev b907 : Interval.Bounds := sb218
theorem range907 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b907 (v907 z) :=
  Interval.mul (SC015.sound 1) (range10 z hz) (range900 z hz)

abbrev b908 : Interval.Bounds := sb220
theorem range908 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b908 (v908 z) :=
  Interval.mul (SC015.sound 2) (range874 z hz) (range902 z hz)

abbrev b909 : Interval.Bounds := sb221
theorem range909 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b909 (v909 z) :=
  Interval.add (SC015.sound 3) (range907 z hz) (range908 z hz)

abbrev b910 : Interval.Bounds := sb221
theorem range910 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b910 (v910 z) :=
  Interval.add (SC015.sound 4) (range909 z hz) (range212 z hz)

abbrev b911 : Interval.Bounds := sb222
theorem range911 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b911 (v911 z) :=
  Interval.mul (SC015.sound 5) (range16 z hz) (range900 z hz)

abbrev b912 : Interval.Bounds := sb222
theorem range912 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b912 (v912 z) :=
  Interval.add (SC015.sound 6) (range911 z hz) (range904 z hz)

abbrev b913 : Interval.Bounds := sb222
theorem range913 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b913 (v913 z) :=
  Interval.add (SC015.sound 6) (range912 z hz) (range212 z hz)

abbrev b914 : Interval.Bounds := sb168
theorem range914 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b914 (v914 z) :=
  Interval.add (SC010.sound 7) (range905 z hz) (range761 z hz)

abbrev b915 : Interval.Bounds := sb223
theorem range915 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b915 (v915 z) :=
  Interval.add (SC015.sound 7) (range898 z hz) (range844 z hz)

abbrev b916 : Interval.Bounds := sb117
theorem range916 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b916 (v916 z) :=
  Interval.mul (SC015.sound 8) (range133 z hz) (range915 z hz)

abbrev b917 : Interval.Bounds := sb117
theorem range917 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b917 (v917 z) :=
  Interval.mul (SC015.sound 9) (range133 z hz) (range133 z hz)

abbrev b918 : Interval.Bounds := sb117
theorem range918 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b918 (v918 z) :=
  Interval.add (SC005.sound 4) (range916 z hz) (range917 z hz)

abbrev b919 : Interval.Bounds := sb117
theorem range919 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b919 (v919 z) :=
  Interval.add (SC005.sound 4) (range918 z hz) (range212 z hz)

abbrev b920 : Interval.Bounds := sb224
theorem range920 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b920 (v920 z) :=
  Interval.mul (SC015.sound 10) (range742 z hz) (range915 z hz)

abbrev b921 : Interval.Bounds := sb224
theorem range921 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b921 (v921 z) :=
  Interval.add (SC015.sound 11) (range920 z hz) (range917 z hz)

abbrev b922 : Interval.Bounds := sb224
theorem range922 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b922 (v922 z) :=
  Interval.add (SC015.sound 11) (range921 z hz) (range212 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
