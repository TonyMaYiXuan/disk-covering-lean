module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block019
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block015
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block016

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b923 : Interval.Bounds := sb225
theorem range923 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b923 (v923 z) :=
  Interval.mul (SC015.sound 12) (range16 z hz) (range915 z hz)

abbrev b924 : Interval.Bounds := sb225
theorem range924 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b924 (v924 z) :=
  Interval.add (SC015.sound 13) (range923 z hz) (range917 z hz)

abbrev b925 : Interval.Bounds := sb225
theorem range925 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b925 (v925 z) :=
  Interval.add (SC015.sound 13) (range924 z hz) (range212 z hz)

abbrev b926 : Interval.Bounds := sb168
theorem range926 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b926 (v926 z) :=
  Interval.add (SC010.sound 7) (range918 z hz) (range761 z hz)

abbrev b927 : Interval.Bounds := sb226
theorem range927 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b927 (v927 z) :=
  Interval.mul (SC015.sound 14) (range863 z hz) (range132 z hz)

abbrev b928 : Interval.Bounds := sb226
theorem range928 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b928 (v928 z) :=
  Interval.add (SC015.sound 15) (range133 z hz) (range927 z hz)

abbrev b929 : Interval.Bounds := sb227
theorem range929 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b929 (v929 z) :=
  Interval.add (SC015.sound 16) (range928 z hz) (range899 z hz)

abbrev b930 : Interval.Bounds := sb228
theorem range930 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b930 (v930 z) :=
  Interval.mul (SC015.sound 17) (range860 z hz) (range132 z hz)

abbrev b931 : Interval.Bounds := sb228
theorem range931 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b931 (v931 z) :=
  Interval.add (SC015.sound 18) (range133 z hz) (range930 z hz)

abbrev b932 : Interval.Bounds := sb229
theorem range932 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b932 (v932 z) :=
  Interval.add (SC015.sound 19) (range931 z hz) (range901 z hz)

abbrev b933 : Interval.Bounds := sb117
theorem range933 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b933 (v933 z) :=
  Interval.mul (SC015.sound 20) (range133 z hz) (range929 z hz)

abbrev b934 : Interval.Bounds := sb117
theorem range934 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b934 (v934 z) :=
  Interval.mul (SC015.sound 21) (range133 z hz) (range932 z hz)

abbrev b935 : Interval.Bounds := sb117
theorem range935 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b935 (v935 z) :=
  Interval.add (SC005.sound 4) (range933 z hz) (range934 z hz)

abbrev b936 : Interval.Bounds := sb117
theorem range936 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b936 (v936 z) :=
  Interval.add (SC005.sound 4) (range935 z hz) (range212 z hz)

abbrev b937 : Interval.Bounds := sb227
theorem range937 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b937 (v937 z) :=
  Interval.mul (SC015.sound 22) (range10 z hz) (range929 z hz)

abbrev b938 : Interval.Bounds := sb230
theorem range938 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b938 (v938 z) :=
  Interval.mul (SC015.sound 23) (range874 z hz) (range932 z hz)

abbrev b939 : Interval.Bounds := sb231
theorem range939 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b939 (v939 z) :=
  Interval.add (SC016.sound 0) (range937 z hz) (range938 z hz)

abbrev b940 : Interval.Bounds := sb231
theorem range940 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b940 (v940 z) :=
  Interval.add (SC016.sound 1) (range939 z hz) (range212 z hz)

abbrev b941 : Interval.Bounds := sb168
theorem range941 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b941 (v941 z) :=
  Interval.add (SC010.sound 7) (range935 z hz) (range761 z hz)

abbrev b942 : Interval.Bounds := sb232
theorem range942 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b942 (v942 z) :=
  Interval.add (SC016.sound 2) (range928 z hz) (range763 z hz)

abbrev b943 : Interval.Bounds := sb233
theorem range943 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b943 (v943 z) :=
  Interval.add (SC016.sound 3) (range931 z hz) (range765 z hz)

abbrev b944 : Interval.Bounds := sb117
theorem range944 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b944 (v944 z) :=
  Interval.mul (SC016.sound 4) (range133 z hz) (range942 z hz)

abbrev b945 : Interval.Bounds := sb117
theorem range945 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b945 (v945 z) :=
  Interval.mul (SC016.sound 5) (range133 z hz) (range943 z hz)

abbrev b946 : Interval.Bounds := sb117
theorem range946 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b946 (v946 z) :=
  Interval.add (SC005.sound 4) (range944 z hz) (range945 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
