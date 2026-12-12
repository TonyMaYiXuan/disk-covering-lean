module

public import DiskCovering.N23.Lower.Residual.R1.CappedScalarSource

@[expose] public section

/-! Original .06 endpoint threshold and a conservative .09 joint phase floor. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallData
open Energy.SupportCapacity.TangentCertificate DiskCovering.Exact.Interval

def point : Certificate := {
  kind := .F
  anchor := (3 / 50)
  value := (1453428089 / 10000000000)
  intercept := (193449 / 1000000)
  price := 0
  sinAnchor := ⟨(18738131458572463 / 100000000000000000), (1171133216160779 / 6250000000000000)⟩
  cosAnchor := ⟨(24557181268217217 / 25000000000000000), (98228725072868869 / 100000000000000000)⟩
  sinValue := ⟨(22045302981599049 / 50000000000000000), (44090605963198099 / 100000000000000000)⟩
  root := ⟨(8271205108793311 / 50000000000000000), (258475159649791 / 1562500000000000)⟩
  radialProfileRoot := ⟨(101785089676255973 / 50000000000000000), (203570179352511961 / 100000000000000000)⟩
}

def normalSin : Bounds := ⟨(2144518003958051 / 5000000000000000), (42890360079161021 / 100000000000000000)⟩
def wideSin : Bounds := ⟨(855906267671133 / 1000000000000000), (85590626767113301 / 100000000000000000)⟩

end DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallData
