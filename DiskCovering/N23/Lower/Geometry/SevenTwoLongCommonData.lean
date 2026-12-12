module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Data

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData
open Energy.SupportCapacity Exact.Interval

def normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := (9 / 50)
  anchor := (9571234847 / 125000000000)
  phase := (131472320373 / 500000000000)
  value := (58619255529 / 500000000000)
  price := (199 / 100)
  intercept := (111141351893 / 500000000000)
  sinAnchor := ⟨(23823815557518319 / 100000000000000000), (297797694468979 / 1250000000000000)⟩
  cosAnchor := ⟨(97120676543573089 / 100000000000000000), (9712067654357309 / 10000000000000000)⟩
  sinPhase := ⟨(7352699959492789 / 10000000000000000), (73526999594927891 / 100000000000000000)⟩
  cosPhase := ⟨(67777432310227523 / 100000000000000000), (16944358077556881 / 25000000000000000)⟩
  sinValue := ⟨(288035639659453 / 800000000000000), (18002227478715813 / 50000000000000000)⟩
  cosValue := ⟨(93293511152803533 / 100000000000000000), (46646755576401767 / 50000000000000000)⟩
  root := ⟨(7562718998283973 / 100000000000000000), (7562718998283977 / 100000000000000000)⟩
  profileRoot := ⟨(59538798479601397 / 25000000000000000), (238155193918405611 / 100000000000000000)⟩
  priceRoot := ⟨(108454322905792217 / 100000000000000000), (5422716145289611 / 5000000000000000)⟩
  chordRoot := ⟨(61902986963918411 / 25000000000000000), (123805973927836833 / 50000000000000000)⟩

def port : DiskCovering.N23.Lower.Geometry.PortSecantCertificate.Certificate := DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Data.value

def limitN : ℚ := (34100032119 / 50000000000)
def limitM : ℚ := (169849226189 / 250000000000)
def limitT : ℚ := (27076334953 / 40000000000)

def limit : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.Kind → ℚ
  | .N => limitN
  | .M => limitM
  | .T => limitT

end DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData
