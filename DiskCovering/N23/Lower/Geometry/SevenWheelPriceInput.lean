module

public import DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate
public import DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput
meta import DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate
meta import DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput

@[expose] public section

/-! Three fixed ordinary point certificates at eta=1/8.
The full angular tangent error is paid before the physical-arc tangent.
The D endpoint supplement is the unchanged original 1/32 certificate. -/
namespace DiskCovering.N23.Lower.Geometry.SevenWheelPriceInput
open Root (U)
open Energy.SupportCapacity

def normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := (1 / 8)
  anchor := (1 / 32)
  phase := (277806912821 / 1000000000000)
  value := (78796214169 / 500000000000)
  price := 0
  intercept := 1
  sinAnchor := ⟨(490085701647803 / 5000000000000000), (9801714032956061 / 100000000000000000)⟩
  cosAnchor := ⟨(12439809083402461 / 12500000000000000), (99518472667219689 / 100000000000000000)⟩
  sinPhase := ⟨(76610327454129847 / 100000000000000000), (9576290931766231 / 12500000000000000)⟩
  cosPhase := ⟨(64271749061084361 / 100000000000000000), (32135874530542181 / 50000000000000000)⟩
  sinValue := ⟨(23755595787659823 / 50000000000000000), (47511191575319647 / 100000000000000000)⟩
  cosValue := ⟨(87992537610261447 / 100000000000000000), (10999067201282681 / 12500000000000000)⟩
  root := ⟨(4598675063023303 / 20000000000000000), (5748343828779129 / 25000000000000000)⟩
  profileRoot := ⟨(180279523926719233 / 100000000000000000), (45069880981679811 / 25000000000000000)⟩
  priceRoot := ⟨(876070370034711 / 800000000000000), (27377199063584719 / 25000000000000000)⟩
  chordRoot := ⟨(95696870997195529 / 50000000000000000), (47848435498597767 / 25000000000000000)⟩

def ordinary : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := (1 / 8)
  anchor := (2 / 31)
  phase := (71831005489 / 250000000000)
  value := (68616418283 / 500000000000)
  price := 1
  intercept := (831 / 5000)
  sinAnchor := ⟨(20129852008866007 / 100000000000000000), (2516231501108251 / 12500000000000000)⟩
  cosAnchor := ⟨(97952994125249449 / 100000000000000000), (1959059882504989 / 2000000000000000)⟩
  sinPhase := ⟨(78497454397083707 / 100000000000000000), (19624363599270927 / 25000000000000000)⟩
  cosPhase := ⟨(7744100227328063 / 12500000000000000), (12390560363724901 / 20000000000000000)⟩
  sinValue := ⟨(41789736863195357 / 100000000000000000), (20894868431597679 / 50000000000000000)⟩
  cosValue := ⟨(22712356071234787 / 25000000000000000), (90849424284939149 / 100000000000000000)⟩
  root := ⟨(3704372116725809 / 25000000000000000), (14817488466903239 / 100000000000000000)⟩
  profileRoot := ⟨(42002093640624127 / 20000000000000000), (105005234101560327 / 50000000000000000)⟩
  priceRoot := ⟨(108677821107642667 / 100000000000000000), (27169455276910667 / 25000000000000000)⟩
  chordRoot := ⟨(218957864458145707 / 100000000000000000), (8758314578325829 / 4000000000000000)⟩

def zero : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := (1 / 8)
  anchor := 0
  phase := (137403790127 / 500000000000)
  value := (163129090463 / 1000000000000)
  price := 0
  intercept := (13 / 100)
  sinAnchor := ⟨0, 0⟩
  cosAnchor := ⟨1, 1⟩
  sinPhase := ⟨(15200264648919747 / 20000000000000000), (4750082702787421 / 6250000000000000)⟩
  cosPhase := ⟨(12998151968753121 / 20000000000000000), (32495379921882803 / 50000000000000000)⟩
  sinValue := ⟨(1225861600211991 / 2500000000000000), (49034464008479641 / 100000000000000000)⟩
  cosValue := ⟨(680881733685213 / 781250000000000), (17430572382341453 / 20000000000000000)⟩
  root := ⟨(249953777 / 1000000000), (24995377700000001 / 100000000000000000)⟩
  profileRoot := ⟨(86645244621749351 / 50000000000000000), (173290489243498707 / 100000000000000000)⟩
  priceRoot := ⟨(27421236750723113 / 25000000000000000), (109684947002892453 / 100000000000000000)⟩
  chordRoot := ⟨(92538360326030679 / 50000000000000000), (185076720652061363 / 100000000000000000)⟩

def certificate : DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.Certificate :=
  ⟨normal,DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput.small,ordinary,zero⟩

theorem checked : DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.check certificate=true := by native_decide

theorem rejects_wrong_phase_price : DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.check
    { certificate with normal:={ normal with eta:=23/100 } }=false := by native_decide

theorem rejects_wrong_arc_price : DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.check
    { certificate with ordinary:={ ordinary with price:=0 } }=false := by native_decide

noncomputable section

theorem ordinary_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(1/8 : ℝ)*u+a≤831/5000 := by
  simpa only [DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.etaQ,DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.ordinaryUpper,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
      DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.ordinary_bound checked ha hu

theorem zero_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(1/8 : ℝ)*u≤13/100 := by
  simpa only [DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.etaQ,DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.zeroUpper,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
      DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.zero_bound checked ha hu

theorem endpoint_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(1/8 : ℝ)*u+a/2+
      Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi)≤4801/25000 := by
  simpa only [DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.etaQ,DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.endpointUpper,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
      DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate.endpoint_bound checked ha hu

end
end DiskCovering.N23.Lower.Geometry.SevenWheelPriceInput
