module

public import DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate
public import DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput
meta import DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate
meta import DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput

@[expose] public section

/-! Only original NN anchors 1/16 and 1/32 at eta=1/8.
Generated offline. Full phase tangent error is paid without extra curvature assumptions. -/
namespace DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceInput
open Root (U)
open Energy.SupportCapacity

def ordinary : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate where
  eta := (1 / 8)
  anchor := (1 / 16)
  phase := (13446738803 / 62500000000)
  value := (198576596079 / 1000000000000)
  bound := (36197410217 / 250000000000)
  sinAnchor := ⟨(9754516100806413 / 50000000000000000), (19509032201612827 / 100000000000000000)⟩
  cosAnchor := ⟨(24519632010080761 / 25000000000000000), (19615705608064609 / 20000000000000000)⟩
  sinPhase := ⟨(62560501523493209 / 100000000000000000), (6256050152349321 / 10000000000000000)⟩
  cosPhase := ⟨(39006998247522853 / 50000000000000000), (78013996495045707 / 100000000000000000)⟩
  sinValue := ⟨(58416166147388849 / 100000000000000000), (1168323322947777 / 2000000000000000)⟩
  cosValue := ⟨(16232746573073407 / 20000000000000000), (20290933216341759 / 25000000000000000)⟩
  root := ⟨(15625830183452367 / 100000000000000000), (1562583018345237 / 10000000000000000)⟩
  profileRoot := ⟨(32790860153141567 / 25000000000000000), (131163440612566279 / 100000000000000000)⟩
  priceRoot := ⟨(118003218135850483 / 100000000000000000), (23600643627170097 / 20000000000000000)⟩

def endpoint : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate where
  eta := (1 / 8)
  anchor := (1 / 32)
  phase := (12818158859 / 62500000000)
  value := (218882334569 / 1000000000000)
  bound := (83804849567 / 500000000000)
  sinAnchor := ⟨(490085701647803 / 5000000000000000), (9801714032956061 / 100000000000000000)⟩
  cosAnchor := ⟨(12439809083402461 / 12500000000000000), (99518472667219689 / 100000000000000000)⟩
  sinPhase := ⟨(30032383377895633 / 50000000000000000), (60064766755791267 / 100000000000000000)⟩
  cosPhase := ⟨(9993922993008983 / 12500000000000000), (15990276788814373 / 20000000000000000)⟩
  sinValue := ⟨(12694292034164303 / 20000000000000000), (15867865042705379 / 25000000000000000)⟩
  cosValue := ⟨(7727466430715709 / 10000000000000000), (77274664307157091 / 100000000000000000)⟩
  root := ⟨(4598675063023303 / 20000000000000000), (5748343828779129 / 25000000000000000)⟩
  profileRoot := ⟨(115900933802067909 / 100000000000000000), (28975233450516979 / 25000000000000000)⟩
  priceRoot := ⟨(14874703697935487 / 12500000000000000), (59498814791741949 / 50000000000000000)⟩

def zero : DiskCovering.N23.Lower.Geometry.NNZeroArcData.Certificate where
  radius := (3 / 2)
  price := (1 / 4)
  phase := (12616686637 / 62500000000)
  value := (4496864179 / 20000000000)
  bound := (7 / 40)
  sinPhase := ⟨(7406503127664667 / 12500000000000000), (59252025021317337 / 100000000000000000)⟩
  cosPhase := ⟨(16111111111122267 / 20000000000000000), (10069444444451417 / 12500000000000000)⟩
  sinValue := ⟨(32453670682288617 / 50000000000000000), (12981468272915447 / 20000000000000000)⟩
  cosValue := ⟨(15214515486182583 / 20000000000000000), (19018144357728229 / 25000000000000000)⟩

def certificate : DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.Certificate :=
  ⟨ordinary,endpoint,DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput.small,zero⟩

theorem checked : DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.check certificate=true := by native_decide

theorem rejects_single_phase_price : DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.check
    { certificate with zero:={ zero with price:=1/8 } }=false := by native_decide

theorem rejects_wrong_endpoint_anchor : DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.check
    { certificate with endpoint:={ endpoint with anchor:=1/16 } }=false := by native_decide

noncomputable section

theorem ordinary_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*(1/8 : ℝ)*u+a≤43/200 := by
  simpa only [DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.etaQ,
    DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.ordinaryUpper,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
      DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.ordinary_bound checked ha hu

theorem zero_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*(1/8 : ℝ)*u≤7/40 := by
  simpa only [DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.etaQ,
    DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.zeroUpper,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
      DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.zero_bound checked ha hu

theorem endpoint_bound {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*(1/8 : ℝ)*u+a/2+
      Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi)≤2363/10000 := by
  simpa only [DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.etaQ,
    DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.endpointUpper,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
      DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate.endpoint_bound checked ha hu

end
end DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceInput
