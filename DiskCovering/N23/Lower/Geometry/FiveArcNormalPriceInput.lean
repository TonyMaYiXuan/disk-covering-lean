module

public import DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate
meta import DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate

@[expose] public section

/-! One prescribed E tangent: eta=0 and a=(27/100-1/6)/2=31/600.
Generated offline. Every phase proposal pays its full tangent error. -/
namespace DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceInput
open Root (U)
open Energy.SupportCapacity

def normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := 0
  anchor := (31 / 600)
  phase := (348705706019 / 1000000000000)
  value := (75647146991 / 500000000000)
  price := 0
  intercept := 1
  sinAnchor := ⟨(16160382110336113 / 100000000000000000), (8080191055168057 / 50000000000000000)⟩
  cosAnchor := ⟨(12335696455085091 / 12500000000000000), (98685571640680729 / 100000000000000000)⟩
  sinPhase := ⟨(88915317258695287 / 100000000000000000), (11114414657336911 / 12500000000000000)⟩
  cosPhase := ⟨(9152193959451611 / 20000000000000000), (5720121224657257 / 12500000000000000)⟩
  sinValue := ⟨(45760969797537391 / 100000000000000000), (2860060612346087 / 6250000000000000)⟩
  cosValue := ⟨(3556612690342061 / 4000000000000000), (44457658629275763 / 50000000000000000)⟩
  root := ⟨(19068585590273489 / 100000000000000000), (19068585590273491 / 100000000000000000)⟩
  profileRoot := ⟨(194303830650136191 / 100000000000000000), (38860766130027241 / 20000000000000000)⟩
  priceRoot := ⟨1, 1⟩
  chordRoot := ⟨(49904937732967847 / 25000000000000000), (199619750931871403 / 100000000000000000)⟩

def certificate : DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.Certificate := ⟨normal⟩

theorem checked : DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.check certificate=true := by native_decide

theorem rejects_wrong_phase_price : DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.check
    { certificate with normal:={ normal with eta:=1/8 } }=false := by native_decide

theorem rejects_wrong_anchor : DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.check
    { certificate with normal:={ normal with anchor:=1/16 } }=false := by native_decide

noncomputable section

theorem point_bound : pricedEnvelope .E U 0 (31/600)≤1513/10000 := by
  simpa only [DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.anchorQ,
    DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.pointUpperQ,Rat.cast_div,Rat.cast_ofNat] using
    DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.point_bound checked

theorem slope_bounds :
    0≤-envelopeFirst .E U 0 (31/600) ∧
      -envelopeFirst .E U 0 (31/600)≤1873/1000 := by
  simpa only [DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.slopeK,
    DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.anchorQ,DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.priceQ,
    Rat.cast_div,Rat.cast_ofNat] using DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.slope_bounds checked

theorem joint_bound {w z γ u v : ℝ}
    (hw : w∈physicalDomain U) (hz : z∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) (hv : v∈Set.Icc (0 : ℝ) (1/2))
    (hγ0 : 0≤γ) (hγ : γ≤1/6) (hsum : w+z+γ≤27/100) :
    E U w u+E U z v+(1873/1000 : ℝ)*(w+z+γ)≤
      2*(1513/10000 : ℝ)+(1873/1000 : ℝ)*(27/100) :=
  DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceCertificate.sound checked hw hz hu hv hγ0 hγ hsum

end
end DiskCovering.N23.Lower.Geometry.FiveArcNormalPriceInput
