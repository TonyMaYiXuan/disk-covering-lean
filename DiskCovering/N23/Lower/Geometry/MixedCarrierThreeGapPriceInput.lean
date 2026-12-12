module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate
public import DiskCovering.N23.Lower.Classification.CapacityBounds
meta import DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate

@[expose] public section

/-! Three prescribed point records for H,E,H,E,E,E. All numerical
inputs are rational. The complete global proof uses two mixed tangent
planes and two normal tangents; no angular grid is used. -/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceInput
open Root (U gapCap)

open DiskCovering.Energy.SupportCapacity
open scoped BigOperators

def leftPoint : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.RadialPoint where
  anchor := (1 / 20)
  sinAnchor := ⟨(7821723252011543 / 50000000000000000), (15643446504023087 / 100000000000000000)⟩
  cosAnchor := ⟨(24692208514878443 / 25000000000000000), (98768834059513773 / 100000000000000000)⟩
  root := ⟨(9747454640076879 / 50000000000000000), (121843183000961 / 625000000000000)⟩

def isolatedPoint : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.RadialPoint where
  anchor := (17 / 250)
  sinAnchor := ⟨(2650088874025683 / 12500000000000000), (4240142198441093 / 20000000000000000)⟩
  cosAnchor := ⟨(19545362471363869 / 20000000000000000), (48863406178409673 / 50000000000000000)⟩
  root := ⟨(13240043798667573 / 100000000000000000), (529601751946703 / 4000000000000000)⟩

def isolated : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate where
  left := leftPoint
  right := isolatedPoint
  heValue := (176539326351 / 1000000000000)
  normalValue := (1 / 4)
  cosHEValue := ⟨(69586202855683 / 156250000000000), (44535169827637121 / 100000000000000000)⟩
  sinNormalValue := ⟨(2209708691207961 / 3125000000000000), (70710678118654753 / 100000000000000000)⟩
  gramRoot := ⟨(675866137345525813 / 50000000000000000), (675866137345525921 / 50000000000000000)⟩
  normalRoot := ⟨(215982765915686661 / 100000000000000000), (8639310636627467 / 4000000000000000)⟩
  leftSlope := ⟨(397553323493 / 1000000000000), (198776661747 / 500000000000)⟩
  rightSlope := ⟨(387449124111 / 1000000000000), (24215570257 / 62500000000)⟩
  normalSlope := ⟨(1052874197239 / 1000000000000), (26321854931 / 25000000000)⟩

def sidePoint : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.RadialPoint where
  anchor := (129 / 2000)
  sinAnchor := ⟨(20124888621627033 / 100000000000000000), (10062444310813517 / 50000000000000000)⟩
  cosAnchor := ⟨(97954013996196739 / 100000000000000000), (4897700699809837 / 5000000000000000)⟩
  root := ⟨(1853028620313091 / 12500000000000000), (14824228962504731 / 100000000000000000)⟩

def side : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate where
  left := leftPoint
  right := sidePoint
  heValue := (35553480389 / 200000000000)
  normalValue := (35367946049 / 250000000000)
  cosHEValue := ⟨(21921487059471857 / 50000000000000000), (8768594823788743 / 20000000000000000)⟩
  sinNormalValue := ⟨(8599168322685079 / 20000000000000000), (10748960403356349 / 25000000000000000)⟩
  gramRoot := ⟨(1325929931446512071 / 100000000000000000), (4143531035770351 / 312500000000000)⟩
  normalRoot := ⟨(6562034969443509 / 3125000000000000), (104992559511096153 / 50000000000000000)⟩
  leftSlope := ⟨(41302032783 / 100000000000), (413020327831 / 1000000000000)⟩
  rightSlope := ⟨(318487291713 / 1000000000000), (159243645857 / 500000000000)⟩
  normalSlope := ⟨(184895463841 / 200000000000), (462238659603 / 500000000000)⟩

def middlePoint : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.RadialPoint where
  anchor := (3 / 50)
  sinAnchor := ⟨(18738131458572463 / 100000000000000000), (1171133216160779 / 6250000000000000)⟩
  cosAnchor := ⟨(24557181268217217 / 25000000000000000), (98228725072868869 / 100000000000000000)⟩
  root := ⟨(8271205108793311 / 50000000000000000), (258475159649791 / 1562500000000000)⟩

def middle : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate where
  left := leftPoint
  right := middlePoint
  heValue := (1 / 4)
  normalValue := (36335702197 / 250000000000)
  cosHEValue := ⟨(-1 / 100000000000000000), (1 / 100000000000000000)⟩
  sinNormalValue := ⟨(8818121186323387 / 20000000000000000), (5511325741452117 / 12500000000000000)⟩
  gramRoot := ⟨(10141109432234257 / 781250000000000), (81128875457874069 / 6250000000000000)⟩
  normalRoot := ⟨(101785089676255973 / 50000000000000000), (203570179352511961 / 100000000000000000)⟩
  leftSlope := ⟨(215043685797 / 500000000000), (86017474319 / 200000000000)⟩
  rightSlope := ⟨(51369070621 / 200000000000), (128422676553 / 500000000000)⟩
  normalSlope := ⟨(195744269 / 244140625), (32070741033 / 40000000000)⟩

def certificate : DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate.Certificate where
  isolated := isolated
  side := side
  middle := middle

theorem checked : DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate.check certificate=true := by
  native_decide

theorem rejects_wrong_mixed_value : DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate.check
    { certificate with isolated:={ isolated with heValue:=0 } }=false := by
  native_decide

theorem rejects_wrong_normal_value : DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate.check
    { certificate with middle:={ middle with normalValue:=0 } }=false := by
  native_decide

noncomputable section

theorem envelope_bound {x : Fin 2→ℝ} {a : ℝ} {b : Fin 2→ℝ} {c : ℝ}
    (hx : ∀i,x i∈physicalDomain U) (ha : a∈physicalDomain U)
    (hb : ∀i,b i∈physicalDomain U) (hc : c∈physicalDomain U)
    (hresource : 1-8*(gapCap : ℝ)≤(∑i,x i)+a+(∑i,b i)+c) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate.capacity x a b c≤499/500 :=
  DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate.sound checked
    Classification.CapacityBounds.maxArc_le_gapCap hx ha hb hc hresource

theorem envelope_strict {x : Fin 2→ℝ} {a : ℝ} {b : Fin 2→ℝ} {c : ℝ}
    (hx : ∀i,x i∈physicalDomain U) (ha : a∈physicalDomain U)
    (hb : ∀i,b i∈physicalDomain U) (hc : c∈physicalDomain U)
    (hresource : 1-8*(gapCap : ℝ)≤(∑i,x i)+a+(∑i,b i)+c) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceCertificate.capacity x a b c<1 :=
  lt_of_le_of_lt (envelope_bound hx ha hb hc hresource) (by norm_num)

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierThreeGapPriceInput
