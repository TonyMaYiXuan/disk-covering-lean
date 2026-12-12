module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate
public import DiskCovering.N23.Lower.Classification.CapacityBounds
meta import DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate

@[expose] public section

/-! Exact fixed price for H,H,E,E,E,E. The H-H shared-point bound is
half G at each endpoint. Global tangents price the actual six arcs;
only three prescribed radial points are stored. -/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceInput
open Root (U gapCap)

open DiskCovering.Energy.SupportCapacity
open scoped BigOperators

def leftPoint : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.RadialPoint where
  anchor := (21 / 400)
  sinAnchor := ⟨(8209342328443147 / 50000000000000000), (3283736931377259 / 20000000000000000)⟩
  cosAnchor := ⟨(98642925717649547 / 100000000000000000), (24660731429412387 / 25000000000000000)⟩
  root := ⟨(3769327263602267 / 20000000000000000), (18846636318011337 / 100000000000000000)⟩

def mixedPoint : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.RadialPoint where
  anchor := (41 / 625)
  sinAnchor := ⟨(10231636275948133 / 50000000000000000), (20463272551896267 / 100000000000000000)⟩
  cosAnchor := ⟨(4894194130923601 / 5000000000000000), (97883882618472021 / 100000000000000000)⟩
  root := ⟨(3588378662715117 / 25000000000000000), (14353514650860471 / 100000000000000000)⟩

def mixed : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate where
  left := leftPoint
  right := mixedPoint
  heValue := (88169653471 / 500000000000)
  normalValue := (35108801159 / 250000000000)
  cosHEValue := ⟨(44647659264585969 / 100000000000000000), (4464765926458597 / 10000000000000000)⟩
  sinNormalValue := ⟨(667212507898297 / 1562500000000000), (42701600505491009 / 100000000000000000)⟩
  gramRoot := ⟨(334481840892566537 / 25000000000000000), (1337927363570266401 / 100000000000000000)⟩
  normalRoot := ⟨(26469852874055231 / 12500000000000000), (211758822992441867 / 100000000000000000)⟩
  leftSlope := ⟨(111568193161 / 250000000000), (89254554529 / 200000000000)⟩
  rightSlope := ⟨(65271402299 / 200000000000), (40794626437 / 125000000000)⟩
  normalSlope := ⟨(240184053581 / 250000000000), (38429448573 / 40000000000)⟩

def normalPoint : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.RadialPoint where
  anchor := (301 / 5000)
  sinAnchor := ⟨(18799846683964831 / 100000000000000000), (587495208873901 / 3125000000000000)⟩
  cosAnchor := ⟨(3069279130276393 / 3125000000000000), (98216932168844577 / 100000000000000000)⟩
  root := ⟨(16472239405286513 / 100000000000000000), (3294447881057303 / 20000000000000000)⟩

def normal : DiskCovering.N23.Lower.Geometry.MixedCarrierPriceCore.Certificate where
  left := leftPoint
  right := normalPoint
  heValue := (1 / 4)
  normalValue := (1451819777 / 10000000000)
  cosHEValue := ⟨(-1 / 100000000000000000), (1 / 100000000000000000)⟩
  sinNormalValue := ⟨(44045250012328389 / 100000000000000000), (4404525001232839 / 10000000000000000)⟩
  gramRoot := ⟨(1303315745540209143 / 100000000000000000), (651657872770104677 / 50000000000000000)⟩
  normalRoot := ⟨(203830359830062243 / 100000000000000000), (101915179915031129 / 50000000000000000)⟩
  leftSlope := ⟨(29321034787 / 62500000000), (469136556593 / 1000000000000)⟩
  rightSlope := ⟨(62486282147 / 250000000000), (249945128589 / 1000000000000)⟩
  normalSlope := ⟨(403275405707 / 500000000000), (161310162283 / 200000000000)⟩

def repeated : DiskCovering.Energy.SupportCapacity.TangentCertificate.Certificate where
  kind := .G
  anchor := (21 / 400)
  value := (215504866993 / 1000000000000)
  intercept := (126133021191 / 500000000000)
  price := (700212864541 / 1000000000000)
  sinAnchor := ⟨(8209342328443147 / 50000000000000000), (3283736931377259 / 20000000000000000)⟩
  cosAnchor := ⟨(98642925717649547 / 100000000000000000), (24660731429412387 / 25000000000000000)⟩
  sinValue := ⟨(7830996243102953 / 12500000000000000), (501183759558589 / 800000000000000)⟩
  root := ⟨(3769327263602267 / 20000000000000000), (18846636318011337 / 100000000000000000)⟩
  radialProfileRoot := ⟨(124415481921574797 / 50000000000000000), (24883096384314961 / 10000000000000000)⟩

def certificate : DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.Certificate where
  mixed := mixed
  normal := normal
  repeated := repeated

theorem checked : DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.check certificate=true := by
  native_decide

theorem rejects_wrong_kind : DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.check
    { certificate with repeated:={ repeated with kind:=.F } }=false := by
  native_decide

theorem rejects_wrong_repeated_value : DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.check
    { certificate with repeated:={ repeated with value:=0 } }=false := by
  native_decide

noncomputable section

theorem envelope_bound {x b c : Fin 2→ℝ}
    (hx : ∀i,x i∈physicalDomain U) (hb : ∀i,b i∈physicalDomain U)
    (hc : ∀i,c i∈physicalDomain U)
    (hresource : 1-8*(gapCap : ℝ)≤(∑i,x i)+(∑i,b i)+(∑i,c i)) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.capacity x b c≤4999/5000 :=
  DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.sound checked
    Classification.CapacityBounds.maxArc_le_gapCap hx hb hc hresource

theorem envelope_strict {x b c : Fin 2→ℝ}
    (hx : ∀i,x i∈physicalDomain U) (hb : ∀i,b i∈physicalDomain U)
    (hc : ∀i,c i∈physicalDomain U)
    (hresource : 1-8*(gapCap : ℝ)≤(∑i,x i)+(∑i,b i)+(∑i,c i)) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.capacity x b c<1 :=
  lt_of_le_of_lt (envelope_bound hx hb hc hresource) (by norm_num)

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceInput
