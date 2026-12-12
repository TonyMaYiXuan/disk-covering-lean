module

public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate

@[expose] public section

/-! Arbitrary rational affine prices for the existing exact repeated
normal point certificate. The full physical arc is paid by the original
derivative interval and its complete error rectangle. -/
namespace DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent
open Root (U gapCap)

open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate
noncomputable section

theorem affine_bound {d : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate}
    {price cost : ℚ} (h : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d = true)
    (hgate : d.bound+price*d.anchor+
      (mulBounds (subBounds (pointBounds price) (negativeSlope d))
        ⟨-d.anchor,gapCap-d.anchor⟩).hi ≤ cost)
    (hA : maxArc U ≤ (gapCap : ℝ)) {a : ℝ} (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value d.eta a ≤ (cost : ℝ)-(price : ℝ)*a := by
  have hat := DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.anchor_mem h
  have ht := DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value_le_tangent
    (DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.eta_mem h) hat ha
  have hv := DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.envelope_upper h
  have hd := DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.negativeSlope_sound h
  have he := subBounds_contains (pointBounds_contains price) hd
  have hr : Contains ⟨-d.anchor,gapCap-d.anchor⟩ (a-(d.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith only [ha.1]
    · push_cast
      linarith only [ha.2,hA]
  have hm := (mulBounds_contains he hr).2
  have hg : (d.bound : ℝ)+(price : ℝ)*(d.anchor : ℝ)+
      ((mulBounds (subBounds (pointBounds price) (negativeSlope d))
        ⟨-d.anchor,gapCap-d.anchor⟩).hi : ℝ) ≤ (cost : ℝ) := by
    exact_mod_cast hgate
  change ((price : ℝ)- -DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first d.eta d.anchor)*
    (a-(d.anchor : ℝ)) ≤
      ((mulBounds (subBounds (pointBounds price) (negativeSlope d))
        ⟨-d.anchor,gapCap-d.anchor⟩).hi : ℝ) at hm
  nlinarith only [ht,hv,hm,hg]

end
end DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent
