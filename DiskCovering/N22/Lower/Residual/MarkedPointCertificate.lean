module

public import DiskCovering.N22.Lower.Residual.MarkedCalculus
public import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
public import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedPointCertificate

@[expose] public section

namespace DiskCovering.N22.Residual.MarkedPointCertificate

open MarkedCalculus RadialCalculus
open ScalarPointCertificate (rationalU rationalCap rationalU_cast)

export SupportCapacity.MarkedPointCertificate (Certificate)

abbrev check := SupportCapacity.MarkedPointCertificate.check rationalU rationalCap

theorem check_sound (c : Certificate) (hc : check c = true) :
    CapacityLine (if c.double then .markedDouble else .markedSingle)
      (c.price : ℝ) (c.intercept : ℝ) := by
  have hcap : Real.arcsin (rationalU : ℝ) / Real.pi ≤ (rationalCap : ℝ) := by
    simpa [rationalU_cast, rationalCap, arcCap] using ScalarPointCertificate.cap_bound
  cases hdouble : c.double
  · intro x hx
    have hxM : x ∈ markedDomain U := ⟨⟨hx.1, hx.2.1⟩, hx.2.2 (Or.inl rfl)⟩
    have h := SupportCapacity.MarkedPointCertificate.check_sound
      (by norm_num [rationalU]) (by norm_num [rationalU]) hcap c hc x
      (by simpa only [rationalU_cast] using hxM)
    simpa only [hdouble, Bool.false_eq_true, ite_false, rationalU_cast, markedSingle_at_U]
      using h
  · intro x hx
    have hxM : x ∈ markedDomain U := ⟨⟨hx.1, hx.2.1⟩, hx.2.2 (Or.inr (Or.inl rfl))⟩
    have h := SupportCapacity.MarkedPointCertificate.check_sound
      (by norm_num [rationalU]) (by norm_num [rationalU]) hcap c hc x
      (by simpa only [rationalU_cast] using hxM)
    simpa only [hdouble, ite_true, rationalU_cast, markedDouble_at_U hxM.1] using h

end DiskCovering.N22.Residual.MarkedPointCertificate
