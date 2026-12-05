module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedTwoSevenths
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangent

@[expose] public section

namespace DiskCovering.SupportCapacity.MarkedSupport

open DiskCovering.Interval MarkedCalculus RadialCalculus

theorem single_line_of_point {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (c : TangentSupport.Certificate) (hc : TangentSupport.check c = true)
    (hcap : Real.arcsin r / Real.pi ≤ (c.arcHi : ℝ))
    (href : (c.reference : ℝ) ∈ interior (physical r))
    (hT : radial r (c.reference : ℝ) < 3)
    (hvalue : markedSingle r (c.reference : ℝ) ≤ (c.valueHi : ℝ))
    (hderivative : Contains c.derivative (markedSingleFirst r (c.reference : ℝ)))
    (a : ℝ) (ha : a ∈ markedDomain r) :
    markedSingle r a + (c.price : ℝ) * a ≤ (c.intercept : ℝ) :=
  TangentSupport.check_sound_on c hc (markedSingle_concaveOn hr hr')
    ⟨interior_subset href, hT.le⟩ (fun _ hx => ⟨hx.1.1, hx.1.2.trans hcap⟩)
    hvalue hderivative (hasDerivAt_markedSingle hr hr' href hT) a ha

theorem double_line_of_point {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (c : TangentSupport.Certificate) (hc : TangentSupport.check c = true)
    (hcap : Real.arcsin r / Real.pi ≤ (c.arcHi : ℝ))
    (href : (c.reference : ℝ) ∈ interior (physical r))
    (hT : radial r (c.reference : ℝ) < 3)
    (hvalue : markedDouble r (c.reference : ℝ) ≤ (c.valueHi : ℝ))
    (hderivative : Contains c.derivative (markedDoubleFirst r (c.reference : ℝ)))
    (a : ℝ) (ha : a ∈ markedDomain r) :
    markedDouble r a + (c.price : ℝ) * a ≤ (c.intercept : ℝ) :=
  TangentSupport.check_sound_on c hc (markedDouble_concaveOn hr hr')
    ⟨interior_subset href, hT.le⟩ (fun _ hx => ⟨hx.1.1, hx.1.2.trans hcap⟩)
    hvalue hderivative (hasDerivAt_markedDouble hr hr' href hT) a ha

end DiskCovering.SupportCapacity.MarkedSupport
