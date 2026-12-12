module

public import DiskCovering.N21.Lower.Classification.CapacityCalculus
public import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedTwoSevenths

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.Capacity.MarkedCalculus

open DiskCovering.N21.Lower.Classification.Capacity.RadialCalculus DiskCovering.N21.Lower.Classification.Capacity.CapacityCalculus

export Energy.SupportCapacity.MarkedCalculus (physical markedDomain radial_convexOn radial_monotoneOn markedDomain_convex radial_convexOn_marked acosFirst lensInner lensInnerFirst markedSingle markedDouble markedSingle_concaveOn markedDouble_concaveOn markedSingleFirst markedDoubleFirst hasDerivAt_markedSingle hasDerivAt_markedDouble)

theorem markedSingle_at_U (a : ℝ) : markedSingle U a = capacity .markedSingle a := by
  simpa only [capacity, radial_at_U] using Energy.SupportCapacity.MarkedCalculus.markedSingle_eq_fraction U a

theorem markedDouble_at_U {a : ℝ} (ha : a ∈ physical U) :
    markedDouble U a = capacity .markedDouble a := by
  simpa only [capacity, radial_at_U] using Energy.SupportCapacity.MarkedCalculus.markedDouble_eq_fraction
    (by norm_num [U]) (by norm_num [U]) ha

end DiskCovering.N21.Lower.Classification.Capacity.MarkedCalculus
