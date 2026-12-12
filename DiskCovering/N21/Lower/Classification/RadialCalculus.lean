module

public import DiskCovering.N21.Lower.Classification.CapacityBudget
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.Capacity.RadialCalculus

export Energy.SupportCapacity.RadialCalculus (radial radialFirst radialSecond continuous_radial hasDerivAt_radial hasDerivAt_radialFirst interior_bounds radial_lower radialSecond_gt_twice_square)

theorem radial_at_U (a : ℝ) : radial U a = ownerDistance a := rfl

end DiskCovering.N21.Lower.Classification.Capacity.RadialCalculus
