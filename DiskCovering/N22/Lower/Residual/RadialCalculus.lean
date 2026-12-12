module

public import DiskCovering.N22.Lower.Residual.ScalarBudget
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.RadialCalculus

export Energy.SupportCapacity.RadialCalculus (radial radialFirst radialSecond continuous_radial hasDerivAt_radial hasDerivAt_radialFirst interior_bounds radial_lower radialSecond_gt_twice_square)

theorem radial_at_U (a : ℝ) : radial U a = ownerDistance a := rfl

end DiskCovering.N22.Lower.Residual.RadialCalculus
