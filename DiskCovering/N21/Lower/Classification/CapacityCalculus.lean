module

public import DiskCovering.N21.Lower.Classification.RadialCalculus
public import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.Capacity.CapacityCalculus

export Energy.SupportCapacity.CapacityCalculus (outer outerFirst outerSecond hasDerivAt_outer hasDerivAt_outerFirst outerFirst_nonpos outer_curvature single_outer_curvature repeated_outer_curvature single repeated singleFirst repeatedFirst singleSecond repeatedSecond hasDerivAt_single hasDerivAt_repeated hasDerivAt_singleFirst hasDerivAt_repeatedFirst singleSecond_nonpos repeatedSecond_nonpos closed_radial_lower single_concaveOn repeated_concaveOn)

theorem single_at_U (a : ℝ) : single U a = capacity .single a := rfl
theorem repeated_at_U (a : ℝ) : repeated U a = capacity .repeated a := rfl

theorem single_U_concaveOn :
    ConcaveOn ℝ (Set.Icc 0 (Real.arcsin U / Real.pi)) (single U) :=
  single_concaveOn (by norm_num [U]) (by norm_num [U])

theorem repeated_U_concaveOn :
    ConcaveOn ℝ (Set.Icc 0 (Real.arcsin U / Real.pi)) (repeated U) :=
  repeated_concaveOn (by norm_num [U]) (by norm_num [U])

end DiskCovering.N21.Lower.Classification.Capacity.CapacityCalculus
