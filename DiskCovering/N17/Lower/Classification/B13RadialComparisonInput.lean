module

public import DiskCovering.N17.Lower.Classification.B13RadialComparison
public import DiskCovering.Energy.Analytic.ThreeArcsinComparison

@[expose] public section

/-! The actual B13 consumer now uses a full-domain analytic comparison.
The original 1024-cell data remain archived and exactly replayable; they
are not evaluated by this live provider. No real radius is sampled. -/

namespace DiskCovering.N17.Classification.B13RadialComparison

theorem radial_comparison {r : ℝ} (hr : 1-(ActualPrice.U:ℝ)≤r) :
    (Real.arcsin (2*(ActualPrice.U:ℝ)/r)+Real.arcsin ((ActualPrice.U:ℝ)/r))/Real.pi ≤
      ActualPrice.radialValue .f r+1/5 := by
  simpa only [ActualPrice.radialValue] using
    ThreeArcsinComparison.radial (by norm_num [ActualPrice.U] : (0:ℝ)≤ActualPrice.U)
      (by norm_num [ActualPrice.U] : (ActualPrice.U:ℝ)≤3/10) hr

theorem ear_route_price {h r : ℝ} (hr : 1-(ActualPrice.U:ℝ)≤r)
    (hh : 0≤h ∧ h≤(2037:ℝ)/10000)
    (hrod : ActualPrice.RadialConditions .q h r) :
    (Real.arcsin (2*(ActualPrice.U:ℝ)/r)+Real.arcsin ((ActualPrice.U:ℝ)/r))/Real.pi+h≤641/1000 := by
  have h₁ := radial_comparison hr
  have h₂ := q_unit_price hh hrod
  linarith


end DiskCovering.N17.Classification.B13RadialComparison
