module

public import DiskCovering.N17.Lower.Classification.B13RadialComparison
public import DiskCovering.Energy.Analytic.ThreeArcsinComparison

@[expose] public section

/-! The actual B13 consumer now uses a full-domain analytic comparison.
The original 1024-cell data remain archived and exactly replayable; they
are not evaluated by this live provider. No real radius is sampled. -/

namespace DiskCovering.N17.Lower.Classification.B13RadialComparison

theorem radial_comparison {r : ℝ} (hr : 1-(DiskCovering.N17.Lower.Classification.ActualPrice.U:ℝ)≤r) :
    (Real.arcsin (2*(DiskCovering.N17.Lower.Classification.ActualPrice.U:ℝ)/r)+Real.arcsin ((DiskCovering.N17.Lower.Classification.ActualPrice.U:ℝ)/r))/Real.pi ≤
      DiskCovering.N17.Lower.Classification.ActualPrice.radialValue .f r+1/5 := by
  simpa only [DiskCovering.N17.Lower.Classification.ActualPrice.radialValue] using
    DiskCovering.Energy.Analytic.ThreeArcsinComparison.radial (by norm_num [DiskCovering.N17.Lower.Classification.ActualPrice.U] : (0:ℝ)≤DiskCovering.N17.Lower.Classification.ActualPrice.U)
      (by norm_num [DiskCovering.N17.Lower.Classification.ActualPrice.U] : (DiskCovering.N17.Lower.Classification.ActualPrice.U:ℝ)≤3/10) hr

theorem ear_route_price {h r : ℝ} (hr : 1-(DiskCovering.N17.Lower.Classification.ActualPrice.U:ℝ)≤r)
    (hh : 0≤h ∧ h≤(2037:ℝ)/10000)
    (hrod : DiskCovering.N17.Lower.Classification.ActualPrice.RadialConditions .q h r) :
    (Real.arcsin (2*(DiskCovering.N17.Lower.Classification.ActualPrice.U:ℝ)/r)+Real.arcsin ((DiskCovering.N17.Lower.Classification.ActualPrice.U:ℝ)/r))/Real.pi+h≤641/1000 := by
  have h₁ := radial_comparison hr
  have h₂ := q_unit_price hh hrod
  linarith


end DiskCovering.N17.Lower.Classification.B13RadialComparison
