module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput

@[expose] public section

namespace DiskCovering.N17.Classification.B13RadialComparison

/-- The original Q prices of slopes 3/5 and 6/5 already imply a unit
price.  This avoids adding a new Q certificate for the B13 application. -/
theorem q_unit_price {h r : ℝ}
    (hh : 0≤h ∧ h≤(2037:ℝ)/10000)
    (hrod : ActualPrice.RadialConditions .q h r) :
    ActualPrice.radialValue .f r+h≤441/1000 := by
  have leftCheck : ActualPrice.evidence42.check = true :=
    List.all_eq_true.mp ActualPrice.Block005.checked _ (by simp [ActualPrice.Block005.rows])
  have rightCheck : ActualPrice.evidence43.check = true :=
    List.all_eq_true.mp ActualPrice.Block005.checked _ (by simp [ActualPrice.Block005.rows])
  have hleft := ActualPrice.evidence42.sound leftCheck
    (a:=h) (t:=r)
    (by simpa only [ActualPrice.evidence42,ActualPrice.PriceEvidence.source,ActualPrice.domainEnd,Rat.cast_div,
      Rat.cast_ofNat] using hh) hrod
  have hright := ActualPrice.evidence43.sound rightCheck
    (a:=h) (t:=r)
    (by simpa only [ActualPrice.evidence43,ActualPrice.PriceEvidence.source,ActualPrice.domainEnd,Rat.cast_div,
      Rat.cast_ofNat] using hh) hrod
  norm_num only [ActualPrice.evidence42,ActualPrice.evidence43,ActualPrice.PriceEvidence.source,Rat.cast_div,
    Rat.cast_ofNat] at hleft hright
  change ActualPrice.radialValue .f r+(3/5:ℝ)*h≤(3686751:ℝ)/10000000 at hleft
  change ActualPrice.radialValue .f r+(6/5:ℝ)*h≤(47575159:ℝ)/100000000 at hright
  linarith

end DiskCovering.N17.Classification.B13RadialComparison
