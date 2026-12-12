module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput

@[expose] public section

namespace DiskCovering.N17.Lower.Classification.B13RadialComparison

/-- The original Q prices of slopes 3/5 and 6/5 already imply a unit
price.  This avoids adding a new Q certificate for the B13 application. -/
theorem q_unit_price {h r : ℝ}
    (hh : 0≤h ∧ h≤(2037:ℝ)/10000)
    (hrod : DiskCovering.N17.Lower.Classification.ActualPrice.RadialConditions .q h r) :
    DiskCovering.N17.Lower.Classification.ActualPrice.radialValue .f r+h≤441/1000 := by
  have leftCheck : ActualPriceInput.ActualPrice.evidence42.check = true :=
    List.all_eq_true.mp ActualPriceInput.ActualPrice.Block005.checked _ (by simp [ActualPriceInput.ActualPrice.Block005.rows])
  have rightCheck : ActualPriceInput.ActualPrice.evidence43.check = true :=
    List.all_eq_true.mp ActualPriceInput.ActualPrice.Block005.checked _ (by simp [ActualPriceInput.ActualPrice.Block005.rows])
  have hleft := ActualPriceInput.ActualPrice.evidence42.sound leftCheck
    (a:=h) (t:=r)
    (by simpa only [ActualPriceInput.ActualPrice.evidence42,ActualPrice.PriceEvidence.source,DiskCovering.N17.Lower.Classification.ActualPrice.domainEnd,Rat.cast_div,
      Rat.cast_ofNat] using hh) hrod
  have hright := ActualPriceInput.ActualPrice.evidence43.sound rightCheck
    (a:=h) (t:=r)
    (by simpa only [ActualPriceInput.ActualPrice.evidence43,ActualPrice.PriceEvidence.source,DiskCovering.N17.Lower.Classification.ActualPrice.domainEnd,Rat.cast_div,
      Rat.cast_ofNat] using hh) hrod
  norm_num only [ActualPriceInput.ActualPrice.evidence42,ActualPriceInput.ActualPrice.evidence43,ActualPrice.PriceEvidence.source,Rat.cast_div,
    Rat.cast_ofNat] at hleft hright
  change DiskCovering.N17.Lower.Classification.ActualPrice.radialValue .f r+(3/5:ℝ)*h≤(3686751:ℝ)/10000000 at hleft
  change DiskCovering.N17.Lower.Classification.ActualPrice.radialValue .f r+(6/5:ℝ)*h≤(47575159:ℝ)/100000000 at hright
  linarith

end DiskCovering.N17.Lower.Classification.B13RadialComparison
