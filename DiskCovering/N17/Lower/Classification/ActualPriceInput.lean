module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N17.Lower.Classification.DirectInput
meta import DiskCovering.N17.Lower.Classification.DirectInput
public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block000
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block000
public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block001
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block001
public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block002
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block002
public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block003
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block003
public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block004
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block004
public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block005
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block005
public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block006
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Block006

@[expose] public section

namespace DiskCovering.N17.Lower.Classification.ActualPrice

def blocks : List {rows : List PriceEvidence // rows.all PriceEvidence.check = true} :=
  [
    ⟨ActualPriceInput.ActualPrice.Block000.rows, ActualPriceInput.ActualPrice.Block000.checked⟩,
    ⟨ActualPriceInput.ActualPrice.Block001.rows, ActualPriceInput.ActualPrice.Block001.checked⟩,
    ⟨ActualPriceInput.ActualPrice.Block002.rows, ActualPriceInput.ActualPrice.Block002.checked⟩,
    ⟨ActualPriceInput.ActualPrice.Block003.rows, ActualPriceInput.ActualPrice.Block003.checked⟩,
    ⟨ActualPriceInput.ActualPrice.Block004.rows, ActualPriceInput.ActualPrice.Block004.checked⟩,
    ⟨ActualPriceInput.ActualPrice.Block005.rows, ActualPriceInput.ActualPrice.Block005.checked⟩,
    ⟨ActualPriceInput.ActualPrice.Block006.rows, ActualPriceInput.ActualPrice.Block006.checked⟩]

def checkedRows := Exact.Certificate.IndexedBlocks.flattenCheckedLists PriceEvidence.check blocks

def actual : List PriceEvidence := checkedRows.val

theorem actual_check : actual.all PriceEvidence.check = true := checkedRows.property

abbrev actuals : List PriceEvidence := actual

theorem actual_sources : actuals.map PriceEvidence.source = DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices := by
  native_decide

theorem actuals_checked : ∀ d ∈ actuals, d.check = true :=
  List.all_eq_true.mp actual_check

theorem all_actual_prices {p : DiskCovering.N17.Lower.Classification.DirectCertificate.Price}
    (hp : p ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.actualPrices) {a r : ℝ}
    (ha : 0 ≤ a ∧ a ≤ (domainEnd p.kind : ℝ))
    (hr : RadialConditions p.kind a r) :
    radialValue p.kind r + (p.price : ℝ) * a ≤ (p.upper : ℝ) := by
  rw [← actual_sources] at hp
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
  exact d.sound (actuals_checked d hd) ha hr

end DiskCovering.N17.Lower.Classification.ActualPrice
