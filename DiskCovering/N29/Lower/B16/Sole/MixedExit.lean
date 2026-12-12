module

public import DiskCovering.N29.Lower.B16.Sole.FanSweep
meta import DiskCovering.N29.Lower.B16.Sole.FanSweep

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
open Exact.Interval DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice

theorem source_index : needed 3 90=mixedStrip ∧ mixedRates.lam=397/100 ∧ mixedRates.nu=58/100 ∧
    mixedRates.mid=931046/1000000 := by decide +kernel

set_option maxRecDepth 20000 in
theorem mixed_ok : checkStrip mixedRates 3 mixedStrip endDepth midDepth=true := by native_decide

theorem mixed {s : ℝ} (mem : Contains mixedStrip s) : StripPrice 3 s := strip_checked mixed_ok mem

def Missing : Prop := ∀ (g : Fin 4),g≠0 → ∀ i : Fin 650,active g i → (g≠3 ∨ i≠90) →
  ∃ t : ProofTree,test g (needed g i) t=true

theorem remaining (bank : Missing) : Unpaid := by
  intro g gn i act
  by_cases se : g=3 ∧ i=90
  · obtain ⟨rfl,rfl⟩:=se
    exact ⟨.leaf mixedRates endDepth midDepth,by rw [source_index.1];exact mixed_ok⟩
  · exact bank g gn i act (not_and_or.mp se)

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
