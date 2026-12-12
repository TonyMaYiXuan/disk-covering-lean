module

public import DiskCovering.N20.Lower.Classification.OrderedTransport
public import DiskCovering.N20.Lower.Classification.NormalForms.Matching

@[expose] public section

/-! The actual full-row matcher now transports ordered responsibility
angles as well as every center, face witness, anchor, and rod. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.Matching

open Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport

theorem transports_ordered (n : ℕ) (hn : 11 ≤ n ∧ n ≤ 13)
    (source : RawRecord) (hs : source.ValidAt n) (hc : check n source=true)
    {r : ℝ} (x : OrderedRealization (networkAt n source hs) r) :
    ∃ (index : ℕ) (target : RawRecord),targets[index]?=some target ∧
      ∃ ht : target.ValidAt n,Nonempty (OrderedRealization (networkAt n target ht) r) := by
  obtain ⟨index,target,hrow,ht,⟨binding⟩⟩ := check_sound n source hs hc
  exact ⟨index,target,hrow,ht,⟨binding.transportOrdered hn x⟩⟩

end DiskCovering.N20.Lower.Classification.NormalForms.Matching
