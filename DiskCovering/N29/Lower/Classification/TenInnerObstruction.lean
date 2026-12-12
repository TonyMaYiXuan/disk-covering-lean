module

public import DiskCovering.N29.Lower.Classification.TenInnerReplay18
public import DiskCovering.N29.Lower.Classification.TenInnerReplay19

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.TenPrice

/-- At either highest physical owner layer, precisely eight original
non-touching centers reach the guard circle and the other two are deep. -/
theorem highest_eight {n : ℕ} {c : Fin n → Point} {r : ℝ} (W : CountWindow c r)
    (hc : covers n c r) (hr : 0<r) (hU : r≤(Root.cap : ℝ))
    (high : (n=28 ∧ (positiveOwners c).card=18) ∨ (n=29 ∧ (positiveOwners c).card=19)) :
    DiskCovering.N29.Lower.Classification.NineDisk.touches c r=positiveOwners c ∧ (DiskCovering.N29.Lower.Classification.NineDisk.others c r).card=10 ∧
      (shells c r).card=8 ∧ (deeps c r).card=2 := by
  have hn : n=(positiveOwners c).card+10 := by rcases high with h | h <;> omega
  obtain ⟨hto,hin,hcase⟩ := highest_split W hc hr hU hn
  refine ⟨hto,hin,?_⟩
  rcases hcase with h | ⟨hs,j,H⟩
  · exact h
  · exfalso
    rcases high with h | h
    · exact exclude_one_deep H hc hr hU eighteen_caps hs (by simpa only [hto,outerCount] using h.2)
    · exact exclude_one_deep H hc hr hU nineteen_caps hs (by simpa only [hto,outerCount] using h.2)

end DiskCovering.N29.Lower.Classification.TenInnerRadial
