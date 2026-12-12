module

public import DiskCovering.N29.Configuration
public import DiskCovering.Proof.Optimality
public import DiskCovering.N29.Lower.Classification.Mother
public import DiskCovering.N29.Lower.Classification.ReceiverBranch
public import DiskCovering.N29.Lower.Classification.SwitchBranch

@[expose] public section

open DiskCovering.N29.Lower.Classification

namespace DiskCovering.N29.Lower.Geometry
open DiskCovering.Proof (NoStrictCover)

/-- Every strict competitor gives a physical minimum at a subcritical radius.
The branch exclusion is applied to that same family and original diagram. -/
theorem global_lower_of_exclusion
    (exclude : ∀ {n : ℕ} {r : ℝ} {d : Fin n → Point},
      CappedMinimum 29 n r d → CountWindow d r →
      ∀ {mark : Fin n → Rim}, (∀ i ∈ positiveOwners d, StrictAt d i (mark i)) →
      ∀ (D : PhysicalDiagram d mark r), ¬ SwitchMatch D → r < radius → r < (Root.cap : ℝ) → False) :
    NoStrictCover 29 radius := by
  intro c s hs hslt
  obtain ⟨n, r, d, hrs, hm⟩ := minimum_from_cover hs
  have hlt := lt_of_le_of_lt hrs hslt
  have hc := hlt.trans radius_pos_lt_cap.2
  have hr1 : r < 1 := hc.trans (by norm_num [Root.cap])
  have hsquare : r^2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) (show 0 < 1+r by linarith [hm.covering.1])]
  obtain ⟨e, he⟩ := capped_of_minimum hm hsquare
  obtain ⟨mark,hmark⟩ := strict_marks e
  obtain ⟨D⟩ := physical_diagram he hc.le mark
  exact exclude he (countWindow_of_capped he hc.le) hmark D
    (exclude_switch_match D he.covering hc.le) hlt hc

end DiskCovering.N29.Lower.Geometry
