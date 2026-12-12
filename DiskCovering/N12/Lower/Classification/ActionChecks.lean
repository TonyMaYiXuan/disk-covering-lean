module

public import DiskCovering.N12.Lower.Classification.OrbitAction
meta import DiskCovering.N12.Lower.Classification.OrbitAction

@[expose] public section
/-! The six actual site-action gates, independent of the large face tables.
The combined finite gate checks every original action once; its consumers
retain the original family-specific theorem names. -/

namespace DiskCovering.N12.Lower.Classification

private theorem actual_actions :
    ∀ f : Family, orbitActionCheck f.boundary f.interior = true := by
  native_decide

theorem catalog9_1_action_legal : orbitActionCheck 9 1 = true :=
  actual_actions .b9i1

theorem catalog9_2_action_legal : orbitActionCheck 9 2 = true :=
  actual_actions .b9i2

theorem catalog9_3_action_legal : orbitActionCheck 9 3 = true :=
  actual_actions .b9i3

theorem catalog10_1_action_legal : orbitActionCheck 10 1 = true :=
  actual_actions .b10i1

theorem catalog10_2_action_legal : orbitActionCheck 10 2 = true :=
  actual_actions .b10i2

theorem catalog11_1_action_legal : orbitActionCheck 11 1 = true :=
  actual_actions .b11i1

end DiskCovering.N12.Lower.Classification
