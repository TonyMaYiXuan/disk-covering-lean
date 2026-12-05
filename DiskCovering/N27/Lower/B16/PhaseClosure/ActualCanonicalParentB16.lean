module

public import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalParent
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16PhysicalWordFrontier

@[expose] public section

/-! The original B16 whole-word reductions are consumers of the common
actual parent.  Keeping this extension separate lets the two B17 parents
use the same physical entrance without importing a B16 source family.
The declarations, original keys and fixed P.A map are unchanged. -/
namespace DiskCovering.N27.PhaseClosure.ActualCanonicalParent

open Classification
noncomputable section

namespace Data
variable {R : ℝ} {C : ActualCompetitor R} (P : Data C)

/-- The original 825-word first-parent frontier, retaining exactly P.A. -/
theorem first_word_frontier (h : Goals.InParent C Goals.first) :
    ∃ t : Fin B16WordFarkasNine.family.remaining.size,
      B16WordFarkasNine.family.remaining[t.val] = P.A.f.index.val :=
  B16PhysicalWordFrontier.in_joint_frontier P.A B16WordFarkasNine.family
    B16WordFarkasNine.checked (P.D.size_eq_shell_card.trans h.2.1) (Or.inl rfl)
    (C.ownerCycle_count.trans h.1) P.hsize P.ha

/-- The original 5326-word second-parent frontier, retaining exactly P.A. -/
theorem second_word_frontier (h : Goals.InParent C Goals.second) :
    ∃ t : Fin B16WordFarkasTen.family.remaining.size,
      B16WordFarkasTen.family.remaining[t.val] = P.A.f.index.val :=
  B16PhysicalWordFrontier.in_joint_frontier P.A B16WordFarkasTen.family
    B16WordFarkasTen.checked (P.D.size_eq_shell_card.trans h.2.1) (Or.inr rfl)
    (C.ownerCycle_count.trans h.1) P.hsize P.ha

end Data


end
end DiskCovering.N27.PhaseClosure.ActualCanonicalParent
