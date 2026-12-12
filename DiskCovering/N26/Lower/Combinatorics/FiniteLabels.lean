module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finset.Image

@[expose] public section

namespace DiskCovering.N26.Lower.Combinatorics.FiniteLabels

variable {α : Type*}

/-- Enumerate a geometric set by a bijection onto its own elements. -/
noncomputable def members (s : Finset α) : List α :=
  List.ofFn (fun i : Fin (Fintype.card ↥s) => ((Fintype.equivFin ↥s).symm i).val)

@[simp] theorem mem_members {s : Finset α} {a : α} : a ∈ members s ↔ a ∈ s := by
  rw [members, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin ↥s).symm i).property
  · intro h
    refine ⟨Fintype.equivFin ↥s ⟨a,h⟩, ?_⟩
    simp

theorem nodup_members (s : Finset α) : (members s).Nodup :=
  List.nodup_ofFn_ofInjective (Subtype.val_injective.comp (Fintype.equivFin ↥s).symm.injective)

@[simp] theorem members_toFinset [DecidableEq α] (s : Finset α) : (members s).toFinset = s := by
  ext a
  simp

end DiskCovering.N26.Lower.Combinatorics.FiniteLabels
