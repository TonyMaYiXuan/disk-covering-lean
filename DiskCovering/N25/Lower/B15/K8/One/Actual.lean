module

public import DiskCovering.N25.Lower.B16.Roles.Block000
public import DiskCovering.N25.Lower.B15.K8.One.Block000
public import DiskCovering.N25.Lower.B15.K8.One.Block001

@[expose] public section

/-! The physical lookup keeps the original one-deep patch even when one
site lies outside it. The sharper sum of owner arcs removes two of the
five exceptional nonwheel frames. -/

namespace DiskCovering.N25.Lower.B15.K8.One.EightOne

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}

def Remaining {frame : Classification.EightHub.Source C 15} (P : CatalogPlacement C hB frame) : Prop :=
  (P.row=17 ∧ P.repeats={0}) ∨ (P.row=20 ∧ (P.repeats=∅ ∨ P.repeats={0})) ∨ P.row=21

theorem locate (p : Classification.EightOneCoreActual.Parameters C) :
    ∃ Q : CatalogPlacement C hB (.fifteen p), Remaining Q := by
  classical
  obtain ⟨P⟩ := catalogPlacement_of_source C hB (.fifteen p)
  obtain ⟨Q,role⟩ := B16.Roles.locate P B16.Roles.lookup
    (of_decide_eq_true B16.Roles.Block000.actual_check)
  refine ⟨Q,?_⟩
  rcases role with ⟨m,allowed,hm⟩ | hw
  · rcases allowed with ⟨key,hm₀ | hm₀⟩ | ⟨key,hm₀ | hm₀ | hm₀⟩
    · subst m
      apply False.elim
      apply Block000.impossible Q
      refine ⟨?_,by simpa using hm⟩
      intro i hi
      change B16.Roles.ear Q.row i
      rw [key]
      fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [B16.Roles.ear, B16.Roles.faces]; decide +kernel)
    · subst m
      exact Or.inl ⟨key,by simpa using hm⟩
    · subst m
      exact Or.inr (Or.inl ⟨key,Or.inl (by simpa using hm)⟩)
    · subst m
      exact Or.inr (Or.inl ⟨key,Or.inr (by simpa using hm)⟩)
    · subst m
      apply False.elim
      apply Block001.impossible Q
      refine ⟨?_,by simpa using hm⟩
      intro i hi
      change B16.Roles.ear Q.row i
      rw [key]
      fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [B16.Roles.ear, B16.Roles.faces]; decide +kernel)
  · exact Or.inr (Or.inr hw)

end DiskCovering.N25.Lower.B15.K8.One.EightOne
