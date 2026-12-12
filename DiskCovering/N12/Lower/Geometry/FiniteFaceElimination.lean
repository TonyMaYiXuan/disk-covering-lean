module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-! A finite free-edge induction that keeps a concrete deletion order. -/

namespace DiskCovering.N12.Lower.Geometry.FiniteFaceElimination

structure Plan {β ε : Type*} [DecidableEq β] (touch : β → ε → Prop)
    (faces : Finset β) where
  steps : List (β × ε)
  faces_nodup : (steps.map Prod.fst).Nodup
  faces_complete : (steps.map Prod.fst).toFinset = faces
  chosen_incident : ∀ step ∈ steps, touch step.1 step.2
  free_later : steps.Pairwise (fun a b => ¬ touch b.1 a.2)

/-- If every nonempty remaining face set has a free edge, repeatedly remove
one incident face and record its free edge.  The result records every face
once; a recorded edge is absent from every later face. -/
theorem exists_plan {β ε : Type*} [DecidableEq β] [DecidableEq ε]
    (touch : β → ε → Prop) [DecidableRel touch] (faces : Finset β)
    (hfree : ∀ s ⊆ faces, s.Nonempty →
      ∃ e, (s.filter (fun f => touch f e)).card = 1) :
    Nonempty (Plan touch faces) := by
  classical
  have hgeneral : ∀ s : Finset β, s ⊆ faces → Nonempty (Plan touch s) := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hsub
      by_cases hs : s.Nonempty
      · obtain ⟨e, he⟩ := hfree s hsub hs
        obtain ⟨f, hf, hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp he
        have hf' := Finset.mem_filter.mp hf
        have hsub' : s.erase f ⊆ faces := (Finset.erase_subset f s).trans hsub
        obtain ⟨tail⟩ := ih (s.erase f) (Finset.erase_ssubset hf'.1) hsub'
        have hnotlater : ∀ g ∈ s.erase f, ¬ touch g e := by
          intro g hg hge
          have hg' : g ∈ s.filter (fun x => touch x e) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hg).2, hge⟩
          have hgf := hunique g hg'
          exact (Finset.mem_erase.mp hg).1 hgf
        refine ⟨⟨(f,e) :: tail.steps, ?_, ?_, ?_, ?_⟩⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, tail.faces_nodup⟩
          intro hmem
          have hmem' : f ∈ (tail.steps.map Prod.fst).toFinset := by simpa using hmem
          rw [tail.faces_complete] at hmem'
          exact (Finset.mem_erase.mp hmem').1 rfl
        · simp [tail.faces_complete, hf'.1]
        · intro step hstep
          rcases List.mem_cons.mp hstep with h | h
          · subst step
            exact hf'.2
          · exact tail.chosen_incident step h
        · apply List.pairwise_cons.mpr
          refine ⟨?_, tail.free_later⟩
          intro step hstep
          apply hnotlater step.1
          have hmem : step.1 ∈ (tail.steps.map Prod.fst).toFinset := by
            simp only [List.mem_toFinset, List.mem_map]
            exact ⟨step, hstep, rfl⟩
          simpa [tail.faces_complete] using hmem
      · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        exact ⟨⟨[], by simp, by simp, by simp, by simp⟩⟩
  exact hgeneral faces (Finset.Subset.rfl)

end DiskCovering.N12.Lower.Geometry.FiniteFaceElimination
