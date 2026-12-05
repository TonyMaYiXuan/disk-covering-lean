module

public import DiskCovering.N27.Lower.Classification.ActualTwoDeepGraph
public import DiskCovering.N27.Lower.PhaseClosure.OriginalCentralChecks
public import DiskCovering.N27.Lower.PhaseClosure.Goals

@[expose] public section

/-! A genuine actual entrance to the ORIGINAL 6435 graph keys. No support
word, outer fan, frontier record or source exclusion is an input here.
The physical map below is ONE injection used for all edges and faces. -/
namespace DiskCovering.N27.PhaseClosure.ActualNineCore

open Classification UnitDiskVoronoi Exact.TwoDeepGraph
open CoreTransport
noncomputable section
variable {R : ℝ} {C : ActualCompetitor R}

def physical (E : ActualTwoDeepGraph C 9) (t : Target 6435) : Fin 11 → Fin C.siteCount :=
  E.ordered.site ∘ labelPermutation 9 t.flip

theorem physical_injective (E : ActualTwoDeepGraph C 9) (t : Target 6435) :
    Function.Injective (physical E t) :=
  E.ordered.site_injective.comp (labelPermutation 9 t.flip).injective

@[simp] theorem physical_shell (E : ActualTwoDeepGraph C 9) (t : Target 6435)
    (a : Fin 9) : physical E t (a.castAdd 2) = E.shell a := by
  simp only [physical, Function.comp_apply, labelPermutation_shell,
    ActualTwoDeepGraph.site, Fin.addCases_left,
    ActualTwoDeepGraph.ordered_shell]

/-- The finite transport has no remaining actual-graph premise: incidence,
noncrossing, non-splitting and the four-four obstruction are all supplied
by the actual original cover. -/
theorem actual_entry (E : ActualTwoDeepGraph C 9)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block) :
    ∃ t : Target 6435, ∀ a b : Fin 11,
      (OriginalCentralData.entries t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers (physical E t a) (physical E t b) := by
  obtain ⟨t, ht⟩ := OriginalCentralChecks.complete E.ordered.graph
    (E.ordered.graph_structural hdeep) E.ordered_graph E.ordered.no_adjacent_four_four
  refine ⟨t, ?_⟩
  intro a b
  have ha := E.ordered.graph_adj_iff
    (labelPermutation 9 t.flip a) (labelPermutation 9 t.flip b)
  rw [ht, original_adj_after_relabel] at ha
  exact ha

/-- Every original three-clique is witnessed by ONE actual original face.
In particular the catalogue transport does not make independent copies
of a center for different faces. -/
theorem face_witness (E : ActualTwoDeepGraph C 9) (t : Target 6435)
    (hentry : ∀ a b : Fin 11,
      (OriginalCentralData.entries t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers (physical E t a) (physical E t b))
    {a b c : Fin 11}
    (hab : (OriginalCentralData.entries t.original).graph.adj a b = true)
    (hbc : (OriginalCentralData.entries t.original).graph.adj b c = true)
    (hca : (OriginalCentralData.entries t.original).graph.adj c a = true) :
    ∃ f : C.Face, f.val = {physical E t a, physical E t b, physical E t c} ∧
      ∀ x ∈ f.val, sqDist (C.faceWitness f) (C.centers x) ≤ C.coveringRadius ^ 2 := by
  let f := C.cliqueFace ((hentry a b).mp hab) ((hentry b c).mp hbc) ((hentry c a).mp hca)
  exact ⟨f, C.cliqueFace_labels _ _ _, fun x hx => C.faceWitness_rods f hx⟩

/-- First requested parent: only the original four count equations occur
in this central-catalogue entrance. This theorem does not yet assert the
383-word/6884-outer-state entrance or a continuous exclusion. -/
theorem first_parent_core (h : Goals.InParent C Goals.first) :
    ∃ (E : ActualTwoDeepGraph C 9) (t : Target 6435),
      Function.Injective (physical E t) ∧
      (∀ a : Fin 9, physical E t (a.castAdd 2) = E.shell a) ∧
      ∀ a b : Fin 11,
        (OriginalCentralData.entries t.original).graph.adj a b = true ↔
          VoronoiAdjacent C.centers (physical E t a) (physical E t b) := by
  obtain ⟨hB, hk, hd, _⟩ := h
  have h15 : 15 ≤ C.owners.card := by change C.owners.card = 16 at hB; omega
  let E := ActualTwoDeepGraph.of_counts C h15 hk hd
  obtain ⟨t, ht⟩ := actual_entry E (C.all_deep_in_block_of_fifteen_le h15)
  exact ⟨E, t, physical_injective E t, physical_shell E t, ht⟩

end
end DiskCovering.N27.PhaseClosure.ActualNineCore
