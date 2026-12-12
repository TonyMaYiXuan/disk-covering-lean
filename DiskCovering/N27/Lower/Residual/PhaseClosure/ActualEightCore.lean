module

public import DiskCovering.N27.Lower.Classification.ActualTwoDeepGraph
public import DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalChecks
public import DiskCovering.N27.Lower.Residual.PhaseClosure.Goals

@[expose] public section

/-! A genuine actual entrance to the ORIGINAL 1320 graph keys. No support
word, outer fan, frontier record or source exclusion is an input here.
The physical map below is ONE injection used for all edges and faces. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Exact.Certificate.TwoDeepGraph
open DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport
noncomputable section
variable {R : ℝ} {C : ActualCompetitor R}

def physical (E : ActualTwoDeepGraph C 8) (t : Target 1320) : Fin 10 → Fin C.siteCount :=
  E.ordered.site ∘ labelPermutation 8 t.flip

theorem physical_injective (E : ActualTwoDeepGraph C 8) (t : Target 1320) :
    Function.Injective (physical E t) :=
  E.ordered.site_injective.comp (labelPermutation 8 t.flip).injective

@[simp] theorem physical_shell (E : ActualTwoDeepGraph C 8) (t : Target 1320)
    (a : Fin 8) : physical E t (a.castAdd 2) = E.shell a := by
  simp only [physical, Function.comp_apply, labelPermutation_shell,
    Classification.ActualTwoDeepGraph.site, Fin.addCases_left,
    Classification.ActualTwoDeepGraph.ordered_shell]

/-- The finite transport has no remaining actual-graph premise: incidence,
noncrossing, non-splitting and the four-four obstruction are all supplied
by the actual original cover. -/
theorem actual_entry (E : ActualTwoDeepGraph C 8)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block) :
    ∃ t : Target 1320, ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers (physical E t a) (physical E t b) := by
  obtain ⟨t, ht⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalChecks.complete E.ordered.graph
    (E.ordered.graph_structural hdeep) E.ordered_graph E.ordered.no_adjacent_four_four
  refine ⟨t, ?_⟩
  intro a b
  have ha := E.ordered.graph_adj_iff
    (labelPermutation 8 t.flip a) (labelPermutation 8 t.flip b)
  rw [ht, original_adj_after_relabel] at ha
  exact ha

/-- Every original three-clique is witnessed by ONE actual original face.
In particular the catalogue transport does not make independent copies
of a center for different faces. -/
theorem face_witness (E : ActualTwoDeepGraph C 8) (t : Target 1320)
    (hentry : ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers (physical E t a) (physical E t b))
    {a b c : Fin 10}
    (hab : (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj a b = true)
    (hbc : (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj b c = true)
    (hca : (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj c a = true) :
    ∃ f : C.Face, f.val = {physical E t a, physical E t b, physical E t c} ∧
      ∀ x ∈ f.val, sqDist (C.faceWitness f) (C.centers x) ≤ C.coveringRadius ^ 2 := by
  let f := C.cliqueFace ((hentry a b).mp hab) ((hentry b c).mp hbc) ((hentry c a).mp hca)
  exact ⟨f, C.cliqueFace_labels _ _ _, fun x hx => C.faceWitness_rods f hx⟩

/-- Third requested parent: only the original four count equations occur
in this central-catalogue entrance. This theorem does not yet assert the
full B17 prefix/suffix/outer-fan entrance or a continuous exclusion. -/
theorem third_parent_core (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third) :
    ∃ (E : ActualTwoDeepGraph C 8) (t : Target 1320),
      Function.Injective (physical E t) ∧
      (∀ a : Fin 8, physical E t (a.castAdd 2) = E.shell a) ∧
      ∀ a b : Fin 10,
        (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj a b = true ↔
          VoronoiAdjacent C.centers (physical E t a) (physical E t b) := by
  obtain ⟨hB, hk, hd, _⟩ := h
  have h15 : 15 ≤ C.owners.card := by change C.owners.card = 17 at hB; omega
  let E := Classification.ActualTwoDeepGraph.of_counts C h15 hk hd
  obtain ⟨t, ht⟩ := actual_entry E (C.all_deep_in_block_of_fifteen_le h15)
  exact ⟨E, t, physical_injective E t, physical_shell E t, ht⟩

end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore
