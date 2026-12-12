module

public import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Classification.Bundle00

@[expose] public section

/-! The degree and triangle filters used by the ORIGINAL parent generators
on the entire physical graph. Degrees are never computed in a thinned
necessary subnet. This covers shell-shell and shell-deep four-four cases
as well as the already accepted deep-deep case. -/
namespace DiskCovering.N27.Lower.Classification.ActualPhaseNetwork

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def adjacency (i j : Label C D) : Bool :=
  decide (VoronoiAdjacent C.centers (site C D i) (site C D j))

def neighborLabels (i : Label C D) : Finset (Label C D) :=
  Finset.univ.filter fun j => adjacency C D i j = true

theorem neighborLabels_image (ha : C.outsideBlock.card = 0) (i : Label C D) :
    (neighborLabels C D i).image (site C D) = neighbors C.centers (site C D i) := by
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact mem_neighbors.mpr (of_decide_eq_true (Finset.mem_filter.mp hj).2)
  · intro hv
    obtain ⟨j, rfl⟩ := site_surjective C D ha v
    refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (mem_neighbors.mp hv)⟩

theorem degree_exact (ha : C.outsideBlock.card = 0) (i : Label C D) :
    (neighborLabels C D i).card = (neighbors C.centers (site C D i)).card := by
  rw [← neighborLabels_image C D ha i,
    Finset.card_image_of_injective _ (site_injective C D)]

theorem nonowner_degree_ge_four (ha : C.outsideBlock.card = 0)
    (i : Label C D) (hi : site C D i ∉ C.owners) :
    4 ≤ (neighborLabels C D i).card := by
  rw [degree_exact C D ha]
  exact interior_degree_at_least_four C.prepared.normalizedCover C.prepared.private_points _ hi

theorem no_adjacent_nonowner_four_four (ha : C.outsideBlock.card = 0)
    (i j : Label C D) (hi : site C D i ∉ C.owners) (hj : site C D j ∉ C.owners)
    (hij : adjacency C D i j = true)
    (hdi : (neighborLabels C D i).card = 4) (hdj : (neighborLabels C D j).card = 4) : False := by
  rw [degree_exact C D ha] at hdi hdj
  exact C.no_adjacent_nonowner_degree_four hi hj (of_decide_eq_true hij) hdi hdj

/-- A retained true three-clique has its original common Voronoi witness. -/
theorem triangle_is_original_face (i j k : Label C D)
    (hij : adjacency C D i j = true) (hjk : adjacency C D j k = true)
    (hki : adjacency C D k i = true) :
    ∃ f : C.Face, f.val = {site C D i, site C D j, site C D k} ∧
      ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius ^ 2 := by
  let f := C.cliqueFace (of_decide_eq_true hij) (of_decide_eq_true hjk) (of_decide_eq_true hki)
  exact ⟨f, C.cliqueFace_labels _ _ _, fun _ hv => C.faceWitness_rods _ hv⟩

end
end DiskCovering.N27.Lower.Classification.ActualPhaseNetwork
