module

public import DiskCovering.N14.Lower.Classification.StrictCover
public import DiskCovering.N14.Lower.Geometry.ActualPairSupport
public import DiskCovering.N14.Lower.Geometry.RadonFour

@[expose] public section

/-! The inner carrier and each boundary-edge guard are subsets of the same
complete real face set.  The second face across an inner edge is obtained
from its actual compact shared Voronoi segment. -/

namespace DiskCovering.N14.Lower.Classification

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

namespace ActualBoundaryData

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def IsInnerFace (f : D.prepared.toPreparedCover.Face) : Prop :=
  ∀ i ∈ f.val, i ∉ D.prepared.toPreparedCover.boundaryOwners

def innerFaces : Finset D.prepared.toPreparedCover.Face := by
  classical
  exact Finset.univ.filter D.IsInnerFace

theorem mem_innerFaces (f : D.prepared.toPreparedCover.Face) :
    f ∈ D.innerFaces ↔ D.IsInnerFace f := by
  classical
  simp only [innerFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem innerFaces_nonempty (hρ : ρ < radiusMajorant) : D.innerFaces.Nonempty := by
  obtain ⟨f, hf⟩ := DiskCovering.Geometry.CentralPatch.AffineCarrier.inner_face_exists D.prepared.toPreparedCover
    (hρ.trans radiusMajorant_lt_one_third)
  exact ⟨f, (D.mem_innerFaces f).2 hf⟩

/-- A carrier boundary edge means exactly one inner face contains that pair.
Its other *actual* face has a boundary owner and supplies all three common-
witness rods. No guard is chosen by a nearest-center surrogate. -/
theorem boundary_edge_guard
    (f : D.prepared.toPreparedCover.Face) (hf : D.IsInnerFace f)
    {i j : Fin D.prepared.m} (hij : i ≠ j)
    (hif : i ∈ f.val) (hjf : j ∈ f.val)
    (hone : ∀ g : D.prepared.toPreparedCover.Face,
      D.IsInnerFace g → i ∈ g.val → j ∈ g.val → g = f) :
    ∃ (guard : Fin D.boundaryCount) (g : D.prepared.toPreparedCover.Face),
      g ≠ f ∧ g.val = {i, j, D.cycle.owner guard} ∧
      sqDist (D.prepared.toPreparedCover.faceWitness g) (D.prepared.center i) ≤ ρ ^ 2 ∧
      sqDist (D.prepared.toPreparedCover.faceWitness g) (D.prepared.center j) ≤ ρ ^ 2 ∧
      sqDist (D.prepared.toPreparedCover.faceWitness g)
        (D.prepared.center (D.cycle.owner guard)) ≤ ρ ^ 2 := by
  classical
  obtain ⟨g, hgf, hig, hjg⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.other_face_of_inner
    D.prepared.toPreparedCover f hij hif hjf (hf i hif)
  obtain ⟨k, hkg, hki, hkj⟩ := face_exists_third_label g i j
  have hg : g.val = {i, j, k} :=
    g.eq_three_members hij hki.symm hkj.symm hig hjg hkg
  have hkouter : k ∈ D.prepared.toPreparedCover.boundaryOwners := by
    by_contra hk
    apply hgf
    apply hone g ?_ hig hjg
    intro l hl
    rw [hg] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with hli | hlj | hlk
    · exact hli.symm ▸ hf i hif
    · exact hlj.symm ▸ hf j hjf
    · exact hlk.symm ▸ hk
  obtain ⟨guard, hguard⟩ := (D.cycle.owner_range k).1 hkouter
  refine ⟨guard, g, hgf, ?_, D.actual_face_rods g hig, D.actual_face_rods g hjg, ?_⟩
  · rw [hguard]
    exact hg
  · rw [hguard]
    exact D.actual_face_rods g hkg

end ActualBoundaryData

end
end DiskCovering.N14.Lower.Classification
