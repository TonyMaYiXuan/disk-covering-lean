module

public import DiskCovering.N28.Lower.Classification.ActualRim

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Central27
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Classification.ActualCentral
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d}

/-- The original central patch, its true shell, and every attachment are
counted at the smaller radius of the submitted private cover. -/
structure Counts (A : Frame d σ C) : Prop where
  interior : (interiorSites d).card + C.count=27
  partition : (interiorSites d \ originalBlock A.root).card+(originalBlock A.root).card+C.count=27
  attachments : interiorSites d \ originalBlock A.root ⊆ shellSites d
  layers : (deepSites d).card + A.rim.size = (originalBlock A.root).card
  euler : (Geometry.CentralPatch.CentralPatchEuler.edges d (originalBlock A.root)).card + A.rim.size + 3 =
    3*(originalBlock A.root).card

theorem counts (A : Frame d σ C) : Counts A := by
  classical
  have hi := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card] at hi
  have hpart := Finset.card_sdiff_add_card_eq_card (originalBlock_subset A.root)
  have deep : originalBlock A.root \ shellSites d = deepSites d := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hq,hs⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root hq,hs⟩
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨A.deep hx,(Finset.mem_sdiff.mp hx).2⟩
  have sub : interiorSites d \ originalBlock A.root ⊆ shellSites d := by
    intro x hx
    by_contra hn
    exact (Finset.mem_sdiff.mp hx).2 (A.deep (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,hn⟩))
  have h := Finset.card_sdiff_add_card_inter (originalBlock A.root) (shellSites d)
  rw [deep,← A.rim.size_eq_shell_card] at h
  have eu := Geometry.CentralPatch.CentralPatchEuler.euler_card A.diagram.normalized A.root A.deep
  have fa := A.faces
  exact ⟨by omega,by omega,sub,h,by omega⟩

theorem attachments16 (A : Frame d σ C) (h16 : C.count=16) :
    ((originalBlock A.root).card=10 ∧ (interiorSites d \ originalBlock A.root).card=1) ∨
    (originalBlock A.root=interiorSites d ∧ (originalBlock A.root).card=11) := by
  have h := counts A
  have hsum := h.partition
  have hI := h.interior
  have hten := A.ten
  by_cases h10 : (originalBlock A.root).card=10
  · exact Or.inl ⟨h10,by omega⟩
  · exact Or.inr ⟨Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega),by omega⟩

end
end DiskCovering.N28.Lower.Minimality.Central27
