module

public import DiskCovering.N16.Lower.Classification.CanonicalFaceBinding

@[expose] public section

/-! The face rows incident with a site have exactly the same vertex sets as
the actual Voronoi faces incident with that site. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem canonicalFaces_incident_vertices {centers : Fin 16 → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (v : Fin 16) :
    (((canonicalFaces centers).filter (fun f => decide (v.val ∈ faceVertices f))).map
      faceVertices).toFinset =
      ((voronoiFaces centers).filter (fun s => v ∈ s)).image (fun s => s.image Fin.val) := by
  classical
  ext vertices
  constructor
  · intro hv
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hf' : f ∈ canonicalFaces centers ∧ v.val ∈ faceVertices f := by
      simpa using (List.mem_filter.mp hf)
    have hbounds := actualFace_bounds ((canonicalFaces_complete centers f).mp hf'.1)
    have hface := actualFace_sites_mem ((canonicalFaces_complete centers f).mp hf'.1)
    have hmem : v ∈ rowSites f :=
      (rowSites_mem_iff f (by omega) (by omega) hbounds.2.2 v).mpr hf'.2
    refine Finset.mem_image.mpr ⟨rowSites f, Finset.mem_filter.mpr ⟨hface, hmem⟩, ?_⟩
    exact rowSites_values f (by omega) (by omega) hbounds.2.2
  · intro hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hsface, hsmem⟩ := Finset.mem_filter.mp hs
    have hrow : s ∈ (canonicalFaces centers).toFinset.image rowSites := by
      rw [canonicalFaces_to_voronoi hnoThree]
      exact hsface
    obtain ⟨f, hf, hsites⟩ := Finset.mem_image.mp hrow
    have hf' : f ∈ canonicalFaces centers := List.mem_toFinset.mp hf
    have hbounds := actualFace_bounds ((canonicalFaces_complete centers f).mp hf')
    have hmem : v.val ∈ faceVertices f := by
      apply (rowSites_mem_iff f (by omega) (by omega) hbounds.2.2 v).mp
      rw [hsites]
      exact hsmem
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨f, List.mem_filter.mpr ⟨hf', decide_eq_true hmem⟩, ?_⟩
    have hvalues := rowSites_values f (by omega) (by omega) hbounds.2.2
    rw [hsites] at hvalues
    exact hvalues.symm

end
end DiskCovering.N16.Lower.Classification
