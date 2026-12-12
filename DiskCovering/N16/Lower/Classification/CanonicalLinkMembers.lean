module

public import DiskCovering.N16.Lower.Classification.CanonicalFaceBinding
public import DiskCovering.N16.Lower.Classification.FaceReindex
public import DiskCovering.N16.Lower.Classification.AlignedSites

@[expose] public section

/-! Map actual neighbor membership and incident face identities to the
anchor-aligned canonical center and face lists. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem CyclicBoundaryOwnerWalk.canonical_pair_incidence_reindex
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v j : Fin 16) :
    (∃ f ∈ canonicalFaces (fun i => normalizedCoverCenters model (e i)),
      v.val ∈ faceVertices f ∧ j.val ∈ faceVertices f) ↔
      ∃ s ∈ voronoiFaces centers, e v ∈ s ∧ e j ∈ s := by
  classical
  let c := fun i => normalizedCoverCenters model (e i)
  let turn := -(model.entryTurn ⟨0, by
    have h := model.ownerEntrySequence_length_ge_eleven; omega⟩)
  have hdata := model.reindexed_normalized_data e hnoThree hnoFour hnoBoundary
  have hnThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (c i) (c j) (c k) ≠ 0 := by
    intro i j k hij hjk hik
    exact hdata.2.2.2.no_three i j k hij hjk hik
  have hfaces (s : Finset (Fin 16)) :
      s ∈ voronoiFaces c ↔ s.map e.toEmbedding ∈ voronoiFaces centers := by
    change s ∈ voronoiFaces (fun i => rotatePoint turn (centers (e i))) ↔ _
    exact voronoiFaces_rotate_reindex_iff centers turn e s
  constructor
  · rintro ⟨f, hf, hv, hj⟩
    have hactual := (canonicalFaces_complete c f).mp hf
    have hb := actualFace_bounds hactual
    have hs := actualFace_sites_mem hactual
    have hsv := (rowSites_mem_iff f (by omega) (by omega) hb.2.2 v).mpr hv
    have hsj := (rowSites_mem_iff f (by omega) (by omega) hb.2.2 j).mpr hj
    refine ⟨(rowSites f).map e.toEmbedding, (hfaces _).mp hs, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨v, hsv, rfl⟩
    · exact Finset.mem_map.mpr ⟨j, hsj, rfl⟩
  · rintro ⟨raw, hraw, hv, hj⟩
    let s := raw.map e.symm.toEmbedding
    have hback : s.map e.toEmbedding = raw := by
      ext x
      simp [s]
    have hs : s ∈ voronoiFaces c := (hfaces s).mpr (by simpa [hback] using hraw)
    have hsv : v ∈ s := Finset.mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩
    have hsj : j ∈ s := Finset.mem_map.mpr ⟨e j, hj, e.symm_apply_apply j⟩
    have hrow : s ∈ (canonicalFaces c).toFinset.image rowSites := by
      rw [canonicalFaces_to_voronoi hnThree]
      exact hs
    obtain ⟨f, hf, hfs⟩ := Finset.mem_image.mp hrow
    have hf' : f ∈ canonicalFaces c := List.mem_toFinset.mp hf
    have hb := actualFace_bounds ((canonicalFaces_complete c f).mp hf')
    have hfsv : v ∈ rowSites f := by rw [hfs]; exact hsv
    have hfsj : j ∈ rowSites f := by rw [hfs]; exact hsj
    exact ⟨f, hf', (rowSites_mem_iff f (by omega) (by omega) hb.2.2 v).mp hfsv,
      (rowSites_mem_iff f (by omega) (by omega) hb.2.2 j).mp hfsj⟩

/-- A complete raw neighbor list yields the exact `link_members` predicate
after mapping each neighbor by the same site equivalence. -/
theorem CyclicBoundaryOwnerWalk.canonical_link_members_reindex
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v : Fin 16) (R : Fin 16 → Prop) (xs : List {w : Fin 16 // R w})
    (hxs : ∀ x, x ∈ xs)
    (hR : ∀ w, R w ↔ w ≠ e v ∧ ∃ s ∈ voronoiFaces centers, e v ∈ s ∧ w ∈ s)
    (j : Fin 16) :
    j ∈ xs.map (fun x => e.symm x.val) ↔ j ≠ v ∧
      ∃ f ∈ canonicalFaces (fun i => normalizedCoverCenters model (e i)),
        v.val ∈ faceVertices f ∧ j.val ∈ faceVertices f := by
  have hfaces := model.canonical_pair_incidence_reindex e hnoThree hnoFour hnoBoundary v j
  constructor
  · intro hj
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hj
    have hxval : x.val = e j := by
      have he := congrArg e hx
      simpa using he
    have hneighbor : R (e j) := by rw [←hxval]; exact x.prop
    obtain ⟨hne, hfacesRaw⟩ := (hR (e j)).mp hneighbor
    exact ⟨fun h => hne (congrArg e h), hfaces.mpr hfacesRaw⟩
  · rintro ⟨hne, hface⟩
    have hneighbor : R (e j) := (hR (e j)).mpr ⟨e.injective.ne hne, hfaces.mp hface⟩
    let x : {w : Fin 16 // R w} := ⟨e j, hneighbor⟩
    exact List.mem_map.mpr ⟨x, hxs x, by simp [x]⟩

end
end DiskCovering.N16.Lower.Classification
