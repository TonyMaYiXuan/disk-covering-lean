module

public import DiskCovering.N16.Lower.Classification.AlignedRawOwners
public import DiskCovering.N16.Lower.Classification.CanonicalFaceBinding
public import DiskCovering.N16.Lower.Classification.FaceReindex
public import DiskCovering.N16.Lower.Classification.BoundaryAngleWeight

@[expose] public section

/-! Canonical internal face rows are exactly the original actual III faces,
transported through the anchor-aligned site bijection. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem CyclicBoundaryOwnerWalk.canonicalRow_internal_iff_raw
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i)
    {f : Face} (hf : ActualFace (fun i => normalizedCoverCenters model (e i)) f) :
    internalFace model.ownerEntrySequence.length f = true ↔
      ∀ i ∈ rowSites f, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (e i) q := by
  classical
  let B := model.ownerEntrySequence.length
  have hb := actualFace_bounds hf
  have h0 : f.1 < 16 := by omega
  have h1 : f.2.1 < 16 := by omega
  have h2 : f.2.2 < 16 := hb.2.2
  have hsite (i : Fin 16) : i ∈ rowSites f ↔ i.val ∈ faceVertices f :=
    rowSites_mem_iff f h0 h1 h2 i
  constructor
  · intro hinner i hi hcontact
    have hidx := (model.raw_boundary_owner_iff_aligned e hnoBoundary hB hfirst i).mp hcontact
    have hm : i.val = f.1 ∨ i.val = f.2.1 ∨ i.val = f.2.2 := by
      simpa [faceVertices] using (hsite i).mp hi
    have hbounds : B ≤ f.1 ∧ B ≤ f.2.1 ∧ B ≤ f.2.2 := by
      simpa [internalFace, B] using hinner
    omega
  · intro hinner
    have hbound (i : Fin 16) (hi : i ∈ rowSites f) : B ≤ i.val := by
      by_contra h
      have hlt : i.val < B := by omega
      exact hinner i hi ((model.raw_boundary_owner_iff_aligned e hnoBoundary hB hfirst i).mpr hlt)
    let a : Fin 16 := ⟨f.1, h0⟩
    let b : Fin 16 := ⟨f.2.1, h1⟩
    let c : Fin 16 := ⟨f.2.2, h2⟩
    have ha : a ∈ rowSites f := (hsite a).mpr (by simp [faceVertices, a])
    have hb' : b ∈ rowSites f := (hsite b).mpr (by simp [faceVertices, b])
    have hc : c ∈ rowSites f := (hsite c).mpr (by simp [faceVertices, c])
    have hh : B ≤ f.1 ∧ B ≤ f.2.1 ∧ B ≤ f.2.2 :=
      ⟨hbound a ha, hbound b hb', hbound c hc⟩
    simpa [internalFace, B] using hh

theorem CyclicBoundaryOwnerWalk.canonical_inner_faces_reindex
    {r : ℝ} {centers : Fin 16 → Point}
    (model : CyclicBoundaryOwnerWalk 16 r centers) (e : Fin 16 ≃ Fin 16)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hB : model.ownerEntrySequence.length ≤ 16)
    (hfirst : ∀ i : Fin model.ownerEntrySequence.length,
      normalizedCoverCenters model (e ⟨i.val, lt_of_lt_of_le i.isLt hB⟩) = model.anchorOwner i) :
    (((canonicalFaces (fun i => normalizedCoverCenters model (e i))).filter
        (internalFace model.ownerEntrySequence.length)).map faceVertices).toFinset =
      (innerVoronoiFaces centers).image
        (fun f => (f.val.map e.symm.toEmbedding).image Fin.val) := by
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
  ext vertices
  constructor
  · intro hv
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hf' : f ∈ canonicalFaces c ∧ internalFace model.ownerEntrySequence.length f = true := by
      simpa using (List.mem_filter.mp hf)
    have hactual := (canonicalFaces_complete c f).mp hf'.1
    have hb := actualFace_bounds hactual
    have hsites := actualFace_sites_mem hactual
    have hinner := (model.canonicalRow_internal_iff_raw e hnoBoundary hB hfirst hactual).mp hf'.2
    let raw := (rowSites f).map e.toEmbedding
    have hrawface : raw ∈ voronoiFaces centers := (hfaces _).mp hsites
    let g : VoronoiFace centers := ⟨raw, hrawface⟩
    have hg : g ∈ innerVoronoiFaces centers := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact hinner i hi
    have hback : raw.map e.symm.toEmbedding = rowSites f := by
      ext j
      simp [raw]
    refine Finset.mem_image.mpr ⟨g, hg, ?_⟩
    change (raw.map e.symm.toEmbedding).image Fin.val = faceVertices f
    rw [hback]
    exact rowSites_values f (by omega) (by omega) hb.2.2
  · intro hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    have hinner : ∀ i ∈ g.val, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers i q :=
      (Finset.mem_filter.mp hg).2
    let s := g.val.map e.symm.toEmbedding
    have hback : s.map e.toEmbedding = g.val := by
      ext j
      simp [s]
    have hs : s ∈ voronoiFaces c := (hfaces s).mpr (by simp [hback])
    have hrow : s ∈ (canonicalFaces c).toFinset.image rowSites := by
      rw [canonicalFaces_to_voronoi hnThree]
      exact hs
    obtain ⟨f, hf, hfs⟩ := Finset.mem_image.mp hrow
    have hf' : f ∈ canonicalFaces c := List.mem_toFinset.mp hf
    have hactual := (canonicalFaces_complete c f).mp hf'
    have hb := actualFace_bounds hactual
    have hrawinner : ∀ i ∈ rowSites f, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (e i) q := by
      intro i hi
      apply hinner (e i)
      rw [←hback]
      apply Finset.mem_map.mpr
      exact ⟨i, by simpa [hfs] using hi, rfl⟩
    have hint := (model.canonicalRow_internal_iff_raw e hnoBoundary hB hfirst hactual).mpr hrawinner
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨f, List.mem_filter.mpr ⟨hf', hint⟩, ?_⟩
    have hvalues := rowSites_values f (by omega) (by omega) hb.2.2
    rw [hfs] at hvalues
    exact hvalues.symm

end
end DiskCovering.N16.Lower.Classification
