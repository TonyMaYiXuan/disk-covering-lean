module

public import DiskCovering.N18.Lower.Classification.KernelPhysicalLabeling

@[expose] public section

/-!
The literal face-table round trip used by actual annulus extraction.
Set equality alone is insufficient: the hypotheses below also retain
three distinct entries in each row and uniqueness of the whole face list.
Consequently normalization neither deletes an entry nor merges two faces.
-/

namespace DiskCovering.N18.Lower.Classification.Census

theorem faceCode_sets_perm (fs : Faces) :
    ((faceCode fs).map List.toFinset).Perm (fs.map List.toFinset) := by
  have h := (faceCode_perm_sortFaces fs).map List.toFinset
  simpa only [List.map_map,Function.comp_def,sortFace_toFinset] using h

theorem faceCode_rows_nodup {fs : Faces}
    (hrow : ∀ f∈fs, f.Nodup) {f : Face} (hf : f∈faceCode fs) : f.Nodup := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ((faceCode_perm_sortFaces fs).mem_iff.mp hf)
  exact (sortFace_perm g).symm.nodup (hrow g hg)

theorem finiteFaceTable_roundtrip_sorted (fs : Faces)
    (hsorted : List.Pairwise FaceLE fs)
    (hrowsorted : ∀ f∈fs, List.Pairwise (·≤·) f)
    (hrow : ∀ f∈fs, f.Nodup)
    (hfaces : (fs.map List.toFinset).Nodup) :
    finiteFaceTable (tableSets fs)=fs := by
  have hn : fs.Nodup := List.Nodup.of_map List.toFinset hfaces
  have hsort (f : Face) (hf : f∈fs) : f.toFinset.sort (·≤·)=f :=
    (List.toFinset_sort (·≤·) (hrow f hf)).2 (hrowsorted f hf)
  have hset : (tableSets fs).image (fun f => f.sort (·≤·))=fs.toFinset := by
    ext f
    constructor
    · intro hf
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hs
      have hg' : g∈fs := List.mem_toFinset.mp hg
      rw [hsort g hg']
      exact hg
    · intro hf
      have hf' : f∈fs := List.mem_toFinset.mp hf
      exact Finset.mem_image.mpr ⟨f.toFinset,
        Finset.mem_image.mpr ⟨f,hf,rfl⟩,hsort f hf'⟩
  unfold finiteFaceTable
  rw [hset]
  exact (List.toFinset_sort FaceLE hn).2 hsorted

/-- Full canonical equality, not just equality of underlying face sets. -/
theorem literal_face_table_roundtrip (fs : Faces)
    (hrow : ∀ f∈fs, f.Nodup)
    (hfaces : (fs.map List.toFinset).Nodup) :
    finiteFaceTable (tableSets (faceCode fs))=faceCode fs := by
  apply finiteFaceTable_roundtrip_sorted (faceCode fs) (faceCode_sorted fs)
  · intro f hf
    exact faceCode_rows_sorted hf
  · intro f hf
    exact faceCode_rows_nodup hrow hf
  · exact (faceCode_sets_perm fs).symm.nodup hfaces

theorem finiteFaceTable_faceCode (fs : Faces)
    (hrow : ∀ f∈fs, f.Nodup)
    (hfaces : (fs.map List.toFinset).Nodup) :
    finiteFaceTable (tableSets (faceCode fs))=faceCode fs :=
  literal_face_table_roundtrip fs hrow hfaces

end DiskCovering.N18.Lower.Classification.Census
