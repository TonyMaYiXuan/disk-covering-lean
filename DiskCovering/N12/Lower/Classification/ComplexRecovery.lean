module

public import DiskCovering.N12.Lower.Classification.ComplexTable
public import DiskCovering.N12.Lower.Classification.LegalComplex
public import DiskCovering.N12.Lower.Classification.InteriorRecovery

@[expose] public section

/-! Recovery of a complete labelled complex from its literal face sets.
The finite image forgets only face-index order.  In particular it determines
every edge of the intrinsic skeleton, and a nodup sorted face table is
recovered up to permutation. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open scoped Classical
noncomputable section

namespace ComplexRecovery

variable {B I : ℕ} {F G : Type*}
  (s : F → Finset (Fin (B+I))) (hs : ∀ f, (s f).card = 3)
  (t : G → Finset (Fin (B+I))) (ht : ∀ g, (t g).card = 3)

theorem row_eq_iff (f : F) (g : G) :
    DiskCovering.N12.Lower.Classification.ComplexTable.row s hs f = DiskCovering.N12.Lower.Classification.ComplexTable.row t ht g ↔ s f = t g := by
  constructor
  · intro he
    ext v
    rw [← DiskCovering.N12.Lower.Classification.ComplexTable.row_contains s hs f v,
      ← DiskCovering.N12.Lower.Classification.ComplexTable.row_contains t ht g v,he]
  · intro he
    simp only [DiskCovering.N12.Lower.Classification.ComplexTable.row,DiskCovering.N12.Lower.Classification.ComplexTable.labels,he]

variable [Fintype F] [Fintype G]

theorem row_mem (f : F) : DiskCovering.N12.Lower.Classification.ComplexTable.row s hs f ∈ DiskCovering.N12.Lower.Classification.ComplexTable.rows s hs := by
  apply List.mem_iff_get.mpr
  refine ⟨(DiskCovering.N12.Lower.Classification.ComplexTable.slot s hs).symm f,?_⟩
  rw [DiskCovering.N12.Lower.Classification.ComplexTable.rows_get,Equiv.apply_symm_apply]

theorem face_image_subset_of_rows_subset
    (hp : DiskCovering.N12.Lower.Classification.ComplexTable.rows s hs ⊆ DiskCovering.N12.Lower.Classification.ComplexTable.rows t ht) :
    Finset.univ.image s ⊆ Finset.univ.image t := by
  intro a ha
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (hp (row_mem s hs f))
  rw [DiskCovering.N12.Lower.Classification.ComplexTable.rows_get] at hk
  exact Finset.mem_image.mpr ⟨DiskCovering.N12.Lower.Classification.ComplexTable.slot t ht k,Finset.mem_univ _,
    (row_eq_iff t ht s hs _ _).mp hk⟩

theorem face_image_eq_of_rows_perm
    (hp : (DiskCovering.N12.Lower.Classification.ComplexTable.rows s hs).Perm (DiskCovering.N12.Lower.Classification.ComplexTable.rows t ht)) :
    Finset.univ.image s = Finset.univ.image t := by
  apply Finset.Subset.antisymm
  · exact face_image_subset_of_rows_subset s hs t ht hp.subset
  · exact face_image_subset_of_rows_subset t ht s hs hp.symm.subset

theorem rows_subset_of_face_image_subset
    (he : Finset.univ.image s ⊆ Finset.univ.image t) :
    DiskCovering.N12.Lower.Classification.ComplexTable.rows s hs ⊆ DiskCovering.N12.Lower.Classification.ComplexTable.rows t ht := by
  intro a ha
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp ha
  rw [DiskCovering.N12.Lower.Classification.ComplexTable.rows_get] at hk
  have hm : s (DiskCovering.N12.Lower.Classification.ComplexTable.slot s hs k) ∈ Finset.univ.image t :=
    he (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hm
  have hr := (row_eq_iff t ht s hs g (DiskCovering.N12.Lower.Classification.ComplexTable.slot s hs k)).mpr hg
  rw [← hk,← hr]
  exact row_mem t ht g

theorem rows_perm_of_face_image_eq (his : Function.Injective s)
    (hit : Function.Injective t)
    (he : Finset.univ.image s = Finset.univ.image t) :
    (DiskCovering.N12.Lower.Classification.ComplexTable.rows s hs).Perm (DiskCovering.N12.Lower.Classification.ComplexTable.rows t ht) := by
  apply (List.perm_ext_iff_of_nodup
    (DiskCovering.N12.Lower.Classification.ComplexTable.rows_nodup s hs his) (DiskCovering.N12.Lower.Classification.ComplexTable.rows_nodup t ht hit)).mpr
  intro a
  exact ⟨fun ha => rows_subset_of_face_image_subset s hs t ht he.le ha,
    fun ha => rows_subset_of_face_image_subset t ht s hs he.symm.le ha⟩

end ComplexRecovery

namespace LegalDisk
open DiskCovering.Geometry.Basic (length)
variable {B I : ℕ} {fs gs : List DiskCovering.N12.Lower.Energy.Metric.Face}
  (hf : LegalDisk B I fs) (hg : LegalDisk B I gs)

theorem faceSystem_eq_of_row_eq (k : Fin fs.length) (l : Fin gs.length)
    (he : fs.get k = gs.get l) : hf.faceSystem k = hg.faceSystem l := by
  ext v
  rw [hf.faceSystem_mem,hg.faceSystem_mem]
  simp only [containsVertex,he]

theorem row_eq_of_faceSystem_eq (k : Fin fs.length) (l : Fin gs.length)
    (he : hf.faceSystem k = hg.faceSystem l) : fs.get k = gs.get l := by
  have hk := hf.sorted_faces _ (List.get_mem fs k)
  have hl := hg.sorted_faces _ (List.get_mem gs l)
  apply sorted_face_eq_of_vertices ⟨hk.1,hk.2.1⟩ ⟨hl.1,hl.2.1⟩
  ext n
  by_cases hn : n < B+I
  · have hm := Finset.ext_iff.mp he (⟨n,hn⟩ : Fin (B+I))
    simpa only [hf.faceSystem_mem,hg.faceSystem_mem,containsVertex] using hm
  · have hnf : n ∉ faceVertices (fs.get k) := fun hm => hn (hf.contains_lt k n hm)
    have hng : n ∉ faceVertices (gs.get l) := fun hm => hn (hg.contains_lt l n hm)
    simp only [hnf,hng]

theorem faceSystem_image_subset_of_faces_subset (hp : fs ⊆ gs) :
    Finset.univ.image hf.faceSystem ⊆ Finset.univ.image hg.faceSystem := by
  intro a ha
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp (hp (List.get_mem fs k))
  exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,
    hg.faceSystem_eq_of_row_eq hf l k hl⟩

theorem faceSystem_image_eq_of_faces_perm (hp : fs.Perm gs) :
    Finset.univ.image hf.faceSystem = Finset.univ.image hg.faceSystem :=
  Finset.Subset.antisymm (hf.faceSystem_image_subset_of_faces_subset hg hp.subset)
    (hg.faceSystem_image_subset_of_faces_subset hf hp.symm.subset)

theorem faces_subset_of_faceSystem_image_subset
    (he : Finset.univ.image hf.faceSystem ⊆ Finset.univ.image hg.faceSystem) :
    fs ⊆ gs := by
  intro a ha
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp ha
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp
    (he (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
  have hr := hg.row_eq_of_faceSystem_eq hf l k hl
  apply List.mem_iff_get.mpr
  exact ⟨l,hr.trans hk⟩

theorem faces_perm_of_faceSystem_image_eq
    (he : Finset.univ.image hf.faceSystem = Finset.univ.image hg.faceSystem) :
    fs.Perm gs := by
  apply (List.perm_ext_iff_of_nodup hf.nodup hg.nodup).mpr
  intro a
  exact ⟨fun ha => hf.faces_subset_of_faceSystem_image_subset hg he.le ha,
    fun ha => hg.faces_subset_of_faceSystem_image_subset hf he.symm.le ha⟩

end LegalDisk
end
end DiskCovering.N12.Lower.Classification

namespace DiskCovering.N12.Lower.Classification.FiniteComplexGlue
open DiskCovering.N12.Lower.Geometry.FiniteComplexGlue (SiteAdj)
open scoped Classical
noncomputable section
variable {V F G : Type*} [DecidableEq V] [Fintype F] [Fintype G]
  (s : F → Finset V) (t : G → Finset V)

theorem siteAdj_of_face_image_subset
    (he : Finset.univ.image s ⊆ Finset.univ.image t) {u v : V}
    (huv : SiteAdj s u v) : SiteAdj t u v := by
  obtain ⟨hne,f,hu,hv⟩ := huv
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp
    (he (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩))
  exact ⟨hne,g,hg.symm ▸ hu,hg.symm ▸ hv⟩

theorem siteGraph_eq_of_face_image_eq
    (he : Finset.univ.image s = Finset.univ.image t) : DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s = DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph t := by
  ext u v
  exact ⟨siteAdj_of_face_image_subset s t he.le,
    siteAdj_of_face_image_subset t s he.symm.le⟩

end
end DiskCovering.N12.Lower.Classification.FiniteComplexGlue
