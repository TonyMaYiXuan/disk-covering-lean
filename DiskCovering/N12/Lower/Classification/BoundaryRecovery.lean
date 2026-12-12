module

public import DiskCovering.N12.Lower.Classification.BoundaryChild
public import DiskCovering.N12.Lower.Classification.ComplexRecovery

@[expose] public section

/-! The two children retain every original face and every original label.
Recovery uses only the root label, the interior subset, and the two complete
child face sets. Thus it is independent of the component construction and
of the order chosen to enumerate faces. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Extend a finite label map to natural labels. The fallback is never
used for a face of the actual bounded child table. -/
def extendLabel {M N : ℕ} (e : Fin M → Fin N) (v : ℕ) : ℕ :=
  if hv : v<M then (e ⟨v,hv⟩).val else v

theorem extendLabel_fin {M N : ℕ} (e : Fin M → Fin N) (v : Fin M) :
    extendLabel e v.val=(e v).val := by simp [extendLabel,v.isLt]

def mappedFaceImage {M N : ℕ} (e : Fin M → Fin N) (fs : List Face) : Finset (Finset ℕ) :=
  fs.toFinset.image (fun f => (faceVertices f).image (extendLabel e))

def faceImage (fs : List Face) : Finset (Finset ℕ) := fs.toFinset.image faceVertices

theorem mappedFaceImage_perm {M N : ℕ} (e : Fin M → Fin N)
    {fs gs : List Face} (hp : fs.Perm gs) : mappedFaceImage e fs=mappedFaceImage e gs := by
  have ht : fs.toFinset = gs.toFinset := by
    ext f
    simpa only [List.mem_toFinset] using (show f ∈ fs ↔ f ∈ gs from hp.mem_iff)
  unfold mappedFaceImage
  rw [ht]

theorem complex_row_vertices {B I : ℕ} {F : Type*} [Fintype F]
    (s : F → Finset (Fin (B+I))) (hs : ∀ f, (s f).card=3) (f : F) :
    faceVertices (ComplexTable.row s hs f)=(s f).image Fin.val := by
  ext n
  constructor
  · intro hn
    have hsort := ComplexTable.row_sorted s hs f
    have hb : n<B+I := by
      simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton] at hn
      omega
    refine Finset.mem_image.mpr ⟨⟨n,hb⟩,?_,rfl⟩
    exact (ComplexTable.row_contains s hs f ⟨n,hb⟩).1 hn
  · intro hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    exact (ComplexTable.row_contains s hs f x).2 hx

theorem complex_row_mapped_vertices {B I N : ℕ} {F : Type*} [Fintype F]
    (s : F → Finset (Fin (B+I))) (hs : ∀ f, (s f).card=3)
    (e : Fin (B+I) → Fin N) (f : F) :
    (faceVertices (ComplexTable.row s hs f)).image (extendLabel e) =
      (s f).image (fun x => (e x).val) := by
  rw [complex_row_vertices,Finset.image_image]
  apply congrArg (fun g : Fin (B+I) → ℕ => (s f).image g)
  funext x
  exact extendLabel_fin e x

theorem complex_rows_mapped_image {B I N : ℕ} {F : Type*} [Fintype F]
    (s : F → Finset (Fin (B+I))) (hs : ∀ f, (s f).card=3)
    (e : Fin (B+I) → Fin N) :
    mappedFaceImage e (ComplexTable.rows s hs) =
      Finset.univ.image (fun f => (s f).image (fun x => (e x).val)) := by
  ext a
  constructor
  · intro ha
    obtain ⟨f,hf,hfa⟩ := Finset.mem_image.mp ha
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hf)
    refine Finset.mem_image.mpr ⟨ComplexTable.slot s hs k,Finset.mem_univ _,?_⟩
    rw [ComplexTable.rows_get] at hk
    rw [← complex_row_mapped_vertices s hs e, hk]
    exact hfa
  · intro ha
    obtain ⟨f,_,hfa⟩ := Finset.mem_image.mp ha
    refine Finset.mem_image.mpr ⟨ComplexTable.row s hs f,?_,?_⟩
    · exact List.mem_toFinset.mpr (ComplexRecovery.row_mem s hs f)
    · rw [complex_row_mapped_vertices]
      exact hfa

/-- Complete face sets determine a legal sorted face table up to the
irrelevant order of its rows. -/
theorem LegalDisk.faces_perm_of_faceImage_eq {B I : ℕ} {fs gs : List Face}
    (hf : LegalDisk B I fs) (hg : LegalDisk B I gs) (he : faceImage fs=faceImage gs) :
    fs.Perm gs := by
  have hsubset {as bs : List Face} (ha : LegalDisk B I as) (hb : LegalDisk B I bs)
      (hsub : faceImage as ⊆ faceImage bs) : as ⊆ bs := by
    intro f hfa
    have hm : faceVertices f ∈ faceImage bs :=
      hsub (Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hfa,rfl⟩)
    obtain ⟨g,hgb,hgf⟩ := Finset.mem_image.mp hm
    have hgb' := List.mem_toFinset.mp hgb
    have hsf := ha.sorted_faces f hfa
    have hsg := hb.sorted_faces g hgb'
    have hfg : g=f := sorted_face_eq_of_vertices ⟨hsg.1,hsg.2.1⟩ ⟨hsf.1,hsf.2.1⟩ hgf
    exact hfg ▸ hgb'
  apply (List.perm_ext_iff_of_nodup hf.nodup hg.nodup).2
  intro f
  exact ⟨fun h => hsubset hf hg he.le h,fun h => hsubset hg hf he.symm.le h⟩

namespace BoundaryRoot
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

def sideOldLabels (side : Bool) :
    Fin (r.sideBoundaryCount side+r.sideInteriorCount side) → Fin (B+I) :=
  fun x => r.sideCollapse side (r.sideLabelEquiv side x)

theorem sideOldLabels_left : r.sideOldLabels false=
    leftOldLabel B I r.vertex.val r.interiorPartition r.vertex_lt := by
  funext x
  exact r.leftLabelEquiv_collapse x

theorem sideOldLabels_right : r.sideOldLabels true=
    rightOldLabel B I r.vertex.val r.interiorPartition r.vertex_lt := by
  funext x
  exact r.rightLabelEquiv_collapse x

theorem child_face_restored (side : Bool) (f : r.SideFace side) :
    (r.childFaceSets side f).image (fun x => (r.sideOldLabels side x).val) =
      faceVertices (fs.get f.val) := by
  have hmap : (r.childFaceSets side f).image (fun x => (r.sideOldLabels side x).val) =
      (r.sideFaces side f).image (fun x => (r.sideCollapse side x).val) := by
    rw [childFaceSets,DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mappedFaces,Finset.map_eq_image,Finset.image_image]
    apply congrArg (fun g : r.SideVertex side → ℕ => (r.sideFaces side f).image g)
    funext x
    change (r.sideCollapse side ((r.sideLabelEquiv side)
      ((r.sideLabelEquiv side).symm x))).val = (r.sideCollapse side x).val
    rw [(r.sideLabelEquiv side).apply_symm_apply]
  rw [hmap]
  calc
    _ = ((r.sideFaces side f).image (r.sideCollapse side)).image Fin.val := by
      rw [Finset.image_image]
      rfl
    _ = _ := by
      rw [r.sideFaces_collapse_image]
      simp [DiskCovering.N12.Lower.Classification.LegalDisk.triangle,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,faceVertices]

theorem childRows_restored_image (side : Bool) :
    mappedFaceImage (r.sideOldLabels side) (r.childRows side) =
      (r.facePartition side).image (fun f => faceVertices (fs.get f)) := by
  rw [childRows,complex_rows_mapped_image]
  simp only [r.child_face_restored]
  ext a
  constructor
  · intro ha
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨f.val,f.property,hf⟩
  · intro ha
    obtain ⟨f,hf,hfa⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨⟨f,hf⟩,Finset.mem_univ _,hfa⟩

theorem childState_restored_image (side : Bool) :
    mappedFaceImage (r.sideOldLabels side) (r.childState side).faces =
      (r.facePartition side).image (fun f => faceVertices (fs.get f)) := by
  rw [mappedFaceImage_perm _ (r.childState_faces_perm side)]
  exact r.childRows_restored_image side

/-- Every original face occurs in one of the two restored child tables,
except the one root triangle, which is restored explicitly. -/
theorem restore_faceImage : faceImage fs =
    insert ({0,r.vertex.val,B-1} : Finset ℕ)
      (mappedFaceImage (r.sideOldLabels false) (r.childState false).faces ∪
        mappedFaceImage (r.sideOldLabels true) (r.childState true).faces) := by
  rw [r.childState_restored_image,r.childState_restored_image]
  have hroot : faceVertices (fs.get r.face)=({0,r.vertex.val,B-1}:Finset ℕ) := by
    rw [r.face_eq]
    rfl
  ext a
  constructor
  · intro ha
    obtain ⟨f,hf,hfa⟩ := Finset.mem_image.mp ha
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hf)
    by_cases hkr : k=r.face
    · apply Finset.mem_insert.mpr
      left
      rw [← hfa,← hk,hkr,hroot]
    · apply Finset.mem_insert.mpr
      right
      have hkm : k ∈ r.facePartition false ∪ r.facePartition true := by
        rw [r.facePartition_union,r.mem_remainingFaces]
        exact hkr
      rcases Finset.mem_union.mp hkm with hl | hr
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨k,hl,(congrArg faceVertices hk).trans hfa⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨k,hr,(congrArg faceVertices hk).trans hfa⟩))
  · intro ha
    rcases Finset.mem_insert.mp ha with ha | ha
    · refine Finset.mem_image.mpr ⟨fs.get r.face,List.mem_toFinset.mpr (List.get_mem _ _),?_⟩
      exact hroot.trans ha.symm
    · rcases Finset.mem_union.mp ha with ha | ha <;>
        obtain ⟨k,hk,hka⟩ := Finset.mem_image.mp ha <;>
        exact Finset.mem_image.mpr ⟨fs.get k,List.mem_toFinset.mpr (List.get_mem _ _),hka⟩

/-- This recovery expression depends only on finite output data, via the
fixed interior-subset enumerations, not on the original legal-disk proof. -/
theorem restore_pure_labels : faceImage fs =
    insert ({0,r.vertex.val,B-1} : Finset ℕ)
      (mappedFaceImage (leftOldLabel B I r.vertex.val r.interiorPartition r.vertex_lt)
          (r.childState false).faces ∪
        mappedFaceImage (rightOldLabel B I r.vertex.val r.interiorPartition r.vertex_lt)
          (r.childState true).faces) := by
  have h := r.restore_faceImage
  rw [r.sideOldLabels_left,r.sideOldLabels_right] at h
  exact h

end BoundaryRoot
end
end DiskCovering.N12.Lower.Classification
