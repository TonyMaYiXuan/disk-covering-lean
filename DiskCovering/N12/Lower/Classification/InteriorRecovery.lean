module

public import DiskCovering.N12.Lower.Classification.InteriorChild

@[expose] public section

/-!
# Interior deletion retains enough information to recover the parent

The inverse map applies the inverse site permutation to each remaining
face and restores the one root face.  The result is proved to be a
permutation of the entire original face list.  Consequently equal child
states and equal original interior labels give equal parent states.
-/

namespace DiskCovering.N12.Lower.Classification

open scoped Classical

noncomputable section

def renameLabel {M N : ℕ} (e : Fin M ≃ Fin N) (v : ℕ) : ℕ :=
  if hv : v < M then (e ⟨v,hv⟩).val else v

def renameFace {M N : ℕ} (e : Fin M ≃ Fin N) (f : DiskCovering.N12.Lower.Energy.Metric.Face) : DiskCovering.N12.Lower.Energy.Metric.Face :=
  sortedFace (renameLabel e f.a) (renameLabel e f.b) (renameLabel e f.c)

theorem renameLabel_of_lt {M N : ℕ} (e : Fin M ≃ Fin N) (v : Fin M) :
    renameLabel e v.val = (e v).val := by
  simp only [renameLabel,dite_eq_left v.is_lt]

theorem renameFace_members {M N : ℕ} (e : Fin M ≃ Fin N) (f : DiskCovering.N12.Lower.Energy.Metric.Face)
    (hf : f.a < M ∧ f.b < M ∧ f.c < M) (x : Fin N) :
    x.val ∈ faceVertices (renameFace e f) ↔
      (e.symm x).val ∈ faceVertices f := by
  have hm (v : ℕ) (hv : v < M) : x.val = renameLabel e v ↔ (e.symm x).val = v := by
    rw [show renameLabel e v = (e ⟨v,hv⟩).val from renameLabel_of_lt e ⟨v,hv⟩]
    constructor
    · intro hx
      have he : x = e ⟨v,hv⟩ := Fin.ext hx
      rw [he,Equiv.symm_apply_apply]
    · intro hx
      have he : e.symm x = ⟨v,hv⟩ := Fin.ext hx
      have hx' : x = e ⟨v,hv⟩ := by rw [← he,Equiv.apply_symm_apply]
      exact congrArg Fin.val hx'
  unfold renameFace
  rw [sortedFace_members]
  simp only [faceVertices,Finset.mem_insert,
    Finset.mem_singleton,hm _ hf.1,hm _ hf.2.1,hm _ hf.2.2]

theorem renameFace_sorted {M N : ℕ} (e : Fin M ≃ Fin N) (f : DiskCovering.N12.Lower.Energy.Metric.Face)
    (hf : f.a < f.b ∧ f.b < f.c ∧ f.c < M) :
    (renameFace e f).a < (renameFace e f).b ∧
    (renameFace e f).b < (renameFace e f).c ∧ (renameFace e f).c < N := by
  let a : Fin M := ⟨f.a,hf.1.trans (hf.2.1.trans hf.2.2)⟩
  let b : Fin M := ⟨f.b,hf.2.1.trans hf.2.2⟩
  let c : Fin M := ⟨f.c,hf.2.2⟩
  have he : renameFace e f = sortedFace (e a).val (e b).val (e c).val := by
    unfold renameFace
    rw [show renameLabel e f.a = (e a).val from renameLabel_of_lt e a,
      show renameLabel e f.b = (e b).val from renameLabel_of_lt e b,
      show renameLabel e f.c = (e c).val from renameLabel_of_lt e c]
  rw [he]
  apply sortedFace_strict (e a).is_lt (e b).is_lt (e c).is_lt
  · intro heq
    have hv := congrArg Fin.val (e.injective (Fin.ext heq))
    change f.a = f.b at hv
    omega
  · intro heq
    have hv := congrArg Fin.val (e.injective (Fin.ext heq))
    change f.b = f.c at hv
    omega
  · intro heq
    have hv := congrArg Fin.val (e.injective (Fin.ext heq))
    change f.a = f.c at hv
    omega

theorem sorted_face_eq_of_vertices {f g : DiskCovering.N12.Lower.Energy.Metric.Face}
    (hf : f.a < f.b ∧ f.b < f.c) (hg : g.a < g.b ∧ g.b < g.c)
    (heq : faceVertices f = faceVertices g) : f = g := by
  have ha : f.a ∈ faceVertices g := by rw [← heq]; simp [faceVertices]
  have hb : f.b ∈ faceVertices g := by rw [← heq]; simp [faceVertices]
  have hc : f.c ∈ faceVertices g := by rw [← heq]; simp [faceVertices]
  have hd : g.a ∈ faceVertices f := by rw [heq]; simp [faceVertices]
  have he : g.b ∈ faceVertices f := by rw [heq]; simp [faceVertices]
  have hh : g.c ∈ faceVertices f := by rw [heq]; simp [faceVertices]
  simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton] at ha hb hc hd he hh
  have h0 : f.a = g.a := by omega
  have h1 : f.b = g.b := by omega
  have h2 : f.c = g.c := by omega
  cases f
  cases g
  simp only [DiskCovering.N12.Lower.Energy.Metric.Face.mk.injEq]
  exact ⟨h0,h1,h2⟩

theorem renameFace_inverse {M N : ℕ} (e : Fin M ≃ Fin N) (f : DiskCovering.N12.Lower.Energy.Metric.Face)
    (hf : f.a < f.b ∧ f.b < f.c ∧ f.c < M) :
    renameFace e.symm (renameFace e f) = f := by
  have hs := renameFace_sorted e f hf
  have ht := renameFace_sorted e.symm (renameFace e f) hs
  apply sorted_face_eq_of_vertices ⟨ht.1,ht.2.1⟩ ⟨hf.1,hf.2.1⟩
  ext v
  by_cases hv : v < M
  · have h1 := renameFace_members e.symm (renameFace e f)
      ⟨hs.1.trans (hs.2.1.trans hs.2.2),hs.2.1.trans hs.2.2,hs.2.2⟩ ⟨v,hv⟩
    have h2 := renameFace_members e f
      ⟨hf.1.trans (hf.2.1.trans hf.2.2),hf.2.1.trans hf.2.2,hf.2.2⟩ (e ⟨v,hv⟩)
    simpa only [Equiv.symm_symm,Equiv.symm_apply_apply] using h1.trans h2
  · have hl : v ∉ faceVertices (renameFace e.symm (renameFace e f)) := by
      simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton]
      omega
    have hr : v ∉ faceVertices f := by
      simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton]
      omega
    simp only [hl,hr]

namespace InteriorRoot

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {h : LegalDisk B I fs}
  (r : InteriorRoot h)

theorem childRow_eq_rename (k : r.RemainingFace) :
    r.childRow k = renameFace r.newLabels.symm (fs.get k.val) := by
  have hk := h.sorted_faces (fs.get k.val) (List.get_mem fs k.val)
  have ha := hk.1.trans (hk.2.1.trans hk.2.2)
  have hb := hk.2.1.trans hk.2.2
  simp only [childRow,DiskCovering.N12.Lower.Classification.LegalDisk.triangle,renameFace,renameLabel,
    dite_eq_left ha,dite_eq_left hb,dite_eq_left hk.2.2]

theorem restore_childRow (k : r.RemainingFace) :
    renameFace r.newLabels (r.childRow k) = fs.get k.val := by
  rw [r.childRow_eq_rename]
  simpa only [Equiv.symm_symm] using renameFace_inverse r.newLabels.symm (fs.get k.val)
    (h.sorted_faces (fs.get k.val) (List.get_mem fs k.val))

def restoredFaces : List DiskCovering.N12.Lower.Energy.Metric.Face :=
  List.ofFn (fun k : Fin (Fintype.card r.RemainingFace) => fs.get (r.childEnum k).val)

theorem restore_map : r.childFaces.map (renameFace r.newLabels) = r.restoredFaces := by
  unfold childFaces restoredFaces
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  exact r.restore_childRow (r.childEnum k)

theorem restored_nodup : r.restoredFaces.Nodup := by
  apply List.nodup_ofFn.mpr
  exact (List.nodup_iff_injective_get.mp h.nodup).comp
    (Subtype.val_injective.comp r.childEnum.injective)

theorem root_not_restored : fs.get r.face ∉ r.restoredFaces := by
  intro hm
  obtain ⟨k,hk⟩ := List.mem_ofFn.mp hm
  have he := (List.nodup_iff_injective_get.mp h.nodup) hk
  exact (r.childEnum k).property he

/-- An explicit inverse on every actual child: inverse-label every face
and put back the unique root triangle. -/
theorem restore_perm : fs.Perm
    (⟨0,B-1,r.vertex.val⟩ :: r.childFaces.map (renameFace r.newLabels)) := by
  rw [r.restore_map,← r.face_eq]
  apply (List.perm_ext_iff_of_nodup h.nodup
    (List.nodup_cons.mpr ⟨r.root_not_restored,r.restored_nodup⟩)).2
  intro f
  constructor
  · intro hf
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hf
    by_cases hkr : k = r.face
    · exact List.mem_cons.mpr (Or.inl (hk.symm.trans (congrArg (fs.get) hkr)))
    · apply List.mem_cons.mpr
      right
      apply List.mem_ofFn.mpr
      refine ⟨r.childEnum.symm ⟨k,hkr⟩,?_⟩
      simpa only [Equiv.apply_symm_apply] using hk
  · intro hf
    rcases List.mem_cons.mp hf with hf | hf
    · rw [hf]
      exact List.get_mem fs r.face
    · obtain ⟨k,hk⟩ := List.mem_ofFn.mp hf
      rw [← hk]
      exact List.get_mem fs (r.childEnum k).val

end InteriorRoot

theorem interior_labels_eq_of_vertex {B I : ℕ} {fs gs : List DiskCovering.N12.Lower.Energy.Metric.Face}
    {hf : LegalDisk B I fs} {hg : LegalDisk B I gs}
    (r : InteriorRoot hf) (s : InteriorRoot hg) (hv : r.vertex.val = s.vertex.val) :
    r.newLabels = s.newLabels := by
  have hv' : r.vertex = s.vertex := Fin.ext hv
  have hs : r.promotedSlot = s.promotedSlot := Fin.ext rfl
  ext x
  rw [r.newLabels_apply,s.newLabels_apply]
  simp only [InteriorRoot.promoteMap,hs,hv']

/-- The interior deletion map is injective on complete face-set states
after retaining the original interior label of the third root vertex. -/
theorem interior_recovery {B I : ℕ} {fs gs : List DiskCovering.N12.Lower.Energy.Metric.Face}
    {hf : LegalDisk B I fs} {hg : LegalDisk B I gs}
    (r : InteriorRoot hf) (s : InteriorRoot hg) (hv : r.vertex.val = s.vertex.val)
    (hc : r.childFaces.Perm s.childFaces) : fs.Perm gs := by
  have he := interior_labels_eq_of_vertex r s hv
  have hm := hc.map (renameFace r.newLabels)
  have hp :
      (⟨0,B-1,r.vertex.val⟩ :: r.childFaces.map (renameFace r.newLabels)).Perm
      (⟨0,B-1,s.vertex.val⟩ :: s.childFaces.map (renameFace s.newLabels)) := by
    simpa only [he,hv] using List.Perm.cons (⟨0,B-1,r.vertex.val⟩ : DiskCovering.N12.Lower.Energy.Metric.Face) hm
  exact r.restore_perm.trans (hp.trans s.restore_perm.symm)


end
end DiskCovering.N12.Lower.Classification
