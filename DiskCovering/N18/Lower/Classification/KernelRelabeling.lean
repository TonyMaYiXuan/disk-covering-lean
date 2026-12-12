module

public import DiskCovering.N18.Lower.Classification.Transport
meta import DiskCovering.N18.Lower.Classification.Transport

@[expose] public section

/-!
Transport the complete labelled inner disk to its listed kernel *before*
cutting the outer annulus.  There are only 95 labelled inner disks and at
most 14 actions per disk.  A finite, purely discrete check supplies the
permutations of vertices and faces and the orientation of the boundary
cycle.  The semantic lemmas below transport arbitrary actual point labels;
they do not replace a geometric existence statement by a membership check.
-/

namespace DiskCovering.N18.Lower.Classification.Census
open Geometry.Basic (length)

def innerFaceMap (b : Branch) (fs : Faces) (ker : Kernel) (a : DihedralAction) : List Nat :=
  (List.range fs.length).map fun i =>
    ker.faces.idxOf (sortFace ((fs.getD i []).map (actVertex b.k a)))

def innerShapeCheck (n : Nat) (fs : Faces) : Bool :=
  decide fs.Nodup && fs.all (fun f => decide (f.length = 3 ∧ f.Nodup) &&
    f.all (fun v => decide (v < n)))

def innerRelabelCheck (b : Branch) (fs : Faces) (ker : Kernel) (a : DihedralAction) : Bool :=
  decide (ker.branch = b ∧ 0 < b.k ∧ b.B + b.k + b.deep = 18) &&
  decide (((List.range (b.k+b.deep)).map (actVertex b.k a)).Perm
    (List.range (b.k+b.deep))) &&
  decide (fs.length = ker.faces.length) &&
  decide ((innerFaceMap b fs ker a).Perm (List.range ker.faces.length)) &&
  innerShapeCheck (b.k+b.deep) fs && innerShapeCheck (b.k+b.deep) ker.faces &&
  (List.range fs.length).all (fun i => decide
    (sortFace ((fs.getD i []).map (actVertex b.k a)) =
      sortFace (ker.faces.getD ((innerFaceMap b fs ker a).getD i 0) []))) &&
  (List.range b.k).all (fun i => decide
    (actVertex b.k a i < b.k ∧
      actVertex b.k a ((i+1)%b.k) = if a.reflect then
        (actVertex b.k a i + b.k - 1)%b.k else (actVertex b.k a i+1)%b.k)) &&
  (List.range (b.k+b.deep)).all (fun i =>
    decide (b.k ≤ i → actVertex b.k a i = i))

def allInnerRelabelCheck : Bool :=
  branches.all fun b => (diskGenerate b.k b.deep).all fun fs =>
    kernels.all fun ker => (actions b.k).all fun a =>
      if ker.branch = b ∧ actFaces b.k a fs = ker.faces then
        innerRelabelCheck b fs ker a else true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allInnerRelabelCheck_ok : allInnerRelabelCheck = true := by native_decide

structure InnerRelabel (b : Branch) (fs : Faces) where
  kernel : Kernel
  kernel_mem : kernel ∈ kernels
  action : DihedralAction
  action_mem : action ∈ actions b.k
  transformed : actFaces b.k action fs = kernel.faces
  check : innerRelabelCheck b fs kernel action = true

/-- The supplied raw disk dissection determines a literal kernel transport. -/
theorem inner_relabel_exists {b : Branch} (hb : b ∈ branches)
    (hk : 0 < b.k) {fs : Faces} (h : DiskDissection b.k b.deep fs) :
    Nonempty (InnerRelabel b fs) := by
  obtain ⟨ker, hker, hbranch, a, ha, hfaces⟩ := dissection_to_kernel hb hk h
  have h1 := List.all_eq_true.mp allInnerRelabelCheck_ok b hb
  have h2 := List.all_eq_true.mp h1 fs (disk_complete hk h)
  have h3 := List.all_eq_true.mp h2 ker hker
  have h4 := List.all_eq_true.mp h3 a ha
  have hc : ker.branch = b ∧ actFaces b.k a fs = ker.faces := ⟨hbranch,hfaces⟩
  exact ⟨⟨ker, hker, a, ha, hfaces, by simpa only [ite_eq_left hc] using h4⟩⟩

namespace InnerRelabel

variable {b : Branch} {fs : Faces} (t : InnerRelabel b fs)

private theorem fields :
    ((((((((t.kernel.branch = b ∧ 0 < b.k ∧ b.B+b.k+b.deep = 18) ∧
      ((List.range (b.k+b.deep)).map (actVertex b.k t.action)).Perm
        (List.range (b.k+b.deep))) ∧ fs.length = t.kernel.faces.length) ∧
      (innerFaceMap b fs t.kernel t.action).Perm (List.range t.kernel.faces.length)) ∧
      innerShapeCheck (b.k+b.deep) fs = true) ∧
      innerShapeCheck (b.k+b.deep) t.kernel.faces = true) ∧
      (∀ i ∈ List.range fs.length,
        sortFace ((fs.getD i []).map (actVertex b.k t.action)) =
          sortFace (t.kernel.faces.getD ((innerFaceMap b fs t.kernel t.action).getD i 0) []))) ∧
      (∀ i ∈ List.range b.k, actVertex b.k t.action i < b.k ∧
        actVertex b.k t.action ((i+1)%b.k) = if t.action.reflect then
          (actVertex b.k t.action i+b.k-1)%b.k else (actVertex b.k t.action i+1)%b.k)) ∧
      (∀ i ∈ List.range (b.k+b.deep), b.k ≤ i → actVertex b.k t.action i = i) := by
  simpa only [innerRelabelCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] using t.check

theorem branch_eq : t.kernel.branch = b := t.fields.1.1.1.1.1.1.1.1.1
theorem circle_pos (t : InnerRelabel b fs) : 0 < b.k := t.fields.1.1.1.1.1.1.1.1.2.1
theorem count_eq (t : InnerRelabel b fs) : b.B+b.k+b.deep = 18 := t.fields.1.1.1.1.1.1.1.1.2.2

theorem vertex_perm : ((List.range (b.k+b.deep)).map (actVertex b.k t.action)).Perm
    (List.range (b.k+b.deep)) := t.fields.1.1.1.1.1.1.1.2

theorem face_count : fs.length = t.kernel.faces.length := t.fields.1.1.1.1.1.1.2

theorem face_perm : (innerFaceMap b fs t.kernel t.action).Perm
    (List.range t.kernel.faces.length) := t.fields.1.1.1.1.1.2

theorem source_shape (t : InnerRelabel b fs) : innerShapeCheck (b.k+b.deep) fs = true :=
  t.fields.1.1.1.1.2
theorem target_shape : innerShapeCheck (b.k+b.deep) t.kernel.faces = true := t.fields.1.1.1.2

theorem face_labels (i : Fin fs.length) :
    sortFace ((fs.getD i.val []).map (actVertex b.k t.action)) =
      sortFace (t.kernel.faces.getD ((innerFaceMap b fs t.kernel t.action).getD i.val 0) []) :=
  t.fields.1.1.2 i.val (List.mem_range.mpr i.isLt)

theorem circle_action (i : Fin b.k) : actVertex b.k t.action i.val < b.k ∧
    actVertex b.k t.action ((i.val+1)%b.k) = if t.action.reflect then
      (actVertex b.k t.action i.val+b.k-1)%b.k else (actVertex b.k t.action i.val+1)%b.k :=
  t.fields.1.2 i.val (List.mem_range.mpr i.isLt)

theorem deep_fixed (i : Fin (b.k+b.deep)) (hi : b.k ≤ i.val) :
    actVertex b.k t.action i.val = i.val :=
  t.fields.2 i.val (List.mem_range.mpr i.isLt) hi

theorem vertex_bound {i : Nat} (hi : i < b.k+b.deep) : actVertex b.k t.action i < b.k+b.deep := by
  apply List.mem_range.mp
  apply t.vertex_perm.mem_iff.mp
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

noncomputable def vertexEquiv : Fin (b.k+b.deep) ≃ Fin (b.k+b.deep) := by
  let f : Fin (b.k+b.deep) → Fin (b.k+b.deep) :=
    fun i => ⟨actVertex b.k t.action i.val,t.vertex_bound i.isLt⟩
  have hs : Function.Surjective f := by
    intro j
    have hj := t.vertex_perm.mem_iff.mpr (List.mem_range.mpr j.isLt)
    obtain ⟨i,hi,hij⟩ := List.mem_map.mp hj
    exact ⟨⟨i,List.mem_range.mp hi⟩,Fin.ext hij⟩
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

theorem vertexEquiv_val (i : Fin (b.k+b.deep)) :
    (t.vertexEquiv i).val = actVertex b.k t.action i.val := rfl

theorem face_bound (i : Fin fs.length) :
    (innerFaceMap b fs t.kernel t.action).getD i.val 0 < t.kernel.faces.length := by
  apply List.mem_range.mp
  apply t.face_perm.mem_iff.mp
  have hi : i.val < (innerFaceMap b fs t.kernel t.action).length := by
    simp [innerFaceMap,i.isLt]
  rw [← List.getElem_eq_getD (h := hi) 0]
  exact List.mem_of_getElem rfl

noncomputable def faceEquiv : Fin fs.length ≃ Fin t.kernel.faces.length := by
  let f : Fin fs.length → Fin t.kernel.faces.length := fun i =>
    ⟨(innerFaceMap b fs t.kernel t.action).getD i.val 0,t.face_bound i⟩
  have hs : Function.Surjective f := by
    intro j
    have hj := t.face_perm.mem_iff.mpr (List.mem_range.mpr j.isLt)
    obtain ⟨i,hi,hij⟩ := List.getElem_of_mem hj
    have hil : i < fs.length := by simpa [innerFaceMap] using hi
    refine ⟨⟨i,hil⟩,Fin.ext ?_⟩
    change (innerFaceMap b fs t.kernel t.action).getD i 0 = j.val
    rw [← List.getElem_eq_getD (h := hi) 0]
    exact hij
  let e : Fin fs.length ≃ Fin t.kernel.faces.length :=
    Equiv.cast (congrArg Fin t.face_count)
  have hg : Function.Surjective (e.symm ∘ f) := e.symm.surjective.comp hs
  have hgi : Function.Injective (e.symm ∘ f) := Finite.injective_iff_surjective.mpr hg
  have hi : Function.Injective f := by
    intro i j hij
    exact hgi (congrArg e.symm hij)
  exact Equiv.ofBijective f ⟨hi,hs⟩

/-- Every actual centre label is transported by this one equivalence. -/
noncomputable def relabel {V : Type*} (old : Fin (b.k+b.deep) → V) : Fin (b.k+b.deep) → V :=
  old ∘ t.vertexEquiv.symm

theorem relabel_vertex {V : Type*} (old : Fin (b.k+b.deep) → V) (i : Fin (b.k+b.deep)) :
    t.relabel old (t.vertexEquiv i) = old i := by
  simp [relabel]

theorem relabel_injective {V : Type*} {old : Fin (b.k+b.deep) → V}
    (h : Function.Injective old) : Function.Injective (t.relabel old) :=
  h.comp t.vertexEquiv.symm.injective

theorem sorted_face_finset (f : Face) : (sortFace f).toFinset = f.toFinset := by
  ext i
  simp only [List.mem_toFinset, sortFace, List.mem_mergeSort]

theorem transported_face_set (i : Fin fs.length) :
    (t.kernel.faces.getD (t.faceEquiv i).val []).toFinset =
      ((fs.getD i.val []).map (actVertex b.k t.action)).toFinset := by
  have hh := congrArg List.toFinset (t.face_labels i)
  rw [sorted_face_finset,sorted_face_finset] at hh
  exact hh.symm

end InnerRelabel

end DiskCovering.N18.Lower.Classification.Census
