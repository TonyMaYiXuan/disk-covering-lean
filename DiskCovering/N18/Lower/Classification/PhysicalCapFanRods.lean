module

public import DiskCovering.N18.Lower.Classification.PhysicalCapFanAngles
public import DiskCovering.N18.Lower.Classification.KernelPhysicalLabeling
public import DiskCovering.N18.Lower.Classification.Transport
public import DiskCovering.Geometry.Rod.IndexedRodTable

@[expose] public section

/-!
Construct the actual physical realization from the extracted cap/fan labels.

All eighteen centre labels are bijective. The face labels are also a
bijection to ALL actual Voronoi faces, obtained from the full literal face
table equality. Each face has its original common point, shared by its
three rods. The sole initial change of coordinates is the same possible
reflection on every anchor, centre and face point.
-/

namespace DiskCovering.N18.Lower.Classification.Census
open Geometry.Basic (length)

open scoped Classical

private theorem mergeSort_toFinset (f : List Nat) (le : Nat → Nat → Bool) :
    (f.mergeSort le).toFinset=f.toFinset := by
  ext i
  simp only [List.mem_toFinset,List.mem_mergeSort]

/-- Sorting a literal finite face table does not identify distinct faces. -/
theorem finiteFaceTable_sets_perm (s : Finset (Finset Nat)) :
    ((finiteFaceTable s).map List.toFinset).Perm s.toList := by
  rw [finiteFaceTable_eq]
  unfold faceCode
  have hout := (List.mergeSort_perm
    ((s.toList.map (fun f => f.sort (·≤·))).map
      (fun f => f.mergeSort (fun a b => decide (a≤b))))
    (lexLE (fun a b => decide (a≤b)))).map List.toFinset
  have hrows : (((s.toList.map (fun f => f.sort (·≤·))).map
      (fun f => f.mergeSort (fun a b => decide (a≤b)))).map List.toFinset)=s.toList := by
    simp only [List.map_map,Function.comp_def,mergeSort_toFinset]
    have hh : (fun f : Finset Nat => (f.sort (·≤·)).toFinset)=id := by
      funext f
      ext i
      simp
    rw [hh,List.map_id]
  rw [hrows] at hout
  exact hout

theorem finiteFaceTable_row_injective (s : Finset (Finset Nat)) :
    Function.Injective (fun j : Fin (finiteFaceTable s).length =>
      ((finiteFaceTable s).getD j.val []).toFinset) := by
  have hn : ((finiteFaceTable s).map List.toFinset).Nodup :=
    (finiteFaceTable_sets_perm s).nodup_iff.mpr s.nodup_toList
  intro i j hij
  have hi : i.val<((finiteFaceTable s).map List.toFinset).length := by
    simpa only [List.length_map] using i.isLt
  have hj : j.val<((finiteFaceTable s).map List.toFinset).length := by
    simpa only [List.length_map] using j.isLt
  apply Fin.ext
  apply (hn.getElem_inj_iff (hi:=hi) (hj:=hj)).mp
  simpa only [List.getElem_map,List.getElem_eq_getD []] using hij

end DiskCovering.N18.Lower.Classification.Census

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open scoped Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.Census Census.PhysicalAngleBase Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

variable {R : ℝ} {P : StrictInput R} {L : RawInnerLabeling P}

namespace RawCapFanLabeling

variable (A : RawCapFanLabeling P L)

def model : NormalForm := ⟨⟨L.branch,L.core P⟩,A.fans⟩

theorem model_admissible (hkernel : (⟨L.branch,L.core P⟩ : Kernel)∈kernels) :
    Admissible A.model where
  kernel_mem := hkernel
  caps := A.caps
  fan_bound := A.fan_bound
  positive := A.positive
  length := A.length
  total := A.total
  guards := A.guards
  degree := A.degree

theorem model_faces_eq :
    finiteFaceTable (actualFaceSets P A.label)=modelFaces A.model := A.full_faces

def faceCodeOf (f : Face P) : Finset Nat :=
  f.val.image (fun v => (A.label.symm v).val)

theorem faceCodeOf_injective : Function.Injective A.faceCodeOf := by
  have hv : Function.Injective (fun v : Vertex P => (A.label.symm v).val) := by
    intro u v h
    exact A.label.symm.injective (Fin.ext h)
  intro f g hfg
  apply Subtype.ext
  apply Finset.ext
  intro v
  constructor
  · intro h
    have hm : (A.label.symm v).val∈A.faceCodeOf f := Finset.mem_image.mpr ⟨v,h,rfl⟩
    rw [hfg] at hm
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
    have hwe : w=v := hv he
    simpa only [hwe] using hw
  · intro h
    have hm : (A.label.symm v).val∈A.faceCodeOf g := Finset.mem_image.mpr ⟨v,h,rfl⟩
    rw [← hfg] at hm
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
    have hwe : w=v := hv he
    simpa only [hwe] using hw

theorem actual_model_face_sets :
    actualFaceSets P A.label=tableSets (modelFaces A.model) := by
  rw [← A.model_faces_eq,tableSets_finiteFaceTable]

theorem model_face_exists (j : Fin (modelFaces A.model).length) :
    ∃ f : Face P, A.faceCodeOf f=((modelFaces A.model).getD j.val []).toFinset := by
  have hm : (modelFaces A.model).getD j.val []∈modelFaces A.model := by
    rw [← List.getElem_eq_getD (h:=j.isLt) []]
    exact List.mem_of_getElem rfl
  have hs : ((modelFaces A.model).getD j.val []).toFinset∈
      tableSets (modelFaces A.model) :=
    Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hm,rfl⟩
  rw [← A.actual_model_face_sets] at hs
  obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hs
  exact ⟨f,hf⟩

def modelFace (j : Fin (modelFaces A.model).length) : Face P :=
  Classical.choose (A.model_face_exists j)

theorem modelFace_code (j : Fin (modelFaces A.model).length) :
    A.faceCodeOf (A.modelFace j)=((modelFaces A.model).getD j.val []).toFinset :=
  Classical.choose_spec (A.model_face_exists j)

theorem modelFace_injective : Function.Injective A.modelFace := by
  intro i j hij
  have he := congrArg A.faceCodeOf hij
  rw [A.modelFace_code,A.modelFace_code] at he
  have hinj := finiteFaceTable_row_injective (actualFaceSets P A.label)
  rw [A.model_faces_eq] at hinj
  exact hinj he

theorem modelFace_surjective : Function.Surjective A.modelFace := by
  intro f
  have hf : A.faceCodeOf f∈actualFaceSets P A.label :=
    Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
  rw [A.actual_model_face_sets] at hf
  obtain ⟨row,hrow,he⟩ := Finset.mem_image.mp hf
  have hmem : row∈modelFaces A.model := List.mem_toFinset.mp hrow
  obtain ⟨j,hj,hget⟩ := List.getElem_of_mem hmem
  refine ⟨⟨j,hj⟩,A.faceCodeOf_injective ?_⟩
  rw [A.modelFace_code,← List.getElem_eq_getD (h:=hj) [],hget]
  exact he

/-- Every model face uses one and only one actual common point. -/
def faceEquiv : Fin (modelFaces A.model).length ≃ Face P :=
  Equiv.ofBijective A.modelFace ⟨A.modelFace_injective,A.modelFace_surjective⟩

theorem faceEquiv_code (j : Fin (modelFaces A.model).length) :
    (A.faceEquiv j).val.image (fun v => (A.label.symm v).val)=
      ((modelFaces A.model).getD j.val []).toFinset := A.modelFace_code j

theorem model_face_vertex (j : Fin (modelFaces A.model).length) (v : Nat)
    (hv : v∈(modelFaces A.model).getD j.val []) :
    ∃ h : v<18, A.label ⟨v,h⟩∈(A.faceEquiv j).val := by
  have hm : v∈((modelFaces A.model).getD j.val []).toFinset := List.mem_toFinset.mpr hv
  rw [← A.faceEquiv_code j] at hm
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
  have hlt : v<18 := by rw [← he]; exact (A.label.symm w).isLt
  refine ⟨hlt,?_⟩
  have hfin : (⟨v,hlt⟩ : Fin 18)=A.label.symm w := by
    apply Fin.ext
    exact he.symm
  rw [hfin,Equiv.apply_symm_apply]
  exact hw

/-- The ambient Nat indexing is the same indexing used by `auxiliaryRods`:
B anchors, eighteen centres, then one point per actual triangular face. -/
def physicalPoint (v : Nat) : Point :=
  if ha : v<L.branch.B then
    A.framePoint (boundaryPoint (A.rawAnchorTurn v))
  else if hc : v<L.branch.B+18 then
    A.framePoint (P.diagram.center (A.label ⟨v-L.branch.B,by omega⟩))
  else if hf : v<L.branch.B+18+(modelFaces A.model).length then
    A.framePoint (P.facePoint (A.faceEquiv ⟨v-L.branch.B-18,by omega⟩))
  else (0,0)

theorem physicalPoint_anchor (i : Fin L.branch.B) :
    A.physicalPoint i.val=boundaryPoint (A.anchorTheta i) := by
  rw [physicalPoint,dite_eq_left i.isLt,A.framePoint_boundary]
  rfl

theorem physicalPoint_center (i : Fin 18) :
    A.physicalPoint (L.branch.B+i.val)=A.framePoint (P.diagram.center (A.label i)) := by
  have hnot : ¬L.branch.B+i.val<L.branch.B := by omega
  have hlt : L.branch.B+i.val<L.branch.B+18 := by have := i.isLt; omega
  simp only [physicalPoint,dite_eq_right hnot,dite_eq_left hlt,Nat.add_sub_cancel_left]

theorem physicalPoint_face (j : Fin (modelFaces A.model).length) :
    A.physicalPoint (L.branch.B+18+j.val)=A.framePoint (P.facePoint (A.faceEquiv j)) := by
  have hnotA : ¬L.branch.B+18+j.val<L.branch.B := by omega
  have hnotC : ¬L.branch.B+18+j.val<L.branch.B+18 := by omega
  have hlt : L.branch.B+18+j.val<L.branch.B+18+(modelFaces A.model).length := by
    have := j.isLt
    omega
  simp only [physicalPoint,dite_eq_right hnotA,dite_eq_right hnotC,dite_eq_left hlt]
  congr 3
  apply Fin.ext
  change L.branch.B + 18 + j.val - L.branch.B - 18 = j.val
  omega

theorem physicalPoint_rods :
    RodsSatisfied L.branch.B (modelFaces A.model) A.physicalPoint P.rho := by
  intro e he
  have hlength : Geometry.Basic.length (vsub (A.physicalPoint e.1) (A.physicalPoint e.2)) ≤ P.rho := by
    refine Geometry.Rod.IndexedRodTable.length_le L.branch.B 18 (modelFaces A.model)
      id Prod.mk A.physicalPoint P.rho (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro i
      let k : Fin 18 := ⟨i.val, lt_of_lt_of_le i.isLt A.B_le⟩
      apply length_le_of_sq_le P.rho_nonneg
      change sqDist _ _ ≤ _
      rw [show A.physicalPoint i.val = A.framePoint (boundaryPoint (A.rawAnchorTurn i.val)) by
            simp only [physicalPoint, dite_eq_left i.isLt],
        A.physicalPoint_center k, A.framePoint_sqDist, A.owner_labels i]
      exact cell_distance_le P.diagram.cover (A.anchor_cells i).1
    · intro i
      let next := finRotate L.branch.B i
      let k : Fin 18 := ⟨next.val, lt_of_lt_of_le next.isLt A.B_le⟩
      apply length_le_of_sq_le P.rho_nonneg
      change sqDist _ _ ≤ _
      rw [← finRotate_val i,
        show A.physicalPoint i.val = A.framePoint (boundaryPoint (A.rawAnchorTurn i.val)) by
          simp only [physicalPoint, dite_eq_left i.isLt],
        A.physicalPoint_center k, A.framePoint_sqDist, A.owner_labels next]
      exact cell_distance_le P.diagram.cover (A.anchor_cells i).2
    · intro j v hv
      have hget : v ∈ (modelFaces A.model).getD j.val [] := by
        rw [← List.getElem_eq_getD (h := j.isLt) []]
        exact hv
      obtain ⟨hv18,hmem⟩ := A.model_face_vertex j v hget
      apply length_le_of_sq_le P.rho_nonneg
      change sqDist _ _ ≤ _
      rw [A.physicalPoint_face j,A.physicalPoint_center ⟨v,hv18⟩,A.framePoint_sqDist]
      exact P.face_rods (A.faceEquiv j) hmem
    · exact (Geometry.Rod.IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mp he
  change sqNorm (vsub (A.physicalPoint e.1) (A.physicalPoint e.2)) ≤ P.rho ^ 2
  rw [← length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) hlength 2

end RawCapFanLabeling
end
end DiskCovering.N18.Lower.Classification.ActualDisk
