module

public import DiskCovering.N12.Lower.Classification.BoundaryIncidence
public import DiskCovering.N12.Lower.Classification.PartitionLabels
public import DiskCovering.N12.Lower.Classification.GlueLabels

@[expose] public section

/-! Standard cyclic labels for both actual components of a boundary-root
deletion.  Interior labels use the fixed enumerations of their actual
reachability partition, so recovery retains the original labels. -/

namespace DiskCovering.N12.Lower.Classification.BoundaryRoot
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Classification.PartitionLabels DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

def sideInteriorCount : Bool → ℕ
  | false => r.interiorPartition.card
  | true => I-r.interiorPartition.card

/-- Recovery labels depend only on the root label and the actual interior
partition, not on a selected list of faces or its proof of legality. -/
def leftOldLabel (B I k : ℕ) (S : Finset (Fin I)) (hk : k < B)
    (x : Fin ((k+1)+S.card)) : Fin (B+I) :=
  if hx : x.val < k+1 then ⟨x.val,by omega⟩
  else ⟨B+(inside S ⟨x.val-(k+1),by have h := x.isLt; omega⟩).val,
    by have h := (inside S ⟨x.val-(k+1),by have h := x.isLt; omega⟩).isLt; omega⟩

def rightOldLabel (B I k : ℕ) (S : Finset (Fin I)) (hk : k < B)
    (x : Fin ((B-k)+(I-S.card))) : Fin (B+I) :=
  if hx : x.val < B-k then ⟨k+x.val,by omega⟩
  else ⟨B+(outside S ⟨x.val-(B-k),by have h := x.isLt; omega⟩).val,
    by have h := (outside S ⟨x.val-(B-k),by have h := x.isLt; omega⟩).isLt; omega⟩

def leftSite (x : Fin ((r.vertex.val+1)+r.interiorPartition.card)) : Fin (B+I) :=
  if hx : x.val < r.vertex.val+1 then
    ⟨x.val,by have hk := r.vertex_lt; omega⟩
  else
    ⟨B+(inside r.interiorPartition ⟨x.val-(r.vertex.val+1),by have h := x.isLt; omega⟩).val,
      by have h := (inside r.interiorPartition
        ⟨x.val-(r.vertex.val+1),by have h := x.isLt; omega⟩).isLt; omega⟩

theorem leftSite_side (x : Fin ((r.vertex.val+1)+r.interiorPartition.card)) :
    r.componentSide (Sum.inl (r.leftSite x))=false := by
  apply (r.side_left_inl_iff _).2
  unfold leftSite
  split_ifs with hx
  · refine Or.inl ?_
    change x.val ≤ r.vertex.val
    omega
  · exact Or.inr ⟨_,inside_mem _ _,rfl⟩

def leftLabel (x : Fin ((r.vertex.val+1)+r.interiorPartition.card)) : r.SideVertex false :=
  ⟨Sum.inl (r.leftSite x),r.leftSite_side x⟩

theorem leftLabel_collapse (x : Fin ((r.vertex.val+1)+r.interiorPartition.card)) :
    r.sideCollapse false (r.leftLabel x)=r.leftSite x := rfl

theorem leftSite_injective : Function.Injective r.leftSite := by
  intro x y hxy
  have he := congrArg Fin.val hxy
  have hk := r.vertex_lt
  by_cases hx : x.val < r.vertex.val+1
  · by_cases hy : y.val < r.vertex.val+1
    · apply Fin.ext
      simpa only [leftSite,dite_eq_left hx,dite_eq_left hy] using he
    · simp only [leftSite,dite_eq_left hx,dite_eq_right hy] at he
      omega
  · by_cases hy : y.val < r.vertex.val+1
    · simp only [leftSite,dite_eq_right hx,dite_eq_left hy] at he
      omega
    · simp only [leftSite,dite_eq_right hx,dite_eq_right hy] at he
      have hi : inside r.interiorPartition
          ⟨x.val-(r.vertex.val+1),by have h := x.isLt; omega⟩ =
          inside r.interiorPartition
          ⟨y.val-(r.vertex.val+1),by have h := y.isLt; omega⟩ := by
        apply Fin.ext
        omega
      have hv := congrArg Fin.val (inside_injective _ hi)
      change x.val-(r.vertex.val+1) = y.val-(r.vertex.val+1) at hv
      apply Fin.ext
      omega

theorem leftLabel_injective : Function.Injective r.leftLabel := by
  intro x y he
  apply r.leftSite_injective
  exact congrArg (r.sideCollapse false) he

theorem leftLabel_surjective : Function.Surjective r.leftLabel := by
  intro x
  rcases x with ⟨x,hx⟩
  cases x with
  | inr u =>
      cases u
      have ht := r.componentSide_copy_right
      simp_all
  | inl a =>
      rcases (r.side_left_inl_iff a).1 hx with ha | ⟨i,hi,ha⟩
      · let j : Fin ((r.vertex.val+1)+r.interiorPartition.card) := ⟨a.val,by omega⟩
        refine ⟨j,?_⟩
        apply Subtype.ext
        apply congrArg Sum.inl
        apply Fin.ext
        simp only [leftSite,j,dite_eq_left (show a.val < r.vertex.val+1 by omega)]
      · obtain ⟨j,hj⟩ := (inside_range r.interiorPartition i).2 hi
        let k : Fin ((r.vertex.val+1)+r.interiorPartition.card) :=
          ⟨(r.vertex.val+1)+j.val,by have h := j.isLt; omega⟩
        refine ⟨k,?_⟩
        apply Subtype.ext
        apply congrArg Sum.inl
        apply Fin.ext
        have hn : ¬ (r.vertex.val+1)+j.val < r.vertex.val+1 := by omega
        simp only [leftSite,k,dite_eq_right hn,Nat.add_sub_cancel_left]
        rw [hj]
        exact ha.symm

def leftLabelEquiv : Fin ((r.vertex.val+1)+r.interiorPartition.card) ≃ r.SideVertex false :=
  Equiv.ofBijective r.leftLabel ⟨r.leftLabel_injective,r.leftLabel_surjective⟩

theorem leftLabelEquiv_collapse (x : Fin ((r.vertex.val+1)+r.interiorPartition.card)) :
    r.sideCollapse false (r.leftLabelEquiv x)=
      leftOldLabel B I r.vertex.val r.interiorPartition r.vertex_lt x := rfl

def rightSite (x : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card))) : Fin (B+I) :=
  if hx : x.val < B-r.vertex.val then
    ⟨r.vertex.val+x.val,by have hk := r.vertex_lt; omega⟩
  else
    ⟨B+(outside r.interiorPartition ⟨x.val-(B-r.vertex.val),by have h := x.isLt; omega⟩).val,
      by have h := (outside r.interiorPartition
        ⟨x.val-(B-r.vertex.val),by have h := x.isLt; omega⟩).isLt; omega⟩

theorem rightSite_zero (x : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card)))
    (hx : x.val=0) : r.rightSite x=r.vertex := by
  have hk := r.vertex_lt
  have hxb : x.val < B-r.vertex.val := by omega
  apply Fin.ext
  unfold rightSite
  rw [dite_eq_left hxb]
  change r.vertex.val+x.val = r.vertex.val
  omega

theorem rightSite_side (x : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card)))
    (h0 : x.val ≠ 0) : r.componentSide (Sum.inl (r.rightSite x))=true := by
  apply (r.side_right_inl_iff _).2
  unfold rightSite
  split_ifs with hx
  · refine Or.inl ⟨?_,?_⟩
    · change r.vertex.val < r.vertex.val+x.val
      omega
    · change r.vertex.val+x.val < B
      have hk := r.vertex_lt
      omega
  · exact Or.inr ⟨_,outside_not_mem _ _,rfl⟩

def rightLabel (x : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card))) : r.SideVertex true :=
  if hx : x.val=0 then ⟨Sum.inr (),r.componentSide_copy_right⟩
  else ⟨Sum.inl (r.rightSite x),r.rightSite_side x hx⟩

theorem rightLabel_collapse (x : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card))) :
    r.sideCollapse true (r.rightLabel x)=r.rightSite x := by
  by_cases hx : x.val=0
  · unfold rightLabel
    rw [dite_eq_left hx]
    exact (r.rightSite_zero x hx).symm
  · unfold rightLabel
    rw [dite_eq_right hx]
    rfl

theorem rightSite_injective : Function.Injective r.rightSite := by
  intro x y hxy
  have he := congrArg Fin.val hxy
  have hk := r.vertex_lt
  by_cases hx : x.val < B-r.vertex.val
  · by_cases hy : y.val < B-r.vertex.val
    · simp only [rightSite,dite_eq_left hx,dite_eq_left hy] at he
      apply Fin.ext
      omega
    · simp only [rightSite,dite_eq_left hx,dite_eq_right hy] at he
      omega
  · by_cases hy : y.val < B-r.vertex.val
    · simp only [rightSite,dite_eq_right hx,dite_eq_left hy] at he
      omega
    · simp only [rightSite,dite_eq_right hx,dite_eq_right hy] at he
      have hi : outside r.interiorPartition
          ⟨x.val-(B-r.vertex.val),by have h := x.isLt; omega⟩ =
          outside r.interiorPartition
          ⟨y.val-(B-r.vertex.val),by have h := y.isLt; omega⟩ := by
        apply Fin.ext
        omega
      have hv := congrArg Fin.val (outside_injective _ hi)
      change x.val-(B-r.vertex.val) = y.val-(B-r.vertex.val) at hv
      apply Fin.ext
      omega

theorem rightLabel_injective : Function.Injective r.rightLabel := by
  intro x y he
  apply r.rightSite_injective
  have h := congrArg (r.sideCollapse true) he
  simpa only [r.rightLabel_collapse] using h

theorem rightLabel_surjective : Function.Surjective r.rightLabel := by
  intro x
  rcases x with ⟨x,hx⟩
  have hk := r.vertex_lt
  cases x with
  | inr u =>
      cases u
      refine ⟨⟨0,by omega⟩,?_⟩
      apply Subtype.ext
      simp [rightLabel]
  | inl a =>
      rcases (r.side_right_inl_iff a).1 hx with ⟨ha,hB⟩ | ⟨i,hi,ha⟩
      · let j : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card)) :=
          ⟨a.val-r.vertex.val,by omega⟩
        have h0 : j.val ≠ 0 := by dsimp [j]; omega
        have hj : j.val < B-r.vertex.val := by dsimp [j]; omega
        refine ⟨j,?_⟩
        apply Subtype.ext
        simp only [rightLabel,dite_eq_right h0]
        apply congrArg Sum.inl
        apply Fin.ext
        simp only [rightSite,dite_eq_left hj,j]
        omega
      · obtain ⟨j,hj⟩ := (outside_range r.interiorPartition i).2 hi
        let k : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card)) :=
          ⟨(B-r.vertex.val)+j.val,by have h := j.isLt; omega⟩
        have h0 : k.val ≠ 0 := by dsimp [k]; omega
        have hn : ¬ k.val < B-r.vertex.val := by dsimp [k]; omega
        refine ⟨k,?_⟩
        apply Subtype.ext
        simp only [rightLabel,dite_eq_right h0]
        apply congrArg Sum.inl
        apply Fin.ext
        simp only [rightSite,dite_eq_right hn,k,Nat.add_sub_cancel_left]
        rw [hj]
        exact ha.symm

def rightLabelEquiv : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card)) ≃ r.SideVertex true :=
  Equiv.ofBijective r.rightLabel ⟨r.rightLabel_injective,r.rightLabel_surjective⟩

theorem rightLabelEquiv_collapse (x : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card))) :
    r.sideCollapse true (r.rightLabelEquiv x)=
      rightOldLabel B I r.vertex.val r.interiorPartition r.vertex_lt x :=
  r.rightLabel_collapse x

def sideLabelEquiv : (side : Bool) →
    Fin (r.sideBoundaryCount side+r.sideInteriorCount side) ≃ r.SideVertex side
  | false => r.leftLabelEquiv
  | true => r.rightLabelEquiv

theorem side_vertices_card (side : Bool) :
    Fintype.card (r.SideVertex side)=r.sideBoundaryCount side+r.sideInteriorCount side := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (r.sideLabelEquiv side).symm

theorem leftLabel_boundary (i : Fin (r.vertex.val+1)) :
    (r.leftLabelEquiv ⟨i.val,by have h := i.isLt; omega⟩).val=
      Sum.inl (⟨i.val,by have h := i.isLt; omega⟩ : Fin (B+I)) := by
  change Sum.inl (r.leftSite ⟨i.val,by have h := i.isLt; omega⟩) = _
  simp only [leftSite,dite_eq_left i.isLt]

theorem rightLabel_boundary (i : Fin (B-r.vertex.val)) :
    (r.rightLabelEquiv ⟨i.val,by have h := i.isLt; omega⟩).val=
      if i.val=0 then Sum.inr () else
        Sum.inl (⟨r.vertex.val+i.val,by have h := i.isLt; have hk := r.vertex_lt; omega⟩ : Fin (B+I)) := by
  change (r.rightLabel ⟨i.val,by have h := i.isLt; omega⟩).val = _
  unfold rightLabel
  by_cases h0 : i.val=0
  · rw [dite_eq_left h0,ite_eq_left h0]
  · rw [dite_eq_right h0,ite_eq_right h0]
    simp only [rightSite,dite_eq_left i.isLt]

theorem leftLabel_interior (i : Fin r.interiorPartition.card) :
    (r.leftLabelEquiv ⟨(r.vertex.val+1)+i.val,by have h := i.isLt; omega⟩).val=
      Sum.inl (⟨B+(inside r.interiorPartition i).val,
        by have h := (inside r.interiorPartition i).isLt; omega⟩ : Fin (B+I)) := by
  have hn : ¬ (r.vertex.val+1)+i.val < r.vertex.val+1 := by omega
  change Sum.inl (r.leftSite ⟨(r.vertex.val+1)+i.val,by have h := i.isLt; omega⟩) = _
  simp only [leftSite,dite_eq_right hn,Nat.add_sub_cancel_left]

theorem rightLabel_interior (i : Fin (I-r.interiorPartition.card)) :
    (r.rightLabelEquiv ⟨(B-r.vertex.val)+i.val,by have h := i.isLt; omega⟩).val=
      Sum.inl (⟨B+(outside r.interiorPartition i).val,
        by have h := (outside r.interiorPartition i).isLt; omega⟩ : Fin (B+I)) := by
  have hk := r.vertex_lt
  have h0 : (B-r.vertex.val)+i.val ≠ 0 := by omega
  have hn : ¬ (B-r.vertex.val)+i.val < B-r.vertex.val := by omega
  change (r.rightLabel ⟨(B-r.vertex.val)+i.val,by have h := i.isLt; omega⟩).val = _
  unfold rightLabel
  rw [dite_eq_right h0]
  simp only [rightSite,dite_eq_right hn,Nat.add_sub_cancel_left]

/-- The new boundary is exactly the original boundary interval closed by
the exposed root spoke.  The distinctness premise removes degenerate
diagonal pairs from the two-root-vertices test. -/
theorem left_boundary_transport (hproper : 3 ≤ r.vertex.val+1)
    (x y : Fin ((r.vertex.val+1)+r.interiorPartition.card)) (hne : x ≠ y) :
    boundaryPair (r.vertex.val+1) x.val y.val ↔
      r.sideBoundaryPair false (r.leftLabelEquiv x) (r.leftLabelEquiv y) := by
  have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have hk := r.boundary
  have hB := D.boundary_ge_three
  change boundaryPair (r.vertex.val+1) x.val y.val ↔
    boundaryPair B (r.leftSite x).val (r.leftSite y).val ∨
      (containsVertex fs r.face (r.leftSite x).val ∧
        containsVertex fs r.face (r.leftSite y).val)
  rw [DiskCovering.N12.Lower.Classification.BadGlueLabels.boundaryPair_linear hproper,DiskCovering.N12.Lower.Classification.BadGlueLabels.boundaryPair_linear hB]
  simp only [containsVertex]
  rw [r.face_eq]
  simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton]
  unfold leftSite
  split_ifs <;> dsimp only <;> omega

theorem right_boundary_transport (hproper : 3 ≤ B-r.vertex.val)
    (x y : Fin ((B-r.vertex.val)+(I-r.interiorPartition.card))) (hne : x ≠ y) :
    boundaryPair (B-r.vertex.val) x.val y.val ↔
      r.sideBoundaryPair true (r.rightLabelEquiv x) (r.rightLabelEquiv y) := by
  have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have hk := r.boundary
  have hB := D.boundary_ge_three
  change boundaryPair (B-r.vertex.val) x.val y.val ↔
    boundaryPair B (r.sideCollapse true (r.rightLabel x)).val
      (r.sideCollapse true (r.rightLabel y)).val ∨
      (containsVertex fs r.face (r.sideCollapse true (r.rightLabel x)).val ∧
        containsVertex fs r.face (r.sideCollapse true (r.rightLabel y)).val)
  rw [r.rightLabel_collapse,r.rightLabel_collapse,
    DiskCovering.N12.Lower.Classification.BadGlueLabels.boundaryPair_linear hproper,DiskCovering.N12.Lower.Classification.BadGlueLabels.boundaryPair_linear hB]
  simp only [containsVertex]
  rw [r.face_eq]
  simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton]
  unfold rightSite
  split_ifs <;> dsimp only <;> omega

theorem side_boundary_transport (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side)
    (x y : Fin (r.sideBoundaryCount side+r.sideInteriorCount side)) (hne : x ≠ y) :
    boundaryPair (r.sideBoundaryCount side) x.val y.val ↔
      r.sideBoundaryPair side (r.sideLabelEquiv side x) (r.sideLabelEquiv side y) := by
  cases side
  · exact r.left_boundary_transport hproper x y hne
  · exact r.right_boundary_transport hproper x y hne

end
end DiskCovering.N12.Lower.Classification.BoundaryRoot
