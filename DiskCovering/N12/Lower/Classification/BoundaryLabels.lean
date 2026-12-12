module

public import DiskCovering.N12.Lower.Classification.BoundaryComponents

@[expose] public section

/-! The two components retain the original cyclic boundary labels. The
interior partition is selected by actual reachability; it is the finite
label subset appearing in the root-deletion recurrence. -/

namespace DiskCovering.N12.Lower.Classification.BoundaryRoot
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

def boundaryPoint (_r : BoundaryRoot D) (i : Fin B) : Fin (B+I) ⊕ Unit :=
  Sum.inl ⟨i.val,by omega⟩

theorem componentSide_copy_left : r.componentSide (Sum.inl r.vertex)=false := by
  exact (r.componentSide_constant r.split_left_root_edge.reachable).symm.trans r.componentSide_left

theorem componentSide_copy_right : r.componentSide (Sum.inr ())=true := by
  exact (r.componentSide_constant r.split_right_root_edge.reachable).trans r.componentSide_right

/-- Consecutive original boundary vertices still form their original edge
unless one is the split vertex. -/
theorem boundary_successor_split_adj (i : ℕ) (hi : i+1<B)
    (h₀ : i ≠ r.vertex.val) (h₁ : i+1 ≠ r.vertex.val) :
    r.splitSkeleton.Adj (r.boundaryPoint ⟨i,by omega⟩)
      (r.boundaryPoint ⟨i+1,hi⟩) := by
  let a : Fin (B+I) := ⟨i,by omega⟩
  let b : Fin (B+I) := ⟨i+1,by omega⟩
  have hne : a ≠ b := by intro he; have hv := congrArg Fin.val he; dsimp [a,b] at hv; omega
  have hboundary : boundaryPair B a.val b.val := by
    refine ⟨by dsimp [a]; omega,hi,Or.inl ?_⟩
    exact Nat.mod_eq_of_lt hi
  have hadj : (siteGraph (B+I) fs).Adj a b := D.boundary_neighbor_adj a b hne hboundary
  have hnot : s(a,b) ≠ s(D.rootLeft,D.rootRight) := by
    intro he
    have hB := D.boundary_ge_three
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      have ha' := congrArg Fin.val ha <;> have hb' := congrArg Fin.val hb <;>
      dsimp [a,b,DiskCovering.N12.Lower.Classification.LegalDisk.rootLeft,DiskCovering.N12.Lower.Classification.LegalDisk.rootRight] at ha' hb' <;> omega
  have hed : r.erasedSkeleton.Adj a b := by
    rw [erasedSkeleton,SimpleGraph.deleteEdges_adj]
    exact ⟨hadj,by simpa using hnot⟩
  have ha : a ≠ r.vertex := fun h => h₀ (congrArg Fin.val h)
  have hb : b ≠ r.vertex := fun h => h₁ (congrArg Fin.val h)
  change s(r.boundaryPoint ⟨i,by omega⟩,r.boundaryPoint ⟨i+1,hi⟩) ∈ r.splitSkeleton.edgeSet
  rw [splitSkeleton,splitGraph_edgeSet]
  refine ⟨s(a,b),hed,?_⟩
  simp [splitEdge_mk,splitEnd,ha,hb,boundaryPoint,a,b]

/-- Each of the two original boundary intervals is connected without
passing through the cut vertex. -/
theorem boundary_interval_reachable (a b : Fin B) (hab : a.val ≤ b.val)
    (hcut : b.val < r.vertex.val ∨ r.vertex.val < a.val) :
    r.splitSkeleton.Reachable (r.boundaryPoint a) (r.boundaryPoint b) := by
  have haux : ∀ n, a.val ≤ n → ∀ hn : n<B,
      (n < r.vertex.val ∨ r.vertex.val < a.val) →
      r.splitSkeleton.Reachable (r.boundaryPoint a) (r.boundaryPoint ⟨n,hn⟩) := by
    intro n han
    induction n,han using Nat.le_induction with
    | base =>
      intro hn hcut
      exact SimpleGraph.Reachable.rfl
    | succ n han ih =>
      intro hn hcut
      have hn' : n<B := by omega
      have hcut' : n < r.vertex.val ∨ r.vertex.val < a.val := by omega
      have hnne : n ≠ r.vertex.val := by omega
      have hnne' : n+1 ≠ r.vertex.val := by omega
      exact (ih hn' hcut').trans (r.boundary_successor_split_adj n hn hnne hnne').reachable
  exact haux b.val hab b.isLt hcut

theorem componentSide_boundary_left (i : Fin B) (hi : i.val ≤ r.vertex.val) :
    r.componentSide (r.boundaryPoint i)=false := by
  by_cases he : i.val=r.vertex.val
  · have hp : r.boundaryPoint i=Sum.inl r.vertex := by
      apply congrArg Sum.inl
      exact Fin.ext he
    rw [hp]
    exact r.componentSide_copy_left
  · let zero : Fin B := ⟨0,by have hB := D.boundary_ge_three; omega⟩
    have hr := r.boundary_interval_reachable zero i (Nat.zero_le _) (Or.inl (by omega))
    exact (r.componentSide_constant hr).symm.trans r.componentSide_left

theorem componentSide_boundary_right (i : Fin B) (hi : r.vertex.val < i.val) :
    r.componentSide (r.boundaryPoint i)=true := by
  let last : Fin B := ⟨B-1,by have hB := D.boundary_ge_three; omega⟩
  have hr := r.boundary_interval_reachable i last (by have h := i.isLt; dsimp [last]; omega)
    (Or.inr hi)
  exact (r.componentSide_constant hr).trans r.componentSide_right

theorem componentSide_boundary_iff (i : Fin B) :
    r.componentSide (r.boundaryPoint i)=false ↔ i.val ≤ r.vertex.val := by
  constructor
  · intro h
    by_contra hn
    have he := r.componentSide_boundary_right i (by omega)
    simp_all
  · exact r.componentSide_boundary_left i

theorem interiorPartition_mem (i : Fin I) :
    i ∈ r.interiorPartition ↔ r.componentSide (Sum.inl ⟨B+i.val,by omega⟩)=false := by
  simp [interiorPartition]

/-- The left component contains exactly its boundary interval and its
selected original interior labels. -/
theorem side_left_inl_iff (x : Fin (B+I)) :
    r.componentSide (Sum.inl x)=false ↔
      x.val ≤ r.vertex.val ∨
        ∃ i : Fin I, i ∈ r.interiorPartition ∧ x.val=B+i.val := by
  by_cases hb : x.val<B
  · have hx : Sum.inl x=r.boundaryPoint ⟨x.val,hb⟩ := rfl
    rw [hx,r.componentSide_boundary_iff]
    constructor
    · exact Or.inl
    · rintro (h | ⟨i,hi,he⟩)
      · exact h
      · omega
  · have hxI : x.val-B<I := by omega
    let i : Fin I := ⟨x.val-B,hxI⟩
    have hval : x.val=B+i.val := by dsimp [i]; omega
    have hx : x=(⟨B+i.val,by omega⟩ : Fin (B+I)) := Fin.ext hval
    rw [hx,← r.interiorPartition_mem i]
    constructor
    · intro hi
      exact Or.inr ⟨i,hi,rfl⟩
    · rintro (h | ⟨j,hj,he⟩)
      · have hv := r.vertex_lt
        omega
      · have hij : i=j := by apply Fin.ext; omega
        simpa [hij] using hj

theorem side_right_inl_iff (x : Fin (B+I)) :
    r.componentSide (Sum.inl x)=true ↔
      (r.vertex.val < x.val ∧ x.val < B) ∨
        ∃ i : Fin I, i ∉ r.interiorPartition ∧ x.val=B+i.val := by
  have hfalse := r.side_left_inl_iff x
  have hb : r.componentSide (Sum.inl x)=true ↔ ¬r.componentSide (Sum.inl x)=false := by
    cases r.componentSide (Sum.inl x) <;> simp
  rw [hb,hfalse]
  constructor
  · intro hn
    by_cases hB : x.val<B
    · exact Or.inl ⟨by omega,hB⟩
    · let i : Fin I := ⟨x.val-B,by omega⟩
      have hval : x.val=B+i.val := by dsimp [i]; omega
      exact Or.inr ⟨i,fun hi => hn (Or.inr ⟨i,hi,hval⟩),hval⟩
  · rintro (⟨hlo,hhi⟩ | ⟨i,hi,he⟩)
    · rintro (h | ⟨i,hi,he⟩) <;> omega
    · rintro (h | ⟨j,hj,hjval⟩)
      · have hv := r.vertex_lt
        omega
      · have hij : i=j := by apply Fin.ext; omega
        exact hi (hij.symm ▸ hj)

end
end DiskCovering.N12.Lower.Classification.BoundaryRoot
