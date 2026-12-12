module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusSteps
meta import DiskCovering.N21.Lower.Classification.MixedAnnulusSteps
public import DiskCovering.N21.Lower.Classification.MixedAnnulusNormalForm
meta import DiskCovering.N21.Lower.Classification.MixedAnnulusNormalForm

@[expose] public section

/-! Each oriented physical fan edge has its actual outer cap in the
same global direction.  The other direction is excluded on the genuine
active ring, whose size is at least six.  This binds the discrete root
weight to the full original face decoration. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace OuterCapGeometry

theorem rotate_two_ne {n : ℕ} (hn : 3≤n) (i : Fin n) :
    finRotate n (finRotate n i)≠i := by
  intro h
  have hh : ((finRotate n)^[2] i).val=i.val := by simpa using congrArg Fin.val h
  rw [finRotate_iterate_val] at hh
  by_cases hsmall : i.val+2<n
  · rw [Nat.mod_eq_of_lt hsmall] at hh
    omega
  · have hsub : i.val+2-n<n := by have hi:=i.isLt;omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hsub] at hh
    omega

end OuterCapGeometry

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem next_active_step (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    {a b : Fin D.activeCount} (hab : a≠b)
    (he : D.activeOrder b=D.boundary.next (D.activeOrder a)) :
    b=finRotate D.activeCount a := by
  have hgate : ∀ n : ℕ,(n=12 ∨ n=13 ∨ n=14) → ∀ i : Fin n,
      DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i (finRotate n i)={i,finRotate n i} := by
    intro n hn
    rcases hn with rfl | rfl | rfl <;> native_decide
  apply D.active_block_consecutive hab
  rw [he,D.next_eq_rotate]
  change DiskCovering.N21.Lower.Classification.OuterCapGeometry.block _ _ ∩ D.activeOwners = _
  rw [hgate D.B hB]
  apply Finset.inter_eq_left.mpr
  intro o ho
  simp only [Finset.mem_insert,Finset.mem_singleton] at ho
  rcases ho with rfl | rfl
  · exact D.activeOrder_mem a
  · simpa only [←D.next_eq_rotate,←he] using D.activeOrder_mem b

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

include C in
/-- The cap is extracted in the specified active-ring direction. -/
theorem directed_root_cap (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (f : D.Face) {a b : Fin D.activeCount} (hab : a≠b)
    (ha : D.boundary.owner (D.activeOrder a)∈f.val)
    (hb : D.boundary.owner (D.activeOrder b)∈f.val)
    (hdir : b=finRotate D.activeCount a) :
    Nonempty (D.RootCap (D.activeOrder a) (D.activeOrder b)) := by
  have hmany : 3≤D.activeCount := by have := C.active_count_six hR hB;omega
  have hnotback : a≠finRotate D.activeCount b := by
    intro he
    have ht : finRotate D.activeCount (finRotate D.activeCount a)=a := by
      rw [←hdir,←he]
    exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.rotate_two_ne hmany a ht
  rcases hB with hB | hB
  · rcases D.b12_outer_pair_local hR hB f (D.activeOrder.injective.ne hab) ha hb
      with he | he
    · exact ⟨.edge he.symm⟩
    · exact False.elim (hnotback (D.next_active_step (Or.inl hB) hab.symm he.symm))
  · rcases C.actual_root_cap hR hB f (D.activeOrder.injective.ne hab) ha hb
      with hcap | ⟨E⟩
    · exact hcap
    · obtain ⟨E⟩ := E
      exact False.elim (hnotback (D.root_cap_active_step hB hab.symm E))

namespace AnnulusDirection

variable {C} {hR : R≤(upperRadius : ℝ)}
    {hB : D.B=12 ∨ D.B=13 ∨ D.B=14} (A : C.AnnulusDirection hR hB)

theorem pair_root_nonempty (i : Fin C.cycle.length) (a b : Fin D.B)
    (hab : (a,b)∈C.fanEdges hR hB i) :
    Nonempty (D.AnnulusRoot (C.cycle.vertex i) A.reversed a b) := by
  obtain ⟨f,hf⟩ := (C.actualOuterFan hR hB i).pair_face a b
    (by simpa [fanEdges,DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges] using hab)
  have hactive := C.fan_edge_active hR hB i hab
  have hrank := A.pair_rank i a b hab
  have hab' : C.annulusRank hR hB a≠C.annulusRank hR hB b := by
    intro he
    have ho := congrArg D.activeOrder he
    rw [C.annulusRank_inverse hR hB hactive.1,
      C.annulusRank_inverse hR hB hactive.2] at ho
    exact C.fan_edge_ne hR hB i hab ho
  have ha : D.boundary.owner a∈f.val := by rw [hf];simp
  have hb : D.boundary.owner b∈f.val := by rw [hf];simp
  cases hr : A.reversed
  · simp only [hr,Bool.false_eq_true,ite_false] at hrank
    obtain ⟨E⟩ := C.directed_root_cap hR hB f hab'
      (by simpa only [C.annulusRank_inverse hR hB hactive.1] using ha)
      (by simpa only [C.annulusRank_inverse hR hB hactive.2] using hb) hrank
    refine ⟨⟨f,hf,?_⟩⟩
    simpa only [hr,Bool.false_eq_true,ite_false,
      C.annulusRank_inverse hR hB hactive.1,
      C.annulusRank_inverse hR hB hactive.2] using E
  · simp only [hr,ite_true] at hrank
    obtain ⟨E⟩ := C.directed_root_cap hR hB f hab'.symm
      (by simpa only [C.annulusRank_inverse hR hB hactive.2] using hb)
      (by simpa only [C.annulusRank_inverse hR hB hactive.1] using ha) hrank
    refine ⟨⟨f,hf,?_⟩⟩
    simpa only [hr,ite_true,
      C.annulusRank_inverse hR hB hactive.1,
      C.annulusRank_inverse hR hB hactive.2] using E

def pairRoot (i : Fin C.cycle.length) (a b : Fin D.B)
    (hab : (a,b)∈C.fanEdges hR hB i) :
    D.AnnulusRoot (C.cycle.vertex i) A.reversed a b :=
  Classical.choice (A.pair_root_nonempty i a b hab)

theorem pairRoot_step (i : Fin C.cycle.length) (a b : Fin D.B)
    (hab : (a,b)∈C.fanEdges hR hB i) :
    (A.pairRoot i a b hab).step=A.edgeWeight (a,b) := by
  rw [A.edgeWeight_cyclicStep i a b hab]
  unfold DiskCovering.N21.Lower.Classification.StrictVoronoiCover.AnnulusRoot.step
  split_ifs with hr
  · exact (show D.RootCap b a from by
        simpa only [hr,ite_true] using (A.pairRoot i a b hab).cap).step_eq_cyclicStep_of_lt
      (by have hs := (show D.RootCap b a from by
          simpa only [hr,ite_true] using (A.pairRoot i a b hab).cap).step_bounds
          rcases hB with hB | hB | hB <;> omega)
  · exact (show D.RootCap a b from by
        simpa [hr] using (A.pairRoot i a b hab).cap).step_eq_cyclicStep_of_lt
      (by have hs := (show D.RootCap a b from by
          simpa [hr] using (A.pairRoot i a b hab).cap).step_bounds
          rcases hB with hB | hB | hB <;> omega)

theorem edgeWeight_le_three (i : Fin C.cycle.length) {a b : Fin D.B}
    (hab : (a,b)∈C.fanEdges hR hB i) : A.edgeWeight (a,b)≤3 := by
  rw [←A.pairRoot_step i a b hab]
  unfold DiskCovering.N21.Lower.Classification.StrictVoronoiCover.AnnulusRoot.step
  split_ifs <;> exact (DiskCovering.N21.Lower.Classification.StrictVoronoiCover.RootCap.step_bounds _).2

end AnnulusDirection
end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
