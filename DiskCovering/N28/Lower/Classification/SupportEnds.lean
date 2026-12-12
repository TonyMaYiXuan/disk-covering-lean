module

public import DiskCovering.N28.Lower.Classification.SupportWord

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral

open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical

noncomputable section

variable {n : Nat} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) (hQ : originalBlock A.root = interiorSites d)
    (ho : IsEmpty (OwnerFace d))

include hQ ho

/-- The first owner of an advancing slot identifies its original boundary
edge. No two advancing slots start on the same owner. -/
theorem Frame.slot_owner_injective :
    Function.Injective (fun p : Steps A => A.ownerAt hQ p.1 p.2.castSucc) := by
  let first := fun p : Steps A => A.ownerAt hQ p.1 p.2.castSucc
  have pair (p : Steps A) : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) (first p) ⊆ (A.middleFace p.1 p.2).val := by
    obtain ⟨i,j⟩ := p
    have corners : (A.middleFace i j).val = {A.rim.vertex i,
        C.owner (A.ownerAt hQ i j.castSucc), C.owner (A.ownerAt hQ i j.succ)} := by
      rw [A.ownerAt_eq hQ i j.castSucc, A.ownerAt_eq hQ i j.succ]
      exact (A.star i).face_vertices _
    change {C.owner (A.ownerAt hQ i j.castSucc),
      C.owner (C.next (A.ownerAt hQ i j.castSucc))} ⊆ (A.middleFace i j).val
    rw [corners, ←A.ownerAt_next hQ ho i j]
    exact Finset.subset_insert _ _
  obtain ⟨e,he⟩ := A.step_bijection hQ ho
  have left (a : Fin C.count) : first (e a) = a := by
    apply (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_injective C) (by
      have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half
      omega)
    exact (face_owner_pair A ho (pair (e a))).symm.trans (face_owner_pair A ho (he a))
  intro p q same
  obtain ⟨a,rfl⟩ := e.surjective p
  obtain ⟨b,rfl⟩ := e.surjective q
  exact congrArg e ((left a).symm.trans (same.trans (left b)))

/-- An advancing fan ends at its own original supporting owner. Distinct
positive fans cannot have the same endpoint, even across the cyclic seam. -/
theorem Frame.support_injective_on_positive :
    Set.InjOn A.supportOwner (↑(Finset.univ.filter (fun i => 0 < A.advance i)) :
      Set (Fin A.rim.size)) := by
  let lastStep (i : Fin A.rim.size) (hi : 0 < A.advance i) : Fin (A.advance i) :=
    ⟨A.advance i - 1, by omega⟩
  have finish (i : Fin A.rim.size) (hi : 0 < A.advance i) :
      C.next (A.ownerAt hQ i (lastStep i hi).castSucc) = A.supportOwner i := by
    have hlast : (lastStep i hi).succ = Fin.last (A.advance i) := Fin.ext (by
      change A.advance i - 1 + 1 = A.advance i
      omega)
    rw [← A.ownerAt_next hQ ho, hlast, A.ownerAt_last]
  intro i hi j hj eq
  have posi := (Finset.mem_filter.mp hi).2
  have posj := (Finset.mem_filter.mp hj).2
  have st : A.ownerAt hQ i (lastStep i posi).castSucc =
      A.ownerAt hQ j (lastStep j posj).castSucc :=
    C.next_injective ((finish i posi).trans (eq.trans (finish j posj).symm))
  have same : (⟨i,lastStep i posi⟩ : Steps A) = ⟨j,lastStep j posj⟩ :=
    A.slot_owner_injective hQ ho st
  exact congrArg (fun p : Steps A => p.1) same

/-- Exact number of positive fans, using the same original owner labels as
the continuous support-price inequalities. -/
theorem Frame.positive_fans_eq :
    (Finset.univ.filter (fun i => 0 < A.advance i)).card =
      DiskCovering.N28.Lower.Classification.SupportPrice.single A + DiskCovering.N28.Lower.Classification.SupportPrice.multiple A := by
  let used := Finset.univ.filter fun a => 0 < A.multiplicity a
  have mem (i : Fin A.rim.size) : A.supportOwner i ∈ used := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨i,?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have bound := Finset.card_le_card_of_injOn A.supportOwner
    (t := used) (fun i _ => mem i) (A.support_injective_on_positive hQ ho)
  exact le_antisymm (bound.trans (DiskCovering.N28.Lower.Classification.SupportPrice.used_count A).symm.le) (A.positive_fans hQ ho)

/-- The advance word has exactly one zero for every repeated occurrence of
a supporting owner beyond its first. -/
theorem Frame.zero_count_eq :
    (Finset.univ.filter (fun i => A.advance i = 0)).card +
      (DiskCovering.N28.Lower.Classification.SupportPrice.single A + DiskCovering.N28.Lower.Classification.SupportPrice.multiple A) = A.rim.size := by
  rw [← A.positive_fans_eq hQ ho]
  have h := (Finset.univ : Finset (Fin A.rim.size)).card_filter_add_card_filter_not
    (fun i => A.advance i = 0)
  simpa only [Nat.pos_iff_ne_zero, Finset.card_univ, Fintype.card_fin] using h

end
end DiskCovering.N28.Lower.Classification.ActualCentral
