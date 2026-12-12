module

public import DiskCovering.N21.Lower.Classification.OuterCapEar
public import DiskCovering.N21.Lower.Classification.B13OuterResources

@[expose] public section

/-! Actual outer caps are connected to every B13 scalar role.  A cap is
extracted from a real nonlocal BB pair and has one actual BBB face; its
middle owner is proved unused by the convex Voronoi frontier.  Thus K=6
permits no cap, and K=7 permits only caps with both endpoints supported. -/

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length)

open scoped BigOperators
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

theorem b13_K6_cap_impossible (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) (hK : C.K=6)
    (E : C.ThreeOwnerCap) : False := by
  apply C.cap_K6_impossible hR hB hk hK E.owners (E.owners_card (Or.inl hB))
  · simpa only [B13Outer.Data.C4,B14Outer.Data.C4] using E.actual_arc_sum.le
  · exact E.supported_card_le_two (Or.inl hB)

/-- In the six-owner case every physical BB pair in an actual face is
consecutive in the original boundary cycle.  This closes all five cap
roles before the remaining annular fan classification. -/
theorem b13_K6_outer_pair_local (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) (hK : C.K=6)
    (f : D.Face) {i j : Fin D.B} (hij : i≠j)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    D.boundary.next i=j ∨ D.boundary.next j=i := by
  by_contra! h
  obtain ⟨E⟩ := C.b13_cap_of_actual_pair hR hB f hij h.1 h.2 hi hj
  exact C.b13_K6_cap_impossible hR hB hk hK E

namespace CompleteWheel

theorem b13_K7_cap_support_card (W : C.CompleteWheel)
    (hR : R≤(upperRadius : ℝ)) (hB : D.B=13)
    (hk : C.cycle.length=7) (hK : C.K=7) (E : C.ThreeOwnerCap) :
    (E.owners∩C.supportOwners).card=2 := by
  have hle := E.supported_card_le_two (Or.inl hB)
  by_contra hn
  have hsmall : (E.owners∩C.supportOwners).card=0 ∨
      (E.owners∩C.supportOwners).card=1 := by omega
  rcases hsmall with hz | ho
  · apply C.cap_K7_no_support_impossible hR hB hk hK E.owners
      (E.owners_card (Or.inl hB)) _ hz
    simpa only [B13Outer.Data.C4,B14Outer.Data.C4] using E.actual_arc_sum.le
  · apply cap_K7_one_support_impossible C W hR hB hk hK E.owners
      (E.owners_card (Or.inl hB)) _ ho
    simpa only [B13EnvelopePoint.Data.C4,B14Outer.Data.C4] using E.actual_arc_sum.le

/-- The only surviving cap role retains both actual endpoint support
owners.  The middle label is the same original unused owner throughout. -/
theorem b13_K7_cap_endpoints_supported (W : C.CompleteWheel)
    (hR : R≤(upperRadius : ℝ)) (hB : D.B=13)
    (hk : C.cycle.length=7) (hK : C.K=7) (E : C.ThreeOwnerCap) :
    E.first∈C.supportOwners ∧
      D.boundary.next (D.boundary.next E.first)∈C.supportOwners := by
  classical
  let P : Finset (Fin D.B) := {E.first,D.boundary.next (D.boundary.next E.first)}
  have hsub : E.owners∩C.supportOwners⊆P := by
    intro o ho
    have hm := (Finset.mem_inter.mp ho).1
    rw [E.owners_eq (Or.inl hB)] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | hm | rfl
    · simp [P]
    · exact False.elim (E.middle_unused (hm ▸ (Finset.mem_inter.mp ho).2))
    · simp [P]
  have hP : P.card≤2 := Finset.card_le_two
  have heq : E.owners∩C.supportOwners=P :=
    Finset.eq_of_subset_of_card_le hsub
      (hP.trans_eq (b13_K7_cap_support_card C W hR hB hk hK E).symm)
  have hfirst : E.first ∈ P := Finset.mem_insert_self _ _
  have hlast : D.boundary.next (D.boundary.next E.first) ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [← heq] at hfirst hlast
  exact ⟨(Finset.mem_inter.mp hfirst).2, (Finset.mem_inter.mp hlast).2⟩

end CompleteWheel
end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
