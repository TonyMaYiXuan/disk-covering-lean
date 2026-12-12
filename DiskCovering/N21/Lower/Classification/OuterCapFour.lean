module

public import DiskCovering.N21.Lower.Classification.OuterCapLinks
meta import DiskCovering.N21.Lower.Classification.OuterCapLinks

@[expose] public section

/-! The complete four-owner cap alternative for B14.  Both actual
triangulations are retained.  In either case both removed original owners
have no inner neighbor, hence neither can be an III support owner. -/

namespace DiskCovering.N21.Lower.Classification

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

def capIndex (i : Fin D.B) : Fin 4→Fin D.B := ![
  i,D.boundary.next i,D.boundary.next (D.boundary.next i),
  D.boundary.next (D.boundary.next (D.boundary.next i))]

def capSite (i : Fin D.B) (j : Fin 4) : Fin D.m := D.boundary.owner (D.capIndex i j)

theorem capIndex_injective (hB : D.B=13 ∨ D.B=14) (i : Fin D.B) :
    Function.Injective (D.capIndex i) := by
  have h : ∀ (n : ℕ), (n=13 ∨ n=14) → ∀ i : Fin n,
      Function.Injective (![i,finRotate n i,finRotate n (finRotate n i),
        finRotate n (finRotate n (finRotate n i))] : Fin 4→Fin n) := by
    intro n hn
    rcases hn with rfl | rfl <;> native_decide
  simpa only [capIndex,D.next_eq_rotate] using h D.B hB i

theorem capSite_injective (hB : D.B=13 ∨ D.B=14) (i : Fin D.B) :
    Function.Injective (D.capSite i) := D.owner_injective.comp (D.capIndex_injective hB i)

theorem capSite_boundary (i : Fin D.B) (j : Fin 4) : D.capSite i j∈D.boundaryOwners :=
  (D.owner_iff _).mpr ⟨D.capIndex i j,rfl⟩

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

theorem cap_four_left_diagonal_no_inner (hB : D.B=13 ∨ D.B=14)
    (i : Fin D.B) (f g : D.Face)
    (hf : f.val={D.capSite i 0,D.capSite i 1,D.capSite i 2})
    (hg : g.val={D.capSite i 0,D.capSite i 2,D.capSite i 3}) :
    D.NoInnerNeighbor (D.capIndex i 1) ∧ D.NoInnerNeighbor (D.capIndex i 2) := by
  have hsite := D.capSite_injective hB i
  have h01 := hsite.ne (by decide : (0 : Fin 4)≠1)
  have h02 := hsite.ne (by decide : (0 : Fin 4)≠2)
  have h03 := hsite.ne (by decide : (0 : Fin 4)≠3)
  have h12 := hsite.ne (by decide : (1 : Fin 4)≠2)
  have h13 := hsite.ne (by decide : (1 : Fin 4)≠3)
  have h23 := hsite.ne (by decide : (2 : Fin 4)≠3)
  have hfg : f≠g := by
    intro he
    have hm : D.capSite i 1∈g.val := by rw [←he,hf]; simp
    rw [hg] at hm
    simp [h01.symm,h12,h13] at hm
  refine ⟨?_,?_⟩
  · exact D.outer_ear_no_inner i f (by simpa [capSite,capIndex] using hf)
  · let S : Finset (Fin D.m) := {D.capSite i 0,D.capSite i 1,D.capSite i 3}
    have hfS : f.val⊆insert (D.capSite i 2) S := by
      rw [hf]
      simp [S,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    have hgS : g.val⊆insert (D.capSite i 2) S := by
      rw [hg]
      simp [S,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    apply D.no_inner_neighbor_of_closed_outer_faces (D.boundary.next i) S
    · simp [S,capSite,capIndex]
    · simp [S,capSite,capIndex]
    · change D.capSite i 2∉S
      simp [S,h02.symm,h12.symm,h23]
    · intro v hv
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact D.capSite_boundary i _
    · intro q hq ⟨s,hs,hsq⟩
      change D.capSite i 2∈q.val at hq
      change q.val⊆insert (D.capSite i 2) S
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · rcases D.pair_faces_exhausted h02 f g hfg
          (by rw [hf]; simp) (by rw [hf]; simp)
          (by rw [hg]; simp) (by rw [hg]; simp) q hsq hq with he | he
        · simpa only [he] using hfS
        · simpa only [he] using hgS
      · have he : q=f := D.boundary_pair_unique (D.boundary.next i) q f
          hsq hq (by simpa [capSite,capIndex] using
            (show D.capSite i 1∈f.val by rw [hf]; simp))
          (by simpa [capSite,capIndex] using
            (show D.capSite i 2∈f.val by rw [hf]; simp))
        simpa only [he] using hfS
      · have he : q=g := D.boundary_pair_unique (D.boundary.next (D.boundary.next i)) q g
          hq hsq (by simpa [capSite,capIndex] using
            (show D.capSite i 2∈g.val by rw [hg]; simp))
          (by simpa [capSite,capIndex] using
            (show D.capSite i 3∈g.val by rw [hg]; simp))
        simpa only [he] using hgS

theorem cap_four_right_diagonal_no_inner (hB : D.B=13 ∨ D.B=14)
    (i : Fin D.B) (f g : D.Face)
    (hf : f.val={D.capSite i 0,D.capSite i 1,D.capSite i 3})
    (hg : g.val={D.capSite i 1,D.capSite i 2,D.capSite i 3}) :
    D.NoInnerNeighbor (D.capIndex i 1) ∧ D.NoInnerNeighbor (D.capIndex i 2) := by
  have hsite := D.capSite_injective hB i
  have h01 := hsite.ne (by decide : (0 : Fin 4)≠1)
  have h02 := hsite.ne (by decide : (0 : Fin 4)≠2)
  have h03 := hsite.ne (by decide : (0 : Fin 4)≠3)
  have h12 := hsite.ne (by decide : (1 : Fin 4)≠2)
  have h13 := hsite.ne (by decide : (1 : Fin 4)≠3)
  have h23 := hsite.ne (by decide : (2 : Fin 4)≠3)
  have hfg : f≠g := by
    intro he
    have hm : D.capSite i 0∈g.val := by rw [←he,hf]; simp
    rw [hg] at hm
    simp [h01,h02,h03] at hm
  refine ⟨?_,?_⟩
  · let S : Finset (Fin D.m) := {D.capSite i 0,D.capSite i 2,D.capSite i 3}
    have hfS : f.val⊆insert (D.capSite i 1) S := by
      rw [hf]
      simp [S,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    have hgS : g.val⊆insert (D.capSite i 1) S := by
      rw [hg]
      simp [S,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    apply D.no_inner_neighbor_of_closed_outer_faces i S
    · simp [S,capSite,capIndex]
    · simp [S,capSite,capIndex]
    · change D.capSite i 1∉S
      simp [S,h01.symm,h12,h13]
    · intro v hv
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact D.capSite_boundary i _
    · intro q hq ⟨s,hs,hsq⟩
      change D.capSite i 1∈q.val at hq
      change q.val⊆insert (D.capSite i 1) S
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · have he : q=f := D.boundary_pair_unique i q f hsq hq
          (by simpa [capSite,capIndex] using
            (show D.capSite i 0∈f.val by rw [hf]; simp))
          (by simpa [capSite,capIndex] using
            (show D.capSite i 1∈f.val by rw [hf]; simp))
        simpa only [he] using hfS
      · have he : q=g := D.boundary_pair_unique (D.boundary.next i) q g hq hsq
          (by simpa [capSite,capIndex] using
            (show D.capSite i 1∈g.val by rw [hg]; simp))
          (by simpa [capSite,capIndex] using
            (show D.capSite i 2∈g.val by rw [hg]; simp))
        simpa only [he] using hgS
      · rcases D.pair_faces_exhausted h13 f g hfg
          (by rw [hf]; simp) (by rw [hf]; simp)
          (by rw [hg]; simp) (by rw [hg]; simp) q hq hsq with he | he
        · simpa only [he] using hfS
        · simpa only [he] using hgS
  · exact D.outer_ear_no_inner (D.boundary.next i) g
      (by simpa [capSite,capIndex] using hg)

theorem cap_four_left_diagonal_unused (hB : D.B=13 ∨ D.B=14)
    (i : Fin D.B) (f g : D.Face)
    (hf : f.val={D.capSite i 0,D.capSite i 1,D.capSite i 2})
    (hg : g.val={D.capSite i 0,D.capSite i 2,D.capSite i 3}) :
    D.capIndex i 1∉C.supportOwners ∧ D.capIndex i 2∉C.supportOwners  := by
  have h := cap_four_left_diagonal_no_inner hB i f g hf hg
  exact ⟨C.owner_unused_of_no_inner h.1,C.owner_unused_of_no_inner h.2⟩

theorem cap_four_right_diagonal_unused (hB : D.B=13 ∨ D.B=14)
    (i : Fin D.B) (f g : D.Face)
    (hf : f.val={D.capSite i 0,D.capSite i 1,D.capSite i 3})
    (hg : g.val={D.capSite i 1,D.capSite i 2,D.capSite i 3}) :
    D.capIndex i 1∉C.supportOwners ∧ D.capIndex i 2∉C.supportOwners  := by
  have h := cap_four_right_diagonal_no_inner hB i f g hf hg
  exact ⟨C.owner_unused_of_no_inner h.1,C.owner_unused_of_no_inner h.2⟩

structure FourOwnerCap (C : D.ActualAngularCycle) where
  first : Fin D.B
  left : D.Face
  right : D.Face
  triangulation :
    (left.val={D.capSite first 0,D.capSite first 1,D.capSite first 2} ∧
      right.val={D.capSite first 0,D.capSite first 2,D.capSite first 3}) ∨
    (left.val={D.capSite first 0,D.capSite first 1,D.capSite first 3} ∧
      right.val={D.capSite first 1,D.capSite first 2,D.capSite first 3})
  arc_bound : D.outerArc first (D.capIndex first 3)<(B14Outer.Data.C4 : ℝ)

namespace FourOwnerCap

variable {C} (E : C.FourOwnerCap)

def owners : Finset (Fin D.B) := D.outerBlock E.first (D.capIndex E.first 3)

theorem owners_eq (hB : D.B=14) :
    E.owners={D.capIndex E.first 0,D.capIndex E.first 1,
      D.capIndex E.first 2,D.capIndex E.first 3} := by
  have h : ∀ i : Fin 14,
      DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i (finRotate 14 (finRotate 14 (finRotate 14 i)))=
        {i,finRotate 14 i,finRotate 14 (finRotate 14 i),
          finRotate 14 (finRotate 14 (finRotate 14 i))} := by native_decide
  have h' : ∀ (n : ℕ),n=14 → ∀ i : Fin n,
      DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i (finRotate n (finRotate n (finRotate n i)))=
        {i,finRotate n i,finRotate n (finRotate n i),
          finRotate n (finRotate n (finRotate n i))} := by
    intro n hn
    subst n
    exact h
  simpa [owners,outerBlock,capIndex,D.next_eq_rotate] using h' D.B hB E.first

theorem owners_card (hB : D.B=14) : E.owners.card=4 := by
  rw [E.owners_eq hB]
  have hi := D.capIndex_injective (Or.inr hB) E.first
  have h01 := hi.ne (by decide : (0 : Fin 4)≠1)
  have h02 := hi.ne (by decide : (0 : Fin 4)≠2)
  have h03 := hi.ne (by decide : (0 : Fin 4)≠3)
  have h12 := hi.ne (by decide : (1 : Fin 4)≠2)
  have h13 := hi.ne (by decide : (1 : Fin 4)≠3)
  have h23 := hi.ne (by decide : (2 : Fin 4)≠3)
  simp [h01,h02,h03,h12,h13,h23]

theorem actual_arc_sum : (∑ o∈E.owners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<(B14Outer.Data.C4 : ℝ) := E.arc_bound

theorem middle_no_inner (hB : D.B=14) :
    D.NoInnerNeighbor (D.capIndex E.first 1) ∧
      D.NoInnerNeighbor (D.capIndex E.first 2) := by
  rcases E.triangulation with hh | hh
  · exact cap_four_left_diagonal_no_inner (Or.inr hB) E.first E.left E.right hh.1 hh.2
  · exact cap_four_right_diagonal_no_inner (Or.inr hB) E.first E.left E.right hh.1 hh.2

theorem middle_unused (hB : D.B=14) :
    D.capIndex E.first 1∉C.supportOwners ∧ D.capIndex E.first 2∉C.supportOwners := by
  rcases E.triangulation with hh | hh
  · exact C.cap_four_left_diagonal_unused (Or.inr hB) E.first E.left E.right hh.1 hh.2
  · exact C.cap_four_right_diagonal_unused (Or.inr hB) E.first E.left E.right hh.1 hh.2

theorem supported_card_le_two (hB : D.B=14) :
    (E.owners∩C.supportOwners).card≤2 := by
  have hm := E.middle_unused hB
  have hsub : E.owners∩C.supportOwners⊆{D.capIndex E.first 0,D.capIndex E.first 3} := by
    intro o ho
    have hh := Finset.mem_inter.mp ho
    rw [E.owners_eq hB] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
    rcases hh.1 with rfl | he | he | rfl
    · exact Or.inl rfl
    · exact (hm.1 (he ▸ hh.2)).elim
    · exact (hm.2 (he ▸ hh.2)).elim
    · exact Or.inr rfl
  have hc := Finset.card_le_card hsub
  have hp : ({D.capIndex E.first 0,D.capIndex E.first 3} : Finset (Fin D.B)).card≤2 :=
    Finset.card_le_two
  omega

end FourOwnerCap

theorem fourteen_four_block_gate : ∀ i j : Fin 14,
    i≠j → finRotate 14 i≠j → finRotate 14 j≠i →
    (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j).card≤4 →
      j=finRotate 14 (finRotate 14 i) ∨
      j=finRotate 14 (finRotate 14 (finRotate 14 i)) := by native_decide

/-- Every nonlocal B14 BB pair cuts off a three- or four-owner actual pure
cap.  Both original circular directions and both actual four-gon fillings
are included. -/
theorem b14_cap_of_actual_pair (hR : R≤(upperRadius : ℝ)) (hB : D.B=14)
    (f : D.Face) {i j : Fin D.B} (hij : i≠j)
    (hnext : D.boundary.next i≠j) (hprev : D.boundary.next j≠i)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    Nonempty C.ThreeOwnerCap ∨ Nonempty C.FourOwnerCap := by
  have gate : ∀ (n : ℕ),n=14 → ∀ a b : Fin n,
      a≠b → finRotate n a≠b → finRotate n b≠a →
      (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block a b).card≤4 →
        b=finRotate n (finRotate n a) ∨
        b=finRotate n (finRotate n (finRotate n a)) := by
    intro n hn
    subst n
    exact fourteen_four_block_gate
  have build (a b : Fin D.B) (hab : a≠b)
      (hnext : D.boundary.next a≠b) (hprev : D.boundary.next b≠a)
      (haf : D.boundary.owner a∈f.val) (hbf : D.boundary.owner b∈f.val)
      (hshort : D.outerArc a b<(B14Outer.Data.C4 : ℝ) ∧
        (D.outerBlock a b).card+10≤D.B) :
      Nonempty C.ThreeOwnerCap ∨ Nonempty C.FourOwnerCap := by
    have hcard : (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block a b).card≤4 := by
      change (D.outerBlock a b).card≤4
      omega
    have hindex := gate D.B hB a b hab
      (by simpa only [D.next_eq_rotate] using hnext)
      (by simpa only [D.next_eq_rotate] using hprev) hcard
    have hsite := D.capSite_injective (Or.inr hB) a
    have h01 := hsite.ne (by decide : (0 : Fin 4)≠1)
    have h02 := hsite.ne (by decide : (0 : Fin 4)≠2)
    have h03 := hsite.ne (by decide : (0 : Fin 4)≠3)
    have h12 := hsite.ne (by decide : (1 : Fin 4)≠2)
    have h13 := hsite.ne (by decide : (1 : Fin 4)≠3)
    have h23 := hsite.ne (by decide : (2 : Fin 4)≠3)
    rcases hindex with he | he
    · have he' : b=D.capIndex a 2 := by simpa [capIndex,D.next_eq_rotate] using he
      have hca : VoronoiAdjacent D.center (D.capSite a 2) (D.capSite a 0) :=
        ⟨h02.symm,D.witness f,D.witness_nearest f (by simpa [capSite,he'] using hbf),
          D.witness_nearest f haf⟩
      obtain ⟨g,hg⟩ := C.actual_outer_triangle hR (Or.inr (Or.inr hB))
        (D.capSite a 0) (D.capSite a 1) (D.capSite a 2) h01 h12 h02
        (D.capSite_boundary a 0) (D.capSite_boundary a 1) (D.capSite_boundary a 2)
        (D.owner_adjacent_next a) (D.owner_adjacent_next (D.boundary.next a)) hca
      refine Or.inl ⟨{ first := a, face := g, face_eq := ?_, arc_bound := ?_ }⟩
      · simpa [capSite,capIndex] using hg
      · simpa [he',capIndex] using hshort.1
    · have he' : b=D.capIndex a 3 := by simpa [capIndex,D.next_eq_rotate] using he
      have hda : VoronoiAdjacent D.center (D.capSite a 3) (D.capSite a 0) :=
        ⟨h03.symm,D.witness f,D.witness_nearest f (by simpa [capSite,he'] using hbf),
          D.witness_nearest f haf⟩
      have hquad := C.actual_outer_quadrilateral hR (Or.inr (Or.inr hB))
        (D.capSite a 0) (D.capSite a 1) (D.capSite a 2) (D.capSite a 3)
        h01 h02 h03 h12 h13 h23
        (D.capSite_boundary a 0) (D.capSite_boundary a 1)
        (D.capSite_boundary a 2) (D.capSite_boundary a 3)
        (D.owner_adjacent_next a) (D.owner_adjacent_next (D.boundary.next a))
        (D.owner_adjacent_next (D.boundary.next (D.boundary.next a))) hda
      rcases hquad with ⟨g,h,hg,hh⟩ | ⟨g,h,hg,hh⟩
      · refine Or.inr ⟨⟨a, g, h, Or.inl ⟨hg,hh⟩, ?_⟩⟩
        simpa only [he'] using hshort.1
      · refine Or.inr ⟨⟨a, g, h, Or.inr ⟨hg,hh⟩, ?_⟩⟩
        simpa only [he'] using hshort.1
  rcases D.actual_outer_pair_short hR (by omega) f hij hi hj with hs | hs
  · exact build i j hij hnext hprev hi hj hs
  · exact build j i hij.symm hprev hnext hj hi hs

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
