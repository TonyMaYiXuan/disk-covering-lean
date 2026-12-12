module

public import DiskCovering.N22.Lower.Classification.AllSiteLinks
public import DiskCovering.N22.Lower.Classification.OutsideFaceTypes
public import DiskCovering.N22.Lower.Classification.D3WheelResources
public import DiskCovering.N22.Lower.Residual.D3InnerEarLower
meta import DiskCovering.N22.Lower.Classification.AllSiteLinks
meta import DiskCovering.N22.Lower.Classification.OutsideFaceTypes
meta import DiskCovering.N22.Lower.Classification.D3WheelResources
meta import DiskCovering.N22.Lower.Residual.D3InnerEarLower

@[expose] public section

/-!
Actual outer-ear structure.  A three-consecutive-owner face leaves its
middle owner only the two boundary neighbors: the actual owner link is
connected and its two endpoints already form an edge.  The middle owner
therefore cannot support C.  In D3 the full-wheel resource forces both
ear endpoints to be supports, and the real C4/C6 resource gates exclude
two distinct ears.  No ear or support identity is assumed by a record.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section

private theorem two_degree_one_adjacent_exhaust {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (a b : V) (hab : G.Adj a b) (ha : G.degree a=1) (hb : G.degree b=1) :
    ∀ x:V,x=a ∨ x=b := by
  have hna (x : V) (hx : G.Adj a x) : x=b := by
    exact Finset.card_le_one_iff.mp (show (G.neighborFinset a).card≤1 by
      rw [G.card_neighborFinset_eq_degree,ha])
      ((G.mem_neighborFinset a x).mpr hx) ((G.mem_neighborFinset a b).mpr hab)
  have hnb (x : V) (hx : G.Adj b x) : x=a := by
    exact Finset.card_le_one_iff.mp (show (G.neighborFinset b).card≤1 by
      rw [G.card_neighborFinset_eq_degree,hb])
      ((G.mem_neighborFinset b x).mpr hx) ((G.mem_neighborFinset b a).mpr hab.symm)
  have hstep {x y:V} (hx:x=a ∨ x=b) (hxy:G.Adj x y) : y=a ∨ y=b := by
    rcases hx with rfl | rfl
    · exact Or.inr (hna y hxy)
    · exact Or.inl (hnb y hxy)
  have hwalk {x y:V} (p:G.Walk x y) : (x=a ∨ x=b) → y=a ∨ y=b := by
    induction p with
    | nil => exact id
    | cons hxy p ih => intro hx; exact ih (hstep hx hxy)
  intro x
  obtain ⟨p⟩ := hconn.preconnected a x
  exact hwalk p (Or.inl rfl)

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def ownerPrevious (i : Fin D.B) : Fin D.B := (finRotate D.B).symm i

theorem owner_next_previous (i : Fin D.B) : D.boundary.next (D.ownerPrevious i)=i := by
  rw [D.boundary_next_eq_rotate]
  exact (finRotate D.B).apply_symm_apply i

theorem owner_previous_next (i : Fin D.B) : D.ownerPrevious (D.boundary.next i)=i := by
  rw [D.boundary_next_eq_rotate]
  exact (finRotate D.B).symm_apply_apply i

def earOwnerSet (i : Fin D.B) : Finset (Fin D.B) :=
  {D.ownerPrevious i,i,D.boundary.next i}

def OuterEar (i : Fin D.B) : Prop := ∃ f:D.Face,
  f.val={D.boundary.owner (D.ownerPrevious i),D.boundary.owner i,
    D.boundary.owner (D.boundary.next i)}

def outerEarCenters : Finset (Fin D.B) := Finset.univ.filter D.OuterEar

theorem earOwnerSet_card (hB : D.B=14) (i : Fin D.B) : (D.earOwnerSet i).card=3 := by
  have h : ∀ n:ℕ,n=14 → ∀ i:Fin n,
      ({(finRotate n).symm i,i,finRotate n i}:Finset (Fin n)).card=3 := by
    intro n hn
    subst n
    native_decide
  simpa only [earOwnerSet,ownerPrevious,D.boundary_next_eq_rotate] using h D.B hB i

theorem ear_face_members {i : Fin D.B} {f : D.Face}
    (hf : f.val={D.boundary.owner (D.ownerPrevious i),D.boundary.owner i,
      D.boundary.owner (D.boundary.next i)}) :
    ∀ o∈D.earOwnerSet i,D.boundary.owner o∈f.val := by
  intro o ho
  simp only [earOwnerSet,Finset.mem_insert,Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl <;> rw [hf] <;> simp

/-- The actual boundary link is already exhausted by its two degree-one
endpoints when they belong to this same original ear face. -/
theorem outerEar_tip_neighbor (i : Fin D.B) (hear : D.OuterEar i)
    (x : Fin D.m) (hx : VoronoiAdjacent D.center (D.boundary.owner i) x) :
    x=D.boundary.owner (D.ownerPrevious i) ∨ x=D.boundary.owner (D.boundary.next i) := by
  obtain ⟨f,hf⟩ := hear
  let G := activeLink D.center (D.boundary.owner i)
  let a := D.previousOwnerNeighbor i
  let b := D.nextOwnerNeighbor i
  have hab : G.Adj a b := by
    apply (activeLink_adj_iff a b).mpr
    refine ⟨D.owner_link_endpoints_ne i,f,?_,?_,?_⟩
    all_goals rw [hf]; simp [a,b,previousOwnerNeighbor,nextOwnerNeighbor,ownerPrevious]
  have ha : G.degree a=1 := by
    rw [D.all_site_activeLink_degree]
    exact ite_eq_left ((D.owner_link_boundary_neighbor_iff i a).2 (Or.inl rfl))
  have hb : G.degree b=1 := by
    rw [D.all_site_activeLink_degree]
    exact ite_eq_left ((D.owner_link_boundary_neighbor_iff i b).2 (Or.inr rfl))
  have h := two_degree_one_adjacent_exhaust G (D.all_site_activeLink_connected _)
    a b hab ha hb (⟨x,hx⟩ : Neighbor D.center (D.boundary.owner i))
  rcases h with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

theorem fourteen_adjacent_outerEars_impossible (hB : D.B=14)
    (i : Fin D.B) (hi : D.OuterEar i) (hn : D.OuterEar (D.boundary.next i)) : False := by
  obtain ⟨f,hf⟩ := hn
  have hneq : D.boundary.next (D.boundary.next i)≠i :=
    D.boundary.next_next_ne_self (by change 2 < D.B; omega) i
  have hadj : VoronoiAdjacent D.center (D.boundary.owner i)
      (D.boundary.owner (D.boundary.next (D.boundary.next i))) := by
    refine ⟨D.owner_injective.ne hneq.symm,D.witness f,
      D.witness_nearest f ?_,D.witness_nearest f ?_⟩
    · rw [hf,D.owner_previous_next]; simp
    · rw [hf]; simp
  have hnindices : D.boundary.next (D.boundary.next i)≠D.ownerPrevious i ∧
      D.boundary.next (D.boundary.next i)≠D.boundary.next i := by
    have h : ∀ n:ℕ,n=14 → ∀ i:Fin n,
        finRotate n (finRotate n i)≠(finRotate n).symm i ∧
        finRotate n (finRotate n i)≠finRotate n i := by
      intro n hn
      subst n
      native_decide
    simpa only [D.boundary_next_eq_rotate,ownerPrevious] using h D.B hB i
  rcases D.outerEar_tip_neighbor i hi _ hadj with h | h
  · exact hnindices.1 (D.owner_injective h)
  · exact hnindices.2 (D.owner_injective h)

private theorem fourteen_ear_pair_cases (hB : D.B=14) (i j : Fin D.B) (hij : i≠j) :
    D.boundary.next i=j ∨ D.boundary.next j=i ∨
      Disjoint (D.earOwnerSet i) (D.earOwnerSet j) ∨
      ((D.earOwnerSet i∪D.earOwnerSet j).card=5 ∧
        ∃ o,o∈D.earOwnerSet i ∧ o∈D.earOwnerSet j) := by
  have h : ∀ n:ℕ,n=14 → ∀ i j:Fin n,i≠j →
      finRotate n i=j ∨ finRotate n j=i ∨
      Disjoint ({(finRotate n).symm i,i,finRotate n i}:Finset (Fin n))
        ({(finRotate n).symm j,j,finRotate n j}:Finset (Fin n)) ∨
      ((({(finRotate n).symm i,i,finRotate n i}:Finset (Fin n))∪
        {(finRotate n).symm j,j,finRotate n j}).card=5 ∧
        ∃ o,o∈({(finRotate n).symm i,i,finRotate n i}:Finset (Fin n)) ∧
          o∈({(finRotate n).symm j,j,finRotate n j}:Finset (Fin n))) := by
    intro n hn
    subst n
    native_decide
  simpa only [earOwnerSet,ownerPrevious,D.boundary_next_eq_rotate] using h D.B hB i j hij

namespace ActualAngularCycle
open Residual.Classification.StrictVoronoiCover.ActualAngularCycle (fourteen_seven_full_wheel)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem outerEar_tip_not_support (i : Fin D.B) (hi : D.OuterEar i) :
    i∉C.supportOwners := by
  intro hs
  obtain ⟨j,hj⟩ := (C.mem_supportOwners i).mp hs
  let S := C.support j
  have ha : C.cycle.vertex j∈S.outside.val := by rw [S.outside_eq]; simp
  have ho : D.boundary.owner i∈S.outside.val := by rw [S.outside_eq,hj]; simp
  have hne : D.boundary.owner i≠C.cycle.vertex j := by
    intro h
    exact C.vertex_is_interior j (h ▸ D.owner_mem_boundaryOwners i)
  have hadj : VoronoiAdjacent D.center (D.boundary.owner i) (C.cycle.vertex j) :=
    ⟨hne,D.witness S.outside,D.witness_nearest S.outside ho,D.witness_nearest S.outside ha⟩
  rcases D.outerEar_tip_neighbor i hi _ hadj with h | h
  · exact C.vertex_is_interior j (h.symm ▸ D.owner_mem_boundaryOwners _)
  · exact C.vertex_is_interior j (h.symm ▸ D.owner_mem_boundaryOwners _)

theorem fourteen_outerEar_endpoints_supported (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin D.B) (hi : D.OuterEar i) :
    D.ownerPrevious i∈C.supportOwners ∧ D.boundary.next i∈C.supportOwners := by
  obtain ⟨f,hf⟩ := hi
  have htwo := C.d3_wheel_ear_has_two_supports hB hk ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.fourteen_seven_full_wheel C) hB hk)
    f (D.earOwnerSet i) (D.earOwnerSet_card hB i) (D.ear_face_members hf)
  have hcenter := C.outerEar_tip_not_support i ⟨f,hf⟩
  have hmake (a b : Fin D.B)
      (hset : D.earOwnerSet i={a,i,b}) : a∈C.supportOwners := by
    by_contra ha
    have hsub : D.earOwnerSet i∩C.supportOwners⊆{b} := by
      intro o ho
      have hos := (Finset.mem_inter.mp ho).2
      have hom := (Finset.mem_inter.mp ho).1
      rw [hset] at hom
      simp only [Finset.mem_insert,Finset.mem_singleton] at hom
      rcases hom with rfl | rfl | h
      · exact False.elim (ha hos)
      · exact False.elim (hcenter hos)
      · exact Finset.mem_singleton.mpr h
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    omega
  constructor
  · exact hmake (D.ownerPrevious i) (D.boundary.next i) rfl
  · apply hmake (D.boundary.next i) (D.ownerPrevious i)
    ext o
    simp [earOwnerSet,or_comm,or_left_comm,or_assoc]

theorem fourteen_two_outerEars_impossible (hB : D.B=14) (hk : C.cycle.length=7)
    (i j : Fin D.B) (hij : i≠j) (hi : D.OuterEar i) (hj : D.OuterEar j) : False := by
  rcases D.fourteen_ear_pair_cases hB i j hij with h | h | hdis | ⟨hcard,o,hoi,hoj⟩
  · exact D.fourteen_adjacent_outerEars_impossible hB i hi (h.symm ▸ hj)
  · exact D.fourteen_adjacent_outerEars_impossible hB j hj (h.symm ▸ hi)
  · obtain ⟨f,hf⟩ := hi
    obtain ⟨g,hg⟩ := hj
    exact D.disjoint_owner_faces_impossible hB f g (D.earOwnerSet i) (D.earOwnerSet j)
      (D.earOwnerSet_card hB i) (D.earOwnerSet_card hB j) hdis
      (D.ear_face_members hf) (D.ear_face_members hg)
  · let S := D.earOwnerSet i∪D.earOwnerSet j
    have hsi : i∉C.supportOwners := C.outerEar_tip_not_support i hi
    have hsj : j∉C.supportOwners := C.outerEar_tip_not_support j hj
    have hendsi := C.fourteen_outerEar_endpoints_supported hB hk i hi
    have hendsj := C.fourteen_outerEar_endpoints_supported hB hk j hj
    have hused : S∩C.supportOwners=S\{i,j} := by
      ext p
      simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
        not_or]
      constructor
      · rintro ⟨hp,hpU⟩
        exact ⟨hp,⟨fun h => hsi (h ▸ hpU),fun h => hsj (h ▸ hpU)⟩⟩
      · rintro ⟨hp,hpi,hpj⟩
        refine ⟨hp,?_⟩
        rcases Finset.mem_union.mp hp with hp | hp
        · simp only [earOwnerSet,Finset.mem_insert,Finset.mem_singleton] at hp
          rcases hp with rfl | h | rfl
          · exact hendsi.1
          · exact False.elim (hpi h)
          · exact hendsi.2
        · simp only [earOwnerSet,Finset.mem_insert,Finset.mem_singleton] at hp
          rcases hp with rfl | h | rfl
          · exact hendsj.1
          · exact False.elim (hpj h)
          · exact hendsj.2
    have hcenters : ({i,j}:Finset (Fin D.B))⊆S := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_union_left _ (by simp [earOwnerSet])
      · have h := Finset.mem_singleton.mp hp
        subst p
        exact Finset.mem_union_right _ (by simp [earOwnerSet])
    have husedcard : (S∩C.supportOwners).card=3 := by
      rw [hused,Finset.card_sdiff_of_subset hcenters]
      change (D.earOwnerSet i∪D.earOwnerSet j).card-({i,j}:Finset (Fin D.B)).card=3
      rw [hcard]
      simp [hij]
    obtain ⟨f,hf⟩ := hi
    obtain ⟨g,hg⟩ := hj
    have hfan : D.OwnerFanAt (D.boundary.owner o) S := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ⟨f,D.ear_face_members hf o hoi,D.ear_face_members hf p hp⟩
      · exact ⟨g,D.ear_face_members hg o hoj,D.ear_face_members hg p hp⟩
    exact C.d3_wheel_double_ear_impossible hB hk ((Residual.Classification.StrictVoronoiCover.ActualAngularCycle.fourteen_seven_full_wheel C) hB hk)
      o S hcard husedcard hfan

/-- In the actual D3 complex, the original outer-owner circle has either
no ear or one uniquely identified actual ear. -/
theorem fourteen_outerEar_count_le_one (hB : D.B=14) (hk : C.cycle.length=7) :
    D.outerEarCenters.card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  exact C.fourteen_two_outerEars_impossible hB hk i j hij
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem fourteen_outerEar_alternative (hB : D.B=14) (hk : C.cycle.length=7) :
    (∀ i,¬D.OuterEar i) ∨ ∃ i,D.OuterEar i ∧ ∀ j,D.OuterEar j → j=i := by
  by_cases hex : ∃ i,D.OuterEar i
  · obtain ⟨i,hi⟩ := hex
    right
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra hji
    exact C.fourteen_two_outerEars_impossible hB hk j i hji hj hi
  · left
    intro i hi
    exact hex ⟨i,hi⟩

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
