module

public import DiskCovering.N28.Lower.Minimality.FiveStarGeometry
public import DiskCovering.N28.Lower.Minimality.OwnerChords15
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence

@[expose] public section

/-! The complete five-star and the distinct original faces across the link
sides that are not on the outer boundary. -/
namespace DiskCovering.N28.Lower.Minimality.FiveStarPatch
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {z : Fin n}

structure Star (h : NormalizedCover d r) (hz : z ∉ unitBoundaryCells d) where
  link : Fin 5 → Neighbor d z
  face : Fin 5 ≃ IncidentFace d z
  cycle : ∀ i, (step h hz (link i)).next = link (finRotate 5 i) ∧
    face i = (step h hz (link i)).face

variable {h : NormalizedCover d r} {hz : z ∉ unitBoundaryCells d} (S : Star h hz)

theorem exists_star (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    Nonempty (Star h hz) := by
  obtain ⟨v,F,hF⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle h hz hd
  exact ⟨⟨v,F,hF⟩⟩

abbrev Star.vertex (i : Fin 5) : Fin n := (S.link i).val

theorem Star.vertex_injective : Function.Injective S.vertex := by
  intro i j eq
  apply S.face.injective
  rw [(S.cycle i).2,(S.cycle j).2,show S.link i=S.link j from Subtype.ext eq]

abbrev Star.side (j : Fin 5) : Fin n × Fin n := (S.vertex j,S.vertex (j+1))

theorem Star.face_vertices (j : Fin 5) : (S.face j).val.val = {z,S.vertex j,S.vertex (j+1)} := by
  rw [(S.cycle j).2,(step h hz (S.link j)).complete_faces,(S.cycle j).1,finRotate_apply]

theorem Star.face_edges (j : Fin 5) : directedEdges (positiveTriangle (S.face j).val) =
    {(z,S.vertex j),S.side j,(S.vertex (j+1),z)} := by
  rw [(S.cycle j).2,Geometry.UnitDiskVoronoi.VoronoiFullStar.step_edges h hz,(S.cycle j).1,finRotate_apply]

def Star.marked (C : BoundaryCycle d) : Finset (Fin 5) :=
  Finset.univ.filter fun j => S.side j ∈ outerEdges C

private theorem no_two_steps : ∀ k : Fin 5, k+1+1≠k := by decide +kernel

private theorem nonconsecutive : ∀ j k : Fin 5, j≠k →
    ∃ u ∈ ({j,j+1,k,k+1} : Finset (Fin 5)), ∃ v ∈ ({j,j+1,k,k+1} : Finset (Fin 5)),
      u≠v ∧ v≠u+1 ∧ u≠v+1 := by decide +kernel

/-- A face incident with two original link sites uses consecutive sites.
Three actual adjacencies would otherwise force a sixth face of the star. -/
theorem Star.consecutive {s : ℝ} (hs : NormalizedCover d s) (hp : PrivateWitnesses d s)
    (f : VoronoiFace d) {a b : Fin 5} (hne : a≠b)
    (ha : S.vertex a∈f.val) (hb : S.vertex b∈f.val) : b=a+1 ∨ a=b+1 := by
  have bc : VoronoiAdjacent d (S.vertex a) (S.vertex b) := ⟨S.vertex_injective.ne hne,
    f.witness,f.witness_mem hs.no_three_collinear _ ha,f.witness_mem hs.no_three_collinear _ hb⟩
  have ib := (S.link b).property
  obtain ⟨g,hg⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hs hp
    (S.link a).property bc ⟨ib.1.symm,ib.2.choose,ib.2.choose_spec.2,ib.2.choose_spec.1⟩
  let original : IncidentFace d z := ⟨g,by rw [hg]; simp⟩
  obtain ⟨k,hk⟩ := S.face.surjective original
  have eq : (S.face k).val=g := congrArg Subtype.val hk
  have lab {j : Fin 5} (hj : S.vertex j∈g.val) : j=k ∨ j=k+1 := by
    rw [←eq,S.face_vertices] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    exact (hj.resolve_left (S.link j).property.1.symm).imp
      (fun e => S.vertex_injective e) (fun e => S.vertex_injective e)
  have h₁ := lab (j:=a) (by rw [hg]; simp)
  have h₂ := lab (j:=b) (by rw [hg]; simp)
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> simp_all

theorem Star.back_face (C : BoundaryCycle d) (hr : r<1/2)
    (j : Fin 5) (hj : j∉S.marked C) :
    ∃ f : VoronoiFace d, (S.side j).swap∈directedEdges (positiveTriangle f) := by
  by_contra! hrev
  have hside : S.side j∈directedEdges (positiveTriangle (S.face j).val) := by
    rw [S.face_edges]; simp
  have ho : S.side j∈outerEdges C := by
    rw [←full_boundary_eq_outer C h hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hside⟩,
      fun hr => by
        obtain ⟨f,_,hf⟩:=Finset.mem_biUnion.mp hr
        exact hrev f hf⟩
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩)

abbrev Star.Unmarked (C : BoundaryCycle d) := ↥((S.marked C)ᶜ)

def Star.back (C : BoundaryCycle d) (hr : r<1/2) (j : S.Unmarked C) :=
  (S.back_face C hr j.val (Finset.mem_compl.mp j.property)).choose

theorem Star.back_edge (C : BoundaryCycle d) (hr : r<1/2) (j : S.Unmarked C) :
    (S.side j.val).swap∈directedEdges (positiveTriangle (S.back C hr j)) :=
  (S.back_face C hr j.val (Finset.mem_compl.mp j.property)).choose_spec

theorem Star.back_ends (C : BoundaryCycle d) (hr : r<1/2) (j : S.Unmarked C) :
    S.vertex j.val∈(S.back C hr j).val ∧ S.vertex (j.val+1)∈(S.back C hr j).val := by
  obtain ⟨_,_,ha,hb,_⟩ := directed_edge_owners h _ (S.back_edge C hr j)
  exact ⟨hb,ha⟩

theorem Star.back_not_incident (C : BoundaryCycle d) (hr : r<1/2) (j : S.Unmarked C) :
    z∉(S.back C hr j).val := by
  intro hm
  obtain ⟨k,hk⟩ := S.face.surjective ⟨S.back C hr j,hm⟩
  have eq : (S.face k).val = S.back C hr j := congrArg Subtype.val hk
  have he := S.back_edge C hr j
  rw [←eq,S.face_edges] at he
  simp only [Star.side,Prod.swap,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at he
  rcases he with ⟨a,_⟩|⟨a,b⟩|⟨_,b⟩
  · exact (S.link (j.val+1)).property.1 a.symm
  · have ha := S.vertex_injective a
    have hb := S.vertex_injective b
    exact no_two_steps j.val (by rw [ha]; exact hb.symm)
  · exact (S.link j.val).property.1 b.symm

theorem Star.back_injective {s : ℝ} (hs : NormalizedCover d s) (hp : PrivateWitnesses d s)
    (C : BoundaryCycle d) (hr : r<1/2) : Function.Injective (S.back C hr) := by
  intro j k he
  by_contra hne
  have diff : j.val≠k.val := fun eq => hne (Subtype.ext eq)
  obtain ⟨u,hu,v,hv,huv,h₁,h₂⟩ := nonconsecutive j.val k.val diff
  have mem {t : Fin 5} (ht : t∈({j.val,j.val+1,k.val,k.val+1} : Finset (Fin 5))) :
      S.vertex t∈(S.back C hr j).val := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact (S.back_ends C hr j).1
    · exact (S.back_ends C hr j).2
    · rw [he]; exact (S.back_ends C hr k).1
    · rw [he]; exact (S.back_ends C hr k).2
  exact (S.consecutive hs hp _ huv (mem hu) (mem hv)).elim h₁ h₂

/-- When no perimeter edge lies on the link, ten original perimeter
faces remain disjoint from the five-star and all of its back faces. -/
theorem Star.free_perimeter (C : BoundaryCycle d) (hr : r<1/2) (h15 : C.count=15)
    (outer : Fin C.count ↪ VoronoiFace d)
    (edge : ∀ j, (C.owner j,C.owner (C.next j)) ∈ directedEdges (positiveTriangle (outer j)))
    (h0 : (S.marked C).card=0) :
    ∃ T : Finset (Fin C.count), T.card=10 ∧ ∀ a∈T,
      z ∉ (outer a).val ∧ ∀ j, outer a ≠ S.back C hr j := by
  have offStar (a : Fin C.count) : z ∉ (outer a).val := by
    intro hzF
    obtain ⟨j,hj⟩ := S.face.surjective ⟨outer a,hzF⟩
    have eq : (S.face j).val=outer a := congrArg Subtype.val hj
    have he := edge a
    rw [←eq,S.face_edges] at he
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at he
    rcases he with ⟨ha,_⟩|⟨ha,hb⟩|⟨_,hb⟩
    · exact hz (ha ▸ C.owner_boundary a)
    · have hs : S.side j∈outerEdges C := Finset.mem_image.mpr
        ⟨a,Finset.mem_univ _,Prod.ext ha hb⟩
      have hp : 0 < (S.marked C).card := Finset.card_pos.mpr
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
      omega
    · exact hz (hb ▸ C.owner_boundary (C.next a))
  let bad : Finset (Fin C.count) := Finset.univ.filter fun a => ∃ j, outer a=S.back C hr j
  have choose_back (a : ↥bad) : ∃ j, outer a.val=S.back C hr j := (Finset.mem_filter.mp a.property).2
  choose label he using choose_back
  have label_inj : Function.Injective label := by
    intro a b eq
    exact Subtype.ext (outer.injective ((he a).trans ((congrArg (S.back C hr) eq).trans (he b).symm)))
  have hb := Fintype.card_le_of_injective label label_inj
  have hbad : bad.card ≤ 5 := by simpa [Star.Unmarked,Finset.card_compl,h0] using hb
  have hg : 10 ≤ badᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hg
  refine ⟨T,hcard,fun a ha => ⟨offStar a,?_⟩⟩
  intro j eq
  exact (Finset.mem_compl.mp (hT ha)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,eq⟩)

/-- Each actual perimeter edge has a different incident face when there
is no all-owner face. This keeps both types of area charges disjoint. -/
theorem perimeter {d : Fin 27 → Point} {r : ℝ} (C : BoundaryCycle d)
    (h : NormalizedCover d r) (hr : r<1/2) (h15 : C.count=15)
    (hc : DiskCovering.N28.Lower.Minimality.OwnerChords15.NoChord C h15) :
    ∃ f : Fin C.count ↪ VoronoiFace d,
      ∀ j, (C.owner j,C.owner (C.next j)) ∈ directedEdges (positiveTriangle (f j)) := by
  choose f hf using outer_edge_face C h hr
  refine ⟨⟨f,?_⟩,hf⟩
  intro a b eq
  let Q := (f a).val ∩ unitBoundaryCells d
  have hQ : Q.card ≤ 2 := by
    by_contra! hbad
    have hs : Q ⊆ (f a).val := Finset.inter_subset_left
    have qall : Q = (f a).val := Finset.eq_of_subset_of_card_le hs (by
      rw [(f a).card]; omega)
    exact DiskCovering.N28.Lower.Minimality.OwnerChords15.no_owner_face hc (f a) (qall ▸ Finset.inter_subset_right)
  have hedge (j : Fin C.count) (ej : f j=f a) : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j=Q := by
    obtain ⟨_,_,hl,hu,hn,_⟩ := directed_edge_owners h _ (hf j)
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Finset.mem_inter.mpr ⟨ej ▸ hl,C.owner_boundary _⟩
      · exact Finset.mem_inter.mpr ⟨ej ▸ hu,C.owner_boundary _⟩
    · rw [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.card_pair hn]
      exact hQ
  exact (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_injective C) (by omega) ((hedge a rfl).trans (hedge b eq.symm).symm)

end
end DiskCovering.N28.Lower.Minimality.FiveStarPatch
