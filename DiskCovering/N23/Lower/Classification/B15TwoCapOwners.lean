module

public import DiskCovering.N23.Lower.Classification.B15Caps
public import DiskCovering.N23.Lower.Classification.B15CentralConstraints
public import DiskCovering.N23.Lower.Classification.CapFanCensus
public import DiskCovering.N23.Lower.Classification.B15AdjacentFanCluster
meta import DiskCovering.N23.Lower.Classification.B15CentralConstraints
meta import DiskCovering.N23.Lower.Classification.CapFanCensus
meta import DiskCovering.N23.Lower.Classification.B15AdjacentFanCluster

@[expose] public section

/-! The original owners absent from all actual shallow fans are counted
using their complete original boundary stars. With two outer faces at
most two original owners can be absent. The proof distinguishes the
already classified short ears and the two faces of a genuine long cap;
no owner is deleted from the covering and no peeled graph is assumed.
-/
namespace DiskCovering.N23.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section

namespace B15TwoCapOwners

/-- A fixed four-position interval has only two interior positions.
This is an identity of original cyclic indices, not a cap catalogue. -/
theorem four_window_middle_check : ∀ b : Fin 16,b.val=15 → ∀ a j : Fin b.val,
    j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 → finRotate b.val j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 →
    (finRotate b.val).symm j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 →
    j=advance a 1 ∨ j=advance a 2 := by native_decide

theorem shape_subset_window {b : ℕ} (a : Fin b) (t side : Fin 2) :
    DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t side⊆DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 := by
  have hmem (k : Fin 4) : advance a k.val∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 :=
    Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have h0:=hmem 0
  have h1:=hmem 1
  have h2:=hmem 2
  have h3:=hmem 3
  have cases₂ : ∀ j : Fin 2, j=0 ∨ j=1 := by decide
  rcases cases₂ t with rfl | rfl <;> rcases cases₂ side with rfl | rfl
  · rw [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_zero]
    intro o ho
    simp only [window,Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · rw [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_one]
    intro o ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h3
  · rw [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_zero]
    intro o ho
    simp only [window,Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · rw [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_one]
    intro o ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h3

end B15TwoCapOwners

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

def fanOwnerUnion (hq : D.outsideCentral.card=0) : Finset (Fin D.B) :=
  Finset.univ.biUnion (D.fanOwners hq)

def missedFanOwners (hq : D.outsideCentral.card=0) : Finset (Fin D.B) :=
  Finset.univ\D.fanOwnerUnion hq

theorem mem_fanOwnerUnion (hq : D.outsideCentral.card=0) (o : Fin D.B) :
    o∈D.fanOwnerUnion hq ↔ ∃ i : Fin D.centralBoundary.size,o∈D.fanOwners hq i := by
  simp only [fanOwnerUnion,Finset.mem_biUnion,Finset.mem_univ,true_and]

/-- The union uses adjacency in the original cover. It is exactly the
set of original boundary owners adjacent to the original central shell. -/
theorem mem_fanOwnerUnion_iff_shell_neighbor (hq : D.outsideCentral.card=0) (o : Fin D.B) :
    o∈D.fanOwnerUnion hq ↔
      ∃ v∈D.centralShell,VoronoiAdjacent D.center v (D.boundary.owner o) := by
  constructor
  · intro ho
    obtain ⟨i,hi⟩:=(D.mem_fanOwnerUnion hq o).mp ho
    refine ⟨D.centralBoundary.vertex i,?_,D.fanOwners_adjacent hq i o hi⟩
    exact D.centralBoundary.vertex_mem i
  · rintro ⟨v,hv,hadj⟩
    change v ∈ D.centralBlock ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center at hv
    rw [←D.centralBoundary.vertex_image] at hv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨k,hk⟩:=D.outer_neighbor_in_fan hq i (mem_neighbors.mpr hadj)
      (D.boundary.owner_boundary o)
    apply (D.mem_fanOwnerUnion hq o).mpr
    refine ⟨i,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩⟩
    exact (D.owner_injective hk).symm

theorem missed_owner_faces_outer (hq : D.outsideCentral.card=0) {j : Fin D.B}
    (hj : j∈D.missedFanOwners hq) (f : D.Face) (hmem : D.boundary.owner j∈f.val) :
    f∈D.outerFaces := by
  by_contra hn
  have hf : f∈D.exteriorFaces := by
    apply (D.mem_exteriorFaces f).mpr
    intro hsub
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (D.centralBlock_interior (hsub hmem)))
      (D.boundary.owner_boundary j)
  obtain ⟨i,hi⟩:=D.nonouter_exterior_has_shallow hq f hf hn
  have hne : D.centralBoundary.vertex i≠D.boundary.owner j := by
    intro he
    exact D.centralVertex_inner i (he.symm ▸ D.boundary.owner_boundary j)
  have ha:=D.face_adjacent_members f hne hi hmem
  obtain ⟨k,hk⟩:=D.outer_neighbor_in_fan hq i (mem_neighbors.mpr ha)
    (D.boundary.owner_boundary j)
  apply (Finset.mem_sdiff.mp hj).2
  apply (D.mem_fanOwnerUnion hq j).mpr
  exact ⟨i,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(D.owner_injective hk).symm⟩⟩

def ownerStar (j : Fin D.B) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer D.boundary D.normalizedCover D.rho_half j

theorem ownerStar_face_outer (hq : D.outsideCentral.card=0) {j : Fin D.B}
    (hj : j∈D.missedFanOwners hq) (k : Fin ((D.ownerStar j).length-1)) :
    (D.ownerStar j).face k∈D.outerFaces := by
  apply D.missed_owner_faces_outer hq hj
  rw [(D.ownerStar j).face_vertices]
  simp

theorem outer_face_short_of_no_long (hB : D.B=15) (hl : D.longChordStarts.card=0)
    (f : D.Face) (hf : f∈D.outerFaces) :
    ∃ a∈D.shortEarStarts,D.outerIndices f=window a := by
  obtain ⟨a,ha | ⟨t,ht⟩⟩:=D.b15_outer_face_kind hB f hf
  · exact ⟨a,(D.mem_shortEarStarts a).mpr ⟨f,hf,ha⟩,ha⟩
  · have ha:=D.long_shape_chord hB f ht
    rw [Finset.card_eq_zero.mp hl] at ha
    exact (Finset.notMem_empty _ ha).elim

/-- Two consecutive faces of a complete outer star share an original
edge. Distinct short ears cannot do that, so a missed owner's star has
one face when there is no long cap. -/
theorem missed_owner_star_length_no_long (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (hl : D.longChordStarts.card=0) {j : Fin D.B}
    (hj : j∈D.missedFanOwners hq) : (D.ownerStar j).length=2 := by
  let P:=D.ownerStar j
  have hlen:=P.length_ge_two
  by_contra hn
  change P.length ≠ 2 at hn
  have hthree : 3≤P.length := by omega
  let k0 : Fin (P.length-1):=⟨0,by omega⟩
  let k1 : Fin (P.length-1):=⟨1,by omega⟩
  let v : Fin D.m:=P.vertex ⟨1,by omega⟩
  have hf:=D.ownerStar_face_outer hq hj k0
  have hg:=D.ownerStar_face_outer hq hj k1
  have hvf : v∈(P.face k0).val := by rw [P.face_vertices];simp [k0,v]
  have hvg : v∈(P.face k1).val := by rw [P.face_vertices];simp [k1,v]
  have hvouter:= (D.mem_outerFaces _).mp hf hvf
  obtain ⟨o,ho⟩:=(D.owner_iff v).mp hvouter
  have hjo : j≠o := by
    intro he
    have hvne:=P.vertex_ne ⟨1,by omega⟩
    apply hvne
    exact ho.symm.trans (congrArg D.boundary.owner he.symm)
  obtain ⟨a,ha,hfa⟩:=D.outer_face_short_of_no_long hB hl (P.face k0) hf
  obtain ⟨b,hb,hgb⟩:=D.outer_face_short_of_no_long hB hl (P.face k1) hg
  have hab : a≠b := by
    intro he
    have hfaces : P.face k0=P.face k1 := by
      apply Subtype.ext
      rw [←D.outerIndices_image _ hf,←D.outerIndices_image _ hg,hfa,hgb,he]
    have hidx:=congrArg Fin.val (P.face.injective hfaces)
    change (0 : ℕ)=1 at hidx
    omega
  have hsub : ({j,o} : Finset (Fin D.B))⊆window a∩window b := by
    intro x hx
    rw [←hfa,←hgb]
    apply Finset.mem_inter.mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · constructor <;> apply (D.mem_outerIndices _ _).mpr <;>
        rw [P.face_vertices] <;> simp
    · exact ⟨(D.mem_outerIndices _ _).mpr (ho.symm ▸ hvf),
        (D.mem_outerIndices _ _).mpr (ho.symm ▸ hvg)⟩
  have hlo:=Finset.card_le_card hsub
  have hhi:=D.short_ear_inter_le_one hB ha hb hab
  have hpair : ({j,o} : Finset (Fin D.B)).card=2 := by simp [hjo]
  omega

theorem missed_owner_is_short_tip (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (hl : D.longChordStarts.card=0) {j : Fin D.B} (hj : j∈D.missedFanOwners hq) :
    j∈D.shortEarStarts.image (finRotate D.B) := by
  let P:=D.ownerStar j
  have hlen:=D.missed_owner_star_length_no_long hB hq hl hj
  let k : Fin (P.length-1):=⟨0,by have h:=P.length_ge_two;omega⟩
  have hf:=D.ownerStar_face_outer hq hj k
  have hlast : (⟨1,by have h:=P.length_ge_two;omega⟩ : Fin P.length)=
      ⟨P.length-1,by have h:=P.length_ge_two;omega⟩ := Fin.ext (by change 1=P.length-1; change P.length=2 at hlen; omega)
  have hvertices : (P.face k).val={D.boundary.owner j,D.boundary.owner (D.boundary.next j),
      D.boundary.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary j)} := by
    rw [P.face_vertices]
    change {D.boundary.owner j,P.vertex ⟨0,_⟩,P.vertex ⟨1,_⟩}=_
    rw [P.first_eq,hlast,P.last_eq]
  let a:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary j
  have han : finRotate D.B a=j:=(finRotate D.B).apply_symm_apply j
  have hindices : D.outerIndices (P.face k)=window a := by
    ext o
    rw [D.mem_outerIndices,hvertices]
    simp only [window,han,D.boundary.next_eq_finRotate,D.owner_injective.eq_iff,
      Finset.mem_insert,Finset.mem_singleton,a]
    tauto
  exact Finset.mem_image.mpr ⟨a,(D.mem_shortEarStarts a).mpr ⟨P.face k,hf,hindices⟩,han⟩

theorem missed_owner_count_no_long (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (hl : D.longChordStarts.card=0) : (D.missedFanOwners hq).card≤D.shortEarStarts.card := by
  have hsub : D.missedFanOwners hq⊆D.shortEarStarts.image (finRotate D.B) :=
    fun _ hj=>D.missed_owner_is_short_tip hB hq hl hj
  have h:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (finRotate D.B).injective] at h
  exact h

namespace LongCap
variable {D} {a : Fin D.B} (P : D.LongCap a)

theorem ear_ne_outer (hB : D.B=15) : P.ear≠P.outer := by
  intro he
  have hindices : DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal 0=DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal 1 := by
    rw [←P.face_indices 0,←P.face_indices 1]
    exact congrArg D.outerIndices he
  have hcheck:=DiskCovering.N23.Lower.Classification.B15Caps.shape_unique_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB
  have ht : P.diagonal=0 ∨ P.diagonal=1 := by
    have h : ∀ t : Fin 2,t=0 ∨ t=1 := by decide
    exact h P.diagonal
  rcases ht with ht | ht
  · apply hcheck.2.2 a a P.diagonal
    simpa only [ht,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_zero,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_one]
      using hindices
  · apply hcheck.2.2 (advance a 1) a P.diagonal
    simpa only [ht,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_zero,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_one]
      using hindices

theorem two_cap_faces_complete (hB : D.B=15) (hc : D.capCount=2) :
    D.outerFaces={P.ear,P.outer} := by
  have hsub : ({P.ear,P.outer} : Finset D.Face)⊆D.outerFaces := by
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact P.face_outer 0
    · exact P.face_outer 1
  have hp : ({P.ear,P.outer} : Finset D.Face).card=2 := by simp [P.ear_ne_outer hB]
  have hfull : D.outerFaces.card=2:=hc
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

include P in
theorem two_cap_outer_indices_subset (hB : D.B=15) (hc : D.capCount=2)
    (f : D.Face) (hf : f∈D.outerFaces) : D.outerIndices f⊆DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 := by
  rw [P.two_cap_faces_complete hB hc] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · rw [show D.outerIndices P.ear=DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal 0 from P.face_indices 0]
    exact DiskCovering.N23.Lower.Classification.B15TwoCapOwners.shape_subset_window a P.diagonal 0
  · rw [show D.outerIndices P.outer=DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal 1 from P.face_indices 1]
    exact DiskCovering.N23.Lower.Classification.B15TwoCapOwners.shape_subset_window a P.diagonal 1

include P in
theorem two_cap_missed_owner_middle (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) {j : Fin D.B} (hj : j∈D.missedFanOwners hq) :
    j=advance a 1 ∨ j=advance a 2 := by
  let k:=(finRotate D.B).symm j
  have hkn : D.boundary.next k=j := by
    rw [D.boundary.next_eq_finRotate]
    exact (finRotate D.B).apply_symm_apply j
  have hf:=D.missed_owner_faces_outer hq hj (D.boundaryFace j) (D.boundaryFace_contains j).1
  have hg:=D.missed_owner_faces_outer hq hj (D.boundaryFace k)
    (hkn ▸ (D.boundaryFace_contains k).2)
  have hs:=P.two_cap_outer_indices_subset hB hc (D.boundaryFace j) hf
  have ht:=P.two_cap_outer_indices_subset hB hc (D.boundaryFace k) hg
  apply DiskCovering.N23.Lower.Classification.B15TwoCapOwners.four_window_middle_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a j
  · exact hs ((D.mem_outerIndices _ _).mpr (D.boundaryFace_contains j).1)
  · apply hs
    apply (D.mem_outerIndices _ _).mpr
    simpa only [D.boundary.next_eq_finRotate] using (D.boundaryFace_contains j).2
  · exact ht ((D.mem_outerIndices _ _).mpr (D.boundaryFace_contains k).1)

include P in
theorem two_cap_missed_owner_count (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) : (D.missedFanOwners hq).card≤2 := by
  have hsub : D.missedFanOwners hq⊆{advance a 1,advance a 2} := by
    intro j hj
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      P.two_cap_missed_owner_middle hB hc hq hj
  have hcard : ({advance a 1,advance a 2} : Finset (Fin D.B)).card≤2 := by
    by_cases he : advance a 1=advance a 2 <;> simp [he]
  exact (Finset.card_le_card hsub).trans hcard

end LongCap

theorem b15_two_cap_missed_owner_count (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) : (D.missedFanOwners hq).card≤2 := by
  by_cases hl : D.longChordStarts.card=0
  · have hs:=D.b15_cap_count_eq hB
    have h:=D.missed_owner_count_no_long hB hq hl
    omega
  · obtain ⟨a,ha⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hl)
    obtain ⟨P⟩:=D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
    exact P.two_cap_missed_owner_count hB hc hq

/-- All but at most two of the fifteen original owners occur in actual
shallow fans. The missing owners still remain in every circle budget. -/
theorem b15_two_cap_fanOwnerUnion_card (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) : 13≤(D.fanOwnerUnion hq).card := by
  have h:=D.b15_two_cap_missed_owner_count hB hc hq
  rw [missedFanOwners,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin] at h
  omega

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
