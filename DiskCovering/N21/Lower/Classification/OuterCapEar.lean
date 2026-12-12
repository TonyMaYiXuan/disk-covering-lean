module

public import DiskCovering.N21.Lower.Classification.OuterCapGeometry
meta import DiskCovering.N21.Lower.Classification.OuterCapGeometry
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
meta import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
meta import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-!
The three-owner outer cap is one actual BBB face.  Its middle owner has
only its two original boundary neighbors.  The latter statement is proved
from the connected frontier of the real convex Voronoi cell: the unit arc
and the two boundary edges form a closed component; any further neighbor
would form a disjoint nonempty closed component.  Thus the middle owner
cannot support an III boundary edge.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.UnitDiskVoronoi.VoronoiWalkChains
open Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem next_eq_rotate (i : Fin D.B) : D.boundary.next i=finRotate D.B i := by
  apply Fin.ext
  rw [finRotate_val]
  rfl

theorem owner_adjacent_next (i : Fin D.B) :
    VoronoiAdjacent D.center (D.boundary.owner i)
      (D.boundary.owner (D.boundary.next i)) :=
  ⟨D.boundary.neighbor_labels_ne (by
      have := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) i,
    D.boundary.switch i,(D.boundary.switch_cells i).1,(D.boundary.switch_cells i).2⟩

/-- A boundary edge has only its one physical face.  A point simultaneously
shared by its endpoints and a label outside that face is impossible. -/
theorem boundary_pair_excludes_other (i : Fin D.B) (f : D.Face)
    (hi : D.boundary.owner i∈f.val)
    (hj : D.boundary.owner (D.boundary.next i)∈f.val)
    {v : Fin D.m} (hv : v∉f.val) {p : Point}
    (hpi : VoronoiCell D.center (D.boundary.owner i) p)
    (hpj : VoronoiCell D.center (D.boundary.owner (D.boundary.next i)) p)
    (hpv : VoronoiCell D.center v p) : False := by
  have hij := (D.owner_adjacent_next i).1
  have hiv : D.boundary.owner i≠v := fun he=>hv (he ▸ hi)
  have hjv : D.boundary.owner (D.boundary.next i)≠v := fun he=>hv (he ▸ hj)
  obtain ⟨g,hg,_⟩ := D.triple_tie_exhaustive hij hjv hiv hpi hpj hpv
  have he : g=f := Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique
    D.normalizedCover hij (D.boundary.switch_unit i)
    (D.boundary.switch_cells i).1 (D.boundary.switch_cells i).2 g f
    (by rw [hg]; simp) (by rw [hg]; simp) hi hj
  apply hv
  rw [←he,hg]
  simp

/-- The real cell of the middle owner of a BBB ear has no other physical
neighbor.  This does not assume a combinatorial boundary-link path. -/
theorem outer_ear_neighbors (i : Fin D.B) (f : D.Face)
    (hf : f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
      D.boundary.owner (D.boundary.next (D.boundary.next i))})
    {v : Fin D.m}
    (hv : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next i)) v) :
    v=D.boundary.owner i ∨
      v=D.boundary.owner (D.boundary.next (D.boundary.next i)) := by
  classical
  let a := D.boundary.owner i
  let b := D.boundary.owner (D.boundary.next i)
  let c := D.boundary.owner (D.boundary.next (D.boundary.next i))
  by_contra! hother
  have hother' : v≠b ∧ v≠a ∧ v≠c := ⟨hv.1.symm,hother.1,hother.2⟩
  let Piece : Fin D.m→Set Point := fun j=>
    {p | VoronoiCell D.center b p ∧ VoronoiCell D.center j p}
  let U : Set Point := {p | VoronoiCell D.center b p ∧ sqNorm p=1}
  let A : Set Point := (U∪Piece a)∪Piece c
  let B : Set Point := ⋃ j : Fin D.m,
    if j≠b ∧ j≠a ∧ j≠c then Piece j else ∅
  have hPiece (j : Fin D.m) : IsClosed (Piece j) :=
    (voronoiCell_isClosed D.center b).inter (voronoiCell_isClosed D.center j)
  have hU : IsClosed U := (voronoiCell_isClosed D.center b).inter
    (isClosed_eq (by fun_prop [sqNorm]) continuous_const)
  have hA : IsClosed A := (hU.union (hPiece a)).union (hPiece c)
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : j≠b ∧ j≠a ∧ j≠c <;> simp [hj,hPiece]
  have unit_neighbor (j : Fin D.m) (hjb : j≠b) {p : Point}
      (hp : sqNorm p=1) (hpb : VoronoiCell D.center b p)
      (hpj : VoronoiCell D.center j p) : j=a ∨ j=c := by
    have hjB : j∈D.boundaryOwners := by
      change j∈unitBoundaryCells D.center
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hpj⟩
    obtain ⟨k,hk⟩ := (D.owner_iff j).mp hjB
    have hik : D.boundary.next i≠k := by
      intro he
      exact hjb (hk.symm.trans (congrArg D.boundary.owner he.symm))
    rcases D.boundary.shared_unit_indices_adjacent D.normalizedCover D.rho_half
      (D.boundary.next i) k hik hp hpb (by simpa only [hk] using hpj) with hh | hh
    · right
      exact hk.symm.trans (congrArg D.boundary.owner hh.symm)
    · left
      exact hk.symm.trans (congrArg D.boundary.owner (D.boundary.next_injective hh))
  have hfrontCell {p : Point}
      (hp : p∈frontier {q : Point | VoronoiCell D.center b q}) :
      VoronoiCell D.center b p := by
    have hh := hp.1
    rwa [(voronoiCell_isClosed D.center b).closure_eq] at hh
  have hcover : frontier {q : Point | VoronoiCell D.center b q}⊆A∪B := by
    intro p hp
    have hpb := hfrontCell hp
    rcases Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_unit_or_neighbor hp with hu | ⟨j,hj,hpj⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hpb,hu⟩))
    · have hjb : j≠b := (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj).1.symm
      by_cases hja : j=a
      · exact Or.inl (Or.inl (Or.inr ⟨hpb,by simpa only [hja] using hpj⟩))
      by_cases hjc : j=c
      · exact Or.inl (Or.inr ⟨hpb,by simpa only [hjc] using hpj⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j,by simp [hjb,hja,hjc,Piece,hpb,hpj]⟩)
  have hdisj : ∀ p,p∈A → p∈B → False := by
    intro p hpA hpB
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hpB
    by_cases hJ : j≠b ∧ j≠a ∧ j≠c
    · have hpj : VoronoiCell D.center b p ∧ VoronoiCell D.center j p := by
        simpa [hJ,Piece] using hj
      have hjf : j∉f.val := by rw [hf]; simp [a,b,c] at hJ ⊢; tauto
      rcases hpA with (hpU | hpa) | hpc
      · rcases unit_neighbor j hJ.1 hpU.2 hpU.1 hpj.2 with he | he
        · exact hJ.2.1 he
        · exact hJ.2.2 he
      · exact D.boundary_pair_excludes_other i f
          (by rw [hf]; simp) (by rw [hf]; simp) hjf hpa.2 hpj.1 hpj.2
      · exact D.boundary_pair_excludes_other (D.boundary.next i) f
          (by rw [hf]; simp) (by rw [hf]; simp) hjf hpj.1 hpc.2 hpj.2
    · simp [hJ] at hj
  have hAne : (frontier {q : Point | VoronoiCell D.center b q}∩A).Nonempty := by
    let p := D.boundary.switch i
    have hpb : VoronoiCell D.center b p := (D.boundary.switch_cells i).2
    have hp : sqNorm p=1 := D.boundary.switch_unit i
    exact ⟨p,unit_cell_frontier hp hpb,Or.inl (Or.inl ⟨hpb,hp⟩)⟩
  have hBne : (frontier {q : Point | VoronoiCell D.center b q}∩B).Nonempty := by
    obtain ⟨p,hpb,hpv⟩ := hv.2
    change VoronoiCell D.center b p at hpb
    exact ⟨p,shared_point_frontier D.normalizedCover hv.1 hpb hpv,
      Set.mem_iUnion.mpr ⟨v,by simp [hother',Piece,hpb,hpv]⟩⟩
  obtain ⟨p,_,hpA,hpB⟩ :=
    (isPreconnected_closed_iff.mp (cell_frontier_connected D.normalizedCover b).2)
      A B hA hB hcover hAne hBne
  exact hdisj p hpA hpB

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

include C in
/-- A triangle closed walk on three original outer labels cannot hide an
inner vertex: its unique actual filling has one face on exactly those
three labels. -/
theorem actual_outer_triangle (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (a b c : Fin D.m) (hab : a≠b) (hbc : b≠c) (hac : a≠c)
    (haB : a∈D.boundaryOwners) (hbB : b∈D.boundaryOwners)
    (hcB : c∈D.boundaryOwners)
    (habE : VoronoiAdjacent D.center a b)
    (hbcE : VoronoiAdjacent D.center b c)
    (hcaE : VoronoiAdjacent D.center c a) :
    ∃ f : D.Face,f.val={a,b,c} := by
  classical
  let Q : Finset (Fin D.m) := {a,b,c}
  let p : (siteGraph D.center).Walk a a := .cons habE (.cons hbcE (.cons hcaE .nil))
  have hQ : Q⊆D.boundaryOwners := by
    intro v hv
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hQcard : Q.card=3 := by simp [Q,hab,hbc,hac]
  have hp : ∀ v∈p.support,v∈Q := by
    intro v hv
    change v ∈ [a,b,c,a] at hv
    simp only [List.mem_cons] at hv
    simp only [Q,Finset.mem_insert,Finset.mem_singleton]
    tauto
  obtain ⟨z,hfill,hz,_⟩ := C.exists_outer_four_label_filling hR hB Q hQ (by omega) p hp
  let e : Edge D.center := edgeOfAdjacent habE
  have hbcne : edgeOfAdjacent hbcE≠e := by
    intro he
    have hmem : c∈(edgeOfAdjacent hbcE).val := by simp [edgeOfAdjacent]
    rw [he] at hmem
    simp [e,edgeOfAdjacent,hac.symm,hbc.symm] at hmem
  have hcane : edgeOfAdjacent hcaE≠e := by
    intro he
    have hmem : c∈(edgeOfAdjacent hcaE).val := by simp [edgeOfAdjacent]
    rw [he] at hmem
    simp [e,edgeOfAdjacent,hac.symm,hbc.symm] at hmem
  have hchain : walkChain p e=1 := by
    simp [p,walkChain,atom,e,hbcne.symm,hcane.symm]
  have hnonzero : ∃ f : D.Face,z f≠0 := by
    by_contra! hall
    have he := congrFun hfill e
    simp only [hall,zero_smul,Finset.sum_const_zero,Pi.zero_apply,hchain] at he
    exact zero_ne_one he
  obtain ⟨f,hf⟩ := hnonzero
  refine ⟨f,?_⟩
  exact Finset.eq_of_subset_of_card_le (hz f hf) (by rw [hQcard,f.card])

theorem outer_ear_middle_unused (i : Fin D.B) (f : D.Face)
    (hf : f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
      D.boundary.owner (D.boundary.next (D.boundary.next i))}) :
    D.boundary.next i∉C.supportOwners := by
  intro hused
  obtain ⟨j,hj⟩ := (C.mem_supportOwners _).mp hused
  have hmf : D.boundary.owner (D.boundary.next i)∈(C.support j).outside.val := by
    rw [(C.support j).outside_eq,hj]
    simp
  have hvf : C.cycle.vertex j∈(C.support j).outside.val := by
    rw [(C.support j).outside_eq]
    simp
  have hne : D.boundary.owner (D.boundary.next i)≠C.cycle.vertex j := by
    intro he
    apply C.vertex_is_interior j
    exact he ▸ ((D.owner_iff _).mpr ⟨D.boundary.next i,rfl⟩)
  have hadj : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next i))
      (C.cycle.vertex j) :=
    ⟨hne,D.witness (C.support j).outside,D.witness_nearest _ hmf,D.witness_nearest _ hvf⟩
  rcases D.outer_ear_neighbors i f hf hadj with he | he
  · apply C.vertex_is_interior j
    simpa only [he] using ((D.owner_iff _).mpr ⟨i,rfl⟩)
  · exact C.vertex_is_interior j
      (by simpa only [he] using
        ((D.owner_iff _).mpr ⟨D.boundary.next (D.boundary.next i),rfl⟩))

/-- These two small gates concern only the original finite cyclic indices. -/
theorem thirteen_three_block_gate : ∀ i j : Fin 13,
    i≠j → finRotate 13 i≠j → finRotate 13 j≠i →
    (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j).card≤3 →
      j=finRotate 13 (finRotate 13 i) ∧
      DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j={i,finRotate 13 i,j} ∧
      (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j).card=3 := by
  native_decide

theorem next_two_block_gate {n : ℕ} (hn : n=13 ∨ n=14) :
    ∀ i : Fin n,
      DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i (finRotate n (finRotate n i))=
        {i,finRotate n i,finRotate n (finRotate n i)} ∧
      (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i (finRotate n (finRotate n i))).card=3 := by
  rcases hn with rfl | rfl <;> native_decide

theorem thirteen_short_block {n : ℕ} (hn : n=13) (i j : Fin n)
    (hij : i≠j) (hnext : finRotate n i≠j) (hprev : finRotate n j≠i)
    (hcard : (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j).card≤3) :
    j=finRotate n (finRotate n i) ∧
      DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j={i,finRotate n i,j} ∧
      (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j).card=3 := by
  subst n
  exact thirteen_three_block_gate i j hij hnext hprev hcard

/-- A concrete three-owner cap, including its actual common face and its
entire original responsibility block.  Existence is proved below from a
real nonlocal BB pair. -/
structure ThreeOwnerCap (C : D.ActualAngularCycle) where
  first : Fin D.B
  face : D.Face
  face_eq : face.val={D.boundary.owner first,
    D.boundary.owner (D.boundary.next first),
    D.boundary.owner (D.boundary.next (D.boundary.next first))}
  arc_bound : D.outerArc first (D.boundary.next (D.boundary.next first))<
    (B14Outer.Data.C4 : ℝ)

namespace ThreeOwnerCap

variable {C} (E : C.ThreeOwnerCap)

def owners : Finset (Fin D.B) :=
  D.outerBlock E.first (D.boundary.next (D.boundary.next E.first))

theorem owners_eq (hB : D.B=13 ∨ D.B=14) :
    E.owners={E.first,D.boundary.next E.first,
      D.boundary.next (D.boundary.next E.first)} := by
  unfold owners outerBlock
  simp only [D.next_eq_rotate]
  exact (next_two_block_gate hB E.first).1

theorem owners_card (hB : D.B=13 ∨ D.B=14) : E.owners.card=3 := by
  unfold owners outerBlock
  simp only [D.next_eq_rotate]
  exact (next_two_block_gate hB E.first).2

theorem actual_arc_sum : (∑ o∈E.owners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<(B14Outer.Data.C4 : ℝ) := E.arc_bound

theorem middle_unused : D.boundary.next E.first∉C.supportOwners :=
  C.outer_ear_middle_unused E.first E.face E.face_eq

theorem supported_card_le_two (hB : D.B=13 ∨ D.B=14) :
    (E.owners∩C.supportOwners).card≤2 := by
  have hsub : E.owners∩C.supportOwners⊆
      {E.first,D.boundary.next (D.boundary.next E.first)} := by
    intro o ho
    have hh := Finset.mem_inter.mp ho
    rw [E.owners_eq hB] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
    rcases hh.1 with rfl | he | rfl
    · exact Or.inl rfl
    · exact (E.middle_unused (he ▸ hh.2)).elim
    · exact Or.inr rfl
  have hcard := Finset.card_le_card hsub
  have hp : ({E.first,D.boundary.next (D.boundary.next E.first)} :
      Finset (Fin D.B)).card≤2 := by
    exact Finset.card_le_two
  omega

end ThreeOwnerCap

/-- B13: a nonconsecutive outer pair in any original face produces a real
BBB ear.  Both possible directions of the original outer cycle are covered.
The cap's middle owner is subsequently proved unmarked by the real-cell
frontier argument, rather than supplied as an abstract cap role. -/
theorem b13_cap_of_actual_pair (hR : R≤(upperRadius : ℝ)) (hB : D.B=13)
    (f : D.Face) {i j : Fin D.B} (hij : i≠j)
    (hnext : D.boundary.next i≠j) (hprev : D.boundary.next j≠i)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    Nonempty C.ThreeOwnerCap := by
  have build (a b : Fin D.B) (hab : a≠b)
      (hnext : D.boundary.next a≠b) (hprev : D.boundary.next b≠a)
      (haf : D.boundary.owner a∈f.val) (hbf : D.boundary.owner b∈f.val)
      (hshort : D.outerArc a b<(B14Outer.Data.C4 : ℝ) ∧
        (D.outerBlock a b).card+10≤D.B) : Nonempty C.ThreeOwnerCap := by
    have hcard : (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block a b).card≤3 := by
      change (D.outerBlock a b).card≤3
      omega
    obtain ⟨he,_,_⟩ := thirteen_short_block hB a b hab
      (by simpa only [D.next_eq_rotate] using hnext)
      (by simpa only [D.next_eq_rotate] using hprev) hcard
    have he' : b=D.boundary.next (D.boundary.next a) := by
      simpa only [D.next_eq_rotate] using he
    let u := D.boundary.owner a
    let v := D.boundary.owner (D.boundary.next a)
    let w := D.boundary.owner b
    have huv := (D.owner_adjacent_next a).1
    have hvw : v≠w := by
      rw [show w=D.boundary.owner (D.boundary.next (D.boundary.next a)) from
        congrArg D.boundary.owner he']
      exact (D.owner_adjacent_next (D.boundary.next a)).1
    have huw : u≠w := D.owner_injective.ne hab
    have hvwE : VoronoiAdjacent D.center v w := by
      simpa only [w,he'] using D.owner_adjacent_next (D.boundary.next a)
    have hwuE : VoronoiAdjacent D.center w u :=
      ⟨huw.symm,D.witness f,D.witness_nearest f hbf,D.witness_nearest f haf⟩
    obtain ⟨g,hg⟩ := C.actual_outer_triangle hR (Or.inr (Or.inl hB)) u v w
      huv hvw huw
      ((D.owner_iff u).mpr ⟨a,rfl⟩)
      ((D.owner_iff v).mpr ⟨D.boundary.next a,rfl⟩)
      ((D.owner_iff w).mpr ⟨b,rfl⟩)
      (D.owner_adjacent_next a) hvwE hwuE
    refine ⟨{ first:=a,face:=g,face_eq:=?_,arc_bound:=?_ }⟩
    · simpa only [u,v,w,he'] using hg
    · simpa only [he'] using hshort.1
  rcases D.actual_outer_pair_short hR (by omega) f hij hi hj with hs | hs
  · exact build i j hij hnext hprev hi hj hs
  · exact build j i hij.symm hprev hnext hj hi hs

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
