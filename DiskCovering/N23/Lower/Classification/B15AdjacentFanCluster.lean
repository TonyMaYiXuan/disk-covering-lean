module

public import DiskCovering.N23.Lower.Classification.B15PeeledFans
public import DiskCovering.N23.Lower.Classification.B15Fans
public import DiskCovering.N23.Lower.Classification.CentralWheel
public import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget

@[expose] public section

/-! A real OII witness simultaneously controls both adjacent outer fans.
The two fans share precisely that edge's real supporting owner, by the
no-separating-triangle theorem. A cap tip next to this owner gives one
additional real disk in the same radial cluster. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (boundary_face_witness_radial no_radial_cluster)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem fanOwners_adjacent (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (o : Fin D.B) (ho : o∈D.fanOwners hq i) :
    VoronoiAdjacent D.center (D.centralBoundary.vertex i) (D.boundary.owner o) := by
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
  exact (Finset.mem_filter.mp (D.fanOwner_neighbor hq i k)).2

theorem support_mem_left_fan (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : D.supportOwner i∈D.fanOwners hq i :=
  Finset.mem_image.mpr ⟨Fin.last (D.fanLength i),Finset.mem_univ _,D.fanOwner_last hq i⟩

theorem support_mem_right_fan (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    D.supportOwner i∈D.fanOwners hq (finRotate D.centralBoundary.size i) := by
  refine Finset.mem_image.mpr ⟨0,Finset.mem_univ _,?_⟩
  rw [D.fanOwner_first,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]

theorem adjacent_fan_intersection (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    D.fanOwners hq i∩D.fanOwners hq (finRotate D.centralBoundary.size i)=
      {D.supportOwner i} := by
  apply Finset.ext
  intro o
  constructor
  · intro ho
    obtain ⟨ha,hb⟩:=Finset.mem_inter.mp ho
    have ha':=D.fanOwners_adjacent hq i o ha
    have hb':=D.fanOwners_adjacent hq (finRotate D.centralBoundary.size i) o hb
    obtain ⟨f,hf⟩:=D.three_cycle_is_face (D.centralRim_adjacent i) hb'
      (voronoiDualGraph_symmetric D.center ha')
    have he : D.supportOwner i=o := by
      apply D.supportOwner_unique i f o
      all_goals rw [hf];simp
    exact Finset.mem_singleton.mpr he.symm
  · intro ho
    rw [Finset.mem_singleton] at ho
    subst o
    exact Finset.mem_inter.mpr ⟨D.support_mem_left_fan hq i,D.support_mem_right_fan hq i⟩

def adjacentFanOwners (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size) :
    Finset (Fin D.B) :=
  D.fanOwners hq i∪D.fanOwners hq (finRotate D.centralBoundary.size i)

theorem adjacentFanOwners_card (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) :
    (D.adjacentFanOwners hq i).card=
      D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)+1 := by
  have h:=Finset.card_union_add_card_inter (D.fanOwners hq i)
    (D.fanOwners hq (finRotate D.centralBoundary.size i))
  rw [D.adjacent_fan_intersection,Finset.card_singleton,D.fanOwners_card,D.fanOwners_card] at h
  change (D.fanOwners hq i∪D.fanOwners hq (finRotate D.centralBoundary.size i)).card=
    D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)+1
  omega

def adjacentFanWitness (i : Fin D.centralBoundary.size) : Point :=
  D.witness (D.centralBoundary.outsideFace i)

theorem adjacentFanWitness_radial (i : Fin D.centralBoundary.size) :
    1-2*D.rho≤length (D.adjacentFanWitness i) := by
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.boundary_face_witness_radial D) (D.centralBoundary.outsideFace i) (D.supportOwner i)
  rw [D.support_face_vertices]
  simp

theorem adjacentFanOwners_close (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (o : Fin D.B) (ho : o∈D.adjacentFanOwners hq i) :
    length (vsub (D.center (D.boundary.owner o)) (D.adjacentFanWitness i))≤3*D.rho := by
  have hleft : length (vsub (D.center (D.centralBoundary.vertex i))
      (D.adjacentFanWitness i))≤D.rho := by
    rw [length_vsub_swap]
    apply D.witness_rod_length
    rw [D.support_face_vertices]
    simp
  have hright : length (vsub (D.center (D.centralBoundary.vertex
      (finRotate D.centralBoundary.size i))) (D.adjacentFanWitness i))≤D.rho := by
    rw [length_vsub_swap]
    apply D.witness_rod_length
    rw [D.support_face_vertices]
    simp
  rcases Finset.mem_union.mp ho with ho | ho
  · have h:=D.fanOwners_close hq i o ho
    have ht:=length_vsub_triangle (D.center (D.boundary.owner o))
      (D.center (D.centralBoundary.vertex i)) (D.adjacentFanWitness i)
    linarith
  · have h:=D.fanOwners_close hq (finRotate D.centralBoundary.size i) o ho
    have ht:=length_vsub_triangle (D.center (D.boundary.owner o))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
      (D.adjacentFanWitness i)
    linarith

/-- The bound holds for every actual B15 cap count, including h=1,2,3. -/
theorem b15_adjacent_fan_sum_le_six (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size) :
    D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)≤6 := by
  by_contra h
  have hcard:=D.adjacentFanOwners_card hq i
  exact (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.no_radial_cluster D) (D.adjacentFanOwners hq i) (by omega)
    (D.adjacentFanWitness i) (D.adjacentFanWitness_radial i)
    (D.adjacentFanOwners_close hq i)

namespace B15Ear
variable {D} (P : D.B15Ear)

theorem tip_not_in_fanOwners (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : P.index 1∉D.fanOwners hq i := by
  intro h
  obtain ⟨k,_,hk⟩:=Finset.mem_image.mp h
  apply P.fan_owner_not_tip hq i k
  exact congrArg D.boundary.owner hk

theorem tip_not_in_adjacentFanOwners (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : P.index 1∉D.adjacentFanOwners hq i := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact P.tip_not_in_fanOwners hq i h
  · exact P.tip_not_in_fanOwners hq _ h

theorem tip_close_to_endpoint_support (i : Fin D.centralBoundary.size)
    (hs : D.supportOwner i=P.index 0 ∨ D.supportOwner i=P.index 2) :
    length (vsub (D.center (P.original 1)) (D.adjacentFanWitness i))≤3*D.rho := by
  have hw : length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
      (D.adjacentFanWitness i))≤D.rho := by
    rw [length_vsub_swap]
    apply D.witness_rod_length
    rw [D.support_face_vertices]
    simp
  have hedge : length (vsub (D.center (P.original 1))
      (D.center (D.boundary.owner (D.supportOwner i))))≤2*D.rho := by
    apply D.face_edge_length P.cap
    · rw [P.cap_vertices];simp
    · rcases hs with hs | hs
      · rw [hs,P.cap_vertices];simp only [original];simp
      · rw [hs,P.cap_vertices];simp only [original];simp
  have ht:=length_vsub_triangle (D.center (P.original 1))
    (D.center (D.boundary.owner (D.supportOwner i))) (D.adjacentFanWitness i)
  linarith

/-- At either cap-base endpoint used as a true central-rim supporter,
the original tip supplies an eighth radial-cluster owner when the two
adjacent fan lengths sum to six. Hence their sum is at most five. -/
theorem endpoint_support_fan_sum_le_five (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size)
    (hs : D.supportOwner i=P.index 0 ∨ D.supportOwner i=P.index 2) :
    D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)≤5 := by
  by_contra hsum
  let K:=insert (P.index 1) (D.adjacentFanOwners hq i)
  have hcard : K.card=D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)+2 := by
    dsimp only [K]
    rw [Finset.card_insert_of_notMem (P.tip_not_in_adjacentFanOwners hq i),
      D.adjacentFanOwners_card]
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.no_radial_cluster D) K (by have hb := P.boundary; omega)
    (D.adjacentFanWitness i) (D.adjacentFanWitness_radial i)
  intro o ho
  rcases Finset.mem_insert.mp ho with h | h
  · subst o
    exact P.tip_close_to_endpoint_support i hs
  · exact D.adjacentFanOwners_close hq i o h

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
