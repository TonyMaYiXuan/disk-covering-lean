module

public import DiskCovering.N23.Lower.Classification.R1OwnerCollision
public import DiskCovering.N23.Lower.Classification.B15CentralConstraints
public import DiskCovering.N23.Lower.Geometry.FaceClusterBudget

@[expose] public section

/-! Real shallow-ear clusters in the eight-rim single-deep branch.
The ear fan is positive, its two endpoint fans are disjoint, and the three
fans together have their exact original-owner union count. The one true
all-inner ear face witness yields the continuous triple-fan bound. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (no_face_owner_cluster)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def earPrev (hz : D.centralDeep.card=1) (f : PatchFace D S) : Fin D.centralBoundary.size :=
  (finRotate D.centralBoundary.size).symm (earIndex D S hz f)
def earNext (hz : D.centralDeep.card=1) (f : PatchFace D S) : Fin D.centralBoundary.size :=
  finRotate D.centralBoundary.size (earIndex D S hz f)

theorem earPrev_next (hz : D.centralDeep.card=1) (f : PatchFace D S) :
    finRotate D.centralBoundary.size (earPrev D S hz f)=earIndex D S hz f :=
  (finRotate D.centralBoundary.size).apply_symm_apply _

theorem ear_rim_members (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (f : PatchFace D S) :
    D.centralBoundary.vertex (earPrev D S hz f)∈(partner D S f).val.val ∧
    D.centralBoundary.vertex (earIndex D S hz f)∈(partner D S f).val.val ∧
    D.centralBoundary.vertex (earNext D S hz f)∈(partner D S f).val.val := by
  have he:=r1_ear_endpoints_rim D S hs hz hfull f
  have hend : {other f.val 0,other f.val 1}⊆(partner D S f).val.val := by
    intro v hv
    rcases (show v=other f.val 0 ∨ v=other f.val 1 by simpa using hv) with rfl | rfl
    · exact partner_left D S f
    · exact partner_right D S f
  refine ⟨?_,?_,?_⟩
  · apply hend
    rw [he]
    simp [earPrev]
  · rw [earIndex_eq]
    exact (earVertex_spec D S f).1
  · apply hend
    rw [he]
    simp [earNext]

theorem ear_endpoints_distinct (hz : D.centralDeep.card=1) (f : PatchFace D S) :
    D.centralBoundary.vertex (earPrev D S hz f)≠
      D.centralBoundary.vertex (earNext D S hz f) := by
  intro he
  have hi:=D.centralBoundary.vertex.injective he
  have hh : finRotate D.centralBoundary.size
      (finRotate D.centralBoundary.size (earIndex D S hz f))=earIndex D S hz f := by
    change finRotate D.centralBoundary.size (earNext D S hz f)=earIndex D S hz f
    rw [←hi]
    exact earPrev_next D S hz f
  exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne D.centralBoundary.size_ge_three _ hh

theorem r1_ear_fan_positive (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (hq : D.outsideCentral.card=0)
    (f : PatchFace D S) : 0<D.fanLength (earIndex D S hz f) := by
  by_contra hn
  have hzfan : D.fanLength (earIndex D S hz f)=0 := by omega
  have hm:=ear_rim_members D S hs hz hfull f
  have ha : VoronoiAdjacent D.center
      (D.centralBoundary.vertex (earPrev D S hz f))
      (D.centralBoundary.vertex (earNext D S hz f)) :=
    ⟨ear_endpoints_distinct D S hz f,D.witness (partner D S f).val,
      D.witness_nearest (partner D S f).val hm.1,
      D.witness_nearest (partner D S f).val hm.2.2⟩
  exact D.zero_fan_no_central_chord hq (earIndex D S hz f) hzfan ha

theorem ear_endpoint_fans_disjoint (hz : D.centralDeep.card=1)
    (hs : D.centralShell.card=8) (hfull : Fintype.card (Charge D S)=8)
    (hq : D.outsideCentral.card=0) (f : PatchFace D S) :
    Disjoint (D.fanOwners hq (earPrev D S hz f))
      (D.fanOwners hq (earNext D S hz f)) := by
  apply Finset.disjoint_left.mpr
  intro o hoP hoN
  have hp:=D.fanOwners_adjacent hq (earPrev D S hz f) o hoP
  have hn:=D.fanOwners_adjacent hq (earNext D S hz f) o hoN
  have he:=r1_ear_endpoints_rim D S hs hz hfull f
  have hcontact (v : Fin D.m)
      (hv : v∈({D.centralBoundary.vertex (earPrev D S hz f),
        D.centralBoundary.vertex (earNext D S hz f)} : Finset (Fin D.m))) :
      VoronoiAdjacent D.center v (D.boundary.owner o) := by
    rcases (show v=D.centralBoundary.vertex (earPrev D S hz f) ∨
      v=D.centralBoundary.vertex (earNext D S hz f) by simpa using hv) with rfl | rfl
    · exact hp
    · exact hn
  apply patch_no_outer_common_neighbor D S f (D.boundary.owner_boundary o)
  · apply hcontact
    unfold earPrev earNext
    rw [←he]
    simp
  · apply hcontact
    unfold earPrev earNext
    rw [←he]
    simp

def earFanOwners (hz : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (f : PatchFace D S) : Finset (Fin D.B) :=
  (D.fanOwners hq (earPrev D S hz f)∪D.fanOwners hq (earIndex D S hz f))∪
    D.fanOwners hq (earNext D S hz f)

theorem earFanOwners_card (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (hq : D.outsideCentral.card=0)
    (f : PatchFace D S) :
    (earFanOwners D S hz hq f).card=
      D.fanLength (earPrev D S hz f)+D.fanLength (earIndex D S hz f)+
        D.fanLength (earNext D S hz f)+1 := by
  let A:=D.fanOwners hq (earPrev D S hz f)
  let E:=D.fanOwners hq (earIndex D S hz f)
  let N:=D.fanOwners hq (earNext D S hz f)
  have hAE : (A∩E).card=1 := by
    have h:=D.adjacent_fan_intersection hq (earPrev D S hz f)
    rw [earPrev_next] at h
    change (A∩E)={D.supportOwner (earPrev D S hz f)} at h
    rw [h,Finset.card_singleton]
  have hEN : (E∩N).card=1 := by
    dsimp only [E,N,earNext]
    rw [D.adjacent_fan_intersection,Finset.card_singleton]
  have hAN:=ear_endpoint_fans_disjoint D S hz hs hfull hq f
  have hUnionInter : (A∪E)∩N=E∩N := by
    ext o
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨hoA | hoE,hoN⟩
      · exact (Finset.disjoint_left.mp hAN hoA hoN).elim
      · exact ⟨hoE,hoN⟩
    · rintro ⟨hoE,hoN⟩
      exact ⟨Or.inr hoE,hoN⟩
  have hfirst:=Finset.card_union_add_card_inter A E
  have hsecond:=Finset.card_union_add_card_inter (A∪E) N
  rw [hAE] at hfirst
  rw [hUnionInter,hEN] at hsecond
  have hA:=D.fanOwners_card hq (earPrev D S hz f)
  have hE:=D.fanOwners_card hq (earIndex D S hz f)
  have hN:=D.fanOwners_card hq (earNext D S hz f)
  change A.card=_ at hA
  change E.card=_ at hE
  change N.card=_ at hN
  change ((A∪E)∪N).card=_
  omega

theorem earFanOwners_contact (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=8) (hq : D.outsideCentral.card=0)
    (f : PatchFace D S) (o : Fin D.B) (ho : o∈earFanOwners D S hz hq f) :
    ∃ v∈(partner D S f).val.val,VoronoiAdjacent D.center v (D.boundary.owner o) := by
  have hm:=ear_rim_members D S hs hz hfull f
  rcases Finset.mem_union.mp ho with ho | ho
  · rcases Finset.mem_union.mp ho with ho | ho
    · exact ⟨_,hm.1,D.fanOwners_adjacent hq _ o ho⟩
    · exact ⟨_,hm.2.1,D.fanOwners_adjacent hq _ o ho⟩
  · exact ⟨_,hm.2.2,D.fanOwners_adjacent hq _ o ho⟩

/-- A genuine shallow ear cannot have three surrounding fans whose sum
is at least seven. The cap count and support collisions are unrestricted. -/
theorem r1_ear_fan_sum_le_six (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) (hfull : Fintype.card (Charge D S)=8)
    (hq : D.outsideCentral.card=0) (f : PatchFace D S) :
    D.fanLength (earPrev D S hz f)+D.fanLength (earIndex D S hz f)+
      D.fanLength (earNext D S hz f)≤6 := by
  by_contra h
  have hc:=earFanOwners_card D S hs hz hfull hq f
  exact (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.no_face_owner_cluster D) (partner D S f).val (earFanOwners D S hz hq f)
    (by omega) (earFanOwners_contact D S hs hz hfull hq f)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
