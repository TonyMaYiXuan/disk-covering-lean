module

public import DiskCovering.N23.Lower.Classification.R1ThreeFanLens
public import DiskCovering.N23.Lower.Classification.OriginEarChordDistance
public import DiskCovering.N23.Lower.Classification.CentralWheel
public import DiskCovering.N23.Lower.Classification.NormalCapBudget

@[expose] public section

/-! A far original shallow vertex truncates the capacities of its two
actual adjacent normal faces. Their phases, support owners and physical
endpoints remain those of the original full wheel. The two owners lie
in the inside group of R1TwoThreeFanResource and are distinct.
No numerical saving or parent-domain contradiction is asserted here.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_vsub_swap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

/-- The actual inside face of this rim edge, viewed in the same
origin star. The one-deep hypothesis identifies its root with S.site. -/
def wheelNormalFace (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (i : Fin D.centralBoundary.size) : NormalFace D S :=
  ⟨⟨D.centralBoundary.insideFace i,by
    rw [r1_origin_eq_centralRoot D S hz,D.wheel_insideFace_vertices hz hm]
    simp⟩,⟨i,rfl⟩⟩

theorem wheelNormalFace_index (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (i : Fin D.centralBoundary.size) :
    normalIndex D S (wheelNormalFace D S hz hm i).val
      (wheelNormalFace D S hz hm i).property=i := by
  apply normal_index_unique D S
    (normalIndex_normal D S (wheelNormalFace D S hz hm i).val
      (wheelNormalFace D S hz hm i).property)
    (wheelNormalFace D S hz hm i).val.property
  exact normalIndex_face D S (wheelNormalFace D S hz hm i).val
    (wheelNormalFace D S hz hm i).property

theorem wheelNormalFace_injective (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) :
    Function.Injective (wheelNormalFace D S hz hm) := by
  intro i j hij
  have h := congrArg (fun f : NormalFace D S=>normalIndex D S f.val f.property) hij
  simpa only [wheelNormalFace_index] using h

theorem wheelNormalFace_view (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (i : Fin D.centralBoundary.size) :
    edgeView D S (wheelNormalFace D S hz hm i).val=
      viewShare (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) := by
  rw [edgeView_opposite,normal_opposite D S (wheelNormalFace D S hz hm i).val
    (wheelNormalFace D S hz hm i).property,wheelNormalFace_index]

theorem wheelNormalFace_phase (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (i : Fin D.centralBoundary.size) :
    edgePhase D S (wheelNormalFace D S hz hm i).val=
      phaseOf (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) := by
  rw [edgePhase_opposite,normal_opposite D S (wheelNormalFace D S hz hm i).val
    (wheelNormalFace D S hz hm i).property,wheelNormalFace_index]

private theorem rim_point_pos (i : Fin D.centralBoundary.size) :
    0<length (D.center (D.centralBoundary.vertex i)) := by
  have h := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2
  linarith [D.rho_quarter]

private theorem rim_chord_le (i : Fin D.centralBoundary.size) :
    edgeLength (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤2*U := by
  obtain ⟨_,_,hp,hq,_,_⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  have h := D.face_edge_length (D.centralBoundary.insideFace i) hp hq
  change edgeLength (D.center (D.centralBoundary.vertex i))
    (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤2*D.rho at h
  linarith [D.rho_lt]

private theorem view_le_half_phase_left {p q : Point}
    (hp : 2*U≤length p) (hq : 0<length q) (hd : edgeLength p q≤2*U) :
    viewShare p q≤phaseOf p q/2 := by
  have h := DiskCovering.N23.Lower.Geometry.EarChordDistance.angle_le_arcsin_far_endpoint
    (mul_pos (by norm_num : (0 : ℝ)<2) U_pos) hp hq hd
  unfold viewShare phaseOf
  calc
    _≤Real.arcsin (edgeLength p q/(2*U))/(2*Real.pi) :=
      div_le_div_of_nonneg_right h (by positivity)
    _=Real.arcsin (edgeLength p q/(2*U))/Real.pi/2 := by
      field_simp [Real.pi_ne_zero]

private theorem view_le_half_phase_right {p q : Point}
    (hp : 0<length p) (hq : 2*U≤length q) (hd : edgeLength p q≤2*U) :
    viewShare p q≤phaseOf p q/2 := by
  have hd' : edgeLength q p≤2*U := by
    simpa only [edgeLength,length_vsub_swap q p] using hd
  have h := view_le_half_phase_left hq hp hd'
  have hv : viewShare q p=viewShare p q := by
    unfold viewShare
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  have hu : phaseOf q p=phaseOf p q := by
    unfold phaseOf edgeLength
    rw [length_vsub_swap q p]
  rwa [hv,hu] at h

/-- The left endpoint may be the far shallow point. Both capacities
use the phase of this very same original normal face. -/
theorem wheelNormalFace_far_left_capacity (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (i : Fin D.centralBoundary.size)
    (hfar : 2*U≤length (D.center (D.centralBoundary.vertex i))) :
    edgeView D S (wheelNormalFace D S hz hm i).val≤min
      (E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))
        (edgePhase D S (wheelNormalFace D S hz hm i).val))
      (edgePhase D S (wheelNormalFace D S hz hm i).val/2) := by
  apply le_min
  · simpa only [wheelNormalFace_index] using
      normal_capacity D S (wheelNormalFace D S hz hm i)
  · rw [wheelNormalFace_view,wheelNormalFace_phase]
    exact view_le_half_phase_left hfar
      (rim_point_pos D (finRotate D.centralBoundary.size i)) (rim_chord_le D i)

/-- The right endpoint may instead be the far shallow point. Swapping
the physical chord leaves its actual length and view unchanged. -/
theorem wheelNormalFace_far_right_capacity (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (i : Fin D.centralBoundary.size)
    (hfar : 2*U≤length
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))) :
    edgeView D S (wheelNormalFace D S hz hm i).val≤min
      (E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))
        (edgePhase D S (wheelNormalFace D S hz hm i).val))
      (edgePhase D S (wheelNormalFace D S hz hm i).val/2) := by
  apply le_min
  · simpa only [wheelNormalFace_index] using
      normal_capacity D S (wheelNormalFace D S hz hm i)
  · rw [wheelNormalFace_view,wheelNormalFace_phase]
    exact view_le_half_phase_right (rim_point_pos D i) hfar (rim_chord_le D i)

/-- The two normal faces adjacent to one original far shallow vertex.
The pair is distinct; no saving has yet been assigned to either face. -/
theorem wheel_far_shallow_pair_capacity (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card)
    (i : Fin D.centralBoundary.size)
    (hfar : 2*U<length (D.center (D.centralBoundary.vertex i))) :
    let l := wheelNormalFace D S hz hm (previous D.centralBoundary i)
    let r := wheelNormalFace D S hz hm i
    l≠r ∧
      edgeView D S l.val≤min
        (E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (previous D.centralBoundary i))) (edgePhase D S l.val))
        (edgePhase D S l.val/2) ∧
      edgeView D S r.val≤min
        (E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) (edgePhase D S r.val))
        (edgePhase D S r.val/2) := by
  have hleft : 2*U≤length (D.center (D.centralBoundary.vertex
      (finRotate D.centralBoundary.size (previous D.centralBoundary i)))) := by
    simpa only [previous,Equiv.apply_symm_apply] using hfar.le
  exact ⟨(wheelNormalFace_injective D S hz hm).ne (D.previous_ne_self i),
    wheelNormalFace_far_right_capacity D S hz hm (previous D.centralBoundary i) hleft,
    wheelNormalFace_far_left_capacity D S hz hm i hfar.le⟩

end OriginEarStar

/-- These are the two physical owners to which the far-shallow face
bound applies. Both belong to the inside four-owner group of the two
three-fan resource partition. Membership itself needs no new price. -/
theorem fan_neighbor_owners_in_pair_inside
    (hq : D.outsideCentral.card=0) (i j : Fin D.centralBoundary.size) :
    D.supportOwner (previous D.centralBoundary i)∈
      D.fullSupportOwners∩D.threeFanPairOwners hq i j ∧
    D.supportOwner i∈D.fullSupportOwners∩D.threeFanPairOwners hq i j := by
  have hl : D.supportOwner (previous D.centralBoundary i)∈D.fanOwners hq i :=
    Finset.mem_image.mpr ⟨0,Finset.mem_univ _,D.fanOwner_first hq i⟩
  have hr : D.supportOwner i∈D.fanOwners hq i :=
    Finset.mem_image.mpr ⟨Fin.last (D.fanLength i),Finset.mem_univ _,D.fanOwner_last hq i⟩
  constructor
  · exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨previous D.centralBoundary i,Finset.mem_univ _,rfl⟩,
        Finset.mem_union_left _ hl⟩
  · exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,Finset.mem_union_left _ hr⟩

theorem positive_fan_neighbor_owners_ne
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i) (i : Fin D.centralBoundary.size) :
    D.supportOwner (previous D.centralBoundary i)≠D.supportOwner i :=
  (D.support_injective_of_positive_fans hq hc hpos).ne (D.previous_ne_self i)

/-- Only the two strictly internal owners are discarded. Their own
physical arcs each cost at most gapCap; the remaining resource belongs
to exactly the two normal faces next to this shallow vertex. -/
theorem positive_three_fan_endpoint_arc_resource
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3) :
    D.threeFanArc hq i-2*(gapCap : ℝ)≤
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (previous D.centralBoundary i))+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) := by
  let F := D.fanOwners hq i
  let E := D.fullSupportOwners∩F
  let M := F\D.fullSupportOwners
  have hE : E.card=2 := D.positive_fan_support_card hq hc hpos i
  have hF : F.card=4 := by
    dsimp only [F]
    rw [D.fanOwners_card,hi]
  have hdis : Disjoint E M := by
    apply Finset.disjoint_left.mpr
    intro o he hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_inter.mp he).1
  have hunion : E∪M=F := by
    ext o
    simp only [E,M,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hM : M.card=2 := by
    have h := Finset.card_union_of_disjoint hdis
    rw [hunion,hF,hE] at h
    omega
  have hMsum : (∑ o∈M,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤2*(gapCap : ℝ) := by
    calc
      _≤∑ _o∈M,(gapCap : ℝ) :=
        Finset.sum_le_sum (fun o _=>(D.arc_lt_gapCap o).le)
      _=2*(gapCap : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,hM];norm_num
  have hEsum : (∑ o∈E,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (previous D.centralBoundary i))+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) := by
    change (∑ o∈D.fullSupportOwners∩D.fanOwners hq i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=_
    rw [D.positive_fan_support_intersection hq hc hpos i,
      Finset.sum_pair (D.positive_fan_neighbor_owners_ne hq hc hpos i)]
  have hsum : D.threeFanArc hq i=(∑ o∈E,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+(∑ o∈M,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    change (∑ o∈F,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=_
    rw [←hunion,Finset.sum_union hdis]
  rw [hEsum] at hsum
  linarith only [hsum,hMsum]

theorem threeFanPair_outside_card (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    (D.fullSupportOwners\D.threeFanPairOwners hq i j).card=4 := by
  let K := D.threeFanPairOwners hq i j
  let I := D.fullSupportOwners∩K
  let O := D.fullSupportOwners\K
  have hI : I.card=4 := D.threeFanPair_support_card hB hq hc hpos i j hne hi hj
  have hU : D.fullSupportOwners.card=8 := D.eight_fullSupportOwners_card hs hq hc hpos
  have hdis : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro o hio hoo
    exact (Finset.mem_sdiff.mp hoo).2 (Finset.mem_inter.mp hio).2
  have hunion : I∪O=D.fullSupportOwners := by
    ext o
    simp only [I,O,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have h := Finset.card_union_of_disjoint hdis
  rw [hunion,hU,hI] at h
  change O.card=4
  omega

/-- The outside resource before any upper bound on the two cluster
spans. It is available together with the two separate endpoint resource
inequalities; none of these identifies or maximizes an arc separately. -/
theorem two_three_fan_outside_arc_resource (hB : D.B=14)
    (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    1-D.threeFanArc hq i-D.threeFanArc hq j-2*(gapCap : ℝ)≤
      ∑ o∈D.fullSupportOwners\D.threeFanPairOwners hq i j,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  let K := D.threeFanPairOwners hq i j
  let O := D.fullSupportOwners\K
  have hK : K.card=8 := D.threeFanPairOwners_card hB hq hc hpos i j hne hi hj
  have hO : O.card=4 := D.threeFanPair_outside_card hB hs hq hc hpos i j hne hi hj
  have hdis : Disjoint O K := by
    apply Finset.disjoint_left.mpr
    intro o hoo hok
    exact (Finset.mem_sdiff.mp hoo).2 hok
  have h := OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D O K hdis
  have hKsum : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=D.threeFanArc hq i+D.threeFanArc hq j :=
    D.threeFanPairOwners_arc hB hq hc hpos i j hne hi hj
  simp only [hB,hO,hK,hKsum] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
