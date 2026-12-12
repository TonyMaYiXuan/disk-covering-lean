module

public import DiskCovering.N23.Lower.Classification.R1CapBaseLens
public import DiskCovering.N23.Lower.Geometry.CapEndpointGeometry
public import DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput

@[expose] public section

/-! The two endpoint owners of a genuine B14 cap are bound to their own
complete radius-U footprints.  Their actual normal faces are bounded at
those same footprints, while the cap keeps all three original circle
responsibility arcs.  This proves a joint strict bound, rather than
independently maximizing cap length and endpoint capacity. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def ownerFootprint (o : Fin D.B) : ℝ:=
  DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint (D.center (D.boundary.owner o))

def ownerEndpointAllowance (o : Fin D.B) : ℝ:=
  DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance (D.center (D.boundary.owner o))

theorem owner_anchor_upper (o : Fin D.B) :
    sqDist (boundaryPoint (D.boundary.turns o.castSucc))
      (D.center (D.boundary.owner o))≤U^2 := by
  have h:=(D.anchor_rods o).1
  nlinarith [D.rho_lt,D.radius_nonneg,U_pos]

theorem ownerFootprint_physical (o : Fin D.B) :
    D.ownerFootprint o∈physicalDomain U :=
  DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_physical
    (boundaryPoint_sqNorm _) (D.owner_anchor_upper o)

theorem ownerFootprint_radial (o : Fin D.B) :
    U*radialT U (D.ownerFootprint o)≤length (D.center (D.boundary.owner o)) :=
  DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_radial
    (boundaryPoint_sqNorm _) (D.owner_anchor_upper o)

/-- Restore the original angular origin to the infinite owner-arc lift.
The period is an actual integer turn, so the lifted point is exactly the
original boundary point, including across the index cut. -/
def actualOwnerLift (j : ℤ) : ℝ:=D.ownerArcChart.lift j+D.boundary.turns 0

theorem actualOwnerLift_point (j : ℤ) :
    boundaryPoint (D.actualOwnerLift j)=
      boundaryPoint (D.boundary.turns (D.ownerArcChart.index j).castSucc) := by
  change boundaryPoint ((D.boundary.turns (D.ownerArcChart.index j).castSucc-
    D.boundary.turns 0)+((j/(D.B : ℤ) : ℤ) : ℝ)+D.boundary.turns 0)=_
  rw [show (D.boundary.turns (D.ownerArcChart.index j).castSucc-
      D.boundary.turns 0)+((j/(D.B : ℤ) : ℤ) : ℝ)+D.boundary.turns 0=
      D.boundary.turns (D.ownerArcChart.index j).castSucc+
        ((j/(D.B : ℤ) : ℤ) : ℝ) by ring]
  exact CyclicLift.Chart.boundaryPoint_add_int _ _

namespace B14Ear
variable {D} (E : D.B14Ear)

def capEndpointLift (j : ℕ) : ℝ:=D.actualOwnerLift ((E.start.val+j : ℕ) : ℤ)

theorem capEndpoint_index (j : Fin 14) :
    D.ownerArcChart.index ((E.start.val+j.val : ℕ) : ℤ)=E.index j := by
  apply Fin.ext
  have h:=D.ownerArcChart.index_val ((E.start.val+j.val : ℕ) : ℤ)
  change _=(E.start.val+j.val)%14
  simp only [E.boundary] at h
  omega

theorem capEndpoint_gap (j : Fin 3) :
    E.capEndpointLift (j.val+1)-E.capEndpointLift j.val=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index ⟨j.val,by have h:=j.isLt;omega⟩) := by
  have hc : j.val<14:=by have h:=j.isLt;omega
  change E.capEndpointLift (j.val+1)-E.capEndpointLift j.val=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index ⟨j.val,hc⟩)
  dsimp only [capEndpointLift,actualOwnerLift]
  have harg : ((E.start.val+(j.val+1) : ℕ) : ℤ)=
      ((E.start.val+j.val : ℕ) : ℤ)+1 := by push_cast;ring
  rw [harg]
  have he:=D.ownerArcChart.gap_eq ((E.start.val+j.val : ℕ) : ℤ)
  rw [E.capEndpoint_index ⟨j.val,hc⟩] at he
  dsimp only [ownerArcChart,Energy.Analytic.RadialStrictVoronoiCover.arc] at he ⊢
  linarith only [he]

theorem capEndpoint_sum : (∑ j∈E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
    E.capEndpointLift 3-E.capEndpointLift 0 := by
  have hs : (∑ j∈E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 0)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 1)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 2) := by
    simp [capIndices,E.index_injective.ne (by decide : (0 : Fin 14)≠1),
      E.index_injective.ne (by decide : (0 : Fin 14)≠2),
      E.index_injective.ne (by decide : (1 : Fin 14)≠2),add_assoc]
  have h0:=E.capEndpoint_gap 0
  have h1:=E.capEndpoint_gap 1
  have h2:=E.capEndpoint_gap 2
  change E.capEndpointLift 1-E.capEndpointLift 0=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 0) at h0
  change E.capEndpointLift 2-E.capEndpointLift 1=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 1) at h1
  change E.capEndpointLift 3-E.capEndpointLift 2=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 2) at h2
  linarith only [hs,h0,h1,h2]

theorem capEndpoint_left : boundaryPoint (E.capEndpointLift 0)=
    boundaryPoint (D.boundary.turns (E.index 0).castSucc) := by
  change boundaryPoint (D.actualOwnerLift ((E.start.val+0 : ℕ) : ℤ))=_
  rw [D.actualOwnerLift_point]
  change boundaryPoint (D.boundary.turns
    (D.ownerArcChart.index ((E.start.val+(0 : Fin 14).val : ℕ) : ℤ)).castSucc)=_
  rw [E.capEndpoint_index 0]

theorem capEndpoint_right : boundaryPoint (E.capEndpointLift 3)=
    D.boundary.switch (E.index 2) := by
  change boundaryPoint (D.actualOwnerLift ((E.start.val+3 : ℕ) : ℤ))=_
  rw [D.actualOwnerLift_point]
  change boundaryPoint (D.boundary.turns
    (D.ownerArcChart.index ((E.start.val+(3 : Fin 14).val : ℕ) : ℤ)).castSucc)=_
  rw [E.capEndpoint_index 3,show E.index 3 = finRotate D.B (E.index 2) from E.index_next 2]
  simpa only [D.boundary.next_eq_finRotate] using
    (D.boundary.switch_eq_next_start (E.index 2)).symm

/-- All three original cap arcs are charged, including the tip arc.
Both radial terms belong to the original endpoint-owner centers. -/
theorem cap_endpoint_allowance : (∑ j∈E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤
    D.ownerEndpointAllowance (E.index 0)+D.ownerEndpointAllowance (E.index 2) := by
  have hspan : E.capEndpointLift 3-E.capEndpointLift 0∈Set.Icc (0 : ℝ) (1/6) := by
    rw [←E.capEndpoint_sum]
    exact ⟨Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le),E.capIndices_arc_short.le⟩
  have hp : sqDist (boundaryPoint (E.capEndpointLift 0))
      (D.center (E.original 0))≤U^2 := by
    rw [E.capEndpoint_left]
    exact D.owner_anchor_upper (E.index 0)
  have hq : sqDist (boundaryPoint (E.capEndpointLift 3))
      (D.center (E.original 2))≤U^2 := by
    rw [E.capEndpoint_right]
    have h:=cell_distance_le D.covering (D.boundary.switch_cells (E.index 2)).1
    change sqNorm (vsub (D.boundary.switch (E.index 2))
      (D.center (E.original 2)))≤U^2
    exact h.trans ((sq_le_sq₀ D.radius_nonneg U_pos.le).mpr D.rho_lt.le)
  have hbase : edgeLength (D.center (E.original 0)) (D.center (E.original 2))≤2*U := by
    have h:=D.face_edge_length E.cap
      (show E.original 0∈E.cap.val by rw [E.cap_vertices];simp)
      (show E.original 2∈E.cap.val by rw [E.cap_vertices];simp)
    exact h.trans (by linarith [D.rho_lt])
  rw [E.capEndpoint_sum]
  exact DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.cap_endpoint_bound hspan hp hq hbase

end B14Ear

namespace OriginEarStar
variable (S : OriginStar D)

theorem rim_full_footprint_capacity (i : Fin D.centralBoundary.size) :
    viewShare (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤
    E U (D.ownerFootprint (D.supportOwner i))
      (phaseOf (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))) := by
  let f:=D.centralBoundary.outsideFace i
  have hp : D.centralBoundary.vertex i∈f.val:=by rw [D.support_face_vertices];simp
  have hq : D.centralBoundary.vertex (finRotate D.centralBoundary.size i)∈f.val:=by
    rw [D.support_face_vertices];simp
  have ho : D.boundary.owner (D.supportOwner i)∈f.val:=by
    rw [D.support_face_vertices];simp
  have hnear : length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
      (D.witness f))≤U := by
    rw [length_vsub_swap]
    exact length_le_of_sq_le U_pos.le (D.witness_rod_upper f ho)
  have hfar:=length_lower_of_near (D.ownerFootprint_radial (D.supportOwner i)) hnear
  have hT : 3<radialT U (D.ownerFootprint (D.supportOwner i)):=
    (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (D.ownerFootprint_physical _)).2.2.1
  apply viewShare_le_E hT (D.witness_rod_upper f hp) (D.witness_rod_upper f hq)
  linarith only [hfar]

theorem normal_full_footprint_capacity (f : NormalFace D S) :
    edgeView D S f.val≤E U
      (D.ownerFootprint (D.supportOwner (normalIndex D S f.val f.property)))
      (edgePhase D S f.val) := by
  rw [edgeView_opposite,edgePhase_opposite,normal_opposite D S f.val f.property]
  exact rim_full_footprint_capacity D _

/-- An actual ordinary face and its original owner consume one endpoint
profile.  In particular this is not a price at an unrelated cap arc. -/
theorem normal_endpoint_bound (f : NormalFace D S) :
    edgeTurn D S f.val-(23/100 : ℝ)*edgePhase D S f.val+
      D.ownerEndpointAllowance (D.supportOwner (normalIndex D S f.val f.property))<1/6 := by
  have ht:=edgeTurn_le_edgeView D S f.val
  have hc:=normal_full_footprint_capacity D S f
  have hp:=DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput.endpoint_bound
    (D.ownerFootprint_physical (D.supportOwner (normalIndex D S f.val f.property)))
    (edgePhase_mem D S f.val)
  dsimp only [ownerFootprint,ownerEndpointAllowance,
    DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] at *
  linarith only [ht,hc,hp]

/-- Two ordinary normal packets at the cap's two true endpoint owners,
together with the three actual cap arcs, have net budget below one third.
The cap may cross the arbitrary boundary-index origin. -/
theorem two_normal_cap_net (C : D.B14Ear) (f g : NormalFace D S)
    (hf : D.supportOwner (normalIndex D S f.val f.property)=C.index 0)
    (hg : D.supportOwner (normalIndex D S g.val g.property)=C.index 2) :
    edgeTurn D S f.val+edgeTurn D S g.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S g.val)+
      (∑ j∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/3 := by
  have hp:=normal_endpoint_bound D S f
  have hq:=normal_endpoint_bound D S g
  rw [hf] at hp
  rw [hg] at hq
  have hc:=C.cap_endpoint_allowance
  linarith only [hp,hq,hc]

end OriginEarStar
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
