module

public import DiskCovering.N23.Lower.Classification.B15AdjacentCapPositions
public import DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice

@[expose] public section

/-! The PP cap spoke is excluded using the two ORIGINAL extreme
boundary anchors and their SAME common shallow point. For the shorter
five-arc span, that point supplies a fixed stronger radius to both
whole patch capacities. For the longer span, each patch view is strictly
below a quarter turn. All seven original charges and five actual phases
are retained until their exact resource and phase bounds are consumed. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.EarJointEnvelope DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

/-- A fixed stronger radial input at one original endpoint, with the
other endpoint's actual paired arc and the face's original phase. -/
theorem patch_anchor_priced_at_far_endpoint (hz : ShellNeighbors D S)
    (f : Face D S) (j k : Fin 2) (hjk : j≠k)
    (hfar : (1/3 : ℝ)<length (D.center (other f k))) :
    edgeView D S f≤joint eta (pairedArc D S hz (f,j)) anchor+
      eta*edgePhase D S f := by
  have h:=viewShare_le_anchorChord
    (pairedArc_mem D S hz (f,j)) (paired_radius D S hz (f,j)) hfar
    (chord_phase_reorder D S f j k hjk)
  rw [←edgeView_reorder D S f j k hjk] at h
  exact h.trans (anchorChord_le_envelope
    (pairedArc_mem D S hz (f,j)) (edgePhase_mem D S f))

/-- If this actual endpoint is beyond 2U, the actual face chord is
shorter than its radius and the view is acute. No envelope maximizer or
independent patch phase is introduced. -/
theorem patch_view_lt_quarter_at_far_endpoint (hz : ShellNeighbors D S)
    (f : Face D S) (j k : Fin 2) (hjk : j≠k)
    (hfar : 2*U<length (D.center (other f k))) :
    edgeView D S f<1/4 := by
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (pairedArc_mem D S hz (f,j))).2.2.1
  have hp0 : 0<U*(radialT U (pairedArc D S hz (f,j))-2) :=
    mul_pos U_pos (by linarith only [hT])
  have hp : 0<length (D.center (other f j)) :=
    hp0.trans_le (paired_radius D S hz (f,j))
  have hd : edgeLength (D.center (other f j)) (D.center (other f k))≤2*U := by
    have h:=D.face_edge_length f.val (other_mem f j) (other_mem f k)
    change edgeLength (D.center (other f j)) (D.center (other f k))≤2*D.rho at h
    exact h.trans (mul_le_mul_of_nonneg_left D.rho_lt.le (by norm_num))
  rw [edgeView_reorder D S f j k hjk]
  exact DiskCovering.N23.Lower.Geometry.EarChordDistance.viewShare_lt_quarter_of_far hp hfar hd

end OriginEarStar

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- The original five-arc cluster forces this true shallow point
beyond radius 1/3, regardless of whether it is an ear or a root neighbor.
Only the latter can be used as a root-star patch endpoint. -/
theorem unselected_full_charge_shallow_gt_third (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=D.centralBoundary.size)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    (1/3 : ℝ)<length (D.center (P.third 0)) := by
  have hquad:=P.unselected_full_charge_shallow_quadratic S hz hfull hdis
  have hsmall:=P.unselected_full_charge_five_arc_bound S hz hfull hdis
  change P.capFiveArc<27/100 at hsmall
  exact DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput.radius_gt_third
    hquad P.capFiveArc_lower (by linarith only [hsmall])

private theorem sum_five (v : Fin 5→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3+v 4 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+(v 4+0))))=_
  ring

private theorem sum_seven (v : Fin 7→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3+v 4+v 5+v 6 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+0))))))=_
  ring

/-- Actual PP placement exclusion. The two supplied conditions are
precisely the PP alternative already constructed from the original cap;
they do not add a scalar feasibility or hidden separation premise. -/
theorem unselected_cap_adjacent_pp_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (fC : PatchFace D S) (C : CapAdjacentCycle D S fC)
    (hS : other (C.face 0) (C.outgoing 0)=P.third 0)
    (hends : P.capEndPair (C.portOwner hz 0 (C.outgoing 0))
      (C.portOwner hz 1 (C.incoming 1))) : False := by
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := hcard.trans hsize.symm
  have hcommon:=P.adjacent_pp_common_shallow S fC C hS
  have hthird:=P.unselected_full_charge_shallow_gt_third S hz hfull hdis
  have hquad:=P.unselected_full_charge_shallow_quadratic S hz hfull hdis
  have hsmall:=P.unselected_full_charge_five_arc_bound S hz hfull hdis
  change P.capFiveArc<27/100 at hsmall
  by_cases hcut : P.capFiveArc≤13/50
  · have h0:=patch_anchor_priced_at_far_endpoint D S hz (C.face 0)
      (C.incoming 0) (C.outgoing 0) (C.ports_ne 0)
      (by rw [hcommon.1];exact hthird)
    have h1:=patch_anchor_priced_at_far_endpoint D S hz (C.face 1)
      (C.outgoing 1) (C.incoming 1) (C.ports_ne 1).symm
      (by rw [hcommon.2];exact hthird)
    rw [C.paired_left_np] at h0
    rw [C.paired_right_np] at h1
    have hd' : 1≤sharedCapacity (C.arcs hz)+eta*(∑ i : Fin 5,C.phases i) := by
      exact C.priced_demand_of_patch_bounds hz eta_mem h0 h1
    have hresource:=P.adjacent_cap_resource S hz hn hp hr hdis fC C
    rw [sum_seven] at hresource
    have he:=P.capEndPair_arc_sum hends
    change C.arcs hz 3+C.arcs hz 4=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) at he
    have hspan : C.arcs hz 3+C.arcs hz 4+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=P.capFiveArc := by
      dsimp only [capFiveArc]
      linarith only [he]
    have hfive : 1-5*(gapCap : ℝ)-P.capFiveArc≤
        C.arcs hz 0+C.arcs hz 1+C.arcs hz 2+C.arcs hz 5+C.arcs hz 6 := by
      linarith only [hresource,hspan]
    have hb:=small_budget_strict DiskCovering.N23.Lower.Classification.CapacityBounds.maxArc_le_gapCap
      (C.arcs_mem hz) hfive hcut C.phases_sum
    exact (not_lt_of_ge hd') hb
  · have hfar : 2*U<length (D.center (P.third 0)) :=
      DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput.radius_gt_twice hquad
        (le_of_not_ge hcut) (by linarith only [hsmall])
    have h0:=patch_view_lt_quarter_at_far_endpoint D S hz (C.face 0)
      (C.incoming 0) (C.outgoing 0) (C.ports_ne 0)
      (by rw [hcommon.1];exact hfar)
    have h1:=patch_view_lt_quarter_at_far_endpoint D S hz (C.face 1)
      (C.outgoing 1) (C.incoming 1) (C.ports_ne 1).symm
      (by rw [hcommon.2];exact hfar)
    have hd:=C.capacity_demand_of_patch_bounds hz
      (le_refl (edgeView D S (C.face 0))) (le_refl (edgeView D S (C.face 1)))
    have hE0:=normal_le_sixth (C.arcs_mem hz 0) (C.phases_mem 2)
    have hE1:=normal_le_sixth (C.arcs_mem hz 1) (C.phases_mem 3)
    have hE2:=normal_le_sixth (C.arcs_mem hz 2) (C.phases_mem 4)
    linarith only [hd,h0,h1,hE0,hE1,hE2]

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

