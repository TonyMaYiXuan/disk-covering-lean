module

public import DiskCovering.N23.Lower.Classification.LocalEarTriangleCapacity
public import DiskCovering.N23.Lower.Classification.R1RepeatedNormal

@[expose] public section

/-! Exact signed-turn replacement of one genuine short patch by its
two original rim edges. The nonroot partner avoids the origin and has
one common strict half-plane. Its original port orientations decide
the signs. No unsigned triangle inequality or independent endpoint
replacement is substituted for this identity.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def rimTurn (i : Fin D.centralBoundary.size) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (D.centralBoundary.vertex i))
    (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))

theorem normal_edgeTurn_eq_rimTurn (f : NormalFace D S) :
    edgeTurn D S f.val=rimTurn D (normalIndex D S f.val f.property) := by
  rw [edgeTurn,normal_opposite D S f.val f.property]
  rfl

private theorem partner_other (f : PatchFace D S) (j : Fin 2) :
    other f.val j∈(partner D S f).val.val := by
  fin_cases j
  · exact partner_left D S f
  · exact partner_right D S f

/-- One actual short-patch rim turn, with the sign selected by its
original root-spoke orientation and the same original partner ear.
-/
theorem short_patch_port_signed_turn (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) (j : Fin 2) :
    rimTurn D (portEdge D S hz f.val j)=
      portSign D S (f.val,j)*DiskCovering.Geometry.Basic.SignedAngle.turn
        (D.center (other f.val j)) (D.center (earVertex D S f)) := by
  obtain ⟨w,hw⟩:=S.outside_halfPlane (partner D S f).val (partner D S f).property.2
  rcases short_patch_port_endpoints D S hz f hf j with h | h
  · have hforward : forward D S f.val j:=(port_forward_iff D S hz f.val j).mpr h.1
    simp only [rimTurn,portSign,ite_eq_left hforward,one_mul]
    rw [←h.1,←h.2]
  · have hforward : ¬forward D S f.val j := by
      intro hforward
      have he : other f.val j=earVertex D S f:=
        ((port_forward_iff D S hz f.val j).mp hforward).trans h.1.symm
      exact earVertex_not_neighbor D S f (he ▸ endpoint_neighbor D S f.val j)
    simp only [rimTurn,portSign,ite_eq_right hforward,neg_one_mul]
    rw [←h.1,←h.2]
    exact DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane
      (hw _ (earVertex_spec D S f).1) (hw _ (partner_other D S f j))

/-- The signed turn of a true short root patch equals the sum of its
two original directed rim turns. Both physical port edges are retained.
-/
theorem short_patch_edgeTurn_sum (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) :
    edgeTurn D S f.val=∑ j : Fin 2,rimTurn D (portEdge D S hz f.val j) := by
  rw [Fin.sum_univ_two,short_patch_port_signed_turn D S hz f hf 0,
    short_patch_port_signed_turn D S hz f hf 1]
  obtain ⟨w,hw⟩:=S.outside_halfPlane (partner D S f).val (partner D S f).property.2
  have h0:=hw _ (partner_left D S f)
  have h1:=hw _ (partner_right D S f)
  have he:=hw _ (earVertex_spec D S f).1
  by_cases hforward : forward D S f.val 0
  · have hback : ¬forward D S f.val 1:=
      fun h=>((forward_other D S f.val).mp h) hforward
    have hadd:=DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane h0 he h1
    have hanti:=DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane he h1
    simp only [edgeTurn,opposite,ite_eq_left hforward,
      portSign,ite_eq_right hback,one_mul,neg_one_mul]
    linarith only [hadd,hanti]
  · have hback : forward D S f.val 1:=(forward_other D S f.val).mpr hforward
    have hadd:=DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane h1 he h0
    have hanti:=DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane he h0
    simp only [edgeTurn,opposite,ite_eq_right hforward,
      portSign,ite_eq_left hback,one_mul,neg_one_mul]
    linarith only [hadd,hanti]

/-- An individual original rim turn is paid by its own original E
envelope. The real outside-face witness provides its chord capacity.
-/
theorem rimTurn_le_normal_envelope (T : OriginStar D) (i : Fin D.centralBoundary.size) :
    rimTurn D i≤pricedEnvelope .E U 0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) := by
  have ht : rimTurn D i≤Energy.SupportCapacity.SupportCapacityGeometry.viewShare (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :=
    (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  have hp:=DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem U_pos
    (D.center (D.centralBoundary.vertex i))
    (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
  have hmax:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E (D.physical_arc (D.supportOwner i))
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10)) hp
  simp only [zero_mul,sub_zero] at hmax
  exact ht.trans ((rim_E D T i).trans hmax)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
