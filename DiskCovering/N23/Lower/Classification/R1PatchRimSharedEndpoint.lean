module

public import DiskCovering.N23.Lower.Classification.ShortPatchSignedRim
public import DiskCovering.N23.Lower.Classification.R1SelectedCollisionMate
public import DiskCovering.N23.Lower.Classification.MixedRimCarrier
public import DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry

@[expose] public section

/-! A whole original patch and the original rim edge selected by its
true spoke mate share one physical endpoint. The outside witness of
that rim edge is inserted into the signed turn before taking a bound.
The two original port orientations decide which path is reversed.

The final collision consumer obtains its mate and rim edge from the
actual B14 parent. It accepts no independent angle or endpoint alignment
premise. A long patch can use this bound regardless of whether the
colliding charge is normal or belongs to a different short patch.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem patch_other_in_partner (f : PatchFace D S) (j : Fin 2) :
    other f.val j∈(partner D S f).val.val := by
  fin_cases j
  · exact partner_left D S f
  · exact partner_right D S f

/-- The sign is the original root-spoke orientation. The original
nonroot partner proves that reversing the opposite chord is legitimate.
-/
theorem patch_edgeTurn_signed_port (f : PatchFace D S)
    (j k : Fin 2) (hjk : j≠k) :
    edgeTurn D S f.val=portSign D S (f.val,j)*
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (other f.val j)) (D.center (other f.val k)) := by
  obtain ⟨w,hw⟩:=S.outside_halfPlane (partner D S f).val (partner D S f).property.2
  have hanti:=DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane
    (hw _ (partner_right D S f)) (hw _ (partner_left D S f))
  rcases (show ∀ i : Fin 2, i=0 ∨ i=1 by decide +kernel) j with rfl | rfl <;>
    rcases (show ∀ i : Fin 2, i=0 ∨ i=1 by decide +kernel) k with rfl | rfl
  · exact (hjk rfl).elim
  · by_cases hf : forward D S f.val 0
    · simp only [edgeTurn,opposite,portSign,ite_eq_left hf,one_mul]
    · simpa only [edgeTurn,opposite,portSign,ite_eq_right hf,
        neg_one_mul] using hanti
  · by_cases hf : forward D S f.val 0
    · have hk : ¬forward D S f.val 1:=fun h=>((forward_other D S f.val).mp h) hf
      simp only [edgeTurn,opposite,portSign,ite_eq_left hf,ite_eq_right hk,
        neg_one_mul]
      linarith only [hanti]
    · have hk : forward D S f.val 1:=(forward_other D S f.val).mpr hf
      simp only [edgeTurn,opposite,portSign,ite_eq_right hf,ite_eq_left hk,
        one_mul]
  · exact (hjk rfl).elim

private theorem port_end_of_not_forward (hz : ShellNeighbors D S)
    (p : Port D S) (hp : ¬forward D S p.1 p.2) :
    other p.1 p.2=D.centralBoundary.vertex
      (finRotate D.centralBoundary.size (portEdge D S hz p.1 p.2)) := by
  exact (port_incident D S hz p.1 p.2).resolve_left
    (fun h=>hp ((port_forward_iff D S hz p.1 p.2).mpr h))

private theorem patch_chord_sq_upper (f : PatchFace D S) (j k : Fin 2) :
    sqDist (D.center (other f.val j)) (D.center (other f.val k))≤(2*U)^2 := by
  have h:=D.face_edge_length f.val.val (other_mem f.val j) (other_mem f.val k)
  have hl : length (vsub (D.center (other f.val j)) (D.center (other f.val k)))≤2*U := by
    linarith only [h,D.rho_lt]
  have hs:=(sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ)≤2) U_pos.le)).mpr hl
  rw [length_sq] at hs
  exact hs

/-- One whole original patch and its mate's genuine rim edge. The far
endpoint keeps its actual paired radial bound, including the other
original mate. Both possible directed orientations are covered.
-/
theorem patch_mate_rim_turn_bound (hz : ShellNeighbors D S)
    (f : PatchFace D S) (j k : Fin 2) (hjk : j≠k) :
    edgeTurn D S f.val+
      rimTurn D (portEdge D S hz (mate D S (f.val,j)).1 (mate D S (f.val,j)).2)≤
      DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (portArc D S hz (mate D S (f.val,j)))
        (pairedArc D S hz (f.val,k)) := by
  let p : Port D S:=mate D S (f.val,j)
  let i:=portEdge D S hz p.1 p.2
  let E:=D.witness (D.centralBoundary.outsideFace i)
  have hE : U*(radialT U (portArc D S hz p)-1)≤length E :=
    D.rim_outside_witness_radius_lower i
  have hleft : sqDist E (D.center (D.centralBoundary.vertex i))≤U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have hright : sqDist E (D.center (D.centralBoundary.vertex
      (finRotate D.centralBoundary.size i)))≤U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have hendpoint : other p.1 p.2=other f.val j:=mate_endpoint D S (f.val,j)
  have hchord:=patch_chord_sq_upper D S f j k
  have hturn:=patch_edgeTurn_signed_port D S f j k hjk
  have hfar:=paired_radius D S hz (f.val,k)
  change edgeTurn D S f.val+rimTurn D i≤
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (portArc D S hz p)
      (pairedArc D S hz (f.val,k))
  by_cases hf : forward D S f.val j
  · have hp : ¬forward D S p.1 p.2 :=
      fun h=>((mate_forward D S (f.val,j)).mp h) hf
    have he : other f.val j=D.centralBoundary.vertex
        (finRotate D.centralBoundary.size i) :=
      hendpoint.symm.trans (port_end_of_not_forward D S hz p hp)
    have hcommon : sqDist E (D.center (other f.val j))≤U^2 := by
      rw [he]
      exact hright
    have hbound:=DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.physical_turn_bound
      (portArc_mem D S hz p) (pairedArc_mem D S hz (f.val,k))
      hE hfar hleft hcommon hchord
    simp only [portSign,ite_eq_left hf,one_mul] at hturn
    rw [hturn]
    have heq : DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (D.centralBoundary.vertex i))
        (D.center (other f.val j))=rimTurn D i := by rw [he];rfl
    rw [heq] at hbound
    rw [add_comm]
    exact (le_abs_self _).trans hbound
  · have hp : forward D S p.1 p.2:=(mate_forward D S (f.val,j)).mpr hf
    have he : other f.val j=D.centralBoundary.vertex i :=
      hendpoint.symm.trans ((port_forward_iff D S hz p.1 p.2).mp hp)
    have hcommon : sqDist E (D.center (other f.val j))≤U^2 := by
      rw [he]
      exact hleft
    have hbound:=DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.physical_turn_bound
      (portArc_mem D S hz p) (pairedArc_mem D S hz (f.val,k))
      hE hfar hright hcommon hchord
    have hdots:=D.mixedCarrier_endpoint_dots ∅ i
    have hanti:=DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane hdots.2 hdots.1
    have heq : DiskCovering.Geometry.Basic.SignedAngle.turn
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
        (D.center (other f.val j))= -rimTurn D i := by
      rw [he]
      exact hanti
    rw [heq] at hbound
    simp only [portSign,ite_eq_right hf,neg_one_mul] at hturn
    have hsum : edgeTurn D S f.val+rimTurn D i=
        -(-rimTurn D i+DiskCovering.Geometry.Basic.SignedAngle.turn
          (D.center (other f.val j)) (D.center (other f.val k))) := by
      rw [hturn]
      ring
    rw [hsum]
    exact (neg_le_abs _).trans hbound

/-- The colliding original charge is precisely the charge represented
by the patch port's original mate. This is an edge identity, not merely
an equality between two independently chosen scalar arcs.
-/
theorem patch_collision_chargeEdge_eq_mate (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (f : PatchFace D S) (j : Fin 2) (d : Charge D S)
    (hne : (Sum.inr (f,j) : Charge D S)≠d)
    (he : chargeOwner D S hz (.inr (f,j))=chargeOwner D S hz d) :
    chargeEdge D S hz d=
      portEdge D S hz (mate D S (f.val,j)).1 (mate D S (f.val,j)).2 := by
  cases d with
  | inl n =>
    obtain ⟨k,hk⟩:=normal_patch_collision_mate_b14 D S hz hB hd hq n f j he.symm
    have hm:=congrArg (mate D S) hk
    rw [mate_involutive] at hm
    rw [←hm,normal_portEdge D S hz n.val n.property k]
    rfl
  | inr p =>
    have hfg : f≠p.1 := by
      intro hh
      have he' : chargeOwner D S hz (.inr (f,j))=
          chargeOwner D S hz (.inr (f,p.2)) := by
        have hp : (f,p.2)=p := Prod.ext hh rfl
        rw [hp]
        exact he
      have hj:=patch_terminal_owner_injective D S hz f he'
      apply hne
      exact congrArg Sum.inr (Prod.ext hh hj)
    rw [patch_collision_mate_b14 D S hz hB hd hq f p.1 j p.2 hfg he]
    rfl

/-- Complete geometric consumer for any actual B14 patch collision.
The same raw owner arc enters the outside-witness radial bound; the
other patch endpoint retains its paired max. The collided charge may
be a normal face or an original port of a different patch face.
-/
theorem patch_collision_shared_endpoint_capacity (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (f : PatchFace D S) (j k : Fin 2) (hjk : j≠k) (d : Charge D S)
    (hne : (Sum.inr (f,j) : Charge D S)≠d)
    (he : chargeOwner D S hz (.inr (f,j))=chargeOwner D S hz d) :
    edgeTurn D S f.val+rimTurn D (chargeEdge D S hz d)≤
      DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity
        ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (f,j)))) (pairedArc D S hz (f.val,k)) := by
  have hi:=patch_collision_chargeEdge_eq_mate D S hz hB hd hq f j d hne he
  have ha : portArc D S hz (mate D S (f.val,j))=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (f,j))) := by
    change (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz
      (mate D S (f.val,j)).1 (mate D S (f.val,j)).2))=_
    rw [←hi]
    exact congrArg (Energy.Analytic.RadialStrictVoronoiCover.arc D) he.symm
  rw [hi,←ha]
  exact patch_mate_rim_turn_bound D S hz f j k hjk

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
