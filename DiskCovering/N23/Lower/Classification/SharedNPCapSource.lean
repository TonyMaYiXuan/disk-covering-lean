module

public import DiskCovering.N23.Lower.Classification.SharedNormalPatchGeometry
public import DiskCovering.N23.Lower.Geometry.SharedNPPhase

@[expose] public section

/-! The two-path N/P phase packet is applied to the actual common
shallow vertex and all three original support witnesses. Its far arc
may be that same owner's original responsibility arc or full footprint;
the caller supplies the corresponding actual radial inequality. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace SharedNormalPatch
variable {D S} {hz : ShellNeighbors D S} (P : SharedNormalPatch D S hz)

theorem packet_bound (hf : ShortPatch D S hz P.patch) {b : ℝ}
    (hb : b∈physicalDomain U)
    (hrad : U*radialT U b≤length (D.center (D.boundary.owner P.farOwner))) :
    ∃ close : Bool,
      edgeTurn D S P.normal.val+edgeTurn D S P.patch.val-
        DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta*edgePhase D S P.normal.val-
        DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta*edgePhase D S P.patch.val≤
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet close P.arc b-DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta/2+
        DiskCovering.N23.Lower.Geometry.SharedEarPhase.phaseMaximum DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta DiskCovering.N23.Lower.Geometry.SharedNPPhase.loss := by
  have hp := edgePhase_mem D S P.normal.val
  have hq := edgePhase_mem D S P.patch.val
  have hr := P.far_witness_radius_at hrad
  have hturn := sub_le_sub_right (sub_le_sub_right P.turns_le_abs
    (DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta*edgePhase D S P.normal.val))
    (DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta*edgePhase D S P.patch.val)
  by_cases hclose : length P.point/U≤radialT U P.arc-2+1/10
  · have h := DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet_bound true P.physical_arc hb hp hq P.owner_radius
      hclose hr
      P.normal_end_in_owner P.point_in_owner (P.tip_in_owner hf)
      P.normal_witness_owner P.normal_witness_point P.normal_witness_end
      P.near_witness_owner P.near_witness_point (P.near_witness_tip hf)
      (P.far_witness_tip hf) P.far_witness_end P.chord_phase P.normal_capacity P.ear_turn
    exact ⟨true,hturn.trans h⟩
  · have h := DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet_bound false P.physical_arc hb hp hq P.owner_radius
      (by simpa only [Bool.false_eq_true,ite_false] using (le_of_not_ge hclose)) hr
      P.normal_end_in_owner P.point_in_owner (P.tip_in_owner hf)
      P.normal_witness_owner P.normal_witness_point P.normal_witness_end
      P.near_witness_owner P.near_witness_point (P.near_witness_tip hf)
      (P.far_witness_tip hf) P.far_witness_end P.chord_phase P.normal_capacity P.ear_turn
    exact ⟨false,hturn.trans h⟩

end SharedNormalPatch

namespace SharedNPCapSource

theorem packet_bound (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (n : NormalFace D S) (f : PatchFace D S) (hf : ShortPatch D S hz f)
    (j k : Fin 2) (hjk : j≠k)
    (he : chargeOwner D S hz (.inl n)=chargeOwner D S hz (.inr (f,j)))
    {b : ℝ} (hb : b∈physicalDomain U)
    (hrad : U*radialT U b≤length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val k))))) :
    ∃ close : Bool,
      edgeTurn D S n.val+edgeTurn D S f.val-
        (123/1000 : ℝ)*edgePhase D S n.val-(123/1000 : ℝ)*edgePhase D S f.val≤
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet close (portArc D S hz (f.val,j)) b-123/2000+
        DiskCovering.N23.Lower.Geometry.SharedEarPhase.phaseMaximum (123/1000) (63/1000) := by
  let P := DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.of_collision (D:=D) (S:=S) (hz:=hz) hB hd hq n f j he
  have hfar : P.farPort=k := DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.otherPort_eq hjk
  have hrad' : U*radialT U b≤length (D.center (D.boundary.owner P.farOwner)) := by
    change U*radialT U b≤length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val P.farPort))))
    rw [hfar]
    exact hrad
  obtain ⟨close,h⟩ := P.packet_bound hf hb hrad'
  refine ⟨close,?_⟩
  rw [P.shared_arc] at h
  change edgeTurn D S n.val+edgeTurn D S f.val-
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta*edgePhase D S n.val-
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta*edgePhase D S f.val≤
    DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet close (portArc D S hz (f.val,j)) b-
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta/2+
      DiskCovering.N23.Lower.Geometry.SharedEarPhase.phaseMaximum DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta DiskCovering.N23.Lower.Geometry.SharedNPPhase.loss at h
  norm_num only [DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta,DiskCovering.N23.Lower.Geometry.SharedNPPhase.loss] at h
  exact h

end SharedNPCapSource
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
