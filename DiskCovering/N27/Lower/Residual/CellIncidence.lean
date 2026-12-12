module

public import DiskCovering.N27.Lower.Residual.PhaseFrame
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-!
# Actual common-cell incidence, independent of the source's angular frame

Every required arm has its actual nearest-cell membership at the same hub.
This is the geometric hypothesis needed for clique augmentation. It contains
no radius bound or continuous domain field: both are derived below from the
actual competitor. The canonical incidence remains available unchanged.

A framed incidence additionally identifies every source anchor with the
actual switch named by the shared finite cyclic-angle certificate. One plane
isometry then transforms all centers, anchors and face witnesses together.
-/
namespace DiskCovering.N27.Lower.Residual.CompetitorGeometry
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

noncomputable section
variable {R : ℝ} {n : ℕ}

structure CellIncidence (C : ActualCompetitor R) (d : Data) where
  placement : Placement C.siteCount
  cells : ∀ e : d.Rod, d.Required e →
    VoronoiCell C.centers (placement.centerMap (d.geometry.rods.get e).2)
      (placement.position C.centers (.inl (d.geometry.rods.get e).1))

namespace CellIncidence
variable {C : ActualCompetitor R} {d : Data}

def center (I : CellIncidence C d) : ℕ → Fin C.siteCount := I.placement.centerMap

theorem premises (I : CellIncidence C d) :
    I.placement.Premises d C.centers C.coveringRadius := by
  intro e he
  exact cell_distance_le C.covers_actual (I.cells e he)

end CellIncidence

namespace Incidence
variable {C : ActualCompetitor R} {hcount : C.ownerCycle.count=n+1} {d : Data}

/-- Existing canonical incidences enter the more general common-cell API
without changing their center map, anchor points or common witnesses. -/
def toCells (I : Incidence C hcount d) : CellIncidence C d where
  placement := I.placement
  cells := by
    intro e he
    have hb := I.arm_binding e he
    rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
    cases hub with
    | face f =>
        rw [hr] at hb
        simpa [hr,Incidence.placement,DiskCovering.N27.Lower.Residual.Placement.position_roles] using hb
    | anchor i =>
        rw [hr] at hb
        rcases hb with ⟨j,rfl,hj⟩
        have hh := C.ownerCycle.switch_cells (cycleIndex C hcount j)
        have hjle : j.val ≤ n := by omega
        rcases hj with hj | hj
        · simpa [hr,Incidence.placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,hjle,
            anchor,owner,hj] using hh.1
        · simpa [hr,Incidence.placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,hjle,
            anchor,owner,hj,cycleIndex_next] using hh.2

@[simp] theorem toCells_center (I : Incidence C hcount d) :
    I.toCells.center=I.center := rfl

@[simp] theorem toCells_placement (I : Incidence C hcount d) :
    I.toCells.placement=I.placement := rfl

end Incidence

structure FramedIncidence (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count=n+1) (d : Data)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) extends CellIncidence C d where
  anchors : ∀ i : Fin (n+1), placement.anchors i.val=anchor C hcount (frame.anchor i)

namespace FramedIncidence
variable {C : ActualCompetitor R} {hcount : C.ownerCycle.count=n+1} {d : Data}
    {frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)}

def actualTurn (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    (i : Fin (n+1)) : ℝ := turnsAt C hcount i.succ

theorem dimension_pos (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1) :
    0<n := by
  have h := C.owners_range.1
  rw [← C.ownerCycle_count,hcount] at h
  omega

theorem actual_domain (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1) :
    SourcePathDomain.Cyclic.Domain (actualTurn C hcount) := by
  intro i
  have he : forwardSpan (actualTurn C hcount) i (SourcePathDomain.Cyclic.next i)=
      forwardSpan (gauge C hcount) i (SourcePathDomain.Cyclic.next i) := by
    simp only [forwardSpan,actualTurn,gauge]
    ring
  rw [he]
  exact gauge_cyclic_domain C hcount i

def base (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) : ℝ :=
  actualTurn C hcount frame.base

def coordinates (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) : DiskCovering.N27.Lower.Residual.PhaseLeaf.RVec n :=
  DiskCovering.N27.Lower.Residual.PhaseFrame.coordinates frame (actualTurn C hcount)

def centers (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) : Fin C.siteCount → Point :=
  fun i => DiskCovering.N27.Lower.Residual.PhaseFrame.transformPoint frame (base C hcount frame) (C.centers i)

def normalizedPlacement (I : FramedIncidence C hcount d frame) : Placement C.siteCount :=
  DiskCovering.N27.Lower.Residual.PhaseFrame.transformPlacement frame (base C hcount frame) I.placement

theorem normalizedPremises (I : FramedIncidence C hcount d frame) :
    I.normalizedPlacement.Premises d (centers C hcount frame) C.coveringRadius :=
  DiskCovering.N27.Lower.Residual.PhaseFrame.premises frame (base C hcount frame) I.placement C.centers
    C.coveringRadius d I.toCellIncidence.premises

theorem normalizedDomain (checked : frame.check=true) :
    SourcePathDomain.Cyclic.Domain (DiskCovering.N27.Lower.Residual.SourcePhysical.turns (coordinates C hcount frame)) := by
  rw [coordinates,DiskCovering.N27.Lower.Residual.PhaseFrame.turns_coordinates]
  exact DiskCovering.N27.Lower.Residual.PhaseFrame.domain (dimension_pos C hcount) frame checked
    (actualTurn C hcount) (actual_domain C hcount)

theorem normalizedAnchor (I : FramedIncidence C hcount d frame)
    (checked : frame.check=true) (i : Fin (n+1)) :
    I.normalizedPlacement.anchors i.val=
      unitPoint (2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns (coordinates C hcount frame) i) := by
  change DiskCovering.N27.Lower.Residual.PhaseFrame.transformPoint frame (base C hcount frame) (I.placement.anchors i.val)=_
  rw [I.anchors,anchor_eq_turn,coordinates,DiskCovering.N27.Lower.Residual.PhaseFrame.turns_coordinates]
  simpa only [DiskCovering.N27.Lower.Residual.PhaseFrame.unitPoint_turn,actualTurn,base] using
    DiskCovering.N27.Lower.Residual.PhaseFrame.transform_anchor (dimension_pos C hcount) frame checked (actualTurn C hcount) i

end FramedIncidence




end
end DiskCovering.N27.Lower.Residual.CompetitorGeometry
