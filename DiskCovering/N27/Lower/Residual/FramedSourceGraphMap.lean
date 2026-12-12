module

public import DiskCovering.N27.Lower.Residual.SourceGraphMap
public import DiskCovering.N27.Lower.Residual.CellIncidence
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-!
# One actual graph, in a checked cyclic angular frame

Reframing changes only which actual boundary switch a source anchor names.
The target vertices, adjacency and physical site map remain the same. The
original finite source-map checker is used without strengthening its scope.
All active hub triples are realized by one common nearest-cell witness;
inactive positive-scope hubs need no spurious triangle.
-/
namespace DiskCovering.N27.Lower.Residual.SourceGraphMap
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.CompetitorGeometry DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

def Graph.reframe {B N : ℕ} (g : Graph B N)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data B) : Graph B N where
  owner := fun i => g.owner (frame.anchor i)
  adjacency := g.adjacency

noncomputable section
variable {R : ℝ} {n N : ℕ} (C : ActualCompetitor R)

structure FramedRealization (hcount : C.ownerCycle.count=n+1)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (g : Graph (n+1) N) where
  vertex : Fin N → Fin C.siteCount
  owner : ∀ i,
    vertex (g.owner i 0)=DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount (frame.anchor i) ∧
    vertex (g.owner i 1)=DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount
      (SourcePathDomain.Cyclic.next (frame.anchor i))
  adjacency : ∀ a b, g.adjacency a b=true →
    DiskCovering.N27.Lower.Residual.SourceIncidence.Related C (vertex a) (vertex b)

namespace Realization
variable {C} {hcount : C.ownerCycle.count=n+1} {g : Graph (n+1) N}

/-- The owner pair is taken at the reindexed switch, while the entire
physical vertex map and every actual graph edge stay unchanged. -/
def reframe (actual : Realization C hcount g)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) :
    FramedRealization C hcount frame (g.reframe frame) where
  vertex := actual.vertex
  owner := fun i => actual.owner (frame.anchor i)
  adjacency := actual.adjacency

end Realization

namespace FramedRealization
variable {C} {hcount : C.ownerCycle.count=n+1}
    {frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)} {g : Graph (n+1) N}

theorem related (actual : FramedRealization C hcount frame g) {a b : Fin N}
    (h : g.Related a b) : DiskCovering.N27.Lower.Residual.SourceIncidence.Related C (actual.vertex a) (actual.vertex b) := by
  rcases h with h | h
  · exact Or.inl (congrArg actual.vertex h)
  · exact actual.adjacency a b h

def image (actual : FramedRealization C hcount frame g) (mapping : Map N) (d : Data)
    (f : ℕ) (j : Fin 3) : Fin C.siteCount :=
  if ActiveFace d f then actual.vertex (mapping.image f j)
  else actual.vertex (mapping.center 0)

theorem image_related (actual : FramedRealization C hcount frame g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true)
    (f : ℕ) (i j : Fin 3) :
    DiskCovering.N27.Lower.Residual.SourceIncidence.Related C (actual.image mapping d f i) (actual.image mapping d f j) := by
  by_cases active : ActiveFace d f
  · obtain ⟨e,he,hface⟩ := active
    have hactive : ActiveFace d f := ⟨e,he,hface⟩
    have hv := (mapping.check_valid g d checked).2 e he
    have hr : d.geometry.rods.get e=(.face f,(d.geometry.rods.get e).2) := by
      apply Prod.ext
      · exact hface
      · rfl
    rw [hr] at hv
    simpa only [image,ite_eq_left hactive] using actual.related (hv.2 i j)
  · simp only [image,ite_eq_right active]
    exact DiskCovering.N27.Lower.Residual.SourceIncidence.related_self C _

def witness (actual : FramedRealization C hcount frame g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true) (f : ℕ) : Point :=
  Classical.choose (DiskCovering.N27.Lower.Residual.SourceIncidence.image_common_cell C (actual.image mapping d f)
    (actual.image_related mapping d checked f))

theorem witness_cells (actual : FramedRealization C hcount frame g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true)
    (f : ℕ) (j : Fin 3) :
    VoronoiCell C.centers (actual.image mapping d f j) (actual.witness mapping d checked f) :=
  Classical.choose_spec (DiskCovering.N27.Lower.Residual.SourceIncidence.image_common_cell C (actual.image mapping d f)
    (actual.image_related mapping d checked f)) j

def placement (actual : FramedRealization C hcount frame g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true) : Placement C.siteCount where
  centerMap := fun v => actual.vertex (mapping.center v)
  anchors := fun i => if h : i<n+1 then
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor C hcount (frame.anchor ⟨i,h⟩) else (0,0)
  faceWitness := actual.witness mapping d checked

/-- The map supplies every REQUIRED arm's actual cell membership. In
particular the two owner endpoints belong to the same reindexed switch. -/
def incidence (actual : FramedRealization C hcount frame g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true) :
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.FramedIncidence C hcount d frame where
  placement := actual.placement mapping d checked
  cells := by
    intro e he
    have hv := (mapping.check_valid g d checked).2 e he
    rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
    cases hub with
    | anchor i =>
        rw [hr] at hv
        obtain ⟨j,rfl,hj⟩ := hv
        have hh := C.ownerCycle.switch_cells (cycleIndex C hcount (frame.anchor j))
        rcases hj with hj | hj
        · have hid := (congrArg actual.vertex hj).trans (actual.owner j).1
          simpa only [placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,hr,dite_eq_left j.isLt,hid,
            DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor,DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner] using hh.1
        · have hid := (congrArg actual.vertex hj).trans (actual.owner j).2
          simpa only [placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,hr,dite_eq_left j.isLt,hid,
            DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor,DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,cycleIndex_next] using hh.2
    | face f =>
        rw [hr] at hv
        obtain ⟨j,hj⟩ := hv.1
        have active : ActiveFace d f := ⟨e,he,by simp only [hr]⟩
        have hid : actual.vertex (mapping.center v)=actual.image mapping d f j := by
          simpa only [image,ite_eq_left active] using congrArg actual.vertex hj
        simpa only [placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,hr,hid] using
          actual.witness_cells mapping d checked f j
  anchors := by
    intro i
    simp only [placement,dite_eq_left i.isLt]

@[simp] theorem incidence_centerMap (actual : FramedRealization C hcount frame g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true) :
    (actual.incidence mapping d checked).placement.centerMap=
      fun v => actual.vertex (mapping.center v) := rfl

theorem premises (actual : FramedRealization C hcount frame g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true) :
    (actual.incidence mapping d checked).placement.Premises d C.centers C.coveringRadius :=
  (actual.incidence mapping d checked).toCellIncidence.premises

end FramedRealization



end
end DiskCovering.N27.Lower.Residual.SourceGraphMap
