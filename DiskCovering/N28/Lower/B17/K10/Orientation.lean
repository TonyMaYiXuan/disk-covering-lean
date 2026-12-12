module

public import DiskCovering.N28.Lower.B17.K10.Chart
public import DiskCovering.N28.Lower.Classification.OrientedPatch

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenOrientation
open DiskCovering.N28.Lower.B17.K10.TenChart Geometry.FiniteComplex.FiniteBoundaryIntegral Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Classification.AnnularReading Geometry.Basic.OrthogonalPhase
open scoped BigOperators

abbrev Triple:=Node×Node×Node
def corners (t : Triple) : Tile:={t.1,t.2.1,t.2.2}
def edges (t : Triple) : Finset (Node×Node):={(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}
def candidates:List Triple:=(List.finRange 10).flatMap fun i=>
  let a:=DiskCovering.N28.Lower.B17.K10.TenChart.shell i
  let b:=DiskCovering.N28.Lower.B17.K10.TenChart.shell (i+1)
  let c:=DiskCovering.N28.Lower.B17.K10.TenChart.shell (i+2)
  let e:=DiskCovering.N28.Lower.B17.K10.TenChart.shell (i+3)
  [(a,b,10),(a,c,10),(a,e,10),(a,b,c),(a,b,e),(a,c,e)]
def form (f : Tile):Triple:=(candidates.find? (fun t=>decide (corners t=f))).getD (0,0,0)
def sides (f : Tile):=edges (form f)
def boundary (i : Fin 10):Node×Node:=(DiskCovering.N28.Lower.B17.K10.TenChart.shell i,DiskCovering.N28.Lower.B17.K10.TenChart.shell (i+1))
abbrev Balanced (X : Finset Tile) : Prop := Classification.OrientedPatch.Balanced X form

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {r : Bool} (S : Reading 10 A.rim.size r) (D : deepSites d={A.root.val})

abbrev point (i : Node) := Classification.OrientedPatch.point S D i
abbrev integral (f : Tile) := Classification.OrientedPatch.integral S D form f
abbrev original {f : Tile} (h : f∈(Classification.OneDeepPatch.chart S D).patch) := Classification.OrientedPatch.original S D h
abbrev correspond := Classification.OrientedPatch.correspond S D

/-- Every triangle in this directed ten-face filling has the actual positive
area. Signed triangle sums and actual face sums have the same boundary, and
the signed area of each individual triangle is at most its actual area. -/
theorem positive (B : Balanced (Classification.OneDeepPatch.chart S D).patch) {f : Tile} (h : f∈(Classification.OneDeepPatch.chart S D).patch) :
    integral S D f=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (original S D h) :=
  Classification.OrientedPatch.positive S D form B h

end
end DiskCovering.N28.Lower.B17.K10.TenOrientation
