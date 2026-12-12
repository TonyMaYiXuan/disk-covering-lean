module

public import DiskCovering.N30.Lower.B18.K9.Shell.Necessary
public import DiskCovering.N30.Lower.B18.K10.Chart
public import DiskCovering.N30.Lower.B18.K10.Angular
public import DiskCovering.N30.Lower.B18.Caps.Quad.Exit
public import DiskCovering.N30.Lower.B18.K10.Degrees.Score

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary
open Planar.B18Actual (physical_shape)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

structure Remaining where
  P : Data M.diagram.center (originalBlock M.root)
  ten : P.size=10
  whole : originalBlock M.root=Q D
  x : Fin M.diagram.m
  y : Fin M.diagram.m
  distinct : x≠y
  pair : deepSites M.diagram.center={x,y}
  edge : VoronoiAdjacent M.diagram.center x y
  a : Nat
  b : Nat
  positive : 1≤a
  ordered : a≤b
  upper : 2≤b
  low_degree : (neighbors M.diagram.center x).card=a+3
  high_degree : (neighbors M.diagram.center y).card=b+3
  hats : a+b+(shellTriangles D).card=8
  ears_max : ears D≤1
  degree_ok : Degrees.B18Actual.TenDegreeBill.openDegrees a b (ears D)=true
  score_ok : (Degrees.B18Actual.TenDegreeScore.score (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P ten whole):Int)<Degrees.B18Actual.TenDegreeData.limit a b
  one_quad : (Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P ten x y)).card≤1
  tag : Option (Nat×Nat)
  tag_ear : (tag=none) ↔ ears D=0
  read : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P ten whole=Fans.B18Actual.FanChart.word (Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P ten whole) tag)
  port : ∀i h,tag=some (i,h) → ∃t : Fin 10,∃k : Fin ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P ten whole).width t),
    i=t.val ∧ h=k.val ∧ Caps.B18Actual.CapRead.marked (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P ten whole) t k.val
  angle_ok : DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.permitted (Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M P ten whole x y))
    (Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P ten whole) tag)=true

theorem original (hm : M.diagram.m=30) (hb : M.diagram.B=18) : Nonempty (Remaining M):=by
  obtain ⟨P,_,whole,_,_,nine|ten⟩:=physical_shape M hm hb
  · exact (K9.Shell.B18Actual.NineNecessary.excluded M P nine.size whole hb hm).elim
  obtain ⟨x,y,xy,both,_⟩:=ten.deep
  have few:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenChart.few_ears M P whole hm hb ten
  have edge:=(DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts.physical_ports M hm hb whole xy both).1
  obtain ⟨a,b,pos,asc,high,total,cases⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts.degree_census M hm hb P whole ten.size xy both
  have make (s t : Fin M.diagram.m) (ne : s≠t) (pair : deepSites M.diagram.center={s,t}) (near : VoronoiAdjacent M.diagram.center s t)
      (dx : (neighbors M.diagram.center s).card=a+3) (dy : (neighbors M.diagram.center t).card=b+3) : Nonempty (Remaining M):=by
    have allowed:=Degrees.B18Actual.TenDegreeBill.physical M P ten.size whole hm hb pair near
    rw [dx,dy] at allowed
    have short : (Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P ten.size s t)).card≤1:=by
      by_contra! many
      exact Caps.Quad.B18Actual.QuadExit.eighteen M P whole ten.size hm hb pair near (by omega)
    obtain ⟨tag,read,seam,port,angle⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.original_with_port M P ten.size whole hb s t hm pair near few
    exact ⟨⟨P,ten.size,whole,s,t,ne,pair,near,a,b,pos,asc,high,dx,dy,total,few,
      Degrees.B18Actual.TenDegreeBill.filter (by omega) few allowed,Degrees.B18Actual.TenDegreeScore.original M P ten.size whole hm hb few pair near pos asc high (by omega) dx dy,short,tag,seam,read,port,angle⟩⟩
  rcases cases with ⟨dx,dy⟩|⟨dy,dx⟩
  · exact make x y xy both edge dx dy
  · exact make y x xy.symm (both.trans (Finset.pair_comm x y)) edge.symm dy dx

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary
