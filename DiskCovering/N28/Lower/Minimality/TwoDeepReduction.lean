module

public import DiskCovering.N28.Lower.Minimality.Routes16
public import DiskCovering.N28.Lower.Minimality.Flat27.SpokeRecovery
public import DiskCovering.N28.Lower.Minimality.Flat27.SpokeCatalogue
public import DiskCovering.N28.Lower.Minimality.FourStar16
public import DiskCovering.N28.Lower.Minimality.DeepBudget16
public import DiskCovering.N28.Lower.Minimality.Attachment16
public import DiskCovering.N28.Lower.Minimality.ThreeFanExit
public import DiskCovering.N28.Lower.Minimality.OneLinkExit16
public import DiskCovering.N28.Lower.Classification.CaseCover

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality
open Root (upperRadius)
open DiskCovering.Proof (NoStrictCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

/-- Sufficiency of the original rim and fan bounds. The ten-shell route is
excluded by the actual deep degree. On nine shells the shared deep edge
has exactly two ports. The graph and rooted word are then consequences. -/
theorem no_strict_cover_27 : NoStrictCover 27 upperRadius := by
  classical
  apply Classification.CaseCover.no_27_of_cases
  intro d r A hp h16
  obtain ⟨F⟩ := A.central (by decide) hp
  have no : IsEmpty (OwnerFace d) := ⟨fun f => EarPayment16.no_owner_face
    A.diagram.normalized A.normalized hp h16 f.val f.prop⟩
  have routes := Central27.routes16 F h16 A.strict A.diagram.normalized
  have low (z : Fin 27) (hz : z∉unitBoundaryCells d) : 4<(neighbors d z).card :=
    FourStar16.five_le A.diagram.cycle A.diagram.normalized A.normalized hp h16 hz
  have high (z : Fin 27) (hz : z∈deepSites d) : (neighbors d z).card≤7 :=
    DeepBudget16.degree_le_seven A.diagram.cycle A.diagram.normalized h16 hz
  have full := TwoSideCapacity.central_full F A.diagram.normalized A.normalized hp h16
  have ears := ThreeChain.shell_chords F A.diagram.normalized A.normalized hp h16 full
  have pos (i : Fin F.rim.size) (adv : 0<F.advance i) : 6≤(neighbors d (F.rim.vertex i)).card := by
    have hi := mem_interiorSites.mp (originalBlock_subset F.root (Finset.mem_inter.mp (F.rim.vertex_mem i)).1)
    have lower := low _ hi
    by_contra! small
    have five : (neighbors d (F.rim.vertex i)).card=5 := by omega
    have zero := FiveStar.Shallow16.zero_of_five F A.diagram.normalized A.normalized hp h16 no full i five
    omega
  have scarce := ThreeFan.unique F A.diagram.normalized A.normalized hp h16 routes no full
  have upper := TwoSideCapacity.advance_le_three F A.diagram.normalized A.normalized hp h16 full no
  have sizes := routes.supports.imp And.left And.left
  have few := ThreeChain.few_without_deep F A.diagram.normalized full sizes ears upper scarce low pos
  have nine := ThreeChain.nine_shells F A.diagram.normalized h16 full routes few high
  have ports := ThreeChain.two_ports F A.diagram.normalized A.normalized hp full nine.1 nine.2 ears few low high
  obtain ⟨w,hw,⟨core⟩⟩ := Flat27.TwoDeepRoute.SpokePairs.recovery Flat27.TwoDeepRoute.SpokePairs.catalogue F A.diagram.normalized full routes
    no h16 nine.1 ears few upper scarce ports low pos high
  exact core.excluded hw h16 A.diagram.normalized hp full

end DiskCovering.N28.Lower.Minimality
