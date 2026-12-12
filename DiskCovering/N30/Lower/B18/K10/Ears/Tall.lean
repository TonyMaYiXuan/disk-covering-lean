module

public import DiskCovering.N30.Lower.B18.K10.Ears.RealEdges
public import DiskCovering.N30.Lower.B18.K10.Ears.TallTable

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTall
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan
open Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal Fans.Three.B18Actual.ThreeFanLocated K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges
open scoped BigOperators Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

theorem physical (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1)
    (high : 3.75≤Real.sqrt (length (norm (loc M P whole s 0))*length (norm (loc M P whole s 3)))) :
    -4.5527≤∑k∈Finset.range 3,earned D (path D (Planar.B18Actual.RunGeometry.first M P s) k):=by
  apply three_of M P whole s few count plain
  obtain ⟨T,bind⟩:=Fans.Three.B18Actual.ThreeFanLocated.located (from_ring M P whole s few count plain)
  obtain ⟨tree,ok⟩:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.book
  have pay:=Fans.Three.B18Actual.ThreeFanDecision.sound T DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.rate (by norm_num [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.rate]) (by norm_num [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.rate]) tree DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.box
    ⟨by simpa [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.box] using high,T.radial.2,by simpa [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.box] using T.gap.1.le,
      by simpa [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.box] using T.gap.2⟩ ok
  let A:=loc M P whole s 0
  let E:=loc M P whole s 3
  let S:=M.diagram.center (P.vertex s)
  have ori : orient (norm S) (norm A) (norm E)=orient S A E/upperRadius^2:=by
    change cross (vsub (norm A) (norm S)) (vsub (norm E) (norm S))=_
    rw [scale_sub,scale_sub,scale_cross]; rfl
  change _-T.a*T.h=cross (norm A) (norm E)/2-orient (norm S) (norm A) (norm E)/2 at bind
  rw [scale_cross,ori] at bind
  rw [telescope M P whole s w le_rfl]
  have width3:=three_width M P whole s count plain
  rw [show loc M P whole s w=E from congrArg (loc M P whole s) width3]
  change _≤(cross A E-orient S A E)/(2*upperRadius^2)-0.45*_
  have eq : (cross A E-orient S A E)/(2*upperRadius^2)=cross A E/upperRadius^2/2-orient S A E/upperRadius^2/2:=by ring
  rw [eq]
  norm_num only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable.rate,Rat.cast_ofScientific] at pay
  linarith only [pay,bind]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTall
