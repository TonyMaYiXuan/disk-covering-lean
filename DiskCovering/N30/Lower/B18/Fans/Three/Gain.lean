module

public import DiskCovering.N30.Lower.B18.Fans.Three.Certified
public import DiskCovering.N30.Lower.B18.Fans.Four.Gain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanGain
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan Four.B18Actual.FourFanWalk DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanOriginal
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

/-- Signed three-face charge in the actual shell walk. The two end witnesses
used by the scalar certificate are circumcentres of these same source faces. -/
theorem originalAt (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (m0 : 0≤t.m) (p0 : 0≤t.angle)
    {tokens : List Nat} (checked : DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision.verifiedAt t tokens=true) (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) :
    (t.m:ℝ)*(∑k∈Finset.range 3,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) k))-t.b≤
    (∑j∈Finset.range w,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
    (t.angle:ℝ)*totalAngle M P whole s w:=by
  obtain ⟨T,bind⟩:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanLocated.located (from_ring M P whole s few count plain)
  have pay:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision.originalAt T t m0 p0 checked
  let A:=loc M P whole s 0
  let E:=loc M P whole s 3
  let S:=M.diagram.center (P.vertex s)
  have originalArea : orient (norm S) (norm A) (norm E)=orient S A E/upperRadius^2:=by
    change cross (vsub (norm A) (norm S)) (vsub (norm E) (norm S))=_
    rw [scale_sub,scale_sub,scale_cross]
    rfl
  change _-T.a*T.h=cross (norm A) (norm E)/2-orient (norm S) (norm A) (norm E)/2 at bind
  rw [scale_cross,originalArea] at bind
  rw [telescope M P whole s w le_rfl]
  have width3:=three_width M P whole s count plain
  rw [show loc M P whole s w=E from congrArg (loc M P whole s) width3]
  change _≤(cross A E-orient S A E)/(2*upperRadius^2)-(t.angle:ℝ)*_
  have joint : (cross A E-orient S A E)/(2*upperRadius^2)=
      cross A E/upperRadius^2/2-orient S A E/upperRadius^2/2:=by ring
  rw [joint]
  linarith only [pay,bind]

theorem original (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) :
    7.59*(∑k∈Finset.range 3,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) k))-4.553≤
    (∑j∈Finset.range w,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
    totalAngle M P whole s w/2:=by
  have h:=originalAt M P whole s DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision.ordinaryRate (by norm_num [DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision.ordinaryRate]) (by norm_num [DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision.ordinaryRate]) DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanCertified.certificate few count plain
  norm_num [DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanDecision.ordinaryRate] at h ⊢
  linarith only [h]

theorem strong (hb : M.diagram.B=18) (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) : 0.2374≤Four.B18Actual.FourFanGain.received M P whole s few:=by
  rw [Four.B18Actual.FourFanGain.received,Four.B18Actual.FourFanGain.accum M P whole s hb few _ le_rfl]
  change _≤_ - _/2 +Four.B18Actual.FourFanGain.walkValue M P s (Planar.B18Actual.RunGeometry.steps M P whole s)
  rw [count,Four.B18Actual.FourFanGain.walkValue]
  have geom:=original M P whole s few count plain
  norm_num only [Nat.cast_ofNat]
  linarith only [geom]

theorem three (hb : M.diagram.B=18) (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) : 0.2254≤Four.B18Actual.FourFanGain.received M P whole s few:=
  (by norm_num : (0.2254:ℝ)≤0.2374).trans (strong M P whole s hb few count plain)

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanGain
