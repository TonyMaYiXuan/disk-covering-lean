module

public import DiskCovering.N30.Lower.B18.K10.Bare.Restricted.TableBank.Block000
public import DiskCovering.N30.Lower.B18.K10.Bare.Restricted.TableBank.Block001
public import DiskCovering.N30.Lower.B18.K10.Bare.MiddleMount
public import DiskCovering.N30.Lower.B18.K10.Bare.Walk

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Restricted.B18Actual.TenBareRestrictedPay
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

theorem physical (r q : ℚ) (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (m : 0≤t.m) (p : 0≤t.angle) (r0:0≤r) (cap:r≤2.15)
    (middle : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle.book r q=true) {tokens : List Nat} (accepted : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRestricted.accept r q t tokens=true)
    (actual : length (norm (M.diagram.center (P.vertex s)))≤(r:ℝ))
    (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3) (plain : ∀j,jump M P whole s j=1) :
    (t.m:ℝ)*(∑k∈Finset.range 3,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) k))-t.b≤
    (∑j∈Finset.range w,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
    (t.angle:ℝ)*totalAngle M P whole s w:=by
  obtain ⟨T,bind,rad⟩:=Fans.Three.B18Actual.ThreeFanLocated.located_radius (from_ring M P whole s few count plain)
  have high:=rad.symm.trans_le actual
  have footprint:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddleMount.physical M P whole s middle r0 cap actual few count plain
  obtain ⟨tree,ok⟩ : ∃t₁,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRestricted.check r q t t₁ Fans.Three.B18Actual.ThreeFanCell.origin=true:=by
    unfold DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRestricted.accept at accepted
    cases h:Fans.Three.B18Actual.ThreeFanDecision.whole tokens with
    | none=>simp [h] at accepted
    | some tree=>exact ⟨tree,by simpa [h] using accepted⟩
  have pay:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRestricted.sound T high footprint m p tree Fans.Three.B18Actual.ThreeFanCell.origin
    ⟨by simpa [Fans.Three.B18Actual.ThreeFanCell.origin] using T.radial.1,T.radial.2,by simpa [Fans.Three.B18Actual.ThreeFanCell.origin] using T.gap.1.le,
     by simpa [Fans.Three.B18Actual.ThreeFanCell.origin] using T.gap.2⟩ ok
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

/-- The two radial ranges share the real middle face and its two actual owner labels. -/
theorem earnings (zero : ears D=0) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3) :
    (length (norm (M.diagram.center (P.vertex s)))≤2.05 → 0.405≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s) ∧
    (length (norm (M.diagram.center (P.vertex s)))≤2.15 → 0.285≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s):=by
  have few : ears D≤1:=by omega
  have plain:=fun j=>(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s j).1
  constructor
  · intro h
    have a:=physical M P whole s 2.05 0.668 ⟨7.2,3.84,0.45⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle.paid.1 TableBank.B18Actual.TenBareRestrictedTable0.certificate h few count plain
    have earned:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareWalk.triple_at M P whole 3.84 zero s count (by norm_num at a ⊢;exact a)
    linarith only [earned]
  · intro h
    have a:=physical M P whole s 2.15 0.715 ⟨7.2,3.96,0.45⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle.paid.2 TableBank.B18Actual.TenBareRestrictedTable1.certificate h few count plain
    have earned:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareWalk.triple_at M P whole 3.96 zero s count (by norm_num at a ⊢;exact a)
    linarith only [earned]

end
end DiskCovering.N30.Lower.B18.K10.Bare.Restricted.B18Actual.TenBareRestrictedPay
