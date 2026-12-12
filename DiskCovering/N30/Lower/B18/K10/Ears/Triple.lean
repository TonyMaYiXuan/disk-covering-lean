module

public import DiskCovering.N30.Lower.B18.K10.Ears.Ordinary
public import DiskCovering.N30.Lower.B18.K10.Ears.Potentials
public import DiskCovering.N30.Lower.B18.Fans.Three.Decision
public import DiskCovering.N30.Lower.B18.Fans.Four.Gain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTriple
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal
open scoped BigOperators Classical
open Fans.Three.B18Actual.ThreeFanDecision Fans.Three.B18Actual.ThreeFanCell
def tariff : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.85,4.698,0.45⟩
def decoded (tokens : List Nat) : Option Choice:=do
  let (t,n)←parse tokens.toArray 31 0
  if n=tokens.length then return t else none
def verified (tokens : List Nat) := (decoded tokens).any (fun t=>accepted tariff t origin)

noncomputable section
theorem bound {g d θ : ℝ} (T : Fans.Three.B18Actual.ThreeFanLocated.Geometry g d θ) {tokens : List Nat} (checked : verified tokens=true) :
    (tariff.m:ℝ)*d-tariff.b≤g^2*Real.sin d/2-(T.a*T.h+(tariff.angle:ℝ)*θ):=by
  unfold verified at checked
  cases h:decoded tokens with
  | none=>simp [h] at checked
  | some tree=>
    have ok : accepted tariff tree origin=true:=by simpa [h] using checked
    exact Fans.Three.B18Actual.ThreeFanDecision.sound T tariff (by norm_num [tariff]) (by norm_num [tariff]) tree origin
      ⟨by simpa [origin] using T.radial.1,T.radial.2,by simpa [origin] using T.gap.1.le,by simpa [origin] using T.gap.2⟩ ok

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

/-- Signed three-face charge in the actual shell walk. The two end witnesses
used by the scalar certificate are circumcentres of these same source faces. -/
theorem physical {tokens : List Nat} (checked : verified tokens=true) (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (plain : ∀j,jump M P whole s j=1) :
    (tariff.m:ℝ)*(∑k∈Finset.range 3,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) k))-tariff.b≤
    (∑j∈Finset.range w,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
    (tariff.angle:ℝ)*totalAngle M P whole s w:=by
  obtain ⟨T,bind⟩:=Fans.Three.B18Actual.ThreeFanLocated.located (from_ring M P whole s few count plain)
  have pay:=bound T checked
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
  change _≤(cross A E-orient S A E)/(2*upperRadius^2)-(tariff.angle:ℝ)*_
  have joint : (cross A E-orient S A E)/(2*upperRadius^2)=
      cross A E/upperRadius^2/2-orient S A E/upperRadius^2/2:=by ring
  rw [joint]
  linarith only [pay,bind]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTriple
