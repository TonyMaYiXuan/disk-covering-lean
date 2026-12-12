module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.BoundGeometry
public import DiskCovering.N30.Lower.B18.K10.Ears.RealEdges
public import DiskCovering.N30.Lower.B18.Fans.Three.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellOriginal
open Root (radius upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring B17.OneDeep.Eleven
open DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellProjection Fans.Three.B18Actual.ThreeFanOriginal DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)
abbrev shellLength := DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBoundGeometry.shellLength D

private theorem limits (j : Band) : 0≤Bare.Circles.B18Actual.TenBareCircleBounds.unit (highRad j) ∧ Bare.Circles.B18Actual.TenBareCircleBounds.unit (highRad j)≤2.126:=by
  have h:j.val≤70:=by omega
  dsimp only [highRad,Bare.Circles.B18Actual.TenBareCircleBounds.unit]
  push_cast
  constructor
  · positivity
  · have h':(j.val:ℚ)≤70:=by exact_mod_cast h
    linarith only [h']

theorem apex (j : Band) (s : Fin D.m) (f : D.Face) (members : f.val∩Q D={s})
    (rad : shellLength D s≤(Bare.Circles.B18Actual.TenBareCircleBounds.unit (highRad j):ℝ))
    (front : ∀z∈f.val,z≠s → ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)*upperRadius≤length (D.center z)) :
    Ears.B18Actual.TenEarRealEdges.bill D f≤Ears.B18Actual.TenEarChord.fee (9/20) (Real.arcsin (normalizedChord D upperRadius (Q D) f)):=by
  exact DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBoundGeometry.apex D _ (limits j).1 (limits j).2 s f members rad front

theorem from_face (cut : Bool) (j : Band) (i k : Fin D.B) (s : Fin D.m) (f : D.Face)
    (hf:f∈layer D (Q D) 1) (sm : s∈f.val∩Q D) (af : O D i∈f.val) (bf : O D k∈f.val)
    (ab : O D i≠O D k) (rad : shellLength D s≤(Bare.Circles.B18Actual.TenBareCircleBounds.unit (highRad j):ℝ))
    (ordinary : cut=false → k=N D i ∧ f=Classification.BoundaryFacePrices.face D i) :
    Actual cut j (turn D i k) (K9.Shell.Ears.NinePath.Retained.wedge D i k) (square D i k)
      (outerRadius D i) (outerRadius D k) (Ears.B18Actual.TenEarRealEdges.bill D f):=by
  have m:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBoundGeometry.from_face D cut _ (limits j).1 (limits j).2 i k s f hf sm af bf ab rad ordinary
  refine ⟨m.left,m.right,m.gap,m.chord,m.apex,?_⟩
  intro zero
  obtain ⟨rfl,rfl⟩:=ordinary zero
  have gain:=Ears.B18Actual.TenEarRealEdges.priced D i
  have bare:=Ears.B18Actual.TenEarOrdinary.ordinary D i
  have turnEq:edgeTurn D i=turn D i (N D i):=ite_eq_left (Classification.OwnerEdgeGeometry.owner_gap_positive D i).le
  change 7.85*turn D i (N D i)-1.65146≤edgeCross D i/(2*upperRadius^2)-Ears.B18Actual.TenEarRealEdges.bill D (Classification.BoundaryFacePrices.face D i)
  dsimp only [Ears.B18Actual.TenEarOriginal.flux,Ears.B18Actual.TenEarRealEdges.earned,Ears.B18Actual.TenEarRealEdges.amount] at gain
  rw [ite_eq_left hf] at gain
  rw [←turnEq];linarith only [gain,bare]

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellOriginal
