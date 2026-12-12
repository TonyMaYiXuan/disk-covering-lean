module

public import DiskCovering.N30.Lower.B18.K10.Bare.TripleTable
public import DiskCovering.N30.Lower.B18.K10.Bare.Walk

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareThree
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortSeparator
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan Classification.ShortCaps
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "V" => M.diagram

theorem received (zero : ears V=0) (s : Fin P.size) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3) :
    0.198≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s:=by
  have t:=Fans.Three.B18Actual.ThreeFanGain.originalAt M P whole s (⟨7.2,4.047,0.45⟩:Classification.B17Profile.Switch.SeventeenProfile.Tariff) (by norm_num) (by norm_num)
    DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareTripleTable.certificate (by omega : ears V≤1) count (fun j=>(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s j).1)
  apply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareWalk.triple M P whole zero s count
  norm_num at t ⊢
  exact t

theorem lower (hb : M.diagram.B=18) (zero : ears V=0) :
    (7.2+0.45)*(2*Real.pi)-18*1.415+0.198*((DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareWalk.triples M P whole).card:ℝ)≤
      (∑f∈layer V (Q V) 3,B16.StarFaceGeometry.area f upperRadius)+
      ∑f∈layer V (Q V) 2,(B16.StarFaceGeometry.area f upperRadius-0.45*sector V (Finset.univ\Q V) f):=
  DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareWalk.lower M P whole hb zero (received M P whole zero)

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareThree
