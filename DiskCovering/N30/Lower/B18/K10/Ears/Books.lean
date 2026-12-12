module

public import DiskCovering.N30.Lower.B18.K10.Ears.CutBook
public import DiskCovering.N30.Lower.B18.K10.Ears.WordGain
meta import DiskCovering.N30.Lower.B18.K10.Ears.Directed
meta import DiskCovering.N30.Lower.B18.K10.Ears.CutBook
meta import DiskCovering.N30.Lower.B18.K10.Ears.WordGain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual
open Root (upperRadius)

theorem TenEarBooks.plain : TenEarOriginal.Book false:=by native_decide

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars B16.StarFaceGeometry
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include P whole in
theorem TenEarOuter.physical (hb : M.diagram.B=18) (one : ears D=1) :
    (7.85+0.45)*(2*Real.pi)-16*1.65146-2.3345≤
      (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.45*sector D (Finset.univ\Q D) f):=
  TenEarOuter.physical_of_books M P whole hb one TenEarBooks.plain TenEarBooks.marked

theorem TenEarWordGain.original (hk : P.size=10) (hb : M.diagram.B=18) (one : ears D=1) :
    (TenEarWordGain.lower (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P hk whole):ℝ)≤TenEarCenter.inside M (9/20):=
  TenEarWordGain.physical M P hk whole hb one TenEarBooks.plain TenEarBooks.marked

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual
