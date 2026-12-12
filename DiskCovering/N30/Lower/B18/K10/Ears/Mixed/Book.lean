module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Word
meta import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Domain
meta import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Word

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBook
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

theorem verified : DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.check 34 DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.initial=true:=by native_decide

noncomputable section
theorem physical {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram)
    (hb : M.diagram.B=18) (one : ears M.diagram=1) :
    (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedWord.lower (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P hk whole):ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=
  DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedWord.physical M P hk whole hb one 34 verified

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBook
