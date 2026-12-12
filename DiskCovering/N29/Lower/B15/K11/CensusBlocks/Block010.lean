module

public import DiskCovering.N29.Lower.B15.K11.CensusSeed
meta import DiskCovering.N29.Lower.B15.K11.CensusSeed
import DiskCovering.N29.Lower.B15.K11.CensusNative
meta import DiskCovering.N29.Lower.B15.K11.CensusNative

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block010
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus (branchOK)
theorem checked : ∀ i : Fin 14, branchOK ⟨140+i.val,by omega⟩=true :=
  fun i => DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Native.blockOK_of_fast (by native_decide) i (by omega)
end DiskCovering.N29.Lower.B15.K11.CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block010
