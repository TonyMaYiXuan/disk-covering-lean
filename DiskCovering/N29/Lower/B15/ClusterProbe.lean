module

public import DiskCovering.N29.Lower.Classification.AnnularClusterGeometry
public import DiskCovering.N29.Lower.Classification.AnnularPriceRun
public import DiskCovering.N29.Lower.B15.ClusterChecks
meta import DiskCovering.N29.Lower.Classification.AnnularClusterGeometry
meta import DiskCovering.N29.Lower.Classification.AnnularPriceRun
meta import DiskCovering.N29.Lower.B15.ClusterChecks

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice
open DiskCovering.N29.Lower.Classification.AnnularPrice (Price clusterIntercept clusterRate clusterSlope leaf)
def paired15 : Price := ⟨clusterRate,clusterSlope,clusterIntercept⟩
theorem cluster_rim_cell : leaf paired15 ⟨399/100,401/100⟩ ⟨399/100,401/100⟩ ⟨195/1000,205/1000⟩=true := by native_decide
end DiskCovering.N29.Lower.B15.Classification.AnnularPrice
