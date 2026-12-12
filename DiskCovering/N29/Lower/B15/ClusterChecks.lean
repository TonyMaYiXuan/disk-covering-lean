module

public import DiskCovering.N29.Lower.Classification.AnnularClusterRun
public import DiskCovering.N29.Lower.Classification.AnnularPriceData
public import DiskCovering.N29.Lower.Classification.AnnularSinglePrice
meta import DiskCovering.N29.Lower.Classification.AnnularClusterRun
meta import DiskCovering.N29.Lower.Classification.AnnularPriceData
meta import DiskCovering.N29.Lower.Classification.AnnularSinglePrice

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice
open DiskCovering.N29.Lower.Classification.AnnularPrice (clusterRate clusterSingle clusterUnit singleRun)

theorem cluster_single : singleRun clusterRate clusterSingle ⟨0,22/7⟩ 22=true := by native_decide
theorem cluster_1 : DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster.run false clusterRate clusterUnit ⟨0,11/7⟩ 24=true := by native_decide
theorem cluster_2 : DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster.run true clusterRate clusterUnit ⟨0,11/7⟩ 24=true := by native_decide
end DiskCovering.N29.Lower.B15.Classification.AnnularPrice
