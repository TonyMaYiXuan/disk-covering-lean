module

public import DiskCovering.N29.Lower.Classification.AnnularClusterRun
public import DiskCovering.N29.Lower.B16.Leaf.TariffData
meta import DiskCovering.N29.Lower.Classification.AnnularClusterRun
meta import DiskCovering.N29.Lower.B16.Leaf.TariffData

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster
open DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Exact.Interval
theorem checks : ∀ g b,run b (rate g) (unit g) ⟨0,11/7⟩ 14=true := by native_decide
theorem price (g : Bool) (two:Bool) {x:ℝ} (pos : 0≤x) (cap : x≤Real.pi/2) :
    term two x (rate g)≤13/10+(if two then 2 else 1)*(unit g:ℝ) := by
  exact run_sound 14 ⟨by simpa using pos,by push_cast;linarith only [cap,Real.pi_lt_d6]⟩ pos cap (checks g two)
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster
