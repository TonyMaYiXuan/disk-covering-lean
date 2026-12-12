module

public import DiskCovering.N27.Upper.CoverSound
public import DiskCovering.N27.Upper.MetricFacts
public import DiskCovering.N27.Root.Radius

@[expose] public section

namespace DiskCovering.N27.Upper
open Root (radius radiusAt radius_eq_exactRoot)
noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart

theorem coversAt {z : Root.Vector} (hz : Root.IsRoot z) :
    covers 27 (centersAt z) (radiusAt z) :=
  covers_of_facts hz (MetricFacts.of_root hz)

theorem feasibleAt {z : Root.Vector} (hz : Root.IsRoot z) : feasible 27 (radiusAt z) :=
  ⟨centersAt z,coversAt hz⟩

/-- Closed upper bound at the proved unique root and the public target radius. -/
theorem covers_exactRoot : covers 27 (centersAt Root.exactRoot) radius := by
  rw [radius_eq_exactRoot]
  exact coversAt Root.exactRoot_isRoot

/-- The exact target radius is feasible without a root-existence premise. -/
theorem feasible_radius : feasible 27 radius :=
  ⟨centersAt Root.exactRoot, covers_exactRoot⟩





end
end DiskCovering.N27.Upper
