module

public import DiskCovering.N26.Upper.Main
public import DiskCovering.N26.Root.FrozenGeometry

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (configuration)

theorem configuration_covers : covers 26 configuration radius :=
  Upper.covers_of_isolation Root.Tape.root_unique

theorem radius_feasible : feasible 26 radius := ⟨configuration,configuration_covers⟩

end DiskCovering.N26.Upper
