module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Block000

def row : Row := ⟨(9/500),(2689227/500000),(-1050511/1000000),⟨(14107048109/125000000000),(902851079/8000000000)⟩,⟨(993611310519/1000000000000),(496805655261/500000000000)⟩,⟨(116672804657/125000000000),(466691218631/500000000000)⟩⟩

theorem actual_check : (check) (row) = true := by
  decide +kernel

end DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Block000
