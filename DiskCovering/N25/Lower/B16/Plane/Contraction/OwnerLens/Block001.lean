module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Block001

def row : Row := ⟨(3/125),(7740109/1000000),(-220073/200000),⟨(150225589119/1000000000000),(75112794561/500000000000)⟩,⟨(30895367023/31250000000),(988651744739/1000000000000)⟩,⟨(878513580511/1000000000000),(878513580519/1000000000000)⟩⟩

theorem actual_check : (check) (row) = true := by
  decide +kernel

end DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Block001
