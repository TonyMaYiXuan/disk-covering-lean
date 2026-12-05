module

public import DiskCovering.N25.Lower.B16.Plane.Short.Model
public import DiskCovering.N25.Lower.B16.Plane.Radial.Data
meta import DiskCovering.N25.Lower.B16.Plane.Radial.Data

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Radial.Block009

theorem actual_check : ((fun s : List (Fin 112) => s.all (fun k => RadialPlane.check B16.LensEnvelope.U B16.LensEnvelope.A B16.LensEnvelope.B (entry k)))) ([72, 73, 74, 75, 76, 77, 78, 79]) = true := by
  native_decide

end DiskCovering.N25.B16.Plane.Radial.Block009
