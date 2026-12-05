module

public import DiskCovering.N25.Lower.B16.Plane.Short.Model
public import DiskCovering.N25.Lower.B16.Plane.Radial.Data
meta import DiskCovering.N25.Lower.B16.Plane.Radial.Data

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Radial.Block011

theorem actual_check : ((fun s : List (Fin 112) => s.all (fun k => RadialPlane.check B16.LensEnvelope.U B16.LensEnvelope.A B16.LensEnvelope.B (entry k)))) ([88, 89, 90, 91, 92, 93, 94, 95]) = true := by
  native_decide

end DiskCovering.N25.B16.Plane.Radial.Block011
