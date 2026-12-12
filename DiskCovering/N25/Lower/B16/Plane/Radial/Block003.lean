module

public import DiskCovering.N25.Lower.B16.Plane.Short.Model
public import DiskCovering.N25.Lower.B16.Plane.Radial.Data
meta import DiskCovering.N25.Lower.B16.Plane.Radial.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Radial.Block003

theorem actual_check : ((fun s : List (Fin 112) => s.all (fun k => DiskCovering.N25.Lower.Energy.RadialPlane.check DiskCovering.N25.Lower.B16.LensEnvelope.U DiskCovering.N25.Lower.B16.LensEnvelope.A DiskCovering.N25.Lower.B16.LensEnvelope.B (entry k)))) ([24, 25, 26, 27, 28, 29, 30, 31]) = true := by
  native_decide

end DiskCovering.N25.Lower.B16.Plane.Radial.Block003
