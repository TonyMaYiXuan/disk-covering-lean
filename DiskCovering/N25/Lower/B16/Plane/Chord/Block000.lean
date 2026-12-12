module

public import DiskCovering.N25.Lower.B16.Plane.Chord.Model
public import DiskCovering.N25.Lower.B16.Plane.Chord.Data
meta import DiskCovering.N25.Lower.B16.Plane.Chord.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Chord.Block000

theorem actual_check : ((fun _ : Unit => decide (∀ k, (entry k).check=true))) (()) = true := by
  native_decide

end DiskCovering.N25.Lower.B16.Plane.Chord.Block000
