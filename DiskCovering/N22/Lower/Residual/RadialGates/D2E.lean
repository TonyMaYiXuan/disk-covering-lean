module

public import DiskCovering.N22.Lower.Residual.Compact.RectangleData
meta import DiskCovering.N22.Lower.Residual.Compact.RectangleData

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.RadialGates.D2E

open Compact.RectangleGate Compact.RectangleData

def certificate : Certificate arcCount pairedCount where
  kind := .ordinary
  paired := true
  price := 12
  radialPrice := (3/20)
  mixing := 0
  intercept := (21905641/20000000)
  arcCut := arcCut
  radial := radial
  aux := aux
  dCut := pairedCut
  resourceCap := pairedResourceCap
  cell := pairedCell false
  tail := pairedTail false

def actualCheck : Bool := shapeCheck && check certificate

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actual_checked : actualCheck = true := by native_decide

theorem bound {a d : ℝ} (ha : a ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.physical U)
    (hd : (DiskCovering.N22.Lower.Residual.RadialFootprint.radialFloor : ℝ) ≤ d) (g : Geometry .ordinary a d) :
    g.value 0+(12 : ℝ)*a+
      ((3/20) : ℝ)*
        resource true d ≤ ((21905641/20000000) : ℝ) := by
  have hc : check certificate = true := (Bool.and_eq_true_iff.mp actual_checked).2
  simpa [certificate,factor] using check_sound certificate hc ha hd g

end DiskCovering.N22.Lower.Residual.RadialGates.D2E
