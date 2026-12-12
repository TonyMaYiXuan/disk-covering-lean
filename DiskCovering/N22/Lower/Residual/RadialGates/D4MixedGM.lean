module

public import DiskCovering.N22.Lower.Residual.Compact.RectangleData
meta import DiskCovering.N22.Lower.Residual.Compact.RectangleData

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.RadialGates.D4MixedGM

open Compact.RectangleGate Compact.RectangleData

def certificate : Certificate arcCount smallCount where
  kind := .markedMixed
  paired := false
  price := 2
  radialPrice := (1/5)
  mixing := 0
  intercept := (16079983/50000000)
  arcCut := arcCut
  radial := radial
  aux := aux
  dCut := smallCut
  resourceCap := smallResourceCap
  cell := smallCell false
  tail := smallTail false

def actualCheck : Bool := shapeCheck && check certificate

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actual_checked : actualCheck = true := by native_decide

theorem bound {a d : ℝ} (ha : a ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.physical U)
    (hd : (DiskCovering.N22.Lower.Residual.RadialFootprint.radialFloor : ℝ) ≤ d) (g : Geometry .markedMixed a d) :
    g.value 0+(2 : ℝ)*a+
      ((3/10) : ℝ)*
        resource false d ≤ ((16079983/50000000) : ℝ) := by
  have hc : check certificate = true := (Bool.and_eq_true_iff.mp actual_checked).2
  have h := check_sound certificate hc ha hd g
  norm_num [certificate,factor] at h ⊢
  exact h

end DiskCovering.N22.Lower.Residual.RadialGates.D4MixedGM
