module

public import DiskCovering.N18.Lower.Classification.WindowRodPathsCore
meta import DiskCovering.N18.Lower.Classification.WindowRodPathsCore

@[expose] public section

/-! The actual finite window gate and its physical consequences. -/

namespace DiskCovering.N18.Lower.Classification.Census
open Root (thresholdU)

open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.Census.PhysicalAngleBase

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem actual_window_rods_check : allWindowRodsCheck=true := by native_decide

theorem admissible_window_rods {m : NormalForm} (hm : Admissible m)
    {w : CyclicWindow} (hw : w∈modelWindows m) :
    windowRodCheck m.kernel.branch.B (modelFaces m)
      (auxiliaryRods m.kernel.branch.B (modelFaces m))
      (cofaceTable (modelFaces m)) w=true :=
  admissible_window_rods_of_check actual_window_rods_check hm hw

noncomputable section

theorem actual_window_span {m : NormalForm} (hm : Admissible m)
    (hB : 0<m.kernel.branch.B) {r : ℝ} (hr : 0≤r) (hrU : r≤(thresholdU : ℝ))
    (z : Nat → Point) (theta : Fin m.kernel.branch.B → ℝ)
    (ha : ∀ i, z i.val=boundaryPoint (theta i))
    (hz : RodsSatisfied m.kernel.branch.B (modelFaces m) z r)
    (hgap : ∀ i, 0≤successorGap hB theta i ∧ successorGap hB theta i≤9372/100000)
    {w : CyclicWindow} (hw : w∈modelWindows m) :
    liftTurn hB theta (w.first+(w.span : Int))-liftTurn hB theta (w.first-1)≤
      (w.cap : ℝ)/100000 :=
  actual_window_span_of_check actual_window_rods_check hm hB hr hrU z theta ha hz hgap hw

def angleRealizationOfPhysicalModel {m : NormalForm} (hm : Admissible m)
    (hB : 0<m.kernel.branch.B) {r : ℝ} (hr : 0≤r) (hrU : r≤(thresholdU : ℝ))
    (z : Nat → Point) (theta : Fin m.kernel.branch.B → ℝ)
    (ha : ∀ i, z i.val=boundaryPoint (theta i))
    (hz : RodsSatisfied m.kernel.branch.B (modelFaces m) z r)
    (hgap : ∀ i, 0≤successorGap hB theta i ∧ successorGap hB theta i≤9372/100000) :
    AngleRealization m :=
  angleRealizationOfPhysicalModel_of_check actual_window_rods_check hm hB hr hrU z theta ha hz hgap

@[simp] theorem angleRealizationOfPhysicalModel_x {m : NormalForm} (hm : Admissible m)
    (hB : 0<m.kernel.branch.B) {r : ℝ} (hr : 0≤r) (hrU : r≤(thresholdU : ℝ))
    (z : Nat → Point) (theta : Fin m.kernel.branch.B → ℝ)
    (ha : ∀ i, z i.val=boundaryPoint (theta i))
    (hz : RodsSatisfied m.kernel.branch.B (modelFaces m) z r) (hgap) (i) :
    (angleRealizationOfPhysicalModel hm hB hr hrU z theta ha hz hgap).x i=
      100000*theta i := rfl

end
end DiskCovering.N18.Lower.Classification.Census
