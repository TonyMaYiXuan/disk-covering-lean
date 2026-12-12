module

public import DiskCovering.N29.Lower.B18.FanRun
public import DiskCovering.N29.Lower.B18.FanExit
meta import DiskCovering.N29.Lower.B18.FanRun
meta import DiskCovering.N29.Lower.B18.FanExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open Geometry.Rod.TwoLayerBoundaryCount

/-- Heavy local feedback target: one native decision on the full box. -/
theorem checked_full_radial : allRadial=true := by native_decide

theorem full_fan_impossible {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=10) {x : Fin n}
    (hx : x∈Q \ shell Q (positiveOwners d) D.labels.1) (degree : (neighbors D.labels.1 x).card=10) : False :=
  exclude_degree_ten_of_joint D A L W hu hn hb hs hx degree (allRadial_sound checked_full_radial)

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
