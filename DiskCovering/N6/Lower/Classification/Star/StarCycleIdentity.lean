module

public import DiskCovering.N6.Lower.Classification.Star.StarProjection
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-! Sine-weighted cancellation for three alternating arcs of one cyclic
unit-circle partition.  The seven turns include the common unwrapped seam. -/

namespace DiskCovering.N6.Lower.Classification.Star.StarCycle
open Geometry.Basic (dot)

open Geometry.UnitDiskVoronoi

noncomputable section

theorem alternating_midpoint_balance (q : Point)
    (t0 t1 t2 t3 t4 t5 t6 : ℝ) (hperiod : t6 = t0+1) :
    let a0 := Real.pi*(t1-t0)
    let b0 := Real.pi*(t2-t1)
    let a1 := Real.pi*(t3-t2)
    let b1 := Real.pi*(t4-t3)
    let a2 := Real.pi*(t5-t4)
    let b2 := Real.pi*(t6-t5)
    Real.sin (a1+2*b1+a2) * dot q (boundaryPoint ((t0+t1)/2)) +
    Real.sin (a2+2*b2+a0) * dot q (boundaryPoint ((t2+t3)/2)) +
    Real.sin (a0+2*b0+a1) * dot q (boundaryPoint ((t4+t5)/2)) = 0 := by
  dsimp only
  have h0 : Real.pi*(t3-t2)+2*(Real.pi*(t4-t3))+Real.pi*(t5-t4) =
      2*Real.pi*((t4+t5)/2)-2*Real.pi*((t2+t3)/2) := by ring
  have h1 : Real.pi*(t5-t4)+2*(Real.pi*(t6-t5))+Real.pi*(t1-t0) =
      (2*Real.pi*((t0+t1)/2)-2*Real.pi*((t4+t5)/2))+2*Real.pi := by
    rw [hperiod]
    ring
  have h2 : Real.pi*(t1-t0)+2*(Real.pi*(t2-t1))+Real.pi*(t3-t2) =
      2*Real.pi*((t2+t3)/2)-2*Real.pi*((t0+t1)/2) := by ring
  rw [h0,h1,h2,Real.sin_add_two_pi]
  simpa only [boundaryPoint] using
    DiskCovering.N6.Lower.Classification.Star.StarProjection.weighted_direction_identity q
      (2*Real.pi*((t0+t1)/2)) (2*Real.pi*((t2+t3)/2))
      (2*Real.pi*((t4+t5)/2))

end
end DiskCovering.N6.Lower.Classification.Star.StarCycle
