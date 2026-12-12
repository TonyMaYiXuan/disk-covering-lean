module

public import DiskCovering.Geometry.SixDisk.RodModel
public import DiskCovering.N6.Lower.Classification.Star.StarCycle
public import DiskCovering.N6.Lower.Classification.Star.StarCycleIdentity

@[expose] public section

/-! Six-arc coordinates transported from the same actual boundary cycle. -/

namespace DiskCovering.N6.Lower.Classification.Star.StarCycle
open Geometry.Basic (dot)

open Geometry.UnitDiskVoronoi
open Geometry.SixDisk
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open scoped BigOperators
noncomputable section

def midpoint {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) : Point := arcMidpoint C (index C hcount i)

theorem midpoint_eq_cut {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) :
    midpoint C hcount i =
      boundaryPoint ((cut C hcount i.castSucc + cut C hcount i.succ)/2) := by
  have hs : (index C hcount i).succ =
      Fin.cast (by omega : 7 = C.count+1) i.succ := by
    apply Fin.ext
    simp [index]
  have hc : (index C hcount i).castSucc =
      Fin.cast (by omega : 7 = C.count+1) i.castSucc := by
    apply Fin.ext
    simp [index]
  simp only [midpoint, arcMidpoint, cut, ← hs, ← hc]

theorem six_arc_sum {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) :
    arc C hcount 0+arc C hcount 1+arc C hcount 2+
      arc C hcount 3+arc C hcount 4+arc C hcount 5 = Real.pi := by
  have h := Equiv.sum_comp (finCongr hcount.symm) C.halfArc
  have hsum : (∑ i : Fin 6, arc C hcount i) = Real.pi := by
    simpa only [arc, index, finCongr_apply] using h.trans C.halfArc_sum
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

theorem even_midpoint_balance {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (q : Point) :
    Real.sin (arc C hcount 2+2*arc C hcount 3+arc C hcount 4)*
        dot q (midpoint C hcount 0) +
      Real.sin (arc C hcount 4+2*arc C hcount 5+arc C hcount 0)*
        dot q (midpoint C hcount 2) +
      Real.sin (arc C hcount 0+2*arc C hcount 1+arc C hcount 2)*
        dot q (midpoint C hcount 4) = 0 := by
  have h := alternating_midpoint_balance q (cut C hcount 0) (cut C hcount 1)
    (cut C hcount 2) (cut C hcount 3) (cut C hcount 4) (cut C hcount 5)
    (cut C hcount 6) (cut_period C hcount)
  simpa [arc_eq_cut, midpoint_eq_cut] using h

theorem odd_midpoint_balance {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (q : Point) :
    Real.sin (arc C hcount 3+2*arc C hcount 4+arc C hcount 5)*
        dot q (midpoint C hcount 1) +
      Real.sin (arc C hcount 5+2*arc C hcount 0+arc C hcount 1)*
        dot q (midpoint C hcount 3) +
      Real.sin (arc C hcount 1+2*arc C hcount 2+arc C hcount 3)*
        dot q (midpoint C hcount 5) = 0 := by
  have h := alternating_midpoint_balance q (cut C hcount 1) (cut C hcount 2)
    (cut C hcount 3) (cut C hcount 4) (cut C hcount 5) (cut C hcount 6)
    (cut C hcount 1+1) rfl
  simpa [arc_eq_cut, midpoint_eq_cut, cut_period C hcount] using h

end
end DiskCovering.N6.Lower.Classification.Star.StarCycle
