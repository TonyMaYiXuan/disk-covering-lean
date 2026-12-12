module

public import DiskCovering.N6.Lower.Classification.Star.StarCycleData
public import DiskCovering.N6.Lower.Classification.Star.StarObstruction

@[expose] public section

/-! Eliminate an actual alternating central three-owner face of a real
six-disk normalized cover.  Both parities refer to the same cycle. -/

namespace DiskCovering.N6.Lower.Classification.Star.StarActual
open Root (radius)
open Geometry.Basic (dot)

open Geometry.SixDisk

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.N6.Lower.Classification.Star.StarCycle DiskCovering.N6.Lower.Classification.Star.StarProfile
noncomputable section

theorem arc_mem {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) : arc C hcount i ∈ Set.Icc 0 alphaMax := by
  constructor
  · exact (C.halfArc_pos (index C hcount i)).le
  · exact actual_arc_le_asin h C (index C hcount i)

theorem actual_projection {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : C.count = 6) (f : VoronoiFace centers) (i : Fin 6)
    (hi : C.owner (index C hcount i) ∈ f.val) :
    barrier (arc C hcount i) - radius ≤ dot f.witness (midpoint C hcount i) := by
  simpa [barrier, arc, DiskCovering.N6.Lower.Classification.Star.StarCycle.midpoint] using
    face_arc_projection h C f (index C hcount i) hi

theorem no_even_face {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : C.count = 6) (f : VoronoiFace centers)
    (h0 : C.owner (index C hcount 0) ∈ f.val)
    (h2 : C.owner (index C hcount 2) ∈ f.val)
    (h4 : C.owner (index C hcount 4) ∈ f.val) : False := by
  apply DiskCovering.N6.Lower.Classification.Star.StarObstruction.no_alternating_common_point f.witness
    (midpoint C hcount 0) (midpoint C hcount 2) (midpoint C hcount 4)
    (arc C hcount 0) (arc C hcount 2) (arc C hcount 4)
    (arc C hcount 1) (arc C hcount 3) (arc C hcount 5)
    (arc_mem h C hcount 0) (arc_mem h C hcount 2) (arc_mem h C hcount 4)
    (arc_mem h C hcount 1) (arc_mem h C hcount 3) (arc_mem h C hcount 5)
    (by linarith [six_arc_sum C hcount])
    (actual_projection h C hcount f 0 h0)
    (actual_projection h C hcount f 2 h2)
    (actual_projection h C hcount f 4 h4)
  exact even_midpoint_balance C hcount f.witness

theorem no_odd_face {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : C.count = 6) (f : VoronoiFace centers)
    (h1 : C.owner (index C hcount 1) ∈ f.val)
    (h3 : C.owner (index C hcount 3) ∈ f.val)
    (h5 : C.owner (index C hcount 5) ∈ f.val) : False := by
  apply DiskCovering.N6.Lower.Classification.Star.StarObstruction.no_alternating_common_point f.witness
    (midpoint C hcount 1) (midpoint C hcount 3) (midpoint C hcount 5)
    (arc C hcount 1) (arc C hcount 3) (arc C hcount 5)
    (arc C hcount 2) (arc C hcount 4) (arc C hcount 0)
    (arc_mem h C hcount 1) (arc_mem h C hcount 3) (arc_mem h C hcount 5)
    (arc_mem h C hcount 2) (arc_mem h C hcount 4) (arc_mem h C hcount 0)
    (by linarith [six_arc_sum C hcount])
    (actual_projection h C hcount f 1 h1)
    (actual_projection h C hcount f 3 h3)
    (actual_projection h C hcount f 5 h5)
  exact odd_midpoint_balance C hcount f.witness

end
end DiskCovering.N6.Lower.Classification.Star.StarActual
