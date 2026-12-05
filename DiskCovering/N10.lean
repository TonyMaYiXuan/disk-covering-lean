module

public import DiskCovering.N10.Configuration
public import DiskCovering.N10.Root.RadiusBounds
public import DiskCovering.N10.Completion

/-!
# Covering the unit disk with 10 disks

Public Lean status: Registered optimality.
Radius (20 decimal places): `0.39493084363469845757`.
Exact closed radius interval: `[0.39493084363469845756, 0.39493084363469845757]`.
Analytic radius: `1/(1 + 2 cos(2 pi/9))`.

The construction places one center at the origin and 9 centers on a regular
ring, with the ring rotated by half a sector from the positive horizontal axis.
-/
