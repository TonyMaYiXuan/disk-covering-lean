module

public import DiskCovering.N9.Configuration
public import DiskCovering.N9.Root.RadiusBounds
public import DiskCovering.N9.Completion

/-!
# Covering the unit disk with 9 disks

Public Lean status: Registered optimality.
Radius (20 decimal places): `0.41421356237309504880`.
Exact closed radius interval: `[0.41421356237309504880, 0.41421356237309504881]`.
Analytic radius: `sqrt(2) - 1`.

The construction places one center at the origin and 8 centers on a regular
ring, with the ring rotated by half a sector from the positive horizontal axis.
-/
