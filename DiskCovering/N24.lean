module

public import DiskCovering.N24.Configuration
public import DiskCovering.N24.Root.RadiusBounds
public import DiskCovering.N24.Completion

/-!
# Covering the unit disk with 24 disks

Public Lean status: Registered optimality.
Radius (20 decimal places): `0.24530165016852390995`.
Exact closed radius interval: `[0.24530165016852390995, 0.24530165016852390996]`.

Fifteen boundary disks enclose eight shell disks and one deep disk. The
configuration has reflection symmetry (`Cs`), with the slack disk at
index 2 centered at `(9/20, 0)`.
The radius is the square root of the squared-radius coordinate of the
isolated 42-variable root.
-/
