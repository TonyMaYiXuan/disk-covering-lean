module

public import DiskCovering.N5.Configuration
public import DiskCovering.N5.Root.RadiusBounds
public import DiskCovering.N5.Completion

/-!
# Covering the unit disk with 5 disks

Public Lean status: Registered optimality.
Radius (20 decimal places): `0.60938286408070965468`.
Exact closed radius interval: `[0.60938286408070965467, 0.60938286408070965468]`.

The Neville–Bezdek radius is the unique root of the degree-eight radius
polynomial in `[0.609, 0.610]`. The centers have horizontal reflection
symmetry (`Cs`), with the first boundary join at `(1, 0)`.

The global lower bound compares weighted squared distances on a Voronoi face
of an actual cover and uses an energy inequality on all five boundary gaps.
-/
