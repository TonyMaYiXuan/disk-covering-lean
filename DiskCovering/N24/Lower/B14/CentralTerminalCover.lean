module

public import DiskCovering.N24.Lower.B14.CentralTerminalData

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralTerminalCover
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.CentralTerminal

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

/-- No physical site map can realize any of the 182 reached final face tables. -/
theorem excludes_at_index (i : Fin 182) (P : Placement D C) (L : Labels D C P.O P.S)
    (hs : (atIndex i).word.length = C.rim.size)
    (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (hu : D.rho≤comparisonRadius) :
    ¬∀ x∈(atIndex i).faces, x∈source D C L :=
  (atIndex i).excludes (checked i) D C P L hs hb hm ha hu

def Absent (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) : Prop :=
  ∀ (i : Fin 182) (P : Placement D C) (L : Labels D C P.O P.S),
    (atIndex i).word.length = C.rim.size →
    ¬∀ x∈(atIndex i).faces, x∈source D C L

theorem absent (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (hu : D.rho≤comparisonRadius) : Absent D C := by
  intro i P L hs
  exact excludes_at_index i P L hs hb hm ha hu

end DiskCovering.N24.Lower.B14.CentralTerminalCover
