module

public import DiskCovering.N24.Lower.B14.GuardDispatchCover
public import DiskCovering.N24.Lower.B14.CentralTerminalCover
meta import DiskCovering.N24.Lower.B14.GuardDispatchCover
meta import DiskCovering.N24.Lower.B14.CentralTerminalCover

@[expose] public section

namespace DiskCovering.N24.Lower.B14.InnerTerminal
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress

def stressIndex (i : Fin 677) : Fin 1439 := ⟨744+i.val,by have := i.isLt; omega⟩
def row (i : Fin 677) := DiskCovering.N24.Lower.B14.StressTerminal.row (stressIndex i)
def faces (i : Fin 677) := DiskCovering.N24.Lower.B14.NamedPins.required (row i)

def accepted (i : Fin 677) :=
  DiskCovering.N24.Lower.B14.StressTerminal.valid (row i) (row i).word.length (faces i)

set_option maxRecDepth 8192 in
theorem checked_all : (List.finRange 677).all accepted=true := by native_decide

theorem checked (i : Fin 677) : accepted i=true :=
  List.all_eq_true.mp checked_all i (List.mem_finRange i)

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

/-- The complete bank of intermediate inner-triangle stresses uses original
disk centers and the one common cyclic placement for its boundary pins. -/
theorem excludes (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (hr : D.rho≤comparisonRadius) (P : Placement D C) (L : Labels D C P.O P.S)
    (i : Fin 677) (hs : (row i).word.length=C.rim.size) :
    ¬∀ f∈faces i,f∈source D C L := fun onSource =>
  DiskCovering.N24.Lower.B14.StressTerminal.sound D C (stressIndex i) hs hb hm ha hr P L (faces i) onSource (checked i)

end DiskCovering.N24.Lower.B14.InnerTerminal
