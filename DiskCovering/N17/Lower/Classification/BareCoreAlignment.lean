module

public import DiskCovering.N17.Lower.Classification.BareRoles
meta import DiskCovering.N17.Lower.Classification.BareRoles
public import DiskCovering.N17.Lower.Classification.Kernel6Certificate
meta import DiskCovering.N17.Lower.Classification.Kernel6Certificate

@[expose] public section

/-! Exact alignment of all six-site kernels with a positive outer order.

The three dihedral templates have four rotation classes.  In particular,
the reflected zigzag is retained as core 3 instead of reflecting an
unknown competing point configuration.  The optional normalization below
is only the existing identity/reversal of the inner cycle's labels. -/

namespace DiskCovering.N17.Lower.Classification.BareRoles

open Geometry.FiniteComplex.FiniteTriangleFan DiskCovering.N17.Lower.Classification.Kernel6Certificate

def normalizedOldCore (kind : Fin 3) (shift : Fin 6)
    (reflected normalizedReverse : Bool) : Finset (Finset Nat) :=
  Finset.univ.image (fun k : Fin 4 =>
    (vertices (template kind k)).image (fun i =>
      11+(dihedral (if normalizedReverse then 5 else 0) normalizedReverse
        (dihedral shift reflected i)).val))

def rotatedBareCore (core : Fin 4) (pivot : Fin 6) : Finset (Finset Nat) :=
  ((coreFaces ⟨11,core.val,[]⟩).map (fun f =>
    f.toFinset.image (fun v => 11+(pivot.val+(v-11))%6))).toFinset

theorem core_rotation_complete :
    ∀ (kind : Fin 3) (shift : Fin 6) (reflected normalizedReverse : Bool),
      ∃ (core : Fin 4) (pivot : Fin 6),
        normalizedOldCore kind shift reflected normalizedReverse =
          rotatedBareCore core pivot := by
  native_decide

theorem reflected_zigzag_identity :
    normalizedOldCore 1 0 true false=rotatedBareCore 3 0 := by native_decide

end DiskCovering.N17.Lower.Classification.BareRoles
