module

public import DiskCovering.N16.Lower.Classification.Input
meta import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N16.Residual.Forest.RuntimeInput

open DiskCovering.N16.Classification

set_option maxRecDepth 4096

/-! The census has one provider: `Classification.Input`.  Materialize its rows once
for the executable forest checks; do not regenerate a second literal table.
The compiler views use the kernel-proved linear `Fin` lookup, while the binding
below is parametric and does not enumerate the 176 cases. -/

structure Row where
  boundary : Nat
  faces : Array DiskCovering.N16.Face
  differenceNumerators : Array (Array Int)

def boundary := compiledBody% DiskCovering.N16.Classification.Input.caseBoundary
def faces := compiledBody% DiskCovering.N16.Classification.Input.caseFaces
def differences :=
  compiledBody% DiskCovering.N16.Classification.Input.caseDifferenceNumerators

def rows : Array Row := Array.ofFn fun k : Fin 176 =>
  { boundary := boundary k
    faces := (faces k).toArray
    differenceNumerators := ((differences k).map List.toArray).toArray }

theorem rows_size : rows.size = 176 := Array.size_ofFn

def rowAt (k : Fin 176) : Row :=
  rows.getD k.val { boundary := 0, faces := #[], differenceNumerators := #[] }

private theorem rowAt_eq (k : Fin 176) : rowAt k =
    { boundary := boundary k, faces := (faces k).toArray,
      differenceNumerators := ((differences k).map List.toArray).toArray } := by
  simp [rowAt, rows, Array.getD, k.isLt]

theorem rowAt_binding (k : Fin 176) :
    (rowAt k).boundary = DiskCovering.N16.Classification.Input.caseBoundary k ∧
    (rowAt k).faces.toList = DiskCovering.N16.Classification.Input.caseFaces k ∧
    (rowAt k).differenceNumerators.toList.map (fun row => row.toList) =
      DiskCovering.N16.Classification.Input.caseDifferenceNumerators k := by
  simp only [rowAt_eq, List.toList_toArray,
    List.map_map, Function.comp_def]
  exact ⟨rfl, rfl, List.map_id _⟩

end DiskCovering.N16.Residual.Forest.RuntimeInput
