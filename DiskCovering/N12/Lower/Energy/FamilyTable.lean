module

public import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_1
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_2
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_3
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog10_1
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog10_2
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog11_1

@[expose] public section

/-! The original table representatives, indexed by their actual topology family. -/

namespace DiskCovering.N12.Lower.Energy.Metric
open Inputs.Metric (catalog10_1 catalog10_2 catalog11_1 catalog9_1 catalog9_2 catalog9_3)

open DiskCovering.N12.Lower.Classification

def familyTable : Family → List CatalogEntry
  | .b9i1 => catalog9_1
  | .b9i2 => catalog9_2
  | .b9i3 => catalog9_3
  | .b10i1 => catalog10_1
  | .b10i2 => catalog10_2
  | .b11i1 => catalog11_1

def tableAt : ℕ → ℕ → List CatalogEntry
  | 9,1 => catalog9_1
  | 9,2 => catalog9_2
  | 9,3 => catalog9_3
  | 10,1 => catalog10_1
  | 10,2 => catalog10_2
  | 11,1 => catalog11_1
  | _,_ => []

theorem tableAt_family (f : Family) : tableAt f.boundary f.interior = familyTable f := by
  cases f <;> rfl

end DiskCovering.N12.Lower.Energy.Metric
