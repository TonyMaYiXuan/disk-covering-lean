module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Entry
public import DiskCovering.N19.Lower.Residual.PartitionData
public import DiskCovering.N19.Lower.Residual.RoleBinding

@[expose] public section

/-! Finite source binding and branch checks for the original closed boxes. -/

namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput HalfGeometryData.Hexagon

def Entry.fullCheck (e : Entry) : Bool :=
  e.check && e.input.check && DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes e.input

inductive Branch where
  | empty (certificate : DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.Certificate)
  | infeasible (entry : Entry)
  | bounds (left right : Entry)

def Branch.sourceCheck : Branch → Bool
  | .empty c => DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.check c && DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkEmpty DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c
  | .infeasible e => Entry.fullCheck e
  | .bounds l r => Entry.fullCheck l && Entry.fullCheck r

def Branch.Facts (leaf : Fin 217) (other : Fin 3) : Branch → Prop
  | .empty c => c.leaf = leaf ∧ (c.role = 0 ∨ c.role = other)
  | .infeasible e => e.input.leaf = leaf ∧
      (e.input.role = 0 ∨ e.input.role = other) ∧ e.input.kind = .infeasible
  | .bounds l r => l.input.leaf = leaf ∧ r.input.leaf = leaf ∧
      l.input.role = 0 ∧ r.input.role = other ∧
      l.input.kind = .bound ∧ r.input.kind = .bound ∧
      l.input.certificate.upper + r.input.certificate.upper < 3731 / 10000

instance (leaf : Fin 217) (other : Fin 3) (b : Branch) :
    Decidable (b.Facts leaf other) := by
  cases b <;> unfold Branch.Facts <;> infer_instance

def Branch.check (leaf : Fin 217) (other : Fin 3) (b : Branch) : Bool :=
  b.sourceCheck && decide (b.Facts leaf other)

structure Case where
  leaf : Fin 217
  other : Fin 3
  branch : Branch

def Case.check (c : Case) : Bool := c.branch.check c.leaf c.other

/-- The finite pairing conditions, with the original source checks proved separately. -/
def Case.checkFacts (c : Case) : Bool := decide (c.branch.Facts c.leaf c.other)

theorem Case.all_check_of_parts {rows : List Case}
    (sources : rows.all (fun c => c.branch.sourceCheck) = true)
    (facts : rows.all Case.checkFacts = true) : rows.all Case.check = true := by
  apply List.all_eq_true.mpr
  intro row member
  exact Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mp sources row member, List.all_eq_true.mp facts row member⟩

end DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection
