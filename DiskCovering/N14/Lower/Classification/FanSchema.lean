module

public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
/-! A pure finite bridge from the proved four contiguous fan blocks to
their complete original semantic face tables. This checker handles only
the ten already retained semantic rows, not geometric configurations. -/
namespace DiskCovering.N14.Lower.Classification.FanSchema
open Geometry.Basic (length)
open DiskCovering.N14.Lower.Classification.ModelTransport DiskCovering.N14.Lower.Classification.ModelInput

def blockPrefix (k : List ℕ) (j : ℕ) : ℕ := (k.take j).sum

def Supports (k : List ℕ) (row : List ℕ) : Prop :=
  row.toFinset={10,11,12} ∨ row.toFinset={10,12,13} ∨
  (∃j : Fin 4,∃s : Fin 10,s.val<labelAt k j.val ∧
    row.toFinset={(blockPrefix k j.val+s.val)%10,(blockPrefix k j.val+s.val+1)%10,10+j.val}) ∨
  (∃j : Fin 4,row.toFinset={blockPrefix k (j.val+1)%10,10+j.val,10+(j.val+1)%4})

instance (k : List ℕ) (row : List ℕ) : Decidable (Supports k row) := by
  unfold Supports
  infer_instance

def Checks (M : Model 10 16) (k : List ℕ) : Prop :=
  M.Valid ∧ k.length=4 ∧
  (∀i : Fin 16,Supports k (M.face i)) ∧
  (∀i j : Fin 16,(M.face i).toFinset=(M.face j).toFinset→i=j)

instance (M : Model 10 16) (k : List ℕ) : Decidable (Checks M k) := by
  unfold Checks
  infer_instance

def check (M : Model 10 16) (k : List ℕ) : Bool := decide (Checks M k)

theorem sound {M : Model 10 16} {k : List ℕ} (h : check M k=true) : Checks M k :=
  of_decide_eq_true h

def allRowsCheck : Bool := fanRows.all fun row => check row.source row.lengths

theorem allRowsCheck_true : allRowsCheck=true := by native_decide

theorem row_check {row : FanRow} (hrow : row∈fanRows) :
    check row.source row.lengths=true := List.all_eq_true.mp allRowsCheck_true row hrow

theorem target_cases {row : FanRow} (hrow : row∈fanRows) :
    row.target=model440746 ∨ row.target=model444052 ∨ row.target=model555423 ∨
      row.target=model555433 ∨ row.target=model555523 := by
  have h : fanRows.all (fun r => decide (r.target=model440746 ∨ r.target=model444052 ∨
      r.target=model555423 ∨ r.target=model555433 ∨ r.target=model555523))=true := by
    native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h row hrow)

end DiskCovering.N14.Lower.Classification.FanSchema
