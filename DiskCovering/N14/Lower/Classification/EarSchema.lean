module

public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
/-! The nine retained ear keys generate the complete fifteen-face table
from the normalized 3,4,4 fan blocks. The checker only matches these small
finite tables; real ear isolation and real mixed-word geometry supply the
face witnesses consumed by its soundness interface. -/
namespace DiskCovering.N14.Lower.Classification.EarSchema
open DiskCovering.N14.Lower.Classification.ModelTransport DiskCovering.N14.Lower.Classification.ModelInput

def guard (j : Fin 3) : ℕ := if j=0 then 0 else if j=1 then 3 else 7
def next (j : Fin 3) : Fin 3 := ⟨(j.val+1)%3,by omega⟩
def count (j : Fin 3) : ℕ := if j=0 then 3 else 4
def active (ears : List ℕ) (j : Fin 3) : List ℕ :=
  ((List.range (count j+1)).map (fun i => (guard j+i)%11)).filter
    (fun v => !ears.contains v)

def Supports (ears : List ℕ) (row : List ℕ) : Prop :=
  row.toFinset={11,12,13} ∨
  (∃e : Fin 11,e.val∈ears ∧ row.toFinset={(e.val+10)%11,e.val,(e.val+1)%11}) ∨
  (∃j : Fin 3,row.toFinset={guard j,11+(j.val+2)%3,11+j.val}) ∨
  (∃j : Fin 3,∃u : Fin 11,guard j≤u.val ∧ u.val+1≤guard j+count j ∧
    u.val∉ears ∧ (u.val+1)%11∉ears ∧
    row.toFinset={u.val,(u.val+1)%11,11+j.val}) ∨
  (∃j : Fin 3,∃u : Fin 11,guard j≤u.val ∧ u.val+2≤guard j+count j ∧
    u.val∉ears ∧ (u.val+2)%11∉ears ∧ (u.val+1)%11∈ears ∧
    row.toFinset={u.val,(u.val+2)%11,11+j.val})

instance (ears row : List ℕ) : Decidable (Supports ears row) := by
  unfold Supports
  infer_instance

def Checks (M : Model 11 15) (ears : List ℕ) : Prop :=
  M.Valid ∧ ears.Nodup ∧ (∀e∈ears,e<11) ∧
  (∀i : Fin 15,Supports ears (M.face i)) ∧
  (∀i j : Fin 15,(M.face i).toFinset=(M.face j).toFinset→i=j)

instance (M : Model 11 15) (ears : List ℕ) : Decidable (Checks M ears) := by
  unfold Checks
  infer_instance

def check (M : Model 11 15) (ears : List ℕ) : Bool := decide (Checks M ears)

theorem sound {M : Model 11 15} {ears : List ℕ} (h : check M ears=true) : Checks M ears :=
  of_decide_eq_true h

def allRowsCheck : Bool := earRows.all fun row => check row.source row.ears
theorem allRowsCheck_true : allRowsCheck=true := by native_decide

theorem row_check {row : EarRow} (hrow : row∈earRows) : check row.source row.ears=true :=
  List.all_eq_true.mp allRowsCheck_true row hrow

end DiskCovering.N14.Lower.Classification.EarSchema
