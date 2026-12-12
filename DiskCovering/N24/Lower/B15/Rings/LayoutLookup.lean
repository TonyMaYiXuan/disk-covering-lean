module

public import DiskCovering.N24.Lower.B15.Rings.LayoutData.Block000
meta import DiskCovering.N24.Lower.B15.Rings.LayoutData.Block000

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Layout
open DiskCovering.Geometry.Basic (length)
open LayoutData.Layout.Data

def radix : ℕ := 3000000000
def rowKey (g : Fin 39) (p : ℕ) := g.val*radix+p

def directory : Array ℕ := (rows.zipIdx.map (fun (r,i)=>rowKey r.core r.profile*65536+i)).toArray
def locate (g : Fin 39) (p : ℕ) : Option (Fin rows.length) := do
  let e ← directory.binSearch (rowKey g p*65536) (fun x y=>decide (x/65536<y/65536))
  let j:=e%65536
  if h : j<rows.length then
    if rows[j].core=g ∧ rows[j].profile=p then some ⟨j,h⟩ else none
  else none

def allResidual (b : Batch) := b.rows.all (fun e=>
  if e%2048=0 then (locate b.group (e/2048)).isSome else true)

set_option maxRecDepth 8192 in
theorem completeness : inventory.val.all allResidual=true := by native_decide

theorem selection_profile {g : Fin 39} {p : ℕ} {s : Selection} (hit : selection g p=some s) : s.profile=p := by
  unfold selection at hit
  cases choice : batch g p with
  | none => simp [choice] at hit
  | some b =>
    simp only [choice,Option.bind_some] at hit
    unfold DiskCovering.N24.Lower.B15.Rings.Batch.selection at hit
    cases atRow:b.locate p 24 0 b.rows.size with
    | none => simp [atRow] at hit
    | some pos =>
      simp only [atRow] at hit
      split at hit
      · contradiction
      · split at hit
        · cases hit; rfl
        · cases e : b.codes[b.rows[pos.val] % 2048 - 1]? <;> simp [e] at hit
          cases hit
          rfl

theorem zero_row {g : Fin 39} {p : ℕ} (sel : selection g p=some ⟨p,none⟩) :
    ∃ r : LayoutRow, r.core=g ∧ r.profile=p ∧ check outlets stride r=true := by
  unfold selection at sel
  cases eq : batch g p with
  | none => simp [eq] at sel
  | some b =>
    have bind:=List.find?_some eq
    have belongs:=List.mem_of_find?_eq_some eq
    have group : b.group=g := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bind).1).1
    simp only [eq,Option.bind_some] at sel
    unfold DiskCovering.N24.Lower.B15.Rings.Batch.selection at sel
    cases atRow:b.locate p 24 0 b.rows.size with
    | none => simp [atRow] at sel
    | some pos =>
      simp only [atRow] at sel
      split at sel
      · contradiction
      · rename_i key
        have matching : b.rows[pos.val]/2048=p := Classical.not_not.mp key
        split at sel
        · rename_i zero
          have covered:=List.all_eq_true.mp completeness b belongs
          have row:=Array.all_eq_true.mp covered pos.val pos.isLt
          have atZero : b.rows[pos.val] % 2048 = 0 := zero
          have yes : (locate g p).isSome = true := by
            change (if b.rows[pos.val] % 2048 = 0 then
              (locate b.group (b.rows[pos.val] / 2048)).isSome else true) = true at row
            simpa only [ite_eq_left atZero, group, matching] using row
          unfold locate at yes
          cases next : directory.binSearch (rowKey g p*65536)
              (fun x y=>decide (x/65536<y/65536)) with
          | none => simp [next] at yes
          | some k =>
            rw [next] at yes
            change (if h : k % 65536 < rows.length then
              if rows[k % 65536].core = g ∧ rows[k % 65536].profile = p then some ⟨k % 65536, h⟩ else none
              else (none : Option (Fin rows.length))).isSome = true at yes
            split at yes
            · rename_i small
              split at yes
              · rename_i prop
                exact ⟨_,prop.1,prop.2,List.all_eq_true.mp valid _ (List.getElem_mem small)⟩
              · contradiction
            · contradiction
        · cases e : b.codes[b.rows[pos.val] % 2048 - 1]? <;> simp [e] at sel

end DiskCovering.N24.Lower.B15.Rings.Layout
