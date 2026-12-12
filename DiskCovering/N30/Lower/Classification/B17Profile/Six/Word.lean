module

public import DiskCovering.N30.Lower.Classification.B17Profile.Six.Quota
meta import DiskCovering.N30.Lower.Classification.B17Profile.Six.Quota

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile

open scoped BigOperators
noncomputable section

def run (j : Fin 9) : Fin 3 := ⟨j.val/3,(Nat.div_lt_iff_lt_mul (by decide)).mpr j.isLt⟩

def anchored (v : Fin 7→Fin 3) (i : Fin 9) : Fin 3 :=
  if i.val=0 then 0 else if h : i.val<8 then v ⟨i.val-1,by omega⟩ else 2

def Limited (w : Fin 9→Fin 3) : Prop := ∀ j,(Finset.univ.filter fun i=>w i=j).card≤3

def Separate (w : Fin 9→Fin 3) : Prop := ∀ i j,w i≠w (finRotate 9 i) →
  ({w i,w (finRotate 9 i)}:Finset _)={w j,w (finRotate 9 j)} → i=j

instance (w : Fin 9→Fin 3) : Decidable (Limited w) := by unfold Limited; infer_instance
instance (w : Fin 9→Fin 3) : Decidable (Separate w) := by unfold Separate; infer_instance

/-- The two labels on the distinguished change are fixed before checking the
seven free positions. This table has 2187 words in one orientation. -/
private theorem anchored_table : ∀ v : Fin 7→Fin 3,Limited (anchored v) → Separate (anchored v) →
    ∀ i,anchored v i=run i := by native_decide

theorem rigid {w : Fin 9→Fin 3} (startLabel : w 0=0) (endLabel : w 8=2)
    (quota : Limited w) (transitions : Separate w) : ∀ i,w i=run i := by
  let v:=fun j : Fin 7=>w ⟨j.val+1,by omega⟩
  have e : anchored v=w:=by
    funext i
    fin_cases i <;> first | exact startLabel.symm | exact endLabel.symm | rfl
  have result:=anchored_table v
  rw [e] at result
  exact result quota transitions

end
end DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile
