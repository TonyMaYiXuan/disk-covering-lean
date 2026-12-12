module

public import DiskCovering.N29.Lower.B17.K10.Zero.FanLength
meta import DiskCovering.N29.Lower.B17.K10.Zero.FanLength

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical BigOperators
noncomputable section

variable {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame}
def holds (C : Central.Classification.SeventeenCentral.Annular.Course S F) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) (i : Slot) :=
  Central.Classification.SeventeenCentral.Annular.cuts C j.val≤ i.val ∧ i.val<Central.Classification.SeventeenCentral.Annular.cuts C (j.val+1)
instance (C : Central.Classification.SeventeenCentral.Annular.Course S F) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) (i : Slot) : Decidable (holds C j i):=by unfold holds;infer_instance

theorem total_steps (C : Central.Classification.SeventeenCentral.Annular.Course S F) : (∑ j,paidRun C j)+S.card=17 := by
  let A:=fun i : Slot=>if i∈K11.Classification.SeventeenEleven.Ear.Many.kept S then 1 else 0
  let T:=fun j : Central.Classification.SeventeenCentral.Annular.ShellSlot=>fun i : Slot=>if holds C j i ∧ C.start+i∈K11.Classification.SeventeenEleven.Ear.Many.kept S then (1:Nat) else 0
  have row (j) : paidRun C j=∑ i,T j i := by
    change (Finset.univ.filter _).card=_
    simp only [T,holds,Finset.sum_boole,Nat.cast_id,and_assoc]
  have column (i) : (∑ j,T j i)=A (C.start+i) := by
    obtain ⟨j,h,alone⟩:=Central.Classification.SeventeenCentral.Annular.uniquely C i
    by_cases here : C.start+i∈K11.Classification.SeventeenEleven.Ear.Many.kept S
    · have eq : ∀ a,holds C a i ↔ a=j:=fun a=>⟨fun hit=>alone _ hit,fun id=>id.symm ▸ h⟩
      simp [T,here,eq,A]
    · simp [T,here,A]
  have move:=Equiv.sum_comp (Equiv.addLeft C.start) A
  change (∑ i : Slot,A (C.start+i))=∑ i,A i at move
  have kept : (∑ i : Slot,A i)=(K11.Classification.SeventeenEleven.Ear.Many.kept S).card:=by simp [A]
  calc
    (∑ j,paidRun C j)+S.card=(∑ i : Slot,∑ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,T j i)+S.card:=by
      simp only [row];rw [Finset.sum_comm]
    _=(K11.Classification.SeventeenEleven.Ear.Many.kept S).card+S.card:=by simp only [column,move,kept]
    _=17:=K11.Classification.SeventeenEleven.Ear.Many.size S

private def rawCount (l u : Fin 18) :=
  (Finset.univ.filter (fun i : Slot=>l.val≤ i.val ∧ i.val<u.val)).card
private theorem bounds_count : ∀ l u : Fin 18,rawCount l u=u.val-l.val := by native_decide

/-- Removing the single true ear tip subtracts one from exactly the
physical sector containing that tip. Empty sectors are permitted. -/
theorem one_correction (C : Central.Classification.SeventeenCentral.Annular.Course S F) (e : Slot) (single : S={e}) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    Central.Classification.SeventeenCentral.Annular.run C j=paidRun C j+
      if holds C j (tip e-C.start) then 1 else 0 := by
  let s:=C.start
  let a:=Central.Classification.SeventeenCentral.Annular.cuts C j.val;let b:=Central.Classification.SeventeenCentral.Annular.cuts C (j.val+1)
  have bound (k : Nat) : Central.Classification.SeventeenCentral.Annular.cuts C k≤17 := by
    unfold Central.Classification.SeventeenCentral.Annular.cuts Central.Classification.SeventeenCentral.Annular.beforeCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 17)
  let l : Fin 18:=⟨a,by have h:=bound j.val;omega⟩
  let u : Fin 18:=⟨b,by have h:=bound (j.val+1);omega⟩
  let H:=Finset.univ.filter (fun i : Slot=>holds C j i)
  have hcard : H.card=b-a:=bounds_count l u
  have diff:= (Central.Classification.SeventeenCentral.Annular.bounds C).2.2 j
  have br : b=a+Central.Classification.SeventeenCentral.Annular.run C j:=diff
  let q:=tip e-s
  have trueKept (i : Slot) : s+i∈K11.Classification.SeventeenEleven.Ear.Many.kept S ↔ i≠q:=by
    rw [single];exact (by native_decide : ∀ s e i : Slot,s+i∈K11.Classification.SeventeenEleven.Ear.Many.kept {e} ↔ i≠tip e-s) s e i
  have paid : paidRun C j=(H.erase q).card:=by
    unfold paidRun
    congr 1
    ext i
    change i ∈ intervalSteps S s a b ↔ i ∈ (Finset.univ.filter (holds C j)).erase q
    simp only [intervalSteps,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    change (a≤ i.val ∧ i.val<b ∧ s+i∈K11.Classification.SeventeenEleven.Ear.Many.kept S) ↔ i≠q ∧ a≤ i.val ∧ i.val<b
    rw [trueKept];tauto
  by_cases has : holds C j q
  · have m : q∈H:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,has⟩
    have one:=Finset.card_erase_add_one m
    rw [paid,ite_eq_left has];omega
  · have m : q∉H:=fun v=>has (Finset.mem_filter.mp v).2
    rw [paid,ite_eq_right has,Finset.erase_eq_of_notMem m];omega

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
