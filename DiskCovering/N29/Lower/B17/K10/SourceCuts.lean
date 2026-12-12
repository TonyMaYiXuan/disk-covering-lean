module

public import DiskCovering.N29.Lower.B17.K10.NormalizedWord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical Fin.NatCast Fin.IntCast
noncomputable section
variable {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame} {C : Central.Classification.SeventeenCentral.Annular.Course S F}

private theorem cumulative_list {n : Nat} (g : Fin n→Nat) (v : Nat→Int)
    (step : ∀ i : Fin n,v (i.val+1)=v i.val+(g i:Int)) :
    DiskCovering.N29.Lower.B17.B17Unit22.cumulative (v 0) (List.ofFn g)=List.ofFn (fun i : Fin (n+1)=>v i.val) := by
  induction n generalizing v with
  | zero=>simp [DiskCovering.N29.Lower.B17.B17Unit22.cumulative,List.ofFn_succ]
  | succ n ih=>
    let h:=fun i : Fin n=>g i.succ
    let w:=fun i : Nat=>v (i+1)
    have t:=ih h w (fun i=>step i.succ)
    have rhs : List.ofFn (fun i : Fin (n+1+1)=>v i.val)=v 0::List.ofFn (fun i : Fin (n+1)=>w i.val) := List.ofFn_succ
    rw [rhs,show List.ofFn g=g 0::List.ofFn h from List.ofFn_succ,DiskCovering.N29.Lower.B17.B17Unit22.cumulative]
    congr 1
    rw [←(show v 1 = v 0 + (g 0 : ℤ) from step 0)]
    exact t

theorem word_values (E : EarOffset S F C) : word E=List.ofFn (fun j : Fin 11=>wire E j.val) := by
  let raw:=fun i : Central.Classification.SeventeenCentral.Annular.ShellSlot=>Central.Classification.SeventeenCentral.Annular.run C (E.marked+i)
  let tail:=fun j : Fin 9=>paidRun C (E.marked+j.succ)
  have fst : raw 0=paidRun C E.marked+1:=by simp [raw,E.gaps]
  have remain : (fun j : Fin 9=>raw j.succ)=tail:=by
    funext j;simp [raw,tail,E.gaps,Fin.succ_ne_zero]
  have code : counts E=paidRun C E.marked::List.ofFn tail:=by rw [counts,List.ofFn_succ];simp [tail]
  have rcode : List.ofFn raw=(paidRun C E.marked+1)::List.ofFn tail:=by rw [List.ofFn_succ,fst,remain]
  change DiskCovering.N29.Lower.B17.B17Unit22.earWord (counts E) E.off=_
  rw [code,DiskCovering.N29.Lower.B17.B17Unit22.earWord,←rcode]
  exact cumulative_list raw (wire E) (fun i=>by simp [wire,raw])

theorem value_at (E : EarOffset S F C) (j : Fin 11) : (word E)[j.val]?=some (wire E j.val) := by
  rw [word_values,List.getElem?_ofFn,dite_eq_left j.isLt]

theorem source_cuts (E : EarOffset S F C) (j : Fin 11) :
    E.origin+((word E).getD j.val 0:Slot)=C.start+(Central.Classification.SeventeenCentral.Annular.cuts C (E.marked+(j.val:Central.Classification.SeventeenCentral.Annular.ShellSlot)).val:Slot) := by
  have h : (word E).getD j.val 0=wire E j.val:=by simpa [List.getD] using congrArg (fun q=>(q:Option Int).getD 0) (value_at E j)
  rw [h];exact actual_wire E j.val

theorem endpoint_distance (E : EarOffset S F C) : wire E 10=wire E 0+17 := by
  let A:=fun k : Nat=>Central.Classification.SeventeenCentral.Annular.run C (E.marked+(k:Central.Classification.SeventeenCentral.Annular.ShellSlot))
  have adv (n : Nat) : wire E n=wire E 0+((∑ i∈Finset.range n,A i):Nat) := by
    induction n with
    | zero=>simp
    | succ k ih=>
      change wire E k + (A k : ℤ) = wire E 0 + ((∑ i∈Finset.range (k+1),A i):ℕ)
      rw [ih,Finset.sum_range_succ,Nat.cast_add,add_assoc]
  have raw : (∑ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.Annular.run C j)=17:=by
    let f:=fun k : Nat=>Central.Classification.SeventeenCentral.Annular.cuts C k
    have diff:= (Central.Classification.SeventeenCentral.Annular.bounds C).2.2
    have total : ∀ k : Nat,k≤10 → f k=∑ i∈Finset.range k,Central.Classification.SeventeenCentral.Annular.run C (i:Central.Classification.SeventeenCentral.Annular.ShellSlot) := by
      intro k;induction k with
      | zero=>intro _;simp [f,(Central.Classification.SeventeenCentral.Annular.bounds C).1]
      | succ k ih=>
        intro ku;let i : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨k,by omega⟩
        have eq : (k:Central.Classification.SeventeenCentral.Annular.ShellSlot)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
        rw [Finset.sum_range_succ,←ih (by omega),eq];exact diff i
    have toRange : (∑ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.Annular.run C j) =
        ∑ i∈Finset.range 10,Central.Classification.SeventeenCentral.Annular.run C (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) := by
      simpa only [Fin.cast_val_eq_self] using
        Fin.sum_univ_eq_sum_range (fun i : ℕ=>Central.Classification.SeventeenCentral.Annular.run C (i : Central.Classification.SeventeenCentral.Annular.ShellSlot)) 10
    rw [toRange,←total 10 (by decide)]
    exact (Central.Classification.SeventeenCentral.Annular.bounds C).2.1
  have shift:=Equiv.sum_comp (Equiv.addLeft E.marked) (Central.Classification.SeventeenCentral.Annular.run C)
  change (∑ i : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.Annular.run C (E.marked+i))=∑ i,Central.Classification.SeventeenCentral.Annular.run C i at shift
  rw [adv 10,←Fin.sum_univ_eq_sum_range A 10]
  have runs : (∑ i : Central.Classification.SeventeenCentral.Annular.ShellSlot,A i.val) = 17 := by
    simpa only [A,Fin.cast_val_eq_self,raw] using shift
  rw [runs]
  rfl

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
