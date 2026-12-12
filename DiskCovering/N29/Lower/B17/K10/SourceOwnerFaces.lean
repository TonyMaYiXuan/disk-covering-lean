module

public import DiskCovering.N29.Lower.B17.K10.SourceSeamFaces
meta import DiskCovering.N29.Lower.B17.K10.SourceSeamFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral B17Unit22.SwitchMatrix
open scoped Classical Fin.NatCast Fin.IntCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def choose (w : List Int) (j : Nat) := (List.range 10).find? fun i=>
  decide ((j:Int)+17*((w.getD i 0-j+16)/17)<w.getD (i+1) 0)

private theorem readWire {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame}
    {V : Central.Classification.SeventeenCentral.Annular.Course S F} (E : EarOffset S F V) (i : Nat) (small : i<11) : (word E).getD i 0=wire E i := by
  simpa [List.getD] using congrArg (fun r : Option Int=>r.getD 0) (value_at E ⟨i,small⟩)

open scoped Fin.CommRing in
theorem physical_slot {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame}
    {C : Central.Classification.SeventeenCentral.Annular.Course S F} (E : EarOffset S F C) (j : Slot) :
    ∃ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,choose (word E) j.val=some t.val ∧
      ∃ k : Nat,k<Central.Classification.SeventeenCentral.Annular.run C (E.marked+t) ∧ (wire E t.val:Slot)+(k:Slot)=j := by
  have monotone : Monotone (wire E):=by apply monotone_nat_of_le_succ;intro i;rw [wire];omega
  have get (i : Nat) (u : i<10) : (word E).getD i 0=wire E i ∧ (word E).getD (i+1) 0=wire E (i+1) :=
    ⟨readWire E i (by omega),readWire E _ (by omega)⟩
  obtain ⟨a,test,_⟩:=DiskCovering.N29.Lower.B17.B17Unit22.unique_shell (wire E) (j.val:Int) (fun _ _ h _=>monotone h) (endpoint_distance E)
  cases found : choose (word E) j.val with
  | none=>
    have no:=List.find?_eq_none.mp found a.val (List.mem_range.mpr a.isLt)
    have failed : ¬ ((j.val : ℤ)+17*(((word E).getD a.val 0-j.val+16)/17) <
        (word E).getD (a.val+1) 0) := fun yes => no (decide_eq_true yes)
    rw [(get a.val a.isLt).1,(get a.val a.isLt).2] at failed
    exact (failed test).elim
  | some i=>
    have iu : i<10:=List.mem_range.mp (List.mem_of_find?_eq_some found)
    let t : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨i,iu⟩
    unfold choose at found
    have tested := List.find?_some found
    have after : (j.val : ℤ)+17*(((word E).getD i 0-j.val+16)/17) <
        (word E).getD (i+1) 0 := of_decide_eq_true tested
    rw [(get i iu).1,(get i iu).2] at after
    let x:ℤ:=(j.val:Int)+17*((wire E i-j.val+16)/17)
    have low : wire E i≤x:=by dsimp [x];omega
    let k:=(x-wire E i).toNat
    have ik : (k:Int)=x-wire E i:=Int.toNat_of_nonneg (sub_nonneg.mpr low)
    have asFin : (i:Central.Classification.SeventeenCentral.Annular.ShellSlot)=t:=Fin.ext (Nat.mod_eq_of_lt iu)
    have high : x<wire E i+(Central.Classification.SeventeenCentral.Annular.run C (E.marked+t):Int):=by
      change x<wire E i+(Central.Classification.SeventeenCentral.Annular.run C (E.marked+(i:Central.Classification.SeventeenCentral.Annular.ShellSlot)):Int) at after
      simpa only [asFin] using after
    have al : (wire E i:Slot)+(k:Slot)=(x:Slot):=by
      have z : wire E i+(k:Int)=x:=by omega
      simpa only [Int.cast_add,Int.cast_natCast] using congrArg (fun v : Int=>(v:Slot)) z
    have residue : (x:Slot)=j:=by dsimp [x];push_cast;norm_num
    exact ⟨t,rfl,k,by omega,al.trans residue⟩

private theorem ids : (∀ i : Slot,site i.val=Central.Classification.SeventeenCentral.Annular.o i ∧ site ((i.val+1)%17)=Central.Classification.SeventeenCentral.Annular.o (i+1)) ∧
    (∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,site (17+j.val)=Central.Classification.SeventeenCentral.Annular.sh j) ∧
    (∀ e j : Slot,2≤j.val → e+j∈K11.Classification.SeventeenEleven.Ear.Many.kept {e} ∧ K11.Classification.SeventeenEleven.Ear.Many.ends {e} (e+j)={e+j,e+(j+1)}) ∧
    (∀ e : Slot,K11.Classification.SeventeenEleven.Ear.Many.ends {e} e={e,e+2} ∧ start e={e,e+1,e+2}) := by native_decide

theorem labelled_ordinary (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (j : Slot) (afterEar : 2≤j.val) : labelledTriangle (labels C E)
      [17+(choose (word E) j.val).getD 85,j.val,(j.val+1)%17]∈D.labels.1 := by
  obtain ⟨t,chosen,k,ku,same⟩:=physical_slot E j
  have id:=(ids.2.2.1 E.origin j afterEar)
  have kept : E.origin+j∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb):=by simpa [E.sole] using id.1
  have member:=C.ears.actual (E.origin+j) kept
  have w:=marked_sector C E t k ku
  dsimp only at w
  rw [same] at w
  have fixedEnds := congrArg (fun S => K11.Classification.SeventeenEleven.Ear.Many.ends S (E.origin+j)) E.sole
  rw [fixedEnds,id.2,w.2 kept] at member
  simpa only [labelledTriangle,chosen,Option.getD_some,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,
    Finset.image_empty,Finset.image_singleton,Finset.insert_empty,(ids.1 j).1,(ids.1 j).2,ids.2.1 t,source_owner,source_shell] using member

open scoped Fin.CommRing in
theorem labelled_ear (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) :
    labelledTriangle (labels C E) [0,1,2]∈D.labels.1 ∧ labelledTriangle (labels C E) [17,0,2]∈D.labels.1 := by
  have isEar : E.origin∈origins D hb:=by simp [E.sole]
  have pure:= (Finset.mem_filter.mp isEar).2
  have live:=K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb isEar
  have member:=C.ears.actual E.origin live
  have raw : E.off<Central.Classification.SeventeenCentral.Annular.run C.cumulative (E.marked+0):=by have limit:=E.limit;rw [add_zero,E.gaps];simp;omega
  have w:=marked_sector C E 0 E.off raw
  dsimp only at w
  have same : (wire E (0:Central.Classification.SeventeenCentral.Annular.ShellSlot).val:Slot)+(E.off:Slot)=0:=by simp [wire]
  rw [same,add_zero] at w
  have fixedEnds := congrArg (fun S => K11.Classification.SeventeenEleven.Ear.Many.ends S E.origin) E.sole
  rw [fixedEnds,(ids.2.2.2 E.origin).1,w.2 live] at member
  change (start E.origin).image (ownerAt D hb)∈_ at pure
  rw [(ids.2.2.2 E.origin).2] at pure
  have own (i : Slot) : labels C E (site i.val)=ownerAt D hb (E.origin+i):=by rw [(ids.1 i).1,source_owner]
  have sh : labels C E (site 17)=C.patch.vertices (finCongr C.size.symm (Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)):=by
    change labels C E (Central.Classification.SeventeenCentral.Annular.sh 0)=_
    simpa using source_shell C E 0
  have v0 : labels C E (site 0)=ownerAt D hb E.origin:=by simpa using own 0
  have v1 : labels C E (site 1)=ownerAt D hb (E.origin+1):=own 1
  have v2 : labels C E (site 2)=ownerAt D hb (E.origin+2):=own 2
  simpa only [labelledTriangle,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,Finset.image_empty,
    Finset.image_singleton,Finset.insert_empty,v0,v1,v2,sh,add_zero] using And.intro pure member

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
