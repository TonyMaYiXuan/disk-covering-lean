module

public import DiskCovering.N29.Lower.B17.K10.SparseCoordinates
meta import DiskCovering.N29.Lower.B17.K10.SparseCoordinates
public import DiskCovering.N29.Lower.B17.Central.SourceRods
meta import DiskCovering.N29.Lower.B17.Central.SourceRods

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
def facePosition : Vector (Fin 12) 12 := #v[0,1,2,3,4,5,6,7,8,9,10,11]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix

def packet (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) : Central.Classification.SeventeenCentral.SourceRods.Word:=⟨k,true,e,w.toArray⟩
theorem cut_read (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (j : Nat) :
    Central.Classification.SeventeenCentral.SourceRods.read (packet k e w) j=w.getD j 0:=by simp [Central.Classification.SeventeenCentral.SourceRods.read,packet,List.getD]
theorem choose_read (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (j : Nat) :
    Central.Classification.SeventeenCentral.SourceRods.turnAt (packet k e w) j=choose w j := by
  unfold Central.Classification.SeventeenCentral.SourceRods.turnAt choose;simp only [cut_read]
  congr 1;funext i
  have low : w.getD i 0≤(j:Int)+17*((w.getD i 0-j+16)/17):=by omega
  simp only [low,true_and]

def rotatedSeam (e s : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Central.Classification.SeventeenCentral.Annular.ShellSlot:=s-e
def relative (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (i : Fin 27) : Fin 27:=if i.val<17 then i else
  ⟨17+(i.val-17+10-e.val)%10,by omega⟩
def outerSet (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (vs : List Nat) := (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.triangle vs).image (raised e)
def small (vs : List Nat) : Prop := ∀ v∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.triangle vs,v.val<27
instance (vs : List Nat) : Decidable (small vs) := by unfold small; infer_instance
private theorem simple : (∀ e : Central.Classification.SeventeenCentral.Annular.ShellSlot,
    outerSet e [0,1,2]={Central.Classification.SeventeenCentral.SourceRods.site 0,Central.Classification.SeventeenCentral.SourceRods.site 1,Central.Classification.SeventeenCentral.SourceRods.site 2} ∧
    outerSet e [17,0,2]={Central.Classification.SeventeenCentral.SourceRods.shellAt e.val,Central.Classification.SeventeenCentral.SourceRods.site 0,Central.Classification.SeventeenCentral.SourceRods.site 2}) ∧
    small [0,1,2] ∧ small [17,0,2] := by native_decide
private theorem ordinary : ∀ (e s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot),
    outerSet e [17+s.val,j.val,(j.val+1)%17]={Central.Classification.SeventeenCentral.SourceRods.site j.val,Central.Classification.SeventeenCentral.SourceRods.site ((j.val+1)%17),Central.Classification.SeventeenCentral.SourceRods.shellAt (e.val+s.val)} ∧
    small [17+s.val,j.val,(j.val+1)%17] := by native_decide
private theorem seams : ∀ (e s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (u : Slot),
    let t:=rotatedSeam e s
    outerSet e [17+t.val,17+(t.val+1)%10,u.val]={Central.Classification.SeventeenCentral.SourceRods.shellAt s.val,Central.Classification.SeventeenCentral.SourceRods.shellAt (s.val+1),Central.Classification.SeventeenCentral.SourceRods.site u.val} ∧
    small [17+t.val,17+(t.val+1)%10,u.val] ∧ t.val=(s.val+10-e.val)%10 := by native_decide

section
open scoped Classical
noncomputable section

def Occupied (w : List Int) : Prop :=∀ j : Slot,2≤j.val → ∃ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,choose w j.val=some t.val
theorem occupied {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame} {V : Central.Classification.SeventeenCentral.Annular.Course S F} (E : EarOffset S F V)
    (wordOK : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) : Occupied (word E) ∧ Occupied (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord (word E)) := by
  constructor
  · intro j _;obtain ⟨s,yes,_⟩:=physical_slot E j;exact ⟨s,yes⟩
  · intro j after;obtain ⟨s,_,yes⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.choice E wordOK j after;exact ⟨s,yes⟩

theorem row_prefix (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (available : Occupied w) (i : Fin 27) :
    Central.Classification.SeventeenCentral.SourceRods.row (packet k e w) ⟨i.val,by have z:=i.isLt;omega⟩=outerSet e (raw w (relative e i).val) ∧
      small (raw w (relative e i).val) := by
  have rows:=«prefix» w
  by_cases fst : i.val=0
  · have index : (relative e i).val=0:=by simp [relative,fst]
    rw [index,rows.1];exact ⟨by simpa [Central.Classification.SeventeenCentral.SourceRods.row,packet,fst] using ((simple.1 e).1).symm,simple.2.1⟩
  by_cases second : i.val=1
  · have index : (relative e i).val=1:=by simp [relative,second]
    rw [index,rows.2.1];exact ⟨by simpa [Central.Classification.SeventeenCentral.SourceRods.row,packet,second] using ((simple.1 e).2).symm,simple.2.2⟩
  by_cases low : i.val<17
  · let j : Slot:=⟨i.val,low⟩;have after : 2≤j.val:=by change 2≤ i.val;omega
    obtain ⟨s,hit⟩:=available j after
    have index : (relative e i).val=j.val:=by simp [relative,low,j]
    rw [index,rows.2.2.1 j after,hit]
    refine ⟨?_,(ordinary e s j).2⟩
    have seen : Central.Classification.SeventeenCentral.SourceRods.turnAt (packet k e w) i.val=some s.val:=(choose_read k e w i.val).trans hit
    have t : (packet k e w).single=true:=rfl
    have e' : (packet k e w).ear=e:=rfl
    simpa only [Central.Classification.SeventeenCentral.SourceRods.row,ite_eq_left low,fst,second,decide_false,Bool.and_false,ite_false,Bool.false_eq_true,
      t,e',seen,Option.getD_some,j] using (ordinary e s j).1.symm
  · let s : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨i.val-17,by have z:=i.isLt;omega⟩;let t:=rotatedSeam e s
    have same:=seams e s (0:Slot)
    have index : (relative e i).val=17+t.val:=by simp only [relative,ite_eq_right low];rw [same.2.2]
    let a:=(w.getD ((t.val+1)%10) 0%17).toNat
    let u : Slot:=⟨a,by dsimp [a];omega⟩
    have got:=seams e s u
    rw [index,rows.2.2.2.1 t];refine ⟨?_,got.2.1⟩
    have i27:=i.isLt
    change Central.Classification.SeventeenCentral.SourceRods.row (packet k e w) _=_
    have t' : (packet k e w).single=true:=rfl
    have e' : (packet k e w).ear=e:=rfl
    simp only [Central.Classification.SeventeenCentral.SourceRods.row,ite_eq_right low,ite_eq_left i27,t',e',ite_true,cut_read]
    change {Central.Classification.SeventeenCentral.SourceRods.shellAt s.val,Central.Classification.SeventeenCentral.SourceRods.shellAt (s.val+1),
      Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (w.getD (((s.val+10-e.val)%10+1)%10) 0)}=_
    rw [←got.2.2];exact got.1.symm

theorem source_order : ∀ i : Fin 12,facePosition.get i=i := by native_decide

theorem row_center (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (w : List Int) (i : Fin 12) :
    Central.Classification.SeventeenCentral.SourceRods.row (packet k e w) ⟨27+i.val,by have z:=i.isLt;omega⟩=
    (Central.Classification.SeventeenCentral.Network.faceAt k (facePosition.get i)).image Central.Classification.SeventeenCentral.Annular.inner := by
  rw [source_order]
  have a : ¬27+i.val<17:=by omega
  have b : ¬27+i.val<27:=by omega
  simp only [Central.Classification.SeventeenCentral.SourceRods.row,a,b,ite_false,packet,Nat.add_sub_cancel_left,Central.Classification.SeventeenCentral.Network.faceAt,Central.Classification.SeventeenCentral.Network.wordAt]
  apply Finset.image_congr;intro v _
  exact (by decide : ∀ v : Fin 12,Central.Classification.SeventeenCentral.SourceRods.site (17+v.val)=Central.Classification.SeventeenCentral.Annular.inner v) v

end
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
