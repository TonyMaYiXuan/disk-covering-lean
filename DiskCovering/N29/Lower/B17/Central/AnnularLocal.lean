module

public import DiskCovering.N29.Lower.B17.Central.AnnularClips
meta import DiskCovering.N29.Lower.B17.Central.AnnularClips

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
def spoke (i : Slot) (x : ShellSlot) : Finset (Fin 29):={o i,sh x}

private theorem outer_mem (S : Finset Slot) (F : Frame) (i k : Slot) (x : ShellSlot) :
    spoke k x⊆outer S F i ↔ hasSide S i k ∧ F.side (source S i)=x := by
  have own (j l : Slot) : o j=o l ↔ j=l:=(by decide : ∀ a b : Slot,o a=o b ↔ a=b) j l
  have shell (j l : ShellSlot) : sh j=sh l ↔ j=l:=(by decide : ∀ a b : ShellSlot,sh a=sh b ↔ a=b) j l
  have ne (j : Slot) (l : ShellSlot) : o j≠sh l:=(by decide : ∀ a : Slot,∀ b : ShellSlot,o a≠sh b) j l
  by_cases ear : i∈S
  · simp [spoke,outer,hasSide,ear,Finset.insert_subset_iff,Finset.singleton_subset_iff,ne]
  by_cases tip : i-1∈S <;>
    simp [spoke,outer,low,ear,tip,hasSide,source,K11.Classification.SeventeenEleven.Ear.Many.ends,Finset.insert_subset_iff,Finset.singleton_subset_iff,
      ne,fun a b=>(ne b a).symm,own,shell,eq_comm]

private theorem seam_mem (F : Frame) (k : Slot) (x j : ShellSlot) :
    spoke k x⊆seam F j ↔ F.port j=k ∧ (x=j ∨ x=j+1) := by
  have shape : ∀ k l : Slot,∀ x j : ShellSlot,spoke k x⊆({sh j,sh (j+1),o l}:Finset (Fin 29)) ↔ l=k ∧ (x=j ∨ x=j+1) := by native_decide
  exact shape _ _ _ _

private theorem core_mem (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (l : Fin 12) (i : Slot) (x : ShellSlot) :
    ¬spoke i x⊆core k p l := by
  intro sub
  obtain ⟨v,_,eq⟩:=Finset.mem_image.mp (sub (Finset.mem_insert_self _ _))
  exact (by decide : ∀ a : Fin 12,∀ b : Slot,inner a≠o b) _ _ eq

private theorem split_count (g : Fin 39→Prop) [DecidablePred g] :
    (Finset.univ.filter g).card=
    (∑ i : Fin 17,if g ⟨i.val,by omega⟩ then 1 else 0)+
    (∑ i : Fin 10,if g ⟨17+i.val,by omega⟩ then 1 else 0)+
    ∑ i : Fin 12,if g ⟨27+i.val,by omega⟩ then 1 else 0 := by
  rw [Finset.card_filter]
  change (∑ j : Fin (17+(10+12)),if g j then 1 else 0)=_
  rw [Fin.sum_univ_add]
  rw [Fin.sum_univ_add (a:=10) (b:=12)]
  simp [Fin.castAdd,Fin.natAdd,←Nat.add_assoc]
  rfl

def fiber (F : Frame) (k : Slot) := Finset.univ.filter (fun j=>F.port j=k)
def degree (A : Finset ShellSlot) (x : ShellSlot) := ∑ j : ShellSlot,if j∈A ∧ (x=j ∨ x=j+1) then 1 else 0
def bits (u v x : ShellSlot) : Nat := (if u=x then 1 else 0)+(if v=x then 1 else 0)
def side (S : Finset Slot) (F : Frame) (i : Slot) := F.side (source S i)

private theorem local_count (S : Finset Slot) (hi : S.card≤2) (cl : clean S) (F : Frame)
    (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (i : Slot) (x : ShellSlot) :
    (Finset.univ.filter (fun j=>spoke i x⊆rows S F k p j)).card=
    (if i∈K11.Classification.SeventeenEleven.Ear.Many.kept S then bits (side S F (i-1)) (side S F i) x else 0)+degree (fiber F i) x := by
  rw [split_count]
  have out (j : Slot) : rows S F k p ⟨j.val,by omega⟩=outer S F j := by simp [rows,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.select,j.isLt]
  have middle (j : ShellSlot) : rows S F k p ⟨17+j.val,by omega⟩=seam F j := by
    simp [rows,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.select,show ¬17+j.val<17 by omega,show 17+j.val<27 by omega]
  have inside (j : Fin 12) : rows S F k p ⟨27+j.val,by omega⟩=core k p j := by
    simp [rows,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.select,show ¬27+j.val<17 by omega,show ¬27+j.val<27 by omega]
  simp only [out,middle,inside,outer_mem,seam_mem,core_mem,ite_false,Finset.sum_const_zero,add_zero,
    owner_selection S hi cl,degree,fiber,Finset.mem_filter,Finset.mem_univ,true_and,bits,side]
  rfl

def Balanced (S : Finset Slot) (F : Frame) : Prop := ∀ i x,
  let v:=degree (fiber F i) x+bits (side S F (i-1)) (side S F i) x
  v=0 ∨ v=2

theorem balance (S : Finset Slot) (hi : S.card≤2) (cl : clean S) (F : Frame)
    (no : ∀ a∈S,∀ j,F.port j≠tip a) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (cnt : Counted S F k p) : Balanced S F := by
  intro i x
  have h:=cnt i x;change (Finset.univ.filter (fun j=>spoke i x⊆rows S F k p j)).card=0 ∨
    (Finset.univ.filter (fun j=>spoke i x⊆rows S F k p j)).card=2 at h
  rw [local_count S hi cl] at h
  by_cases m : i∈K11.Classification.SeventeenEleven.Ear.Many.kept S
  · simpa only [ite_eq_left m,add_comm] using h
  · have origin : i∈S.image tip:=by simpa [K11.Classification.SeventeenEleven.Ear.Many.kept] using m
    obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp origin
    have before:=(clip_lookup S (listed hi) cl (tip a))
    rw [ite_eq_right m] at before
    have empty : fiber F (tip a)=∅:=by ext j;simp [fiber,no a am j]
    have id : side S F (tip a-1)=side S F (tip a):=congrArg F.side before.2
    by_cases hit : side S F (tip a)=x <;> simp [degree,empty,bits,id,hit]

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
