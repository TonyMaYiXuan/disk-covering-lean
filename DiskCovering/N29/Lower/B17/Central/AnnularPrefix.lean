module

public import DiskCovering.N29.Lower.B17.Central.AnnularTour
meta import DiskCovering.N29.Lower.B17.Central.AnnularTour

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def readSlots (start : Slot) (word : Slot→List ShellSlot) : Nat→List ShellSlot
  | 0=>[]
  | n+1=>readSlots start word n++word (start+(n:Slot)+1)

theorem read_end {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (s : Slot) (n : Nat) :
    travel (side S F s) (readSlots s T.word n)=some (side S F (s+(n:Slot))) := by
  induction n with
  | zero=>simp [readSlots,travel]
  | succ n ih=>
    rw [readSlots,travel_append,ih]
    have pred : s+(n:Slot)+1-1=s+(n:Slot):=by abel
    have path := T.path (s+(n:Slot)+1)
    rw [pred] at path
    simpa only [Nat.cast_succ,add_assoc,Option.bind_some] using path

private theorem counts (w : Slot→List ShellSlot) (s : Slot) (n : Nat) (j : ShellSlot) :
    (readSlots s w n).count j=∑ i∈Finset.range n,(w (s+(i:Slot)+1)).count j := by
  induction n with
  | zero=>simp [readSlots]
  | succ n ih=>rw [readSlots,List.count_append,ih,Finset.sum_range_succ]

def spin (x : ShellSlot) (rev : Bool) (i : Nat) := if rev then x-(i:ShellSlot) else x+(i:ShellSlot)
def link (x : ShellSlot) (rev : Bool) (i : Nat) := if rev then x-1-(i:ShellSlot) else x+(i:ShellSlot)
def sequence (x : ShellSlot) (rev : Bool) := if rev then backward x 10 else forward x 10

theorem oriented {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (s : Slot) :
    ∃ rev : Bool,readSlots s T.word 17=sequence (side S F s) rev := by
  let l:=readSlots s T.word 17
  have each (j : ShellSlot) : l.count j=1 := by
    rw [show l=readSlots s T.word 17 from rfl,counts,←Fin.sum_univ_eq_sum_range (fun i : Nat=>(T.word (s+(i:Slot)+1)).count j) 17]
    have id (i : Slot) : (i.val:Slot)=i:=Fin.ext (by simp)
    simp only [id,T.count]
    calc
      _ = ∑ i : Slot,if F.port j=i+(s+1) then 1 else 0:=by
        apply Finset.sum_congr rfl;intro i _;congr 1;abel_nf
      _ = ∑ i : Slot,if F.port j=i then 1 else 0:=Equiv.sum_comp (Equiv.addRight (s+1)) (fun i=>if F.port j=i then (1:Nat) else 0)
      _ = _:=by simp
  have sumCount (v : List ShellSlot) : (∑ j : ShellSlot,v.count j)=v.length := by
    induction v with
    | nil=>simp
    | cons a v ih=>simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq,add_comm]
  have len : l.length=10:=by rw [←sumCount];simp [each]
  have chosen:=complete l Finset.univ (read_end T s 17) (fun j=>by simp [each])
  have all : ∀ u : ShellSlot,∀ l∈walks 10 u Finset.univ,l=sequence u false ∨ l=sequence u true:=by native_decide
  rw [len] at chosen
  rcases all (side S F s) _ chosen with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

def cursor {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (s : Slot) (n : Nat) := (readSlots s T.word n).length

theorem advance {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (s : Slot) (n : Nat) :
    cursor T s (n+1)=cursor T s n+(T.word (s+(n:Slot)+1)).length:=by simp [cursor,readSlots]

theorem monotone {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (s : Slot) : Monotone (cursor T s) :=
  monotone_nat_of_le_succ (fun i=>by rw [advance];omega)

theorem extend {S : Finset Slot} {F : Frame} (T : LocalReplay S F) (s : Slot) (i n : Nat) :
    ∃ l,readSlots s T.word (i+n)=readSlots s T.word i++l := by
  induction n with
  | zero=>exact ⟨[],by simp⟩
  | succ n ih=>
    obtain ⟨t,id⟩:=ih
    exact ⟨t++T.word (s+((i+n:Nat):Slot)+1),by rw [Nat.add_succ,readSlots,id,List.append_assoc]⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
