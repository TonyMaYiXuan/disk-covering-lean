module

public import DiskCovering.N29.Lower.B17.K10.FanHistogram
meta import DiskCovering.N29.Lower.B17.K10.FanHistogram
public import DiskCovering.N29.Lower.B17.Unit22Domain

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

structure EarOffset (S : Finset Slot) (F : Central.Classification.SeventeenCentral.Annular.Frame) (C : Central.Classification.SeventeenCentral.Annular.Course S F) where
  origin : Slot
  marked : Central.Classification.SeventeenCentral.Annular.ShellSlot
  off : Nat
  sole : S={origin}
  first : holds C marked (origin-C.start)
  second : holds C marked (tip origin-C.start)
  anchor : (origin-C.start).val=Central.Classification.SeventeenCentral.Annular.cuts C marked.val+off
  limit : off<paidRun C marked
  gaps : ∀ j,Central.Classification.SeventeenCentral.Annular.run C j=paidRun C j+(if j=marked then 1 else 0)

/-- The unique genuine ear and its removed raw tip belong to a single
physical sector. The start of the cumulative chart is an actual seam and
can never be the removed tip. This pins down the negative source offset. -/
theorem ear_offset (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (one : (origins D hb).card=1) :
    Nonempty (EarOffset (origins D hb) C.frame C.cumulative) := by
  let V:=C.cumulative;let s:=V.start
  obtain ⟨e,eq⟩:=Finset.card_eq_one.mp one
  have seam : C.frame.port (Central.Classification.SeventeenCentral.Annular.seamID V 9)=s := by
    have h:=C.same_port 9
    change C.frame.port (Central.Classification.SeventeenCentral.Annular.seamID V 9)=s+(Central.Classification.SeventeenCentral.Annular.cuts V 10:Slot) at h
    have last : Central.Classification.SeventeenCentral.Annular.cuts V 10 = 17 := C.endpoints.2
    rw [last,show ((17 : ℕ) : Slot)=0 by decide,add_zero] at h
    exact h
  have em : e∈origins D hb:=eq.symm ▸ Finset.mem_singleton_self _
  have ne : s≠tip e:=seam ▸ C.tip e em (Central.Classification.SeventeenCentral.Annular.seamID V 9)
  let i:=e-s;let t:=tip e-s
  have succ : t.val=i.val+1:=(by native_decide : ∀ e s : Slot,s≠tip e → (tip e-s).val=(e-s).val+1) e s ne
  obtain ⟨j,hi,only⟩:=C.segments i
  obtain ⟨j',ht,_⟩:=C.segments t
  have f:=C.same_fan j i hi.1 hi.2
  have g:=C.same_fan j' t ht.1 ht.2
  have si : s+i=e:=by dsimp [i];abel
  have st : s+t=tip e:=by dsimp [t];abel
  change Central.Classification.SeventeenCentral.Annular.side (origins D hb) C.frame (s+i)=Central.Classification.SeventeenCentral.Annular.cell V j at f
  change Central.Classification.SeventeenCentral.Annular.side (origins D hb) C.frame (s+t)=Central.Classification.SeventeenCentral.Annular.cell V j' at g
  rw [si,Central.Classification.SeventeenCentral.Annular.side] at f
  rw [st,Central.Classification.SeventeenCentral.Annular.side] at g
  have same : Central.Classification.SeventeenCentral.Annular.source (origins D hb) (tip e)=Central.Classification.SeventeenCentral.Annular.source (origins D hb) e := by
    rw [eq]
    exact (by native_decide : ∀ e : Slot,Central.Classification.SeventeenCentral.Annular.source {e} (tip e)=Central.Classification.SeventeenCentral.Annular.source {e} e) e
  rw [same] at g
  have jj : j'=j:=Central.Classification.SeventeenCentral.Annular.cell_injective V (g.symm.trans f)
  subst j'
  let k:=i.val-Central.Classification.SeventeenCentral.Annular.cuts V j.val
  have raw := (Central.Classification.SeventeenCentral.Annular.bounds V).2.2 j
  have action := one_correction V e eq j
  have isTip : holds V j t:=ht
  rw [ite_eq_left isTip] at action
  have lim : k<paidRun V j:=by
    have below : t.val<Central.Classification.SeventeenCentral.Annular.cuts V (j.val+1):=ht.2
    have above : Central.Classification.SeventeenCentral.Annular.cuts V j.val≤ i.val:=hi.1
    dsimp only [k];omega
  have anchor : i.val = Central.Classification.SeventeenCentral.Annular.cuts V j.val + k := by
    have lo : Central.Classification.SeventeenCentral.Annular.cuts V j.val ≤ i.val := hi.1
    dsimp only [k]
    omega
  refine ⟨⟨e,j,k,eq,hi,ht,anchor,lim,?_⟩⟩
  intro u
  have iff : holds V u t ↔ u=j:=by
    obtain ⟨c,_,uniq⟩:=C.segments t
    exact ⟨fun h=>(uniq _ h).trans (uniq _ ht).symm,fun a=>a.symm ▸ ht⟩
  simpa only [show tip e-V.start=t from rfl,iff] using one_correction V e eq u

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical BigOperators Fin.NatCast Fin.IntCast
noncomputable section
variable {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame} {C : Central.Classification.SeventeenCentral.Annular.Course S F}

/-- The original shell immediately outside the jumping SOO becomes shell
zero. The remaining nine shell labels follow the unique actual shell tour. -/
def counts (E : EarOffset S F C) := List.ofFn (fun j : Central.Classification.SeventeenCentral.Annular.ShellSlot=>paidRun C (E.marked+j))
def word (E : EarOffset S F C) := DiskCovering.N29.Lower.B17.B17Unit22.earWord (counts E) E.off

theorem source_member (E : EarOffset S F C) (short : ∀ j,paidRun C j≤3) : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words := by
  apply (DiskCovering.N29.Lower.B17.B17Unit22.mem_words (word E)).mpr
  refine ⟨counts E,E.off,by simp [counts],?_,?_,?_,rfl⟩
  · intro a ha
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ha
    exact short _
  · have total:=total_steps C
    have one : S.card=1:=by rw [E.sole];simp
    have shifted:=Equiv.sum_comp (Equiv.addLeft E.marked) (paidRun C)
    change (∑ i : Central.Classification.SeventeenCentral.Annular.ShellSlot,paidRun C (E.marked+i))=∑ i,paidRun C i at shifted
    rw [counts,List.sum_ofFn,shifted];omega
  · simpa [counts,List.ofFn_succ] using E.limit

def wire (E : EarOffset S F C) : Nat→Int
  | 0=>-(E.off:Int)
  | i+1=>wire E i+(Central.Classification.SeventeenCentral.Annular.run C (E.marked+(i:Central.Classification.SeventeenCentral.Annular.ShellSlot)):Int)

def ringStart (C : Central.Classification.SeventeenCentral.Annular.Course S F) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Slot:=C.start+(Central.Classification.SeventeenCentral.Annular.cuts C j.val:Slot)

theorem next_position (C : Central.Classification.SeventeenCentral.Annular.Course S F) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    ringStart C (j+1)=ringStart C j+(Central.Classification.SeventeenCentral.Annular.run C j:Slot) := by
  have eq := (Central.Classification.SeventeenCentral.Annular.bounds C).2.2 j
  by_cases last : j.val=9
  · have q : j+1=0:=(by decide : ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,j.val=9 → j+1=0) j last
    have endEq : (17:Nat)=Central.Classification.SeventeenCentral.Annular.cuts C j.val+Central.Classification.SeventeenCentral.Annular.run C j := by
      rwa [show j.val+1=10 by omega,(Central.Classification.SeventeenCentral.Annular.bounds C).2.1] at eq
    have cast := congrArg (fun k : ℕ=>(k:Slot)) endEq
    simp only [Nat.cast_add,show ((17:ℕ):Slot)=0 by decide] at cast
    simp only [ringStart,q,Fin.val_zero,(Central.Classification.SeventeenCentral.Annular.bounds C).1,Nat.cast_zero,add_zero,add_assoc,←cast]
  · have q : (j+1).val=j.val+1:=(by decide : ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,j.val≠9 → (j+1).val=j.val+1) j last
    simp only [ringStart,q,eq,Nat.cast_add,add_assoc]

open scoped Fin.CommRing in
/-- Source signed cuts are identified modulo seventeen with the actual seam
owners on the original ring, including the negative initial offset. -/
theorem actual_wire (E : EarOffset S F C) (i : Nat) :
    E.origin+(wire E i:Slot)=ringStart C (E.marked+(i:Central.Classification.SeventeenCentral.Annular.ShellSlot)) := by
  induction i with
  | zero=>
    have h:=congrArg (fun k : ℕ=>(k:Slot)) E.anchor
    change ((E.origin-C.start).val:Slot)=((Central.Classification.SeventeenCentral.Annular.cuts C E.marked.val+E.off:Nat):Slot) at h
    simp only [Fin.cast_val_eq_self,Nat.cast_add] at h
    simp only [wire,Nat.cast_zero,add_zero,Int.cast_neg,Int.cast_natCast,ringStart]
    rw [show E.origin=C.start+(E.origin-C.start) by abel,h];abel
  | succ i ih=>
    rw [wire,Int.cast_add,Int.cast_natCast,←add_assoc,ih,Nat.cast_succ,←add_assoc,next_position]

theorem raw_differences (E : EarOffset S F C) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    wire E (i.val+1)-wire E i.val=paidRun C (E.marked+i)+(if i=0 then 1 else 0 : Int) := by
  have eq:=(E.gaps (E.marked+i))
  have proper : E.marked+i=E.marked ↔ i=0:=by simp
  simp only [wire,Fin.cast_val_eq_self,eq,proper,Nat.cast_add]
  split <;> simp_all

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
