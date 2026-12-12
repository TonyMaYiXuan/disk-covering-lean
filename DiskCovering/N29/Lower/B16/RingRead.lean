module

public import DiskCovering.N29.Lower.B16.RingTour
meta import DiskCovering.N29.Lower.B16.RingTour

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Basic (length)
open Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Fin.NatCast
open scoped BigOperators Classical
noncomputable section

def ports (T : Frame) (s : O) := Finset.univ.filter (fun i : O => ∃ j,T.port j=s+i)
def «prefix» (U : Finset O) (m : ℕ) : ℕ := ∑ i∈Finset.range m,if (i:O)∈U then 1 else 0
def axis (a : S) (f : Bool) (k : ℕ) : S := if f then a-(k:S) else a+(k:S)
def edge (a : S) (f : Bool) (k : ℕ) : S := if f then a-(k:S)-1 else a+(k:S)

private theorem read_next (T : Frame) (s : O) (m : ℕ) :
    read T s (m+1)=read T s m++token T (s+(m:O)+1) := rfl

private theorem extend (T : Frame) (s : O) (m n : ℕ) : ∃ t,read T s (m+n)=read T s m++t := by
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨t,eq⟩ := ih
    exact ⟨t++token T (s+((m+n:ℕ):O)+1),by rw [Nat.add_succ,read_next,eq,List.append_assoc]⟩

private theorem tally (T : Frame) (s : O) (m : ℕ) :
    (read T (s-1) m).length=«prefix» (ports T s) m := by
  induction m with
  | zero => simp [read,Residual.Bridge.Receiver.BridgeLeaf.Trace.readSlots,«prefix»]
  | succ n ih =>
    have idx : s-1+(n:O)+1=s+(n:O) := by abel
    rw [read_next,List.length_append,ih,idx]
    unfold «prefix»
    rw [Finset.sum_range_succ]
    by_cases hit : ∃ j,T.port j=s+(n:O)
    · simp [token,ports,hit]
    · simp [token,ports,hit]

private theorem startIndex (s i : O) : s-1+Fin.ofNat 16 (i.val+1)=s+i ∧ s-1+(i.val:O)+1=s+i := by
  revert s i;decide +kernel

private theorem tourPrefix : ∀ a f (m : Fin 10),
    Residual.Bridge.Receiver.BridgeLeaf.Trace.travel (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell a) ((Residual.Twelve.Receiver.BridgeLeaf.ringTour a f).take m.val)=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (axis a f m.val)) := by
  native_decide
private theorem tourToken : ∀ a f (m : Fin 9),
    (Residual.Twelve.Receiver.BridgeLeaf.ringTour a f)[m.val]?=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (edge a f m.val)) := by native_decide

/-- Starting at any chosen original owner gives every source row explicitly.
The mark set and the handedness are common to all 16 SOOs and all nine SSOs. -/
structure Readout (T : Frame) (s : O) where
  flip : Bool
  side : ∀ i : O,T.side (s+i)=axis (T.side (s-1)) flip («prefix» (ports T s) (i.val+1))
  port : ∀ (i : O) (j : S),T.port j=s+i →
    j=edge (T.side (s-1)) flip («prefix» (ports T s) i.val)
  size : (ports T s).card=9

theorem readout (T : Frame) (bal : Local T) (s : O) : Nonempty (Readout T s) := by
  let a := T.side (s-1)
  obtain ⟨f,hf⟩ := tour T bal (s-1)
  have len : (Residual.Twelve.Receiver.BridgeLeaf.ringTour a f).length=9 := by simp [Residual.Twelve.Receiver.BridgeLeaf.ringTour]
  have shellInj : Function.Injective Residual.Bridge.Receiver.BridgeLeaf.Trace.shell := by decide
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i
    let l := read T (s-1) (i.val+1)
    obtain ⟨post,eq⟩ := extend T (s-1) (i.val+1) (16-(i.val+1))
    rw [show i.val+1+(16-(i.val+1))=16 by omega,hf] at eq
    have part : Residual.Twelve.Receiver.BridgeLeaf.ringTour a f=l++post := eq
    have size : l.length<10 := by have h:=congrArg List.length part;rw [len,List.length_append] at h;omega
    have paid := tourPrefix a f ⟨l.length,size⟩
    rw [show (Residual.Twelve.Receiver.BridgeLeaf.ringTour a f).take l.length=l by simp [part]] at paid
    have course := walk T bal (s-1) (i.val+1)
    rw [(startIndex s i).1] at course
    simpa only [l,tally] using shellInj (Option.some.inj (course.symm.trans paid))
  · intro i j hit
    let l := read T (s-1) i.val
    obtain ⟨post,eq⟩ := extend T (s-1) (i.val+1) (16-(i.val+1))
    rw [show i.val+1+(16-(i.val+1))=16 by omega,hf,read_next,(startIndex s i).2,←hit,atPort] at eq
    have part : Residual.Twelve.Receiver.BridgeLeaf.ringTour a f=(l++[Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j])++post := eq
    have size : l.length<9 := by have h:=congrArg List.length part;simp only [len,List.length_append,List.length_singleton] at h;omega
    have h := tourToken a f ⟨l.length,size⟩
    have p : (Residual.Twelve.Receiver.BridgeLeaf.ringTour a f)[l.length]?=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j) := by simp [part,List.append_assoc]
    simpa only [l,tally] using shellInj (Option.some.inj (p.symm.trans h))
  · have setEq : ports T s=Finset.univ.image (fun j => T.port j-s) := by
      ext i;simp only [ports,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · rintro ⟨j,eq⟩;exact ⟨j,by rw [eq];abel⟩
      · rintro ⟨j,eq⟩;exact ⟨j,by rw [←eq];abel⟩
    have inj : Function.Injective (fun j => T.port j-s) := fun _ _ h => T.distinct (by simpa only [sub_add_cancel] using congrArg (fun i : O => i+s) h)
    rw [setEq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
