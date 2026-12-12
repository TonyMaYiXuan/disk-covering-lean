module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchRods
meta import DiskCovering.N29.Lower.Residual.Twelve.PatchRods

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
open DiskCovering.N29.Lower.Residual.Receiver (edges shell)
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical Fin.NatCast
noncomputable section

/-- This is the owner-indexed positive multiplicity used by ear_ring.annulus.
The previous stage's nine-entry shell-indexed gap word has different indices. -/
def multiplicity (T : Frame) (i : Slot) : ℕ := 1+(selected T i).card
def cursor (w : Slot→ℕ) (m : ℕ) : ℕ := ∑ i∈Finset.range m,(w (i:Slot)-1)
def vertexAt (v : S) (f : Bool) (m : ℕ) : S := if f then v-(m:S) else v+(m:S)
def edgeAt (v : S) (f : Bool) (m : ℕ) : S := if f then v-(m:S)-1 else v+(m:S)

private theorem prefix_append (p : Slot) (s : Slot→List Bridge.Receiver.BridgeLeaf.Trace.Small) (i n : ℕ) :
    ∃ t,Bridge.Receiver.BridgeLeaf.Trace.readSlots p s (i+n)=Bridge.Receiver.BridgeLeaf.Trace.readSlots p s i++t := by
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨t,eq⟩ := ih
    exact ⟨t++s (p+Fin.ofNat 17 (i+n)+1),by rw [Nat.add_succ,Bridge.Receiver.BridgeLeaf.Trace.readSlots,eq,List.append_assoc]⟩

private theorem start_slot : ∀ i : Slot,16+Fin.ofNat 17 i.val+1=i ∧ 16+Fin.ofNat 17 (i.val+1)=i := by decide

private theorem turn_prefix : ∀ v f (m : Fin 10),
    Bridge.Receiver.BridgeLeaf.Trace.travel (Bridge.Receiver.BridgeLeaf.Trace.shell v) ((ringTour v f).take m.val)=some (Bridge.Receiver.BridgeLeaf.Trace.shell (vertexAt v f m.val)) := by
  native_decide
private theorem turn_token : ∀ v f (m : Fin 9),
    (ringTour v f)[m.val]?=some (Bridge.Receiver.BridgeLeaf.Trace.shell (edgeAt v f m.val)) := by native_decide
private theorem turn_nonleaf : ∀ v f,9∉ringTour v f := by decide

/-- A single original nine-shell tour gives the exact 17 physical SOO indices
and, for each consecutive SSO token, the two participating shell vertices.
The origin and handedness are shared across all 26 rows. -/
structure OwnerRead (T : Frame) where
  origin : S
  flip : Bool
  sum : ∑ i,multiplicity T i=26
  count : cursor (multiplicity T) 17=9
  sides : ∀ i : Slot,T.side i=vertexAt origin flip (cursor (multiplicity T) (i.val+1))
  edges : ∀ i : Slot,∀ j : ℕ,j<multiplicity T i-1 →
    T.support (edgeAt origin flip (cursor (multiplicity T) i.val+j))=i

private theorem slice {T : Frame} (s : Replay T) (i : Slot) :
    ∃ after,Bridge.Receiver.BridgeLeaf.Trace.readSlots 16 s.word 17=Bridge.Receiver.BridgeLeaf.Trace.readSlots 16 s.word i.val++s.word i++after := by
  obtain ⟨after,eq⟩ := prefix_append 16 s.word (i.val+1) (17-(i.val+1))
  rw [show i.val+1+(17-(i.val+1))=17 by omega] at eq
  rw [show Bridge.Receiver.BridgeLeaf.Trace.readSlots 16 s.word (i.val+1)=Bridge.Receiver.BridgeLeaf.Trace.readSlots 16 s.word i.val++s.word i by
    rw [Bridge.Receiver.BridgeLeaf.Trace.readSlots,(start_slot i).1]] at eq
  exact ⟨after,by simpa only [List.append_assoc] using eq⟩

private theorem zero_count {T : Frame} (s : Replay T) (i : Slot) : (s.word i).count 9=0 := by
  obtain ⟨f,eq⟩ := s.full 16
  obtain ⟨after,sub⟩ := slice s i
  have empty := turn_nonleaf (T.side 16) f
  rw [←eq,sub] at empty
  have ne : 9∉s.word i := by intro h;exact empty (by simp [h])
  simpa using List.count_eq_zero.mpr ne

private theorem word_length {T : Frame} (s : Replay T) (i : Slot) :
    (s.word i).length=(selected T i).card := by
  have h := Bridge.Receiver.BridgeLeaf.Trace.counted (s.word i)
  have split (a : Bridge.Receiver.BridgeLeaf.Trace.Small→ℕ) : (∑ e,a e)=(∑ j : S,a (Bridge.Receiver.BridgeLeaf.Trace.shell j))+a 9 := by
    exact Fin.sum_univ_castSucc a
  rw [←h,split,zero_count,add_zero]
  simp_rw [s.supply]
  rw [←Finset.sum_filter]
  simp [selected]

private theorem read_length {T : Frame} (s : Replay T) (m : ℕ) :
    (Bridge.Receiver.BridgeLeaf.Trace.readSlots 16 s.word m).length=cursor (multiplicity T) m := by
  induction m with
  | zero => simp [Bridge.Receiver.BridgeLeaf.Trace.readSlots,cursor]
  | succ m ih =>
    have idx : (16:Slot)+Fin.ofNat 17 m+1=(m:Slot) := by
      have h : (16:Slot)+1=0 := by decide
      calc 16+Fin.ofNat 17 m+1=(16+1)+Fin.ofNat 17 m := by abel
           _ = _ := by rw [h,zero_add]; rfl
    simp only [Bridge.Receiver.BridgeLeaf.Trace.readSlots,List.length_append,ih,idx,word_length,cursor,Finset.sum_range_succ,
      multiplicity,Nat.add_sub_cancel_left]

theorem read_owners {T : Frame} (s : Replay T) : Nonempty (OwnerRead T) := by
  let a := T.side 16
  obtain ⟨f,eq⟩ := s.full 16
  have tour : (ringTour a f).length=9 := by simp [ringTour]
  have total : cursor (multiplicity T) 17=9 := by rw [←read_length s,eq];exact tour
  have mass : (∑ i,multiplicity T i)=26 := by
    have partition := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
      (f:=T.support) (fun i _ => Finset.mem_univ _)
    have j : (∑ i,(selected T i).card)=9 := by simpa [selected] using partition.symm
    simp [multiplicity,Finset.sum_add_distrib,j]
  refine ⟨⟨a,f,mass,total,fun i => ?_,fun i j lt => ?_⟩⟩
  · let l := Bridge.Receiver.BridgeLeaf.Trace.readSlots 16 s.word (i.val+1)
    obtain ⟨post,h⟩ := prefix_append 16 s.word (i.val+1) (17-(i.val+1))
    rw [show i.val+1+(17-(i.val+1))=17 by omega,eq] at h
    have part : ringTour a f=l++post := h
    have bound : l.length<10 := by have := congrArg List.length part; simp only [tour,List.length_append] at this; omega
    have take : (ringTour a f).take l.length=l := by simp [part]
    have course := turn_prefix a f ⟨l.length,bound⟩
    simp only [take] at course
    have path := Bridge.Receiver.BridgeLeaf.Trace.read_end 16 s.word (fun k => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k)) s.path (i.val+1)
    rw [(start_slot i).2] at path
    have both : Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i)=Bridge.Receiver.BridgeLeaf.Trace.shell (vertexAt a f l.length) := Option.some.inj (path.symm.trans course)
    have inj : Function.Injective Bridge.Receiver.BridgeLeaf.Trace.shell := by decide
    simpa only [l,read_length] using inj both
  · let l := Bridge.Receiver.BridgeLeaf.Trace.readSlots 16 s.word i.val
    obtain ⟨post,hit⟩ := slice s i
    have part : ringTour a f=l++s.word i++post := eq.symm.trans hit
    have count : j<(s.word i).length := by simpa [word_length,multiplicity] using lt
    have top : l.length+j<9 := by
      have h := congrArg List.length part
      simp only [tour,List.length_append] at h
      omega
    obtain ⟨e,elem⟩ : ∃ e,(s.word i)[j]?=some e := ⟨(s.word i)[j],by simp [count]⟩
    have inTour : (ringTour a f)[l.length+j]?=some e := by
      rw [part]
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega),
        show l.length+j-l.length=j by omega,List.getElem?_append_left count,elem]
    have pair := turn_token a f ⟨l.length+j,top⟩
    have same : e=Bridge.Receiver.BridgeLeaf.Trace.shell (edgeAt a f (l.length+j)) := Option.some.inj (inTour.symm.trans pair)
    have member : Bridge.Receiver.BridgeLeaf.Trace.shell (edgeAt a f (l.length+j))∈s.word i := same ▸ (List.mem_of_getElem? elem)
    have non : (s.word i).count (Bridge.Receiver.BridgeLeaf.Trace.shell (edgeAt a f (l.length+j)))≠0 :=
      fun h => (List.count_eq_zero.mp h) member
    rw [s.supply] at non
    simpa [l,read_length] using (show T.support (edgeAt a f (l.length+j))=i by
      by_contra ne; simp [ne] at non)

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
