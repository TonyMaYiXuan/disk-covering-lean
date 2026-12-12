module

public import DiskCovering.N29.Lower.B16.RingFrames
public import DiskCovering.N29.Lower.Residual.Twelve.Tour

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Basic (length)
open Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped BigOperators Classical
noncomputable section

def token (T : Frame) (i : O) : List Residual.Bridge.Receiver.BridgeLeaf.Trace.Small :=
  if h : ∃ j,T.port j=i then [Residual.Bridge.Receiver.BridgeLeaf.Trace.shell h.choose] else []

theorem atPort (T : Frame) (j : S) : token T (T.port j)=[Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j] := by
  have h : ∃ u,T.port u=T.port j := ⟨j,rfl⟩
  rw [token,dite_eq_left h,T.distinct h.choose_spec]

private theorem incidence (T : Frame) (k : O) (j : S) :
    (token T k).count (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)=if T.port j=k then 1 else 0 := by
  by_cases h : ∃ u,T.port u=k
  · obtain ⟨u,rfl⟩ := h
    have ext : Function.Injective Residual.Bridge.Receiver.BridgeLeaf.Trace.shell :=
      fun _ _ eq => Fin.ext (congrArg (fun x : Residual.Bridge.Receiver.BridgeLeaf.Trace.Small => x.val) eq)
    by_cases same : u=j <;> simp_all [atPort,T.distinct.eq_iff,ext.eq_iff,eq_comm]
  · have none : T.port j≠k := fun eq => h ⟨j,eq⟩
    simp [token,h,none]

theorem walk_at (T : Frame) (bal : Local T) (k : O) :
    Residual.Bridge.Receiver.BridgeLeaf.Trace.travel (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (k-1))) (token T k)=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k)) := by
  by_cases hit : ∃ j,T.port j=k
  · obtain ⟨j,rfl⟩ := hit
    rw [atPort]
    have step : ∀ j : S,Residual.Bridge.Receiver.BridgeLeaf.Trace.travel (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j) [Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j]=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (j+1)) ∧
        Residual.Bridge.Receiver.BridgeLeaf.Trace.travel (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (j+1)) [Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j]=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j) := by decide +kernel
    rcases bal.2 j with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact (step j).1
    · exact (step j).2
  · rw [token,dite_eq_right hit,bal.1 k (fun j eq => hit ⟨j,eq⟩)];rfl

def read (T : Frame) (s : O) : ℕ→List Residual.Bridge.Receiver.BridgeLeaf.Trace.Small := Residual.Bridge.Receiver.BridgeLeaf.Trace.readSlots s (token T)

theorem walk (T : Frame) (h : Local T) (s : O) (m : ℕ) :
    Residual.Bridge.Receiver.BridgeLeaf.Trace.travel (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (T.side s)) (read T s m)=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (s+Fin.ofNat 16 m))) :=
  Residual.Bridge.Receiver.BridgeLeaf.Trace.read_end_of (by decide) s (token T) (fun i => Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i)) (walk_at T h) m

/-- Reading all original SSO faces in owner order traverses the whole shell exactly once. -/
theorem tour (T : Frame) (bal : Local T) (s : O) :
    ∃ flip,read T s 16=Residual.Twelve.Receiver.BridgeLeaf.ringTour (T.side s) flip := by
  have all (e : Residual.Bridge.Receiver.BridgeLeaf.Trace.Small) : (read T s 16).count e=Residual.Twelve.Receiver.BridgeLeaf.ringAllowance e := by
    rw [read, Residual.Bridge.Receiver.BridgeLeaf.Trace.read_count]
    rcases (by decide : ∀ e : Residual.Bridge.Receiver.BridgeLeaf.Trace.Small,e=9 ∨ ∃ j : S,e=Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j) e with rfl|⟨j,rfl⟩
    · have aux (i) : (token T i).count 9=0 := by
        unfold token
        split <;> simp [show ∀ j : S,Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j≠9 by decide]
      simp [aux,Residual.Twelve.Receiver.BridgeLeaf.ringAllowance]
    · have ne := (by decide : ∀ j : S,Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j≠9) j
      simp [incidence,Residual.Twelve.Receiver.BridgeLeaf.ringAllowance,ne]
  have length : (read T s 16).length=9 := by
    rw [←Residual.Bridge.Receiver.BridgeLeaf.Trace.counted];simp_rw [all];decide
  have done : Residual.Bridge.Receiver.BridgeLeaf.Trace.travel (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (T.side s)) (read T s 16)=some (Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (T.side s)) := by
    simpa only [Fin.ofNat_self,add_zero] using walk T bal s 16
  have mem := Residual.Bridge.Receiver.BridgeLeaf.Trace.complete (read T s 16) _ _ Residual.Twelve.Receiver.BridgeLeaf.ringAllowance done (fun e => (all e).le)
  rw [length] at mem
  have options := (Residual.Twelve.Receiver.BridgeLeaf.ring_tours (T.side s)) ▸ List.mem_toFinset.mpr mem
  rcases (show read T s 16=Residual.Twelve.Receiver.BridgeLeaf.ringTour (T.side s) false ∨ read T s 16=Residual.Twelve.Receiver.BridgeLeaf.ringTour (T.side s) true by simpa using options) with p|p
  · exact ⟨false,p⟩
  · exact ⟨true,p⟩

def multiplicity (T : Frame) (j : S) := (Finset.univ.filter (fun i : O => T.side i=j)).card

theorem positive (T : Frame) (bal : Local T) (j : S) : 0<multiplicity T j := by
  rw [multiplicity,Finset.card_pos]
  rcases bal.2 j with ⟨a,_⟩|⟨_,b⟩
  · exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  · exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩

theorem total (T : Frame) : (∑ j,multiplicity T j)=16 := by
  have card (j) : multiplicity T j=∑ i : O,if T.side i=j then 1 else 0 := by
    rw [multiplicity,←Finset.sum_filter];simp
  simp_rw [card]
  rw [Finset.sum_comm]
  simp

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
