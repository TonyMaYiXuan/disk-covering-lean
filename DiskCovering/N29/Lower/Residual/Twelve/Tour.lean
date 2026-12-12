module

public import DiskCovering.N29.Lower.Residual.Twelve.Walk
meta import DiskCovering.N29.Lower.Residual.Twelve.Walk

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot prevOwner)
open Geometry.Basic (length)
open scoped BigOperators Classical
noncomputable section

def ringAllowance (e : Bridge.Receiver.BridgeLeaf.Trace.Small) : ℕ := if e=9 then 0 else 1
def ringTour (i : Fin 9) (flip : Bool) : List Bridge.Receiver.BridgeLeaf.Trace.Small :=
  (List.finRange 9).map (fun t => Bridge.Receiver.BridgeLeaf.Trace.shell (if flip then i-t-1 else i+t))

theorem ring_tours : ∀ i : Fin 9,(Bridge.Receiver.BridgeLeaf.Trace.continuations 9 (Bridge.Receiver.BridgeLeaf.Trace.shell i) ringAllowance).toFinset=
    {ringTour i false,ringTour i true} := by native_decide

/-- At each original owner the ordered list of shell-edge transitions
joins the actual SOO sides. Its complete path, started at any original
rim slot, is a once-around walk of the nine shell edges in one of the
two orientations. -/
structure Replay (T : Frame) where
  word : Slot→List Bridge.Receiver.BridgeLeaf.Trace.Small
  path : ∀ k,Bridge.Receiver.BridgeLeaf.Trace.travel (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (prevOwner k))) (word k)=some (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k))
  supply : ∀ k j,(word k).count (Bridge.Receiver.BridgeLeaf.Trace.shell j)=if T.support j=k then 1 else 0
  full : ∀ start,∃ flip,Bridge.Receiver.BridgeLeaf.Trace.readSlots start word 17=ringTour (T.side start) flip

theorem replay (T : Frame) (H : Local T) (many : 8≤(Finset.univ.image T.support).card) : Nonempty (Replay T) := by
  have each (k : Slot) : ∃ l : List Bridge.Receiver.BridgeLeaf.Trace.Small,
      Bridge.Receiver.BridgeLeaf.Trace.travel (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (prevOwner k))) l=some (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k)) ∧
      (∀ j,l.count (Bridge.Receiver.BridgeLeaf.Trace.shell j)=(if T.support j=k then 1 else 0)) ∧ l.count 9=0 := by
    let A : Bridge.Receiver.BridgeLeaf.Trace.Frame := ⟨fun i => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i),T.support,0,0⟩
    have size : (selected T k).card≤2 := Bridge.Receiver.BridgeLeaf.Trace.fiber_le_two A many k
    simpa only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Bool.false_eq_true,ite_false] using
      Bridge.Receiver.BridgeLeaf.Trace.local_word (selected T k) size false _ _ (H k)
  choose W paid supp zero using each
  refine ⟨⟨W,paid,supp,fun start => ?_⟩⟩
  let l := Bridge.Receiver.BridgeLeaf.Trace.readSlots start W 17
  have inventory (e : Bridge.Receiver.BridgeLeaf.Trace.Small) : l.count e=ringAllowance e := by
    dsimp only [l]
    rw [Bridge.Receiver.BridgeLeaf.Trace.read_count]
    rcases (by decide : ∀ e : Bridge.Receiver.BridgeLeaf.Trace.Small,e=9 ∨ ∃ j : Fin 9,e=Bridge.Receiver.BridgeLeaf.Trace.shell j) e with rfl|⟨j,rfl⟩
    · simp [zero,ringAllowance]
    · have ne := (by decide : ∀ j : Fin 9,Bridge.Receiver.BridgeLeaf.Trace.shell j≠9) j
      simp [supp,ringAllowance,ne]
  have length : l.length=9 := by
    rw [←Bridge.Receiver.BridgeLeaf.Trace.counted]; simp_rw [inventory]; decide
  have done : Bridge.Receiver.BridgeLeaf.Trace.travel (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side start)) l=some (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side start)) := by
    simpa only [Fin.ofNat_self,add_zero] using
      Bridge.Receiver.BridgeLeaf.Trace.read_end start W (fun i => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i)) paid 17
  have mem := Bridge.Receiver.BridgeLeaf.Trace.complete l _ _ ringAllowance done (fun e => (inventory e).le)
  rw [length] at mem
  have inPair := (ring_tours (T.side start)) ▸ List.mem_toFinset.mpr mem
  rcases (show l=ringTour (T.side start) false ∨ l=ringTour (T.side start) true by simpa using inPair) with f|f
  · exact ⟨false,f⟩
  · exact ⟨true,f⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
