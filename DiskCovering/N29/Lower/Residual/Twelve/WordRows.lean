module

public import DiskCovering.N29.Lower.Residual.Twelve.Word
meta import DiskCovering.N29.Lower.Residual.Twelve.Word

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot nextOwner)
open DiskCovering.N29.Lower.Classification
open scoped Classical Fin.NatCast
noncomputable section

def rimSide (j : Fin 9) (k : Slot) : Finset Bridge.Receiver.BridgeLeaf.Window.Site :=
  {Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j),Bridge.Receiver.BridgeLeaf.Window.outer k,Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner k)}
def shellEdge (j : Fin 9) (k : Slot) : Finset Bridge.Receiver.BridgeLeaf.Window.Site :=
  {Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j),Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (j+1)),Bridge.Receiver.BridgeLeaf.Window.outer k}

/-- The external face records as produced by the original marked-word
source, with the observed rim origin and the actual shell orientation. -/
def wordRows (g : Fin 9→ℕ) (flip : Bool) (start : Slot) : Bridge.Receiver.BridgeLeaf.Window.Rows :=
  (Finset.univ.image (fun j : Fin 9 => shellEdge (edgeIndex flip j) (start+(before g (j.val+1):Slot)))) ∪
    Finset.univ.biUnion (fun j : Fin 9 => (Finset.univ.filter (fun t : Slot => t.val<g j)).image
      (fun t => rimSide (shellIndex flip j) (start+(before g j.val:Slot)+t)))

theorem readback {T : Frame} (U : Word T) : rows T=wordRows U.g U.flip U.start := by
  have shellAll := (by decide : ∀ f : Bool,∀ k : Fin 9,∃ j,shellIndex f j=k) U.flip
  have edgeAll := (by decide : ∀ f : Bool,∀ k : Fin 9,∃ j,edgeIndex f j=k) U.flip
  ext v
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    rcases a with i|k
    · obtain ⟨j,matchIdx⟩ := shellAll (T.side i)
      obtain ⟨t,small,location⟩ := (U.sides j i).mp matchIdx.symm
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩,by rw [location,matchIdx]; rfl⟩⟩)
    · obtain ⟨j,rfl⟩ := edgeAll k
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [←U.support j]; rfl⟩)
  · intro h
    rcases Finset.mem_union.mp h with s|s
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp s
      exact Finset.mem_image.mpr ⟨.inr (edgeIndex U.flip j),Finset.mem_univ _,by rw [←U.support j]; rfl⟩
    · obtain ⟨j,_,m⟩ := Finset.mem_biUnion.mp s
      obtain ⟨t,ts,rfl⟩ := Finset.mem_image.mp m
      let i := U.start+(before U.g j.val:Slot)+t
      have label : T.side i=shellIndex U.flip j := (U.sides j i).mpr ⟨t,(Finset.mem_filter.mp ts).2,rfl⟩
      exact Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,by change rimSide (T.side i) i=_; rw [label]⟩

def admissible (g : Fin 9→ℕ) : Bool :=
  decide (∃ flip : Bool,∃ start : Slot,Bridge.Receiver.BridgeLeaf.Window.Floyd.check (wordRows g flip start)=true)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}

theorem sound (W : Worded D Q hb P hs) : admissible W.word.g=true := by
  apply decide_eq_true
  exact ⟨W.word.flip,W.word.start,(readback W.word) ▸ W.toObserved.turns⟩

/-- A selectable repeated-support word from the original 19,340-word
family. The universal short-rod checker fails at every physical phase
and either shell orientation. -/
def sample : Fin 9→ℕ := ![0,1,2,2,3,1,2,3,3]
theorem sample_excluded : admissible sample=false := by native_decide

theorem different_sample (W : Worded D Q hb P hs) : W.word.g≠sample := by
  intro h
  have yes := sound W
  rw [h,sample_excluded] at yes
  contradiction

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
