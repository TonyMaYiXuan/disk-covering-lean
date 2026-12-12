module

public import DiskCovering.N29.Lower.Residual.Twelve.Tour
public import DiskCovering.N29.Lower.Residual.Support17

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt ownerSlots rim17 six_consecutive steps)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

theorem count_sum (T : Frame) : ∑ j,sideCount T j=17 := by
  simp only [sideCount,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem fiveWindows : ∀ a : Slot,(Finset.univ.filter (fun i : Slot => steps a i≤4)).card=5 := by decide

theorem count_window (T : Frame) (Y : Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rows T)) (hc : covers n d r)
    (hu : r≤(Root.cap:ℝ)) (j : Fin 9) :
    ∃ a : Slot,(∀ k,T.side k=j → steps a k≤4) ∧ sideCount T j≤5 := by
  let x := Y.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j))
  obtain ⟨a,small⟩ := six_consecutive D hb hc hu x
  have mixed := (by decide : ∀ j : Fin 9,∀ k : Slot,Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j)≠Bridge.Receiver.BridgeLeaf.Window.outer k) j
  have bound (i : Slot) (h : T.side i=j) : steps a i≤4 := by
    have face := Y.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ (.inl i : Row)))
    change (vertices T (.inl i)).image Y.l∈D.labels.1 at face
    simp only [vertices,h,Finset.image_insert,Finset.image_singleton] at face
    have seen (k : Slot) (m : Y.l (Bridge.Receiver.BridgeLeaf.Window.outer k)∈({x,Y.l (Bridge.Receiver.BridgeLeaf.Window.outer i),Y.l (Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner i))}:Finset (Fin n))) :
        k∈ownerSlots D hb x := by
      have edge := adjacent_of_face face (Y.l.injective.ne (mixed k)) (by simp) m
      have rim : Y.l (Bridge.Receiver.BridgeLeaf.Window.outer k) = ownerAt D hb k := Y.rim k
      rw [rim] at edge
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩
    have left := small i (seen i (by simp))
    have right := small (nextOwner i) (seen _ (by simp))
    exact (by decide : ∀ a i : Slot,steps a i≤5 → steps a (nextOwner i)≤5 → steps a i≤4) a i left right
  refine ⟨a,bound,?_⟩
  have sub : Finset.univ.filter (fun k => T.side k=j)⊆Finset.univ.filter (fun i : Slot => steps a i≤4) :=
    fun k h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,bound k (Finset.mem_filter.mp h).2⟩
  exact (Finset.card_le_card sub).trans_eq (fiveWindows a)

/-- The exact Floyd check, kept abstract while elaborating structures that store its proof. -/
@[irreducible] def TurnsVerified (T : Frame) : Prop := Bridge.Receiver.BridgeLeaf.Window.Floyd.check (rows T) = true

set_option genInjectivity false in
/-- Original rows, original physical labels, cyclic shell-edge order,
and the SOO count word all refer to the same unspecified geometry.
The complete 17-pivot six/eight-rod check uses the very same rows. -/
structure Observed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) where
  exterior : Exterior D Q hb P
  frame : Frame
  geom : Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rows frame)
  shell : ∀ j : Fin 9,geom.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j))=P.vertices (finCongr hs.symm j)
  support : ∀ j : Fin 9,ownerAt D hb (frame.support j)=P.supporter (finCongr hs.symm j)
  rim : ∀ i,geom.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (frame.side i)))=exterior.w i
  faces : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Row,(vertices frame a).image geom.l=f
  walk : Replay frame
  zeroes : (Finset.univ.filter (fun j => sideCount frame j=0)).card≤1
  total : ∑ j,sideCount frame j=17
  shortRuns : ∀ j,∃ a : Slot,(∀ k,frame.side k=j → steps a k≤4) ∧ sideCount frame j≤5
  verifiedTurns : TurnsVerified frame

theorem Observed.turns {hs : P.size = 9} (W : Observed D Q hb P hs) :
    Bridge.Receiver.BridgeLeaf.Window.Floyd.check (rows W.frame) = true := by
  have ok := W.verifiedTurns
  unfold TurnsVerified at ok
  exact ok

theorem observe (X : Exterior D Q hb P) (hs : P.size=9) (full : Q=Finset.univ \ positiveOwners d)
    (hn : n=29) (hc : covers n d r) (hu : r≤(Root.cap:ℝ))
    (many : 8≤(Finset.univ.image P.supporter).card) : Nonempty (Observed D Q hb P hs) := by
  obtain ⟨T,Y,shell,support,third,faces,winding⟩ := original X hs full hn hc hu
  have setEq : (Finset.univ.image T.support).image (ownerAt D hb)=Finset.univ.image P.supporter := by
    rw [Finset.image_image]
    ext x
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨finCongr hs.symm j,Finset.mem_univ _,(support j).symm⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      let e := finCongr hs.symm
      exact Finset.mem_image.mpr ⟨e.symm i,Finset.mem_univ _,(support _).trans (congrArg P.supporter (e.apply_symm_apply i))⟩
  have big : 8≤(Finset.univ.image T.support).card := by
    rw [←setEq,Finset.card_image_of_injective _ (rim17 D hb).1] at many
    exact many
  have dis : Disjoint Q (positiveOwners d) := Finset.disjoint_left.mpr (fun x h => (Finset.mem_sdiff.mp (full ▸ h)).2)
  have bal := «local» T Y dis faces
  obtain ⟨rep⟩ := replay T bal big
  exact ⟨⟨X,T,Y,shell,support,third,faces,rep,at_most_one_zero T bal big,count_sum T,count_window T Y hc hu,by unfold TurnsVerified; exact winding⟩⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
