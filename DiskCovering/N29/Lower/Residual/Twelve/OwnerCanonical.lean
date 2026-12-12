module

public import DiskCovering.N29.Lower.Residual.Twelve.OwnerWord

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
open DiskCovering.N29.Lower.Residual.Receiver (shell slots)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt prevOwner)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical
noncomputable section

abbrev OwnerAction := Bool × Slot
def own (a : OwnerAction) (i : Slot) := if a.1 then a.2-i else a.2+i
def side (a : OwnerAction) (i : Slot) := if a.1 then a.2-i-1 else a.2+i
def inverse (a : OwnerAction) (i : Slot) := if a.1 then a.2-i else i-a.2
def relabel (a : OwnerAction) (T : Frame) : Frame := ⟨fun i => T.side (side a i),fun j => inverse a (T.support j)⟩
def wordKey (w : Slot→ℕ) : ℕ := ∑ i,w i*4^(16-i.val)

theorem inverse_iff : ∀ a x i,inverse a x=i ↔ x=own a i := by decide
private theorem inverse_inj : ∀ a,Function.Injective (inverse a) := by decide
theorem fiber_relabel (a : OwnerAction) (T : Frame) (i : Slot) :
    selected (relabel a T) i=selected T (own a i) := by
  ext j;simp [selected,relabel,inverse_iff]
theorem local_relabel (a : OwnerAction) (T : Frame) (bal : Local T) : Local (relabel a T) := by
  intro i x
  have h := bal (own a i) x
  rw [fiber_relabel]
  have slots := (by decide : ∀ a : OwnerAction,∀ i : Slot,
      if a.1 then side a (prevOwner i)=own a i ∧ side a i=prevOwner (own a i)
      else side a (prevOwner i)=prevOwner (own a i) ∧ side a i=own a i) a i
  by_cases f : a.1=true
  · simp only [f,ite_true] at slots
    have swap (a b : Bridge.Receiver.BridgeLeaf.Trace.Small) : Bridge.Receiver.BridgeLeaf.Trace.bits a b x=Bridge.Receiver.BridgeLeaf.Trace.bits b a x := by unfold Bridge.Receiver.BridgeLeaf.Trace.bits;omega
    simpa only [relabel,slots.1,slots.2,swap (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (own a i))) (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (prevOwner (own a i))))] using h
  · simp only [f] at slots
    simpa only [relabel,slots.1,slots.2] using h

theorem many_relabel (a : OwnerAction) (T : Frame) :
    (Finset.univ.image (relabel a T).support).card=(Finset.univ.image T.support).card := by
  change (Finset.univ.image (inverse a ∘ T.support)).card=_
  rw [←Finset.image_image,Finset.card_image_of_injective _ (inverse_inj a)]

private theorem least (T : Frame) : ∃ a : OwnerAction,∀ b,wordKey (multiplicity (relabel a T))≤
    wordKey (multiplicity (relabel b T)) := by
  let key := fun a : OwnerAction => wordKey (multiplicity (relabel a T))
  let t := Finset.univ.image key
  have mem (b : OwnerAction) : key b∈t := Finset.mem_image_of_mem key (Finset.mem_univ b)
  have ne : t.Nonempty := ⟨_,mem (false,0)⟩
  obtain ⟨a,_,v⟩ := Finset.mem_image.mp (Finset.min'_mem t ne)
  refine ⟨a,fun b => ?_⟩
  change key a≤key b
  rw [show key a=t.min' ne from v]
  exact Finset.min'_le t _ (mem b)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9}

structure CanonicalAnnulus (W : Worded A Q hb P hs) where
  action : OwnerAction
  read : OwnerRead (relabel action W.frame)
  minimal : ∀ a,wordKey (multiplicity (relabel action W.frame))≤wordKey (multiplicity (relabel a W.frame))
  digit : ∀ i,1≤multiplicity (relabel action W.frame) i ∧ multiplicity (relabel action W.frame) i≤3
  nonempty_fans : 8≤(Finset.univ.filter (fun i => 2≤multiplicity (relabel action W.frame) i)).card

theorem canonical_annulus (W : Worded A Q hb P hs) (dis : Disjoint Q (positiveOwners d))
    (many : 8≤(Finset.univ.image P.supporter).card) : Nonempty (CanonicalAnnulus W) := by
  obtain ⟨a,minim⟩ := least W.frame
  let T := relabel a W.frame
  have cover : Finset.univ.image P.supporter⊆(Finset.univ.image W.frame.support).image (ownerAt A hb) := by
    intro x mem
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    let e := finCongr hs.symm
    refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (e.symm j)),?_⟩
    exact (W.support _).trans (congrArg P.supporter (e.apply_symm_apply j))
  have high : 8≤(Finset.univ.image T.support).card := by
    rw [many_relabel];exact many.trans ((Finset.card_le_card cover).trans Finset.card_image_le)
  obtain ⟨walk⟩ := replay T (local_relabel a W.frame («local» W.frame W.geom dis W.faces)) high
  obtain ⟨read⟩ := read_owners walk
  have matchSet : Finset.univ.filter (fun i => 2≤multiplicity T i)=Finset.univ.image T.support := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    change 2≤1+(selected T i).card ↔ _
    rw [show 2≤1+(selected T i).card ↔ 0<(selected T i).card by omega,Finset.card_pos]
    simp [Finset.Nonempty,selected]
  refine ⟨⟨a,read,minim,fun i => ?_,matchSet.symm ▸ high⟩⟩
  let B : Bridge.Receiver.BridgeLeaf.Trace.Frame := ⟨fun i => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i),T.support,0,2⟩
  have bound : (selected T i).card≤2 := Bridge.Receiver.BridgeLeaf.Trace.fiber_le_two B high i
  change 1≤1+(selected T i).card ∧ 1+(selected T i).card≤3
  omega

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
