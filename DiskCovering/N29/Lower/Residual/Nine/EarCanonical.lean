module

public import DiskCovering.N29.Lower.Residual.Nine.EarWord
public import DiskCovering.N29.Lower.Residual.Twelve.OwnerCanonical
meta import DiskCovering.N29.Lower.Residual.Nine.EarWord
meta import DiskCovering.N29.Lower.Residual.Twelve.OwnerCanonical

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action exterior original replay selected)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt prevOwner)
open DiskCovering.N29.Lower.Residual.Receiver (edges kept keys)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}

def gapSet (s : Fin 9) : Finset Slot := if s=0 then {0} else {0,(s.val:Slot)}
def reflection (s : Fin 9) (k : Slot) := (s.val:Slot)-k
def mirrored (s : Fin 9) (a : OwnerAction) : OwnerAction := (!a.1,own a (s.val:Slot))
theorem reflect_action : ∀ s a k,own (mirrored s a) k=own a (reflection s k) := by native_decide

theorem zero_mask (B : Placed D Q hb P hs) : Finset.univ.filter (fun k => B.word k=0)=(origins D hb).image tip := by
  ext k;simp only [Finset.mem_filter,Finset.mem_univ,true_and,B.tips,B17.K11.Classification.SeventeenEleven.Ear.Many.kept,Finset.mem_sdiff,not_not]

theorem advance (B : Placed D Q hb P hs) (i : Slot) : B.word i-1=(selected B.frame i).card := by
  rw [B.digits,source];split
  · simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity]
  · rename_i no
    have original := B.exterior.separated _ (dropped.mp no)
    have ab : tip (prevOwner i)=i := (by decide : ∀ i : Slot,tip (prevOwner i)=i) i
    have empty : selected B.frame i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr;intro j m
      have s := (Finset.mem_filter.mp m).2
      exact original.2 _ (by rw [ab,←s];exact (B.support j).symm)
    simp [empty]

theorem disjoint_tips (B : Placed D Q hb P hs) (i : Slot) (hi : B.word i=0) : B.word (i+1)≠0 := by
  intro next
  have l := dropped.mp ((B.tips i).mp hi)
  have r := dropped.mp ((B.tips (i+1)).mp next)
  have q := (by decide : ∀ i : Slot,tip (prevOwner i)=i ∧ prevOwner (i+1)=i) i
  exact (B.exterior.separated _ l).1 (q.1.symm ▸ (q.2 ▸ r))

private theorem normalize_pair : ∀ p q : Slot,p≠q → q≠p+1 → p≠q+1 →
    ∃ k : Slot,∃ s : Fin 9,2≤s.val ∧ ∀ i : Slot,(own (false,k) i∈({p,q}:Finset Slot) ↔ i∈gapSet s) := by
  native_decide
private theorem normalize_one : ∀ p i : Slot,own (false,p) i=p ↔ i∈gapSet 0 := by decide
private theorem refset : ∀ s i,reflection s i∈gapSet s ↔ i∈gapSet s := by decide

/-- The exact enumeration convention of ear_ring.words. Zero is an actual tip. With two
tips the second is two through eight positive slots away and reflection fixes their pair. -/
structure Canonical (B : Placed D Q hb P hs) where
  action : OwnerAction
  sep : Fin 9
  range : sep=0 ∨ 2≤sep.val
  zeros : ∀ k,B.word (own action k)=0 ↔ k∈gapSet sep
  order : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (B.word∘own action)≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (B.word∘own (mirrored sep action))
  read : OwnerRead (relabel action B.frame)
  mass : cursor (B.word∘own action) 17=9
  sides : ∀ i : Slot,B.frame.side (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.side action i)=
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.vertexAt read.origin read.flip (cursor (B.word∘own action) (i.val+1))
  rails : ∀ i : Slot,∀ j : ℕ,j<B.word (own action i)-1 →
    B.frame.support (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.edgeAt read.origin read.flip (cursor (B.word∘own action) i.val+j))=own action i

set_option maxHeartbeats 600000 in
theorem canonical (B : Placed D Q hb P hs) (dis : Disjoint Q (positiveOwners d))
    (many : 8≤(Finset.univ.image P.supporter).card) : Nonempty (Canonical B) := by
  let Z := Finset.univ.filter (fun i => B.word i=0)
  have z (i : Slot) : i∈Z ↔ B.word i=0 := by simp [Z]
  have number : Z.card=1 ∨ Z.card=2 := by
    change (Finset.univ.filter _).card=1 ∨ (Finset.univ.filter _).card=2
    rw [zero_mask B,Finset.card_image_of_injective _ B17.K11.Classification.SeventeenEleven.Ear.Many.keys.1];exact B.exterior.ears
  obtain ⟨a0,s,sep,shape⟩ : ∃ a : OwnerAction,∃ s : Fin 9,(s=0 ∨ 2≤s.val) ∧
      ∀ k,B.word (own a k)=0 ↔ k∈gapSet s := by
    rcases number with one|two
    · obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
      exact ⟨(false,p),0,Or.inl rfl,fun k => by rw [←z,eq,Finset.mem_singleton];exact normalize_one p k⟩
    · obtain ⟨p,q,ne,eq⟩ := Finset.card_eq_two.mp two
      have p0 := (z p).mp (eq.symm ▸ Finset.mem_insert_self _ _)
      have q0 := (z q).mp (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨u,d,sz,which⟩ := normalize_pair p q ne (fun b => disjoint_tips B p p0 (b ▸ q0))
        (fun b => disjoint_tips B q q0 (b ▸ p0))
      exact ⟨(false,u),d,Or.inr sz,fun k => by rw [←z,eq];exact which k⟩
  let key := fun a : OwnerAction => DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (B.word∘own a)
  obtain ⟨a,zeros,ord⟩ : ∃ a : OwnerAction,(∀ k,B.word (own a k)=0 ↔ k∈gapSet s) ∧ key a≤key (mirrored s a) := by
    by_cases ok : key a0≤key (mirrored s a0)
    · exact ⟨a0,shape,ok⟩
    · refine ⟨mirrored s a0,fun k => ?_,?_⟩
      · rw [reflect_action,shape,refset]
      · rw [(by decide : ∀ s a,mirrored s (mirrored s a)=a) s a0];exact (lt_of_not_ge ok).le
  let T := relabel a B.frame
  have big : 8≤(Finset.univ.image B.frame.support).card := by
    have sub : Finset.univ.image P.supporter⊆(Finset.univ.image B.frame.support).image (ownerAt D hb) := by
      rintro o m;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
      let e := finCongr hs.symm
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (e.symm j)),(B.support _).trans
        (congrArg P.supporter (e.apply_symm_apply j))⟩
    exact many.trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  obtain ⟨tour⟩ := replay T (local_relabel a B.frame («local» B.toLabeled dis)) ((many_relabel a B.frame).symm ▸ big)
  obtain ⟨R⟩ := read_owners tour
  have take (i : Slot) : (B.word (own a i))-1=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T i-1 := by
    rw [advance];simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity,T,fiber_relabel,Nat.add_sub_cancel_left]
  have cur (j : ℕ) : cursor (B.word∘own a) j=cursor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T) j :=
    Finset.sum_congr rfl (fun i _ => take _)
  refine ⟨⟨a,s,sep,zeros,ord,R,(cur 17).trans R.count,fun i => ?_,fun i j lim => ?_⟩⟩
  · rw [cur];exact R.sides i
  · rw [cur];exact (inverse_iff _ _ _).mp (R.edges i j ((take i) ▸ lim))

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
