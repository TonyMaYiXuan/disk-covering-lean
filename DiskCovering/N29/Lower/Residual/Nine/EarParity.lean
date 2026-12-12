module

public import DiskCovering.N29.Lower.Residual.Nine.EarTrace
meta import DiskCovering.N29.Lower.Residual.Nine.EarTrace

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (Local Row before bit exterior selected vertices)
open Bridge.Receiver.BridgeLeaf (Slot prevOwner)
open DiskCovering.N29.Lower.Residual.Receiver (kept outer)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}

def incoming (S : Finset Slot) (k : Slot) := if prevOwner k∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then prevOwner k else prevOwner (prevOwner k)
private theorem prior : ∀ i : Slot,tip (prevOwner i)=i ∧ prevOwner (tip i)=i ∧
    i≠prevOwner i ∧ i≠prevOwner (prevOwner i) := by decide

private theorem arrives (k u : Slot) (live : k∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    (u∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) ∧ B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) u=k) ↔ u=incoming (origins D hb) k := by
  let S := origins D hb
  let K := B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
  change (u∈K ∧ B17.K11.Classification.SeventeenEleven.Ear.Many.next S u=k) ↔ u=incoming S k
  change k∈K at live
  have non : prevOwner k∉S := fun h => dropped.mpr h live
  constructor
  · rintro ⟨mu,a⟩
    by_cases s : u∈S
    · unfold B17.K11.Classification.SeventeenEleven.Ear.Many.next at a
      rw [ite_eq_left s] at a
      have b : tip (tip u)=k := a
      have gone : tip u∉K := dropped.mpr ((prior u).2.1.symm ▸ s)
      change u=(if prevOwner k∈K then prevOwner k else prevOwner (prevOwner k))
      rw [←b,(prior (tip u)).2.1,ite_eq_right gone,(prior u).2.1]
    · unfold B17.K11.Classification.SeventeenEleven.Ear.Many.next at a
      rw [ite_eq_right s] at a
      change u=(if prevOwner k∈K then prevOwner k else prevOwner (prevOwner k))
      rw [←a,(prior u).2.1,ite_eq_left mu]
  · rintro rfl
    have ini : incoming S k=(if prevOwner k∈K then prevOwner k else prevOwner (prevOwner k)) := rfl
    rw [ini]
    by_cases p : prevOwner k∈K
    · rw [ite_eq_left p]
      refine ⟨p,?_⟩
      unfold B17.K11.Classification.SeventeenEleven.Ear.Many.next
      rw [ite_eq_right non,(prior k).1]
    · rw [ite_eq_right p]
      have start : prevOwner (prevOwner k)∈S := dropped.mp p
      have keep : prevOwner (prevOwner k)∈K := B17.K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb start
      refine ⟨keep,?_⟩
      unfold B17.K11.Classification.SeventeenEleven.Ear.Many.next
      rw [ite_eq_left start]
      change tip (tip (prevOwner (prevOwner k)))=k
      rw [(prior (prevOwner k)).1,(prior k).1]

private theorem face_scope : ∀ (p x : Bridge.Receiver.BridgeLeaf.Trace.Small) (k a b : Slot),
    Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆({Bridge.Receiver.BridgeLeaf.Window.inner p,Bridge.Receiver.BridgeLeaf.Window.outer a,Bridge.Receiver.BridgeLeaf.Window.outer b}:Finset Bridge.Receiver.BridgeLeaf.Window.Site) ↔ p=x ∧ (a=k ∨ b=k) := by native_decide
private theorem owners_only : ∀ (x : Bridge.Receiver.BridgeLeaf.Trace.Small) (k a : Slot),¬Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆(start a).image Bridge.Receiver.BridgeLeaf.Window.outer := by native_decide

theorem «local» (B : Labeled D Q hb P hs) (dis : Disjoint Q (positiveOwners d)) : Local B.frame := by
  let S := origins D hb
  let K := B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
  let T := B.frame
  intro k x
  by_cases alive : k∈K
  · let a := incoming S k
    let p := fun u => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side u)
    let bit := fun i => if p i=x then 1 else (0:ℕ)
    have diff : k≠a := by unfold a incoming;split <;> first | exact (prior _).2.2.1 | exact (prior _).2.2.2
    have before : p a=p (prevOwner k) := by
      by_cases h : prevOwner k∈K
      · have eq : a=prevOwner k := ite_eq_left h
        rw [eq]
      · have eq : a=prevOwner (prevOwner k) := ite_eq_right h
        rw [eq]
        exact congrArg Bridge.Receiver.BridgeLeaf.Trace.shell (B.repeated (prevOwner k) h).symm
    have reach (u : Slot) : Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆actualRows S T (.inl u) ↔ p u=x ∧ (u=k ∨ u=a) := by
      by_cases uok : u∈K
      · unfold actualRows
        change (Bridge.Receiver.BridgeLeaf.Trace.spoke x k ⊆ (if u∈K then
          insert (Bridge.Receiver.BridgeLeaf.Window.inner (p u)) ((B17.K11.Classification.SeventeenEleven.Ear.Many.ends S u).image Bridge.Receiver.BridgeLeaf.Window.outer) else
          (start (prevOwner u)).image Bridge.Receiver.BridgeLeaf.Window.outer)) ↔ _
        rw [ite_eq_left uok]
        simp only [B17.K11.Classification.SeventeenEleven.Ear.Many.ends,Finset.image_insert,Finset.image_singleton,face_scope]
        have iff : (u∈K ∧ B17.K11.Classification.SeventeenEleven.Ear.Many.next S u=k) ↔ u=a := arrives (D:=D) (hb:=hb) k u alive
        have tail : B17.K11.Classification.SeventeenEleven.Ear.Many.next S u=k ↔ u=a := ⟨fun hu=>iff.mp ⟨uok,hu⟩,fun hu=>(iff.mpr hu).2⟩
        rw [tail]
      · unfold actualRows
        change (Bridge.Receiver.BridgeLeaf.Trace.spoke x k ⊆ (if u∈K then
          insert (Bridge.Receiver.BridgeLeaf.Window.inner (p u)) ((B17.K11.Classification.SeventeenEleven.Ear.Many.ends S u).image Bridge.Receiver.BridgeLeaf.Window.outer) else
          (start (prevOwner u)).image Bridge.Receiver.BridgeLeaf.Window.outer)) ↔ _
        rw [ite_eq_right uok]
        have ua : u≠a := fun eq => uok ((arrives (D:=D) (hb:=hb) k u alive).mpr eq).1
        have uk : u≠k := fun eq => uok (eq.symm ▸ alive)
        exact ⟨fun h=>(owners_only x k (prevOwner u) h).elim, fun hu=>(hu.2.elim uk ua).elim⟩
    have each (u : Slot) : (if Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆actualRows S T (.inl u) then 1 else (0:ℕ))=
        (if u=k then bit k else 0)+(if u=a then bit a else 0) := by
      simp only [reach]
      by_cases uk : u=k
      · subst u
        simp [diff,bit]
      · by_cases ua : u=a
        · subst u
          simp [uk,bit]
        · simp [uk,ua]
    have I (j : Fin 9) : (Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆actualRows S T (.inr j)) ↔
        j∈selected T k ∧ (x=Bridge.Receiver.BridgeLeaf.Trace.shell j ∨ x=Bridge.Receiver.BridgeLeaf.Trace.shell (j+1)) := by
      simpa only [selected,Finset.mem_filter,Finset.mem_univ,true_and,actualRows,vertices] using Bridge.Receiver.BridgeLeaf.Trace.support_shape x k (T.support j) j
    have H := Bridge.Receiver.BridgeLeaf.Trace.even_exterior (actualRows S T) B.physical B.unique dis B.complete x k
    have cnt : (Finset.univ.filter fun t : Row => Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆actualRows S T t).card=
        ∑ t : Row,if Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆actualRows S T t then 1 else (0:ℕ) := by rw [←Finset.sum_filter];simp
    rw [cnt,Fintype.sum_sum_type] at H
    simp_rw [each,I] at H
    simpa [Bridge.Receiver.BridgeLeaf.Trace.degree,Bridge.Receiver.BridgeLeaf.Trace.bits,Finset.sum_add_distrib,bit,before,p,T,add_assoc,add_comm,add_left_comm] using H
  · have orig : prevOwner k∈S := dropped.mp alive
    have unsupported (j : Fin 9) : T.support j≠k := by
      intro eq
      have hit := B.support j
      rw [show B.frame.support j=k from eq] at hit
      exact (B.exterior.separated _ orig).2 _ (by simpa only [(prior k).1] using hit.symm)
    have empty : selected T k=∅ := by
      ext j;simp [selected,unsupported]
    change (Bridge.Receiver.BridgeLeaf.Trace.degree (selected T k) false x+Bridge.Receiver.BridgeLeaf.Trace.bits (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (prevOwner k))) (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k)) x)%2=0
    rw [empty,show T.side k=T.side (prevOwner k) from B.repeated k alive]
    simp only [Bridge.Receiver.BridgeLeaf.Trace.degree,Finset.notMem_empty,false_and,Bool.false_eq_true,ite_false,Finset.sum_const_zero,zero_add,add_zero,Bridge.Receiver.BridgeLeaf.Trace.bits]
    split <;> decide

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
