module

public import DiskCovering.N29.Lower.Residual.Bridge.SharpAll
public import DiskCovering.N29.Lower.Residual.Bridge.TwinTypes
meta import DiskCovering.N29.Lower.Residual.Bridge.SharpAll
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinTypes

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

def name (t : Kind) (E : Finset S) (i : S) (k : ℕ) (swap : Bool) (j : Node t) : C :=
  if j.val<rim t then shellNode (advance E (if swap then advance E i k else i) j.val)
  else if j=left t then (if swap then 10 else 9) else (if swap then 9 else 10)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem three_fans : ∀ E : Finset S,(∀ i∈E,slot i 1∉E) → ∀ i∈live E,∀ k l : Fin 6,
    3≤k.val → 3≤l.val → k.val+l.val+E.card=9 → (k.val=3 ∨ l.val=3) →
    ∃ t : Kind,∃ b : Bool,Function.Injective (name t E i k.val b) ∧
      (if b then l.val else k.val)=3 ∧ (if b then k.val else l.val)=3+t.val ∧
      ∀ j : Face t,(vertices t j).image (name t E i k.val b)∈facesAt E i k.val := by
  native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ} {f : Bool}
variable {R : Physical D x g}

structure Diagram (t : Kind) (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) where
  label : Node t ↪ Fin n
  face : ∀ j : Face t,(vertices t j).image label∈onBlock D.labels.1 Q
  deep₀ : label (left t)∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  deep₁ : label (right t)∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  degree₀ : (neighbors D.labels.1 (label (left t))).card=5
  degree₁ : (neighbors D.labels.1 (label (right t))).card=5+t.val

theorem actual (L : Central R f Q) (T : Remaining D Q hb x) (mirror : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (Wn : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (five : (neighbors D.labels.1 (L.label 9)).card=5 ∨ (neighbors D.labels.1 (L.label 10)).card=5) :
    ∃ t : Kind,Nonempty (Diagram t D Q) := by
  obtain ⟨v,o,labels,ears,ordering⟩ := physical_fans L T A M Wn hu hn P hs
  obtain ⟨b,u,eqv⟩ := aligned R T f mirror A P hs labels
  let F := onBlock D.labels.1 Q
  let B := earStarts F v
  let k := (starOnly F (L.label 9) (L.label 10)).card
  let s := (starOnly F (L.label 10) (L.label 9)).card
  obtain ⟨i,im,fan,first,last⟩ := ordering
  obtain ⟨_,_,dx,dy,total⟩ := counts L T A P hs
  have x9 : L.label 9∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by rw [L.deeps];simp
  have x10 : L.label 10∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by rw [L.deeps];simp
  have h9 := deep_five T A M Wn hu hn P hs x9
  have h10 := deep_five T A M Wn hu hn P hs x10
  have b9 := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone.deep_at_most_seven T A M Wn hu hn P hs x9
  have b10 := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone.deep_at_most_seven T A M Wn hu hn P hs x10
  change k+2=(neighbors D.labels.1 (L.label 9)).card at dx
  change s+2=(neighbors D.labels.1 (L.label 10)).card at dy
  have num : B.card=(F.filter (fun g => g⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card := ears.2.2.1
  have card : k+s+B.card=9 := by
    rw [num]
    exact total
  have k3 : 3≤k := by omega
  have s3 : 3≤s := by omega
  have k6 : k<6 := by omega
  have s6 : s<6 := by omega
  have one : k=3 ∨ s=3 := by omega
  have ⟨t,sw,inj,ct0,ct1,all⟩ := three_fans B ears.2.1 i im ⟨k,k6⟩ ⟨s,s6⟩ k3 s3 card one
  let phi := fun j => L.label (changeSite b u false j)
  have pi : Function.Injective phi := L.label.injective.comp
    ((by decide : ∀ (b : Bool) (u : S),Function.Injective (changeSite b u false)) b u)
  have shellId (j : S) : phi (shellNode j)=v j := calc
    _ = L.label (shellNode (spin b u j)) := congrArg L.label (by simp [changeSite,shellNode,j.isLt])
    _ = inside R f (spin b u j) := L.same _
    _ = v j := (eqv j).symm
  have nine : phi 9=L.label 9 := by norm_num [phi,changeSite]
  have ten : phi 10=L.label 10 := by norm_num [phi,changeSite]
  have yes (a : Finset C) (ha : a∈facesAt B i k) : a.image phi∈F := by
    simp only [facesAt,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with (h|h)|h|h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h;simpa [twoStepFace,shellId] using (Finset.mem_filter.mp hj).2
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have actual := fan j hj
      change coreFace B v j (if j∈coreArc B i k then L.label 9 else L.label 10)∈F at actual
      by_cases test : j∈coreArc B i k <;> simpa [coreFace,test,shellId,nine,ten] using actual
    · subst a;simpa [shared,shellId,nine,ten] using first
    · subst a;simpa [shared,shellId,nine,ten] using last
  let w : Node t ↪ Fin n := ⟨phi∘name t B i k sw,pi.comp inj⟩
  have out : ∀ j : Face t,(vertices t j).image w∈F := by
    intro j
    change (vertices t j).image (phi∘name t B i k sw)∈F
    rw [←Finset.image_image];exact yes _ (all j)
  have key₀ : w (left t)=if sw then L.label 10 else L.label 9 := by
    cases sw <;> simp [w,name,left,rim,nine,ten]
  have key₁ : w (right t)=if sw then L.label 9 else L.label 10 := by
    cases sw <;> simp [w,name,right,left,rim,nine,ten,Fin.mk.injEq]
  change (if sw then s else k)=3 at ct0
  change (if sw then k else s)=3+t.val at ct1
  refine ⟨t,⟨⟨w,out,?_,?_,?_,?_⟩⟩⟩
  · rw [key₀]; cases sw <;> simp only [ite_true,ite_false, Bool.false_eq_true] <;> assumption
  · rw [key₁]; cases sw <;> simp only [ite_true,ite_false, Bool.false_eq_true] <;> assumption
  · rw [key₀]
    cases sw
    · change k=3 at ct0
      change (neighbors D.labels.1 (L.label 9)).card=5
      rw [←dx,ct0]
    · change s=3 at ct0
      change (neighbors D.labels.1 (L.label 10)).card=5
      rw [←dy,ct0]
  · rw [key₁]
    cases sw
    · change s=3+t.val at ct1
      change (neighbors D.labels.1 (L.label 10)).card=5+t.val
      rw [←dy,ct1]
      omega
    · change k=3+t.val at ct1
      change (neighbors D.labels.1 (L.label 9)).card=5+t.val
      rw [←dx,ct1]
      omega

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open DiskCovering.N29.Lower.Residual.Receiver (deep)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}

def Source (eligible : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id→Prop) (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) : Prop :=
  DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.CoreWith 5 eligible D Q x ∧
    ((∃ z∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1,(neighbors D.labels.1 z).card=5) →
      ∃ t : Kind,Nonempty (Diagram t D Q))

theorem restrict {eligible : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id→Prop} (S : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.CoreWith 5 eligible D Q x) (T : Remaining D Q hb x)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    Source eligible D Q x := by
  refine ⟨S,?_⟩
  rintro ⟨z,deep,degree⟩
  obtain ⟨i,k,g,f,id,fail,other,src,mirror,R,L,_,_⟩ := S
  have pair := L.deeps ▸ deep
  simp only [Finset.mem_insert,Finset.mem_singleton] at pair
  apply actual L T mirror A M W hu hn P hs
  rcases pair with rfl|rfl
  · exact Or.inl degree
  · exact Or.inr degree

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
