module

public import DiskCovering.N29.Lower.Residual.Twelve.Original
meta import DiskCovering.N29.Lower.Residual.Twelve.Original

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot prevOwner steps)
open scoped BigOperators Classical
noncomputable section

def ownersBetween (a b : Slot) := Finset.univ.filter (fun k : Slot => steps a k<steps a b)
def nearer (a b : Slot) := if steps a b≤steps b a then ownersBetween a b else ownersBetween b a
def amount (a b : Slot) := min (steps a b) (steps b a)
def bit (p : Bool) : ℕ := if p then 1 else 0
def switches (a b k : Slot) := bit (decide (a=k))+bit (decide (b=k))

private theorem boundary_law : ∀ a b k : Slot,
    (switches a b k+bit (decide (prevOwner k∈nearer a b))+bit (decide (k∈nearer a b)))%2=0 := by native_decide
private theorem width : ∀ a b : Slot,(nearer a b).card=amount a b ∧ (nearer a b).card≤8 := by native_decide
private theorem degree_law (T : Frame) (j : Fin 9) (k : Slot) :
    Bridge.Receiver.BridgeLeaf.Trace.degree (selected T k) false (Bridge.Receiver.BridgeLeaf.Trace.shell j)=switches (T.support (j-1)) (T.support j) k := by
  have near : ∀ j l : Fin 9,(Bridge.Receiver.BridgeLeaf.Trace.shell j=Bridge.Receiver.BridgeLeaf.Trace.shell l ∨ Bridge.Receiver.BridgeLeaf.Trace.shell j=Bridge.Receiver.BridgeLeaf.Trace.shell (l+1)) ↔
      l=j ∨ l=j-1 := by decide
  have distinct := (by decide : ∀ j : Fin 9,j≠j-1) j
  have atom (l : Fin 9) :
      (if l∈selected T k ∧ (Bridge.Receiver.BridgeLeaf.Trace.shell j=Bridge.Receiver.BridgeLeaf.Trace.shell l ∨ Bridge.Receiver.BridgeLeaf.Trace.shell j=Bridge.Receiver.BridgeLeaf.Trace.shell (l+1)) then 1 else (0:ℕ))=
      (if l=j-1 then bit (decide (T.support (j-1)=k)) else 0)+
      (if l=j then bit (decide (T.support j=k)) else 0) := by
    simp only [near]
    by_cases a : l=j-1 <;> by_cases b : l=j <;> by_cases c : T.support l=k <;>
      simp_all [bit,selected]
  simp [Bridge.Receiver.BridgeLeaf.Trace.degree,atom,switches,Finset.sum_add_distrib]

private theorem periodic (T : Frame) (H : Local T) (j : Fin 9) (k : Slot) :
    (switches (T.support (j-1)) (T.support j) k+
      bit (decide (T.side (prevOwner k)=j))+bit (decide (T.side k=j)))%2=0 := by
  have h := H k (Bridge.Receiver.BridgeLeaf.Trace.shell j)
  rw [degree_law] at h
  have eq := (by decide : ∀ a b : Fin 9,Bridge.Receiver.BridgeLeaf.Trace.shell a=Bridge.Receiver.BridgeLeaf.Trace.shell b ↔ a=b)
  simpa [Bridge.Receiver.BridgeLeaf.Trace.bits,bit,eq,add_assoc] using h

/-- Each actual shell SOO fan is the shorter of the two directed owner
intervals between the two adjacent actual supporting owners. -/
theorem fan_exact (T : Frame) (H : Local T) (j : Fin 9) (cap : sideCount T j≤5) :
    Finset.univ.filter (fun k => T.side k=j)=nearer (T.support (j-1)) (T.support j) := by
  let P := Finset.univ.filter (fun k => T.side k=j)
  let A := nearer (T.support (j-1)) (T.support j)
  obtain ⟨k₀,out⟩ : ∃ k : Slot,k∉P∪A := by
    by_contra! full
    have sub : Finset.univ⊆P∪A := fun i _ => full i
    have card := (Finset.card_le_card sub).trans (Finset.card_union_le P A)
    have p : P.card≤5 := cap
    have b : A.card≤8 := (width _ _).2
    simp only [Finset.card_univ,Fintype.card_fin] at card
    omega
  have first : k₀∈P ↔ k₀∈A :=
    ⟨fun v => (out (Finset.mem_union_left _ v)).elim,fun v => (out (Finset.mem_union_right _ v)).elim⟩
  have jump (k : Slot) : (prevOwner k∈P ↔ prevOwner k∈A) ↔ (k∈P ↔ k∈A) := by
    have p := periodic T H j k
    have q := boundary_law (T.support (j-1)) (T.support j) k
    change (_+bit (decide (prevOwner k∈A))+bit (decide (k∈A)))%2=0 at q
    by_cases a : T.side (prevOwner k)=j <;> by_cases b : T.side k=j <;>
      by_cases c : prevOwner k∈A <;> by_cases e : k∈A <;> simp [P,a,b,c,e,bit] at p q ⊢ <;> omega
  ext k
  exact (Bridge.Receiver.BridgeLeaf.Trace.propagate (fun i => i∈P ↔ i∈A) jump k₀ k).mp first

theorem amount_eq (T : Frame) (H : Local T) (j : Fin 9) (cap : sideCount T j≤5) :
    sideCount T j=amount (T.support (j-1)) (T.support j) :=
  (congrArg Finset.card (fan_exact T H j cap)).trans (width _ _).1

def plus (a b : Slot) : ℕ := if steps a b≤steps b a then amount a b else 0
def minus (a b : Slot) : ℕ := if steps b a<steps a b then amount a b else 0
def winding (a b : Slot) : ℤ := ((plus a b:ℤ)-(minus a b:ℤ)-((b.val:ℤ)-(a.val:ℤ)))/17

private theorem winding_eq : ∀ a b : Slot,
    (plus a b:ℤ)-(minus a b:ℤ)=(b.val:ℤ)-(a.val:ℤ)+17*winding a b := by decide
private theorem partition : ∀ a b : Slot,plus a b+minus a b=amount a b := by decide
private theorem positive_case : ∀ a b : Slot,minus a b=0 → nearer a b=ownersBetween a b ∧ amount a b=steps a b := by decide
private theorem negative_case : ∀ a b : Slot,plus a b=0 → nearer a b=ownersBetween b a ∧ amount a b=steps b a := by decide

/-- The individual short intervals have a common physical orientation.
The sum of their absolute lengths is 17, and their signed sum is a
multiple of 17 of the same parity. -/
theorem common_direction (T : Frame) (H : Local T) (cap : ∀ j,sideCount T j≤5) :
    ∃ flip : Bool,∀ j : Fin 9,
      let a := T.support (j-1)
      let b := T.support j
      Finset.univ.filter (fun k => T.side k=j)=(if flip then ownersBetween b a else ownersBetween a b) ∧
      sideCount T j=(if flip then steps b a else steps a b) := by
  let p := fun j : Fin 9 => plus (T.support (j-1)) (T.support j)
  let m := fun j : Fin 9 => minus (T.support (j-1)) (T.support j)
  let w := fun j : Fin 9 => winding (T.support (j-1)) (T.support j)
  have hands (j : Fin 9) : p j+m j=sideCount T j :=
    (partition _ _).trans (amount_eq T H j (cap j)).symm
  have total : (∑ j,p j)+(∑ j,m j)=17 := by
    rw [←Finset.sum_add_distrib]; simp_rw [hands]; exact count_sum T
  have mult (j : Fin 9) : (p j:ℤ)-(m j:ℤ)=(T.support j).val-((T.support (j-1)).val:ℤ)+17*w j :=
    winding_eq _ _
  let values := fun j : Fin 9 => ((T.support j).val:ℤ)
  have shift : (∑ j : Fin 9,values (j-1))=∑ j,values j := by
    simpa only [sub_eq_add_neg, Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-1:Fin 9)) values
  have signed : ((∑ j,p j : ℕ):ℤ)-((∑ j,m j : ℕ):ℤ)=17*∑ j,w j := by
    push_cast
    rw [←Finset.sum_sub_distrib]
    simp_rw [mult]
    change (∑ j : Fin 9,((values j-values (j-1))+17*w j))=_
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,shift,sub_self,zero_add,←Finset.mul_sum]
  have alternative : (∑ j,p j)=0 ∨ (∑ j,m j)=0 := by omega
  rcases alternative with reversed|forward
  · refine ⟨true,fun j => ?_⟩
    have z : p j=0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈(Finset.univ:Finset (Fin 9))) => Nat.zero_le (p i))).mp reversed j (Finset.mem_univ _)
    have h := negative_case (T.support (j-1)) (T.support j) z
    exact ⟨(fan_exact T H j (cap j)).trans h.1,(amount_eq T H j (cap j)).trans h.2⟩
  · refine ⟨false,fun j => ?_⟩
    have z : m j=0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈(Finset.univ:Finset (Fin 9))) => Nat.zero_le (m i))).mp forward j (Finset.mem_univ _)
    have h := positive_case (T.support (j-1)) (T.support j) z
    exact ⟨(fan_exact T H j (cap j)).trans h.1,(amount_eq T H j (cap j)).trans h.2⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
