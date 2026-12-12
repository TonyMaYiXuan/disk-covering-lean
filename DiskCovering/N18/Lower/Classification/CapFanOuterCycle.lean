module

public import DiskCovering.N18.Lower.Classification.PhysicalCapsFinite
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
meta import DiskCovering.N18.Lower.Classification.PhysicalCapsFinite
meta import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-!
An actual closed walk through the roots of separated caps goes around the
original owner circle exactly once.

Only one-cap and two-cap statements use a finite check.  The unbounded walk
argument is independent of that check: separation prevents a change of
direction at a shared endpoint, and the half-open original-edge sets of the
caps are disjoint.  Their total length is therefore at most B.  Positivity
and closure then force exactly one turn.  Neither orientation nor a total
weight equation is part of the input structure.
-/

namespace DiskCovering.N18.Lower.Classification.Census

open Geometry.FiniteComplex.FiniteDirectedCycles Function
open scoped BigOperators

def capStart (B : Nat) (p : PositionedCap) : Nat := p.first % B

def capEnd (B : Nat) (p : PositionedCap) : Nat :=
  (p.first + capWeight p.cap) % B

/-- The original owner edges in the positively oriented cap interval.  An
endpoint shared by consecutive caps is charged only to the latter cap. -/
def capSlots (B : Nat) (p : PositionedCap) : Finset Nat :=
  (Finset.range (capWeight p.cap)).image (fun j => (p.first+j)%B)

private def capCycleSingleFacts (B : Nat) (p : PositionedCap) : Prop :=
  p.first < B ∧ 0 < capWeight p.cap ∧ capWeight p.cap < B ∧
    capStart B p ≠ capEnd B p ∧
    (capSlots B p).card = capWeight p.cap ∧
    capSlots B p ⊆ Finset.range B

private instance (B : Nat) (p : PositionedCap) :
    Decidable (capCycleSingleFacts B p) := by
  unfold capCycleSingleFacts
  infer_instance

private def capCyclePairFacts (B : Nat) (p q : PositionedCap) : Prop :=
  capStart B p ≠ capStart B q ∧ capEnd B p ≠ capEnd B q ∧
    Disjoint (capSlots B p) (capSlots B q)

private instance (B : Nat) (p q : PositionedCap) :
    Decidable (capCyclePairFacts B p q) := by
  unfold capCyclePairFacts
  infer_instance

@[no_expose] def capCycleSingleCheck : Bool :=
  ([11,12,13] : List Nat).all fun B =>
    (positionedCaps B).all fun p => decide (capCycleSingleFacts B p)

@[no_expose] def capCyclePairCheck : Bool :=
  ([11,12,13] : List Nat).all fun B =>
    (positionedCaps B).all fun p => (positionedCaps B).all fun q =>
      !decide (p.root B ≠ q.root B ∧ SeparateBlocks B p q) ||
        decide (capCyclePairFacts B p q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem capCycleSingleCheck_ok : capCycleSingleCheck = true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem capCyclePairCheck_ok : capCyclePairCheck = true := by native_decide

private theorem cap_cycle_single {B : Nat}
    (hB : B ∈ ([11,12,13] : List Nat)) {p : PositionedCap}
    (hp : p ∈ positionedCaps B) : capCycleSingleFacts B p := by
  have h0 := List.all_eq_true.mp capCycleSingleCheck_ok B hB
  have h1 := List.all_eq_true.mp h0 p hp
  simpa using h1

private theorem cap_cycle_pair {B : Nat}
    (hB : B ∈ ([11,12,13] : List Nat)) {p q : PositionedCap}
    (hp : p ∈ positionedCaps B) (hq : q ∈ positionedCaps B)
    (hne : p.root B ≠ q.root B) (hsep : SeparateBlocks B p q) :
    capCyclePairFacts B p q := by
  have h0 := List.all_eq_true.mp capCyclePairCheck_ok B hB
  have h1 := List.all_eq_true.mp h0 p hp
  have h2 := List.all_eq_true.mp h1 q hq
  simpa [hne,hsep] using h2

/-- A closed walk of actual, distinct BBI roots, decorated by their actual
short caps.  Owner vertices need not be assumed distinct. -/
structure RootedCapCycle (B : Nat) where
  length : Nat
  positive : 0 < length
  owner : Fin length → Fin B
  cap : Fin length → PositionedCap
  cap_mem : ∀ i, cap i ∈ positionedCaps B
  root_eq : ∀ i, (cap i).root B =
    {(owner i).val, (owner (finRotate length i)).val}
  roots_injective : Function.Injective (fun i => (cap i).root B)
  separate : ∀ i j, i ≠ j → SeparateBlocks B (cap i) (cap j)

namespace RootedCapCycle

variable {B : Nat} (C : RootedCapCycle B)

def zero : Fin C.length := ⟨0,C.positive⟩

def weight (i : Fin C.length) : Nat := capWeight (C.cap i).cap

def weights : List Nat := List.ofFn C.weight

def total : Nat := ∑ i : Fin C.length, C.weight i

/-- This is literally the prefix of the cap weights in the actual walk,
so it can be regrouped into the original mixed-fan runs. -/
def prefixWeight (t : Nat) : Nat := (C.weights.take t).sum

def stepIndex (t : Nat) : Fin C.length :=
  ⟨t % C.length,Nat.mod_lt _ C.positive⟩

def ownerAt (t : Nat) : Fin B := C.owner (C.stepIndex t)

def Forward (i : Fin C.length) : Prop :=
  (C.owner i).val = capStart B (C.cap i)

/-- `true` means that the actual mixed walk traverses every cap backwards
relative to the given original-owner order. -/
def reversed : Bool :=
  decide ((C.owner C.zero).val ≠ capStart B (C.cap C.zero))

abbrev direction : Bool := C.reversed

private theorem single (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) : capCycleSingleFacts B (C.cap i) :=
  cap_cycle_single hB (C.cap_mem i)

theorem first_lt (hB : B ∈ ([11,12,13] : List Nat)) (i : Fin C.length) :
    (C.cap i).first < B := (C.single hB i).1

theorem weight_pos (i : Fin C.length) : 0 < C.weight i := by
  simp [weight,capWeight]

theorem weight_lt (hB : B ∈ ([11,12,13] : List Nat)) (i : Fin C.length) :
    C.weight i < B := (C.single hB i).2.2.1

theorem start_ne_end (hB : B ∈ ([11,12,13] : List Nat)) (i : Fin C.length) :
    capStart B (C.cap i) ≠ capEnd B (C.cap i) := (C.single hB i).2.2.2.1

private theorem pair (hB : B ∈ ([11,12,13] : List Nat))
    (i j : Fin C.length) (hij : i ≠ j) : capCyclePairFacts B (C.cap i) (C.cap j) :=
  cap_cycle_pair hB (C.cap_mem i) (C.cap_mem j)
    (fun h => hij (C.roots_injective h)) (C.separate i j hij)

private theorem unordered_pair_cases {s e u v : Nat} (hne : s ≠ e)
    (h : ({s,e} : Finset Nat) = {u,v}) :
    (u=s ∧ v=e) ∨ (u=e ∧ v=s) := by
  have hu : u=s ∨ u=e := by
    have hm : u ∈ ({s,e} : Finset Nat) := by rw [h]; simp
    simpa using hm
  have hs : s=u ∨ s=v := by
    have hm : s ∈ ({u,v} : Finset Nat) := by rw [← h]; simp
    simpa using hm
  have he : e=u ∨ e=v := by
    have hm : e ∈ ({u,v} : Finset Nat) := by rw [← h]; simp
    simpa using hm
  rcases hu with hu | hu
  · exact Or.inl ⟨hu,by omega⟩
  · exact Or.inr ⟨hu,by omega⟩

theorem endpoint_cases (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) :
    ((C.owner i).val=capStart B (C.cap i) ∧
      (C.owner (finRotate C.length i)).val=capEnd B (C.cap i)) ∨
    ((C.owner i).val=capEnd B (C.cap i) ∧
      (C.owner (finRotate C.length i)).val=capStart B (C.cap i)) := by
  apply unordered_pair_cases (C.start_ne_end hB i)
  exact C.root_eq i

theorem owner_step_ne (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) : C.owner i ≠ C.owner (finRotate C.length i) := by
  intro heq
  have hv := congrArg Fin.val heq
  have hn := C.start_ne_end hB i
  rcases C.endpoint_cases hB i with hf | hr <;> omega

theorem index_step_ne (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) : i ≠ finRotate C.length i := by
  intro heq
  exact C.owner_step_ne hB i (congrArg C.owner heq)

private theorem endpoints_of_forward (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) (hf : C.Forward i) :
    (C.owner i).val=capStart B (C.cap i) ∧
      (C.owner (finRotate C.length i)).val=capEnd B (C.cap i) := by
  rcases C.endpoint_cases hB i with h | h
  · exact h
  · exact False.elim (C.start_ne_end hB i (hf.symm.trans h.1))

private theorem endpoints_of_not_forward (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) (hf : ¬ C.Forward i) :
    (C.owner i).val=capEnd B (C.cap i) ∧
      (C.owner (finRotate C.length i)).val=capStart B (C.cap i) := by
  rcases C.endpoint_cases hB i with h | h
  · exact False.elim (hf h.1)
  · exact h

/-- A change of direction would make consecutive caps share their starts
or their ends.  The finite pair lemma rules out exactly these two cases. -/
theorem forward_next_iff (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) : C.Forward (finRotate C.length i) ↔ C.Forward i := by
  classical
  have hp := C.pair hB i (finRotate C.length i) (C.index_step_ne hB i)
  constructor
  · intro hn
    by_contra hi
    have hback := C.endpoints_of_not_forward hB i hi
    exact hp.1 (hback.2.symm.trans hn)
  · intro hi
    by_contra hn
    have hforward := C.endpoints_of_forward hB i hi
    have hback := C.endpoints_of_not_forward hB (finRotate C.length i) hn
    exact hp.2.1 (hforward.2.symm.trans hback.1)

theorem forward_iff_zero (hB : B ∈ ([11,12,13] : List Nat))
    (i : Fin C.length) : C.Forward i ↔ C.Forward C.zero := by
  have hs : ∀ t : Nat,
      C.Forward ((finRotate C.length)^[t] C.zero) ↔ C.Forward C.zero := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (C.forward_next_iff hB _).trans ih
  have hi : (finRotate C.length)^[i.val] C.zero=i := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    simp [zero,Nat.mod_eq_of_lt i.isLt]
  simpa only [hi] using hs i.val

theorem forward_endpoints (hB : B ∈ ([11,12,13] : List Nat))
    (hr : C.reversed=false) (i : Fin C.length) :
    (C.owner i).val=capStart B (C.cap i) ∧
      (C.owner (finRotate C.length i)).val=capEnd B (C.cap i) := by
  apply C.endpoints_of_forward hB i
  apply (C.forward_iff_zero hB i).mpr
  simpa [reversed,Forward] using hr

theorem reverse_endpoints (hB : B ∈ ([11,12,13] : List Nat))
    (hr : C.reversed=true) (i : Fin C.length) :
    (C.owner i).val=capEnd B (C.cap i) ∧
      (C.owner (finRotate C.length i)).val=capStart B (C.cap i) := by
  apply C.endpoints_of_not_forward hB i
  intro hf
  have hz := (C.forward_iff_zero hB i).mp hf
  have hn : ¬ C.Forward C.zero := by simpa [reversed,Forward] using hr
  exact hn hz

/-- Simplicity of the owner walk is an output of separated actual roots,
not an additional premise on the mixed-cycle extraction. -/
theorem owner_injective (hB : B ∈ ([11,12,13] : List Nat)) :
    Function.Injective C.owner := by
  intro i j hij
  by_contra hne
  have hp := C.pair hB i j hne
  have hv := congrArg Fin.val hij
  cases hr : C.reversed with
  | false =>
      have hi := (C.forward_endpoints hB hr i).1
      have hj := (C.forward_endpoints hB hr j).1
      exact hp.1 (hi.symm.trans (hv.trans hj))
  | true =>
      have hi := (C.reverse_endpoints hB hr i).1
      have hj := (C.reverse_endpoints hB hr j).1
      exact hp.2.1 (hi.symm.trans (hv.trans hj))

/-- The actual first owner of each positioned cap, with no residual
modulo on its `first` field. -/
theorem cap_start (hB : B ∈ ([11,12,13] : List Nat)) (i : Fin C.length) :
    if C.reversed then (C.cap i).first=(C.owner (finRotate C.length i)).val
    else (C.cap i).first=(C.owner i).val := by
  cases hr : C.reversed with
  | false =>
      have h := (C.forward_endpoints hB hr i).1.symm
      simpa [hr,capStart,Nat.mod_eq_of_lt (C.first_lt hB i)] using h
  | true =>
      have h := (C.reverse_endpoints hB hr i).2.symm
      simpa [hr,capStart,Nat.mod_eq_of_lt (C.first_lt hB i)] using h

theorem owner_step (hB : B ∈ ([11,12,13] : List Nat)) (i : Fin C.length) :
    if C.reversed then
      (C.owner i).val=((C.owner (finRotate C.length i)).val+C.weight i)%B
    else (C.owner (finRotate C.length i)).val=((C.owner i).val+C.weight i)%B := by
  cases hr : C.reversed with
  | false =>
      have hs : (C.cap i).first=(C.owner i).val := by
        simpa [hr] using C.cap_start hB i
      have he := (C.forward_endpoints hB hr i).2
      simpa [hr,capEnd,weight,hs] using he
  | true =>
      have hs : (C.cap i).first=(C.owner (finRotate C.length i)).val := by
        simpa [hr] using C.cap_start hB i
      have he := (C.reverse_endpoints hB hr i).1
      simpa [hr,capEnd,weight,hs] using he

theorem slots_pairwise_disjoint (hB : B ∈ ([11,12,13] : List Nat))
    (i j : Fin C.length) (hij : i ≠ j) :
    Disjoint (capSlots B (C.cap i)) (capSlots B (C.cap j)) :=
  (C.pair hB i j hij).2.2

theorem total_le (hB : B ∈ ([11,12,13] : List Nat)) : C.total ≤ B := by
  classical
  let occupied : Finset Nat :=
    Finset.univ.biUnion (fun i : Fin C.length => capSlots B (C.cap i))
  have hcard : occupied.card=∑ i : Fin C.length, (capSlots B (C.cap i)).card := by
    apply Finset.card_biUnion
    intro i _ j _ hij
    exact C.slots_pairwise_disjoint hB i j hij
  have hsub : occupied ⊆ Finset.range B := by
    intro a ha
    obtain ⟨i,_,hai⟩ := Finset.mem_biUnion.mp ha
    exact (C.single hB i).2.2.2.2.2 hai
  calc
    C.total = ∑ i : Fin C.length, (capSlots B (C.cap i)).card := by
      apply Finset.sum_congr rfl
      intro i _
      exact (C.single hB i).2.2.2.2.1.symm
    _ = occupied.card := hcard.symm
    _ ≤ (Finset.range B).card := Finset.card_le_card hsub
    _ = B := Finset.card_range B

theorem total_pos : 0 < C.total := by
  have hle : C.weight C.zero ≤ C.total :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (C.weight i)) (Finset.mem_univ C.zero)
  exact lt_of_lt_of_le (C.weight_pos C.zero) hle

@[simp] theorem stepIndex_zero : C.stepIndex 0=C.zero := by
  apply Fin.ext
  simp [stepIndex,zero]

@[simp] theorem stepIndex_length : C.stepIndex C.length=C.zero := by
  apply Fin.ext
  simp [stepIndex,zero]

theorem stepIndex_of_lt (t : Nat) (ht : t<C.length) :
    C.stepIndex t=⟨t,ht⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt ht

theorem stepIndex_succ (t : Nat) :
    C.stepIndex (t+1)=finRotate C.length (C.stepIndex t) := by
  apply Fin.ext
  rw [finRotate_val]
  simp only [stepIndex,Nat.mod_add_mod]

@[simp] theorem ownerAt_zero : C.ownerAt 0=C.owner C.zero := by
  simp [ownerAt]

@[simp] theorem ownerAt_length : C.ownerAt C.length=C.ownerAt 0 := by
  simp [ownerAt]

private theorem sum_take_succ (xs : List Nat) {t : Nat} (ht : t<xs.length) :
    (xs.take (t+1)).sum=(xs.take t).sum+xs[t] := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons a xs ih =>
      cases t with
      | zero => simp
      | succ t =>
          have ht' : t<xs.length := by simpa using ht
          simpa [Nat.add_assoc] using congrArg (fun n => a+n) (ih ht')

@[simp] theorem prefixWeight_zero : C.prefixWeight 0=0 := by
  simp [prefixWeight]

theorem prefixWeight_succ (t : Nat) (ht : t<C.length) :
    C.prefixWeight (t+1)=C.prefixWeight t+C.weight (C.stepIndex t) := by
  have ht' : t<C.weights.length := by simpa [weights] using ht
  have hget : C.weights[t]=C.weight (C.stepIndex t) := by
    simp [weights,C.stepIndex_of_lt t ht]
  simpa only [prefixWeight,hget] using sum_take_succ C.weights ht'

@[simp] theorem prefixWeight_length : C.prefixWeight C.length=C.total := by
  have hlen : C.weights.length=C.length := by simp [weights]
  have htake : C.weights.take C.length=C.weights := by
    rw [← hlen,List.take_length]
  rw [prefixWeight,htake]
  simp [weights,total,List.sum_ofFn]

private def advance (rev : Bool) (B a t : Nat) : Nat :=
  if rev then (a+B-t%B)%B else (a+t)%B

private theorem advance_zero {B a : Nat} (ha : a<B) (rev : Bool) :
    advance rev B a 0=a := by
  cases rev <;> simp [advance,Nat.mod_eq_of_lt ha]

/-- All arithmetic in this tiny helper is Presburger arithmetic after
the three permitted owner counts are substituted. -/
private theorem advance_step {B a u v p w : Nat}
    (hB : B ∈ ([11,12,13] : List Nat)) (rev : Bool)
    (ha : a<B) (hu : u<B) (hv : v<B)
    (hp : u=advance rev B a p)
    (hs : if rev then u=(v+w)%B else v=(u+w)%B) :
    v=advance rev B a (p+w) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl | rfl | rfl <;>
    cases rev <;> simp [advance] at * <;> omega

/-- The literal cumulative owner formula, valid at the terminal seam as
well as at every actual cap index. -/
theorem owner_prefix (hB : B ∈ ([11,12,13] : List Nat)) (t : Nat)
    (ht : t≤C.length) :
    (C.ownerAt t).val =
      if C.reversed then
        ((C.ownerAt 0).val+B-C.prefixWeight t%B)%B
      else ((C.ownerAt 0).val+C.prefixWeight t)%B := by
  change (C.ownerAt t).val=advance C.reversed B (C.ownerAt 0).val (C.prefixWeight t)
  revert ht
  induction t with
  | zero =>
      intro ht
      rw [C.prefixWeight_zero,advance_zero (C.ownerAt 0).isLt]
  | succ t ih =>
      intro ht
      have hlt : t<C.length := by omega
      have hp := ih (by omega)
      have hs := C.owner_step hB (C.stepIndex t)
      have hs' : if C.reversed then
          (C.ownerAt t).val=((C.ownerAt (t+1)).val+C.weight (C.stepIndex t))%B
        else (C.ownerAt (t+1)).val=((C.ownerAt t).val+C.weight (C.stepIndex t))%B := by
        simpa only [ownerAt,C.stepIndex_succ] using hs
      rw [C.prefixWeight_succ t hlt]
      exact advance_step hB C.reversed (C.ownerAt 0).isLt
        (C.ownerAt t).isLt (C.ownerAt (t+1)).isLt hp hs'

private theorem advance_closed {B a t : Nat}
    (hB : B ∈ ([11,12,13] : List Nat)) (rev : Bool)
    (ha : a<B) (ht : 0<t) (hbound : t≤B) (hclose : a=advance rev B a t) : t=B := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl | rfl | rfl <;>
    cases rev <;> simp [advance] at * <;> omega

/-- Separation supplies the upper bound, and closing the nonempty walk
supplies the nonzero multiple of B.  The total is thus exactly B. -/
theorem sum_weight_eq (hB : B ∈ ([11,12,13] : List Nat)) :
    (∑ i : Fin C.length, capWeight (C.cap i).cap)=B := by
  have hc := C.owner_prefix hB C.length (le_refl _)
  rw [C.ownerAt_length,C.prefixWeight_length] at hc
  exact advance_closed hB C.reversed (C.ownerAt 0).isLt
    C.total_pos (C.total_le hB) hc

theorem total_eq (hB : B ∈ ([11,12,13] : List Nat)) :
    (List.ofFn (fun i : Fin C.length => capWeight (C.cap i).cap)).sum=B := by
  rw [List.sum_ofFn]
  exact C.sum_weight_eq hB

theorem prefixWeight_total (hB : B ∈ ([11,12,13] : List Nat)) :
    C.prefixWeight C.length=B := by
  rw [C.prefixWeight_length]
  exact C.sum_weight_eq hB

/-- Signed integer form for geometric lifts. -/
theorem owner_prefix_int (hB : B ∈ ([11,12,13] : List Nat))
    (t : Nat) (ht : t≤C.length) :
    ((C.ownerAt t).val : Int) =
      (((C.ownerAt 0).val : Int) +
        (if C.reversed then -(C.prefixWeight t : Int) else (C.prefixWeight t : Int))) %
        (B : Int) := by
  have h := C.owner_prefix hB t ht
  have ha := (C.ownerAt 0).isLt
  have hv := (C.ownerAt t).isLt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl | rfl | rfl <;>
    cases hr : C.reversed <;> simp [hr] at * <;>
    omega

end RootedCapCycle
end DiskCovering.N18.Lower.Classification.Census
