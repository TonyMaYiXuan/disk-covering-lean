module

public import DiskCovering.N23.Lower.Geometry.B13RingRelabel
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Geometry.B13RingRelabel
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Only the eight binary rim-face colours are checked here: 256 words.
The two deep stars each contribute four rim faces; their two shared
faces give at most two colour transitions.  This finite cyclic fact
forces the two four-edge intervals.  A distinguished nonjunction vertex
then has the two positions used by the analytic unique-five theorem.
No triangulation, geometric position, area, or matrix is enumerated. -/
namespace DiskCovering.N23.Lower.Classification.B13CyclicWords

open DiskCovering.N23.Lower.Geometry.B13RingPrice
open scoped BigOperators

def map8 (shift : Fin 8) (reversed : Bool) (i : Fin 8) : Fin 8 :=
  if reversed then ⟨(shift.val+8-i.val)%8,Nat.mod_lt _ (by decide)⟩
  else ⟨(shift.val+i.val)%8,Nat.mod_lt _ (by decide)⟩

def map13 (shift : Fin 13) (reversed : Bool) (i : Fin 13) : Fin 13 :=
  if reversed then ⟨(shift.val+13-i.val)%13,Nat.mod_lt _ (by decide)⟩
  else ⟨(shift.val+i.val)%13,Nat.mod_lt _ (by decide)⟩

theorem map8_bijective (s : Fin 8) (r : Bool) : Function.Bijective (map8 s r) := by
  have h : ∀ s : Fin 8, ∀ r : Bool, Function.Bijective (map8 s r) := by native_decide
  exact h s r

theorem map8_next (s : Fin 8) (r : Bool) (i : Fin 8) :
    map8 s r (finRotate 8 i)=
      if r then (finRotate 8).symm (map8 s r i) else finRotate 8 (map8 s r i) := by
  have h : ∀ s : Fin 8, ∀ r : Bool, ∀ i : Fin 8,
      map8 s r (finRotate 8 i)=
        if r then (finRotate 8).symm (map8 s r i) else finRotate 8 (map8 s r i) := by
    native_decide
  exact h s r i

theorem map13_bijective (s : Fin 13) (r : Bool) : Function.Bijective (map13 s r) := by
  have h : ∀ s : Fin 13, ∀ r : Bool, Function.Bijective (map13 s r) := by native_decide
  exact h s r

theorem map13_next (s : Fin 13) (r : Bool) (i : Fin 13) :
    map13 s r (finRotate 13 i)=
      if r then (finRotate 13).symm (map13 s r i) else finRotate 13 (map13 s r i) := by
  have h : ∀ s : Fin 13, ∀ r : Bool, ∀ i : Fin 13,
      map13 s r (finRotate 13 i)=
        if r then (finRotate 13).symm (map13 s r i) else finRotate 13 (map13 s r i) := by
    native_decide
  exact h s r i

noncomputable def outerEquiv (s : Fin 13) (r : Bool) : Equiv.Perm (Fin 13) :=
  Equiv.ofBijective (map13 s r) (map13_bijective s r)

def junction (w : Fin 8 → Bool) (i : Fin 8) : Prop :=
  w ((finRotate 8).symm i) ≠ w i

instance (w : Fin 8 → Bool) (i : Fin 8) : Decidable (junction w i) := inferInstanceAs
  (Decidable (w ((finRotate 8).symm i) ≠ w i))

def trueCount (w : Fin 8 → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin 8)).filter (fun i => w i=true)).card

def junctionCount (w : Fin 8 → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin 8)).filter (junction w)).card

def position (middle : Bool) : UniquePosition := if middle then .middle else .adjacent

def uniqueIndex : UniquePosition → Fin 8
  | .adjacent => 1
  | .middle => 2

def fan (p : UniquePosition) (i : Fin 8) : ℕ :=
  if i=0 ∨ i=4 ∨ i=uniqueIndex p then 1 else 2

def «prefix» (p : UniquePosition) (i : Fin 8) : ℕ :=
  ∑ j : Fin 8, (if j < i then fan p j else 0)

def middleIndex (p : UniquePosition) (i : Fin 8) : Fin 13 :=
  ⟨(«prefix» p i+1)%13,Nat.mod_lt _ (by decide)⟩

/-- This gate has 256 binary words and eight possible distinguished
vertices. Its witnesses are just sixteen rotations/reflections and the
two positions; the proof checks the stated cyclic equalities. -/
private theorem binary_gate : ∀ w : Fin 8 → Bool, ∀ t : Fin 8,
    trueCount w=4 → junctionCount w≤2 → ¬ junction w t →
    ∃ s : Fin 8, ∃ r : Bool, ∃ middle : Bool,
      map8 s r (uniqueIndex (position middle))=t ∧
      ∀ i : Fin 8, junction w (map8 s r i) ↔ i=0 ∨ i=4 := by
  native_decide

theorem force_two_positions (w : Fin 8 → Bool) (t : Fin 8)
    (hc : trueCount w=4) (hj : junctionCount w≤2) (ht : ¬ junction w t) :
    ∃ s : Fin 8, ∃ r : Bool, ∃ p : UniquePosition,
      map8 s r (uniqueIndex p)=t ∧
      ∀ i : Fin 8, junction w (map8 s r i) ↔ i=0 ∨ i=4 := by
  obtain ⟨s,r,m,ht,hj⟩ := binary_gate w t hc hj ht
  exact ⟨s,r,position m,ht,hj⟩

theorem force_fan_word (w : Fin 8 → Bool) (t : Fin 8) (f : Fin 8 → ℕ)
    (hc : trueCount w=4) (hj : junctionCount w≤2) (ht : ¬ junction w t)
    (hf : ∀ i,f i=if junction w i ∨ i=t then 1 else 2) :
    ∃ s : Fin 8, ∃ r : Bool, ∃ p : UniquePosition,
      map8 s r (uniqueIndex p)=t ∧ ∀ i,f (map8 s r i)=fan p i := by
  obtain ⟨s,r,p,ht,hj⟩ := force_two_positions w t hc hj ht
  refine ⟨s,r,p,ht,?_⟩
  intro i
  have he : map8 s r i=t ↔ i=uniqueIndex p := by
    rw [← ht]
    exact (map8_bijective s r).injective.eq_iff
  simp only [hf,hj i,he,fan,or_assoc]

theorem fan_positive (p : UniquePosition) (i : Fin 8) : 1 ≤ fan p i := by
  unfold fan
  split_ifs <;> omega

theorem fan_le_two (p : UniquePosition) (i : Fin 8) : fan p i ≤ 2 := by
  unfold fan
  split_ifs <;> omega

theorem fan_sum (p : UniquePosition) : (∑ i,fan p i)=13 := by
  cases p <;> decide

theorem fan_unique (p : UniquePosition) : fan p (uniqueIndex p)=1 := by
  simp only [fan,or_true,ite_true]

theorem prefix_zero (p : UniquePosition) : «prefix» p 0=0 := by simp [«prefix»]

theorem prefix_step (p : UniquePosition) (i : Fin 7) :
    «prefix» p i.succ=«prefix» p i.castSucc+fan p i.castSucc := by
  cases p <;> fin_cases i <;> decide

theorem prefix_special (p : UniquePosition) : «prefix» p (uniqueIndex p)=p.special.val := by
  cases p <;> decide

theorem prefix_lt (p : UniquePosition) (i : Fin 8) : «prefix» p i<13 := by
  cases p <;> fin_cases i <;> decide

theorem middle_index_injective (p : UniquePosition) : Function.Injective (middleIndex p) := by
  cases p <;> decide

theorem middle_members (p : UniquePosition) (j : Fin 13) :
    j∈p.marked ↔ ∃ i : Fin 8,fan p i=2 ∧ j=middleIndex p i := by
  simp only [middleIndex, «prefix», Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  cases p <;> fin_cases j <;> decide

end DiskCovering.N23.Lower.Classification.B13CyclicWords
