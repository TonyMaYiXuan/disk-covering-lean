module

public import DiskCovering.N17.Lower.Residual.RolePhysical

@[expose] public section

/-! One finite rational proof language for every B11/B12/B13 phase row and
cosine domain.  Atoms are genuine gap bounds and checked original rod paths.
The whole-circle equality is retained with an unrestricted rational multiplier.
-/

namespace DiskCovering.N17.Lower.Residual.Roles

open scoped BigOperators
open Energy.Graph.Exact.SparseGram

noncomputable def linear {b : Nat} (c : Fin b → ℚ) (gap : Fin b → ℝ) : ℝ :=
  ∑ j,(c j : ℝ)*gap j

def basis (i : Nat) {b : Nat} (j : Fin b) : ℚ := if j.val=i then 1 else 0
def prefixCoefficient (i : Nat) {b : Nat} (j : Fin b) : ℚ := if j.val < i then 1 else 0

theorem linear_basis {b : Nat} (i : Fin b) (gap : Fin b → ℝ) :
    linear (basis i.val) gap=gap i := by
  simpa only [linear,basis,Rat.cast_one,one_mul] using phaseAtom_eval i 1 gap

theorem linear_prefix {b : Nat} (i : Nat) (gap : Fin b → ℝ) :
    linear (prefixCoefficient i) gap=«prefix» gap i := by
  unfold linear prefixCoefficient «prefix»
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp

theorem linear_neg {b : Nat} (c : Fin b → ℚ) (gap : Fin b → ℝ) :
    linear (fun j => -c j) gap= -linear c gap := by
  simp only [linear,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem linear_sub {b : Nat} (c d : Fin b → ℚ) (gap : Fin b → ℝ) :
    linear (fun j => c j-d j) gap=linear c gap-linear d gap := by
  simp only [linear,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

inductive Atom where
  | gapLower (index : Nat)
  | gapUpper (index : Nat)
  | rodArc (edge : RodArc)

def Atom.coefficient {b : Nat} : Atom → Fin b → ℚ
  | .gapLower i,j => -basis i j
  | .gapUpper i,j => basis i j
  | .rodArc e,j => prefixCoefficient e.target j-prefixCoefficient e.source j

def Atom.rhs : Atom → ℚ
  | .gapLower _ => 0
  | .gapUpper _ => A
  | .rodArc e => e.rhs

def Atom.check (g : Graph) : Atom → Bool
  | .gapLower i | .gapUpper i => decide (i < g.b)
  | .rodArc e => e.check g

theorem Atom.sound {g : Graph} (a : Atom) (ha : a.check g=true)
    (X : PhysicalRealization g) : linear a.coefficient X.gap≤(a.rhs : ℝ) := by
  cases a with
  | gapLower i =>
    have hi : i < g.b := of_decide_eq_true ha
    change linear (fun j => -basis i j) X.gap ≤ ((0 : ℚ) : ℝ)
    simp only [Rat.cast_zero]
    rw [linear_neg, linear_basis (⟨i,hi⟩ : Fin g.b)]
    linarith [X.gap_nonneg ⟨i,hi⟩]
  | gapUpper i =>
    have hi : i < g.b := of_decide_eq_true ha
    change linear (basis i) X.gap ≤ (A : ℝ)
    rw [linear_basis (⟨i,hi⟩ : Fin g.b)]
    exact X.gap_upper ⟨i,hi⟩
  | rodArc e =>
    change linear (fun j => prefixCoefficient e.target j - prefixCoefficient e.source j) X.gap ≤ (e.rhs : ℝ)
    rw [linear_sub, linear_prefix, linear_prefix]
    exact e.sound ha X

structure BoundRecord where
  target : Array ℚ
  rhs : ℚ
  weights : Array ℚ
  whole : ℚ

def BoundRecord.coefficient (r : BoundRecord) {b : Nat} (j : Fin b) : ℚ :=
  r.target.getD j.val 0

def BoundRecord.check (r : BoundRecord) (g : Graph) (atoms : Array Atom) : Bool :=
  decide (r.target.size=g.b ∧ r.weights.size=atoms.size ∧
    (∀ k : Fin atoms.size,0≤r.weights.getD k.val 0) ∧
    (∀ k : Fin atoms.size,r.weights.getD k.val 0≠0 → (atoms[k.val]).check g=true) ∧
    (∀ j : Fin g.b,r.coefficient j=r.whole+
      ∑ k : Fin atoms.size,r.weights.getD k.val 0*(atoms[k.val]).coefficient j) ∧
    r.whole+(∑ k : Fin atoms.size,r.weights.getD k.val 0*(atoms[k.val]).rhs)≤r.rhs)

theorem BoundRecord.sound (r : BoundRecord) (g : Graph) (atoms : Array Atom)
    (hc : r.check g atoms=true) (X : PhysicalRealization g) :
    linear r.coefficient X.gap≤(r.rhs : ℝ) := by
  have hh : r.target.size=g.b ∧ r.weights.size=atoms.size ∧
      (∀ k : Fin atoms.size,0≤r.weights.getD k.val 0) ∧
      (∀ k : Fin atoms.size,r.weights.getD k.val 0≠0 → (atoms[k.val]).check g=true) ∧
      (∀ j : Fin g.b,r.coefficient j=r.whole+
        ∑ k : Fin atoms.size,r.weights.getD k.val 0*(atoms[k.val]).coefficient j) ∧
      r.whole+(∑ k : Fin atoms.size,r.weights.getD k.val 0*(atoms[k.val]).rhs)≤r.rhs :=
    of_decide_eq_true hc
  obtain ⟨_,_,hweight,hatom,hcoef,hbudget⟩ := hh
  have hid : linear r.coefficient X.gap=(r.whole : ℝ)+
      ∑ k : Fin atoms.size,(r.weights.getD k.val 0 : ℝ)*linear (atoms[k.val]).coefficient X.gap := by
    unfold linear
    simp_rw [hcoef,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,add_mul,
      Finset.sum_add_distrib,Finset.sum_mul]
    rw [← Finset.mul_sum,X.gap_sum,mul_one]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsum : (∑ k : Fin atoms.size,(r.weights.getD k.val 0 : ℝ)*
      linear (atoms[k.val]).coefficient X.gap)≤
      ∑ k : Fin atoms.size,(r.weights.getD k.val 0 : ℝ)*((atoms[k.val]).rhs : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases hz : r.weights.getD k.val 0=0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left ((atoms[k.val]).sound (hatom k hz) X)
        (by exact_mod_cast hweight k)
  have hr : (r.whole : ℝ)+
      (∑ k : Fin atoms.size,(r.weights.getD k.val 0 : ℝ)*((atoms[k.val]).rhs : ℝ))≤(r.rhs : ℝ) := by
    exact_mod_cast hbudget
  rw [hid]
  linarith

structure Bundle where
  graph : Graph
  atoms : Array Atom
  records : Array BoundRecord

def Bundle.check (B : Bundle) (input : Input) : Bool :=
  B.graph.check input && decide (∀ k : Fin B.records.size,(B.records[k.val]).check B.graph B.atoms=true)

def Bundle.boundCheck (B : Bundle) (target : Fin B.graph.b → ℚ) (rhs : ℚ) : Bool :=
  decide (∃ k : Fin B.records.size,
    (∀ j : Fin B.graph.b,(B.records[k.val]).coefficient j=target j) ∧ (B.records[k.val]).rhs≤rhs)

theorem Bundle.bound_sound (B : Bundle) (input : Input) (hB : B.check input=true)
    (target : Fin B.graph.b → ℚ) (rhs : ℚ) (hc : B.boundCheck target rhs=true)
    (X : PhysicalRealization B.graph) : linear target X.gap≤(rhs : ℝ) := by
  have hb : ∀ k : Fin B.records.size,(B.records[k.val]).check B.graph B.atoms=true := by
    have h := hB
    simp only [Bundle.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hh : ∃ k : Fin B.records.size,
      (∀ j : Fin B.graph.b,(B.records[k.val]).coefficient j=target j) ∧ (B.records[k.val]).rhs≤rhs :=
    of_decide_eq_true hc
  obtain ⟨k,hcoef,hrhs⟩ := hh
  have h := (B.records[k.val]).sound B.graph B.atoms (hb k) X
  have he : (B.records[k.val]).coefficient=target := funext hcoef
  rw [he] at h
  exact h.trans (by exact_mod_cast hrhs)

end DiskCovering.N17.Lower.Residual.Roles
