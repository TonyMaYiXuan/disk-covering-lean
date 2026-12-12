module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

/-!
# The exact 45 owner-central parent domains

This file proves the finite arithmetic classification.  Its geometric inputs
are explicitly named shell bounds, not conclusions hidden in a certificate.
In particular the B = 18 row is retained; its separate fully-paid exclusion
is not silently replaced by the one-free-owner B ≤ 17 estimate.
-/

namespace DiskCovering.N27.Lower.Classification

structure ParentDomain where
  owners : ℕ
  shell : ℕ
  deep : ℕ
  auxiliary : ℕ
  deriving DecidableEq, Repr

namespace ParentDomain

def Admissible (p : ParentDomain) : Prop :=
  14 ≤ p.owners ∧ p.owners ≤ 18 ∧
    (if p.owners ≤ 15 then 9 else 8) ≤ p.shell ∧
    1 ≤ p.deep ∧ p.owners + p.shell + p.deep + p.auxiliary ≤ 27

instance (p : ParentDomain) : Decidable p.Admissible := by
  unfold Admissible
  infer_instance

end ParentDomain

def parents : Finset ParentDomain :=
  (Finset.Icc 14 18).biUnion fun b =>
    (Finset.Icc (if b ≤ 15 then 9 else 8) (26 - b)).biUnion fun k =>
      (Finset.Icc 1 (27 - b - k)).biUnion fun d =>
        (Finset.Icc 0 (27 - b - k - d)).image fun a => ⟨b, k, d, a⟩

theorem parents_card : parents.card = 45 := by decide +kernel

theorem mem_parents_iff (p : ParentDomain) : p ∈ parents ↔ p.Admissible := by
  rcases p with ⟨b, k, d, a⟩
  dsimp only [ParentDomain.Admissible]
  constructor
  · intro h
    simp only [parents, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at h
    obtain ⟨b', hb, k', hk, d', hd, a', ha, he⟩ := h
    cases he
    exact ⟨hb.1, hb.2, hk.1, hd.1, by omega⟩
  · rintro ⟨hlo, hhi, hshell, hdeep, hbudget⟩
    simp only [parents, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    exact ⟨b, ⟨hlo, hhi⟩, k, ⟨hshell, by omega⟩, d, ⟨hdeep, by omega⟩,
      a, ⟨Nat.zero_le a, by omega⟩, rfl⟩

theorem mem_parents_of_counts {b k d a : ℕ}
    (hb0 : 14 ≤ b) (hb1 : b ≤ 18)
    (hk : (if b ≤ 15 then 9 else 8) ≤ k)
    (hd : 1 ≤ d) (hbudget : b + k + d + a ≤ 27) :
    (⟨b, k, d, a⟩ : ParentDomain) ∈ parents :=
  (mem_parents_iff _).mpr ⟨hb0, hb1, hk, hd, hbudget⟩

theorem eighteen_unique {p : ParentDomain} (hp : p ∈ parents)
    (hb : p.owners = 18) : p = ⟨18, 8, 1, 0⟩ := by
  obtain ⟨hb0, hb1, hk, hd, hbudget⟩ := (mem_parents_iff p).mp hp
  have hk8 : 8 ≤ p.shell := by simpa [hb] using hk
  have hks : p.shell = 8 := by omega
  have hds : p.deep = 1 := by omega
  have has : p.auxiliary = 0 := by omega
  cases p
  simp_all

theorem owners_fiber_card :
    (parents.filter fun p => p.owners = 14).card = 20 ∧
    (parents.filter fun p => p.owners = 15).card = 10 ∧
    (parents.filter fun p => p.owners = 16).card = 10 ∧
    (parents.filter fun p => p.owners = 17).card = 4 ∧
    (parents.filter fun p => p.owners = 18).card = 1 := by
  decide +kernel

def candidateParents : Finset ParentDomain :=
  parents.filter fun p => p.owners = 15 ∧ p.shell = 9

namespace PhaseParent

def first : ParentDomain := ⟨16, 9, 2, 0⟩
def second : ParentDomain := ⟨16, 10, 1, 0⟩
def third : ParentDomain := ⟨17, 8, 2, 0⟩
def fourth : ParentDomain := ⟨17, 9, 1, 0⟩

end PhaseParent

def phaseParents : Finset ParentDomain :=
  {PhaseParent.first, PhaseParent.second, PhaseParent.third, PhaseParent.fourth}

def otherParents : Finset ParentDomain :=
  parents.filter fun p => p ∉ candidateParents ∧ p ∉ phaseParents

theorem parent_group_sizes :
    candidateParents.card = 6 ∧ phaseParents.card = 4 ∧ otherParents.card = 35 := by
  decide +kernel

theorem phaseParents_subset : phaseParents ⊆ parents := by
  decide +kernel

theorem parent_partition {p : ParentDomain} (hp : p ∈ parents) :
    p ∈ candidateParents ∨ p ∈ phaseParents ∨ p ∈ otherParents := by
  by_cases hc : p ∈ candidateParents
  · exact Or.inl hc
  · by_cases hh : p ∈ phaseParents
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hp, hc, hh⟩))

end DiskCovering.N27.Lower.Classification
