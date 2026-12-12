module

public import DiskCovering.N13.Lower.Combinatorics.RootFace
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N13.Lower.Combinatorics.Orbit

open scoped BigOperators

/-- The first summand attaches a root triangle with its third vertex on
the boundary. The other summand exposes an interior vertex and subtracts
the forbidden gluing where the old root edge is already present. -/
def peel (t : Nat → Nat → Nat) (b i : Nat) : Nat :=
  (∑ k ∈ Finset.range (b-2), ∑ j ∈ Finset.range (i+1),
    i.choose j * t (k+2) j * t (b-k-1) (i-j)) +
    if i = 0 then 0 else i * (t (b+1) (i-1) -
      ∑ j ∈ Finset.range i, (i-1).choose j * t 3 j * t b (i-1-j))

def PeelingLaw (t : Nat → Nat → Nat) : Prop :=
  (∀ i, i ≤ 4 → t 2 i = (if i = 0 then 1 else 0)) ∧
  ∀ b i, 3 ≤ b → i ≤ 4 → b+i ≤ 13 → t b i = peel t b i

theorem peeling_unique {t u : Nat → Nat → Nat} (ht : PeelingLaw t) (hu : PeelingLaw u)
    (b i : Nat) (hb : 2 ≤ b) (hi : i ≤ 4) (hs : b+i ≤ 13) : t b i = u b i := by
  by_cases hd : b = 2
  · subst b
    exact (ht.1 i hi).trans (hu.1 i hi).symm
  have hthree : 3 ≤ b := by omega
  rw [ht.2 b i hthree hi hs, hu.2 b i hthree hi hs]
  unfold peel
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro k hk
    have hkr := Finset.mem_range.mp hk
    apply Finset.sum_congr rfl
    intro j hj
    have hjr := Finset.mem_range.mp hj
    rw [peeling_unique ht hu (k+2) j (by omega) (by omega) (by omega),
        peeling_unique ht hu (b-k-1) (i-j) (by omega) (by omega) (by omega)]
  · by_cases hz : i = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      apply congrArg (i * ·)
      apply congrArg₂ Nat.sub
      · exact peeling_unique ht hu (b+1) (i-1) (by omega) (by omega) (by omega)
      · apply Finset.sum_congr rfl
        intro j hj
        have hjr := Finset.mem_range.mp hj
        rw [peeling_unique ht hu 3 j (by omega) (by omega) (by omega),
            peeling_unique ht hu b (i-1-j) (by omega) (by omega) (by omega)]
termination_by (b+i)*6+i
decreasing_by all_goals omega

/-- Finite table; unspecified entries are outside the peeling proof's domain. -/
def peelingData : Array Nat :=
  #[0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    1, 0, 0, 0, 0,
    1, 1, 6, 78, 1632,
    2, 5, 40, 600, 13680,
    5, 21, 210, 3570, 88200,
    14, 84, 1008, 19152, 510048,
    42, 330, 4620, 97020, 2772000,
    132, 1287, 20592, 473616, 14455584,
    429, 5005, 90090, 2252250, 73153080,
    1430, 19448, 388960, 10501920, 0,
    4862, 75582, 1662804, 0, 0,
    16796, 293930, 0, 0, 0,
    58786, 0, 0, 0, 0]

def peelingValue (b i : Nat) : Nat := peelingData.getD (5*b+i) 0

def checkPeeling : Bool :=
  (List.range 5).all (fun i => decide (peelingValue 2 i = (if i = 0 then 1 else 0))) &&
    (List.range 14).all (fun b => (List.range 5).all (fun i =>
      decide (3 ≤ b → b+i ≤ 13 → peelingValue b i = peel peelingValue b i)))

theorem peelingData_valid : PeelingLaw peelingValue := by
  have h : checkPeeling = true := by decide +kernel
  unfold checkPeeling at h
  obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp hd i (List.mem_range.mpr (by omega)))
  · intro b i hb hi hn
    have hrow := List.all_eq_true.mp hs b (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true (List.all_eq_true.mp hrow i (List.mem_range.mpr (by omega)))) hb hn

theorem peeling_family_counts {t : Nat → Nat → Nat} (ht : PeelingLaw t) :
    t 9 4 = 73153080 ∧ t 10 3 = 10501920 ∧ t 11 2 = 1662804 ∧ t 12 1 = 293930 := by
  rw [peeling_unique ht peelingData_valid 9 4 (by decide) (by decide) (by decide),
      peeling_unique ht peelingData_valid 10 3 (by decide) (by decide) (by decide),
      peeling_unique ht peelingData_valid 11 2 (by decide) (by decide) (by decide),
      peeling_unique ht peelingData_valid 12 1 (by decide) (by decide) (by decide)]
  decide +kernel

end DiskCovering.N13.Lower.Combinatorics.Orbit

namespace DiskCovering.N13.Lower.Combinatorics.Orbit

/-- Distinct, valid labelled fibers of the recorded cardinalities exhaust
the target exactly when their sum attains its cardinality. -/
theorem covers_of_disjoint_mass {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (universeSet : Finset β) (fiber : α → Finset β)
    (hsub : ∀ a ∈ s, fiber a ⊆ universeSet)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (fiber a) (fiber b))
    (hmass : ∑ a ∈ s, (fiber a).card = universeSet.card) :
    s.biUnion fiber = universeSet := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.mp hx
    exact hsub a ha hm
  · rw [← hmass, Finset.card_biUnion]
    intro a ha b hb hab
    exact hsep a ha b hb hab

/-- It is enough to have an upper bound on each stabilizer. Then the
recorded mass of the orbit is a lower bound for its true number of labelled members. -/
theorem recorded_le_orbit (groupOrder orbitSize actual recorded : Nat)
    (horbit : orbitSize*actual = groupOrder) (hle : actual ≤ recorded)
    (hpositive : 0 < recorded) : groupOrder/recorded ≤ orbitSize := by
  have hmul : groupOrder < (orbitSize+1)*recorded := by
    calc
      groupOrder = orbitSize*actual := horbit.symm
      _ ≤ orbitSize*recorded := Nat.mul_le_mul_left _ hle
      _ < (orbitSize+1)*recorded := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hquot := (Nat.div_lt_iff_lt_mul hpositive).mpr hmul
  omega

theorem covers_of_lower_mass {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (universeSet : Finset β) (fiber : α → Finset β) (mass : α → Nat)
    (hsub : ∀ a ∈ s, fiber a ⊆ universeSet)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (fiber a) (fiber b))
    (hrow : ∀ a ∈ s, mass a ≤ (fiber a).card)
    (htotal : universeSet.card ≤ ∑ a ∈ s, mass a) : s.biUnion fiber = universeSet := by
  have heq : (s.biUnion fiber).card = ∑ a ∈ s, (fiber a).card := Finset.card_biUnion hsep
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp hx
    exact hsub a ha hm
  · rw [heq]
    exact htotal.trans (Finset.sum_le_sum hrow)

end DiskCovering.N13.Lower.Combinatorics.Orbit
