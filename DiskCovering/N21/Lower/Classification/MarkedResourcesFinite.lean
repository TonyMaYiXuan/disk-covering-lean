module

public import DiskCovering.N21.Lower.Classification.MarkedLines
meta import DiskCovering.N21.Lower.Classification.MarkedLines

@[expose] public section

/-! Finite gates and support lines for the marked resource budget. -/

namespace DiskCovering.N21.Lower.Classification.MarkedResources

open DiskCovering.N21.Lower.Classification.Capacity
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def codeKind {k K : ℕ} (owner : Fin k → Fin K) (q : Fin k) (j : Fin K) : CapacityKind :=
  if (∀ i i', owner i=j → owner i'=j → i=i') then
    if (∃ i, owner i=j ∧ (i=q ∨ finRotate k i=q)) then .markedSingle else .single
  else if (∀ i, owner i=j → i=q ∨ finRotate k i=q) then .markedDouble else .repeated

def intercept : CapacityKind → ℚ
  | .single => 223881/1000000
  | .repeated => 289163/1000000
  | .markedSingle => 181957/1000000
  | .markedDouble => 266595/1000000
  | .markedRepeated => 289163/1000000

def budget {k K : ℕ} (B : ℕ) (owner : Fin k → Fin K) (q : Fin k) : ℚ :=
  (∑ j, intercept (codeKind owner q j))-
    (1-((B-K : ℕ) : ℚ)*Capacity.ScalarPointCertificate.rationalCap)

private def marked {k : ℕ} (q i : Fin k) : Prop := i = q ∨ finRotate k i = q

private instance {k : ℕ} (q i : Fin k) : Decidable (marked q i) := by
  unfold marked
  infer_instance

private def fiberKind {k : ℕ} (q : Fin k) (s : Finset (Fin k)) : CapacityKind :=
  if ∀ i ∈ s, ∀ j ∈ s, i = j then
    if ∃ i ∈ s, marked q i then .markedSingle else .single
  else if ∀ i ∈ s, marked q i then .markedDouble else .repeated

private def edgeCharge {k : ℕ} (q i : Fin k) : ℚ :=
  (if marked q i then 181957 / 1000000 else 223881 / 1000000) - 9 / 100

private def fiberCharge {k : ℕ} (q : Fin k) (s : Finset (Fin k)) : ℚ :=
  9 / 100 + ∑ i ∈ s, edgeCharge q i

private theorem fiber_bound {k : ℕ} (hk : k = 6 ∨ k = 7) :
    ∀ (q : Fin k) (s : Finset (Fin k)), s.Nonempty →
      intercept (fiberKind q s) ≤ fiberCharge q s := by
  rcases hk with rfl | rfl <;> native_decide

private theorem charge_bound {k : ℕ} (hk : k = 6 ∨ k = 7) :
    ∀ q : Fin k, (∑ i, edgeCharge q i) =
      (k : ℚ) * (223881 / 1000000 - 9 / 100) - 2 * (41924 / 1000000) := by
  rcases hk with rfl | rfl <;> native_decide

/-- Charge each occupied owner once and each of its edges once. The
local inequalities only enumerate subsets of one six- or seven-edge ring. -/
private theorem budget_bound {k K : ℕ} (B : ℕ) (hk : k = 6 ∨ k = 7)
    (owner : Fin k → Fin K) (ho : Function.Surjective owner) (q : Fin k) :
    budget B owner q ≤ (K : ℚ) * (9 / 100) +
      (k : ℚ) * (223881 / 1000000 - 9 / 100) - 2 * (41924 / 1000000) -
      (1 - ((B - K : ℕ) : ℚ) * Capacity.ScalarPointCertificate.rationalCap) := by
  let fiber (j : Fin K) := Finset.univ.filter fun i => owner i = j
  have hkind (j : Fin K) : codeKind owner q j = fiberKind q (fiber j) := by
    have hunique : (∀ i i', owner i = j → owner i' = j → i = i') ↔
        (∀ i, owner i = j → ∀ i', owner i' = j → i = i') :=
      ⟨fun h i hi i' hi' => h i i' hi hi', fun h i i' hi hi' => h i hi i' hi'⟩
    simp [codeKind, fiberKind, fiber, marked, hunique]
  have hcharge (j : Fin K) : intercept (codeKind owner q j) ≤ fiberCharge q (fiber j) := by
    obtain ⟨i, hi⟩ := ho j
    rw [hkind]
    exact fiber_bound hk q (fiber j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsum : (∑ j, ∑ i ∈ fiber j, edgeCharge q i) = ∑ i, edgeCharge q i :=
    Finset.sum_fiberwise Finset.univ owner (edgeCharge q)
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcharge j)
  simp only [fiberCharge, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [hsum, charge_bound hk q] at h
  unfold budget
  linarith only [h]

theorem b13_k6_checked : ∀ owner : Fin 7 → Fin 6, Function.Surjective owner →
    ∀ q, budget 13 owner q < 1 := by
  intro owner ho q
  refine (budget_bound 13 (Or.inr rfl) owner ho q).trans_lt ?_
  norm_num [Capacity.ScalarPointCertificate.rationalCap]

theorem b13_k7_checked : ∀ owner : Fin 7 → Fin 7, Function.Surjective owner →
    ∀ q, budget 13 owner q < 1 := by
  intro owner ho q
  refine (budget_bound 13 (Or.inr rfl) owner ho q).trans_lt ?_
  norm_num [Capacity.ScalarPointCertificate.rationalCap]

theorem b14_k6_checked : ∀ owner : Fin 6 → Fin 6, Function.Surjective owner →
    ∀ q, budget 14 owner q < 1 := by
  intro owner ho q
  refine (budget_bound 14 (Or.inl rfl) owner ho q).trans_lt ?_
  norm_num [Capacity.ScalarPointCertificate.rationalCap]

theorem finite_gate (B k K : ℕ)
    (h : (B=13 ∧ k=7 ∧ (K=6 ∨ K=7)) ∨ (B=14 ∧ k=6 ∧ K=6))
    (owner : Fin k → Fin K) (ho : Function.Surjective owner) (q : Fin k) :
    budget B owner q < 1 := by
  rcases h with ⟨rfl,rfl,hK⟩ | ⟨rfl,rfl,rfl⟩
  · rcases hK with rfl | rfl
    · exact b13_k6_checked owner ho q
    · exact b13_k7_checked owner ho q
  · exact b14_k6_checked owner ho q

theorem intercept_line (kind : CapacityKind) :
    CapacityLine kind 1 (intercept kind : ℝ) := by
  cases kind
  · simpa [intercept] using Capacity.SupportLines.b13F_line
  · simpa [intercept] using Capacity.SupportLines.b13G_line
  · simpa [intercept] using Capacity.MarkedLines.b13J_line
  · convert Capacity.MarkedLines.b13M_line using 1; norm_num [intercept]
  · intro a ha
    have hh := Capacity.SupportLines.b13G_line a
      (show capacityDomain .repeated a from ⟨ha.1, ha.2.1, by simp⟩)
    simpa [intercept, capacity] using hh

end DiskCovering.N21.Lower.Classification.MarkedResources
