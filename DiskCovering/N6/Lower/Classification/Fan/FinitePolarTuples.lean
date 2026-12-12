module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate

abbrev Tuple := Fin 4 → Fin 6

def sortTuple (t : Tuple) : Tuple := t ∘ _root_.Tuple.sort t

theorem sortTuple_idempotent (t : Tuple) : sortTuple (sortTuple t) = sortTuple t := by
  have h : _root_.Tuple.sort (sortTuple t) = Equiv.refl _ :=
    _root_.Tuple.sort_eq_refl_iff_monotone.mpr (_root_.Tuple.monotone_sort t)
  change sortTuple t ∘ _root_.Tuple.sort (sortTuple t) = sortTuple t
  rw [h, Equiv.coe_refl, Function.comp_id]

/-- Nondecreasing tuples, including those with repeated entries. -/
def representatives : Finset Tuple :=
  Finset.univ.filter fun t => ∀ i : Fin 3, t i.castSucc ≤ t i.succ

theorem sortTuple_mem (t : Tuple) : sortTuple t ∈ representatives := by
  unfold representatives
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
    _root_.Tuple.monotone_sort t (Fin.castSucc_le_succ i)⟩

set_option maxRecDepth 8192 in
theorem representatives_card : representatives.card = 126 := by
  decide +kernel

/-- Traverse the representatives once, using the finset's bounded quantifier. -/
def checkRepresentatives (check : Tuple → Bool) : Bool :=
  @decide (∀ t ∈ representatives, check t = true) Finset.decidableDforallFinset

theorem checkRepresentatives_sound (check : Tuple → Bool)
    (hcheck : checkRepresentatives check = true)
    (hsort : ∀ t, check (sortTuple t) = check t) (t : Tuple) : check t = true := by
  have h := @of_decide_eq_true (∀ u ∈ representatives, check u = true)
    Finset.decidableDforallFinset hcheck
  rw [← hsort t]
  exact h (sortTuple t) (sortTuple_mem t)

end DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
