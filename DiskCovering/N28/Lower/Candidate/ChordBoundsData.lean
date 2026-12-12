module

public import DiskCovering.N28.Lower.Candidate.Network
public import DiskCovering.N28.Lower.Candidate.ResponseData
public import Mathlib.Logic.Equiv.Fin.Rotate
meta import DiskCovering.N28.Lower.Candidate.Network
meta import DiskCovering.N28.Lower.Candidate.ResponseData

@[expose] public section

/-! The cyclic antiderivative of every dyadic rod response is checked with
its original integer numerator. The fixed median only chooses an additive
constant and is used for both the difference and the norm bound. -/
namespace DiskCovering.N28.Lower.Candidate.ChordBudget
open scoped BigOperators
open DiskCovering.N28.Lower.Candidate.Response

def fullQ (v : Fin 71) (j : Fin 16) : ℚ :=
  if h : v.val < 55 then responseQ ⟨v.val,h⟩ j else if v.val = 55+j.val then 1 else 0

def diff (e : Fin 113) (j : Fin 16) : ℚ := fullQ (rods e).1 j - fullQ (rods e).2 j

def fullNum (v : Fin 71) (j : Fin 16) : Int :=
  if h : v.val < 55 then responseQNum ⟨v.val,h⟩ j
  else if v.val = 55+j.val then 2^80 else 0

theorem fullQ_eq (v : Fin 71) (j : Fin 16) :
    fullQ v j = (fullNum v j : ℚ) / 2^80 := by
  by_cases h : v.val < 55
  · simp [fullQ, fullNum, h, responseQ, ration]
  · by_cases hv : v.val = 55+j.val <;> norm_num [fullQ, fullNum, h, hv]

def diffNum (e : Fin 113) (j : Fin 16) : Int :=
  fullNum (rods e).1 j - fullNum (rods e).2 j

def prefixNum (e : Fin 113) (j : Fin 16) : Int :=
  ∑ k : Fin 16, if k ≤ j then diffNum e k else 0

def flowNum (e : Fin 113) (j : Fin 16) : Int :=
  prefixNum e j - prefixNum e (median e)

def flowQ (e : Fin 113) (j : Fin 16) : ℚ := (flowNum e j : ℚ) / 2^80

private theorem transport_replay : ∀ e : Fin 113,
    (∀ j, diffNum e j = flowNum e j-flowNum e ((finRotate 16).symm j)) ∧
    100 * (∑ j, |flowNum e j|) ≤ 119 * 2^80 := by native_decide

theorem transport_table : ∀ e : Fin 113,
    (∀ j, diff e j = flowQ e j-flowQ e ((finRotate 16).symm j)) ∧
    (∑ j, |flowQ e j|) ≤ 119/100 := by
  intro e
  constructor
  · intro j
    have hk := congrArg (fun n : Int => (n : ℚ) / 2^80) ((transport_replay e).1 j)
    simpa only [diffNum, Int.cast_sub, sub_div, ← fullQ_eq, flowQ, diff] using hk
  · have hk : (100 : ℚ) * (∑ j, |(flowNum e j : ℚ)|) ≤ 119 * 2^80 := by
      exact_mod_cast (transport_replay e).2
    simp only [flowQ, abs_div, abs_of_nonneg (show (0 : ℚ) ≤ 2^80 by positivity), ← Finset.sum_div]
    apply (div_le_iff₀ (show (0 : ℚ) < 2^80 by positivity)).2
    linarith [hk]

end DiskCovering.N28.Lower.Candidate.ChordBudget
