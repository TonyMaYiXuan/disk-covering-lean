module

public import DiskCovering.N29.Lower.Classification.CensusAddresses
meta import DiskCovering.N29.Lower.Classification.CensusAddresses

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.CensusBits

def countBitsAux (bits count : Nat) : Nat :=
  if _zero : bits = 0 then count else countBitsAux (removeHigh bits) (count+1)
termination_by bits
decreasing_by exact removeHigh_lt _zero

def countBits (bits : Nat) := countBitsAux bits 0

private theorem countBitsAux_eq (bits : Nat) (acc : List Nat) :
    countBitsAux bits acc.length = (addressesAux bits acc).length := by
  induction bits using Nat.strongRecOn generalizing acc with
  | ind bits ih =>
    by_cases zero : bits = 0
    · simp [countBitsAux, addressesAux, zero]
    · rw [countBitsAux, addressesAux, dite_eq_right zero, dite_eq_right zero]
      simpa only [List.length_cons] using ih _ (removeHigh_lt zero) (bits.log2 :: acc)

theorem countBits_eq (bits : Nat) : countBits bits = (addresses bits).length :=
  countBitsAux_eq bits []

theorem countBits_eq_fin (n bits : Nat) (high : ∀ i, n ≤ i → bits.testBit i = false) :
    countBits bits = (addressesFin n bits).length := by
  rw [countBits_eq]
  unfold addressesFin
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro short
    obtain ⟨i, member, lost⟩ := List.length_filterMap_lt_length_iff_exists.mp short
    have below : i < n := by
      by_contra! beyond
      have checked := (mem_addresses bits i).mp member
      rw [high _ beyond] at checked
      contradiction
    simp [checkedAddress, below] at lost
  · exact List.length_filterMap_le _ _

private theorem countBitsAux_ge (bits acc : Nat) : acc ≤ countBitsAux bits acc := by
  induction bits using Nat.strongRecOn generalizing acc with
  | ind bits ih =>
    by_cases zero : bits = 0
    · rw [countBitsAux, dite_eq_left zero]
    · rw [countBitsAux, dite_eq_right zero]
      exact (Nat.le_succ _).trans (ih _ (removeHigh_lt zero) _)

/-- Stop counting a candidate row as soon as it can no longer improve the minimum. -/
def countUpTo (bits acc limit : Nat) : Nat :=
  if limit ≤ acc then acc
  else if _zero : bits = 0 then acc else countUpTo (removeHigh bits) (acc+1) limit
termination_by bits
decreasing_by exact removeHigh_lt _zero

private theorem countUpTo_eq (bits acc limit : Nat) (bounds : acc ≤ limit) :
    countUpTo bits acc limit = min limit (countBitsAux bits acc) := by
  induction bits using Nat.strongRecOn generalizing acc with
  | ind bits ih =>
    by_cases enough : limit ≤ acc
    · rw [countUpTo, ite_eq_left enough, Nat.min_eq_left (enough.trans (countBitsAux_ge bits acc))]
      exact Nat.le_antisymm bounds enough
    · by_cases zero : bits = 0
      · rw [countUpTo, ite_eq_right enough, dite_eq_left zero, countBitsAux, dite_eq_left zero,
          Nat.min_eq_right bounds]
      · rw [countUpTo, ite_eq_right enough, dite_eq_right zero, countBitsAux, dite_eq_right zero]
        exact ih _ (removeHigh_lt zero) _ (by omega)

private theorem countUpTo_zero (bits limit : Nat) :
    countUpTo bits 0 limit = min limit (countBits bits) :=
  countUpTo_eq bits 0 limit (Nat.zero_le limit)

/-- Compare candidate masks by cardinality before reading the selected row. -/
def shortestBits {A : Type} (row : A → Nat) : Nat → Nat → List A → Nat
  | best, _, [] => best
  | best, size, i::rest =>
    if size = 0 then best else
      let next := row i
      let length := countUpTo next 0 size
      if length < size then shortestBits row next length rest else shortestBits row best size rest

theorem shortestBits_eq {A B : Type} (row : A → Nat) (decode : Nat → List B)
    (valid : Nat → Prop) (length_eq : ∀ bits, valid bits → (decode bits).length = countBits bits)
    (rowValid : ∀ i, valid (row i)) (best : Nat) (rest : List A) (bestValid : valid best) :
    decode (shortestBits row best (countBits best) rest) =
      shortest (decode ∘ row) (decode best) (decode best).length rest := by
  induction rest generalizing best with
  | nil => rfl
  | cons i rest ih =>
    simp only [shortestBits,shortest,Function.comp_apply,length_eq _ bestValid,length_eq _ (rowValid i),
      countUpTo_zero]
    by_cases empty : countBits best = 0
    · simp [empty]
    · simp only [ite_eq_right empty]
      by_cases shorter : countBits (row i) < countBits best
      · simp only [Nat.min_eq_right shorter.le,ite_eq_left shorter]
        simpa only [length_eq _ (rowValid i)] using ih _ (rowValid i)
      · simp only [Nat.min_eq_left (Nat.le_of_not_gt shorter),ite_eq_right (Nat.lt_irrefl _),ite_eq_right shorter]
        simpa only [length_eq _ bestValid] using ih _ bestValid

end DiskCovering.N29.Lower.Classification.CensusBits
