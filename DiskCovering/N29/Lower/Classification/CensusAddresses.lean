module

public import DiskCovering.N29.Lower.Classification.CensusBits
meta import DiskCovering.N29.Lower.Classification.CensusBits

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.CensusBits

def removeHigh (bits : Nat) : Nat := bits % 2^bits.log2

@[no_expose, inline] def removeHighByXor (bits : Nat) : Nat :=
  if bits = 0 then 0 else bits ^^^ (1 <<< bits.log2)

@[csimp] theorem removeHigh_eq_xor : removeHigh = removeHighByXor := by
  funext bits
  by_cases zero : bits = 0
  · subst bits
    rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [removeHigh,removeHighByXor,ite_eq_right zero,Nat.one_shiftLeft,
      Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases lower : i < bits.log2
    · simp [lower,ne_of_gt lower]
    · by_cases same : bits.log2 = i
      · subst i
        simp [Nat.testBit_log2 zero]
      · have beyond : bits.log2 < i := by omega
        have off := Nat.testBit_lt_two_pow ((Nat.log2_lt zero).mp beyond)
        simp [lower,same,off]

theorem removeHigh_lt {bits : Nat} (nonzero : bits ≠ 0) : removeHigh bits < bits :=
  (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.log2_self_le nonzero)

/-- Enumerate the set bits in increasing order by taking the highest bit at each step. -/
def addressesAux (bits : Nat) (acc : List Nat) : List Nat :=
  if _zero : bits = 0 then acc else addressesAux (removeHigh bits) (bits.log2 :: acc)
termination_by bits
decreasing_by exact removeHigh_lt _zero

def addresses (bits : Nat) := addressesAux bits []

theorem testBit_high {bits i : Nat} (hit : bits.testBit i = true) : i ≤ bits.log2 := by
  by_contra! beyond
  have nonzero : bits ≠ 0 := by
    rintro rfl
    simp at hit
  rw [Nat.testBit_lt_two_pow ((Nat.log2_lt nonzero).mp beyond)] at hit
  contradiction

theorem mem_addressesAux (bits i : Nat) (acc : List Nat) :
    i ∈ addressesAux bits acc ↔ bits.testBit i = true ∨ i ∈ acc := by
  induction bits using Nat.strongRecOn generalizing acc with
  | ind bits ih =>
    by_cases zero : bits = 0
    · simp [addressesAux, zero]
    · rw [addressesAux, dite_eq_right zero, ih _ (removeHigh_lt zero)]
      simp only [removeHigh, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (⟨_, hit⟩ | head | tail)
        · exact Or.inl hit
        · subst i
          exact Or.inl (Nat.testBit_log2 zero)
        · exact Or.inr tail
      · rintro (hit | tail)
        · obtain less | same := lt_or_eq_of_le (testBit_high hit)
          · exact Or.inl ⟨less, hit⟩
          · exact Or.inr (Or.inl same)
        · exact Or.inr (Or.inr tail)

theorem mem_addresses (bits i : Nat) : i ∈ addresses bits ↔ bits.testBit i = true := by
  simp [addresses, mem_addressesAux]

private theorem addressesAux_sorted (bits : Nat) (acc : List Nat)
    (above : ∀ j ∈ acc, bits < 2^j) (sorted : acc.Pairwise (· < ·)) :
    (addressesAux bits acc).Pairwise (· < ·) := by
  induction bits using Nat.strongRecOn generalizing acc with
  | ind bits ih =>
    by_cases zero : bits = 0
    · simp [addressesAux, zero, sorted]
    · rw [addressesAux, dite_eq_right zero]
      have shrinks := removeHigh_lt zero
      apply ih _ shrinks
      · intro j hit
        rcases List.mem_cons.mp hit with rfl | old
        · exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · exact shrinks.trans (above j old)
      · exact List.pairwise_cons.mpr ⟨fun j hit => (Nat.log2_lt zero).mpr (above j hit),sorted⟩

theorem addresses_filter (bits n : Nat) (bound : bits < 2^n) :
    addresses bits = (List.range n).filter (bits.testBit ·) := by
  have first : (addresses bits).Pairwise (· < ·) :=
    addressesAux_sorted bits [] (by simp) (by simp)
  have second := (List.pairwise_lt_range (n := n)).filter (bits.testBit ·)
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
    (first.imp Nat.le_of_lt) (second.imp Nat.le_of_lt)
  apply (List.perm_ext_iff_of_nodup (first.imp Nat.ne_of_lt) (second.imp Nat.ne_of_lt)).mpr
  intro i
  simp only [mem_addresses, List.mem_filter, List.mem_range]
  refine ⟨fun hit => ⟨?_,hit⟩, And.right⟩
  by_contra! big
  have nonzero : bits ≠ 0 := by
    rintro rfl
    simp at hit
  exact (not_le_of_gt ((Nat.log2_lt nonzero).mpr bound)) (big.trans (testBit_high hit))

def checkedAddress (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i,h⟩ else none

def addressesFin (n bits : Nat) : List (Fin n) :=
  (addresses bits).filterMap (checkedAddress n)

private theorem checkedAddress_val {n i : Nat} {j : Fin n}
    (read : checkedAddress n i = some j) : i = j.val := by
  unfold checkedAddress at read
  split at read
  · exact congrArg Fin.val (Option.some.inj read)
  · contradiction

theorem mem_addressesFin {n bits : Nat} {i : Fin n} :
    i ∈ addressesFin n bits ↔ bits.testBit i.val = true := by
  unfold addressesFin
  rw [List.mem_filterMap]
  refine ⟨?_,fun hit => ⟨i.val,(mem_addresses bits i.val).mpr hit,?_⟩⟩
  · rintro ⟨j,hit,addr⟩
    exact (checkedAddress_val addr) ▸ (mem_addresses bits j).mp hit
  · simp only [checkedAddress, i.isLt, dite_true, Fin.eta]

theorem addressesFin_sorted (n bits : Nat) : (addressesFin n bits).Pairwise (· < ·) := by
  apply (addressesAux_sorted bits [] (by simp) (by simp)).filterMap (checkedAddress n)
  intro a b lt i ai j bj
  change i.val < j.val
  rwa [←checkedAddress_val ai, ←checkedAddress_val bj]

theorem addressesFin_eq (n bits : Nat) :
    addressesFin n bits = (List.finRange n).filter (fun i => bits.testBit i.val) := by
  have first := addressesFin_sorted n bits
  have second := (List.pairwise_lt_finRange n).filter (fun i => bits.testBit i.val)
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    (first.imp le_of_lt) (second.imp le_of_lt)
  apply (List.perm_ext_iff_of_nodup (first.imp ne_of_lt) (second.imp ne_of_lt)).mpr
  intro i
  simp only [mem_addressesFin, List.mem_filter, List.mem_finRange, true_and]

theorem addressesFin_pack {n : Nat} (p : Fin n → Bool) :
    addressesFin n (pack p) = (List.finRange n).filter p := by
  simp only [addressesFin_eq, bit_pack_fin]

end DiskCovering.N29.Lower.Classification.CensusBits
