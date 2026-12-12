module

public import DiskCovering.N16.Lower.Classification.TwoCoreAngle

@[expose] public section

/-! Lift actual cyclic anchor gaps to the path bound used by fan certificates. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Consecutive upper bounds telescope on an ordinary interval. -/
theorem fan_gap_chain_upper (u : ℕ → ℝ) (B : ℕ) (A : ℝ)
    (hgap : ∀ i < B, u (i+1)-u i ≤ A)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ B) :
    u j-u i ≤ ((j-i : ℕ) : ℝ)*A := by
  have hsum : (∑ k ∈ Finset.range (j-i), (u (i+k+1)-u (i+k))) = u j-u i := by
    have h := Finset.sum_range_sub (fun k => u (i+k)) (j-i)
    simpa [Nat.add_assoc, Nat.add_sub_of_le hij] using h
  have hle : (∑ k ∈ Finset.range (j-i), (u (i+k+1)-u (i+k))) ≤
      ∑ _k ∈ Finset.range (j-i), A := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact hgap (i+k) (by omega)
  rw [hsum] at hle
  simpa using hle

/-- A cyclic path uses at most its number of steps times the common gap cap. -/
theorem fan_lift_forward_upper (u : ℕ → ℝ) (B : ℕ) (A : ℝ)
    (hB : 0 < B) (hclose : u B = u 0+1)
    (hgap : ∀ i < B, u (i+1)-u i ≤ A)
    (i j : ℕ) (hi : i < B) (hj : j < B) :
    u j-u i+(if j < i then 1 else 0) ≤
      (((j+B-i)%B : ℕ) : ℝ)*A := by
  by_cases hji : j < i
  · have hfirst := fan_gap_chain_upper u B A hgap i B (by omega) (by omega)
    have hlast := fan_gap_chain_upper u B A hgap 0 j (by omega) (by omega)
    have hmod : (j+B-i)%B = B-i+j := by
      have he : j+B-i = B-i+j := by omega
      rw [he, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.cast_add]
    simp only [hji, ite_true]
    simp only [Nat.sub_zero] at hlast
    rw [hclose] at hfirst
    nlinarith
  · have hij : i ≤ j := le_of_not_gt hji
    have hchain := fan_gap_chain_upper u B A hgap i j hij (by omega)
    have hmod : (j+B-i)%B = j-i := by
      have he : j+B-i = B+(j-i) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    simp only [hji, ite_false, add_zero]
    exact hchain

/-- The same ordinary lifted gaps give each cyclic certificate gap,
including its unique wrap by one full turn. -/
theorem fan_lift_cyclic_gap (u : ℕ → ℝ) (B : ℕ) (A : ℝ)
    (hclose : u B = u 0+1)
    (hgap : ∀ i < B, u (i+1)-u i ≤ A)
    (i : ℕ) (hi : i < B) :
    u ((i+1)%B)-u i+(if (i+1)%B = 0 then 1 else 0) ≤ A := by
  by_cases h : i+1 < B
  · have hmod : (i+1)%B = i+1 := Nat.mod_eq_of_lt h
    rw [hmod]
    have hn : i+1 ≠ 0 := by omega
    simp only [hn, ite_false, add_zero]
    exact hgap i hi
  · have he : i+1 = B := by omega
    have hmod : (i+1)%B = 0 := by rw [he, Nat.mod_self]
    rw [hmod]
    simp only [ite_true]
    have hh := hgap i hi
    rw [he,hclose] at hh
    linarith

end
end DiskCovering.N16.Lower.Classification
