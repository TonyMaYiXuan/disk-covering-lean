module

public import DiskCovering.Energy.Graph.CyclicAngleTransport

@[expose] public section

/-! Telescoping between a closed turn sequence and the common radian gap
vector used by `CyclicAngleTransport`.  These identities are independent of
the number of disks and preserve the last, wrapping responsibility interval. -/
namespace DiskCovering.Energy.Graph.Exact.ClosedTurnGaps

open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators
noncomputable section

def prefixSum {n : ℕ} (g : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then g i else 0

@[simp] theorem prefix_zero {n : ℕ} (g : Fin n → ℝ) : prefixSum g 0 = 0 := by
  simp [prefixSum]

theorem prefix_all {n : ℕ} (g : Fin n → ℝ) : prefixSum g n = ∑ i, g i := by
  simp [prefixSum]

theorem prefix_angle {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    prefixSum g i.val = anglePrefix g i := by
  change (∑ k : Fin n, if k.val < i.val then g k else 0) =
    ∑ k : Fin n, if 0 ≤ k.val ∧ k.val < i.val then g k else 0
  simp only [Nat.zero_le, true_and]

theorem prefix_step {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    prefixSum g (i.val+1) - prefixSum g i.val = g i := by
  have ht (j : Fin n) :
      (if j.val < i.val+1 then g j else 0) =
        (if j.val < i.val then g j else 0) + (if j=i then g i else 0) := by
    by_cases he : j=i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      by_cases hl : j.val < i.val
      · simp [hl, show j.val < i.val+1 by omega, he]
      · simp [hl, show ¬ j.val < i.val+1 by omega, he]
  have hs : prefixSum g (i.val+1) = prefixSum g i.val + g i := by
    simp only [prefixSum, ht, Finset.sum_add_distrib]
    simp
  linarith

theorem prefix_nat_sum {n : ℕ} (f : ℕ → ℝ) (i : Fin n) :
    (∑ j : Fin n, if j.val < i.val then f j.val else 0) =
      ∑ j ∈ Finset.range i.val, f j := by
  calc
    _ = ∑ j ∈ Finset.range n, if j < i.val then f j else 0 :=
      Fin.sum_univ_eq_sum_range _ n
    _ = ∑ j ∈ Finset.range i.val, f j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hi := i.isLt
      omega

/-- The value at n is the one periodic endpoint, not the first anchor. -/
def close (n : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ := if k<n then u k else 1

def ofTurns (n : ℕ) (u : ℕ → ℝ) (i : Fin n) : ℝ :=
  2*Real.pi*(close n u (i.val+1)-close n u i.val)

theorem ofTurns_eq {n : ℕ} (u : ℕ → ℝ) (i : Fin n) :
    ofTurns n u i = 2*Real.pi*((if i.val+1<n then u (i.val+1) else 1)-u i.val) := by
  simp only [ofTurns, close, i.isLt, ite_true]

theorem ofTurns_sum {n : ℕ} (hn : 0<n) (u : ℕ → ℝ) (hu : u 0=0) :
    ∑ i, ofTurns n u i = 2*Real.pi := by
  let f : ℕ → ℝ := fun k => close n u (k+1)-close n u k
  have he : (∑ i : Fin n, ofTurns n u i) =
      2*Real.pi*∑ k ∈ Finset.range n, f k := by
    simp only [ofTurns, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range f n]
  rw [he, Finset.sum_range_sub]
  simp [close, hn, hu]

theorem prefix_ofTurns {n : ℕ} (hn : 0<n) (u : ℕ → ℝ) (hu : u 0=0)
    (i : Fin n) : anglePrefix (ofTurns n u) i = 2*Real.pi*u i.val := by
  rw [← prefix_angle]
  unfold prefixSum ofTurns
  rw [prefix_nat_sum (fun k => 2*Real.pi*(close n u (k+1)-close n u k)) i,
    ← Finset.mul_sum, Finset.sum_range_sub]
  simp [close, i.isLt, hn, hu]

/-- Rebuild a zero-based closed turn sequence from one complete radian
gap vector.  Values past the end are immaterial and equal its total turn. -/
def toTurns {n : ℕ} (g : Fin n → ℝ) (k : ℕ) : ℝ := prefixSum g k/(2*Real.pi)

@[simp] theorem toTurns_zero {n : ℕ} (g : Fin n → ℝ) : toTurns g 0 = 0 := by
  simp [toTurns]

theorem toTurns_gap {n : ℕ} (g : Fin n → ℝ) (hg : ∑ i, g i = 2*Real.pi)
    (i : Fin n) :
    (if i.val+1<n then toTurns g (i.val+1) else 1)-toTurns g i.val =
      g i/(2*Real.pi) := by
  have hp := prefix_step g i
  have hpi : 2*Real.pi ≠ 0 := by positivity
  by_cases hi : i.val+1<n
  · simp only [hi, ite_true, toTurns, ← sub_div]
    rw [hp]
  · have he : i.val+1=n := by omega
    rw [he, prefix_all, hg] at hp
    simp only [hi, ite_false, toTurns]
    calc
      1-prefixSum g i.val/(2*Real.pi) =
          (2*Real.pi-prefixSum g i.val)/(2*Real.pi) := by field_simp [hpi]
      _ = g i/(2*Real.pi) := by rw [hp]

end
end DiskCovering.Energy.Graph.Exact.ClosedTurnGaps
