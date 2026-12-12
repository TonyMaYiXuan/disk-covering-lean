module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DiskCovering.N16.Lower.Classification

open scoped BigOperators

/-- The common angle elimination for the two outside-ear patterns. The
signed increments (d₁,d₂) are the edges with the 6/5 prices. Here `h`
is the three-owner ear width, `a` is the arc between the two anchor windows,
and `rest` sums the five arcs outside these groups. -/
theorem outer_ear_price_false (d₀ d₁ d₂ d₃ h p q s a rest : ℝ)
    (hturn : d₀ + d₁ + d₂ + d₃ = 1)
    (hwindow : 1 - a - (d₁ + d₂) ≤ 37566/100000)
    (hQ : d₀ + 3*h < 865/1000)
    (hF₁ : d₁ + (6/5)*p < 328/1000)
    (hF₂ : d₂ + (6/5)*q < 328/1000)
    (hF₃ : d₃ + 3*s < 475/1000)
    (hpartition : h + p + q + s + a + rest = 1)
    (hgap : a ≤ 9974/100000) (hrest : rest ≤ 5*(9974/100000)) : False := by
  linarith

/-- The two endpoint windows constrain the Q edge and its neighboring
3-price edge. The offset at the anchor seam cancels that of the inner lift. -/
theorem outer_ear_turn_window (d x : Fin 4 → ℝ) (m : Fin 4) (qSecond : Bool)
    (hd : ∀ j : Fin 4, d j = x (j+1) - x j + (if j = 3 then 1 else 0))
    (a lo hi : ℝ)
    (hanchor : hi - lo = a - (if (m+2 : Fin 4).val < m.val then 1 else 0))
    (hminus : lo - x m ≤ 37566/200000) (hplus : x (m+2) - hi ≤ 37566/200000) :
    let q := if qSecond then m+1 else m
    let f := if qSecond then m else m+1
    d q + d (m+2) + d ((m+2)+1) + d f = 1 ∧
      1 - a - (d (m+2) + d ((m+2)+1)) ≤ 37566/100000 := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ite_false, add_zero] at h0 h1 h2
  clear hd
  cases qSecond <;> fin_cases m <;> norm_num [Fin.add_def] at * <;>
    constructor <;> linarith!

/-- The seven designated owner arcs leave precisely five of the twelve
actual arcs. The only bound on those five is the common arc cap. -/
theorem outer_ear_arc_remainder (arc : Fin 12 → ℝ) (used : List (Fin 12))
    (hn : used.Nodup) (hlen : used.length = 7)
    (hsum : (∑ i, arc i) = 1) (hcap : ∀ i, arc i ≤ 9974/100000) :
    ∃ rest : ℝ, (used.map arc).sum + rest = 1 ∧ rest ≤ 5*(9974/100000) := by
  classical
  let remaining : Finset (Fin 12) := Finset.univ \ used.toFinset
  have hcard : remaining.card = 5 := by
    rw [show remaining = Finset.univ \ used.toFinset from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      List.toFinset_card_of_nodup hn, hlen]
    simp
  refine ⟨∑ i ∈ remaining, arc i, ?_, ?_⟩
  · rw [← List.sum_toFinset arc hn]
    have h := Finset.sum_sdiff (f := arc) (Finset.subset_univ used.toFinset)
    change (∑ i ∈ remaining, arc i) + (∑ i ∈ used.toFinset, arc i) = _ at h
    linarith
  · calc
      (∑ i ∈ remaining, arc i) ≤ ∑ _i ∈ remaining, (9974/100000 : ℝ) :=
        Finset.sum_le_sum (fun i _ => hcap i)
      _ = _ := by simp [hcard]

end DiskCovering.N16.Lower.Classification
