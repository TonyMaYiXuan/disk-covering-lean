module

public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Energy.Graph.CyclicAngleTransport
meta import DiskCovering.Energy.Analytic.GapSimplex
meta import DiskCovering.Energy.Graph.CyclicAngleTransport

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open scoped BigOperators
open Energy.Graph.Exact.CyclicAngleTransport

def cap : ℚ := 397 / 500
def shiftRadius : ℚ := 863 / 2000
def arc (i j : Fin 9) := (Finset.univ : Finset (Fin 9)).filter (fun k => i ≤ k ∧ k < j)
def direction (inside : Bool) : ℚ := if inside then -shiftRadius else shiftRadius
def center (d : ℕ) : ℚ := d * cap - shiftRadius
def member (i j k : Fin 9) : Bool := decide (k ∈ arc i j)

theorem angle_segment (g : Fin 9 → ℝ) (i j : Fin 9) (hij : i ≤ j) :
    anglePrefix g j - anglePrefix g i = ∑ k ∈ arc i j, g k := by
  unfold anglePrefix Exact.Interval.GapAngleBox.segmentSumR arc
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  change (if 0 ≤ k.val ∧ k.val < j.val then g k else 0) -
    (if 0 ≤ k.val ∧ k.val < i.val then g k else 0) =
    (if i.val ≤ k.val ∧ k.val < j.val then g k else 0)
  have hle : i.val ≤ j.val := hij
  split_ifs
  all_goals
    first
    | exact sub_self _
    | exact sub_zero _
    | exfalso; omega

/-- The ninth gap absorbs the outward rounding of the surplus. It never
belongs to a nonwrapping anchor pair, including pairs ending at anchor 8. -/
theorem signed_domain (g : Fin 9 → ℝ) (hu : ∀ k, g k ≤ (cap : ℝ))
    (hs : ∑ k, g k = 2 * Real.pi) :
    ∃ x : Fin 9 → ℝ, (∀ k, 0 ≤ x k) ∧ (∑ k, x k = 1) ∧
      ∀ i j : Fin 9, i ≤ j → anglePrefix g j - anglePrefix g i =
        (center (j.val-i.val) : ℝ) +
          ∑ k, x k * (direction (member i j k) : ℝ) := by
  let s : ℝ := 2 * (shiftRadius : ℝ)
  let extra : ℝ := 2 * Real.pi - (9*(cap : ℝ)-s)
  have hspos : 0 < s := by norm_num [s, shiftRadius]
  have hex : 0 ≤ extra := by
    have hp := Real.pi_gt_d20
    dsimp [extra, s, cap, shiftRadius]
    norm_num at * ; linarith
  let g' : Fin 9 → ℝ := fun k => g k - if k = 8 then extra else 0
  have hu' (k : Fin 9) : g' k ≤ (cap : ℝ) := by
    by_cases h : k = 8 <;> simp [g', h] <;> linarith [hu k, hu 8]
  have hs' : ∑ k, g' k = 9*(cap : ℝ)-s := by
    simp only [g', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hs]
    dsimp [extra]
    ring
  let x := Energy.Analytic.GapSimplex.coordinate (cap : ℝ) s g'
  have htotal : ∑ k, x k = 1 := Energy.Analytic.GapSimplex.coordinate_sum _ _ _ _ hspos (by norm_num) hs'
  refine ⟨x, Energy.Analytic.GapSimplex.coordinate_nonneg _ _ _ hspos hu', htotal, ?_⟩
  intro i j hij
  have card : ∀ i j : Fin 9, (arc i j).card = j.val-i.val := by native_decide
  have hgap (k : Fin 9) (hk : k ∈ arc i j) : g k = (cap : ℝ)-s*x k := by
    have hj := (Finset.mem_filter.mp hk).2.2
    have hn : k ≠ 8 := by intro h; subst k; have := j.isLt; change 8 < j.val at hj; omega
    simpa only [g', hn, ite_false, sub_zero, x] using
      Energy.Analytic.GapSimplex.gap_reconstruct (cap : ℝ) s g' hspos k
  have sep (k : Fin 9) : x k * (direction (member i j k) : ℝ) =
      x k * (shiftRadius : ℝ) - (if k ∈ arc i j then s*x k else 0) := by
    by_cases hk : k ∈ arc i j <;> simp [s, direction, member, hk]; ring
  rw [angle_segment g i j hij, Finset.sum_congr rfl hgap, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, card, Finset.sum_congr rfl (fun k _ => sep k),
    Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul, ← Finset.sum_filter]
  simp [center]
end DiskCovering.N30.Lower.Classification.TwoFan.Prices
