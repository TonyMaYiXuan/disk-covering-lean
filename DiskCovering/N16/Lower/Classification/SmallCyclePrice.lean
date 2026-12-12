module

public import DiskCovering.N16.Lower.Classification.Input
meta import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.SmallCycle
meta import DiskCovering.N16.Lower.Classification.SmallCycle
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! Boundary-arc estimates for the distinct-support small-cycle case. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators RealInnerProductSpace
open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

/-- The norm of the sum of two unit-circle endpoints on a short arc. -/
theorem circle_sum_norm (u v : ℝ) (hlo : 0 ≤ v-u) (hhi : v-u ≤ Real.pi) :
    ‖pointComplex (circlePoint u) + pointComplex (circlePoint v)‖ =
      2 * Real.cos ((v-u)/2) := by
  have hsq :
      ‖pointComplex (circlePoint u) + pointComplex (circlePoint v)‖^2 =
        (2 * Real.cos ((v-u)/2))^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      pointComplex, circlePoint]
    have hu := Real.cos_sq_add_sin_sq u
    have hv := Real.cos_sq_add_sin_sq v
    have hc := Real.cos_sub v u
    have hd := Real.cos_two_mul_eq_one_sub ((v-u)/2)
    have he : 2*((v-u)/2) = v-u := by ring
    rw [he] at hd
    have hs := Real.sin_sq_add_cos_sq ((v-u)/2)
    nlinarith
  have hcos : 0 ≤ Real.cos ((v-u)/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Two radius rods to unit points force a lower bound on the owner's norm.
    The scalar inequality is the exact, sign-safe form of the radial test. -/
theorem owner_norm_of_anchor_sum
    (q₀ q₁ b : ℂ) (r C T : ℝ)
    (hr : 0 ≤ r) (hC : T ≤ C)
    (hq₀ : ‖q₀‖ = 1) (hq₁ : ‖q₁‖ = 1)
    (hrod₀ : ‖q₀-b‖ ≤ r) (hrod₁ : ‖q₁-b‖ ≤ r)
    (hsum : ‖q₀+q₁‖ ≤ 2*C)
    (hstrict : r^2 < 1 + T^2 - 2*C*T) :
    T < ‖b‖ := by
  have hsq₀ : ‖q₀-b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₀-b)]
  have hsq₁ : ‖q₁-b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₁-b)]
  have he₀ := norm_sub_sq_real q₀ b
  have he₁ := norm_sub_sq_real q₁ b
  have hcauchy := real_inner_le_norm (q₀+q₁) b
  rw [inner_add_left] at hcauchy
  have hmul := mul_le_mul_of_nonneg_right hsum (norm_nonneg b)
  have hquad : 1 + ‖b‖^2 - 2*C*‖b‖ ≤ r^2 := by
    nlinarith
  by_contra hn
  have hbt : ‖b‖ ≤ T := le_of_not_gt hn
  have hprod : 0 ≤ (T-‖b‖) * (2*C-T-‖b‖) :=
    mul_nonneg (sub_nonneg.mpr hbt) (by linarith)
  nlinarith

/-- A cell for an exact, outward-rounded boundary-arc price bound. -/
structure PriceCell where
  lo : ℚ
  hi : ℚ
  radial : ℚ
  cosUpper : ℚ
  sinLower : ℚ

def PriceCell.check (c : PriceCell) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 9974/100000 ∧
    0 ≤ c.sinLower ∧ 2*(37/120 : ℚ) < c.radial ∧ c.radial ≤ c.cosUpper ∧
    (37/120 : ℚ)^2 < 1+c.radial^2-2*c.cosUpper*c.radial ∧
    (37/120 : ℚ)^2 < (c.radial-37/120)^2*c.sinLower^2) &&
  Exact.Interval.RationalTrig.checkCosTurn (c.lo/2) (-2) c.cosUpper &&
  Exact.Interval.RationalTrig.checkSinTurn ((13/40-c.hi)/2) c.sinLower 2

/-- Representative cell: test the exact trigonometric evaluator independently
    before compiling the full finite certificate. -/
theorem priceCell_example : PriceCell.check
    ⟨0, 2500/100000, 690560/1000000, 10000001/10000000,
      8090169/10000000⟩ = true := by
  native_decide

/-- Ten overlapping cells cover every admissible boundary arc.  All entries
    are rational; their validity is checked with the proved trig enclosures. -/
def priceCells (i : Fin 10) : PriceCell :=
  match i.val with
  | 0 => ⟨0, 2500/100000, 690560/1000000, 10000001/10000000, 8090169/10000000⟩
  | 1 => ⟨2500/100000, 3400/100000, 698169/1000000, 9969174/10000000, 7920766/10000000⟩
  | 2 => ⟨3400/100000, 4100/100000, 704699/1000000, 9943008/10000000, 7784623/10000000⟩
  | 3 => ⟨4100/100000, 4700/100000, 711005/1000000, 9917161/10000000, 7664930/10000000⟩
  | 4 => ⟨4700/100000, 5300/100000, 717637/1000000, 9891189/10000000, 7542513/10000000⟩
  | 5 => ⟨5300/100000, 6000/100000, 725688/1000000, 9861702/10000000, 7396310/10000000⟩
  | 6 => ⟨6000/100000, 6800/100000, 736263/1000000, 9822873/10000000, 7224846/10000000⟩
  | 7 => ⟨6800/100000, 7800/100000, 750969/1000000, 9772682/10000000, 7004111/10000000⟩
  | 8 => ⟨7800/100000, 9000/100000, 773148/1000000, 9701266/10000000, 6730125/10000000⟩
  | _ => ⟨9000/100000, 9974/100000, 805830/1000000, 9602937/10000000, 6500689/10000000⟩

theorem priceCells_checked : ∀ i, (priceCells i).check = true := by
  native_decide

/-- Semantic content of a cell.  In particular, the trigonometric conclusions
    are consequences of the certified rational enclosures, not sampled data. -/
theorem PriceCell.sound (c : PriceCell) (h : c.check = true) :
    (0 : ℝ) ≤ c.lo ∧ (c.lo : ℝ) ≤ c.hi ∧ (c.hi : ℝ) ≤ 9974/100000 ∧
    (0 : ℝ) ≤ c.sinLower ∧ 2*(37/120 : ℝ) < c.radial ∧
    (c.radial : ℝ) ≤ c.cosUpper ∧
    (37/120 : ℝ)^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial ∧
    (37/120 : ℝ)^2 < ((c.radial : ℝ)-37/120)^2*(c.sinLower : ℝ)^2 ∧
    Real.cos (2*Real.pi*((c.lo/2 : ℚ) : ℝ)) ≤ c.cosUpper ∧
    (c.sinLower : ℝ) ≤ Real.sin (2*Real.pi*(((13/40-c.hi)/2 : ℚ) : ℝ)) := by
  simp only [PriceCell.check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, horder, hhi, hs, hr, hc, hrad, hang⟩, hcos⟩, hsin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hlo
  · exact_mod_cast horder
  · have h' : (c.hi : ℝ) ≤ ((9974/100000 : ℚ) : ℝ) := by exact_mod_cast hhi
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hs
  · have h' : ((2*(37/120 : ℚ) : ℚ) : ℝ) < c.radial := by exact_mod_cast hr
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hc
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        ((1+c.radial^2-2*c.cosUpper*c.radial : ℚ) : ℝ) := by exact_mod_cast hrad
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        (((c.radial-37/120)^2*c.sinLower^2 : ℚ) : ℝ) := by exact_mod_cast hang
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · exact (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos).2
  · exact (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin).1

theorem priceCells_cover (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 9974/100000) :
    ∃ i : Fin 10, ((priceCells i).lo : ℝ) ≤ a ∧ a ≤ ((priceCells i).hi : ℝ) := by
  by_cases h₁ : a ≤ 2500/100000
  · refine ⟨0, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₂ : a ≤ 3400/100000
  · refine ⟨1, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₃ : a ≤ 4100/100000
  · refine ⟨2, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₄ : a ≤ 4700/100000
  · refine ⟨3, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₅ : a ≤ 5300/100000
  · refine ⟨4, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₆ : a ≤ 6000/100000
  · refine ⟨5, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₇ : a ≤ 6800/100000
  · refine ⟨6, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₈ : a ≤ 7800/100000
  · refine ⟨7, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  by_cases h₉ : a ≤ 9000/100000
  · refine ⟨8, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith
  · refine ⟨9, ?_, ?_⟩ <;> norm_num [priceCells] <;> linarith

/-- The actual responsibility arc, measured in turns. -/
def ownerArc (k : ℕ) (s : SmallCycleInput k) (j : Fin s.B) : ℝ :=
  (s.boundary.angle ⟨j.val+1, by omega⟩ - s.boundary.angle ⟨j.val, by omega⟩) /
    (2*Real.pi)

theorem ownerArc_mul (k : ℕ) (s : SmallCycleInput k) (j : Fin s.B) :
    2*Real.pi*ownerArc k s j =
      s.boundary.angle ⟨j.val+1, by omega⟩ - s.boundary.angle ⟨j.val, by omega⟩ := by
  dsimp [ownerArc]
  field_simp

theorem ownerArc_bounds (k : ℕ) (s : SmallCycleInput k) (j : Fin s.B) :
    0 ≤ ownerArc k s j ∧ ownerArc k s j ≤ 9974/100000 := by
  constructor
  · exact div_nonneg (le_of_lt (s.boundary.gap_pos j)) (by positivity)
  · have h := s.boundary.gap_cap j
    norm_num [Input.gapCapTurns] at h
    change (s.boundary.angle ⟨j.val+1, by omega⟩ -
      s.boundary.angle ⟨j.val, by omega⟩) / (2*Real.pi) ≤ _
    rw [div_le_iff₀ (show 0 < 2*Real.pi by positivity)]
    nlinarith

theorem ownerArc_sum (k : ℕ) (s : SmallCycleInput k) :
    ∑ j : Fin s.B, ownerArc k s j = 1 := by
  let θ : ℕ → ℝ := fun j => if hj : j ≤ s.B then s.boundary.angle ⟨j, by omega⟩ else 0
  have hconvert :
      (∑ j : Fin s.B,
        (s.boundary.angle ⟨j.val+1, by omega⟩ - s.boundary.angle ⟨j.val, by omega⟩)) =
      ∑ j ∈ Finset.range s.B, (θ (j+1) - θ j) := by
    calc
      _ = ∑ j : Fin s.B, (θ (j.val+1) - θ j.val) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [θ, show j.val ≤ s.B by omega, show j.val+1 ≤ s.B by omega]
      _ = _ := Fin.sum_univ_eq_sum_range (fun j => θ (j+1) - θ j) s.B
  have hz : θ 0 = 0 := by simp [θ, s.boundary.first]
  have he : θ s.B = 2*Real.pi := by simp [θ, s.boundary.last]
  simp only [ownerArc, ← Finset.sum_div, hconvert, Finset.sum_range_sub, hz, he, sub_zero]
  exact div_self (by positivity)

end
end DiskCovering.N16.Lower.Classification
