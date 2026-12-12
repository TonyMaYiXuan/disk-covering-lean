module

public import DiskCovering.N29.Lower.Classification.SharpShellRefined

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeFour
open DiskCovering.N29.Lower.Classification.SharpShell

def precision : ℚ := 10^16
def lower (x : ℚ) : ℚ := max 0 ((⌊x*precision⌋:ℚ)/precision)
def compact : ℕ→ℚ→ℚ×ℚ
  | 0,t => (lower (t-t^3/6),lower (1-t^2/2))
  | j+1,t =>
    let pair := compact j (t/2)
    (lower (2*pair.1*pair.2),lower (2*pair.2^2-1))

private theorem lower_le {x y : ℚ} (le : x≤y) (nn : 0≤y) : lower x≤y := by
  apply max_le nn
  have h := Int.floor_le (x*precision)
  exact ((div_le_iff₀ (by norm_num [precision] : 0<precision)).mpr h).trans le

private theorem exact_nonneg (k : ℕ) (t : ℚ) (non : 0≤t) (one : t≤1) :
    0≤(lowerPair k t).1 ∧ 0≤(lowerPair k t).2 := by
  have trueBounds := lowerPair_sound k t (by exact_mod_cast non) (by exact_mod_cast one)
  have snn : 0≤(lowerPair k t).1 := by exact_mod_cast trueBounds.1
  have cnn : 0≤(lowerPair k t).2 := by
    have t2 := pow_le_pow_left₀ non one 2
    have base : 1-t^2/2≤(lowerPair k t).2 := by exact_mod_cast trueBounds.2.2.1
    nlinarith only [base,t2]
  exact ⟨snn,cnn⟩

private theorem compact_below (k : ℕ) (t : ℚ) (non : 0≤t) (one : t≤1) :
    0≤(compact k t).1 ∧ (compact k t).1≤(lowerPair k t).1 ∧
    0≤(compact k t).2 ∧ (compact k t).2≤(lowerPair k t).2 := by
  induction k generalizing t with
  | zero =>
    obtain ⟨snn,cnn⟩ := exact_nonneg 0 t non one
    exact ⟨le_max_left _ _,lower_le le_rfl snn,le_max_left _ _,lower_le le_rfl cnn⟩
  | succ k ih =>
    obtain ⟨snn,cnn⟩ := exact_nonneg (k+1) t non one
    obtain ⟨s0,sl,c0,cl⟩ := ih (t/2) (by linarith) (by linarith)
    have prod := mul_le_mul sl cl c0 (s0.trans sl)
    have sq := pow_le_pow_left₀ c0 cl 2
    simp only [compact,lowerPair] at snn cnn ⊢
    exact ⟨le_max_left _ _,lower_le (by nlinarith only [prod]) snn,
      le_max_left _ _,lower_le (by linarith only [sq]) cnn⟩

def six : Model := ⟨fun x => (compact 6 x).1,fun x => (compact 6 x).2⟩
theorem six_sound : six.Sound := by
  constructor
  · intro x t lo le hi
    have small : x≤1 := by exact_mod_cast le.trans hi
    have bounded : ((compact 6 x).1:ℝ)≤(lowerPair 6 x).1 := by
      exact_mod_cast (compact_below 6 x (by exact_mod_cast lo) small).2.1
    exact bounded.trans ((lowerPair_sound 6 x lo (le.trans hi)).2.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) le))
  · intro x t lo le hi
    have nn : 0≤x := by exact_mod_cast lo.trans le
    have bounded : ((compact 6 x).2:ℝ)≤(lowerPair 6 x).2 := by
      exact_mod_cast (compact_below 6 x nn (by exact_mod_cast hi)).2.2.2
    exact bounded.trans ((lowerPair_sound 6 x (lo.trans le) hi).2.2.2.trans (Real.cos_le_cos_of_nonneg_of_le_pi
      lo (by linarith [Real.pi_gt_three]) le))

end DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeFour
