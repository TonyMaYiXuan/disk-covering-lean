module

public import DiskCovering.N27.Lower.Classification.SupportPriceData
public import DiskCovering.Geometry.Circle.CircleArcConvexity

@[expose] public section

namespace DiskCovering.N27.Classification
namespace SupportPrices

open SupportPriceData RelativeBoundaryAngle CircleArcConvexity
open scoped BigOperators
noncomputable section

def singleCapacity (d : ℝ) : ℝ := Real.arcsin (upperRadius/(d-upperRadius))
def multipleCapacity (d : ℝ) : ℝ := Real.arcsin (2*upperRadius/d)
def footprintCos (d : ℝ) : ℝ := (1-upperRadius^2+d^2)/(2*d)
def footprint (d : ℝ) : ℝ := Real.arccos (footprintCos d)

/-- A finite sequence of closed adjacent cells covers its whole interval,
including both outer endpoints and every common cell endpoint. -/
theorem uniform_closed_cover (n : ℕ) (a h : ℝ) :
    ∀ x : ℝ, a ≤ x → x ≤ a+(n+1:ℕ)*h →
      ∃ i : Fin (n+1), a+(i.val:ℝ)*h ≤ x ∧
        x ≤ a+((i.val:ℝ)+1)*h := by
  induction n with
  | zero =>
      intro x hx0 hx1
      refine ⟨0, ?_, ?_⟩
      · simpa using hx0
      · simpa using hx1
  | succ n ih =>
      intro x hx0 hx1
      by_cases hx : x ≤ a+(n+1:ℕ)*h
      · obtain ⟨i,hi0,hi1⟩ := ih x hx0 hx
        exact ⟨i.castSucc,hi0,hi1⟩
      · refine ⟨Fin.last (n+1),?_,?_⟩
        · simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one] using (lt_of_not_ge hx).le
        · simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one] using hx1

theorem exists_cell {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    ∃ i : Fin 512, (cellLo i : ℝ) ≤ d ∧ d ≤ (cellHi i : ℝ) := by
  have he : (1-upperRadius)+(511+1:ℕ)*(upperRadius/512) = 1 := by norm_num ; ring
  obtain ⟨i,hi0,hi1⟩ := uniform_closed_cover 511 (1-upperRadius)
    (upperRadius/512) d hd.1 (by rw [he]; exact hd.2)
  refine ⟨i,?_,?_⟩
  · norm_num [cellLo, upperRadius, div_eq_mul_inv] at hi0 ⊢
    simpa [mul_assoc] using hi0
  · norm_num [cellHi, upperRadius, div_eq_mul_inv] at hi1 ⊢
    simpa [mul_assoc] using hi1

theorem footprintCos_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b^2 ≤ 1-upperRadius^2) : footprintCos b ≤ footprintCos a := by
  have hb0 : 0 < b := ha.trans_le hab
  have habk : a*b ≤ 1-upperRadius^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hab hb0.le]
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr habk)
  unfold footprintCos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*b) (by positivity : 0 < 2*a)).2
  nlinarith

theorem footprintCos_monotone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (haSq : 1-upperRadius^2 ≤ a^2) : footprintCos a ≤ footprintCos b := by
  have hb0 : 0 < b := ha.trans_le hab
  have habk : 1-upperRadius^2 ≤ a*b := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha.le]
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr habk)
  unfold footprintCos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*a) (by positivity : 0 < 2*b)).2
  nlinarith

theorem peak_lower {d : ℝ} (hd : 0 < d) : (peakLower : ℝ) ≤ footprintCos d := by
  have hs : (peakLower : ℝ)^2 ≤ 1-upperRadius^2 := by
    simpa only [peakSquare,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,upperRadius] using
      (by exact_mod_cast peakLower_sq : (peakLower : ℝ)^2 ≤ (peakSquare : ℝ))
  unfold footprintCos
  apply (le_div_iff₀ (by positivity : 0 < 2*d)).2
  nlinarith [sq_nonneg (d-(peakLower : ℝ))]

theorem betaCosLower_le {i : Fin 512} {d : ℝ}
    (hd : (cellLo i : ℝ) ≤ d ∧ d ≤ (cellHi i : ℝ)) :
    (betaCosLower i : ℝ) ≤ footprintCos d := by
  have hb := cells_basic i
  have hlo : 1-upperRadius ≤ (cellLo i : ℝ) := by
    simpa only [Rat.cast_sub,Rat.cast_one,upperRadius] using
      (by exact_mod_cast hb.1 : ((1-upperRadiusQ : ℚ) : ℝ) ≤ (cellLo i : ℝ))
  have hpos : 0 < (cellLo i : ℝ) := by linarith [upperRadius_lt_one]
  have hdpos : 0 < d := hpos.trans_le hd.1
  unfold betaCosLower
  split_ifs with hhi hloSq
  · have hhiR : (cellHi i : ℝ)^2 ≤ 1-upperRadius^2 := by
      simpa only [peakSquare,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,upperRadius] using
        (by exact_mod_cast hhi : (cellHi i : ℝ)^2 ≤ (peakSquare : ℝ))
    simpa only [footprintCos,peakSquare,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,upperRadius] using
      footprintCos_antitone hdpos hd.2 hhiR
  · have hloR : 1-upperRadius^2 ≤ (cellLo i : ℝ)^2 := by
      simpa only [peakSquare,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,upperRadius] using
        (by exact_mod_cast hloSq : (peakSquare : ℝ) ≤ (cellLo i : ℝ)^2)
    simpa only [footprintCos,peakSquare,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,upperRadius] using
      footprintCos_monotone hpos hd.1 hloR
  · exact peak_lower hdpos

/-- The accepted sine and cosine values bound the real inverse functions
uniformly on a whole closed radial cell. -/
theorem cell_enclosures {i : Fin 512} {d : ℝ}
    (hd : (cellLo i : ℝ) ≤ d ∧ d ≤ (cellHi i : ℝ)) :
    singleCapacity d ≤ ((angles i).single : ℝ) ∧
      multipleCapacity d ≤ ((angles i).multiple : ℝ) ∧
      footprint d ≤ ((angles i).beta : ℝ) := by
  rcases valid i with ⟨hq0,hq1,hg0,hg1,hb0,hb1,hsq,hsg,hcb,_hsp,_hmp⟩
  have hlo : 1-upperRadius ≤ (cellLo i : ℝ) := by
    change 1-(upperRadiusQ : ℝ) ≤ (cellLo i : ℝ)
    exact_mod_cast (cells_basic i).1
  have hden : 0 < (cellLo i : ℝ)-upperRadius := by linarith [upperRadius_lt_quarter]
  have hdDen : 0 < d-upperRadius := hden.trans_le (sub_le_sub_right hd.1 _)
  have hcell : 0 < (cellLo i : ℝ) := by linarith [upperRadius_pos]
  have hdpos : 0 < d := hcell.trans_le hd.1
  have hqarg : upperRadius/(d-upperRadius) ≤
      upperRadius/((cellLo i : ℝ)-upperRadius) := by
    apply (div_le_div_iff₀ hdDen hden).2
    nlinarith [upperRadius_pos,hd.1]
  have hgarg : 2*upperRadius/d ≤ 2*upperRadius/(cellLo i : ℝ) := by
    apply (div_le_div_iff₀ hdpos hcell).2
    nlinarith [upperRadius_pos,hd.1]
  have hqs := (RationalTrig.sinRadianBounds_sound _ _ _ hsq).1
  have hgs := (RationalTrig.sinRadianBounds_sound _ _ _ hsg).1
  have hbcos := (RationalTrig.cosRadianBounds_sound _ _ _ hcb).2
  have hq0R : (0 : ℝ) ≤ (angles i).single := by exact_mod_cast hq0
  have hq1R : ((angles i).single : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hg0R : (0 : ℝ) ≤ (angles i).multiple := by exact_mod_cast hg0
  have hg1R : ((angles i).multiple : ℝ) ≤ 1 := by exact_mod_cast hg1
  have hb0R : (0 : ℝ) ≤ (angles i).beta := by exact_mod_cast hb0
  have hb1R : ((angles i).beta : ℝ) ≤ 1 := by exact_mod_cast hb1
  have hqSin : upperRadius/(d-upperRadius) ≤ Real.sin ((angles i).single : ℝ) :=
    hqarg.trans (by simpa only [Rat.cast_div,Rat.cast_sub,upperRadius] using hqs)
  have hgSin : 2*upperRadius/d ≤ Real.sin ((angles i).multiple : ℝ) :=
    hgarg.trans (by simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,upperRadius] using hgs)
  constructor
  · have h := Real.arcsin_le_arcsin hqSin
    rw [Real.arcsin_sin (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])] at h
    exact h
  constructor
  · have h := Real.arcsin_le_arcsin hgSin
    rw [Real.arcsin_sin (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])] at h
    exact h
  · have h := Real.antitone_arccos (hbcos.trans (betaCosLower_le hd))
    rw [Real.arccos_cos hb0R (by linarith [Real.pi_gt_three])] at h
    exact h

theorem single_price {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    singleCapacity d+(4/5)*footprint d < 107/200 := by
  obtain ⟨i,hi⟩ := exists_cell hd
  obtain ⟨hq,_hg,hb⟩ := cell_enclosures hi
  have hp := (valid i).2.2.2.2.2.2.2.2.2.1
  have hpR : ((angles i).single : ℝ)+(4/5)*((angles i).beta : ℝ) < 107/200 := by
    have hp' : (((angles i).single + (4/5)*(angles i).beta : ℚ) : ℝ) <
        ((107/200 : ℚ) : ℝ) := by exact_mod_cast hp
    norm_num at hp' ⊢
    exact hp'
  linarith

theorem multiple_price {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    multipleCapacity d+(4/5)*footprint d < 73/100 := by
  obtain ⟨i,hi⟩ := exists_cell hd
  obtain ⟨_hq,hg,hb⟩ := cell_enclosures hi
  have hp := (valid i).2.2.2.2.2.2.2.2.2.2
  have hpR : ((angles i).multiple : ℝ)+(4/5)*((angles i).beta : ℝ) < 73/100 := by
    have hp' : (((angles i).multiple + (4/5)*(angles i).beta : ℚ) : ℝ) <
        ((73/100 : ℚ) : ℝ) := by exact_mod_cast hp
    norm_num at hp' ⊢
    exact hp'
  linarith

end
end SupportPrices
end DiskCovering.N27.Classification
