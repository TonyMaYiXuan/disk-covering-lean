module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeakCalculus

@[expose] public section

/-! Move the same shallow radius to the two endpoints of its fixed
source interval. The near term increases and the far term decreases.
The near proof uses the two square-root identities directly, so its
endpoint at zero lens height does not require differentiability. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMonotonicity

open DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound DiskCovering.N23.Lower.Residual.R1.FiveRootPeakCalculus
noncomputable section

theorem near_closed_domain {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) (s+2)) :
    3/4 ≤ nearU s t ∧ nearU s t ≤ 1 ∧ 2 ≤ nearM s t ∧
      0 ≤ nearH s t ∧ nearH s t ≤ 3/4 ∧
      (nearH s t)^2 = 1-(nearU s t)^2 := by
  have hlo : (comparisonScale : ℝ)-1 ≤ t := by
    simpa only [lowerEndpoint,Rat.cast_sub,Rat.cast_one] using ht.1
  have ht3 : 3 < t := by linarith only [comparisonScale_bounds.1,hlo]
  have hu0 : 3/4 ≤ nearU s t := by
    dsimp only [nearU]
    linarith only [ht3,hs.2]
  have hu1 : nearU s t ≤ 1 := by
    dsimp only [nearU]
    linarith only [ht.2]
  have hm : 2 ≤ nearM s t := by
    dsimp only [nearM,nearU]
    linarith only [ht3,hs.1]
  have hrad : 0 ≤ 1-(nearU s t)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-nearU s t by linarith only [hu1])
      (show 0 ≤ 1+nearU s t by linarith only [hu0])]
  have hh0 : 0 ≤ nearH s t := Real.sqrt_nonneg _
  have hhsq : (nearH s t)^2 = 1-(nearU s t)^2 := Real.sq_sqrt hrad
  have huSq : (3/4 : ℝ)^2 ≤ (nearU s t)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu0)
      (show 0 ≤ nearU s t+3/4 by linarith only [hu0])]
  have hh1 : nearH s t ≤ 3/4 := by
    by_contra hn
    have hp := mul_pos (show 0 < nearH s t-3/4 by linarith only [lt_of_not_ge hn])
      (show 0 < nearH s t+3/4 by linarith only [hh0])
    nlinarith only [hp,hhsq,huSq]
  exact ⟨hu0,hu1,hm,hh0,hh1,hhsq⟩

theorem near_ratio_monotone {a b t : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (3/2)) (hb : b ∈ Set.Icc (1 : ℝ) (3/2))
    (hab : a ≤ b) (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) (a+2)) :
    (1+nearH a t)/nearM a t ≤ (1+nearH b t)/nearM b t := by
  by_cases he : a = b
  · rw [he]
  have hablt : a < b := lt_of_le_of_ne hab he
  have ht' : t ∈ Set.Icc (lowerEndpoint : ℝ) (b+2) :=
    ⟨ht.1,by linarith only [ht.2,hab]⟩
  obtain ⟨hua,hua1,hma,hha,hha1,hsqa⟩ := near_closed_domain ha ht
  obtain ⟨hub,hub1,hmb,hhb,hhb1,hsqb⟩ := near_closed_domain hb ht'
  have hdelta : 0 < nearU a t-nearU b t := by
    dsimp only [nearU]
    linarith only [hablt]
  have hubstrict : nearU b t < 1 := by linarith only [hdelta,hua1]
  have hhbp : 0 < nearH b t := Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (show 0 < 1-nearU b t by linarith only [hubstrict])
      (show 0 < 1+nearU b t by linarith only [hub])])
  have hsum : 0 < nearH a t+nearH b t := by linarith only [hha,hhbp]
  have hleft : 3 ≤ nearM a t*(nearU a t+nearU b t) := by
    have h := mul_le_mul hma (show 3/2 ≤ nearU a t+nearU b t by linarith only [hua,hub])
      (by norm_num : (0 : ℝ) ≤ 3/2) (by linarith only [hma] : 0 ≤ nearM a t)
    norm_num only at h
    exact h
  have hright : (1+nearH a t)*(nearH a t+nearH b t) ≤ 21/8 := by
    have h := mul_le_mul
      (show 1+nearH a t ≤ 7/4 by linarith only [hha1])
      (show nearH a t+nearH b t ≤ 3/2 by linarith only [hha1,hhb1])
      (show 0 ≤ nearH a t+nearH b t by linarith only [hha,hhb])
      (by norm_num : (0 : ℝ) ≤ 7/4)
    norm_num only at h
    exact h
  let F := nearM a t*(nearH b t-nearH a t)-
    (nearU a t-nearU b t)*(1+nearH a t)
  let B := nearM a t*(nearU a t+nearU b t)-
    (1+nearH a t)*(nearH a t+nearH b t)
  have hB : 0 ≤ B := by dsimp only [B]; linarith only [hleft,hright]
  have hroot : (nearH b t-nearH a t)*(nearH a t+nearH b t) =
      (nearU a t-nearU b t)*(nearU a t+nearU b t) := by
    nlinarith only [hsqa,hsqb]
  have hid : F*(nearH a t+nearH b t) = (nearU a t-nearU b t)*B := by
    dsimp only [F,B]
    calc
      _ = nearM a t*((nearH b t-nearH a t)*(nearH a t+nearH b t))-
          (nearU a t-nearU b t)*(1+nearH a t)*(nearH a t+nearH b t) := by ring
      _ = _ := by rw [hroot]; ring
  have hF : 0 ≤ F := by
    have hp : 0 ≤ F*(nearH a t+nearH b t) := by
      rw [hid]
      exact mul_nonneg hdelta.le hB
    by_contra hn
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hn) hsum
    linarith only [hp,hneg]
  apply (div_le_div_iff₀ (by linarith only [hma]) (by linarith only [hmb])).mpr
  have hm : nearM b t = nearM a t+(nearU a t-nearU b t) := by
    dsimp only [nearM,nearU]
    ring
  rw [hm]
  dsimp only [F] at hF
  nlinarith only [hF]

theorem near_monotone_shallow {a b t : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (3/2)) (hb : b ∈ Set.Icc (1 : ℝ) (3/2))
    (hab : a ≤ b) (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) (a+2)) :
    near a t ≤ near b t := by
  have h := Real.arcsin_le_arcsin (near_ratio_monotone ha hb hab ht)
  exact div_le_div_of_nonneg_right (add_le_add_right h
    (2*(price : ℝ)*alpha t)) (by positivity : 0 ≤ 2*Real.pi)

theorem physical_upper_lt : Real.sqrt ((comparisonScale : ℝ)^2-1) < 31/8 := by
  have hd := comparisonScale_bounds
  have hproduct := mul_pos
    (show 0 < 4001/1000-(comparisonScale : ℝ) by linarith only [hd.2])
    (show 0 < 4001/1000+(comparisonScale : ℝ) by linarith only [hd.1])
  have hbound : (comparisonScale : ℝ)^2-1 < (31/8 : ℝ)^2 := by
    nlinarith only [hproduct]
  have hrad : 0 ≤ (comparisonScale : ℝ)^2-1 := by nlinarith only [hd.1]
  have hsq := Real.sq_sqrt hrad
  have hroot := Real.sqrt_nonneg ((comparisonScale : ℝ)^2-1)
  by_contra hn
  have hp := mul_nonneg
    (show 0 ≤ Real.sqrt ((comparisonScale : ℝ)^2-1)-31/8 by linarith only [le_of_not_gt hn])
    (show 0 ≤ Real.sqrt ((comparisonScale : ℝ)^2-1)+31/8 by linarith only [hroot])
  nlinarith only [hsq,hbound,hp]

theorem far_antitone_shallow {a b t : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (3/2)) (hb : b ∈ Set.Icc (1 : ℝ) (3/2))
    (hab : a ≤ b)
    (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) (Real.sqrt ((comparisonScale : ℝ)^2-1))) :
    far b t ≤ far a t := by
  have hlo : (comparisonScale : ℝ)-1 ≤ t := by
    simpa only [lowerEndpoint,Rat.cast_sub,Rat.cast_one] using ht.1
  have hl : 2 < t-1 := by linarith only [hlo,comparisonScale_bounds.1]
  have hhi : t-1 < 23/8 := by linarith only [ht.2,physical_upper_lt]
  have ha0 : 0 < a := by linarith only [ha.1]
  have hb0 : 0 < b := by linarith only [hb.1]
  have hl0 : 0 < t-1 := by linarith only [hl]
  have hlsq : (t-1)^2 < 9 := by
    have hp := mul_pos (show 0 < 3-(t-1) by linarith only [hhi])
      (show 0 < 3+(t-1) by linarith only [hl])
    nlinarith only [hp]
  have hnum : 0 ≤ (b-a)*(a*b+9-(t-1)^2) :=
    mul_nonneg (sub_nonneg.mpr hab) (by nlinarith only [mul_pos ha0 hb0,hlsq])
  have hid : ((t-1)^2+(b^2-9))/(2*b*(t-1))-
      ((t-1)^2+(a^2-9))/(2*a*(t-1)) =
      (b-a)*(a*b+9-(t-1)^2)/(2*a*b*(t-1)) := by
    field_simp [ha0.ne',hb0.ne',hl0.ne']; ring
  have hnonneg := div_nonneg hnum (by positivity : 0 ≤ 2*a*b*(t-1))
  have hcos : ((t-1)^2+(a^2-9))/(2*a*(t-1)) ≤
      ((t-1)^2+(b^2-9))/(2*b*(t-1)) := by
    linarith only [hid,hnonneg]
  have hangle := Real.antitone_arccos hcos
  exact div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add_right hangle (4*(price : ℝ)*alpha t))
      (Real.arcsin (1/(t-1)))) (by positivity : 0 ≤ 2*Real.pi)

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMonotonicity
