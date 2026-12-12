module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra

@[expose] public section

/-!
# Full physical-domain curvature algebra below radius one third

This extends only F/G/D, not C/H.  The lower radial bound is
`(8 - 2*k)/3 ≤ T`, with `0 < k < 1`.  Instead of differentiating a rational
comparison in T, one positive polynomial identity proves its sign on the
whole two-dimensional region.  The four coefficients in the slack variable
are in the Bernstein basis in k; all displayed coefficients are positive.

No sample, selected radius, or floating-point search occurs in this proof.
-/
namespace DiskCovering.Energy.SupportCapacity.ThirdRadius

noncomputable section

/-- Exactly the three original profiles admitted by the one-third bound. -/
def Admissible (kind : BasicKind) : Prop :=
  kind = .F ∨ kind = .G ∨ kind = .D

instance (kind : BasicKind) : Decidable (Admissible kind) := by
  unfold Admissible
  infer_instance

def cubic (k : ℝ) : ℝ :=
  80*(1-k)^3 + 205*k*(1-k)^2 + 116*k^2*(1-k) + 3*k^3

def margin (T k : ℝ) : ℝ :=
  (T+2*k-k^3)*(T-1)*((T-1)^2-1) -
    T*k*(1-k^2)*(2*(T-1)^2-1)

def positiveMargin (k s : ℝ) : ℝ :=
  2*(4-k)*(1-k)^2*cubic k +
  s*(1824*(1-k)^5 + 6267*k*(1-k)^4 + 7872*k^2*(1-k)^3 +
      5373*k^3*(1-k)^2 + 2322*k^4*(1-k) + 486*k^5) +
  s^2*(1674*(1-k)^4 + 5292*k*(1-k)^3 + 6048*k^2*(1-k)^2 +
      3483*k^3*(1-k) + 891*k^4) +
  s^3*(621*(1-k)^3 + 1647*k*(1-k)^2 + 1431*k^2*(1-k) + 486*k^3) +
  81*s^4

theorem cubic_expansion (k : ℝ) :
    cubic k = 80 - 35*k - 54*k^2 + 12*k^3 := by
  unfold cubic
  ring

/-- The factor 81 clears every denominator of the affine substitution. -/
theorem margin_shift (k s : ℝ) :
    81 * margin ((8-2*k)/3+s) k = positiveMargin k s := by
  unfold margin positiveMargin cubic
  ring

theorem positiveMargin_pos {k s : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hs : 0 ≤ s) :
    0 < positiveMargin k s := by
  have hk : 0 < 1-k := sub_pos.mpr hk1
  have hk4 : 0 < 4-k := by linarith
  have hc : 0 < cubic k := by unfold cubic; positivity
  unfold positiveMargin
  positivity

/-- Strict comparison on the entire admissible normalized radial region. -/
theorem comparison_lt_radial {T k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hT : (8-2*k)/3 ≤ T) :
    comparisonB (T-1) < radialRatio T k := by
  have hT2 : 2 < T := by linarith
  have hTp : 0 < T := by linarith
  have hy : 0 < T-1 := by linarith
  have hy2 : 0 < (T-1)^2-1 := by nlinarith
  have hk2 : 0 < 1-k^2 := by
    have hp := mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1+k)
    nlinarith
  have hs : 0 ≤ T-(8-2*k)/3 := by linarith
  have hN : 0 < margin T k := by
    have hp := positiveMargin_pos hk0 hk1 hs
    rw [← margin_shift] at hp
    have he : (8-2*k)/3+(T-(8-2*k)/3) = T := by ring
    rw [he] at hp
    linarith
  have hden : 0 < T*k*(1-k^2)*(T-1)*((T-1)^2-1) := by positivity
  have hid : radialRatio T k-comparisonB (T-1) =
      margin T k/(T*k*(1-k^2)*(T-1)*((T-1)^2-1)) := by
    unfold radialRatio comparisonB margin
    field_simp [hTp.ne', hk0.ne', hk2.ne', hy.ne', hy2.ne']
  have hpos := div_pos hN hden
  rw [← hid] at hpos
  linarith

/-- Domination by F uses the partial-fraction formula, including signs. -/
theorem profileRatio_le_comparison {j c T : ℝ}
    (hj : j ≤ 1) (hplus : j+c ≤ 2) (hminus : j-c ≤ 0) (hT : 2 < T) :
    profileRatio j c T ≤ comparisonB (T-1) := by
  have h₁ : (1:ℝ)/(T-j) ≤ 1/(T-1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₂ : (1:ℝ)/(2*(T-j-c)) ≤ 1/(2*((T-1)-1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₃ : (1:ℝ)/(2*(T-j+c)) ≤ 1/(2*((T-1)+1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [comparisonB_decompose (by linarith : 1 < T-1)]
  unfold profileRatio
  linarith

theorem parameters {kind : BasicKind} (hkind : Admissible kind) :
    (0:ℝ) < kind.span ∧ (kind.shift:ℝ) ≤ 1 ∧
      (kind.shift:ℝ)+(kind.span:ℝ) ≤ 2 ∧
      (kind.shift:ℝ)-(kind.span:ℝ) ≤ 0 := by
  rcases hkind with rfl | rfl | rfl <;>
    norm_num [DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span]

theorem basic_ratio_lt_radial {kind : BasicKind} (hkind : Admissible kind)
    {T k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hT : (8-2*k)/3 ≤ T) :
    profileRatio kind.shift kind.span T < radialRatio T k := by
  obtain ⟨_, hj, hplus, hminus⟩ := parameters hkind
  exact (profileRatio_le_comparison hj hplus hminus (by linarith)).trans_lt
    (comparison_lt_radial hk0 hk1 hT)

end
end DiskCovering.Energy.SupportCapacity.ThirdRadius
