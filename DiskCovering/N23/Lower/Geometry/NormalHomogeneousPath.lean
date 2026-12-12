module

public import DiskCovering.N23.Lower.Geometry.NormalHomogeneous

@[expose] public section

/-! Integration of the radial sine-product inequality. The two smooth
pieces meet where the larger source angle reaches pi/2. The actual
threshold is reached either before that point or on the constant-endpoint
piece; there is no differentiability assumption across the join. -/
namespace DiskCovering.N23.Lower.Geometry.NormalHomogeneous

noncomputable section

def pathSine (a b : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * Real.sin (a x) * Real.sin (b x)

def pathRatio (a b : ℝ → ℝ) (x : ℝ) : ℝ := Real.arcsin (pathSine a b x) / x

def pathDerivative (a b da db x : ℝ) : ℝ :=
  (x * (2 * (Real.cos a * da * Real.sin b + Real.sin a * Real.cos b * db)) /
    Real.sqrt (1 - (2 * Real.sin a * Real.sin b)^2) -
    Real.arcsin (2 * Real.sin a * Real.sin b)) / x^2

theorem threshold_pos : 0 < Real.sin (Real.pi / 3) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [Real.pi_pos])

theorem threshold_lt_one : Real.sin (Real.pi / 3) < 1 := by
  have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi / 3 by linarith only [Real.pi_pos])
    (le_refl (Real.pi / 2)) (show Real.pi / 3 < Real.pi / 2 by linarith only [Real.pi_pos])
  rwa [Real.sin_pi_div_two] at h

theorem arcsin_threshold : Real.arcsin (Real.sin (Real.pi / 3)) = Real.pi / 3 :=
  Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])

theorem pathRatio_hasDerivAt {a b : ℝ → ℝ} {da db x : ℝ}
    (hx : 0 < x) (ha : HasDerivAt a da x) (hb : HasDerivAt b db x)
    (harg0 : 0 ≤ pathSine a b x) (harg1 : pathSine a b x < 1) :
    HasDerivAt (pathRatio a b) (pathDerivative (a x) (b x) da db x) x := by
  have hs := (((Real.hasDerivAt_sin (a x)).comp x ha).const_mul 2).mul
    ((Real.hasDerivAt_sin (b x)).comp x hb)
  have hs' : HasDerivAt (pathSine a b)
      (2 * (Real.cos (a x) * da * Real.sin (b x) +
        Real.sin (a x) * (Real.cos (b x) * db))) x := by
    change HasDerivAt (pathSine a b) _ x at hs
    apply hs.congr_deriv
    simp only [Function.comp_apply]
    ring
  have h := ((Real.hasDerivAt_arcsin
    (show pathSine a b x ≠ -1 by linarith only [harg0]) harg1.ne).comp x hs').div
      (hasDerivAt_id x) hx.ne'
  change HasDerivAt (pathRatio a b) _ x at h
  apply h.congr_deriv
  simp only [pathDerivative, pathSine, id_eq, Function.comp_apply, mul_one]
  ring

theorem pathRatio_monotone {lo hi : ℝ} {a b da db : ℝ → ℝ}
    (hlo : 0 < lo)
    (hac : ContinuousOn a (Set.Icc lo hi)) (hbc : ContinuousOn b (Set.Icc lo hi))
    (hphysical : ∀ x ∈ Set.Icc lo hi,
      a x ∈ positiveHalfDomain ∧ b x ∈ positiveHalfDomain)
    (hproduct : ∀ x ∈ Set.Icc lo hi, pathSine a b x ≤ Real.sin (Real.pi / 3))
    (had : ∀ x ∈ Set.Ioo lo hi, HasDerivAt a (da x) x)
    (hbd : ∀ x ∈ Set.Ioo lo hi, HasDerivAt b (db x) x)
    (hascale : ∀ x ∈ Set.Ioo lo hi,
      x * da x * Real.cos (a x) = a x * Real.cos (a x))
    (hbscale : ∀ x ∈ Set.Ioo lo hi,
      x * db x * Real.cos (b x) = b x * Real.cos (b x)) :
    MonotoneOn (pathRatio a b) (Set.Icc lo hi) := by
  have hcont : ContinuousOn (pathRatio a b) (Set.Icc lo hi) := by
    have hprod : ContinuousOn (pathSine a b) (Set.Icc lo hi) :=
      (continuous_const.continuousOn.mul
        (Real.continuous_sin.comp_continuousOn hac)).mul
        (Real.continuous_sin.comp_continuousOn hbc)
    apply ContinuousOn.div
      (Real.continuous_arcsin.comp_continuousOn hprod)
      continuous_id.continuousOn
    intro x hx
    exact (hlo.trans_le hx.1).ne'
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
    (f' := fun x => pathDerivative (a x) (b x) (da x) (db x) x)
  · intro x hx
    have hinside : x ∈ Set.Ioo lo hi := by simpa only [interior_Icc] using hx
    have hc : x ∈ Set.Icc lo hi := ⟨hinside.1.le, hinside.2.le⟩
    have hp := hphysical x hc
    apply (pathRatio_hasDerivAt (hlo.trans hinside.1)
      (had x hinside) (hbd x hinside) ?_ ?_).hasDerivWithinAt
    · exact mul_nonneg (mul_nonneg (by norm_num) (sine_pos hp.1).le) (sine_pos hp.2).le
    · exact (hproduct x hc).trans_lt threshold_lt_one
  · intro x hx
    have hinside : x ∈ Set.Ioo lo hi := by simpa only [interior_Icc] using hx
    have hc : x ∈ Set.Icc lo hi := ⟨hinside.1.le, hinside.2.le⟩
    exact angle_ratio_derivative_nonneg (hlo.trans hinside.1)
      (hphysical x hc).1 (hphysical x hc).2 (hproduct x hc)
      (hascale x hinside) (hbscale x hinside)

theorem scaled_angle_mem {t x L : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc (1 : ℝ) L)
    (hL : L * t ≤ Real.pi / 2) : x * t ∈ positiveHalfDomain := by
  exact ⟨mul_pos (by linarith only [hx.1]) ht,
    (mul_le_mul_of_nonneg_right hx.2 ht.le).trans hL⟩

theorem unclipped_scale_bound {t v L : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hL : 1 ≤ L) (hLt : L * t ≤ Real.pi / 2) (hLv : L * v ≤ Real.pi / 2)
    (hp : 2 * Real.sin (L*t) * Real.sin (L*v) ≤ Real.sin (Real.pi / 3)) :
    Real.arcsin (2 * Real.sin t * Real.sin v) ≤
      Real.arcsin (2 * Real.sin (L*t) * Real.sin (L*v)) / L := by
  have hm := pathRatio_monotone (a := fun x => x*t) (b := fun x => x*v)
    (da := fun _ => t) (db := fun _ => v) (lo := 1) (hi := L) (by norm_num)
    (by fun_prop) (by fun_prop)
    (fun x hx => ⟨scaled_angle_mem ht hx hLt, scaled_angle_mem hv hx hLv⟩)
    (by
      intro x hx
      have ht' := scaled_angle_mem ht hx hLt
      have hv' := scaled_angle_mem hv hx hLv
      have hte : L*t ∈ positiveHalfDomain := scaled_angle_mem ht ⟨hL, le_rfl⟩ hLt
      have hve : L*v ∈ positiveHalfDomain := scaled_angle_mem hv ⟨hL, le_rfl⟩ hLv
      have hs1 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2) ≤ x*t by linarith only [ht'.1, Real.pi_pos]) hLt
        (mul_le_mul_of_nonneg_right hx.2 ht.le)
      have hs2 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2) ≤ x*v by linarith only [hv'.1, Real.pi_pos]) hLv
        (mul_le_mul_of_nonneg_right hx.2 hv.le)
      have hmul := mul_le_mul hs1 hs2 (sine_pos hv').le (sine_pos hte).le
      have hmul' := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 by norm_num)
      exact (show pathSine (fun x => x*t) (fun x => x*v) x ≤
        2 * Real.sin (L*t) * Real.sin (L*v) by
          dsimp only [pathSine]; nlinarith only [hmul']).trans hp)
    (fun x _ => by simpa only [id_eq, one_mul] using (hasDerivAt_id x).mul_const t)
    (fun x _ => by simpa only [id_eq, one_mul] using (hasDerivAt_id x).mul_const v)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have h := hm ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  simpa only [pathRatio, pathSine, one_mul, div_one] using h

theorem saturated_scale_bound {t k L : ℝ} (ht : 0 < t) (hk : 0 < k)
    (hkL : k ≤ L) (hLt : L * t ≤ Real.pi / 2)
    (hp : 2 * Real.sin (L*t) ≤ Real.sin (Real.pi / 3)) :
    Real.arcsin (2 * Real.sin (k*t)) / k ≤
      Real.arcsin (2 * Real.sin (L*t)) / L := by
  have hmem (x : ℝ) (hx : x ∈ Set.Icc k L) : x*t ∈ positiveHalfDomain :=
    ⟨mul_pos (hk.trans_le hx.1) ht, (mul_le_mul_of_nonneg_right hx.2 ht.le).trans hLt⟩
  have hm := pathRatio_monotone (a := fun x => x*t) (b := fun _ => Real.pi/2)
    (da := fun _ => t) (db := fun _ => 0) hk (by fun_prop) (by fun_prop)
    (fun x hx => ⟨hmem x hx, by constructor <;> linarith only [Real.pi_pos]⟩)
    (by
      intro x hx
      have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2) ≤ x*t by linarith only [(hmem x hx).1, Real.pi_pos]) hLt
        (mul_le_mul_of_nonneg_right hx.2 ht.le)
      simp only [pathSine, Real.sin_pi_div_two, mul_one]
      linarith only [hsin, hp])
    (fun x _ => by simpa only [id_eq, one_mul] using (hasDerivAt_id x).mul_const t)
    (fun _ _ => hasDerivAt_const _ _)
    (fun _ _ => rfl)
    (by intro x _; simp only [Real.cos_pi_div_two, mul_zero])
  have h := hm ⟨le_rfl, hkL⟩ ⟨hkL, le_rfl⟩ hkL
  simpa only [pathRatio, pathSine, Real.sin_pi_div_two, mul_one] using h

end
end DiskCovering.N23.Lower.Geometry.NormalHomogeneous
