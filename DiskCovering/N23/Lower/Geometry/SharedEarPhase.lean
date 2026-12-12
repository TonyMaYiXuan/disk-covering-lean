module

public import DiskCovering.N23.Lower.Geometry.SharedEarShadowConcavity

@[expose] public section

/-! Phase-sensitive loss for the same physical short ear. A global
quadratic cosine bound on the entire half-turn interval suffices for
the fixed N23 budgets, so no local maximum search is used. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarPhase
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

theorem sine_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi/2)) Real.sin := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=Real.cos) (f'':=fun x => -Real.sin x)
    (convex_Icc _ _) Real.continuous_sin.continuousOn
  · intro x _
    exact (Real.hasDerivAt_sin x).hasDerivWithinAt
  · intro x _
    exact (Real.hasDerivAt_cos x).hasDerivWithinAt
  · intro x hx
    have hi : x ∈ Set.Ioo (0 : ℝ) (Real.pi/2) := by
      simpa only [interior_Icc] using hx
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hi.1.le
      (by linarith only [hi.2,Real.pi_pos]))

theorem arcsin_mix {x y t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.arcsin ((1-t)*x+t*y) ≤ (1-t)*Real.arcsin x+t*Real.arcsin y := by
  have hax : Real.arcsin x ∈ Set.Icc (0 : ℝ) (Real.pi/2) :=
    ⟨by simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx.1,
      Real.arcsin_le_pi_div_two _⟩
  have hay : Real.arcsin y ∈ Set.Icc (0 : ℝ) (Real.pi/2) :=
    ⟨by simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hy.1,
      Real.arcsin_le_pi_div_two _⟩
  have hm := sine_concave.2 hax hay (sub_nonneg.mpr ht.2) ht.1
    (show (1-t)+t=1 by ring)
  simp only [smul_eq_mul,Real.sin_arcsin (by linarith only [hx.1]) hx.2,
    Real.sin_arcsin (by linarith only [hy.1]) hy.2] at hm
  have harg : (1-t)*Real.arcsin x+t*Real.arcsin y ∈
      Set.Icc (0 : ℝ) (Real.pi/2) := by
    have h0 := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hax.1)
      (mul_nonneg ht.1 hay.1)
    have hx' := mul_le_mul_of_nonneg_left hax.2 (sub_nonneg.mpr ht.2)
    have hy' := mul_le_mul_of_nonneg_left hay.2 ht.1
    exact ⟨h0,by nlinarith only [hx',hy']⟩
  have h := Real.arcsin_le_arcsin hm
  rwa [Real.arcsin_sin (by linarith only [harg.1,Real.pi_pos]) harg.2] at h

theorem cosine_quadratic_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/2)) :
    4*x^2 ≤ 1-Real.cos (Real.pi*x) := by
  have hπ4 : Real.pi/4 ∈ Set.Icc (0 : ℝ) (Real.pi/2) := by
    constructor <;> linarith only [Real.pi_pos]
  have hs := sine_concave.2
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi/2) by
      constructor <;> linarith only [Real.pi_pos]) hπ4
    (show 0 ≤ 1-2*x by linarith only [hx.2])
    (show 0 ≤ 2*x by linarith only [hx.1]) (show 1-2*x+2*x=1 by ring)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add,Real.sin_pi_div_four] at hs
  have he : 2*x*(Real.pi/4)=Real.pi*x/2 := by ring
  rw [he] at hs
  have hsin : x*Real.sqrt 2 ≤ Real.sin (Real.pi*x/2) := by nlinarith only [hs]
  have hsin0 : 0 ≤ Real.sin (Real.pi*x/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (mul_nonneg Real.pi_pos.le hx.1) (by norm_num))
      (by nlinarith only [hx.2,Real.pi_pos])
  have hsquare := (sq_le_sq₀
    (mul_nonneg hx.1 (Real.sqrt_nonneg 2)) hsin0).mpr hsin
  have hroot := congrArg (fun z : ℝ => x^2*z) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hc := Real.cos_two_mul (Real.pi*x/2)
  rw [show 2*(Real.pi*x/2)=Real.pi*x by ring] at hc
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi*x/2)
  nlinarith only [hsquare,hroot,hc,hcircle]

theorem cosine_quadratic {w : ℝ} (hw : |w| ≤ 1/2) :
    4*w^2 ≤ 1-Real.cos (Real.pi*w) := by
  have h := cosine_quadratic_nonneg ⟨abs_nonneg w,hw⟩
  have hc : Real.cos (Real.pi*|w|)=Real.cos (Real.pi*w) := by
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,Real.cos_neg]
  rwa [sq_abs,hc] at h

theorem quadratic_price {η k w : ℝ} (hk : 0 < k) (hw : |w| ≤ 1/2) :
    η*w-k*(1-Real.cos (Real.pi*w)) ≤ η^2/(16*k) := by
  have hc := mul_le_mul_of_nonneg_left (cosine_quadratic hw) hk.le
  have hs := sq_nonneg (8*k*w-η)
  apply (le_div_iff₀ (show 0 < 16*k by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 16*k by positivity)
  nlinarith only [hm,hs]

def phasePort (a p : ℝ) : ℝ :=
  (Real.arcsin ((1+Real.sin (Real.pi*p))/(radialT U a-1))/Real.pi+normal a)/4

def loss (a : ℝ) : ℝ := (wide a-normal a)/4

theorem phasePort_le {a p : ℝ} (ha : a ∈ physicalDomain U)
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) :
    phasePort a p ≤ port a-(1-Real.sin (Real.pi*p))*loss a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hL : 0 < radialT U a-1 := by linarith only [hT]
  have h1 : 1/(radialT U a-1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one hL).mpr (by linarith only [hT])⟩
  have h2 : 2/(radialT U a-1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one hL).mpr (by linarith only [hT])⟩
  have hs : Real.sin (Real.pi*p) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
      (by nlinarith only [hp.2,Real.pi_pos]),Real.sin_le_one _⟩
  have h := arcsin_mix h1 h2 hs
  have he : (1-Real.sin (Real.pi*p))*(1/(radialT U a-1))+
      Real.sin (Real.pi*p)*(2/(radialT U a-1)) =
      (1+Real.sin (Real.pi*p))/(radialT U a-1) := by ring
  rw [he] at h
  have hd := div_le_div_of_nonneg_right h Real.pi_pos.le
  simp only [phasePort,port,loss,normal,wide,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,
    Nat.cast_one,Nat.cast_ofNat,profile]
  simp only [add_div,mul_div_assoc] at hd ⊢
  nlinarith only [hd]

theorem short_ear_phase_bound {A H B W₀ W₁ : Point} {a b p : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw₀ : U*(radialT U a-1) ≤ length W₀)
    (hw₁ : U*(radialT U b-1) ≤ length W₁)
    (hA : sqDist W₀ A ≤ U^2) (hH₀ : sqDist W₀ H ≤ U^2)
    (hH₁ : sqDist W₁ H ≤ U^2) (hB : sqDist W₁ B ≤ U^2)
    (hAB : edgeLength A B ≤ 2*U*Real.sin (Real.pi*p)) :
    viewShare A B ≤ phasePort a p+phasePort b p := by
  have hTa := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hTb := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1
  have hs : 0 ≤ Real.sin (Real.pi*p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp.1)
      (by nlinarith only [hp.2,Real.pi_pos])
  have h := shared_ear_angle_of_half_chord U_pos
    (show 2*U < U*(radialT U a-1) by nlinarith only [hTa,U_pos])
    (show 2*U < U*(radialT U b-1) by nlinarith only [hTb,U_pos])
    (mul_nonneg U_pos.le hs) (mul_le_of_le_one_right U_pos.le (Real.sin_le_one _))
    hw₀ hw₁ hA hH₀ hH₁ hB (by simpa only [mul_assoc] using hAB)
  have hrat (x : ℝ) :
      (U+U*Real.sin (Real.pi*p))/(U*(radialT U x-1)) =
        (1+Real.sin (Real.pi*p))/(radialT U x-1) := by
    rw [show U+U*Real.sin (Real.pi*p)=U*(1+Real.sin (Real.pi*p)) by ring]
    exact mul_div_mul_left _ _ U_pos.ne'
  have hunit (x : ℝ) : U/(U*(radialT U x-1)) = 1/(radialT U x-1) := by
    simpa only [mul_one] using
      (mul_div_mul_left 1 (radialT U x-1) U_pos.ne')
  rw [hrat a,hrat b,hunit a,hunit b] at h
  simp only [phasePort,normal,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,Nat.cast_one,profile]
  convert h using 1; field_simp [Real.pi_ne_zero]; ring

theorem phase_price {a b p v η k : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hv : v ≤ phasePort a p+phasePort b p)
    (hk : 0 < k) (hkl : k ≤ loss a+loss b) :
    v-η*p ≤ port a+port b-η/2+η^2/(16*k) := by
  let w := 1/2-p
  have hw : |w| ≤ 1/2 := by
    rw [abs_le]
    dsimp only [w]
    constructor <;> linarith only [hp.1,hp.2]
  have hc : Real.cos (Real.pi*w)=Real.sin (Real.pi*p) := by
    rw [show Real.pi*w=Real.pi/2-Real.pi*p by dsimp only [w];ring,
      Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  have hl := add_le_add (phasePort_le ha hp) (phasePort_le hb hp)
  have hm := mul_le_mul_of_nonneg_left hkl
    (sub_nonneg.mpr (Real.sin_le_one (Real.pi*p)))
  have hprice := quadratic_price (η:=η) hk hw
  rw [hc] at hprice
  dsimp only [w] at hprice
  nlinarith only [hv,hl,hm,hprice]

end
end DiskCovering.N23.Lower.Geometry.SharedEarPhase
