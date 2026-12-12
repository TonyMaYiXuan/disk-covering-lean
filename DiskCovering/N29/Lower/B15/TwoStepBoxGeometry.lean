module

public import DiskCovering.N29.Lower.B15.TwoStepBoxes

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open Exact.Interval Geometry.Circle.HarmonicCapTree B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
noncomputable section

structure Encloses (T F : Bounds) (t φ : ℝ) : Prop where
  st : Contains (unitWave false T) (Real.sin t)
  ct : Contains (unitWave true T) (Real.cos t)
  sf : Contains (unitWave false F) (Real.sin φ)
  cf : Contains (unitWave true F) (Real.cos φ)
  transition : Contains (wave false (addBounds T F)) (Real.sin (t+φ))

theorem enclosures {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L)
    (st : Contains T t) (sf : Contains F φ) (tspan : |midpoint T|≤7) (fspan : |midpoint F|≤7)
    (both : |midpoint (addBounds T F)|≤7) : Encloses T F t φ:=by
  have tπ : t≤Real.pi/2:=by linarith only [H.angle.2,Real.pi_gt_three]
  have n (x : ℝ) (lo : 0≤x) (hi : x≤Real.pi/2) : 0≤Real.sin x ∧ 0≤Real.cos x :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi lo (by linarith only [hi,Real.pi_pos]),
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [lo,Real.pi_pos],hi⟩⟩
  exact ⟨unit_sound st tspan false (n t H.angle.1.le tπ).1,unit_sound st tspan true (n t H.angle.1.le tπ).2,
    unit_sound sf fspan false (n φ H.phase.1 H.phase.2).1,unit_sound sf fspan true (n φ H.phase.1 H.phase.2).2,
    wave_sound (addBounds_contains st sf) both false⟩

theorem product_bound {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (E : Encloses T F t φ) :
    (lowerProduct T F:ℝ)≤P ∧ (49/4:ℝ)≤lowerProduct T F := by
  have P0 : 0≤P:=by linarith only [H.inner]
  have pos : 0≤(q:ℝ)^2-1:=by norm_num [q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have base : (baseProduct:ℝ)=49/4 := by norm_num [baseProduct]
  dsimp only [lowerProduct]
  split
  · rename_i hp
    push_cast
    rw [base]
    constructor
    · apply max_le H.inner
      apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
      have lower:=mul_le_mul_of_nonneg_left E.sf.1 pos
      have outer:=mul_le_mul_of_nonneg_left E.transition.2 P0
      exact lower.trans (H.hand.trans outer)
    · exact le_max_left _ _
  · rw [base];exact ⟨H.inner,le_rfl⟩

theorem variance_bound {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (E : Encloses T F t φ) :
    V≤(upperVariance T F:ℝ) := by
  have p:=product_bound H E
  have sin0:=Real.sin_nonneg_of_nonneg_of_le_pi H.phase.1 (by linarith only [H.phase.2,Real.pi_pos])
  have C0 : (unitWave true T).hi≤1:=min_le_left _ _
  have c : 0≤1-((unitWave true T).hi:ℝ):=sub_nonneg.mpr (by exact_mod_cast C0)
  have p0 : 0≤(lowerProduct T F:ℝ):=by linarith only [p.2]
  have joint:=mul_le_mul p.1 (sub_le_sub_left E.ct.2 1) c (p0.trans p.1)
  have top:=pow_le_pow_left₀ sin0 E.sf.2 2
  have eq:=H.gram;rw [H.chord] at eq
  unfold upperVariance;push_cast;nlinarith only [eq,joint,top]

theorem normalized_skew {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (E : Encloses T F t φ)
    (term : 0≤kappa T F) (check : upperVariance T F≤(kappa T F)^2*(4*lowerProduct T F+upperVariance T F)) :
    Real.sqrt (V/(4*P+V))≤(kappa T F:ℝ) := by
  have p:=product_bound H E;have v:=variance_bound H E
  have rho : 0<(lowerProduct T F:ℝ):=by linarith only [p.2]
  have P0:=rho.trans_le p.1
  have V0:=H.variance
  have maxv:=V0.trans v
  have f : V/(4*P+V)≤(upperVariance T F:ℝ)/(4*(lowerProduct T F:ℝ)+upperVariance T F):=by
    apply (div_le_div_iff₀ (by linarith only [P0,V0]) (by linarith only [rho,maxv])).mpr
    have r:=mul_le_mul p.1 v V0 P0.le
    nlinarith only [r]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by exact_mod_cast term,f.trans ?_⟩
  apply (div_le_iff₀ (by linarith only [rho,maxv])).mpr
  exact_mod_cast check

theorem xi_bound {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (E : Encloses T F t φ) (st : Contains T t)
    (term : 0≤kappa T F) (check : upperVariance T F≤(kappa T F)^2*(4*lowerProduct T F+upperVariance T F)) :
    (xi T F:ℝ) ≤ max 0 ((Real.pi-t)/2-DiskCovering.N29.Lower.Classification.TriangleRadialAngles.imbalance P V t) := by
  have root:=normalized_skew H E term check
  have kh : 0≤(kappa T F:ℝ):=by exact_mod_cast term
  have cos0:=add_nonneg (by norm_num : (0:ℝ)≤1) (Real.cos_nonneg_of_mem_Icc (show t∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith only [H.angle.1,Real.pi_pos],by linarith only [H.angle.2,Real.pi_gt_three]⟩))
  dsimp only [xi]
  split
  · rename_i s
    push_cast
    apply max_le_max le_rfl
    have ts : 0<((unitWave false T).lo:ℝ):=by exact_mod_cast s
    have sn:=ts.trans_le E.st.1
    have cos_hi : 1+Real.cos t≤1+((unitWave true T).hi:ℝ) := by linarith only [E.ct.2]
    have hi:=mul_le_mul root cos_hi cos0 kh
    have div' : DiskCovering.N29.Lower.Classification.TriangleRadialAngles.imbalance P V t≤(kappa T F:ℝ)*(1+(unitWave true T).hi)/(unitWave false T).lo:=by
      unfold DiskCovering.N29.Lower.Classification.TriangleRadialAngles.imbalance
      exact (div_le_div_of_nonneg_right hi sn.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg kh (cos0.trans cos_hi)) ts E.st.1)
    linarith only [Real.pi_gt_d6,st.2,div']
  · simpa only [Rat.cast_zero] using (le_max_left (0:ℝ) ((Real.pi-t)/2-DiskCovering.N29.Lower.Classification.TriangleRadialAngles.imbalance P V t))

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
