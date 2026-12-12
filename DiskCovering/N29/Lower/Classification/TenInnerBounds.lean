module

public import DiskCovering.N29.Lower.Classification.TenInnerMass

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)
open DiskCovering.N29.Lower.Classification.TenPrice Geometry.Circle.HarmonicCircleMass Set Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

/-- The compact domains of the original checker. The same t enters every
fixed term and the two convex y endpoints. -/
structure FiniteCaps (l : Layer) : Prop where
  outer : ∀ t ∈ Icc (351/100 : ℝ) (22/5), fixedMass l t ≤ (outerCap l : ℝ)
  far : ∀ t ∈ Icc (249/100 : ℝ) (351/100), fixedMass l t ≤ (shellCap l : ℝ)
  near : ∀ t ∈ Icc (151/100 : ℝ) (249/100),∀ s ∈ Icc (102/100 : ℝ) 2,
    |t-s| ≤ 49/100 →
    fixedMass l t + movingMass l t s ((t-s)^2) ≤ (shellCap l : ℝ) ∧
    fixedMass l t + movingMass l t s ((49/100 : ℝ)^2) ≤ (shellCap l : ℝ)

private theorem beta_tail {R t : ℝ} (hR : 149/100<R) (hR' : R≤451/100) (ht : 22/5≤t) :
    beta R t ≤ beta R (22/5) := by
  have hpos : 0<R := by linarith
  have ht0 : 0<t := by linarith
  have hs := pow_le_pow_left₀ hpos.le hR' 2
  have hbase : 0 ≤ (22/5)*t+1-R^2 := by nlinarith only [hs,ht]
  have hprod := mul_nonneg (sub_nonneg.mpr ht) hbase
  have he : ((22/5 : ℝ)^2+R^2-1)/(2*(22/5)*R) ≤ (t^2+R^2-1)/(2*t*R) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg hprod hpos.le]
  unfold beta Geometry.Circle.CircleDiskCapacity.width
  simpa only [one_pow] using
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.arccos_le_arccos he)
      Real.pi_pos.le) Real.pi_pos.le

theorem FiniteCaps.outer_bound {l : Layer} (C : FiniteCaps l) {t : ℝ} (ht : 351/100≤t) :
    fixedMass l t ≤ (outerCap l : ℝ) := by
  by_cases h : t≤22/5
  · exact C.outer t ⟨ht,h⟩
  apply le_trans _ (C.outer (22/5) ⟨by norm_num,le_rfl⟩)
  apply Finset.sum_le_sum
  intro k _
  obtain ⟨hm,hM,hp⟩ := (table_bounds l).1 k
  have lower : (149/100 : ℝ)<(radius l k : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt.mpr hm : ((_ : ℚ) : ℝ) < _)
  have upper : (radius l k : ℝ)≤451/100 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le.mpr hM : (_ : ℝ) ≤ ((_ : ℚ) : ℝ))
  apply mul_le_mul_of_nonneg_left (beta_tail lower upper (le_of_not_ge h))
  exact_mod_cast hp.le

theorem FiniteCaps.shell_bound {l : Layer} (C : FiniteCaps l) {S X : Point}
    (ht : 151/100 ≤ length S) (hx : length X ≤ 49/100) :
    fixedMass l (length S) + movingMass l (length S) (length (Geometry.Basic.vsub S X)) (sqNorm X) ≤ (shellCap l : ℝ) := by
  let t := length S
  let s := length (Geometry.Basic.vsub S X)
  let x := length X
  have h₁ := length_vsub_triangle S X (0,0)
  rw [length_vsub_zero,length_vsub_zero] at h₁
  have h₂ := length_vsub_triangle S (0,0) X
  rw [length_vsub_zero,length_zero_vsub] at h₂
  have hw : |t-s| ≤ x := abs_le.mpr ⟨by dsimp [t,s,x]; linarith,by dsimp [t,s,x]; linarith⟩
  have hst : 102/100 ≤ s := by dsimp [s]; linarith
  have hcap : (outerCap l : ℝ) ≤ (shellCap l : ℝ) := by exact_mod_cast (table_bounds l).2.2.2.1
  have hpos : (0:ℝ)<(lam l : ℝ) := by exact_mod_cast (table_bounds l).2.1
  change fixedMass l t + movingMass l t s (sqNorm X) ≤ _
  by_cases hfar : 249/100 ≤ t
  · have hz : 2≤s := by dsimp [t] at hfar; dsimp [s]; linarith
    rw [movingMass,capMass_zero hz,mul_zero,add_zero]
    by_cases ho : 351/100 ≤ t
    · exact (C.outer_bound ho).trans hcap
    · exact C.far t ⟨hfar,(le_of_not_ge ho)⟩
  have hbox : t ∈ Icc (151/100 : ℝ) (249/100) := ⟨ht,le_of_not_ge hfar⟩
  by_cases h2 : 2≤s
  · have htest : |t-2| ≤ 49/100 := abs_le.mpr ⟨by linarith [hbox.1],by linarith [hbox.2]⟩
    have h := (C.near t hbox 2 ⟨by norm_num,le_rfl⟩ htest).1
    simpa only [movingMass,capMass_zero h2,capMass_zero (le_refl (2:ℝ)),mul_zero,add_zero] using h
  have hy : sqNorm X ∈ Icc ((t-s)^2) ((49/100 : ℝ)^2) := by
    rw [← length_sq]; change (t-s)^2≤x^2 ∧ x^2≤_
    obtain ⟨hl,hu⟩ := abs_le.mp hw
    exact ⟨by nlinarith only [mul_nonneg (show 0≤x-(t-s) by linarith) (show 0≤x+(t-s) by linarith)],
      pow_le_pow_left₀ (length_nonneg X) hx 2⟩
  obtain ⟨ha,hb⟩ := C.near t hbox s ⟨hst,le_of_not_ge h2⟩ (hw.trans hx)
  unfold movingMass at ha hb ⊢
  have hfinal := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (b := -(27/10)) (c := 27/10)
    (t := t) (bound := ((shellCap l : ℝ)-fixedMass l t)/(lam l : ℝ))
    (by norm_num) (by linarith : 0<s) hy
    ((le_div_iff₀ hpos).mpr (by linarith only [ha, mul_comm (lam l : ℝ) (capMass (-(27/10)) (27/10) t s ((t-s)^2))]))
    ((le_div_iff₀ hpos).mpr (by linarith only [hb, mul_comm (lam l : ℝ) (capMass (-(27/10)) (27/10) t s ((49/100 : ℝ)^2))]))
  have hh := (le_div_iff₀ hpos).mp hfinal
  linarith only [hh,mul_comm (lam l : ℝ) (capMass (-(27/10)) (27/10) t s (sqNorm X))]

theorem exclude_one_deep {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hc : covers n c r) (hr : 0<r) (hU : r≤(Root.cap : ℝ))
    {l : Layer} (C : FiniteCaps l) (hs : (shells c r).card=9)
    (ho : (DiskCovering.N29.Lower.Classification.NineDisk.touches c r).card=outerCount l) : False := by
  let X := unitCenter c r j
  let Z := unitCenter c r
  have hS : (∑ i : shells c r, (fixedMass l (length (Z i.val))+
      movingMass l (length (Z i.val)) (length (Geometry.Basic.vsub (Z i.val) X)) (sqNorm X))) ≤
      ∑ _i : shells c r,(shellCap l : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact C.shell_bound (site_min hr hU (Sum.inl i)) (H.e49 hr hU)
  have hO : (∑ i : DiskCovering.N29.Lower.Classification.NineDisk.touches c r,fixedMass l (length (Z i.val))) ≤
      ∑ _i : DiskCovering.N29.Lower.Classification.NineDisk.touches c r,(outerCap l : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    apply C.outer_bound
    dsimp [Z]
    linarith [unit_outer_min hr i.property,physical_scale hr hU]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,hs,ho,nsmul_eq_mul,Nat.cast_ofNat] at hS hO
  have h := (H.joint_budget hc hr hU l).trans (add_le_add hS hO)
  have hstrict : 9*(shellCap l : ℝ)+(outerCount l : ℝ)*(outerCap l : ℝ)<31415/10000 := by
    have hq : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (table_bounds l).2.2.2.2
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_div] using hq
  linarith only [h,hstrict,Real.pi_gt_d4]

end
end DiskCovering.N29.Lower.Classification.TenInnerRadial
