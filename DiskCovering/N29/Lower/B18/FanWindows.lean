module

public import DiskCovering.N29.Lower.B18.FanDomain

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_triangle sqNorm)
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Basic.VectorAngle

def gap (S T : Bounds) : ℚ := max 0 (max (S.lo-T.hi) (T.lo-S.hi))
def spare (S T V : Bounds) : ℚ := 4-(V.lo-249/100)^2-(gap S T)^2
def chordCos (S T V : Bounds) : ℚ := 1-spare S T V/(2*S.lo*T.lo)
def witnessRow (S V : Bounds) := angleRow S (V.lo-1)
def window (S T V : Bounds) : ℚ := min (82/100) (min ((witnessRow S V).upper+(witnessRow T V).upper) (proposeAngle (chordCos S T V)))
def windowCheck (S T V : Bounds) : Bool :=
  decide (0<S.lo ∧ 0<T.lo ∧ 249/100≤V.lo ∧ S.hi≤V.lo-1 ∧ T.hi≤V.lo-1 ∧
    0≤(witnessRow S V).upper ∧ (witnessRow S V).upper≤3/2 ∧ 0≤(witnessRow T V).upper ∧ (witnessRow T V).upper≤3/2) &&
    (((witnessRow S V).check S (V.lo-1) && (witnessRow T V).check T (V.lo-1)) &&
      Exact.Interval.InverseTrigUpper.acosCheck (chordCos S T V) (proposeAngle (chordCos S T V)))

noncomputable section

private theorem lens_lower {S T V : Bounds} {s t v δ : ℝ} (H : EdgeDomain s t v δ)
    (Hs : Contains S s) (Ht : Contains T t) (Hv : Contains V v) (Sv : 249/100≤(V.lo:ℝ)) :
    (gap S T:ℝ)^2 + 2*s*t*(1-Real.cos δ)+((V.lo:ℝ)-249/100)^2≤4 := by
  have lower : (gap S T:ℝ)≤|s-t| := by
    unfold gap; push_cast
    apply max_le (abs_nonneg _)
    apply max_le
    · linarith [le_abs_self (s-t),Hs.1,Ht.2]
    · linarith [neg_le_abs (s-t),Hs.2,Ht.1]
  have pos : 0≤(gap S T:ℝ) := by unfold gap; push_cast; exact le_max_left _ _
  have hs := pow_le_pow_left₀ pos lower 2
  rw [sq_abs] at hs
  nlinarith only [H.lens,hs,pow_le_pow_left₀ (sub_nonneg.mpr Sv)
    (show (V.lo:ℝ)-249/100≤v-49/100-2 by linarith [Hv.1]) 2]

theorem spare_nonneg {S T V : Bounds} {s t v δ : ℝ} (H : EdgeDomain s t v δ)
    (Hs : Contains S s) (Ht : Contains T t) (Hv : Contains V v) (Sv : 249/100≤(V.lo:ℝ)) :
    0≤(spare S T V:ℝ) := by
  have hst := mul_nonneg (show 0≤s by linarith [H.first.1]) (show 0≤t by linarith [H.last.1])
  unfold spare; push_cast
  nlinarith only [lens_lower H Hs Ht Hv Sv,mul_nonneg hst (sub_nonneg.mpr (Real.cos_le_one δ))]

private theorem projected {S V : Bounds} {z : ℝ} {p w : Point}
    (hs : Contains S z) (zp : 0<z) (W : 0<((V.lo:ℝ)-1)) (base : z≤(V.lo:ℝ)-1)
    (far : (V.lo:ℝ)-1≤length w) (hp : length p=z) (rod : sqDist p w≤1)
    (upper : 0≤((witnessRow S V).upper:ℝ) ∧ ((witnessRow S V).upper:ℝ)≤3/2)
    (ok : (witnessRow S V).check S (V.lo-1)=true) :
    length p*length w*Real.cos ((witnessRow S V).upper:ℝ) ≤ dot p w := by
  let R := (V.lo:ℝ)-1
  let h := length w
  have wp : 0<h := W.trans_le far
  have w_sq : z^2≤h*R := by
    simpa only [pow_two] using mul_le_mul (base.trans far) base zp.le wp.le
  have mono : (z^2+R^2-1)/(2*z*R) ≤ (z^2+h^2-1)/(2*z*h) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have product := mul_nonneg (sub_nonneg.mpr far) (show 0≤R*h-(z^2-1) by nlinarith only [w_sq])
    nlinarith only [mul_nonneg zp.le product]
  have pd : sqDist p w=z^2+h^2-2*dot p w := by
    rw [←hp]; dsimp [h]; rw [length_sq,length_sq]; dsimp [sqDist,dot,sqNorm]; ring
  have dotlower : (z^2+h^2-1)/(2*z*h)≤dot p w/(z*h) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0≤z*h by positivity) (show 0≤2*dot p w-(z^2+h^2-1) by linarith)]
  have cost := (witnessRow S V).sound ok hs
  unfold beta Geometry.Circle.CircleDiskCapacity.width at cost
  rw [div_mul_cancel₀ _ Real.pi_ne_zero] at cost
  push_cast at cost
  rw [one_pow] at cost
  have angleCap : angle p w≤((witnessRow S V).upper:ℝ) :=
    (show angle p w≤Real.arccos ((z^2+R^2-1)/(2*z*R)) by
      unfold angle; rw [hp]; exact Real.arccos_le_arccos (mono.trans dotlower)).trans (by simpa only [R] using cost)
  rw [Geometry.Basic.VectorAngle.gram p w]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (length_nonneg _) (length_nonneg _))
  exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_mem_Icc _ _).1 (by linarith [Real.pi_gt_three,upper.2]) angleCap

/-- The source bound on the signed angle comes from the actual common
exterior witness and the same interior/exterior chord lens. -/
theorem window_sound {S T V : Bounds} {s t v δ : ℝ} (H : EdgeDomain s t v δ)
    (hs : Contains S s) (ht : Contains T t) (hv : Contains V v) (ok : windowCheck S T V=true) :
    |δ|≤(window S T V:ℝ) := by
  obtain ⟨num,others⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨both,chord⟩ := Bool.and_eq_true_iff.mp others
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨sp,tp,low,sb,tb,sl,su,tl,tu⟩ := of_decide_eq_true num
  have sp' : 0<(S.lo:ℝ) := by exact_mod_cast sp
  have tp' : 0<(T.lo:ℝ) := by exact_mod_cast tp
  have vl : 249/100≤(V.lo:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 low
  have spp := sp'.trans_le hs.1
  have tpp := tp'.trans_le ht.1
  obtain ⟨p,z,o,w,hp,hz,ho,gram,_,rw₁,rw₂,rw₃⟩ := H.witness
  have ww : (V.lo:ℝ)-1≤length w := by
    have h := length_vsub_triangle o w (0,0)
    rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,ho] at h
    linarith [hv.1,Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa using rw₃ : sqDist o w≤(1:ℝ)^2)]
  have absPi : |δ|≤Real.pi := by linarith [H.turn,Real.pi_gt_three]
  have ang : angle p z=|δ| := by
    unfold angle; rw [gram,hp,hz,mul_div_cancel_left₀ _ (mul_pos spp tpp).ne',←Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) absPi]
  have sw : s≤(V.lo:ℝ)-1 := hs.2.trans (by exact_mod_cast sb)
  have tw : t≤(V.lo:ℝ)-1 := ht.2.trans (by exact_mod_cast tb)
  have lbd : 0≤((witnessRow S V).upper:ℝ) ∧ ((witnessRow S V).upper:ℝ)≤3/2 := by
    refine ⟨by exact_mod_cast sl, ?_⟩
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 su
  have rbd : 0≤((witnessRow T V).upper:ℝ) ∧ ((witnessRow T V).upper:ℝ)≤3/2 := by
    refine ⟨by exact_mod_cast tl, ?_⟩
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 tu
  have witnessPay := Geometry.Rod.AngularWitness.cap_pair (by rwa [hp]) (by rwa [hz]) (show 0<length w by linarith)
    lbd.1 (by linarith [Real.pi_gt_three,lbd.2]) rbd.1 (by linarith [Real.pi_gt_three,rbd.2])
    (projected hs spp (by linarith) sw ww hp rw₁ lbd left)
    (projected ht tpp (by linarith) tw ww hz rw₂ rbd right)
  have lens := lens_lower H hs ht hv vl
  have st := mul_le_mul hs.1 ht.1 tp'.le spp.le
  have bound : 1-Real.cos δ ≤ (spare S T V:ℝ)/(2*(S.lo:ℝ)*T.lo) := by
    apply (le_div_iff₀ (by positivity)).mpr
    unfold spare; push_cast
    nlinarith only [lens,mul_le_mul_of_nonneg_right st (sub_nonneg.mpr (Real.cos_le_one δ))]
  have cap := Exact.Interval.InverseTrigUpper.acos_sound chord (x:=Real.cos δ) (by unfold chordCos; push_cast; linarith)
  rw [←Real.cos_abs,Real.arccos_cos (abs_nonneg _) absPi] at cap
  rw [ang] at witnessPay
  unfold window; push_cast
  exact le_min H.turn (le_min witnessPay cap)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
