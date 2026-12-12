module

public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope

@[expose] public section

/-! The same physical cap-endpoint supplement supplies a uniform
curvature, independent of whether the attached root contribution is N
or NN. Its second derivative is at most -pi/2, hence at most -3/2.
Adding 3 a^2/4 therefore gives a concave function on the full closed
physical interval. A single prescribed point jet bounds either endpoint
by F(a0)+F'(a0)^2/3; no new arc anchor or phase search is needed. -/
namespace DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope
open Root (U U_lt_third U_pos)

open Energy.SupportCapacity
noncomputable section

private theorem second_algebra {T k z : ℝ}
    (hT : T≠0) (hk : k≠0) (hz : z≠0) (hX : T^2-1≠0) :
    ((1/(Real.pi*T*z)*(1/T+T/(T^2-1)))*
        (Real.pi^2*T^2*(1-k^2)/k^2)-
      (1/(Real.pi*T*z))*(Real.pi^2*T*(T+2*k-k^3)/k^3))/2=
      -(Real.pi/2)*(T*(T^2-1)-k+k^3*T^2)/(k^3*(T^2-1)*z) := by
  field_simp [hT,hk,hz,hX,Real.pi_ne_zero]
  ring

/-- The unscaled D profile is twice the actual endpoint supplement. -/
theorem supplement_second_eq {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    basicSecond .D U a/2=
      -(Real.pi/2)*
        (radialT U a*((radialT U a)^2-1)-radialK U a+
          (radialK U a)^3*(radialT U a)^2)/
        ((radialK U a)^3*((radialT U a)^2-1)*
          Real.sqrt ((radialT U a)^2-1)) := by
  let T:=radialT U a
  let k:=radialK U a
  let z:=Real.sqrt (T^2-1)
  have hT : 3<T:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  obtain ⟨hk0,hk1,_⟩:=DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha
  have hT0 : T≠0:=by linarith
  have hX : 0<T^2-1:=by nlinarith
  have hz : 0<z:=Real.sqrt_pos.mpr hX
  have hk2 : 1-k^2≠0:=by
    have hprod:=mul_pos (sub_pos.mpr hk1) (show 0<1+k by linarith)
    nlinarith
  have hq : radialRoot U a=U*k := by
    dsimp only [k,radialK]
    field_simp [U_pos.ne']
  have hs : Real.sin (Real.pi*a)^2=U^2*(1-k^2) := by
    have h:=(DiskCovering.N23.Lower.Geometry.EarCurvature.root_bounds ⟨ha.1.le,ha.2.le⟩).2.2
    rw [hq] at h
    nlinarith only [h]
  have hfirst : (radialFirst U a)^2=Real.pi^2*T^2*(1-k^2)/k^2 := by
    change (Real.pi*Real.sin (Real.pi*a)*T/radialRoot U a)^2=_
    rw [div_pow,mul_pow,mul_pow,hq,hs]
    field_simp [U_pos.ne',hk0.ne']
  have hsecond : radialSecond U a=Real.pi^2*T*(T+2*k-k^3)/k^3 := by
    rw [DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha,hfirst]
    change radialRatio T k*(Real.pi^2*T^2*(1-k^2)/k^2)=_
    unfold radialRatio
    field_simp [hT0,hk0.ne',hk2]
  simp only [basicSecond, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_zero, Nat.cast_one]
  change (profileSecond 0 1 T*(radialFirst U a)^2+
    profileFirst 0 1 T*radialSecond U a)/2=_
  rw [profileSecond,profileRatio_alternative (by norm_num : (0 : ℝ)<1)
    (by linarith : (1 : ℝ)<T-0)]
  simp only [profileFirst,profileRoot,sub_zero,one_pow]
  rw [hfirst,hsecond]
  convert second_algebra hT0 hk0.ne' hz.ne' hX.ne' using 1; ring

private theorem curvature_fraction_ge_one {T k : ℝ}
    (hT : 3<T) (hk0 : 0<k) (hk1 : k≤1) :
    1≤(T*(T^2-1)-k+k^3*T^2)/(k^3*(T^2-1)*Real.sqrt (T^2-1)) := by
  let z:=Real.sqrt (T^2-1)
  have hX : 0<T^2-1:=by nlinarith
  have hz0 : 0<z:=Real.sqrt_pos.mpr hX
  have hz2 : z^2=T^2-1:=Real.sq_sqrt hX.le
  have hz1 : 1≤z:=by nlinarith
  have hzT : z≤T:=by nlinarith
  have hk3 : 0≤k^3:=pow_nonneg hk0.le 3
  have hk3le : k^3≤1 := by
    have h:=mul_nonneg (sub_nonneg.mpr hk1)
      (show 0≤k^2+k+1 by positivity)
    nlinarith only [h]
  have hz3 : 1≤z^3 := by
    have h:=mul_nonneg (sub_nonneg.mpr hz1)
      (show 0≤z^2+z+1 by positivity)
    nlinarith only [h]
  have h₁:=mul_nonneg (sub_nonneg.mpr hzT) (sq_nonneg z)
  have h₂:=mul_nonneg (sub_nonneg.mpr hk3le) (sub_nonneg.mpr hz3)
  have h₃:=mul_nonneg hk3 (show 0≤T^2-1 by nlinarith)
  have hid : T*z^2-k+k^3*T^2-k^3*z^3=
      (T-z)*z^2+(1-k^3)*(z^3-1)+k^3*(T^2-1)+(1-k) := by ring
  have hn : k^3*z^3≤T*z^2-k+k^3*T^2 := by
    apply sub_nonneg.mp
    rw [hid]
    exact add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) (sub_nonneg.mpr hk1)
  apply (le_div_iff₀ (show 0<k^3*(T^2-1)*Real.sqrt (T^2-1) by positivity)).2
  have hd : k^3*(T^2-1)*Real.sqrt (T^2-1)=k^3*z^3 := by
    change k^3*(T^2-1)*z=k^3*z^3
    rw [←hz2]
    ring
  have hv : T*(T^2-1)-k+k^3*T^2=T*z^2-k+k^3*T^2 := by rw [hz2]
  rw [hd,hv,one_mul]
  exact hn

theorem supplement_second_le {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    basicSecond .D U a/2≤-(3/2 : ℝ) := by
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩
  have hk:=(DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).1
  have hf:=curvature_fraction_ge_one hb.2.2.1 hk hb.2.2.2.2.1
  have hm:=mul_le_mul_of_nonpos_left hf
    (show -(Real.pi/2)≤0 by linarith [Real.pi_pos])
  rw [supplement_second_eq ha]
  have he : -(Real.pi/2)*
      ((radialT U a*((radialT U a)^2-1)-radialK U a+
        (radialK U a)^3*(radialT U a)^2)/
        ((radialK U a)^3*((radialT U a)^2-1)*Real.sqrt ((radialT U a)^2-1)))=
      -(Real.pi/2)*
        (radialT U a*((radialT U a)^2-1)-radialK U a+
          (radialK U a)^3*(radialT U a)^2)/
        ((radialK U a)^3*((radialT U a)^2-1)*Real.sqrt ((radialT U a)^2-1)) := by ring
  rw [he] at hm
  linarith only [hm,Real.pi_gt_three]

/-- Analytic strong-concavity lemma. The closed right endpoint needs
only continuity; the point jet and all derivatives stay in Ico. -/
theorem peak_of_second_le (f f' f'' : ℝ→ℝ)
    (hcont : ContinuousOn f (physicalDomain U))
    (hderiv : ∀ a∈Set.Ico 0 (maxArc U),HasDerivAt f (f' a) a)
    (hsecond : ∀ a∈Set.Ico 0 (maxArc U),HasDerivAt f' (f'' a) a)
    (hcurv : ∀ a∈Set.Ioo 0 (maxArc U),f'' a≤-(3/2 : ℝ))
    {a₀ a : ℝ} (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    f a≤f a₀+(f' a₀)^2/3 := by
  let g : ℝ→ℝ:=fun x=>f x+(3/4)*x^2
  let g' : ℝ→ℝ:=fun x=>f' x+(3/2)*x
  let g'' : ℝ→ℝ:=fun x=>f'' x+3/2
  have hgcont : ContinuousOn g (physicalDomain U) :=
    hcont.add ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
  have hgderiv (x : ℝ) (hx : x∈Set.Ico 0 (maxArc U)) : HasDerivAt g (g' x) x := by
    convert (hderiv x hx).add (((hasDerivAt_id x).pow 2).const_mul (3/4 : ℝ)) using 1 <;>
      first | rfl | (dsimp only [g,g'];simp only [id_eq];ring)
  have hgsecond (x : ℝ) (hx : x∈Set.Ico 0 (maxArc U)) : HasDerivAt g' (g'' x) x := by
    convert (hsecond x hx).add ((hasDerivAt_id x).const_mul (3/2 : ℝ)) using 1 <;>
      first | rfl | (dsimp only [g',g'']; ring)
  have hgconcave : ConcaveOn ℝ (physicalDomain U) g := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hgcont
      (fun x hx=>(hgderiv x (by
        have hi : x∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using hx
        exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
      (fun x hx=>(hgsecond x (by
        have hi : x∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using hx
        exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
    intro x hx
    have hi : x∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using hx
    have hh:=hcurv x hi
    change f'' x+3/2≤0
    linarith only [hh]
  have ht : g a≤g a₀+g' a₀*(a-a₀) := by
    have ha₀' : a₀∈physicalDomain U:=⟨ha₀.1,ha₀.2.le⟩
    by_cases hr : a₀<a
    · have hs:=hgconcave.slope_le_of_hasDerivAt ha₀' ha hr (hgderiv a₀ ha₀)
      rw [slope_def_field] at hs
      have hm:=(div_le_iff₀ (sub_pos.mpr hr)).mp hs
      linarith
    · by_cases hl : a<a₀
      · have hs:=hgconcave.le_slope_of_hasDerivAt ha ha₀' hl (hgderiv a₀ ha₀)
        rw [slope_def_field] at hs
        have hm:=(le_div_iff₀ (sub_pos.mpr hl)).mp hs
        nlinarith
      · have he : a=a₀:=le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
        simp [he]
  dsimp only [g,g'] at ht
  nlinarith only [ht,sq_nonneg (3*(a-a₀)-2*f' a₀)]

theorem normal_le_peak {eta a₀ a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10))
    (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value eta a≤DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value eta a₀+
      (DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.first eta a₀)^2/3 := by
  apply peak_of_second_le (DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value eta)
    (DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.first eta) (DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.second eta)
    (DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.continuousOn_value heta.1)
    (fun _ hx=>DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.hasDerivAt_value heta hx)
    (fun _ hx=>DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.hasDerivAt_first heta hx) _ ha₀ ha
  intro x hx
  have hE:=DiskCovering.N23.Lower.Geometry.EarCurvature.envelopeSecond_neg .E hx heta
  have hD:=supplement_second_le hx
  unfold DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.second
  linarith only [hE,hD]

def repeatedValue (eta a : ℝ) : ℝ:=
  DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value eta a+a/2+basicCapacity .D U a/2
def repeatedFirst (eta a : ℝ) : ℝ:=
  DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first eta a+1/2+basicFirst .D U a/2
def repeatedSecond (eta a : ℝ) : ℝ:=
  DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.second eta a+basicSecond .D U a/2

theorem repeatedValue_eq (eta a : ℝ) :
    repeatedValue eta a=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value eta a+a/2+
      Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi) := by
  rw [repeatedValue,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.supplement_eq]

private theorem D_admissible : Energy.SupportCapacity.ThirdRadius.Admissible .D:=by simp [Energy.SupportCapacity.ThirdRadius.Admissible]

theorem repeated_hasDerivAt {eta a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10)) (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt (repeatedValue eta) (repeatedFirst eta a) a := by
  have hE:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.hasDerivAt_value ha heta
  have hD:=Energy.SupportCapacity.ThirdRadius.hasDerivAt_capacity D_admissible U_pos U_lt_third ha
  exact (hE.add ((hasDerivAt_id a).div_const 2)).add (hD.div_const 2)

theorem repeated_first_hasDerivAt {eta a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10)) (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt (repeatedFirst eta) (repeatedSecond eta a) a := by
  have hE:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.hasDerivAt_first ha heta
  have hD:=Energy.SupportCapacity.ThirdRadius.hasDerivAt_first D_admissible U_pos U_lt_third ha
  convert (hE.add (hasDerivAt_const a (1/2 : ℝ))).add (hD.div_const 2) using 1 <;>
    first | rfl | (dsimp only [repeatedFirst,repeatedSecond];ring)

theorem repeated_le_peak {eta a₀ a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10))
    (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    repeatedValue eta a≤repeatedValue eta a₀+(repeatedFirst eta a₀)^2/3 := by
  have hcont : ContinuousOn (repeatedValue eta) (physicalDomain U):=
    ((DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.continuousOn_value heta.1).add
      (continuous_id.continuousOn.div_const 2)).add
      ((Energy.SupportCapacity.ThirdRadius.continuousOn_capacity D_admissible U_pos U_lt_third).div_const 2)
  apply peak_of_second_le (repeatedValue eta) (repeatedFirst eta) (repeatedSecond eta)
    hcont (fun _ hx=>repeated_hasDerivAt heta hx)
    (fun _ hx=>repeated_first_hasDerivAt heta hx) _ ha₀ ha
  intro x hx
  have hE:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.second_neg hx heta
  have hD:=supplement_second_le hx
  unfold repeatedSecond
  linarith only [hE,hD]

theorem repeated_maximum {eta a u : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10))
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*eta*u+a/2+
      Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi)≤repeatedValue eta a := by
  have h:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.maximum ha heta hu
  rw [repeatedValue_eq]
  exact add_le_add_left (add_le_add_left h (a/2)) _

end
end DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope
