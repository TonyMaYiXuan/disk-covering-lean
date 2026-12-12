module

public import DiskCovering.N23.Lower.Geometry.LongPatchRepeatedOwnerPrice
public import DiskCovering.N23.Lower.Geometry.R1ClusterZeroEnvelope

@[expose] public section

/-! An original repeated-owner pair can be compared with one ordinary
zero-price normal envelope at the SAME original owner arc. The cost
of merging the pair is at most 1/15 throughout the full physical arc
domain. The radial parameter is strictly greater than 3, including
the square-root endpoint, by the existing N23 radial theorem.

The only extra trigonometric estimate is a cubic sine inequality at
7*pi/30, proved from elementary rational bounds on pi. There is no
new numerical record, proposed phase, or finite angular subdivision.
-/
namespace DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison
open Root (U)

open Energy.SupportCapacity
noncomputable section

def difference (T : ℝ) : ℝ := profile 0 2 T-profile 1 1 T
def differenceFirst (T : ℝ) : ℝ := profileFirst 0 2 T-profileFirst 1 1 T

theorem difference_hasDerivAt {T : ℝ} (hT : 3≤T) :
    HasDerivAt difference (differenceFirst T) T := by
  exact (Energy.SupportCapacity.hasDerivAt_profile (j:=0) (c:=2)
    (by norm_num) (by linarith)).sub
      (Energy.SupportCapacity.hasDerivAt_profile (j:=1) (c:=1)
        (by norm_num) (by linarith))

/-- Squaring the positive denominators reduces the derivative sign
to T*(T-2)*(3*T^2-10*T+4). The last factor is
3*(T-3)^2+8*(T-3)+1, nonnegative for T>=3.
-/
theorem differenceFirst_nonpos {T : ℝ} (hT : 3≤T) : differenceFirst T≤0 := by
  have hT0 : 0<T := by linarith only [hT]
  have hT1 : 0<T-1 := by linarith only [hT]
  have hzero : 0<profileRoot 0 2 T :=
    profileRoot_pos (by norm_num) (by linarith)
  have hone : 0<profileRoot 1 1 T :=
    profileRoot_pos (by norm_num) (by linarith)
  have hradzero : 0<(T-0)^2-(2 : ℝ)^2 :=
    profile_radicand_pos (by norm_num) (by linarith)
  have hradone : 0<(T-1)^2-(1 : ℝ)^2 :=
    profile_radicand_pos (by norm_num) (by linarith)
  have hzero2 : (profileRoot 0 2 T)^2=T^2-4 := by
    simpa only [profileRoot,sub_zero,show (2 : ℝ)^2=4 by norm_num] using
      Real.sq_sqrt hradzero.le
  have hone2 : (profileRoot 1 1 T)^2=(T-1)^2-1 := by
    simpa only [profileRoot,one_pow] using
      Real.sq_sqrt hradone.le
  have hpoly : 0≤3*T^2-10*T+4 := by
    nlinarith only [sq_nonneg (T-3),hT]
  have hprod : 0≤T*(T-2)*(3*T^2-10*T+4) :=
    mul_nonneg (mul_nonneg hT0.le (by linarith only [hT])) hpoly
  have hid : (2*(T-1)*profileRoot 1 1 T)^2-(T*profileRoot 0 2 T)^2=
      T*(T-2)*(3*T^2-10*T+4) := by
    calc
      _=4*(T-1)^2*(profileRoot 1 1 T)^2-
          T^2*(profileRoot 0 2 T)^2 := by ring
      _=_ := by rw [hone2,hzero2];ring
  have hsquare : (T*profileRoot 0 2 T)^2≤(2*(T-1)*profileRoot 1 1 T)^2 := by
    linarith only [hid,hprod]
  have hden : T*profileRoot 0 2 T≤2*(T-1)*profileRoot 1 1 T :=
    (sq_le_sq₀ (mul_nonneg hT0.le hzero.le)
      (mul_nonneg (mul_nonneg (by norm_num) hT1.le) hone.le)).mp hsquare
  have hdenzero : 0<Real.pi*T*profileRoot 0 2 T := by positivity
  have hdenone : 0<Real.pi*(T-1)*profileRoot 1 1 T := by positivity
  have hcross : Real.pi*T*profileRoot 0 2 T≤
      2*(Real.pi*(T-1)*profileRoot 1 1 T) := by
    have hh := mul_le_mul_of_nonneg_left hden Real.pi_pos.le
    nlinarith only [hh]
  have hquot : (1 : ℝ)/(Real.pi*(T-1)*profileRoot 1 1 T)≤
      2/(Real.pi*T*profileRoot 0 2 T) := by
    apply (div_le_div_iff₀ hdenone hdenzero).mpr
    simpa only [one_mul] using hcross
  unfold differenceFirst profileFirst
  simp only [sub_zero,neg_div]
  linarith only [hquot]

theorem difference_le_at_three {T : ℝ} (hT : 3≤T) : difference T≤difference 3 := by
  have hc : ContinuousOn difference (Set.Icc (3 : ℝ) T) := by
    intro x hx
    exact (difference_hasDerivAt hx.1).continuousAt.continuousWithinAt
  have hm : AntitoneOn difference (Set.Icc (3 : ℝ) T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (f':=differenceFirst)
    · intro x hx
      exact (difference_hasDerivAt (interior_subset hx).1).hasDerivWithinAt
    · intro x hx
      exact differenceFirst_nonpos (interior_subset hx).1
  exact hm ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT

/-- A completely rational lower bound: use pi>=157/50 in the
linear term and pi<=22/7 in the subtracted cubic. Its margin above
2/3 is exactly 11/40500.
-/
theorem sine_seven_thirtieths_lower :
    (27011/40500 : ℝ)≤Real.sin (7*Real.pi/30) := by
  let t : ℝ := 7*Real.pi/30
  have ht0 : 0≤t := by dsimp [t];positivity
  have hpiLo : (157/50 : ℝ)≤Real.pi := by linarith [Real.pi_gt_d20]
  have hpiHi : Real.pi≤(22/7 : ℝ) := by linarith [Real.pi_lt_d20]
  have htLo : (1099/1500 : ℝ)≤t := by dsimp [t];linarith only [hpiLo]
  have htHi : t≤(11/15 : ℝ) := by dsimp [t];linarith only [hpiHi]
  have hmul := mul_nonneg (sub_nonneg.mpr htHi)
    (show 0≤(11/15 : ℝ)+t by linarith only [ht0])
  have hsquare : t^2≤(11/15 : ℝ)^2 := by nlinarith only [hmul]
  have hcube := mul_le_mul hsquare htHi ht0
    (by norm_num : (0 : ℝ)≤(11/15 : ℝ)^2)
  have hsin := Real.sin_ge_sub_cube ht0
  change (27011/40500 : ℝ)≤Real.sin t
  nlinarith only [htLo,hcube,hsin]

theorem arcsin_two_thirds_le_seven_thirtieths :
    Real.arcsin (2/3 : ℝ)/Real.pi≤7/30 := by
  have hs : (2/3 : ℝ)≤Real.sin (7*Real.pi/30) :=
    (by norm_num : (2/3 : ℝ)≤27011/40500).trans sine_seven_thirtieths_lower
  have hh := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin
    (by linarith [Real.pi_pos] : -(Real.pi/2)≤7*Real.pi/30)
    (by linarith [Real.pi_pos] : 7*Real.pi/30≤Real.pi/2)] at hh
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [hh])

theorem difference_at_three_le : difference 3≤1/15 := by
  have hhalf : Real.arcsin (1/2 : ℝ)=Real.pi/6 := by
    rw [←Real.sin_pi_div_six,Real.arcsin_sin
      (by linarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi/6)
      (by linarith [Real.pi_pos] : Real.pi/6≤Real.pi/2)]
  have he : difference 3=Real.arcsin (2/3 : ℝ)/Real.pi-1/6 := by
    unfold difference profile
    norm_num only
    rw [hhalf]
    field_simp [Real.pi_ne_zero]
  rw [he]
  linarith only [arcsin_two_thirds_le_seven_thirtieths]

theorem difference_le_one_fifteenth {T : ℝ} (hT : 3≤T) : difference T≤1/15 :=
  (difference_le_at_three hT).trans difference_at_three_le

theorem zero_repeated_eq_profile {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 a=profile 0 2 (radialT U a) := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hT0 : 0<radialT U a := by linarith only [hT]
  have hid : 1/(radialT U a/2)=2/radialT U a := by
    field_simp [hT0.ne']
  unfold DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value DiskCovering.N23.Lower.Geometry.NNEnvelope.H
  simp only [mul_zero]
  rw [DiskCovering.N23.Lower.Geometry.LongPatchRepeatedOwnerPrice.zero_envelope_eq (by linarith : 1<radialT U a/2),hid]
  simp only [profile,sub_zero]

/-- Both maxima refer to the same original physical owner arc.
The closed physical domain has radialT>3, including its endpoint.
-/
theorem zero_repeated_le_normal {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 a≤pricedEnvelope .E U 0 a+1/15 := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hnormal : pricedEnvelope .E U 0 a=profile 1 1 (radialT U a) :=
    DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.zero_envelopeProfile_eq hT
  have h := difference_le_one_fifteenth hT.le
  rw [difference,←zero_repeated_eq_profile ha,←hnormal] at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison
