module

public import DiskCovering.N25.Lower.Energy.RadialLensAlgebra
public import DiskCovering.Energy.Analytic.SegmentConvexity



@[expose] public section

/-!
Global supporting planes for the actual radial obstruction, over its full
physical arc/angle domain.  The square-root boundary is included by
continuity.  Only the anchor is required to be differentiable.

The proof restricts to an actual line segment, differentiates the same
radial coordinate twice, and applies the algebraic Schur certificate.  Its
domain convexity comes from the already proved F-capacity concavity.
-/

namespace DiskCovering.N25.Lower.Energy.RadialLens

open DiskCovering.Energy.SupportCapacity Set
noncomputable section

def firstRaw (R p γ q : ℝ) : ℝ :=
  p*Real.cos γ-R*Real.sin γ*q+
    (R*p*(Real.sin γ)^2+R^2*Real.sin γ*Real.cos γ*q)/root R γ

def secondRaw (R p z γ q : ℝ) : ℝ :=
  z*Real.cos γ-2*p*Real.sin γ*q-R*Real.cos γ*q^2+
    ((p^2+R*z)*(Real.sin γ)^2+4*R*p*Real.sin γ*Real.cos γ*q+
      R^2*((Real.cos γ)^2-(Real.sin γ)^2)*q^2)/root R γ+
    (R*p*(Real.sin γ)^2+R^2*Real.sin γ*Real.cos γ*q)^2/(root R γ)^3

theorem firstRaw_eq (R p γ q : ℝ) :
    firstRaw R p γ q=radial R γ*p+angular R γ*q := by
  unfold firstRaw radial angular
  ring

theorem hasDerivAt_root {R γ : ℝ→ℝ} {p q t : ℝ}
    (hR : HasDerivAt R p t) (hγ : HasDerivAt γ q t)
    (hpos : 0<1-(R t)^2*(Real.sin (γ t))^2) :
    HasDerivAt (fun s=>root (R s) (γ s))
      (-(R t*p*(Real.sin (γ t))^2+
        (R t)^2*Real.sin (γ t)*Real.cos (γ t)*q)/root (R t) (γ t)) t := by
  have hd:=((hasDerivAt_const t (1:ℝ)).sub ((hR.pow 2).mul (hγ.sin.pow 2))).sqrt hpos.ne'
  convert hd using 1
  · rfl
  · unfold root
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    ring

theorem hasDerivAt_value {R γ : ℝ→ℝ} {p q t : ℝ}
    (hR : HasDerivAt R p t) (hγ : HasDerivAt γ q t)
    (hpos : 0<1-(R t)^2*(Real.sin (γ t))^2) :
    HasDerivAt (fun s=>value (R s) (γ s))
      (firstRaw (R t) p (γ t) q) t := by
  have hd:=(hR.mul hγ.cos).sub (hasDerivAt_root hR hγ hpos)
  convert hd using 1 <;> first | rfl | (unfold firstRaw; ring)

theorem hasDerivAt_firstRaw {R R' γ : ℝ→ℝ} {p z q t : ℝ}
    (hR : HasDerivAt R p t) (hp : R' t=p)
    (hR' : HasDerivAt R' z t) (hγ : HasDerivAt γ q t)
    (hpos : 0<1-(R t)^2*(Real.sin (γ t))^2) :
    HasDerivAt (fun s=>firstRaw (R s) (R' s) (γ s) q)
      (secondRaw (R t) p z (γ t) q) t := by
  have hv:=hasDerivAt_root hR hγ hpos
  have hN0 := ((hR.mul hR').mul (hγ.sin.pow 2)).add
    ((((hR.pow 2).mul hγ.sin).mul hγ.cos).const_mul q)
  have hN : HasDerivAt
      (fun s=>R s*R' s*(Real.sin (γ s))^2+
        (R s)^2*Real.sin (γ s)*Real.cos (γ s)*q)
      ((p^2+R t*z)*(Real.sin (γ t))^2+
        4*R t*p*Real.sin (γ t)*Real.cos (γ t)*q+
        (R t)^2*((Real.cos (γ t))^2-(Real.sin (γ t))^2)*q^2) t := by
    refine (hN0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    · simp only [Pi.mul_apply, Pi.pow_apply, hp]
      ring
  have hvne : root (R t) (γ t)≠0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd:=((hR'.mul hγ.cos).sub ((hR.mul hγ.sin).const_mul q)).add
    (hN.div hv hvne)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · unfold firstRaw
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
    ring
  · rw [hp]
    unfold secondRaw
    field_simp [hvne]
    ring

theorem secondRaw_eq {R γ p z q : ℝ} (h : Interior R γ) :
    secondRaw R p z γ q=radialRadial R γ*p^2+
      2*radialAngular R γ*p*q+angularAngular R γ*q^2+radial R γ*z := by
  have hv:=root_sq ⟨h.1,h.2.le⟩
  unfold secondRaw radialRadial radialAngular angularAngular radial
  field_simp [(root_pos h).ne']
  linear_combination p^2*(Real.sin γ)^2*hv

theorem radialSecond_lower {u a : ℝ} (hu : 0<u) (hbound : 17*u^2≤1)
    (ha : a∈Ico 0 (maxArc u)) :
    comparisonB (radialT u a-1)*(radialFirst u a)^2≤radialSecond u a := by
  by_cases hz : a=0
  · subst a
    have hT:=(radial_bounds hu hbound ⟨le_rfl,maxArc_nonneg hu⟩).1
    have hq: 0<radialRoot u 0 := Real.sqrt_pos.mpr
      (DiskCovering.Energy.SupportCapacity.radicand_pos hu hbound le_rfl ha.2)
    have hf : radialFirst u 0=0 := by simp [radialFirst]
    rw [hf]
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero]
    unfold radialSecond
    simp only [mul_zero,Real.sin_zero,Real.cos_zero,zero_pow,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,add_zero,one_mul]
    positivity
  · have ha' : a∈Ioo 0 (maxArc u) := ⟨lt_of_le_of_ne ha.1 (Ne.symm hz),ha.2⟩
    have hk:=radial_interior hu hbound ha'
    have hT:=radial_bounds hu hbound ⟨ha.1,ha.2.le⟩
    have hc:=basic_ratio_lt_radial .F hk.1 hk.2.1 hT.2.2.2.1
    have hb : profileRatio 1 1 (radialT u a)=comparisonB (radialT u a-1) := by
      rw [comparisonB_decompose (by linarith [hT.2.2.2.2])]
      unfold profileRatio
      congr 2
    simp only [DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span,Nat.cast_one] at hc
    rw [hb] at hc
    rw [radialSecond_eq_ratio hu hbound ha']
    exact mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)

def obstruction (u a g : ℝ) : ℝ := value (radialT u a-1) (2*Real.pi*g)
def arcSlope (u a g : ℝ) : ℝ :=
  radial (radialT u a-1) (2*Real.pi*g)*radialFirst u a
def turnSlope (u a g : ℝ) : ℝ := 2*Real.pi*angular (radialT u a-1) (2*Real.pi*g)

def Physical (u a g : ℝ) : Prop :=
  a∈physicalDomain u ∧ |2*Real.pi*g|≤Real.arcsin (1/(radialT u a-1))
def Anchor (u a g : ℝ) : Prop :=
  a∈Ico 0 (maxArc u) ∧ |2*Real.pi*g|<Real.arcsin (1/(radialT u a-1))

theorem physical_domain {u a g : ℝ} (hu : 0<u) (hbound : 17*u^2≤1)
    (h : Physical u a g) : Domain (radialT u a-1) (2*Real.pi*g) := by
  have ht:=(radial_bounds hu hbound h.1).2.2.2.2
  exact ⟨by linarith,h.2⟩

theorem anchor_interior {u a g : ℝ} (hu : 0<u) (hbound : 17*u^2≤1)
    (h : Anchor u a g) : Interior (radialT u a-1) (2*Real.pi*g) := by
  have ht:=(radial_bounds hu hbound ⟨h.1.1,h.1.2.le⟩).2.2.2.2
  exact ⟨by linarith,h.2⟩

def mix (a b t : ℝ) : ℝ := (1-t)*a+t*b

theorem mix_deriv (a b t : ℝ) : HasDerivAt (mix a b) (b-a) t := by
  convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const a).add
    ((hasDerivAt_id t).mul_const b) using 1 <;> first | rfl | ring

private theorem F_angle (u a : ℝ) :
    Real.pi*F u a=Real.arcsin (1/(radialT u a-1)) := by
  unfold F basicCapacity profile DiskCovering.Energy.SupportCapacity.BasicKind.shift DiskCovering.Energy.SupportCapacity.BasicKind.span
  norm_num only [Nat.cast_one]
  field_simp [Real.pi_ne_zero]

theorem segment_physical {u a₀ g₀ a g t : ℝ}
    (hu : 0<u) (hbound : 17*u^2≤1)
    (h₀ : Physical u a₀ g₀) (h₁ : Physical u a g) (ht : t∈Icc 0 1) :
    Physical u (mix a₀ a t) (mix g₀ g t) := by
  have hw : 0≤1-t := by linarith [ht.2]
  have hsum : 1-t+t=1 := by ring
  have ha:=(convex_Icc (0:ℝ) (maxArc u)) h₀.1 h₁.1 hw ht.1 hsum
  change mix a₀ a t∈physicalDomain u at ha
  have hconc:=(basicCapacity_concaveOn_of_sq .F hu hbound).2
    h₀.1 h₁.1 hw ht.1 hsum
  change (1-t)*F u a₀+t*F u a≤F u (mix a₀ a t) at hconc
  have habs : |2*Real.pi*mix g₀ g t|≤
      (1-t)*|2*Real.pi*g₀|+t*|2*Real.pi*g| := by
    have hh:=abs_add_le ((1-t)*(2*Real.pi*g₀)) (t*(2*Real.pi*g))
    rw [abs_mul (1-t),abs_mul t,abs_of_nonneg hw,abs_of_nonneg ht.1] at hh
    rwa [show 2*Real.pi*mix g₀ g t=(1-t)*(2*Real.pi*g₀)+t*(2*Real.pi*g) by unfold mix; ring]
  have h0:=mul_le_mul_of_nonneg_left h₀.2 hw
  have h1:=mul_le_mul_of_nonneg_left h₁.2 ht.1
  have h2:=mul_le_mul_of_nonneg_left hconc Real.pi_pos.le
  rw [mul_add,mul_left_comm Real.pi (1-t),mul_left_comm Real.pi t,
    F_angle,F_angle,F_angle] at h2
  exact ⟨ha,by linarith⟩

theorem segment_anchor {u a₀ g₀ a g t : ℝ}
    (hu : 0<u) (hbound : 17*u^2≤1)
    (h₀ : Anchor u a₀ g₀) (h₁ : Physical u a g) (ht : t∈Ico 0 1) :
    Anchor u (mix a₀ a t) (mix g₀ g t) := by
  have h₀' : Physical u a₀ g₀ := ⟨⟨h₀.1.1,h₀.1.2.le⟩,h₀.2.le⟩
  have hm:=segment_physical hu hbound h₀' h₁ ⟨ht.1,ht.2.le⟩
  have hw : 0<1-t := by linarith [ht.2]
  have haa : mix a₀ a t<maxArc u := by
    have h0:=mul_lt_mul_of_pos_left h₀.1.2 hw
    have h1:=mul_le_mul_of_nonneg_left h₁.1.2 ht.1
    unfold mix
    nlinarith
  have hconc:=(basicCapacity_concaveOn_of_sq .F hu hbound).2
    h₀'.1 h₁.1 hw.le ht.1 (by ring : 1-t+t=1)
  change (1-t)*F u a₀+t*F u a≤F u (mix a₀ a t) at hconc
  have habs : |2*Real.pi*mix g₀ g t|≤
      (1-t)*|2*Real.pi*g₀|+t*|2*Real.pi*g| := by
    have hh:=abs_add_le ((1-t)*(2*Real.pi*g₀)) (t*(2*Real.pi*g))
    rw [abs_mul (1-t),abs_mul t,abs_of_nonneg hw.le,abs_of_nonneg ht.1] at hh
    rwa [show 2*Real.pi*mix g₀ g t=(1-t)*(2*Real.pi*g₀)+t*(2*Real.pi*g) by unfold mix; ring]
  have h0:=mul_lt_mul_of_pos_left h₀.2 hw
  have h1:=mul_le_mul_of_nonneg_left h₁.2 ht.1
  have h2:=mul_le_mul_of_nonneg_left hconc Real.pi_pos.le
  rw [mul_add,mul_left_comm Real.pi (1-t),mul_left_comm Real.pi t,
    F_angle,F_angle,F_angle] at h2
  exact ⟨⟨hm.1.1,haa⟩,by linarith⟩

theorem obstruction_continuous (u : ℝ) :
    Continuous (fun p : ℝ×ℝ=>obstruction u p.1 p.2) := by
  unfold obstruction value root
  fun_prop [radialT,outerRadius,radialRoot]

/-- Full closed-domain tangent support.  The second endpoint may be on
the maximal physical arc or on the tangent ray of the witness disk. -/
theorem tangent_le {u a₀ g₀ a g : ℝ}
    (hu : 0<u) (hbound : 17*u^2≤1)
    (h₀ : Anchor u a₀ g₀) (h₁ : Physical u a g) :
    obstruction u a₀ g₀+arcSlope u a₀ g₀*(a-a₀)+
      turnSlope u a₀ g₀*(g-g₀)≤obstruction u a g := by
  let aa:=mix a₀ a
  let gg:=mix g₀ g
  let R : ℝ→ℝ := fun t=>radialT u (aa t)-1
  let Rp : ℝ→ℝ := fun t=>radialFirst u (aa t)*(a-a₀)
  let Rpp : ℝ→ℝ := fun t=>radialSecond u (aa t)*(a-a₀)^2
  let γ : ℝ→ℝ := fun t=>2*Real.pi*gg t
  let q : ℝ := 2*Real.pi*(g-g₀)
  let f : ℝ→ℝ := fun t=>value (R t) (γ t)
  let fp : ℝ→ℝ := fun t=>firstRaw (R t) (Rp t) (γ t) q
  let fpp : ℝ→ℝ := fun t=>secondRaw (R t) (Rp t) (Rpp t) (γ t) q
  have hγ (t:ℝ) : HasDerivAt γ q t :=
    (mix_deriv g₀ g t).const_mul (2*Real.pi)
  have hdomain (t:ℝ) (ht:t∈Ico 0 1) : Anchor u (aa t) (gg t) :=
    segment_anchor hu hbound h₀ h₁ ht
  have hdR (t:ℝ) (ht:t∈Ico 0 1) : HasDerivAt R (Rp t) t := by
    have ha:=(hdomain t ht).1
    exact ((hasDerivAt_radialT hu.ne' (DiskCovering.Energy.SupportCapacity.radicand_pos hu hbound ha.1 ha.2)).comp
      t (mix_deriv a₀ a t)).sub_const 1
  have hdRp (t:ℝ) (ht:t∈Ico 0 1) : HasDerivAt Rp (Rpp t) t := by
    have ha:=(hdomain t ht).1
    have hdRp0 := ((hasDerivAt_radialFirst hu.ne'
      (DiskCovering.Energy.SupportCapacity.radicand_pos hu hbound ha.1 ha.2)).comp
      t (mix_deriv a₀ a t)).const_mul (a-a₀)
    refine (hdRp0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      dsimp [Rp]; ring)).congr_deriv (by dsimp [Rpp]; ring)
  have hf (t:ℝ) (ht:t∈Ico 0 1) : HasDerivAt f (fp t) t :=
    hasDerivAt_value (hdR t ht) (hγ t)
      (radicand_pos (anchor_interior hu hbound (hdomain t ht)))
  have hfp (t:ℝ) (ht:t∈Ico 0 1) : HasDerivAt fp (fpp t) t :=
    hasDerivAt_firstRaw (hdR t ht) rfl (hdRp t ht) (hγ t)
      (radicand_pos (anchor_interior hu hbound (hdomain t ht)))
  have hpositive (t:ℝ) (ht:t∈Ico 0 1) : 0≤fpp t := by
    have hin:=anchor_interior hu hbound (hdomain t ht)
    have hc:=radialSecond_lower hu hbound (hdomain t ht).1
    have hm:=mul_le_mul_of_nonneg_right hc (sq_nonneg (a-a₀))
    have hz : comparisonB (R t)*(Rp t)^2≤Rpp t := by
      dsimp [R,Rp,Rpp]
      nlinarith
    dsimp [fpp]
    rw [secondRaw_eq hin]
    exact curvature_nonneg hin hz
  have hcont : ContinuousOn f (Icc (0:ℝ) 1) := by
    have hh : Continuous (fun t:ℝ=>(aa t,gg t)) := by
      dsimp [aa,gg,mix]
      fun_prop
    exact ((obstruction_continuous u).comp hh).continuousOn
  have hconv : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fp) (f'':=fpp)
      (convex_Icc 0 1) hcont
    · intro t ht
      have hti : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
      exact (hf t ⟨hti.1.le,hti.2⟩).hasDerivWithinAt
    · intro t ht
      have hti : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
      exact (hfp t ⟨hti.1.le,hti.2⟩).hasDerivWithinAt
    · intro t ht
      have hti : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
      exact hpositive t ⟨hti.1.le,hti.2⟩
  have hs:=hconv.le_slope_of_hasDerivAt
    (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (0:ℝ)<1 by norm_num) (hf 0 (by norm_num))
  simp only [slope,vsub_eq_sub,sub_zero,inv_one,one_smul] at hs
  have hid : fp 0=arcSlope u a₀ g₀*(a-a₀)+turnSlope u a₀ g₀*(g-g₀) := by
    dsimp [fp,R,Rp,γ,q,aa,gg]
    simp only [mix,sub_zero,one_mul,zero_mul,add_zero]
    rw [firstRaw_eq]
    unfold arcSlope turnSlope
    ring
  have hzero : f 0=obstruction u a₀ g₀ := by simp [f,R,γ,aa,gg,mix,obstruction]
  have hone : f 1=obstruction u a g := by simp [f,R,γ,aa,gg,mix,obstruction]
  rw [hid,hzero,hone] at hs
  linarith


end
end DiskCovering.N25.Lower.Energy.RadialLens
