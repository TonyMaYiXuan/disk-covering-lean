module

public import DiskCovering.N23.Lower.Geometry.FanBandCertificate
public import DiskCovering.N23.Lower.Geometry.FanBandBounds

@[expose] public section

/-! The finite band endpoint gates are transported to every actual radius
in that band. Continuous geometry imports no generated point payload. -/
namespace DiskCovering.N23.Lower.Geometry.FanBandCertificate
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate
noncomputable section

theorem ratio_gate {d : Certificate} (h : check d = true) :
    0 < (d.ratio : ℝ) ∧ (d.ratio : ℝ) ≤ d.lower ∧
      (((d.lower : ℝ) ≤ 2 ∧
        Real.sin ((d.ratio : ℝ)*Real.pi/6) ≤ Real.sqrt 3*(d.lower : ℝ)/4) ∨
        (2 : ℝ) ≤ d.lower) := by
  have hf := facts h
  refine ⟨by exact_mod_cast hf.2.2.1, by exact_mod_cast hf.2.2.2.1, ?_⟩
  rcases hf.2.2.2.2.2.2.1 with hsmall | hlarge
  · left
    refine ⟨by exact_mod_cast hsmall.1, ?_⟩
    rw [check,Bool.and_eq_true_iff] at h
    have hs := checkSinPi_sound (Bool.and_eq_true_iff.mp h.2).1
    have hS : (sqrtThreeLower : ℝ) ≤ Real.sqrt 3 := by
      apply (sq_le_sq₀ (by norm_num [sqrtThreeLower]) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num [sqrtThreeLower]
    have hlow : (0 : ℝ) ≤ d.lower := by
      have h := hf.1
      exact_mod_cast (show (0 : ℚ) ≤ d.lower by linarith)
    have hm := mul_le_mul_of_nonneg_right hS hlow
    have hg : (d.ratioSin.hi : ℝ) ≤ (sqrtThreeLower : ℝ)*(d.lower : ℝ)/4 := by
      exact_mod_cast hsmall.2
    have he : Real.pi*((d.ratio/6 : ℚ) : ℝ) = (d.ratio : ℝ)*Real.pi/6 := by
      push_cast
      ring
    rw [he] at hs
    linarith only [hs.2,hg,hm]
  · exact Or.inr (by exact_mod_cast hlarge)

theorem span_gate {d : Certificate} (h : check d = true) :
    ((U*(d.upper : ℝ))^2 ≤ 1-9*U^2 ∧
      2*(U*(d.upper : ℝ))*Real.cos (Real.pi*(d.span : ℝ)) <
        1+(U*(d.upper : ℝ))^2-9*U^2) ∨
      3*U < Real.sin (Real.pi*(d.span : ℝ)) := by
  have hf := facts h
  have hu : (0 : ℝ) ≤ d.upper := by
    have hlo := hf.1
    have hle := hf.2.1
    exact_mod_cast (show (0 : ℚ) ≤ d.upper by linarith)
  rw [check,Bool.and_eq_true_iff] at h
  rcases Bool.and_eq_true_iff.mp h.2 with ⟨_,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hs,h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hc,_⟩
  have hsin := checkSinPi_sound hs
  have hcos := checkCosPi_sound hc
  rcases hf.2.2.2.2.2.2.2 with hrad | hglobal
  · left
    have hu : (U*(d.upper : ℝ))^2 ≤ 1-9*U^2 := by
      have hcast := (Rat.cast_le (K:=ℝ)).mpr hrad.1
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
      exact hcast
    refine ⟨hu, ?_⟩
    have hupper : (0 : ℚ) ≤ d.upper :=
      (show (0 : ℚ) ≤ 1 by norm_num).trans (hf.1.trans hf.2.1)
    have hupperReal : (0 : ℝ) ≤ (d.upper : ℝ) := by exact_mod_cast hupper
    have hm := mul_le_mul_of_nonneg_left hcos.2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg U_pos.le hupperReal))
    have hg : 2*(U*(d.upper : ℝ))*(d.spanCos.hi : ℝ) <
        1+(U*(d.upper : ℝ))^2-9*U^2 := by
          have hcast := (Rat.cast_lt (K:=ℝ)).mpr hrad.2
          norm_num only [U, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
          exact hcast
    exact hm.trans_lt hg
  · right
    have hg : 3*U < (d.spanSin.lo : ℝ) := by
      have hcast := (Rat.cast_lt (K:=ℝ)).mpr hglobal
      norm_num only [U, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
      exact hcast
    exact hg.trans_le hsin.1

theorem internal_gate {d : Certificate} (h : check d = true) :
    2*(gapCap : ℝ) ≤ (d.inside : ℝ) ∨
      ((d.inside : ℝ)/2 ∈ physicalDomain U ∧ (gapCap : ℝ) ≤ d.inside ∧
        (d.upper : ℝ) < DiskCovering.N23.Lower.Geometry.FanBandBounds.internalBarrier d.inside) := by
  rw [check,Bool.and_eq_true_iff] at h
  have hi := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.2).2).2).2
  rw [internalCheck,Bool.or_eq_true_iff] at hi
  rcases hi with hshort | hlong
  · exact Or.inl (by exact_mod_cast of_decide_eq_true hshort)
  · right
    rw [Bool.and_eq_true_iff] at hlong
    rcases Bool.and_eq_true_iff.mp hlong.2 with ⟨hf,hs⟩
    have hf := of_decide_eq_true hf
    have ha := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hlong.1
    have hrad := (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound hlong.1).1
    have hsine := checkSinPi_sound hs
    have hp := mulBounds_contains hrad hsine
    have hr := Exact.Interval.sqrt hf.2.2.2.1
      (subBounds_contains (pointBounds_contains (1 : ℚ))
        (nonnegativePowBounds_contains hf.2.2.1 hp 2))
    have hanchor : (d.internalPoint.anchor : ℝ) = (d.inside : ℝ)/2 := by
      exact_mod_cast hf.1
    rw [hanchor] at ha hr
    have hroot : Real.sqrt (1-(radialT U ((d.inside : ℝ)/2)*
        Real.sin (Real.pi*((d.inside : ℝ)-(gapCap : ℝ))))^2) ≤
        (d.lensRoot.hi : ℝ) := by
      simpa only [Rat.cast_sub,Rat.cast_one,Rat.cast_pow] using hr.2
    have hgate : (d.upper : ℝ) < 1/U-1-2*(d.lensRoot.hi : ℝ) := by
      have hcast := (Rat.cast_lt (K:=ℝ)).mpr hf.2.2.2.2
      norm_num only [U, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
      exact hcast
    refine ⟨⟨ha.1,ha.2.le⟩, by exact_mod_cast hf.2.1, ?_⟩
    unfold DiskCovering.N23.Lower.Geometry.FanBandBounds.internalBarrier
    linarith only [hroot,hgate]

theorem bounds {d : Certificate} (h : check d = true) {S : Point} {δ σ : ℝ}
    (hquad : 1+(length S)^2-2*length S*Real.cos (Real.pi*δ) ≤ (3*U)^2)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1/2)) (hS : 0 < length S)
    (hupper : length S/U ≤ (d.upper : ℝ))
    (hσ : σ/2 ∈ physicalDomain U)
    (hlens : (gapCap : ℝ) ≤ σ → DiskCovering.N23.Lower.Geometry.FanBandBounds.internalBarrier σ ≤ length S/U) :
    δ ≤ (d.span : ℝ) ∧ σ ≤ (d.inside : ℝ) := by
  have hf := facts h
  have hspan0 : (0 : ℝ) ≤ d.span := by exact_mod_cast hf.2.2.2.2.1
  constructor
  · rcases span_gate h with hr | hg
    · exact (DiskCovering.N23.Lower.Geometry.FanBandBounds.span_lt_of_radius_gate hquad hδ hspan0 hS
        (by have ht := (div_le_iff₀ U_pos).mp hupper; nlinarith only [ht]) hr.1 hr.2).le
    · exact (DiskCovering.N23.Lower.Geometry.FanBandBounds.span_lt_of_sine_gate hquad hδ hspan0 hg).le
  · rcases internal_gate h with hs | hi
    · have hg := DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap
      linarith only [hσ.2,hg,hs]
    · exact (DiskCovering.N23.Lower.Geometry.FanBandBounds.internal_lt_of_gate hσ hi.1 hi.2.1 hlens
        (hupper.trans_lt hi.2.2)).le

end
end DiskCovering.N23.Lower.Geometry.FanBandCertificate
