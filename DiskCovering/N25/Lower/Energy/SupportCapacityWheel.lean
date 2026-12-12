module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityEnvelope
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! A price-free strict wheel criterion and exact certificates for its
equalizing price. The finite check concerns one genuine stationary point;
the full-domain resource theorem is supplied by SupportCapacityEnvelope. -/
namespace DiskCovering.N25.Lower.Energy.SupportCapacity
open DiskCovering.Energy.SupportCapacity (E Eden angularCapacity angularFirst chordCapacity chordCapacity_resource_bound criticalPrice maxArc nonneg_le_of_sq_le outerRadius physicalDomain radialM radialM_facts radialRoot radialT radial_bounds radius_lt_one)

open scoped BigOperators

noncomputable section

theorem physical_anchor_of_sin_lt {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) (hsin : Real.sin (Real.pi*a) < r) :
    a ∈ Set.Ico 0 (maxArc r) := by
  refine ⟨ha0,?_⟩
  by_contra hn
  have hle : Real.arcsin r ≤ Real.pi*a := by
    have hmax : maxArc r ≤ a := le_of_not_gt hn
    have hh := mul_le_mul_of_nonneg_left hmax Real.pi_pos.le
    simpa [maxArc,div_eq_mul_inv,Real.pi_ne_zero,mul_assoc,mul_comm,mul_left_comm] using hh
  have hsinle := Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin r)
    (show Real.pi*a ≤ Real.pi/2 by nlinarith [Real.pi_pos]) hle
  rw [Real.sin_arcsin (by linarith : -1 ≤ r) (radius_lt_one hr hbound).le] at hsinle
  linarith

/-- The original radius criterion with the half-angle square eliminated by
the double-angle identity. No approximate inverse trigonometry is used. -/
theorem E_wheel_strict {K T : ℝ} (hK : 4 ≤ K) (hT : 3 < T)
    (hcriterion : 2+2*Real.cos (Real.pi*(2/K)) < T) :
    K*angularCapacity .E T (2/K) < 1 := by
  have hK0 : 0 < K := by linarith
  let b : ℝ := Real.pi/K
  have hb0 : 0 < b := div_pos Real.pi_pos hK0
  have hbhalf : b < Real.pi/2 := by
    dsimp [b]
    apply (div_lt_iff₀ hK0).2
    nlinarith [Real.pi_pos]
  have hbs : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0
    (by linarith [Real.pi_pos])
  have hbc : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],hbhalf⟩
  have harg : Real.pi*(2/K)=b+b := by dsimp [b]; ring
  have hs : Real.sin (Real.pi*(2/K))=2*Real.sin b*Real.cos b := by
    rw [harg,Real.sin_add]
    ring
  have hc : Real.cos (Real.pi*(2/K))=2*(Real.cos b)^2-1 := by
    rw [harg,Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq b]
  have hgap : 0 < T-4*(Real.cos b)^2 := by rw [hc] at hcriterion; linarith
  have hden : 0 < T-1-Real.cos (Real.pi*(2/K)) := by
    linarith [Real.cos_le_one (Real.pi*(2/K))]
  have hratio : Real.sin (Real.pi*(2/K))/(T-1-Real.cos (Real.pi*(2/K))) <
      Real.tan b := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_lt_div_iff₀ hden hbc).2
    rw [hs,hc]
    nlinarith [mul_pos hbs hgap]
  have hangle := Real.arctan_strictMono hratio
  rw [Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < b) hbhalf] at hangle
  have hmul := mul_lt_mul_of_pos_left hangle hK0
  have hKb : K*b=Real.pi := by dsimp [b]; field_simp [hK0.ne']
  rw [hKb] at hmul
  change K*(Real.arctan (Real.sin (Real.pi*(2/K))/
    (T-1-Real.cos (Real.pi*(2/K))))/Real.pi) < 1
  rw [← mul_div_assoc]
  exact (div_lt_one Real.pi_pos).2 hmul

end

namespace WheelCertificate

open Exact.Interval

structure Certificate where
  size : ℕ
  anchor : ℚ
  maxRadial : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  root : Bounds
  cosChord : Bounds
  deriving DecidableEq,Repr

def chord (d : Certificate) : ℚ := 2/(d.size : ℚ)

def radicand (r : ℚ) (d : Certificate) : Bounds :=
  subBounds (pointBounds (r^2)) (nonnegativePowBounds d.sinAnchor 2)

def radial (r : ℚ) (d : Certificate) : Bounds :=
  scaleBounds (subBounds d.cosAnchor d.root) r⁻¹

def shifted (r : ℚ) (d : Certificate) : Bounds := subBounds (radial r d) (pointBounds 1)

def denominator (r : ℚ) (d : Certificate) : Bounds :=
  addBounds (subBounds (nonnegativePowBounds (shifted r d) 2)
    (scaleBounds (mulBounds (shifted r d) d.cosChord) 2)) (pointBounds 1)

def price (r : ℚ) (d : Certificate) : Bounds :=
  mulBounds (subBounds (mulBounds (shifted r d) d.cosChord) (pointBounds 1))
    (positiveInvBounds (denominator r d))

def Facts (r : ℚ) (d : Certificate) : Prop :=
  0 < r ∧ 4 ≤ d.size ∧ 0 ≤ d.anchor ∧ d.anchor ≤ 1/2 ∧
  0 ≤ d.sinAnchor.lo ∧ d.sinAnchor.hi < r ∧
  CheckSqrt (radicand r d) d.root ∧ 1 < (shifted r d).lo ∧
  0 < (denominator r d).lo ∧
  4 ≤ d.maxRadial ∧ 1/r^2-1 ≤ d.maxRadial^2 ∧
  0 ≤ (price r d).lo ∧ (price r d).hi*(d.maxRadial-2) ≤ 1 ∧
  2+2*d.cosChord.hi < (radial r d).lo

instance (r : ℚ) (d : Certificate) : Decidable (Facts r d) := by
  unfold Facts
  infer_instance

def check (r : ℚ) (d : Certificate) : Bool :=
  ((decide (Facts r d) && DiskCovering.Energy.SupportCapacity.TangentCertificate.checkSinPi d.anchor d.sinAnchor) &&
    DiskCovering.Energy.SupportCapacity.TangentCertificate.checkCosPi d.anchor d.cosAnchor) &&
      DiskCovering.Energy.SupportCapacity.TangentCertificate.checkCosPi (chord d) d.cosChord

theorem check_facts {r : ℚ} {d : Certificate} (h : check r d=true) : Facts r d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1

noncomputable section

theorem anchor_mem {r : ℚ} {d : Certificate} (h : check r d=true)
    (hbound : 17*(r : ℝ)^2 ≤ 1) : (d.anchor : ℝ) ∈ Set.Ico 0 (maxArc r) := by
  obtain ⟨hr,hK,ha0,ha1,hs0,hshi,hrest⟩ := check_facts h
  have hrR : (0 : ℝ)<r := by exact_mod_cast hr
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hs := DiskCovering.Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hc.1.1.2
  have haR1 : (d.anchor : ℝ) ≤ 1/2 := by
    have haR : (d.anchor : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast ha1
    norm_num at haR ⊢
    exact haR
  exact physical_anchor_of_sin_lt hrR hbound (by exact_mod_cast ha0)
    haR1 (hs.2.trans_lt (by exact_mod_cast hshi))

theorem radial_contains {r : ℚ} {d : Certificate} (h : check r d=true) :
    Contains (radial r d) (radialT r d.anchor) := by
  obtain ⟨hr,hK,ha0,ha1,hs0,hshi,hroot,hrest⟩ := check_facts h
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hs := DiskCovering.Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hc.1.1.2
  have hcos := DiskCovering.Energy.SupportCapacity.TangentCertificate.checkCosPi_sound hc.1.2
  have harg := subBounds_contains (pointBounds_contains (r^2))
    (nonnegativePowBounds_contains hs0 hs 2)
  have hv : Contains d.root (radialRoot r d.anchor) := by
    apply Exact.Interval.sqrt hroot
    simpa [radicand,radialRoot] using harg
  have ht := scaleBounds_contains (subBounds_contains hcos hv) r⁻¹
  simpa [radial,radialT,outerRadius,div_eq_mul_inv] using ht

theorem shifted_contains {r : ℚ} {d : Certificate} (h : check r d=true) :
    Contains (shifted r d) (radialT r d.anchor-1) := by
  simpa [shifted] using subBounds_contains (radial_contains h) (pointBounds_contains 1)

theorem chord_contains {r : ℚ} {d : Certificate} (h : check r d=true) :
    Contains d.cosChord (Real.cos (Real.pi*(2/(d.size : ℝ)))) := by
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  simpa [chord] using DiskCovering.Energy.SupportCapacity.TangentCertificate.checkCosPi_sound hc.2

theorem price_contains {r : ℚ} {d : Certificate} (h : check r d=true) :
    Contains (price r d) (angularFirst .E (radialT r d.anchor) (2/(d.size : ℝ))) := by
  obtain ⟨hr,hK,ha0,ha1,hs0,hshi,hroot,hshift,hden,hrest⟩ := check_facts h
  have hs0 : 0 ≤ (shifted r d).lo := by linarith
  have hx := shifted_contains h
  have hc := chord_contains h
  have hprod := mulBounds_contains hx hc
  have hd := addBounds_contains
    (subBounds_contains (nonnegativePowBounds_contains hs0 hx 2)
      (scaleBounds_contains hprod 2)) (pointBounds_contains 1)
  have hn := subBounds_contains hprod (pointBounds_contains 1)
  have hh := mulBounds_contains hn (positiveInvBounds_contains hden hd)
  simp only [Rat.cast_ofNat, Rat.cast_one] at hh
  change Contains (price r d)
    (((radialT r d.anchor-1)*Real.cos (Real.pi*(2/(d.size : ℝ)))-1)*
      (((radialT r d.anchor-1)^2-
        ((radialT r d.anchor-1)*Real.cos (Real.pi*(2/(d.size : ℝ))))*2+1)⁻¹)) at hh
  have hdeneq : (radialT r d.anchor-1)^2-
      ((radialT r d.anchor-1)*Real.cos (Real.pi*(2/(d.size : ℝ))))*2+1 =
      Eden (radialT r d.anchor-1) (Real.pi*(2/(d.size : ℝ))) := by
    unfold Eden
    ring
  rw [hdeneq] at hh
  simpa only [angularFirst,div_eq_mul_inv] using hh

theorem price_admissible {r : ℚ} {d : Certificate} (h : check r d=true)
    (hbound : 17*(r : ℝ)^2 ≤ 1) :
    0 ≤ angularFirst .E (radialT r d.anchor) (2/(d.size : ℝ)) ∧
      angularFirst .E (radialT r d.anchor) (2/(d.size : ℝ)) ≤ criticalPrice r := by
  obtain ⟨hr,hK,ha0,ha1,hs0,hshi,hroot,hshift,hden,hM4,hM2,hp0,hpM,hcrit⟩ := check_facts h
  have hrR : (0 : ℝ)<r := by exact_mod_cast hr
  have hMbar : (4 : ℝ)≤d.maxRadial := by exact_mod_cast hM4
  have hMbar2 : 1/(r : ℝ)^2-1 ≤ (d.maxRadial : ℝ)^2 := by exact_mod_cast hM2
  have hinv : (17 : ℝ) ≤ 1/(r : ℝ)^2 := (le_div_iff₀ (sq_pos_of_pos hrR)).2 hbound
  have hMsq : (radialM (r : ℝ))^2=1/(r : ℝ)^2-1 := Real.sq_sqrt (by linarith)
  have hM : radialM (r : ℝ) ≤ (d.maxRadial : ℝ) :=
    nonneg_le_of_sq_le (Real.sqrt_nonneg _) (by linarith) (by rw [hMsq]; exact hMbar2)
  have ha := anchor_mem h hbound
  have hMlo := (radialM_facts hrR hbound ⟨ha.1,ha.2.le⟩).1
  have hp := price_contains h
  have hp0R : (0 : ℝ)≤(price r d).lo := by exact_mod_cast hp0
  have hpMR : ((price r d).hi : ℝ)*((d.maxRadial : ℝ)-2) ≤ 1 := by exact_mod_cast hpM
  have hη0 := hp0R.trans hp.1
  refine ⟨hη0,?_⟩
  apply (le_div_iff₀ (show 0 < radialM (r : ℝ)-2 by linarith)).2
  calc
    _ ≤ angularFirst .E (radialT r d.anchor) (2/(d.size : ℝ))*((d.maxRadial : ℝ)-2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hM 2) hη0
    _ ≤ ((price r d).hi : ℝ)*((d.maxRadial : ℝ)-2) :=
      mul_le_mul_of_nonneg_right hp.2 (by linarith)
    _ ≤ 1 := hpMR

theorem chord_mem {r : ℚ} {d : Certificate} (h : check r d=true) :
    2/(d.size : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) := by
  have hK : (4 : ℝ)≤d.size := by exact_mod_cast (check_facts h).2.1
  have hK0 : (0 : ℝ)<d.size := by linarith
  exact ⟨by positivity,(div_le_iff₀ hK0).2 (by linarith)⟩

theorem value_strict {r : ℚ} {d : Certificate} (h : check r d=true)
    (hbound : 17*(r : ℝ)^2 ≤ 1) :
    (d.size : ℝ)*chordCapacity .E r d.anchor (2/(d.size : ℝ)) < 1 := by
  obtain ⟨hr,hK,ha0,ha1,hs0,hshi,hroot,hshift,hden,hM4,hM2,hp0,hpM,hcrit⟩ := check_facts h
  have hrR : (0 : ℝ)<r := by exact_mod_cast hr
  have ha := anchor_mem h hbound
  have hT := (radial_bounds hrR hbound ⟨ha.1,ha.2.le⟩).2.2.2.2
  have ht := radial_contains h
  have hc := chord_contains h
  have hcritR : 2+2*(d.cosChord.hi : ℝ)<((radial r d).lo : ℝ) := by exact_mod_cast hcrit
  exact E_wheel_strict (by exact_mod_cast hK) hT (by linarith [ht.1,hc.2])

/-- The certificate supplies every numerical hypothesis. The remaining
premises describe only the actual two resources and actual capacity demand. -/
theorem sound {r : ℚ} {d : Certificate} (h : check r d=true)
    (hbound : 17*(r : ℝ)^2 ≤ 1) (a u : Fin d.size → ℝ)
    (ha : ∀ i, a i ∈ physicalDomain r) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (1/2))
    (harc : (d.size : ℝ)*(d.anchor : ℝ) ≤ ∑ i, a i)
    (hchord : (∑ i, u i) ≤ 2)
    (hcoverage : 1 ≤ ∑ i, chordCapacity .E r (a i) (u i)) : False := by
  have hrR : (0 : ℝ)<r := by exact_mod_cast (check_facts h).1
  obtain ⟨hp0,hp⟩ := price_admissible h hbound
  have hK0 : (d.size : ℝ) ≠ 0 := by
    have hK : (4 : ℝ)≤d.size := by exact_mod_cast (check_facts h).2.1
    linarith
  have hc : (∑ i, u i) ≤ (d.size : ℝ)*(2/(d.size : ℝ)) := by
    have heq : (d.size : ℝ)*(2/(d.size : ℝ)) = 2 := by field_simp
    rw [heq]
    exact hchord
  have hsum := chordCapacity_resource_bound .E hrR hbound hp0 hp
    (anchor_mem h hbound) (chord_mem h) rfl a u ha hu harc hc
  have hstrict := value_strict h hbound
  linarith


end
end WheelCertificate
end DiskCovering.N25.Lower.Energy.SupportCapacity
