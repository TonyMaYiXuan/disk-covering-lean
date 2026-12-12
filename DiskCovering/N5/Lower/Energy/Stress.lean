module

public import DiskCovering.N5.Root.Contacts
import Mathlib.Tactic

@[expose] public section

/-! Positive equilibrium weights for the five boundary joins, three centers
meeting the inner contact, and two diameter chords. -/

namespace DiskCovering.N5.Lower.Energy
open Root (halfChord halfChord_bounds radius radius_isolated stationary_contact)

open Root.Construction

noncomputable section

local notation "r" => radius
local notation "u" => halfChord
local notation "A" => a u
local notation "B" => b r u
local notation "D" => d r u
local notation "Q" => q r u
local notation "X₂" => x2 r u
local notation "Y₂" => y2 r u
local notation "X₃" => x3 r u
local notation "Y₃" => y3 r u
local notation "S" => ss r

def stressT : ℝ := (u-r^2)/(r^2*A)
def stressW : ℝ := D*u/(r^2*A)
def stressV : ℝ := stressW*B/(Q*Y₃)
def stressS : ℝ := 2*stressT*u/r
def stressE : ℝ := stressW*B/S

theorem interval_mul {x y l m h k : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hx : l < x ∧ x < h) (hy : m < y ∧ y < k) :
    l*m < x*y ∧ x*y < h*k := by
  have hpx : 0 < x := hl.trans_lt hx.1
  have hpy : 0 < y := hm.trans_lt hy.1
  exact ⟨(mul_le_mul_of_nonneg_right hx.1.le hm).trans_lt
      (mul_lt_mul_of_pos_left hy.1 hpx),
    (mul_lt_mul_of_pos_right hx.2 hpy).trans
      (mul_lt_mul_of_pos_left hy.2 (hpx.trans hx.2))⟩

theorem interval_div {x y l m h k : ℝ} (hl : 0 ≤ l) (hm : 0 < m)
    (hx : l < x ∧ x < h) (hy : m < y ∧ y < k) :
    l/k < x/y ∧ x/y < h/m := by
  have hpy : 0 < y := hm.trans hy.1
  have hph : 0 < h := hl.trans_lt (hx.1.trans hx.2)
  exact ⟨(div_le_div_of_nonneg_left hl hpy hy.2.le).trans_lt
      (div_lt_div_of_pos_right hx.1 hpy),
    (div_lt_div_of_pos_right hx.2 hpy).trans
      (div_lt_div_of_pos_left hph hm hy.1)⟩

theorem interval_sq {x l h : ℝ} (hl : 0 ≤ l) (hx : l < x ∧ x < h) :
    l^2 < x^2 ∧ x^2 < h^2 := by
  simpa only [sq] using interval_mul hl hl hx hx

theorem interval_sqrt {x l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hlo : l^2 < x) (hhi : x < h^2) : l < Real.sqrt x ∧ Real.sqrt x < h := by
  have hs := Real.sq_sqrt hx
  constructor
  · apply (sq_lt_sq₀ hl (Real.sqrt_nonneg x)).mp
    rwa [hs]
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg x) hh).mp
    rwa [hs]

/-- The scalar enclosures used to certify positivity and convexity. -/
theorem stress_weight_bounds :
    (0.5988 < stressT ∧ stressT < 0.5991) ∧
    (1.0169 < stressW ∧ stressW < 1.0173) ∧
    (1.1600 < stressV ∧ stressV < 1.1605) ∧
    (0.9545 < stressS ∧ stressS < 0.9551) ∧
    (0.3872 < stressE ∧ stressE < 0.3875) := by
  have hr : 0.60938286 < r ∧ r < 0.60938287 := by
    constructor <;> linarith only [radius_isolated.1, radius_isolated.2]
  have hu : 0.48572671 < u ∧ u < 0.48572672 := by
    constructor <;> linarith only [halfChord_bounds.1, halfChord_bounds.2]
  have hrs : 0.37134746 < r^2 ∧ r^2 < 0.37134749 := by
    have h := interval_sq (by norm_num) hr
    constructor <;> linarith only [h.1, h.2]
  have hus : 0.23593043 < u^2 ∧ u^2 < 0.23593045 := by
    have h := interval_sq (by norm_num) hu
    constructor <;> linarith only [h.1, h.2]
  have hA : 0.51427328 < A ∧ A < 0.51427329 := by
    unfold a
    constructor <;> linarith only [hu.1, hu.2]
  have hB : 0.3679904 < B ∧ B < 0.3679907 := by
    apply interval_sqrt (by norm_num) (by norm_num) <;>
      linarith only [hrs.1, hrs.2, hus.1, hus.2]
  have hD : 0.3998939 < D ∧ D < 0.3998942 := by
    unfold d
    constructor <;> linarith only [hu.1, hu.2, hrs.1, hrs.2]
  have hQ : 0.5808362 < Q ∧ Q < 0.5808364 := by
    unfold q
    constructor <;> linarith only [hr.1, hr.2, hu.1, hu.2]
  have hC : 0.2573049 < cc r ∧ cc r < 0.2573052 := by
    unfold cc
    constructor <;> linarith only [hrs.1, hrs.2]
  have hZ : 0.7928760 < Real.sqrt (1-r^2) ∧ Real.sqrt (1-r^2) < 0.7928762 := by
    apply interval_sqrt (by norm_num) (by norm_num) <;>
      linarith only [hrs.1, hrs.2]
  have hS : 0.9663300 < S ∧ S < 0.9663305 := by
    have h := interval_mul (by norm_num) (by norm_num) hr hZ
    unfold ss
    constructor <;> linarith only [h.1, h.2]
  have hAs := interval_sq (by norm_num) hA
  have hBs := interval_sq (by norm_num) hB
  have hX₂ : 0.322734 < X₂ ∧ X₂ < 0.322737 := by
    unfold x2
    have hnum : 0.1290598 < A^2-B^2 ∧ A^2-B^2 < 0.1290602 := by
      constructor <;> linarith only [hAs.1, hAs.2, hBs.1, hBs.2]
    have h := interval_div (by norm_num) (by norm_num) hnum hD
    constructor <;> linarith only [h.1, h.2]
  have hAB := interval_mul (by norm_num) (by norm_num) hA hB
  have hY₂ : 0.946487 < Y₂ ∧ Y₂ < 0.946492 := by
    unfold y2
    have hnum : 0.3784951 < 2*A*B ∧ 2*A*B < 0.3784957 := by
      constructor <;> linarith only [hAB.1, hAB.2]
    have h := interval_div (by norm_num) (by norm_num) hnum hD
    constructor <;> linarith only [h.1, h.2]
  have hX := interval_mul (by norm_num) (by norm_num) hS hX₂
  have hY := interval_mul (by norm_num) (by norm_num) hC hY₂
  have hY₃ : 0.555401 < Y₃ ∧ Y₃ < 0.555410 := by
    unfold y3
    constructor <;> linarith only [hX.1, hX.2, hY.1, hY.2]
  have hden := interval_mul (by norm_num) (by norm_num) hrs hA
  norm_num at hden
  have ht : 0.59892 < stressT ∧ stressT < 0.59894 := by
    unfold stressT
    have hnum : 0.11437920 < u-r^2 ∧ u-r^2 < 0.11437927 := by
      constructor <;> linarith only [hu.1, hu.2, hrs.1, hrs.2]
    have h := interval_div (by norm_num) (by norm_num) hnum hden
    constructor <;> linarith only [h.1, h.2]
  have hw : 1.01709 < stressW ∧ stressW < 1.01711 := by
    unfold stressW
    have hnum := interval_mul (by norm_num) (by norm_num) hD hu
    norm_num at hnum
    have h := interval_div (by norm_num) (by norm_num) hnum hden
    constructor <;> linarith only [h.1, h.2]
  have hwb := interval_mul (by norm_num) (by norm_num) hw hB
  norm_num at hwb
  have hv : 1.1600 < stressV ∧ stressV < 1.1605 := by
    unfold stressV
    have hqy := interval_mul (by norm_num) (by norm_num) hQ hY₃
    norm_num at hqy
    have h := interval_div (by norm_num) (by norm_num) hwb hqy
    constructor <;> linarith only [h.1, h.2]
  have hs : 0.9545 < stressS ∧ stressS < 0.9551 := by
    unfold stressS
    have htu := interval_mul (by norm_num) (by norm_num) ht hu
    have hnum : 2*(0.59892*0.48572671) < 2*stressT*u ∧
        2*stressT*u < 2*(0.59894*0.48572672) := by
      constructor <;> linarith only [htu.1, htu.2]
    norm_num at hnum
    have h := interval_div (by norm_num) (by norm_num) hnum hr
    constructor <;> linarith only [h.1, h.2]
  have he : 0.3872 < stressE ∧ stressE < 0.3875 := by
    unfold stressE
    have h := interval_div (by norm_num) (by norm_num) hwb hS
    constructor <;> linarith only [h.1, h.2]
  exact ⟨⟨by linarith only [ht.1], by linarith only [ht.2]⟩,
    ⟨by linarith only [hw.1], by linarith only [hw.2]⟩, hv, hs, he⟩

/-- Equilibrium at the inner contact and at the three incident centers.
The remaining equations express the tangential components at the boundary. -/
theorem stress_balance :
    (A-1)+stressW*(A-X₂)+stressT*u = 0 ∧
    B+stressW*(B-Y₂)+stressT*B = 0 ∧
    2*stressV*(-Q-X₃) = stressS*r ∧
    2*stressT*u = stressS*r ∧
    A*Y₂-B*X₂ = B ∧
    stressV*Q*Y₃ = stressW*B ∧
    stressE*S = stressW*B := by
  have hr : 0.6093 < r ∧ r < 0.6095 := by
    constructor <;> linarith only [radius_isolated.1, radius_isolated.2]
  have hu : 0.4856 < u ∧ u < 0.4859 := by
    constructor <;> linarith only [halfChord_bounds.1, halfChord_bounds.2]
  obtain ⟨hA, hB, hQ, _, _, _, hY₃⟩ := coordinates_bounds hr hu
  have hr0 : 0 < r := by linarith only [hr.1]
  have hu0 : 0 ≤ u := by linarith only [hu.1]
  have hur : u ≤ r := by linarith only [hr.1, hu.2]
  have ha0 : 0 < A := by linarith only [hA.1]
  have hb0 : 0 < B := by linarith only [hB.1]
  have hq0 : 0 < Q := by linarith only [hQ.1]
  have hy0 : 0 < Y₃ := by linarith only [hY₃.1]
  have hD := d_eq hu0 hur
  have hd0 : 0 < D := by rw [hD]; positivity
  have hs0 : 0 < S := by
    unfold ss
    have hs : r^2 < 1 := by nlinarith only [hr0, hr.2]
    positivity
  have hBsq : B^2 = r^2-u^2 := Real.sq_sqrt (by
    exact sub_nonneg.mpr ((sq_le_sq₀ hu0 hr0.le).mpr hur))
  have hsR : 2*stressT*u = stressS*r := by
    unfold stressS
    field_simp [hr0.ne']
  refine ⟨?_, ?_, ?_, hsR, ?_, ?_, ?_⟩
  · unfold stressW stressT x2
    field_simp [hr0.ne', ha0.ne', hd0.ne']
    rw [hBsq]
    unfold a d
    ring
  · unfold stressW stressT y2
    field_simp [hr0.ne', ha0.ne', hd0.ne']
    unfold a d
    ring
  · rw [← hsR]
    have h := stationary_contact
    field_simp [hb0.ne', hd0.ne'] at h
    unfold stressV stressW stressT
    field_simp [hr0.ne', ha0.ne', hq0.ne', hy0.ne']
    linear_combination -u/4 * h
  · unfold x2 y2
    field_simp [hd0.ne']
    rw [hD]
    ring
  · unfold stressV
    field_simp [hq0.ne', hy0.ne']
  · unfold stressE
    field_simp [hs0.ne']

end
end DiskCovering.N5.Lower.Energy
