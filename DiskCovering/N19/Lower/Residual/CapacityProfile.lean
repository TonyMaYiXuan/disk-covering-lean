module

public import DiskCovering.N19.Lower.Energy.Scalar.BasicBounds
public import DiskCovering.Energy.Analytic.ArccosConcavity
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
The actual capacity as a function of a squared support-center radius.
The normalized radius is the SAME N19 radius.  Saturation is represented by
`min (1 + sqrt z) (sqrt 12)`, so global concavity follows by composition;
no derivative at the saturation seam is needed.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile
open Root (radius radius_pos radius_sq)

open Classification.Model
open Filter
open scoped Topology
noncomputable section

def lowerT : ℝ := Real.sqrt 13 - 1

def upperT : ℝ := Real.sqrt 12

def lowerZ : ℝ := (Real.sqrt 13 - 2) ^ 2

def clippedT (z : ℝ) : ℝ := min (1 + Real.sqrt z) upperT

def shell (t : ℝ) : ℝ := t + 12 / t

def cosine (t : ℝ) : ℝ := shell t / (2 * Real.sqrt 13)

def capacity (z : ℝ) : ℝ := Real.arccos (cosine (clippedT z)) / Real.pi

/-- The exact derivative formula used by the source 44 nonconstant lines. -/
def sourceSlope (t : ℝ) : ℝ :=
  (12 / t ^ 2 - 1) /
    (4 * (t - 1) * Real.pi * Real.sqrt 13 * Real.sqrt (1 - cosine t ^ 2))

theorem sqrt13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
theorem sqrt12_pos : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
theorem sqrt13_sq : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
theorem sqrt12_sq : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)

theorem lowerT_gt_one : 1 < lowerT := by
  unfold lowerT
  nlinarith [sqrt13_pos, sqrt13_sq]

theorem lowerT_lt_upperT : lowerT < upperT := by
  unfold lowerT upperT
  nlinarith [sqrt13_pos, sqrt13_sq, sqrt12_pos, sqrt12_sq]

theorem lowerZ_nonneg : 0 ≤ lowerZ := sq_nonneg _

theorem clippedT_bounds {z : ℝ} (hz : lowerZ ≤ z) :
    lowerT ≤ clippedT z ∧ clippedT z ≤ upperT := by
  have hroot : Real.sqrt 13 - 2 ≤ Real.sqrt z := by
    have h := Real.sqrt_le_sqrt hz
    simpa only [lowerZ, Real.sqrt_sq_eq_abs,
      abs_of_pos (show 0 < Real.sqrt 13 - 2 by nlinarith [sqrt13_pos, sqrt13_sq])] using h
  constructor
  · apply le_min
    · unfold lowerT
      linarith
    · exact lowerT_lt_upperT.le
  · exact min_le_right _ _

theorem sqrt_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    Real.continuous_sqrt.continuousOn
  · intro x hx
    have hx' : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    exact (Real.hasDerivAt_sqrt hx'.ne').differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    have hy' : 0 < y := by simpa only [interior_Ici, Set.mem_Ioi] using hy
    rw [(Real.hasDerivAt_sqrt hx'.ne').deriv, (Real.hasDerivAt_sqrt hy'.ne').deriv]
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (by norm_num)

theorem clippedT_concave : ConcaveOn ℝ (Set.Ici lowerZ) clippedT := by
  have hs : ConcaveOn ℝ (Set.Ici lowerZ) Real.sqrt :=
    sqrt_concave.subset (fun _ hz => lowerZ_nonneg.trans hz) (convex_Ici _)
  have hplus : ConcaveOn ℝ (Set.Ici lowerZ) (fun z => 1 + Real.sqrt z) := by
    have h := hs.add_const 1
    have heq : (Real.sqrt + (fun _ : ℝ => (1 : ℝ))) =
        (fun z => 1 + Real.sqrt z) := by
      funext z
      simp only [Pi.add_apply]
      ring
    rw [heq] at h
    exact h
  have hconst : ConcaveOn ℝ (Set.Ici lowerZ) (fun _ : ℝ => upperT) :=
    concaveOn_const upperT (convex_Ici lowerZ)
  have h := hplus.inf hconst
  have heq : ((fun z : ℝ => 1 + Real.sqrt z) ⊓ (fun _ : ℝ => upperT)) = clippedT := by
    funext z
    simp only [clippedT, Pi.inf_apply]
  rw [heq] at h
  exact h

theorem shell_convex : ConvexOn ℝ (Set.Ioi (0 : ℝ)) shell := by
  have hi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => 1 / t) := by
    simpa only [zpow_neg_one, one_div] using
      (convexOn_zpow (-1) : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => t ^ (-1 : ℤ)))
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hi.2 hx hy ha hb hab
  simp only [smul_eq_mul, one_div] at h
  simp only [shell, smul_eq_mul, div_eq_mul_inv]
  nlinarith

theorem cosine_convex : ConvexOn ℝ (Set.Ioi (0 : ℝ)) cosine := by
  have h := shell_convex.smul (show 0 ≤ (1 : ℝ) / (2 * Real.sqrt 13) by positivity)
  have heq : (fun t : ℝ => ((1 : ℝ) / (2 * Real.sqrt 13)) • shell t) = cosine := by
    funext t
    simp only [smul_eq_mul, cosine, div_eq_mul_inv, one_mul]
    ring
  rw [heq] at h
  exact h

theorem shell_difference {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    shell x - shell y = (y - x) * (12 - x * y) / (x * y) := by
  unfold shell
  field_simp [hx, hy]
  ring

theorem cosine_antitone : AntitoneOn cosine (Set.Icc lowerT upperT) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (lt_trans (by norm_num) lowerT_gt_one) hx.1
  have hy0 : 0 < y := hx0.trans_le hxy
  have hy2 : y ^ 2 ≤ 12 := by
    have h := (sq_le_sq₀ hy0.le sqrt12_pos.le).mpr hy.2
    simpa only [sqrt12_sq] using h
  have hprod : x * y ≤ 12 := by
    have h := mul_le_mul_of_nonneg_right hxy hy0.le
    nlinarith
  have hd : 0 ≤ shell x - shell y := by
    rw [shell_difference hx0.ne' hy0.ne']
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod))
      (mul_nonneg hx0.le hy0.le)
  unfold cosine
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem cosine_lower_endpoint : cosine lowerT = 1 := by
  have ht : lowerT ≠ 0 := ne_of_gt (lt_trans (by norm_num) lowerT_gt_one)
  unfold cosine shell
  field_simp [sqrt13_pos.ne', ht]
  unfold lowerT
  nlinarith [sqrt13_sq]

theorem cosine_range {t : ℝ} (ht : t ∈ Set.Icc lowerT upperT) :
    cosine t ∈ Set.Icc (0 : ℝ) 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le (lt_trans (by norm_num) lowerT_gt_one) ht.1
  refine ⟨?_, ?_⟩
  · unfold cosine shell
    positivity
  · have h := cosine_antitone ⟨le_rfl, lowerT_lt_upperT.le⟩ ht ht.1
    simpa only [cosine_lower_endpoint] using h

theorem cosine_lt_one {t : ℝ} (ht : lowerT < t) (htu : t ≤ upperT) : cosine t < 1 := by
  have hl0 : 0 < lowerT := lt_trans (by norm_num) lowerT_gt_one
  have ht0 : 0 < t := hl0.trans ht
  have ht2 : t ^ 2 ≤ 12 := by
    have h := (sq_le_sq₀ ht0.le sqrt12_pos.le).mpr htu
    simpa only [sqrt12_sq] using h
  have hp : lowerT * t < 12 := by
    have h := mul_lt_mul_of_pos_right ht ht0
    nlinarith
  have hd : 0 < shell lowerT - shell t := by
    rw [shell_difference hl0.ne' ht0.ne']
    exact div_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr hp)) (mul_pos hl0 ht0)
  have h : cosine t < cosine lowerT := by
    unfold cosine
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * Real.sqrt 13)).mpr (by linarith)
  simpa only [cosine_lower_endpoint] using h

theorem argument_convex : ConvexOn ℝ (Set.Ici lowerZ) (fun z => cosine (clippedT z)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxT := clippedT_bounds hx
  have hyT := clippedT_bounds hy
  have hz : lowerZ ≤ a * x + b * y := by
    have h := (convex_Ici lowerZ) hx hy ha hb hab
    simpa only [Set.mem_Ici, smul_eq_mul] using h
  have hzT := clippedT_bounds hz
  have hc := clippedT_concave.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have hlow : lowerT ≤ a * clippedT x + b * clippedT y := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hxT.1 ha)
      (mul_le_mul_of_nonneg_left hyT.1 hb)
    simpa only [← add_mul, hab, one_mul] using h
  have hupp : a * clippedT x + b * clippedT y ≤ upperT := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hxT.2 ha)
      (mul_le_mul_of_nonneg_left hyT.2 hb)
    simpa only [← add_mul, hab, one_mul] using h
  have hm := cosine_antitone ⟨hlow, hupp⟩ hzT hc
  have hv := cosine_convex.2
    (show 0 < clippedT x from lt_of_lt_of_le (lt_trans (by norm_num) lowerT_gt_one) hxT.1)
    (show 0 < clippedT y from lt_of_lt_of_le (lt_trans (by norm_num) lowerT_gt_one) hyT.1)
    ha hb hab
  simp only [smul_eq_mul] at hv
  exact hm.trans hv

theorem capacity_concave : ConcaveOn ℝ (Set.Ici lowerZ) capacity := by
  have h := DiskCovering.Energy.Analytic.ArccosConcavity.comp_convex argument_convex
    (fun z hz => cosine_range (clippedT_bounds hz))
  have hs := h.smul (show 0 ≤ (1 : ℝ) / Real.pi by positivity)
  have heq : (fun z : ℝ => ((1 : ℝ) / Real.pi) • Real.arccos (cosine (clippedT z))) =
      capacity := by
    funext z
    simp only [smul_eq_mul, capacity, div_eq_mul_inv, one_mul]
    ring
  rw [heq] at hs
  exact hs

theorem capacity_monotone : MonotoneOn capacity (Set.Ici lowerZ) := by
  intro x hx y hy hxy
  have hroot : 1 + Real.sqrt x ≤ 1 + Real.sqrt y := by
    linarith [Real.sqrt_le_sqrt hxy]
  have ht : clippedT x ≤ clippedT y := min_le_min hroot le_rfl
  have hc := cosine_antitone (clippedT_bounds hx) (clippedT_bounds hy) ht
  exact div_le_div_of_nonneg_right (Real.arccos_le_arccos hc) Real.pi_pos.le

theorem peak_cosine : cosine upperT = Real.sqrt 12 / Real.sqrt 13 := by
  unfold cosine shell upperT
  field_simp [sqrt12_pos.ne', sqrt13_pos.ne']
  nlinarith [sqrt12_sq]

theorem peak_capacity : Real.arccos (cosine upperT) / Real.pi = A := by
  have hpos : 0 ≤ cosine upperT := by rw [peak_cosine]; positivity
  have he : 1 - cosine upperT ^ 2 = radius ^ 2 := by
    rw [peak_cosine, radius_sq]
    field_simp [sqrt13_pos.ne']
    nlinarith [sqrt12_sq, sqrt13_sq]
  rw [Real.arccos_eq_arcsin hpos, he, Real.sqrt_sq_eq_abs, abs_of_pos radius_pos]
  rfl

theorem capacity_le_A {z : ℝ} (hz : lowerZ ≤ z) : capacity z ≤ A := by
  have ht := clippedT_bounds hz
  have h := cosine_antitone ht ⟨lowerT_lt_upperT.le, le_rfl⟩ ht.2
  have ha := div_le_div_of_nonneg_right (Real.arccos_le_arccos h) Real.pi_pos.le
  simpa only [capacity, peak_capacity] using ha

theorem constant_line {z : ℝ} (hz : lowerZ ≤ z) : capacity z ≤ 4473 / 50000 := by
  have h := (capacity_le_A hz).trans DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt_Aplus.le
  simpa only [Aplus] using h

theorem clippedT_anchor {t : ℝ} (ht : 1 ≤ t) (htu : t ≤ upperT) :
    clippedT ((t - 1) ^ 2) = t := by
  have he : 1 + Real.sqrt ((t - 1) ^ 2) = t := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)]
    ring
  simp only [clippedT, he, min_eq_left htu]

theorem capacity_anchor {t : ℝ} (ht : 1 ≤ t) (htu : t ≤ upperT) :
    capacity ((t - 1) ^ 2) = Real.arccos (cosine t) / Real.pi := by
  rw [capacity, clippedT_anchor ht htu]

theorem anchor_mem {t : ℝ} (ht : lowerT ≤ t) : lowerZ ≤ (t - 1) ^ 2 := by
  have h0 : 0 ≤ Real.sqrt 13 - 2 := by nlinarith [sqrt13_pos, sqrt13_sq]
  have h1 : Real.sqrt 13 - 2 ≤ t - 1 := by unfold lowerT at ht; linarith
  exact (sq_le_sq₀ h0 (h0.trans h1)).mpr h1

theorem hasDerivAt_cosine {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt cosine ((1 - 12 / t ^ 2) / (2 * Real.sqrt 13)) t := by
  have hi := (hasDerivAt_const t (12 : ℝ)).div (hasDerivAt_id t) ht
  have h := ((hasDerivAt_id t).add hi).div_const (2 * Real.sqrt 13)
  change HasDerivAt cosine _ t at h
  apply h.congr_deriv
  dsimp only [id_eq]
  ring

theorem hasDerivAt_capacity {t : ℝ} (ht : lowerT < t) (htu : t < upperT) :
    HasDerivAt capacity (sourceSlope t) ((t - 1) ^ 2) := by
  have ht1 : 1 < t := lowerT_gt_one.trans ht
  have ht0 : 0 < t := lt_trans (by norm_num) ht1
  have hz : 0 < (t - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht1)
  have hs : Real.sqrt ((t - 1) ^ 2) = t - 1 := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
  have hT : 1 + Real.sqrt ((t - 1) ^ 2) = t := by rw [hs]; ring
  have hcr := cosine_range ⟨ht.le, htu.le⟩
  have hc1 := cosine_lt_one ht htu.le
  have hroot : 0 < Real.sqrt (1 - cosine t ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hcr.1])
  have houter := ((Real.hasDerivAt_arccos (by linarith [hcr.1] : cosine t ≠ -1)
    (by linarith [hc1] : cosine t ≠ 1)).comp t (hasDerivAt_cosine ht0.ne')).div_const Real.pi
  have hTder : HasDerivAt (fun z : ℝ => 1 + Real.sqrt z)
      (1 / (2 * (t - 1))) ((t - 1) ^ 2) := by
    simpa only [hs] using (Real.hasDerivAt_sqrt hz.ne').const_add 1
  have houter' : HasDerivAt (fun u : ℝ => Real.arccos (cosine u) / Real.pi)
      (-(1 / Real.sqrt (1 - cosine t ^ 2)) *
        ((1 - 12 / t ^ 2) / (2 * Real.sqrt 13)) / Real.pi)
      (1 + Real.sqrt ((t - 1) ^ 2)) := by
    simpa only [hT, Function.comp_apply] using houter
  have hraw := houter'.comp ((t - 1) ^ 2) hTder
  have hnear : ∀ᶠ z in 𝓝 ((t - 1) ^ 2), 1 + Real.sqrt z < upperT := by
    have hcont : Continuous (fun z : ℝ => 1 + Real.sqrt z) :=
      continuous_const.add Real.continuous_sqrt
    exact hcont.continuousAt.eventually
      (gt_mem_nhds (by simpa only [hT] using htu))
  have heq : capacity =ᶠ[𝓝 ((t - 1) ^ 2)]
      (fun z : ℝ => Real.arccos (cosine (1 + Real.sqrt z)) / Real.pi) := by
    filter_upwards [hnear] with z hz'
    simp only [capacity, clippedT, min_eq_left hz'.le]
  have hcap := hraw.congr_of_eventuallyEq heq
  apply hcap.congr_deriv
  unfold sourceSlope
  field_simp [ht0.ne', (sub_pos.mpr ht1).ne', sqrt13_pos.ne', Real.pi_ne_zero, hroot.ne']
  ring

/-- A standard inversion step for the generated actual anchor values. -/
theorem arccos_turn_le {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hs : Real.cos (Real.pi * y) ≤ x) : Real.arccos x / Real.pi ≤ y := by
  have h := Real.arccos_le_arccos hs
  rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hy0)
    (by nlinarith [Real.pi_pos] : Real.pi * y ≤ Real.pi)] at h
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)

end
end DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile
