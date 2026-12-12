module

public import DiskCovering.Geometry.Basic.Plane
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.FaceResolvedCoverStress
open Geometry.Basic (dot vsub)

open Filter
open scoped BigOperators Topology Classical
noncomputable section

/-- Separation of the finite convex hull gives nonnegative coefficients on the
original labels, including independent labels for coincident face witnesses. -/
theorem finite_alternative {κ ι : Type*} [Fintype κ] [Fintype ι] (g : ι → κ → ℝ)
    (hn : ∀ v : StrongDual ℝ (κ → ℝ), ¬ ∀ i, v (g i) < 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • g i = 0 := by
  classical
  have hmem : (0 : κ → ℝ) ∈ convexHull ℝ (Set.range g) := by
    by_contra h
    obtain ⟨v, t, hsep, ht⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range g)) ((Set.finite_range g).isCompact_convexHull ℝ).isClosed h
    rw [map_zero] at ht
    exact hn v fun i => (hsep _ (subset_convexHull ℝ _ ⟨i, rfl⟩)).trans ht
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  obtain ⟨s, a, ha, hsum, hbalance⟩ := hmem
  rw [s.affineCombination_eq_linear_combination g a hsum] at hbalance
  let w := fun i => if i ∈ s then a i else 0
  refine ⟨w, fun i => ?_, ?_, ?_⟩
  · by_cases hi : i ∈ s
    · simpa [w,hi] using ha i hi
    · simp [w,hi]
  · calc
      _ = ∑ i ∈ s, w i := (Finset.sum_subset (Finset.subset_univ s)
        (fun i _ hi => by simp [w,hi])).symm
      _ = ∑ i ∈ s, a i := Finset.sum_congr rfl fun i hi => by simp [w,hi]
      _ = 1 := hsum
  · calc
      _ = ∑ i ∈ s, w i • g i := (Finset.sum_subset (Finset.subset_univ s)
        (fun i _ hi => by simp [w,hi])).symm
      _ = ∑ i ∈ s, a i • g i := Finset.sum_congr rfl fun i hi => by simp [w,hi]
      _ = 0 := hbalance

/-- The common homothetic velocity differentiates each active squared, unit-length rod
to -2. It rules out an abnormal multiplier, even when some rod labels coincide. -/
theorem normalized_multipliers {κ ι : Type*} [Fintype κ] [Fintype ι]
    (objective : κ → ℝ) (gradient : ι → κ → ℝ)
    (no_ascent : ∀ v : StrongDual ℝ (κ → ℝ), 0 < v objective →
      (∀ i, v (gradient i) < 0) → False)
    (shrink : StrongDual ℝ (κ → ℝ)) (hs : ∀ i, shrink (gradient i) = -2) :
    ∃ weights : ι → ℝ, (∀ i, 0 ≤ weights i) ∧ ∑ i, weights i • gradient i = objective ∧
      ∑ i, weights i = -(shrink objective)/2 := by
  classical
  let g : Option ι → κ → ℝ := fun i => i.elim (-objective) gradient
  have hn (v : StrongDual ℝ (κ → ℝ)) (h : ∀ i, v (g i) < 0) : False := by
    have h₀ := h none
    change v (-objective) < 0 at h₀
    rw [map_neg] at h₀
    exact no_ascent v (by linarith) (fun i => h (some i))
  obtain ⟨w, hw, hm, hb⟩ := finite_alternative g hn
  rw [Fintype.sum_option] at hm hb
  change w none • (-objective) + (∑ i, w (some i) • gradient i) = 0 at hb
  have hscale := congrArg shrink hb
  simp only [map_add, map_smul, map_neg, map_sum, hs, map_zero, smul_eq_mul] at hscale
  simp_rw [← Finset.sum_mul] at hscale
  have hpos : 0 < w none := by
    by_contra! hz
    have hzero := le_antisymm hz (hw none)
    rw [hzero] at hscale hm
    linarith
  let weights := fun i => (w none)⁻¹ * w (some i)
  refine ⟨weights, fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hw _), ?_, ?_⟩
  · have hv : ∑ i, w (some i) • gradient i = w none • objective := by
      rw [smul_neg] at hb
      calc
        _ = w none • objective + (-(w none • objective) + ∑ i, w (some i) • gradient i) := by abel
        _ = _ := by rw [hb, add_zero]
    calc
      _ = (w none)⁻¹ • (∑ i, w (some i) • gradient i) := by simp only [weights, mul_smul, Finset.smul_sum]
      _ = objective := by rw [hv, ← mul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  · change (∑ i, (w none)⁻¹ * w (some i)) = _
    rw [← Finset.mul_sum, ← div_eq_inv_mul]
    field_simp [hpos.ne'] ; linarith only [hscale]

private theorem eventually_decreases {f : ℝ → ℝ} {b : ℝ} (hd : HasDerivAt f b 0)
    (hb : b < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have hs := hd.tendsto_slope_zero_right.eventually (eventually_lt_nhds hb)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hs,ht] with t h ht
  simp only [zero_add,smul_eq_mul] at h
  by_contra! hf
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hf))) h

/-- Simultaneous negative directional derivatives give strict feasibility at one
common positive time. Rows with slack need only continuity at the original model. -/
theorem no_ascent_of_local_max {ι : Type*} [Fintype ι]
    (gain : ℝ → ℝ) (row : ι → ℝ → ℝ) (a : ℝ) (b : ι → ℝ)
    (hGain : HasDerivAt gain a 0) (hrow : ∀ i, HasDerivAt (row i) (b i) 0)
    (hfeas : ∀ i, row i 0 ≤ 0)
    (hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, row i t ≤ 0) → gain t ≤ gain 0)
    (ha : 0 < a) (hb : ∀ i, row i 0 = 0 → b i < 0) : False := by
  have hgain := eventually_decreases hGain.neg (neg_lt_zero.mpr ha)
  have hrows (i : ι) : ∀ᶠ t in 𝓝[>] (0 : ℝ), row i t ≤ 0 := by
    rcases lt_or_eq_of_le (hfeas i) with hslack | hactive
    · have h := (hrow i).continuousAt.tendsto.eventually (eventually_lt_nhds hslack)
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
    · exact (eventually_decreases (hrow i) (hb i hactive)).mono fun t ht => ht.le.trans (hfeas i)
  obtain ⟨t, ht, hopt, hdecr⟩ := ((Filter.eventually_all.mpr hrows).and (hmax.and hgain)).exists
  have hup : gain 0 < gain t := neg_lt_neg_iff.mp hdecr
  exact (not_lt_of_ge (hopt ht)) hup

/-- A locally sufficient model on the original physical vertices at a global minimum
supplies multipliers on exactly its tight rods. The objective is the inverse radius.
Independent labels may correspond to coincident physical positions. -/
theorem multipliers_at_minimum {n d : ℕ} {ι : Type*} [Fintype ι]
    (Q : ℝ) (hQ : 0 < Q) (hopt : optimalRadius n = Q⁻¹)
    (objective : Fin d → ℝ) (grad : ι → Fin d → ℝ) (initial : ι → ℝ)
    (feas : ∀ i, initial i ≤ 0)
    (gain : StrongDual ℝ (Fin d → ℝ) → ℝ → ℝ)
    (rows : StrongDual ℝ (Fin d → ℝ) → ι → ℝ → ℝ)
    (gain_zero : ∀ v, gain v 0 = Q) (rows_zero : ∀ v i, rows v i 0 = initial i)
    (gain_diff : ∀ v, HasDerivAt (gain v) (v objective) 0)
    (rows_diff : ∀ v i, HasDerivAt (rows v i) (v (grad i)) 0)
    (sufficient : ∀ v, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i, rows v i t ≤ 0) → feasible n (gain v t)⁻¹)
    (shrink : StrongDual ℝ (Fin d → ℝ)) (shrink_gain : shrink objective = -Q)
    (shrink_rows : ∀ i, initial i = 0 → shrink (grad i) = -2) :
    ∃ weights : {i : ι // initial i = 0} → ℝ,
      (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i • grad i.val) = objective ∧
      ∑ i, weights i = Q/2 := by
  classical
  let g := fun i : {i : ι // initial i = 0} => grad i.val
  have no_ascent (v : StrongDual ℝ (Fin d → ℝ)) (hobj : 0 < v objective)
      (htight : ∀ i, v (g i) < 0) : False := by
    have hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, rows v i t ≤ 0) → gain v t ≤ gain v 0 := by
      filter_upwards [sufficient v] with t ht
      intro hrow
      rw [gain_zero]
      by_contra! himproves
      have hbound : optimalRadius n ≤ (gain v t)⁻¹ := csInf_le (feasible_bddBelow n) (ht hrow)
      rw [hopt] at hbound
      exact (not_lt_of_ge hbound) ((inv_lt_inv₀ (hQ.trans himproves) hQ).2 himproves)
    exact no_ascent_of_local_max (gain v) (rows v) _ _ (gain_diff v) (rows_diff v)
      (fun i => (rows_zero v i).trans_le (feas i)) hmax hobj
      (fun i hi => htight ⟨i, (rows_zero v i).symm.trans hi⟩)
  obtain ⟨w,hpos,hbal,hmass⟩ := normalized_multipliers objective g no_ascent shrink
    (fun i => shrink_rows i.val i.property)
  exact ⟨w,hpos,hbal,by simpa [shrink_gain] using hmass⟩

/-- Two positive equal-length balanced legs have equal weights and antipodal endpoints. -/
theorem two_leg_midpoint {u v w : Point} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : sqDist w u = 1) (hv : sqDist w v = 1)
    (hx : a*(w.1-u.1)+b*(w.1-v.1)=0) (hy : a*(w.2-u.2)+b*(w.2-v.2)=0) :
    a=b ∧ 2*w.1=u.1+v.1 ∧ 2*w.2=u.2+v.2 := by
  have hx' : a*(w.1-u.1) = -(b*(w.1-v.1)) := by linarith
  have hy' : a*(w.2-u.2) = -(b*(w.2-v.2)) := by linarith
  have hh : a^2 * sqDist w u = b^2 * sqDist w v := by
    dsimp [sqDist]
    nlinarith only [congrArg (fun t : ℝ => t^2) hx', congrArg (fun t : ℝ => t^2) hy']
  rw [hu,hv,mul_one,mul_one] at hh
  have he : a=b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
    · exact h
    · linarith
  subst b
  refine ⟨rfl, ?_, ?_⟩
  · have h : a*(2*w.1-u.1-v.1)=0 := by linarith only [hx]
    linarith [(mul_eq_zero.mp h).resolve_left ha.ne']
  · have h : a*(2*w.2-u.2-v.2)=0 := by linarith only [hy]
    linarith [(mul_eq_zero.mp h).resolve_left ha.ne']

/-- A positive-weight face cannot coincide with an anchor strictly beyond every incident
center's radial projection. Dotting the face balance with the anchor proves this locally. -/
theorem no_face_load_at_anchor {ι : Type*} [Fintype ι] (q : Point) (c : ι → Point)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hin : ∀ i, 0 < dot q (vsub q (c i)))
    (hx : ∑ i, w i * (q.1-(c i).1)=0) (hy : ∑ i, w i*(q.2-(c i).2)=0) :
    ∀ i, w i = 0 := by
  classical
  have hs : ∑ i, w i * dot q (vsub q (c i)) = 0 := by
    calc
      _ = ∑ i, (q.1*(w i*(q.1-(c i).1)) + q.2*(w i*(q.2-(c i).2))) :=
        Finset.sum_congr rfl fun i _ => by dsimp [dot,vsub]; ring
      _ = 0 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]; ring
  intro i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hw j) (hin j).le)
    (Finset.mem_univ i)
  rw [hs] at hi
  by_contra hn
  exact (not_lt_of_ge hi) (mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hn)) (hin i))

end
end DiskCovering.N30.Lower.Classification.FaceResolvedCoverStress
