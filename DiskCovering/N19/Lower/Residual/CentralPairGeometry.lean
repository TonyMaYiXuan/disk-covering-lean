module

public import DiskCovering.N19.Lower.Residual.CappedConcavity
public import DiskCovering.N19.Lower.Residual.RawCapacity
public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-!
The actual two-center geometry behind central H.  Three physical rods
`|w₁-u|≤1`, `|w₂-v|≤1`, `|w₁-w₂|≤2` give the exact source Q bound.
The maximization proof includes both the free and the capped maximizer.
No Gram relaxation or independent capacity variable is used here.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralPairGeometry
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_nonneg vsub)

open DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile
noncomputable section

def mid (p q : Point) : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
def halfDiff (p q : Point) : Point := ((p.1 - q.1) / 2, (p.2 - q.2) / 2)

def freeQ (m h : ℝ) : ℝ := (Real.sqrt (m ^ 2 + h ^ 2) + 1) ^ 2
def capQ (m h : ℝ) : ℝ := 1 + (m + Real.sqrt (2 * h - h ^ 2)) ^ 2
def sigma (m h : ℝ) : ℝ := min 1 (h + h / Real.sqrt (m ^ 2 + h ^ 2))

/-- Exactly the univariate maximizer expression in central_h_interval.cpp. -/
def sourceQ (m h : ℝ) : ℝ :=
  m ^ 2 + 1 - h ^ 2 + 2 * sigma m h * h +
    2 * m * Real.sqrt (1 - (sigma m h - h) ^ 2)

private theorem unit_dot_bound {a b x y R : ℝ} (hR : 0 ≤ R)
    (hR2 : R ^ 2 = a ^ 2 + b ^ 2) (hunit : x ^ 2 + y ^ 2 = 1) :
    a * x + b * y ≤ R := by
  have hid : (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 =
      (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
  rw [hunit, mul_one, ← hR2] at hid
  nlinarith [sq_nonneg (a * y - b * x)]

theorem sourceQ_free {m h : ℝ} (hm : 0 ≤ m)
    (hfree : h + h / Real.sqrt (m ^ 2 + h ^ 2) ≤ 1) :
    sourceQ m h = freeQ m h := by
  let R := Real.sqrt (m ^ 2 + h ^ 2)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = m ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hR : R = 0
  · have hmz : m = 0 := by nlinarith [sq_nonneg h]
    have hhz : h = 0 := by nlinarith [sq_nonneg m]
    simp [hmz, hhz, sourceQ, sigma, freeQ]
  have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR)
  have hunit : (h / R) ^ 2 + (m / R) ^ 2 = 1 := by
    field_simp [hR]
    nlinarith [hR2]
  have hrad : 0 ≤ 1 - (h / R) ^ 2 := by nlinarith [sq_nonneg (m / R)]
  have hroot : Real.sqrt (1 - (h / R) ^ 2) = m / R := by
    have hs := Real.sq_sqrt hrad
    have hp := Real.sqrt_nonneg (1 - (h / R) ^ 2)
    have hd := div_nonneg hm hR0
    nlinarith
  have hsg : sigma m h = h + h / R := min_eq_right hfree
  rw [sourceQ, hsg]
  have he : h + h / R - h = h / R := by ring
  rw [he, hroot]
  change m ^ 2 + 1 - h ^ 2 + 2 * (h + h / R) * h + 2 * m * (m / R) =
    (R + 1) ^ 2
  calc
    _ = (m ^ 2 + h ^ 2) + 1 + 2 * (m ^ 2 + h ^ 2) / R := by ring
    _ = R ^ 2 + 1 + 2 * R := by
      rw [← hR2]
      field_simp [hR]
    _ = (R + 1) ^ 2 := by ring

theorem sourceQ_cap {m h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hcap : 1 ≤ h + h / Real.sqrt (m ^ 2 + h ^ 2)) :
    sourceQ m h = capQ m h := by
  have hrad : 0 ≤ 2 * h - h ^ 2 := by nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
  have hs := Real.sq_sqrt hrad
  have he : 1 - (1 - h) ^ 2 = 2 * h - h ^ 2 := by ring
  rw [sourceQ, sigma, min_eq_left hcap, he]
  unfold capQ
  nlinarith

/-- The capped branch really maximizes the one-variable rod budget. -/
private theorem cap_dot_bound {m h t : ℝ} (hm : 0 ≤ m)
    (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hcap : 1 < h + h / Real.sqrt (m ^ 2 + h ^ 2))
    (ht : t ≤ 1 - h) (hrad : 0 ≤ 1 - t ^ 2) :
    h * t + m * Real.sqrt (1 - t ^ 2) ≤
      h * (1 - h) + m * Real.sqrt (2 * h - h ^ 2) := by
  let R := Real.sqrt (m ^ 2 + h ^ 2)
  let K := Real.sqrt (2 * h - h ^ 2)
  let P := Real.sqrt (1 - t ^ 2)
  have hhpos : 0 < h := by
    by_contra hn
    have hz : h = 0 := le_antisymm (le_of_not_gt hn) hh.1
    norm_num [hz] at hcap
  have hR2 : R ^ 2 = m ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRpos : 0 < R := by nlinarith [sq_nonneg m]
  have hKrad : 0 < 2 * h - h ^ 2 := by
    nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
  have hKpos : 0 < K := Real.sqrt_pos.mpr hKrad
  have hK2 : K ^ 2 = 2 * h - h ^ 2 := Real.sq_sqrt hKrad.le
  have hP2 : P ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hrad
  have hcut : (1 - h) * R ≤ h := by
    have ht' : 1 - h < h / R := by linarith [hcap]
    exact ((lt_div_iff₀ hRpos).mp ht').le
  have hcutsq : ((1 - h) * R) ^ 2 ≤ h ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hh.2) hR0) hh.1).mpr hcut
  have hid : (h * K) ^ 2 - (m * (1 - h)) ^ 2 =
      h ^ 2 - ((1 - h) * R) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hK2, hR2]
    ring
  have hder : m * (1 - h) ≤ h * K := by
    apply (sq_le_sq₀ (mul_nonneg hm (sub_nonneg.mpr hh.2))
      (mul_nonneg hh.1 hKpos.le)).mp
    nlinarith
  have hunit : (1 - h) ^ 2 + K ^ 2 = 1 := by nlinarith
  have hdot : (1 - h) * t + K * P ≤ 1 :=
    unit_dot_bound (by norm_num) (by nlinarith [hunit]) (by nlinarith [hP2])
  have hleft := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hder)
  have hright := mul_le_mul_of_nonneg_left hdot hm
  have hscaled : K * (h * t + m * P) ≤ K * (h * (1 - h) + m * K) := by
    calc
      _ = (h * K - m * (1 - h)) * t + m * ((1 - h) * t + K * P) := by ring
      _ ≤ (h * K - m * (1 - h)) * (1 - h) + m := by linarith
      _ = K * h * (1 - h) + m * (1 - (1 - h) ^ 2) := by ring
      _ = K * h * (1 - h) + m * K ^ 2 := by
        rw [show 1 - (1 - h) ^ 2 = K ^ 2 by linarith [hunit]]
      _ = K * (h * (1 - h) + m * K) := by ring
  have hscaled' : (h * t + m * P) * K ≤ (h * (1 - h) + m * K) * K := by
    simpa only [mul_comm K] using hscaled
  exact (mul_le_mul_iff_left₀ hKpos).mp hscaled'

/-- Global maximization, including both endpoints and the branch seam. -/
theorem rod_budget_le_sourceQ {m h q : ℝ} (hm : 0 ≤ m)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    m ^ 2 + 1 - h ^ 2 + 2 * q * h +
      2 * m * Real.sqrt (1 - (q - h) ^ 2) ≤ sourceQ m h := by
  have hrad : 0 ≤ 1 - (q - h) ^ 2 := by
    have hleft : -1 ≤ q - h := by linarith [hh.2, hq.1]
    have hright : q - h ≤ 1 := by linarith [hh.1, hq.2]
    have hp : 0 ≤ (1 + (q - h)) * (1 - (q - h)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hP2 := Real.sq_sqrt hrad
  by_cases hfree : h + h / Real.sqrt (m ^ 2 + h ^ 2) ≤ 1
  · rw [sourceQ_free hm hfree, freeQ]
    have hR2 : (Real.sqrt (m ^ 2 + h ^ 2)) ^ 2 = m ^ 2 + h ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hdot := unit_dot_bound (Real.sqrt_nonneg (m ^ 2 + h ^ 2))
      (by nlinarith [hR2] : (Real.sqrt (m ^ 2 + h ^ 2)) ^ 2 = h ^ 2 + m ^ 2)
      (by nlinarith [hP2] : (q - h) ^ 2 + (Real.sqrt (1 - (q - h) ^ 2)) ^ 2 = 1)
    nlinarith
  · have hcap : 1 < h + h / Real.sqrt (m ^ 2 + h ^ 2) := lt_of_not_ge hfree
    rw [sourceQ_cap hh hcap.le, capQ]
    have hdot := cap_dot_bound hm hh hcap (by linarith [hq.2] : q - h ≤ 1 - h) hrad
    have hK2 : (Real.sqrt (2 * h - h ^ 2)) ^ 2 = 2 * h - h ^ 2 :=
      Real.sq_sqrt (by nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)])
    nlinarith

theorem sigma_bounds {m h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    h ≤ sigma m h ∧ sigma m h ≤ 1 := by
  refine ⟨le_min hh.2 ?_, min_le_left _ _⟩
  exact le_add_of_nonneg_right (div_nonneg hh.1 (Real.sqrt_nonneg _))

private theorem radicand_nonneg {h q : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc h 1) : 0 ≤ 1 - (q - h) ^ 2 := by
  have hl : 0 ≤ q - h := sub_nonneg.mpr hq.1
  have hu : q - h ≤ 1 := by linarith [hh.1, hq.2]
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]

private theorem budget_square (m h q : ℝ) (hrad : 0 ≤ 1 - (q - h) ^ 2) :
    m ^ 2 + 1 - h ^ 2 + 2 * q * h + 2 * m * Real.sqrt (1 - (q - h) ^ 2) =
      (m + Real.sqrt (1 - (q - h) ^ 2)) ^ 2 + q ^ 2 := by
  have hs := Real.sq_sqrt hrad
  nlinarith

theorem sourceQ_as_square {m h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    sourceQ m h =
      (m + Real.sqrt (1 - (sigma m h - h) ^ 2)) ^ 2 + (sigma m h) ^ 2 :=
  budget_square m h (sigma m h) (radicand_nonneg hh (sigma_bounds hh))

/-- The source range evaluator tightens Q using upper endpoints in m,h.
This theorem supplies the real semantics of that optimization. -/
theorem sourceQ_mono_m {m₁ m₂ h : ℝ} (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) : sourceQ m₁ h ≤ sourceQ m₂ h := by
  let q := sigma m₁ h
  have hqb := sigma_bounds (m := m₁) hh
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hh.1.trans hqb.1, hqb.2⟩
  have hsq : m₁ ^ 2 ≤ m₂ ^ 2 := (sq_le_sq₀ hm₁ (hm₁.trans hm)).mpr hm
  have hprod := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ Real.sqrt (1 - (q - h) ^ 2) by positivity)
  have hmax := rod_budget_le_sourceQ (hm₁.trans hm) hh hq
  change m₁ ^ 2 + 1 - h ^ 2 + 2 * q * h +
    2 * m₁ * Real.sqrt (1 - (q - h) ^ 2) ≤ sourceQ m₂ h
  nlinarith

theorem sourceQ_mono_h {m h₁ h₂ : ℝ} (hm : 0 ≤ m)
    (hh₁ : h₁ ∈ Set.Icc (0 : ℝ) 1) (hh₂ : h₂ ∈ Set.Icc (0 : ℝ) 1)
    (hh : h₁ ≤ h₂) : sourceQ m h₁ ≤ sourceQ m h₂ := by
  let q := sigma m h₁
  have hqb : q ∈ Set.Icc h₁ 1 := sigma_bounds hh₁
  have hq0 : 0 ≤ q := hh₁.1.trans hqb.1
  have hrad₁ := radicand_nonneg hh₁ hqb
  have hsource : sourceQ m h₁ = (m + Real.sqrt (1 - (q - h₁) ^ 2)) ^ 2 + q ^ 2 :=
    sourceQ_as_square hh₁
  by_cases hq : h₂ ≤ q
  · have hrad₂ := radicand_nonneg hh₂ ⟨hq, hqb.2⟩
    have hsq : (q - h₂) ^ 2 ≤ (q - h₁) ^ 2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hq) (sub_nonneg.mpr hqb.1)).mpr (by linarith)
    have hsqrt : Real.sqrt (1 - (q - h₁) ^ 2) ≤ Real.sqrt (1 - (q - h₂) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsum : (m + Real.sqrt (1 - (q - h₁) ^ 2)) ^ 2 ≤
        (m + Real.sqrt (1 - (q - h₂) ^ 2)) ^ 2 :=
      (sq_le_sq₀ (add_nonneg hm (Real.sqrt_nonneg _))
        (add_nonneg hm (Real.sqrt_nonneg _))).mpr (by linarith)
    calc
      _ = (m + Real.sqrt (1 - (q - h₁) ^ 2)) ^ 2 + q ^ 2 := hsource
      _ ≤ (m + Real.sqrt (1 - (q - h₂) ^ 2)) ^ 2 + q ^ 2 := by linarith [hsum]
      _ = m ^ 2 + 1 - h₂ ^ 2 + 2 * q * h₂ +
          2 * m * Real.sqrt (1 - (q - h₂) ^ 2) := (budget_square m h₂ q hrad₂).symm
      _ ≤ sourceQ m h₂ := rod_budget_le_sourceQ hm hh₂ ⟨hq0, hqb.2⟩
  · have hqh : q ≤ h₂ := (lt_of_not_ge hq).le
    have hsqrt : Real.sqrt (1 - (q - h₁) ^ 2) ≤ 1 := by
      have hs := Real.sqrt_le_sqrt (show 1 - (q - h₁) ^ 2 ≤ (1 : ℝ) by nlinarith [sq_nonneg (q - h₁)])
      simpa using hs
    have hsum : (m + Real.sqrt (1 - (q - h₁) ^ 2)) ^ 2 ≤ (m + 1) ^ 2 :=
      (sq_le_sq₀ (add_nonneg hm (Real.sqrt_nonneg _)) (by linarith)).mpr (by linarith)
    have hsq : q ^ 2 ≤ h₂ ^ 2 := (sq_le_sq₀ hq0 hh₂.1).mpr hqh
    calc
      _ = (m + Real.sqrt (1 - (q - h₁) ^ 2)) ^ 2 + q ^ 2 := hsource
      _ ≤ (m + 1) ^ 2 + h₂ ^ 2 := add_le_add hsum hsq
      _ = m ^ 2 + 1 - h₂ ^ 2 + 2 * h₂ * h₂ +
          2 * m * Real.sqrt (1 - (h₂ - h₂) ^ 2) := by
            simp only [sub_self]
            ring
      _ ≤ sourceQ m h₂ := rod_budget_le_sourceQ hm hh₂ hh₂

theorem sourceQ_mono {m₁ m₂ h₁ h₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂)
    (hh₁ : h₁ ∈ Set.Icc (0 : ℝ) 1) (hh₂ : h₂ ∈ Set.Icc (0 : ℝ) 1)
    (hh : h₁ ≤ h₂) : sourceQ m₁ h₁ ≤ sourceQ m₂ h₂ :=
  (sourceQ_mono_m hm₁ hm hh₁).trans (sourceQ_mono_h (hm₁.trans hm) hh₁ hh₂ hh)

theorem midpoint_norm_identity (p q : Point) :
    (sqNorm p + sqNorm q) / 2 = sqNorm (mid p q) + sqNorm (halfDiff p q) := by
  unfold mid halfDiff sqNorm
  ring

theorem halfDiff_norm_identity (p q : Point) :
    sqNorm (halfDiff p q) = sqDist p q / 4 := by
  unfold halfDiff sqNorm sqDist
  ring

theorem rod_parallelogram (u v w₁ w₂ : Point) :
    sqNorm (vsub (mid w₁ w₂) (mid u v)) +
      sqNorm (vsub (halfDiff w₁ w₂) (halfDiff u v)) =
        (sqDist w₁ u + sqDist w₂ v) / 2 := by
  unfold mid halfDiff vsub sqNorm sqDist
  ring

private theorem reverse_triangle_sq (p q : Point) :
    (length p - length q) ^ 2 ≤ sqNorm (vsub p q) := by
  have hd := dot_le_length_mul p q
  have hp := length_sq p
  have hq := length_sq q
  have he : sqNorm (vsub p q) = sqNorm p + sqNorm q - 2 * dot p q := by
    unfold sqNorm vsub dot
    ring
  rw [he, ← hp, ← hq]
  nlinarith

/-- The exact Q bound follows from the actual three rods and a central
chord of length at most two.  All four points remain in the real plane. -/
theorem actual_pair_sqNorm_bound (u v w₁ w₂ : Point)
    (h₁ : sqDist w₁ u ≤ 1) (h₂ : sqDist w₂ v ≤ 1)
    (hpair : sqDist w₁ w₂ ≤ 4) (hchord : sqDist u v ≤ 4) :
    sqNorm w₁ + sqNorm w₂ ≤
      2 * sourceQ (length (mid u v)) (length (halfDiff u v)) := by
  let a := mid u v
  let b := halfDiff u v
  let M := mid w₁ w₂
  let E := halfDiff w₁ w₂
  let m := length a
  let h := length b
  let q := length E
  have hm : 0 ≤ m := length_nonneg _
  have hh0 : 0 ≤ h := length_nonneg _
  have hq0 : 0 ≤ q := length_nonneg _
  have hh2 : h ^ 2 ≤ 1 := by
    rw [length_sq, halfDiff_norm_identity]
    linarith
  have hq2 : q ^ 2 ≤ 1 := by
    rw [length_sq, halfDiff_norm_identity]
    linarith
  have hh : h ∈ Set.Icc (0 : ℝ) 1 := ⟨hh0, by nlinarith⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, by nlinarith⟩
  have he := reverse_triangle_sq E b
  have hrods : sqNorm (vsub M a) + sqNorm (vsub E b) ≤ 1 := by
    dsimp [M, a, E, b]
    rw [rod_parallelogram]
    linarith
  have hnonneg := sqNorm_nonneg (vsub M a)
  have hrad : 0 ≤ 1 - (q - h) ^ 2 := by
    change (q - h) ^ 2 ≤ sqNorm (vsub E b) at he
    linarith
  let P := Real.sqrt (1 - (q - h) ^ 2)
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP2 : P ^ 2 = 1 - (q - h) ^ 2 := Real.sq_sqrt hrad
  have hd : length (vsub M a) ≤ P := by
    apply length_le_of_sq_le hP0
    linarith
  have htri := length_vsub_triangle M a (0, 0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at htri
  have hM : length M ≤ m + P := by linarith
  have hMsq : sqNorm M ≤ (m + P) ^ 2 := by
    rw [← length_sq]
    exact (sq_le_sq₀ (length_nonneg M) (add_nonneg hm hP0)).mpr hM
  have hE : sqNorm E = q ^ 2 := (length_sq E).symm
  have havg : (sqNorm w₁ + sqNorm w₂) / 2 ≤
      m ^ 2 + 1 - h ^ 2 + 2 * q * h + 2 * m * P := by
    have hid := midpoint_norm_identity w₁ w₂
    change (sqNorm w₁ + sqNorm w₂) / 2 = sqNorm M + sqNorm E at hid
    nlinarith [hP2]
  have hmax := rod_budget_le_sourceQ hm hh hq
  change m ^ 2 + 1 - h ^ 2 + 2 * q * h + 2 * m * P ≤ sourceQ m h at hmax
  change sqNorm w₁ + sqNorm w₂ ≤ 2 * sourceQ m h
  linarith

theorem actual_cap (w u : Point) (hrod : sqDist w u ≤ 1) :
    sqNorm w ≤ (length u + 1) ^ 2 := by
  have hd : length (vsub w u) ≤ 1 :=
    length_le_of_sq_le (by norm_num) (by simpa [sqNorm, vsub, sqDist] using hrod)
  have ht := length_vsub_triangle w u (0, 0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  rw [← length_sq]
  apply (sq_le_sq₀ (length_nonneg w) (by linarith [length_nonneg u])).mpr
  linarith

/-- Source H now bounds the actual pair of true capacities from rods. -/
theorem actual_pair_capacity_bound (u v w₁ w₂ : Point)
    (horder : length u ≤ length v)
    (h₁ : sqDist w₁ u ≤ 1) (h₂ : sqDist w₂ v ≤ 1)
    (hpair : sqDist w₁ w₂ ≤ 4) (hchord : sqDist u v ≤ 4)
    (hl₁ : lowerZ ≤ sqNorm w₁) (hl₂ : lowerZ ≤ sqNorm w₂) :
    capacity (sqNorm w₁) + capacity (sqNorm w₂) ≤
      DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H capacity
        (sourceQ (length (mid u v)) (length (halfDiff u v)))
        ((length u + 1) ^ 2) ((length v + 1) ^ 2) := by
  apply DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.two_resource_bound capacity_concave capacity_monotone hl₁ hl₂
  · exact (sq_le_sq₀ (by linarith [length_nonneg u])
      (by linarith [length_nonneg v])).mpr (by linarith)
  · exact actual_cap w₁ u h₁
  · exact actual_cap w₂ v h₂
  · exact actual_pair_sqNorm_bound u v w₁ w₂ h₁ h₂ hpair hchord

/-- The charged arcs are the original RawCircle responsibilities, with
the original face witnesses normalized by the unique N19 radius. -/
theorem raw_pair_capacity_bound {ρ : ℝ} (raw : Classification.Model.RawCircle ρ)
    (i j : Fin raw.k) (u v : Point) (horder : length u ≤ length v)
    (h₁ : sqDist (DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.normalizedWitness raw i) u ≤ 1)
    (h₂ : sqDist (DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.normalizedWitness raw j) v ≤ 1)
    (hpair : sqDist (DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.normalizedWitness raw i)
      (DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.normalizedWitness raw j) ≤ 4)
    (hchord : sqDist u v ≤ 4) :
    raw.arc (raw.supportOwner i) + raw.arc (raw.supportOwner j) ≤
      DiskCovering.N19.Lower.Residual.Hexagon.CappedConcavity.H capacity
        (sourceQ (length (mid u v)) (length (halfDiff u v)))
        ((length u + 1) ^ 2) ((length v + 1) ^ 2) := by
  have hi := DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.witness_capacity raw i
  have hj := DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.witness_capacity raw j
  exact (add_le_add hi.2 hj.2).trans
    (actual_pair_capacity_bound u v _ _ horder h₁ h₂ hpair hchord hi.1 hj.1)

end
end DiskCovering.N19.Lower.Residual.Hexagon.CentralPairGeometry
