module

public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic

@[expose] public section

/-!
The fixed-radius triangle capacity on its actual geometric branch.

The variables are dimensionless lengths.  For fixed d > 0 the physical
branch 1 < u, d² ≤ u²−1, u ≤ d+1 is exactly the closed interval
[sqrt(d²+1), d+1].  At its right endpoint the triangle is degenerate and
the square-root derivative denominator vanishes.  We use continuity there,
and genuine derivatives only where u < d+1.  No zero extension is used.
-/

namespace DiskCovering.Energy.Analytic.TriangleCapacity

noncomputable section

def cosine (u d : ℝ) : ℝ := (u ^ 2 + d ^ 2 - 1) / (2 * d * u)
def e (u d : ℝ) : ℝ := Real.arccos (cosine u d) / Real.pi
def b (u d : ℝ) : ℝ := u ^ 2 - d ^ 2 - 1
def delta (u d : ℝ) : ℝ := 4 * d ^ 2 - b u d ^ 2

def Physical (u d : ℝ) : Prop :=
  1 < u ∧ 0 < d ∧ d ^ 2 ≤ u ^ 2 - 1 ∧ u ≤ d + 1

def physicalDomain (d : ℝ) : Set ℝ := Set.Icc (Real.sqrt (d ^ 2 + 1)) (d + 1)

def eFirst (u d : ℝ) : ℝ :=
  -(b u d + 2) / (Real.pi * u * Real.sqrt (delta u d))

def curvatureNumerator (u d : ℝ) : ℝ :=
  8 * d ^ 4 + 8 * b u d * d ^ 2 + b u d ^ 3 + 6 * b u d ^ 2 + 4 * b u d

def eSecond (u d : ℝ) : ℝ :=
  -curvatureNumerator u d /
    (Real.pi * u ^ 2 * Real.sqrt (delta u d) ^ 3)

theorem lower_gt_one {d : ℝ} (hd : 0 < d) : 1 < Real.sqrt (d ^ 2 + 1) := by
  have hsq := Real.sq_sqrt (show 0 ≤ d ^ 2 + 1 by positivity)
  have hn := Real.sqrt_nonneg (d ^ 2 + 1)
  nlinarith [sq_pos_of_pos hd]

theorem lower_le_upper {d : ℝ} (hd : 0 < d) : Real.sqrt (d ^ 2 + 1) ≤ d + 1 := by
  have hsq := Real.sq_sqrt (show 0 ≤ d ^ 2 + 1 by positivity)
  have hn := Real.sqrt_nonneg (d ^ 2 + 1)
  nlinarith

theorem mem_physicalDomain_iff {u d : ℝ} (hd : 0 < d) :
    u ∈ physicalDomain d ↔ Physical u d := by
  have hsq := Real.sq_sqrt (show 0 ≤ d ^ 2 + 1 by positivity)
  have hn := Real.sqrt_nonneg (d ^ 2 + 1)
  constructor
  · intro hu
    have hu1 := (lower_gt_one hd).trans_le hu.1
    exact ⟨hu1, hd, by nlinarith [hu.1], hu.2⟩
  · rintro ⟨hu1, _, hb, hu⟩
    exact ⟨by nlinarith, hu⟩

theorem b_nonneg {u d : ℝ} (h : Physical u d) : 0 ≤ b u d := by
  dsimp [b]
  linarith [h.2.2.1]

theorem b_le_two_mul {u d : ℝ} (h : Physical u d) : b u d ≤ 2 * d := by
  have hp := mul_nonneg (sub_nonneg.mpr h.2.2.2)
    (show 0 ≤ d + 1 + u by linarith [h.1, h.2.1])
  dsimp [b]
  nlinarith

theorem b_lt_two_mul {u d : ℝ} (h : Physical u d) (hu : u < d + 1) :
    b u d < 2 * d := by
  have hp := mul_pos (sub_pos.mpr hu)
    (show 0 < d + 1 + u by linarith [h.1, h.2.1])
  dsimp [b]
  nlinarith

theorem delta_nonneg {u d : ℝ} (h : Physical u d) : 0 ≤ delta u d := by
  have hb := b_nonneg h
  have hb' := b_le_two_mul h
  have hp := mul_nonneg (sub_nonneg.mpr hb')
    (show 0 ≤ 2 * d + b u d by linarith [h.2.1])
  dsimp [delta]
  nlinarith

theorem delta_pos {u d : ℝ} (h : Physical u d) (hu : u < d + 1) :
    0 < delta u d := by
  have hb := b_nonneg h
  have hb' := b_lt_two_mul h hu
  have hp := mul_pos (sub_pos.mpr hb')
    (show 0 < 2 * d + b u d by linarith [h.2.1])
  dsimp [delta]
  nlinarith

theorem cosine_radicand {u d : ℝ} (hu : u ≠ 0) (hd : d ≠ 0) :
    1 - cosine u d ^ 2 = delta u d / (2 * d * u) ^ 2 := by
  unfold cosine delta b
  field_simp [hu, hd]; ring

theorem cosine_pos {u d : ℝ} (h : Physical u d) : 0 < cosine u d := by
  have hu : 0 < u := by linarith [h.1]
  have hd := h.2.1
  unfold cosine
  apply div_pos
  · nlinarith [h.1, sq_nonneg d]
  · positivity

theorem cosine_mem {u d : ℝ} (h : Physical u d) : cosine u d ∈ Set.Icc (0 : ℝ) 1 := by
  have hu : 0 < u := by linarith [h.1]
  have hd := h.2.1
  have hden : 0 < 2 * d * u := by positivity
  have hr := div_nonneg (delta_nonneg h) (sq_nonneg (2 * d * u))
  rw [← cosine_radicand hu.ne' h.2.1.ne'] at hr
  exact ⟨(cosine_pos h).le, by nlinarith [cosine_pos h]⟩

theorem cosine_mem_interior {u d : ℝ} (h : Physical u d) (hu : u < d + 1) :
    cosine u d ∈ Set.Ioo (0 : ℝ) 1 := by
  have hu0 : 0 < u := by linarith [h.1]
  have hd := h.2.1
  have hden : 0 < 2 * d * u := by positivity
  have hr := div_pos (delta_pos h hu) (sq_pos_of_pos hden)
  rw [← cosine_radicand hu0.ne' h.2.1.ne'] at hr
  exact ⟨cosine_pos h, by nlinarith [cosine_pos h]⟩

theorem root_normalize {u d : ℝ} (h : Physical u d) :
    Real.sqrt (1 - cosine u d ^ 2) = Real.sqrt (delta u d) / (2 * d * u) := by
  have hu : 0 < u := by linarith [h.1]
  have hd := h.2.1
  have hq := Real.sq_sqrt (delta_nonneg h)
  have hid : 1 - cosine u d ^ 2 =
      (Real.sqrt (delta u d) / (2 * d * u)) ^ 2 := by
    rw [div_pow, hq]
    exact cosine_radicand hu.ne' h.2.1.ne'
  rw [hid, Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (delta u d) / (2 * d * u))]

theorem hasDerivAt_cosine {u d : ℝ} (hu : u ≠ 0) (hd : d ≠ 0) :
    HasDerivAt (fun x => cosine x d) ((b u d + 2) / (2 * d * u ^ 2)) u := by
  have hn := (((hasDerivAt_id u).pow 2).add_const (d ^ 2)).sub_const 1
  have hd' := (hasDerivAt_id u).const_mul (2 * d)
  convert hn.div hd' (by dsimp; exact mul_ne_zero (mul_ne_zero (by norm_num) hd) hu)
    using 1 <;> try rfl
  dsimp [b]
  field_simp [hu, hd]; ring

theorem hasDerivAt_e {u d : ℝ} (h : Physical u d) (hu : u < d + 1) :
    HasDerivAt (fun x => e x d) (eFirst u d) u := by
  have hu0 : 0 < u := by linarith [h.1]
  have hc := cosine_mem_interior h hu
  have hq : 0 < Real.sqrt (delta u d) := Real.sqrt_pos.mpr (delta_pos h hu)
  have hcomp := ((Real.hasDerivAt_arccos (by linarith [hc.1] : cosine u d ≠ -1)
    (by linarith [hc.2] : cosine u d ≠ 1)).comp u
    (hasDerivAt_cosine hu0.ne' h.2.1.ne')).div_const Real.pi
  change HasDerivAt (fun x => e x d) _ u at hcomp
  apply hcomp.congr_deriv
  rw [root_normalize h]
  unfold eFirst
  field_simp [hu0.ne', h.2.1.ne', hq.ne', Real.pi_ne_zero]

theorem hasDerivAt_b (u d : ℝ) : HasDerivAt (fun x => b x d) (2 * u) u := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2 - d ^ 2 - 1) (2 * u) u := by
    convert (((hasDerivAt_id u).pow 2).sub_const (d ^ 2)).sub_const 1 using 1 <;> try rfl
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  exact h

theorem hasDerivAt_delta (u d : ℝ) :
    HasDerivAt (fun x => delta x d) (-4 * u * b u d) u := by
  convert ((hasDerivAt_b u d).pow 2).const_sub (4 * d ^ 2) using 1 <;> try rfl
  simp only [Nat.cast_ofNat]
  ring

theorem hasDerivAt_root {u d : ℝ} (h : Physical u d) (hu : u < d + 1) :
    HasDerivAt (fun x => Real.sqrt (delta x d))
      (-2 * u * b u d / Real.sqrt (delta u d)) u := by
  have hΔ := delta_pos h hu
  convert (hasDerivAt_delta u d).sqrt hΔ.ne' using 1
  have hq := (Real.sqrt_pos.mpr hΔ).ne'
  field_simp [hq]; ring

theorem curvature_identity (u d : ℝ) :
    (2 * u ^ 2 - b u d - 2) * delta u d +
      2 * u ^ 2 * b u d * (b u d + 2) = curvatureNumerator u d := by
  unfold curvatureNumerator delta b
  ring

theorem curvatureNumerator_pos {u d : ℝ} (h : Physical u d) :
    0 < curvatureNumerator u d := by
  have hb := b_nonneg h
  have hd := h.2.1
  unfold curvatureNumerator
  positivity

theorem hasDerivAt_eFirst {u d : ℝ} (h : Physical u d) (hu : u < d + 1) :
    HasDerivAt (fun x => eFirst x d) (eSecond u d) u := by
  let q := Real.sqrt (delta u d)
  have hu0 : 0 < u := by linarith [h.1]
  have hq : 0 < q := Real.sqrt_pos.mpr (delta_pos h hu)
  have hq2 : q ^ 2 = delta u d := Real.sq_sqrt (delta_nonneg h)
  have hroot := hasDerivAt_root h hu
  have hden := ((hasDerivAt_id u).mul hroot).const_mul Real.pi
  have hdenfun : (fun x => Real.pi * (x * Real.sqrt (delta x d))) =
      (fun x => Real.pi * x * Real.sqrt (delta x d)) := by
    funext x
    ring
  change HasDerivAt (fun x => Real.pi * (x * Real.sqrt (delta x d)))
    (Real.pi * (1 * q + u * (-2 * u * b u d / q))) u at hden
  rw [hdenfun] at hden
  have hdenval : Real.pi * (1 * q + u * (-2 * u * b u d / q)) =
      Real.pi * (q - 2 * u ^ 2 * b u d / q) := by ring
  have hden' := hden.congr_deriv hdenval
  have hnum := ((hasDerivAt_b u d).add_const 2).neg
  have hquot := hnum.div hden' (by
    change Real.pi * u * q ≠ 0
    positivity)
  change HasDerivAt (fun x => eFirst x d) _ u at hquot
  apply hquot.congr_deriv
  change ((-(2 * u)) * (Real.pi * u * q) -
      (-(b u d + 2)) * (Real.pi * (q - 2 * u ^ 2 * b u d / q))) /
      (Real.pi * u * q) ^ 2 = eSecond u d
  calc
    _ = -((2 * u ^ 2 - b u d - 2) * q ^ 2 +
        2 * u ^ 2 * b u d * (b u d + 2)) /
        (Real.pi * u ^ 2 * q ^ 3) := by
      field_simp [Real.pi_ne_zero, hu0.ne', hq.ne']; ring
    _ = eSecond u d := by rw [hq2, curvature_identity]; rfl

theorem eFirst_nonpos {u d : ℝ} (h : Physical u d) : eFirst u d ≤ 0 := by
  have hb := b_nonneg h
  have hu : 0 < u := by linarith [h.1]
  unfold eFirst
  apply div_nonpos_of_nonpos_of_nonneg (by linarith)
  positivity

theorem eSecond_nonpos {u d : ℝ} (h : Physical u d) : eSecond u d ≤ 0 := by
  have hN := curvatureNumerator_pos h
  unfold eSecond
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem continuousOn_e {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun u => e u d) (physicalDomain d) := by
  have hn : Continuous (fun u : ℝ => u ^ 2 + d ^ 2 - 1) := by fun_prop
  have hden : Continuous (fun u : ℝ => 2 * d * u) := by fun_prop
  have hc : ContinuousOn (fun u => cosine u d) (physicalDomain d) := by
    apply hn.continuousOn.div hden.continuousOn
    intro u hu
    have hphys := (mem_physicalDomain_iff hd).mp hu
    have hu0 : 0 < u := by linarith [hphys.1]
    positivity
  exact (Real.continuous_arccos.comp_continuousOn hc).div_const Real.pi

theorem e_antitoneOn {d : ℝ} (hd : 0 < d) :
    AntitoneOn (fun u => e u d) (physicalDomain d) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (continuousOn_e hd) (f' := fun u => eFirst u d)
  · intro u hu
    have hu' : u ∈ Set.Ioo (Real.sqrt (d ^ 2 + 1)) (d + 1) := by
      simpa only [physicalDomain, interior_Icc] using hu
    exact (hasDerivAt_e ((mem_physicalDomain_iff hd).mp
      ⟨hu'.1.le, hu'.2.le⟩) hu'.2).hasDerivWithinAt
  · intro u hu
    exact eFirst_nonpos ((mem_physicalDomain_iff hd).mp (interior_subset hu))

theorem e_concaveOn {d : ℝ} (hd : 0 < d) :
    ConcaveOn ℝ (physicalDomain d) (fun u => e u d) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuousOn_e hd) (f' := fun u => eFirst u d) (f'' := fun u => eSecond u d)
  · intro u hu
    have hu' : u ∈ Set.Ioo (Real.sqrt (d ^ 2 + 1)) (d + 1) := by
      simpa only [physicalDomain, interior_Icc] using hu
    exact (hasDerivAt_e ((mem_physicalDomain_iff hd).mp
      ⟨hu'.1.le, hu'.2.le⟩) hu'.2).hasDerivWithinAt
  · intro u hu
    have hu' : u ∈ Set.Ioo (Real.sqrt (d ^ 2 + 1)) (d + 1) := by
      simpa only [physicalDomain, interior_Icc] using hu
    exact (hasDerivAt_eFirst ((mem_physicalDomain_iff hd).mp
      ⟨hu'.1.le, hu'.2.le⟩) hu'.2).hasDerivWithinAt
  · intro u hu
    exact eSecond_nonpos ((mem_physicalDomain_iff hd).mp (interior_subset hu))

theorem e_le_tangent {u u₀ d : ℝ}
    (h : Physical u d) (h₀ : Physical u₀ d) (hu₀ : u₀ < d + 1) :
    e u d ≤ e u₀ d + eFirst u₀ d * (u - u₀) := by
  have hconc : ConcaveOn ℝ (physicalDomain d) (fun x : ℝ => e x d) :=
    e_concaveOn h.2.1
  have hmem₀ : u₀ ∈ physicalDomain d := (mem_physicalDomain_iff h.2.1).mpr h₀
  have hmem : u ∈ physicalDomain d := (mem_physicalDomain_iff h.2.1).mpr h
  have hderiv : HasDerivAt (fun x : ℝ => e x d) (eFirst u₀ d) u₀ :=
    hasDerivAt_e h₀ hu₀
  exact DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent
    (f := fun x : ℝ => e x d) (S := physicalDomain d) (a := u₀) (x := u)
    (d := eFirst u₀ d) hconc hmem₀ hmem hderiv

/-- Composition on a real convex domain.  Its range must stay on the
physical triangle branch; no statement is made about a zero extension. -/
theorem comp_convex {S : Set ℝ} {g : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hg : ConvexOn ℝ S g)
    (hphysical : ∀ x ∈ S, Physical (g x) d) :
    ConcaveOn ℝ S (fun x => e (g x) d) := by
  refine ⟨hg.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hconc := (e_concaveOn hd).2
    ((mem_physicalDomain_iff hd).mpr (hphysical x hx))
    ((mem_physicalDomain_iff hd).mpr (hphysical y hy)) ha hb hab
  have hconv := hg.2 hx hy ha hb hab
  have hmix : a • g x + b • g y ∈ physicalDomain d :=
    (convex_Icc _ _) ((mem_physicalDomain_iff hd).mpr (hphysical x hx))
      ((mem_physicalDomain_iff hd).mpr (hphysical y hy)) ha hb hab
  have harg := (mem_physicalDomain_iff hd).mpr
    (hphysical (a • x + b • y) (hg.1 hx hy ha hb hab))
  exact hconc.trans ((e_antitoneOn hd) harg hmix hconv)


end
end DiskCovering.Energy.Analytic.TriangleCapacity
