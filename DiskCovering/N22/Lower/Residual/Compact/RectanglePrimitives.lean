module

public import DiskCovering.N22.Lower.Residual.RadialFootprint
public import DiskCovering.N22.Lower.Residual.MarkedCalculus

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
open Geometry.Basic (length)

open Exact.Interval DiskCovering.N22.Lower.Residual.RadialCalculus DiskCovering.N22.Lower.Residual.MarkedCalculus DiskCovering.N22.Lower.Residual.BallEndpoint

def sine (a : ℚ) : Bounds :=
  ⟨(Exact.Interval.RationalTrig.sinTurnBounds (a / 2)).1, (Exact.Interval.RationalTrig.sinTurnBounds (a / 2)).2⟩
def cosine (a : ℚ) : Bounds :=
  ⟨(Exact.Interval.RationalTrig.cosTurnBounds (a / 2)).1, (Exact.Interval.RationalTrig.cosTurnBounds (a / 2)).2⟩

theorem sine_sound (a : ℚ) (ha : 0 ≤ a ∧ a ≤ 2) :
    Contains (sine a) (Real.sin (Real.pi * (a : ℝ))) := by
  have hh := Exact.Interval.RationalTrig.sinTurn_enclosed (a / 2) (by constructor <;> linarith)
  have heq : 2 * Real.pi * ((a / 2 : ℚ) : ℝ) = Real.pi * (a : ℝ) := by push_cast; ring
  simpa only [Contains, sine, heq] using hh

theorem cosine_sound (a : ℚ) (ha : 0 ≤ a ∧ a ≤ 2) :
    Contains (cosine a) (Real.cos (Real.pi * (a : ℝ))) := by
  have hh := Exact.Interval.RationalTrig.cosTurn_enclosed (a / 2) (by constructor <;> linarith)
  have heq : 2 * Real.pi * ((a / 2 : ℚ) : ℝ) = Real.pi * (a : ℝ) := by push_cast; ring
  simpa only [Contains, cosine, heq] using hh

theorem acos_upper {a : ℚ} {x : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hc : ((cosine a).hi : ℝ) ≤ x) : Real.arccos x / Real.pi ≤ (a : ℝ) := by
  have hs := (cosine_sound a ⟨ha.1, by linarith [ha.2]⟩).2.trans hc
  have h := Real.arccos_le_arccos hs
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2
  rw [Real.arccos_cos (by positivity : 0 ≤ Real.pi * (a : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi * (a : ℝ) ≤ Real.pi)] at h
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith

theorem asin_upper {a : ℚ} {x : ℝ} (ha : 0 ≤ a ∧ a ≤ 1 / 2)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hs : x ≤ ((sine a).lo : ℝ)) :
    Real.arcsin x / Real.pi ≤ (a : ℝ) := by
  have hsin := hs.trans (sine_sound a ⟨ha.1, by linarith [ha.2]⟩).1
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) ≤ 1 / 2 := by
    have hh := Rat.cast_le (K := ℝ).mpr ha.2
    norm_num at hh ⊢
    exact hh
  have hangle : Real.pi * (a : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have h := (Real.arcsin_le_iff_le_sin hx hangle).mpr hsin
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith

structure RadialLower where
  rootUpper : ℚ
  lower : ℚ

def radialCheck (a : ℚ) (c : RadialLower) : Bool := decide
  (0 ≤ a ∧ a ≤ 1 ∧
    CheckSqrt
      (subBounds (pointBounds (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU ^ 2))
        (mulBounds (sine a) (sine a))) ⟨0, c.rootUpper⟩ ∧
    c.lower ≤ ((cosine a).lo - c.rootUpper) / DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU)

theorem radialCheck_sound_at (a : ℚ) (c : RadialLower) (hc : radialCheck a c = true) :
    (c.lower : ℝ) ≤ radial U (a : ℝ) := by
  unfold radialCheck at hc
  have hh : 0 ≤ a ∧ a ≤ 1 ∧
      CheckSqrt (subBounds (pointBounds (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU ^ 2))
        (mulBounds (sine a) (sine a))) ⟨0, c.rootUpper⟩ ∧
      c.lower ≤ ((cosine a).lo - c.rootUpper) / DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU :=
    of_decide_eq_true hc
  have hs := sine_sound a ⟨hh.1, by linarith [hh.2.1]⟩
  have hcos := cosine_sound a ⟨hh.1, by linarith [hh.2.1]⟩
  have hu : Contains (pointBounds (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU ^ 2)) (U ^ 2) := by
    have hcast : (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU : ℝ) = U := by
      norm_num [DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU, U]
    rw [← hcast, ← Rat.cast_pow]
    exact pointBounds_contains _
  have hrad : Contains
      (subBounds (pointBounds (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU ^ 2))
        (mulBounds (sine a) (sine a))) (U ^ 2 - Real.sin (Real.pi * (a : ℝ)) ^ 2) := by
    simpa only [pow_two] using subBounds_contains hu (mulBounds_contains hs hs)
  have hroot := (Exact.Interval.sqrt hh.2.2.1 hrad).2
  have hnum : (c.lower : ℝ) ≤ (((cosine a).lo : ℝ) - c.rootUpper) / U := by
    have h := hh.2.2.2
    have h' : (c.lower : ℝ) ≤ (((cosine a).lo : ℝ) - c.rootUpper) /
        (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU : ℝ) := by exact_mod_cast h
    simpa [DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalU, U] using h'
  unfold radial
  have hU : 0 < U := by norm_num [U]
  apply hnum.trans
  apply div_le_div_of_nonneg_right _ hU.le
  unfold Energy.SupportCapacity.outerRadius Energy.SupportCapacity.radialRoot
  exact sub_le_sub hcos.1 hroot

theorem radialCheck_sound_after (lo : ℚ) (c : RadialLower)
    (hc : radialCheck lo c = true) {a : ℝ}
    (ha : a ∈ physical U) (hlo : (lo : ℝ) ≤ a) : (c.lower : ℝ) ≤ radial U a := by
  have checked := hc
  unfold radialCheck at checked
  have hh := of_decide_eq_true checked
  have hlo0 : (0 : ℝ) ≤ lo := by exact_mod_cast hh.1
  have hphys : (lo : ℝ) ∈ physical U := ⟨hlo0, hlo.trans ha.2⟩
  exact (radialCheck_sound_at lo c hc).trans
    (radial_monotoneOn (r := U) (by norm_num [U]) (by norm_num [U]) hphys ha hlo)

structure BallCap where
  useSine : Bool
  upper : ℚ

def ballCheck (R b D : ℚ) (c : BallCap) : Bool := decide
  (0 ≤ b ∧ b < R ∧ 0 ≤ c.upper ∧ c.upper ≤ 1 / 2 ∧
    if c.useSine then b ≤ R * (sine c.upper).lo
    else D < R - b ∨
      (0 < D ∧ D ^ 2 ≤ R ^ 2 - b ^ 2 ∧
        (cosine c.upper).hi ≤ (R ^ 2 + D ^ 2 - b ^ 2) / (2 * R * D)))

theorem ballCheck_sound (R b D : ℚ) (c : BallCap) (hc : ballCheck R b D c = true)
    {w y : Point} (hw : (R : ℝ) ≤ length w) (hy : 0 < length y)
    (hD : c.useSine = false → length y ≤ (D : ℝ))
    (hcontact : sqDist w y ≤ (b : ℝ) ^ 2) :
    Geometry.Basic.VectorAngle.angle w y / Real.pi ≤ (c.upper : ℝ) := by
  unfold ballCheck at hc
  have hh := of_decide_eq_true hc
  rcases hh with ⟨hb, hR, hu0, hu1, hcap⟩
  have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hRR : (b : ℝ) < R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hu0R : (0 : ℝ) ≤ c.upper := by exact_mod_cast hu0
  have hu1R : (c.upper : ℝ) ≤ 1 / 2 := by
    have hh := Rat.cast_le (K := ℝ).mpr hu1
    norm_num at hh ⊢
    exact hh
  have htheta : 0 ≤ Real.pi * (c.upper : ℝ) ∧
      Real.pi * (c.upper : ℝ) ≤ Real.pi / 2 := by
    constructor <;> nlinarith [Real.pi_pos]
  have hangle : Geometry.Basic.VectorAngle.angle w y ≤ Real.pi * (c.upper : ℝ) := by
    cases hm : c.useSine
    · simp only [hm, Bool.false_eq_true, ite_false] at hcap
      rcases hcap with hempty | ⟨hD0, hsat, hcos⟩
      · have hemptyR : (D : ℝ) < (R : ℝ) - b := by exact_mod_cast hempty
        have hlower := endpoint_radius_lower hbR hw hcontact
        have hupper := hD hm
        linarith
      · have hsatR : (D : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 - (b : ℝ) ^ 2 := by exact_mod_cast hsat
        have hcosR : ((cosine c.upper).hi : ℝ) ≤ cosLaw (R : ℝ) b D := by
          unfold cosLaw
          exact_mod_cast hcos
        have hcosReal := (cosine_sound c.upper ⟨hu0, by linarith⟩).2.trans hcosR
        exact endpoint_angle_le_cosine hR0 hw hy (hD hm) hcontact hsatR
          ⟨htheta.1, by linarith [Real.pi_pos]⟩ hcosReal
    · simp only [hm, ite_true] at hcap
      have hbound : (b : ℝ) ≤ (R : ℝ) * ((sine c.upper).lo : ℝ) := by exact_mod_cast hcap
      have hs := mul_le_mul_of_nonneg_left
        (sine_sound c.upper ⟨hu0, by linarith⟩).1 hR0.le
      exact endpoint_angle_le_sine hbR hRR hw hy hcontact htheta (hbound.trans hs)
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith

/-- Consecutive closed intervals cover the whole range between the first
and last cut.  The proof uses the first cut above the actual point. -/
theorem finite_mesh_cover {n : ℕ} (hn : 0 < n) (cut : Fin (n + 1) → ℝ)
    {x : ℝ} (hfirst : cut 0 ≤ x) (hlast : x ≤ cut (Fin.last n)) :
    ∃ i : Fin n, cut i.castSucc ≤ x ∧ x ≤ cut i.succ := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x ≤ cut i.succ)
  have hS : S.Nonempty := by
    let i : Fin n := ⟨n - 1, by omega⟩
    refine ⟨i, ?_⟩
    have hi : i.succ = Fin.last n := by apply Fin.ext; dsimp [i]; omega
    simp [S, hi, hlast]
  let i := S.min' hS
  have hiS : i ∈ S := Finset.min'_mem S hS
  have hupper : x ≤ cut i.succ := (Finset.mem_filter.mp hiS).2
  refine ⟨i, ?_, hupper⟩
  by_cases hi0 : i.val = 0
  · have hi : i.castSucc = (0 : Fin (n + 1)) := Fin.ext hi0
    simpa only [hi] using hfirst
  · by_contra hbad
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hji : j.succ = i.castSucc := by apply Fin.ext; dsimp [j]; omega
    have hjS : j ∈ S := by simp [S, hji, (lt_of_not_ge hbad).le]
    have hmin : i ≤ j := Finset.min'_le S j hjS
    have hval : i.val ≤ j.val := hmin
    dsimp [j] at hval
    omega

end DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
