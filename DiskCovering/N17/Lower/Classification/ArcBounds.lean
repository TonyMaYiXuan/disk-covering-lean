module

public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Radial.RadialArcCapacity
meta import DiskCovering.Geometry.Radial.RadialArcCapacity

@[expose] public section

/-! The structural radius and boundary-arc cap of the actual N17 proof.

The numerical gate below proves a real sine inequality through the shared
Taylor checker.  The boundary-count theorem consumes the actual cyclic
Voronoi arcs supplied by `RadialBoundaryCycle`; it does not count a grid or
assume that a proposed list of arcs covers the circle.
-/

namespace DiskCovering.N17.Lower.Classification

open Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity

noncomputable def structuralUpper : ℝ := 14927 / 50000
noncomputable def arcTurnCap : ℝ := 193 / 2000

theorem structuralUpper_pos : 0 < structuralUpper := by
  norm_num [structuralUpper]

theorem structuralUpper_lt_half : structuralUpper < 1 / 2 := by
  norm_num [structuralUpper]

theorem structuralUpper_lt_third : structuralUpper < 1 / 3 := by
  norm_num [structuralUpper]

/-- `193/4000` turns is the angle `pi * (193/2000)`.  The interval is
strictly above `14927/50000`, including the outward Taylor/π error. -/
private theorem actual_boundary_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (193 / 4000)
      (2985411 / 10000000) (2985412 / 10000000) = true := by
  native_decide

theorem structuralUpper_lt_sin_arcTurnCap :
    structuralUpper < Real.sin (Real.pi * arcTurnCap) := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound (193 / 4000)
    (2985411 / 10000000) (2985412 / 10000000)
    actual_boundary_sine_check).1
  have harg :
      2 * Real.pi * ((193 / 4000 : ℚ) : ℝ) = Real.pi * arcTurnCap := by
    norm_num [arcTurnCap]
    ring
  rw [harg] at hs
  have hgap : structuralUpper < ((2985411 / 10000000 : ℚ) : ℝ) := by
    norm_num [structuralUpper]
  exact hgap.trans_le hs

theorem arcsin_lt_arc_cap {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hupper : ρ ≤ structuralUpper) :
    Real.arcsin ρ < Real.pi * arcTurnCap := by
  have hdom : ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    have hu := structuralUpper_lt_half
    constructor <;> linarith
  have hangle : Real.pi * arcTurnCap ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    norm_num [arcTurnCap]
    constructor <;> linarith [Real.pi_pos]
  exact (Real.arcsin_lt_iff_lt_sin hdom hangle).2
    (hupper.trans_lt structuralUpper_lt_sin_arcTurnCap)

theorem ten_arcsin_lt_pi {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hupper : ρ ≤ structuralUpper) : 10 * Real.arcsin ρ < Real.pi := by
  have h := arcsin_lt_arc_cap hρ hupper
  norm_num [arcTurnCap] at h
  linarith [Real.pi_pos]

/-- Every actual responsibility arc lies in the exact cap used by all
three accepted N17 structural branches. -/
theorem boundary_arc_lt_cap {n : ℕ} {centers : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover centers ρ) (hupper : ρ ≤ structuralUpper)
    (C : BoundaryCycle centers) (i : Fin C.count) :
    C.turns i.succ - C.turns i.castSucc < arcTurnCap := by
  have hhalf := hupper.trans_lt structuralUpper_lt_half
  have hleft := C.halfArc_le_arcsin h hhalf i
  have hright := arcsin_lt_arc_cap h.covering.1 hupper
  have hlt : Real.pi * (C.turns i.succ - C.turns i.castSucc) <
      Real.pi * arcTurnCap := hleft.trans_lt hright
  by_contra hbad
  have hdiff : 0 ≤ (C.turns i.succ - C.turns i.castSucc) - arcTurnCap :=
    sub_nonneg.mpr (le_of_not_gt hbad)
  have hprod := mul_nonneg Real.pi_pos.le hdiff
  nlinarith only [hlt, hprod]

/-- Eleven genuine, distinct boundary owners, with no private-point or
irreducible-subcover premise. -/
theorem boundary_count_ge_eleven {n : ℕ} {centers : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover centers ρ) (hupper : ρ ≤ structuralUpper)
    (C : BoundaryCycle centers) : 11 ≤ C.count := by
  have h := boundary_count_gt C h
    (hupper.trans_lt structuralUpper_lt_half) 10
    (ten_arcsin_lt_pi h.covering.1 hupper)
  omega

/-- The integer consequence of the three *geometric* small-cycle
exclusions.  Those exclusions remain explicit: this lemma neither obtains
them from a cover nor assumes a Hamiltonian inner boundary. -/
theorem three_branch_counts {B I : ℕ}
    (hcount : B + I = 17) (hB : 11 ≤ B) (hthree : 4 ≤ I)
    (hfour : B ≤ 12 → 5 ≤ I) (hfive : B ≤ 11 → 6 ≤ I) :
    (B = 11 ∧ I = 6) ∨ (B = 12 ∧ I = 5) ∨ (B = 13 ∧ I = 4) := by
  by_cases hB11 : B ≤ 11
  · have hI := hfive hB11
    omega
  · by_cases hB12 : B ≤ 12
    · have hI := hfour hB12
      omega
    · omega

end DiskCovering.N17.Lower.Classification
