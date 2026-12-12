module

public import DiskCovering.N5.Lower.Geometry.Boundary
public import DiskCovering.N5.Lower.Energy.Convexity
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
import Mathlib.Tactic

@[expose] public section

/-! Lift the actual Voronoi boundary cycle to a periodic sequence of angles.
Start the lift at the first owner of the middle face, so its three owners
have indices 0, 2, 4. All rod bounds retain the same smaller cover radius. -/

namespace DiskCovering.N5.Lower.Geometry
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency
open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Wheel.RelativeBoundaryAngle

noncomputable section

/-- Actual distances supplied by a five-disk cover with radius `σ`. -/
structure RodConfiguration (σ R : ℝ) where
  angle : Fin 5 → ℝ
  admissible : DiskCovering.N5.Lower.Energy.EnergyConvexity.Admissible (2 * Real.arcsin R) angle
  c₀ : Point
  c₂ : Point
  c₄ : Point
  hub : Point
  right_first : sqDist (unitPoint (angle 0)) c₀ ≤ σ ^ 2
  right_second : sqDist (unitPoint (angle 1)) c₀ ≤ σ ^ 2
  right_hub : sqDist hub c₀ ≤ σ ^ 2
  left_first : sqDist (unitPoint (angle 2)) c₂ ≤ σ ^ 2
  left_second : sqDist (unitPoint (angle 3)) c₂ ≤ σ ^ 2
  left_hub : sqDist hub c₂ ≤ σ ^ 2
  bottom_first : sqDist (unitPoint (angle 4)) c₄ ≤ σ ^ 2
  bottom_second : sqDist (unitPoint (angle 0)) c₄ ≤ σ ^ 2
  bottom_hub : sqDist hub c₄ ≤ σ ^ 2
  ear_first : sqDist (unitPoint (angle 1)) (unitPoint (angle 2)) ≤ 4 * σ ^ 2
  ear_second : sqDist (unitPoint (angle 3)) (unitPoint (angle 4)) ≤ 4 * σ ^ 2

private def cycleIndex {c : Fin 5 → Point} (C : BoundaryCycle c) (hcount : C.count = 5)
    (k : ℕ) : Fin C.count :=
  Fin.cast hcount.symm ⟨k % 5, by omega⟩

private def cycleTurn {c : Fin 5 → Point} (C : BoundaryCycle c) (hcount : C.count = 5)
    (k : ℕ) : ℝ :=
  C.turns (cycleIndex C hcount k).castSucc + ((k / 5 : ℕ) : ℝ)

private theorem cycleTurn_add_five {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (k : ℕ) :
    cycleTurn C hcount (k + 5) = cycleTurn C hcount k + 1 := by
  have hidx : cycleIndex C hcount (k + 5) = cycleIndex C hcount k :=
    Fin.ext (show (k + 5) % 5 = k % 5 by omega)
  unfold cycleTurn
  rw [hidx, show (k + 5) / 5 = k / 5 + 1 by omega]
  push_cast
  ring

private theorem cycleTurn_step {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (k : ℕ) :
    cycleTurn C hcount (k + 1) - cycleTurn C hcount k =
      C.turns (cycleIndex C hcount k).succ - C.turns (cycleIndex C hcount k).castSucc := by
  unfold cycleTurn
  by_cases h : k % 5 = 4
  · have hi : (cycleIndex C hcount k).succ = Fin.last C.count :=
      Fin.ext (show k % 5 + 1 = C.count by omega)
    have hj : (cycleIndex C hcount (k + 1)).castSucc = ⟨0, by omega⟩ :=
      Fin.ext (show (k + 1) % 5 = 0 by omega)
    rw [hi, hj, C.period, show (k + 1) / 5 = k / 5 + 1 by omega]
    push_cast
    ring
  · have hi : (cycleIndex C hcount (k + 1)).castSucc = (cycleIndex C hcount k).succ :=
      Fin.ext (show (k + 1) % 5 = k % 5 + 1 by omega)
    rw [hi, show (k + 1) / 5 = k / 5 by omega]
    ring

private theorem start_owner {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (i j : Fin 5) :
    C.owner (cycleIndex C hcount (i.val + j.val)) = cycleOwner C hcount (i+j) := by
  rfl

private theorem point_at_turn {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (k : ℕ) :
    unitPoint (2 * Real.pi * cycleTurn C hcount k) =
      boundaryPoint (C.turns (cycleIndex C hcount k).castSucc) := by
  rw [show unitPoint (2 * Real.pi * cycleTurn C hcount k) =
      boundaryPoint (cycleTurn C hcount k) by simp [unitPoint, polarPoint, boundaryPoint]]
  unfold cycleTurn
  simpa only [Int.cast_natCast] using
    boundaryPoint_int_shift (C.turns (cycleIndex C hcount k).castSucc) ((k / 5 : ℕ) : ℤ)

private theorem endpoints_owned {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (k : ℕ) :
    VoronoiCell c (C.owner (cycleIndex C hcount k))
        (unitPoint (2 * Real.pi * cycleTurn C hcount k)) ∧
      VoronoiCell c (C.owner (cycleIndex C hcount k))
        (unitPoint (2 * Real.pi * cycleTurn C hcount (k+1))) := by
  rw [point_at_turn, point_at_turn]
  have h := C.arc_endpoints (cycleIndex C hcount k)
  refine ⟨h.1, ?_⟩
  by_cases hi : k % 5 = 4
  · have hj : (cycleIndex C hcount (k + 1)).castSucc = ⟨0, by omega⟩ :=
      Fin.ext (show (k + 1) % 5 = 0 by omega)
    have hk : (cycleIndex C hcount k).succ = Fin.last C.count :=
      Fin.ext (show k % 5 + 1 = C.count by omega)
    rw [hk, C.period, boundaryPoint_period_one] at h
    rw [hj]
    exact h.2
  · have hj : (cycleIndex C hcount (k + 1)).castSucc = (cycleIndex C hcount k).succ :=
      Fin.ext (show (k + 1) % 5 = k % 5 + 1 by omega)
    rw [hj]
    exact h.2

private def actualAngles {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (l : Fin 5) (i : Fin 5) : ℝ :=
  2 * Real.pi * cycleTurn C hcount (l.val + i.val)

private theorem actual_gap {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (l : Fin 5) (i : Fin 5) :
    DiskCovering.N5.Lower.Energy.EnergyConvexity.gap (actualAngles C hcount l) i =
      2 * C.halfArc (cycleIndex C hcount (l.val + i.val)) := by
  have hh : cycleTurn C hcount (l.val + 5) = cycleTurn C hcount (l.val + 0) + 1 := by
    simpa only [Nat.add_zero] using cycleTurn_add_five C hcount l.val
  rw [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc, ← cycleTurn_step]
  fin_cases i <;> simp [DiskCovering.N5.Lower.Energy.EnergyConvexity.gap, actualAngles, Nat.add_assoc, hh] <;> ring

private theorem actual_admissible {c : Fin 5 → Point} {R : ℝ} (C : BoundaryCycle c)
    (hcount : C.count = 5) (l : Fin 5) (h : covers 5 c R) (hR : R < 1) :
    DiskCovering.N5.Lower.Energy.EnergyConvexity.Admissible (2 * Real.arcsin R) (actualAngles C hcount l) := by
  intro i
  rw [actual_gap]
  exact ⟨mul_nonneg (by norm_num) (C.halfArc_pos _).le,
    mul_le_mul_of_nonneg_left (five_cycle_halfArc_le C h hR _) (by norm_num)⟩

/-- Normalize a strict cover, find a cyclic middle face, and read its rod lengths
at the smaller radius from the actual clipped Voronoi cells. -/
theorem strict_cover_rods {c : Fin 5 → Point} {ρ R : ℝ}
    (cover : covers 5 c ρ) (hρ : ρ < R) (hR : R < Real.sin (Real.pi / 4)) :
    ∃ σ, 0 ≤ σ ∧ σ < R ∧ Nonempty (RodConfiguration σ R) := by
  have hR₁ := hR.trans_le (Real.sin_le_one _)
  obtain ⟨σ, moved, _, hσ, hmoved, h⟩ :=
    strict_cover_has_fixed_radial_general_position cover hρ hR₁
  obtain ⟨C, hcount⟩ := five_boundary_cycle h hR
  obtain ⟨l, hub, h₀, h₂, h₄⟩ := five_cycle_has_middle_face C h hcount
  let θ := actualAngles C hcount l
  let p : Fin 5 → Point := fun i => unitPoint (θ i)
  let site (i : Fin 5) := cycleOwner C hcount (l + i)
  have hlift (i : Fin 5) : VoronoiCell moved (site i) (p i) ∧
      VoronoiCell moved (site i) (p (i + 1)) := by
    have hh := endpoints_owned C hcount (l.val + i.val)
    rw [start_owner C hcount l i] at hh
    refine ⟨hh.1, ?_⟩
    by_cases hi : i.val = 4
    · have hi' : i = 4 := Fin.ext hi
      subst i
      have hstep : (l.val + (4 : Fin 5).val + 1) = l.val + 5 := by omega
      rw [hstep, cycleTurn_add_five] at hh
      have heq : unitPoint (2 * Real.pi * (cycleTurn C hcount l.val + 1)) = p 0 := by
        simp only [p, θ, actualAngles, Fin.val_zero, Nat.add_zero]
        unfold unitPoint polarPoint
        rw [show 2 * Real.pi * (cycleTurn C hcount l.val + 1) =
          2 * Real.pi * cycleTurn C hcount l.val + 2 * Real.pi by ring]
        rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [heq] at hh
      exact hh.2
    · have hi' : (i + 1).val = i.val + 1 := by
        change (i.val + 1) % 5 = i.val + 1
        omega
      simpa only [p, θ, actualAngles, hi', ← Nat.add_assoc] using hh.2
  refine ⟨σ, hmoved.1, hσ, ⟨{
    angle := θ
    admissible := actual_admissible C hcount l h.covering hR₁
    c₀ := moved (site 0)
    c₂ := moved (site 2)
    c₄ := moved (site 4)
    hub := hub
    right_first := cell_distance_le hmoved (hlift 0).1
    right_second := cell_distance_le hmoved (hlift 0).2
    right_hub := cell_distance_le hmoved (by simpa only [site, add_zero] using h₀)
    left_first := cell_distance_le hmoved (hlift 2).1
    left_second := cell_distance_le hmoved (hlift 2).2
    left_hub := cell_distance_le hmoved h₂
    bottom_first := cell_distance_le hmoved (hlift 4).1
    bottom_second := cell_distance_le hmoved (hlift 4).2
    bottom_hub := cell_distance_le hmoved h₄
    ear_first := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      (cell_distance_le hmoved (hlift 1).1) (cell_distance_le hmoved (hlift 1).2)
    ear_second := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      (cell_distance_le hmoved (hlift 3).1) (cell_distance_le hmoved (hlift 3).2)
  }⟩⟩

end
end DiskCovering.N5.Lower.Geometry
