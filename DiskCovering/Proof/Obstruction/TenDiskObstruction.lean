module

public import DiskCovering.Proof.Obstruction.WeightedTwoCircleObstruction
public import DiskCovering.Proof.Obstruction.ConcentricCircleObstruction
meta import DiskCovering.Proof.Obstruction.TwoCircleCapacity

@[expose] public section

/-!
Coarse closed-disk obstruction. All circle weights are rational. The
shifted-circle branch uses one actual interior disk; the concentric cases
bound the total across all test circles on each full radial domain.
-/

namespace DiskCovering.Proof.Obstruction.TenDiskObstruction
open Geometry.Basic (length)

open DiskCovering.Proof.Obstruction.TwoCircleObstruction DiskCovering.Proof.Obstruction.TwoCircleCapacity

private def p : WeightedCap := ⟨129/50, 21/50, 1/3, -3, 5/2, 9/20⟩

private theorem outer_check : globalAngleCheck p.target (2/5) = true := by decide +kernel
private theorem limit_check : globalAngleCheck p.target p.limit = true := by decide +kernel
private theorem cap_check :
    weightedCheck p 20 ⟨p.target-1, p.target⟩ ⟨2*p.target-4, 2⟩ = true := by
  native_decide

private def circles8 : List TestCircle :=
  [⟨p.target, 10⟩, ⟨23/20, 1⟩]

private theorem concentric8 {c : Fin 10 → Point} (h : ClosedCover c p.target)
    (hp : ∀ i, length (c i) ≤ p.target) (hc : (outer c (p.target : ℝ)).card = 8) :
    False := by
  apply DiskCovering.Proof.Obstruction.ConcentricCircleObstruction.excludes (tests := circles8)
    (outerLimit := 101/25) (innerLimit := 107/100) (fo := 18) (fi := 18)
    _ _ _ _ h hp hc
  · decide +kernel
  · native_decide
  · native_decide
  · norm_num [circlePrice, circles8]
    linarith [Real.pi_gt_d4]

private theorem excludes (c : Fin 10 → Point) (hc : ClosedCover c p.target)
    (hproj : ∀ i, length (c i) ≤ p.target) : False := by
  have hR : (2 : ℝ) < p.target := by norm_num [p]
  have hhi := outer_card_lt hR hc
  have hlo := outer_card_gt (m := 8 - 1) (a := (2/5)) (by linarith : (1 : ℝ) < p.target)
    hc (by norm_num) (by norm_num; linarith [Real.pi_gt_d4])
    (fun _ h => by simpa using globalAngle_sound outer_check h)
  by_cases hlast : (outer c (p.target : ℝ)).card + 1 = 10
  · apply DiskCovering.Proof.Obstruction.WeightedTwoCircleObstruction.excludes hR (p := p) _ _ _ _ _ _ limit_check cap_check
      hc hproj hlast
    all_goals norm_num [p, Geometry.Circle.HarmonicCircleMass.densityMinimum, Geometry.Circle.HarmonicCircleMass.minimumPoint]
    linarith [Real.pi_gt_d4]
  · exact concentric8 hc hproj (by omega)

/-- Unit disks cannot cover the closed disk at the coarse target scale. -/
theorem not_unit_disks_cover (c : Fin 10 → Point) : ¬ ClosedCover c (129/50) := by
  simpa [p] using not_closed_of_projected (by norm_num [p] : (0 : ℝ) < p.target) excludes c

/-- The same obstruction on the original closed unit disk. -/
theorem not_covers (c : Fin 10 → Point) (r : ℝ) (hr : r ≤ 50/129) :
    ¬ covers 10 c r := by
  intro h
  have hR : (0 : ℝ) < p.target := by norm_num [p]
  obtain ⟨hp, hn⟩ := scaled_projected_cover hR (by simpa [p] using hr) h
  exact excludes _ hp hn

theorem not_covers_at_most {n : ℕ} (hn : n ≤ 10) {c : Fin n → Point} {r : ℝ}
    (hr : r ≤ 50/129) : ¬ covers n c r := by
  intro hc
  obtain ⟨d, hd⟩ := cover_pad hn hc
  exact not_covers d r hr hd


theorem not_unit_disks_cover_at_most {n : ℕ} (hn : n ≤ 10) {c : Fin n → Point} :
    ¬ ClosedCover c (129/50) := by
  intro hc
  have h := unit_cover_of_closed (by norm_num : (0 : ℝ) < 129/50) hc
  exact not_covers_at_most hn (by norm_num) h

theorem noStrictCover : NoStrictCover 10 (50/129) :=
  fun c r hc hr => not_covers c r hr.le hc

end DiskCovering.Proof.Obstruction.TenDiskObstruction
