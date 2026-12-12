module

public import DiskCovering.N6.Root.Actual
public import DiskCovering.N6.Lower.Classification.Path.PathStressData
public import DiskCovering.Geometry.SixDisk.BoundaryRods

@[expose] public section

/-! Transport of the rational path stress to the eighteen physical rods.
The auxiliary free points are the same actual centers and face witnesses.
No minimizing realization or symmetry of the physical covering is assumed.
-/

namespace DiskCovering.N6.Lower.Classification.Path.PathStress
open Root (radius)
open Energy.Graph (weightedEnergy)

open Geometry.SixDisk

open scoped BigOperators
open DiskCovering
noncomputable section

def actualPoint {σ : ℝ} (M : PathRods radius σ) (v : Fin 14) : Point :=
  match v.val with
  | 0 => M.toBoundaryRods.point 0
  | 1 => M.toBoundaryRods.point 1
  | 2 => M.toBoundaryRods.point 2
  | 3 => M.toBoundaryRods.point 3
  | 4 => M.toBoundaryRods.point 4
  | 5 => M.toBoundaryRods.point 5
  | 6 => M.center 0
  | 7 => M.center 1
  | 8 => M.center 2
  | 9 => M.center 3
  | 10 => M.center 4
  | 11 => M.center 5
  | 12 => M.q023
  | _ => M.q035

theorem actualPoint_boundary {σ : ℝ} (M : PathRods radius σ) (i : Fin 6) :
    actualPoint M (Fin.castAdd 8 i) = anglePoint (M.angle i.castSucc) := by
  fin_cases i <;> rfl

theorem actualPoint_rods {σ : ℝ} (M : PathRods radius σ) (k : Fin 18) :
    sqDist (actualPoint M (edges k).1) (actualPoint M (edges k).2) ≤ σ^2 := by
  have hsym (p q : Point) : sqDist p q = sqDist q p := by
    unfold sqDist
    ring
  have hleft (i : Fin 6) :
      sqDist (M.center i) (M.toBoundaryRods.point i) ≤ σ^2 := by
    rw [hsym]
    exact M.rod_left i
  have hright (i : Fin 6) :
      sqDist (M.center (i + 1)) (M.toBoundaryRods.point i) ≤ σ^2 := by
    rw [hsym]
    exact M.rod_right i
  fin_cases k
  · exact hleft 0
  · exact hleft 1
  · exact hleft 2
  · exact hleft 3
  · exact hleft 4
  · exact hleft 5
  · exact hright 0
  · exact hright 1
  · exact hright 2
  · exact hright 3
  · exact hright 4
  · exact hright 5
  · exact M.q023_rods.1
  · exact M.q023_rods.2.1
  · exact M.q023_rods.2.2
  · exact M.q035_rods.1
  · exact M.q035_rods.2.1
  · exact M.q035_rods.2.2

theorem anglePoint_sqDist (x y : ℝ) :
    sqDist (anglePoint x) (anglePoint y) = 2 * (1 - Real.cos (x - y)) := by
  unfold sqDist anglePoint
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

theorem weighted_boundary_eq (θ : Fin 6 → ℝ) :
    weightedEnergy pairs (fun k => (pairWeight k : ℝ)) (fun i => anglePoint (θ i)) =
      boundaryEnergy θ := by
  unfold weightedEnergy boundaryEnergy
  apply Finset.sum_congr rfl
  intro k _
  rw [anglePoint_sqDist]
  simp only [pairs]
  ring

/-- The complete actual path model obeys the one boundary energy inequality. -/
theorem boundaryEnergy_le {σ : ℝ} (M : PathRods radius σ) :
    boundaryEnergy (fun i => M.angle i.castSucc) ≤ σ^2 := by
  have h := Energy.Harmonic.RationalHarmonicCertificate.sound actual actual_check
    (fun i => M.angle i.castSucc) (actualPoint M) (σ^2)
    (actualPoint_boundary M) (actualPoint_rods M)
  change weightedEnergy pairs (fun k => (pairWeight k : ℝ))
    (fun i => anglePoint (M.angle i.castSucc)) ≤ σ^2 at h
  rwa [weighted_boundary_eq] at h

end
end DiskCovering.N6.Lower.Classification.Path.PathStress
