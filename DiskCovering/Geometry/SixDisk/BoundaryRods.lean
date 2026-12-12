module

public import DiskCovering.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! Shared continuous input for the three six-disk shapes.
All rods refer to one set of physical centers and one common threshold.
The angles are lifted through a full turn; no reflection symmetry is assumed.
-/

namespace DiskCovering.Geometry.SixDisk

noncomputable section

def anglePoint (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

structure BoundaryRods (R σ : ℝ) where
  center : Fin 6 → Point
  angle : Fin 7 → ℝ
  radius_nonneg : 0 ≤ σ
  cycle : angle 6 = angle 0 + 2 * Real.pi
  gap_pos : ∀ i : Fin 6, 0 < angle i.succ - angle i.castSucc
  gap_le : ∀ i : Fin 6,
    angle i.succ - angle i.castSucc ≤ 2 * Real.arcsin R
  rod_left : ∀ i : Fin 6,
    sqDist (anglePoint (angle i.castSucc)) (center i) ≤ σ^2
  rod_right : ∀ i : Fin 6,
    sqDist (anglePoint (angle i.castSucc)) (center (i + 1)) ≤ σ^2

def BoundaryRods.point {R σ : ℝ} (B : BoundaryRods R σ) (i : Fin 6) : Point :=
  anglePoint (B.angle i.castSucc)

structure FanRods (R σ : ℝ) extends BoundaryRods R σ where
  q023 : Point
  q034 : Point
  q023_rods : sqDist q023 (center 0) ≤ σ^2 ∧
    sqDist q023 (center 2) ≤ σ^2 ∧ sqDist q023 (center 3) ≤ σ^2
  q034_rods : sqDist q034 (center 0) ≤ σ^2 ∧
    sqDist q034 (center 3) ≤ σ^2 ∧ sqDist q034 (center 4) ≤ σ^2

structure PathRods (R σ : ℝ) extends BoundaryRods R σ where
  q023 : Point
  q035 : Point
  q023_rods : sqDist q023 (center 0) ≤ σ^2 ∧
    sqDist q023 (center 2) ≤ σ^2 ∧ sqDist q023 (center 3) ≤ σ^2
  q035_rods : sqDist q035 (center 0) ≤ σ^2 ∧
    sqDist q035 (center 3) ≤ σ^2 ∧ sqDist q035 (center 5) ≤ σ^2


/-- The alternating central face in the third of the three real types. -/
structure EarsRods (R σ : ℝ) extends BoundaryRods R σ where
  q024 : Point
  q024_rods : sqDist q024 (center 0) ≤ σ^2 ∧
    sqDist q024 (center 2) ≤ σ^2 ∧ sqDist q024 (center 4) ≤ σ^2

end
end DiskCovering.Geometry.SixDisk
