module

public import DiskCovering.N16.Root.Radius
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

namespace DiskCovering.N16.Root
open Geometry.Basic (sqNorm vsmul)
noncomputable section

def innerI (root : ExactRoot) : Point := (s root.t, 0)
def innerJ (root : ExactRoot) : Point := (0, h root.t + 1)
def outerB (root : ExactRoot) : Point := (b root.t root.R, c root.t root.R)
def outerC (root : ExactRoot) : Point := (f root.t root.R, g root.t root.R)
def centerQ (root : ExactRoot) : Point := Q root.t root.R

def pointO : Point := (0, 0)
def pointZ (root : ExactRoot) : Point := (0, h root.t)
def pointP (root : ExactRoot) : Point := (s root.t, 1)
def pointT (root : ExactRoot) : Point := (s root.t + 1, 0)
def pointS (root : ExactRoot) : Point := (0, h root.t + 2)
def pointU (root : ExactRoot) : Point := (b root.t root.R - 1, c root.t root.R)
def pointL (root : ExactRoot) : Point := (f root.t root.R, g root.t root.R - 1)
def pointA (root : ExactRoot) : Point := (root.R, 0)
def pointE (root : ExactRoot) : Point := (0, root.R)
def pointW (root : ExactRoot) : Point := W root.t root.R
def pointV (root : ExactRoot) : Point := V root.t root.R

/-- The exact 16-center order in the unit-disk normalization. -/
def rawCenters (root : ExactRoot) : Fin 16 → Point :=
  fun i => (#v[
    (s root.t, 0), (-s root.t, 0), (0, h root.t + 1), (0, -(h root.t + 1)),
    (b root.t root.R, c root.t root.R), (-b root.t root.R, c root.t root.R),
    (-b root.t root.R, -c root.t root.R), (b root.t root.R, -c root.t root.R),
    ((Q root.t root.R).1, (Q root.t root.R).2), (-(Q root.t root.R).1, (Q root.t root.R).2),
    (-(Q root.t root.R).1, -(Q root.t root.R).2), ((Q root.t root.R).1, -(Q root.t root.R).2),
    (f root.t root.R, g root.t root.R), (-f root.t root.R, g root.t root.R),
    (-f root.t root.R, -g root.t root.R), (f root.t root.R, -g root.t root.R)] : Vector Point 16)[i]

def normalizedCenters (root : ExactRoot) : Fin 16 → Point :=
  fun i => vsmul root.radius (rawCenters root i)

theorem inner_unit_identity (t : ℝ) : (s t) ^ 2 + (h t) ^ 2 = 1 := by
  have hn : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  unfold s h
  field_simp [hn]
  ring

/-- Reflection of an outer-circle point across the line through its center
preserves both circle incidences. This identity needs only a nonzero center. -/
theorem reflected_outer_incidence {R b c : ℝ} (hn : b ^ 2 + c ^ 2 ≠ 0) :
    let w : Point := (R * (b ^ 2 - c ^ 2) / (b ^ 2 + c ^ 2), 2 * R * b * c / (b ^ 2 + c ^ 2))
    sqNorm w = R ^ 2 ∧ sqDist w (b, c) = sqDist (R, 0) (b, c) := by
  dsimp [sqNorm, sqDist]
  constructor
  · field_simp [hn]
    ring
  · field_simp [hn]
    ring

/-- The transposed version for the upper-axis endpoint. -/
theorem reflected_upper_incidence {R f g : ℝ} (hn : f ^ 2 + g ^ 2 ≠ 0) :
    let v : Point := (2 * R * f * g / (f ^ 2 + g ^ 2), R * (g ^ 2 - f ^ 2) / (f ^ 2 + g ^ 2))
    sqNorm v = R ^ 2 ∧ sqDist v (f, g) = sqDist (0, R) (f, g) := by
  dsimp [sqNorm, sqDist]
  constructor
  · field_simp [hn]
    ring
  · field_simp [hn]
    ring

/-- Solving the actual 2×2 equidistance equations. No numerical circumcenter
or root identity is assumed. -/
theorem circumcenter_linear_equations {t R : ℝ} (hd : delta t R ≠ 0) :
    2 * ((W t R).1 - s t) * (Q t R).1 + 2 * ((W t R).2 - 1) * (Q t R).2 = R ^ 2 - (s t) ^ 2 - 1 ∧
    2 * ((V t R).1 - s t) * (Q t R).1 + 2 * ((V t R).2 - 1) * (Q t R).2 = R ^ 2 - (s t) ^ 2 - 1 := by
  dsimp only [Q]
  constructor
  · field_simp [hd]
    unfold delta
    ring
  · field_simp [hd]
    unfold delta
    ring

theorem circumcenter_contacts {t R : ℝ} (hd : delta t R ≠ 0)
    (hw : sqNorm (W t R) = R ^ 2) (hv : sqNorm (V t R) = R ^ 2) (hF : F t R = 0) :
    sqDist (s t, 1) (Q t R) = 1 ∧ sqDist (W t R) (Q t R) = 1 ∧
      sqDist (V t R) (Q t R) = 1 := by
  have hlin := circumcenter_linear_equations hd
  have hp : sqDist (s t, 1) (Q t R) = 1 := by
    dsimp [F, sqDist] at hF ⊢
    nlinarith only [hF]
  refine ⟨hp, ?_, ?_⟩
  · dsimp [sqDist, sqNorm] at hw hp ⊢
    nlinarith only [hw, hp, hlin.1]
  · dsimp [sqDist, sqNorm] at hv hp ⊢
    nlinarith only [hv, hp, hlin.2]

end
end DiskCovering.N16.Root
