module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.Geometry.Circle
open DiskCovering.Geometry.Basic (dot sqNorm vsmul vsub)

def mirror (p : Point) : Point := (p.1, -p.2)

theorem mirror_involutive (p : Point) : mirror (mirror p) = p := by
  cases p
  simp [mirror]

theorem sqNorm_mirror (p : Point) : sqNorm (mirror p) = sqNorm p := by
  simp [sqNorm, mirror]

theorem sqDist_mirror (p q : Point) : sqDist (mirror p) (mirror q) = sqDist p q := by
  dsimp [sqDist, mirror]
  ring

theorem sqDist_mirror_axis (p : Point) (a : ℝ) :
    sqDist (mirror p) (a,0) = sqDist p (a,0) := by
  dsimp [sqDist, mirror]
  ring

theorem sqDist_sub_center (q u : Point) : sqDist q (vsub q u) = sqNorm u := by
  dsimp [sqDist, vsub, sqNorm]
  ring

def circleDenominator (R : ℝ) (q u : Point) : ℝ := R^2 + 1 - 2 * dot q u

noncomputable def otherCirclePoint (R : ℝ) (q u : Point) : Point :=
  vsub (vsmul ((R^2-1)/circleDenominator R q u) (vsub q u)) u

theorem sqNorm_smul_sub (k : ℝ) (p u : Point) :
    sqNorm (vsub (vsmul k p) u) = k^2*sqNorm p - 2*k*dot p u + sqNorm u := by
  dsimp [sqNorm, vsub, vsmul, dot]
  ring

/-- Exact second-intersection formula for two circles.
The denominator is an explicit hypothesis, and both circle incidences are proved. -/
theorem otherCirclePoint_incidence {R : ℝ} {q u : Point}
    (hq : sqNorm q = R^2) (hu : sqNorm u = 1)
    (hD : circleDenominator R q u ≠ 0) :
    sqNorm (otherCirclePoint R q u) = R^2 ∧
      sqDist (otherCirclePoint R q u) (vsub q u) = 1 := by
  let C := vsub q u
  let k := (R^2-1)/circleDenominator R q u
  have hd : circleDenominator R q u = sqNorm C := by
    dsimp [circleDenominator, C, sqNorm, vsub, dot] at *
    nlinarith only [hq, hu]
  have hk : k*sqNorm C = R^2-1 := by
    rw [← hd]
    exact div_mul_cancel₀ _ hD
  have hs : 2*dot C u = R^2-1-sqNorm C := by
    dsimp [C, dot, sqNorm, vsub] at *
    nlinarith only [hq, hu]
  have hrel : 2*dot C u = (k-1)*sqNorm C := by
    rw [hs, ← hk]
    ring
  change sqNorm (vsub (vsmul k C) u) = R^2 ∧
    sqDist (vsub (vsmul k C) u) C = 1
  constructor
  · rw [sqNorm_smul_sub, hu]
    calc
      _ = k^2*sqNorm C - k*(2*dot C u) + 1 := by ring
      _ = k*sqNorm C + 1 := by rw [hrel]; ring
      _ = R^2 := by rw [hk]; ring
  · have hv : vsub (vsub (vsmul k C) u) C = vsub (vsmul (k-1) C) u := by
      ext <;> dsimp [vsub, vsmul] <;> ring
    change sqNorm (vsub (vsub (vsmul k C) u) C) = 1
    rw [hv, sqNorm_smul_sub, hu]
    calc
      _ = (k-1)^2*sqNorm C - (k-1)*(2*dot C u) + 1 := by ring
      _ = 1 := by rw [hrel]; ring

theorem sqDist_scale (a : ℝ) (p q : Point) :
    sqDist (vsmul a p) (vsmul a q) = a^2*sqDist p q := by
  dsimp [sqDist, vsmul]
  ring


end DiskCovering.Geometry.Circle
