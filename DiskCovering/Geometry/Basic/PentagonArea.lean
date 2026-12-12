module

public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! Actual rational pentagon-area certificate data, with the
right inverse of its unit-lower factor `L` computed and checked over `ℚ`.
The theorem binds the checked matrix to five actual plane vertices.
No global covering claim or unproved geometric oracle is present. -/

namespace DiskCovering.Geometry.Basic.PentagonArea

open Matrix Exact.Matrix.FiniteMatrixCertificate
open scoped Matrix

/-- All entries are discrete exact input; the finite check verifies the factor. -/
def actual : Certificate 8 where
  matrix := ![![47432, 0, -23716, -12500, 0, 0, 0, 0],
    ![0, 47432, 12500, -23716, 0, 0, 0, 0],
    ![-23716, 12500, 47432, 0, -23716, -12500, 0, 0],
    ![-12500, -23716, 0, 47432, 12500, -23716, 0, 0],
    ![0, 0, -23716, 12500, 47432, 0, -23716, -12500],
    ![0, 0, -12500, -23716, 0, 47432, 12500, -23716],
    ![0, 0, 0, 0, -23716, 12500, 28557, 0],
    ![0, 0, 0, 0, -12500, -23716, 0, 28557]]
  scale := 50000
  lower := ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![(-1 / 2), (3125 / 11858), 1, 0, 0, 0, 0, 0],
    ![(-3125 / 11858), (-1 / 2), 0, 1, 0, 0, 0, 0],
    ![0, 0, (-35153041 / 47846749), (18528125 / 47846749), 1, 0, 0, 0],
    ![0, 0, (-18528125 / 47846749), (-35153041 / 47846749), 0, 1, 0, 0],
    ![0, 0, 0, 0, (-47846749 / 50774832), (149521090625 / 301043978928), 1, 0],
    ![0, 0, 0, 0, (-149521090625 / 301043978928), (-47846749 / 50774832), 0, 1]]
  lowerInverse := ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![(1 / 2), (-3125 / 11858), 1, 0, 0, 0, 0, 0],
    ![(3125 / 11858), (1 / 2), 0, 1, 0, 0, 0, 0],
    ![(12693708 / 47846749), (-18528125 / 47846749), (35153041 / 47846749), (-18528125 / 47846749), 1, 0, 0, 0],
    ![(18528125 / 47846749), (12693708 / 47846749), (18528125 / 47846749), (35153041 / 47846749), 0, 1, 0, 0],
    ![(2928083 / 50774832), (-149521090625 / 301043978928), (1 / 2), (-18528125 / 25387416), (47846749 / 50774832), (-149521090625 / 301043978928), 1, 0],
    ![(149521090625 / 301043978928), (2928083 / 50774832), (18528125 / 25387416), (1 / 2), (149521090625 / 301043978928), (47846749 / 50774832), 0, 1]]
  pivots := ![(5929 / 6250), (5929 / 6250), (47846749 / 74112500), (47846749 / 74112500), (75260994732 / 149521090625), (75260994732 / 149521090625), (1608904489 / 376304973660000), (1608904489 / 376304973660000)]

theorem actual_check : check actual = true := by decide +kernel

theorem matrix_posDef : (realMatrix actual).PosDef := check_sound actual actual_check

noncomputable section

def shortWeight : ℝ := 5929 / 12500
def longWeight : ℝ := 4841 / 50000
def areaBound : ℝ := 28557 / 12500

def signedArea (p0 p1 p2 p3 p4 : Point) : ℝ :=
  (cross p0 p1 + cross p1 p2 + cross p2 p3 + cross p3 p4 + cross p4 p0) / 2

def translatedCoordinates (p0 p1 p2 p3 p4 : Point) : Fin 8 → ℝ :=
  ![p1.1 - p0.1, p1.2 - p0.2, p2.1 - p0.1, p2.2 - p0.2,
    p3.1 - p0.1, p3.2 - p0.2, p4.1 - p0.1, p4.2 - p0.2]

/-- Exact coefficient identity for the real geometric quadratic form. -/
theorem matrix_area_identity (p0 p1 p2 p3 p4 : Point) :
    let z := translatedCoordinates p0 p1 p2 p3 p4
    z ⬝ᵥ (realMatrix actual *ᵥ z) =
      shortWeight * (sqDist p0 p1 + sqDist p1 p2 + sqDist p2 p3 + sqDist p3 p4) +
        longWeight * sqDist p4 p0 - signedArea p0 p1 p2 p3 p4 := by
  dsimp [translatedCoordinates]
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    Exact.Matrix.FiniteMatrixCertificate.realMatrix, actual, shortWeight, longWeight,
    sqDist, signedArea, cross]; ring

theorem signedArea_le_weighted_edges (p0 p1 p2 p3 p4 : Point) :
    signedArea p0 p1 p2 p3 p4 ≤
      shortWeight * (sqDist p0 p1 + sqDist p1 p2 + sqDist p2 p3 + sqDist p3 p4) +
        longWeight * sqDist p4 p0 := by
  have h := matrix_posDef.posSemidef.dotProduct_mulVec_nonneg
    (translatedCoordinates p0 p1 p2 p3 p4)
  have hreal : 0 ≤ translatedCoordinates p0 p1 p2 p3 p4 ⬝ᵥ
      (realMatrix actual *ᵥ translatedCoordinates p0 p1 p2 p3 p4) := by
    simpa using h
  rw [matrix_area_identity] at hreal
  linarith

theorem signedArea_le_of_edge_bounds (p0 p1 p2 p3 p4 : Point) (r : ℝ)
    (h01 : sqDist p0 p1 ≤ r ^ 2) (h12 : sqDist p1 p2 ≤ r ^ 2)
    (h23 : sqDist p2 p3 ≤ r ^ 2) (h34 : sqDist p3 p4 ≤ r ^ 2)
    (h40 : sqDist p4 p0 ≤ 4 * r ^ 2) :
    signedArea p0 p1 p2 p3 p4 ≤ areaBound * r ^ 2 := by
  have h := signedArea_le_weighted_edges p0 p1 p2 p3 p4
  dsimp [shortWeight, longWeight, areaBound] at h ⊢
  linarith

/-- A uniform quadratic bound for the signed area of a pentagon in arbitrary
plane coordinates. -/
theorem area_le_uniform_edge_squares (a b c d e : Point) :
    (cross a b+cross b c+cross c d+cross d e+cross e a)/2 ≤ (3441/10000:ℝ)*
      (sqDist a b+sqDist b c+sqDist c d+sqDist d e+sqDist e a) := by
  have id : (3441/10000:ℝ)*(sqDist a b+sqDist b c+sqDist c d+sqDist d e+sqDist e a) -
      (cross a b+cross b c+cross c d+cross d e+cross e a)/2 =
      (3441/5000)*((a.1-e.1)+(-1/2)*(b.1-e.1)+(-1250/3441)*(b.2-e.2))^2 +
      (3441/5000)*((a.2-e.2)+(1250/3441)*(b.1-e.1)+(-1/2)*(b.2-e.2))^2 +
      (29271443/68820000)*((b.1-e.1)+(-23680962/29271443)*(c.1-e.1)+(-17205000/29271443)*(c.2-e.2))^2 +
      (29271443/68820000)*((b.2-e.2)+(17205000/29271443)*(c.1-e.1)+(-23680962/29271443)*(c.2-e.2))^2 +
      (19236845121/73178607500)*((c.1-e.1)+(-29271443/22361924)*(d.1-e.1)+(-18294651875/19236845121)*(d.2-e.2))^2 +
      (19236845121/73178607500)*((c.2-e.2)+(18294651875/19236845121)*(d.1-e.1)+(-29271443/22361924)*(d.2-e.2))^2 +
      (3477811361/153894760968000)*((d.1-e.1))^2 +
      (3477811361/153894760968000)*((d.2-e.2))^2 := by
    dsimp only [cross,sqDist]
    ring
  apply sub_nonneg.mp
  rw [id]
  positivity

private theorem sqDist_reverse (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

theorem signedArea_reverse (p0 p1 p2 p3 p4 : Point) :
    signedArea p4 p3 p2 p1 p0 = -signedArea p0 p1 p2 p3 p4 := by
  unfold signedArea cross
  ring

/-- For a simple pentagon, the absolute shoelace area is its geometric area.
No convexity is needed for this stronger algebraic statement itself. -/
theorem absoluteArea_le_of_edge_bounds (p0 p1 p2 p3 p4 : Point) (r : ℝ)
    (h01 : sqDist p0 p1 ≤ r ^ 2) (h12 : sqDist p1 p2 ≤ r ^ 2)
    (h23 : sqDist p2 p3 ≤ r ^ 2) (h34 : sqDist p3 p4 ≤ r ^ 2)
    (h40 : sqDist p4 p0 ≤ 4 * r ^ 2) :
    |signedArea p0 p1 p2 p3 p4| ≤ areaBound * r ^ 2 := by
  have hp := signedArea_le_of_edge_bounds p0 p1 p2 p3 p4 r h01 h12 h23 h34 h40
  have hn := signedArea_le_of_edge_bounds p4 p3 p2 p1 p0 r
    (by simpa only [sqDist_reverse p4 p3] using h34)
    (by simpa only [sqDist_reverse p3 p2] using h23)
    (by simpa only [sqDist_reverse p2 p1] using h12)
    (by simpa only [sqDist_reverse p1 p0] using h01)
    (by simpa only [sqDist_reverse p0 p4] using h40)
  rw [signedArea_reverse] at hn
  exact abs_le.mpr ⟨by linarith, hp⟩

end
end DiskCovering.Geometry.Basic.PentagonArea
