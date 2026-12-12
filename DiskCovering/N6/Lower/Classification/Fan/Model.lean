module

public import DiskCovering.N6.Root.Actual
public import DiskCovering.Geometry.SixDisk.BoundaryRods
public import DiskCovering.Energy.Harmonic.HarmonicFlow
public import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! The unique 18-rod fan network and the exact candidate on it.
The raw candidate is clockwise; `normalizePoint` reflects it and fixes
its first anchor at (1,0). All model identities preserve the same points. -/

namespace DiskCovering.N6.Lower.Classification.Fan
open Root (a actual_contacts b point1 point2 point3 point5 pointA pointB pointC pointD radius x1 y1)

open Geometry.SixDisk

open scoped BigOperators
noncomputable section

abbrev Anchor := Fin 6
abbrev Free := Fin 8
abbrev Vertex := Fin 14
abbrev Edge := Fin 18

def edges : Edge → Vertex × Vertex := (Fin.cons ((0,6)) (Fin.cons ((0,7)) (Fin.cons ((1,7)) (Fin.cons ((1,8)) (Fin.cons ((2,8)) (Fin.cons ((2,9)) (Fin.cons ((3,9)) (Fin.cons ((3,10)) (Fin.cons ((4,10)) (![(4,11), (5,11), (5,6), (12,6), (12,8), (12,9), (13,6), (13,9), (13,10)]))))))))) : Fin 18 → Vertex × Vertex)

def mirror (p : Point) : Point := (p.1,-p.2)

def rawAnchor : Anchor → Point := ![
  point1 a radius, point5 a radius, point2 b radius,
  mirror (point2 b radius), mirror (point5 a radius), mirror (point1 a radius)]

def rawCenter : Fin 6 → Point := ![
  pointA a, pointD a radius, pointC a b radius, pointB b,
  mirror (pointC a b radius), mirror (pointD a radius)]

def rawPoint : Vertex → Point := ![
  point1 a radius, point5 a radius, point2 b radius,
  mirror (point2 b radius), mirror (point5 a radius), mirror (point1 a radius),
  pointA a, pointD a radius, pointC a b radius, pointB b,
  mirror (pointC a b radius), mirror (pointD a radius),
  point3 a b radius, mirror (point3 a b radius)]

def normalizePoint (p : Point) : Point :=
  (x1 a radius*p.1+y1 a radius*p.2,
   y1 a radius*p.1-x1 a radius*p.2)

def candidatePoint (v : Vertex) : Point := normalizePoint (rawPoint v)

def anchors : Finset Vertex := Finset.univ.image (Fin.castAdd 8)

def actualPoint {σ : ℝ} (M : FanRods radius σ) : Vertex → Point := ![
  M.point 0,M.point 1,M.point 2,M.point 3,M.point 4,M.point 5,
  M.center 0,M.center 1,M.center 2,M.center 3,M.center 4,M.center 5,
  M.q023,M.q034]

theorem actualPoint_anchor {σ : ℝ} (M : FanRods radius σ) (i : Anchor) :
    actualPoint M (Fin.castAdd 8 i) = M.point i := by
  fin_cases i <;> rfl

theorem actualPoint_rods {σ : ℝ} (M : FanRods radius σ) (e : Edge) :
    sqDist (actualPoint M (edges e).1) (actualPoint M (edges e).2) ≤ σ^2 := by
  fin_cases e
  · exact M.rod_left 0
  · exact M.rod_right 0
  · exact M.rod_left 1
  · exact M.rod_right 1
  · exact M.rod_left 2
  · exact M.rod_right 2
  · exact M.rod_left 3
  · exact M.rod_right 3
  · exact M.rod_left 4
  · exact M.rod_right 4
  · exact M.rod_left 5
  · exact M.rod_right 5
  · exact M.q023_rods.1
  · exact M.q023_rods.2.1
  · exact M.q023_rods.2.2
  · exact M.q034_rods.1
  · exact M.q034_rods.2.1
  · exact M.q034_rods.2.2

theorem sqDist_mirror (p q : Point) : sqDist (mirror p) (mirror q) = sqDist p q := by
  simp only [mirror, sqDist]
  ring

theorem sqDist_mirror_axis (p : Point) (s : ℝ) :
    sqDist (mirror p) (s,0) = sqDist p (s,0) := by
  simp only [mirror, sqDist]
  ring

theorem normalizePoint_sqDist (p q : Point) :
    sqDist (normalizePoint p) (normalizePoint q) = sqDist p q := by
  have hu : (x1 a radius)^2+(y1 a radius)^2=1 := by
    simpa [sqDist,point1] using actual_contacts.1
  have hid : sqDist (normalizePoint p) (normalizePoint q) =
      ((x1 a radius)^2+(y1 a radius)^2)*sqDist p q := by
    simp only [normalizePoint, sqDist]
    ring
  rw [hid,hu,one_mul]

theorem raw_contacts (e : Edge) :
    sqDist (rawPoint (edges e).1) (rawPoint (edges e).2) = radius^2 := by
  obtain ⟨h1,h2,h5,h1A,h1D,h2B,h2C,h3A,h3B,h3C,h5D,h5C⟩ := actual_contacts
  fin_cases e
  · simpa [edges,rawPoint,sqDist_mirror] using h1A
  · simpa [edges,rawPoint,sqDist_mirror] using h1D
  · simpa [edges,rawPoint,sqDist_mirror] using h5D
  · simpa [edges,rawPoint,sqDist_mirror] using h5C
  · simpa [edges,rawPoint,sqDist_mirror] using h2C
  · simpa [edges,rawPoint,sqDist_mirror] using h2B
  · simpa [edges,rawPoint,pointB,sqDist_mirror_axis] using h2B
  · simpa [edges,rawPoint,sqDist_mirror] using h2C
  · simpa [edges,rawPoint,sqDist_mirror] using h5C
  · simpa [edges,rawPoint,sqDist_mirror] using h5D
  · simpa [edges,rawPoint,sqDist_mirror] using h1D
  · simpa [edges,rawPoint,pointA,sqDist_mirror_axis] using h1A
  · simpa [edges,rawPoint,sqDist_mirror] using h3A
  · simpa [edges,rawPoint,sqDist_mirror] using h3C
  · simpa [edges,rawPoint,sqDist_mirror] using h3B
  · simpa [edges,rawPoint,pointA,sqDist_mirror_axis] using h3A
  · simpa [edges,rawPoint,pointB,sqDist_mirror_axis] using h3B
  · simpa [edges,rawPoint,sqDist_mirror] using h3C

theorem candidate_contacts (e : Edge) :
    sqDist (candidatePoint (edges e).1) (candidatePoint (edges e).2) = radius^2 := by
  rw [candidatePoint,candidatePoint,normalizePoint_sqDist]
  exact raw_contacts e

/-- Rotate an arbitrary actual realization so that its first boundary
angle is zero. This is unrelated to candidate reflection symmetry. -/
def rotateBack (t : ℝ) (p : Point) : Point :=
  (Real.cos t*p.1+Real.sin t*p.2,
   -Real.sin t*p.1+Real.cos t*p.2)

theorem rotateBack_sqDist (t : ℝ) (p q : Point) :
    sqDist (rotateBack t p) (rotateBack t q) = sqDist p q := by
  have hid : sqDist (rotateBack t p) (rotateBack t q) =
      ((Real.cos t)^2+(Real.sin t)^2)*sqDist p q := by
    simp only [rotateBack,sqDist]
    ring
  rw [hid,Real.cos_sq_add_sin_sq,one_mul]

theorem rotateBack_anglePoint (t s : ℝ) :
    rotateBack t (anglePoint s) = anglePoint (s-t) := by
  apply Prod.ext <;> simp [rotateBack,anglePoint,Real.cos_sub,Real.sin_sub] <;> ring

end
end DiskCovering.N6.Lower.Classification.Fan
