module

public import DiskCovering.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 800000

/-! The explicit six-center construction and its contact identities.
Root-box existence, whole-disk coverage, and global optimality are separate goals. -/

namespace DiskCovering.N6.Root

noncomputable section

def x1 (a r : ℝ) : ℝ := -(1+a^2-r^2)/(2*a)
def y1 (a r : ℝ) : ℝ := Real.sqrt (1-(x1 a r)^2)
def x2 (b r : ℝ) : ℝ := (1+b^2-r^2)/(2*b)
def y2 (b r : ℝ) : ℝ := Real.sqrt (1-(x2 b r)^2)
def x3 (a b : ℝ) : ℝ := (b-a)/2
def y3 (a b r : ℝ) : ℝ := Real.sqrt (r^2-((a+b)/2)^2)
def x4 (a b r : ℝ) : ℝ := x2 b r + x3 a b - b
def y4 (a b r : ℝ) : ℝ := y2 b r + y3 a b r
def x5 (a r : ℝ) : ℝ :=
  x1 a r*(1-2*r^2)+y1 a r*(2*r*Real.sqrt (1-r^2))
def y5 (a r : ℝ) : ℝ :=
  y1 a r*(1-2*r^2)-x1 a r*(2*r*Real.sqrt (1-r^2))

def pointA (a : ℝ) : Point := (-a,0)
def pointB (b : ℝ) : Point := (b,0)
def pointC (a b r : ℝ) : Point := (x4 a b r,y4 a b r)
def pointD (a r : ℝ) : Point := ((x1 a r+x5 a r)/2,(y1 a r+y5 a r)/2)
def point1 (a r : ℝ) : Point := (x1 a r,y1 a r)
def point2 (b r : ℝ) : Point := (x2 b r,y2 b r)
def point3 (a b r : ℝ) : Point := (x3 a b,y3 a b r)
def point5 (a r : ℝ) : Point := (x5 a r,y5 a r)
def contactResidual (a b r : ℝ) : ℝ := sqDist (point5 a r) (pointC a b r)-r^2

def actualCenters (a b r : ℝ) : Fin 6 → Point :=
  ![pointA a, pointB b, pointC a b r, pointD a r,
    (x4 a b r,-y4 a b r), ((x1 a r+x5 a r)/2,-((y1 a r+y5 a r)/2))]

/-- The root's explicit coordinate formulas give all stated upper-half contact
identities, under only the nonzero denominators, radical domains, and the
actual last contact equation. These hypotheses must be supplied by the root
box; this is not a coverage theorem. -/
theorem actual_contact_identities {a b r : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : 0 ≤ 1-(x1 a r)^2) (h2 : 0 ≤ 1-(x2 b r)^2)
    (h3 : 0 ≤ r^2-((a+b)/2)^2) (hr : 0 ≤ 1-r^2)
    (hg : contactResidual a b r = 0) :
    sqDist (point1 a r) (0,0) = 1 ∧
    sqDist (point2 b r) (0,0) = 1 ∧
    sqDist (point5 a r) (0,0) = 1 ∧
    sqDist (point1 a r) (pointA a) = r^2 ∧
    sqDist (point1 a r) (pointD a r) = r^2 ∧
    sqDist (point2 b r) (pointB b) = r^2 ∧
    sqDist (point2 b r) (pointC a b r) = r^2 ∧
    sqDist (point3 a b r) (pointA a) = r^2 ∧
    sqDist (point3 a b r) (pointB b) = r^2 ∧
    sqDist (point3 a b r) (pointC a b r) = r^2 ∧
    sqDist (point5 a r) (pointD a r) = r^2 ∧
    sqDist (point5 a r) (pointC a b r) = r^2 := by
  have hs1 : (y1 a r)^2 = 1-(x1 a r)^2 := Real.sq_sqrt h1
  have hs2 : (y2 b r)^2 = 1-(x2 b r)^2 := Real.sq_sqrt h2
  have hs3 : (y3 a b r)^2 = r^2-((a+b)/2)^2 := Real.sq_sqrt h3
  have hsr : (Real.sqrt (1-r^2))^2 = 1-r^2 := Real.sq_sqrt hr
  have hx1 : 2*a*x1 a r = -(1+a^2-r^2) := by
    unfold x1
    field_simp
  have hx2 : 2*b*x2 b r = 1+b^2-r^2 := by
    unfold x2
    field_simp
  have hnorm1 : (x1 a r)^2+(y1 a r)^2 = 1 := by nlinarith [hs1]
  have hrot : (1-2*r^2)^2+(2*r*Real.sqrt (1-r^2))^2 = 1 := by
    linear_combination (4*r^2)*hsr
  have hnorm5 : (x5 a r)^2+(y5 a r)^2 = 1 := by
    dsimp [x5, y5]
    linear_combination ((1-2*r^2)^2+(2*r*Real.sqrt (1-r^2))^2)*hnorm1 + hrot
  have hchord : (x1 a r-x5 a r)^2+(y1 a r-y5 a r)^2 = 4*r^2 := by
    dsimp [x5, y5]
    linear_combination (4*r^2*(r^2+(Real.sqrt (1-r^2))^2))*hnorm1 + (4*r^2)*hsr
  dsimp [contactResidual, sqDist, point1, point2, point3, point5,
    pointA, pointB, pointC, pointD, x3, x4, y4] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hs1]
  · nlinarith only [hs2]
  · nlinarith only [hnorm5]
  · nlinarith only [hs1, hx1]
  · nlinarith only [hchord]
  · nlinarith only [hs2, hx2]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs2, hx2]
  · nlinarith only [hchord]
  · linarith only [hg]

end
end DiskCovering.N6.Root
