module

public import DiskCovering.N29.Root.System
public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.Geometry.FiniteComplex.FiniteRadialFan

@[expose] public section

namespace DiskCovering.N29.Upper
open Geometry.Circle (mirror sqDist_mirror sqNorm_mirror)
open Geometry.Basic (cross dot sqDist_eq sqNorm vsub)
open Root

def next (i : Fin 17) : Fin 17 := Geometry.FiniteComplex.FiniteRadialFan.next (by decide) i

noncomputable section

def outerPoint (a b : Point) : Point :=
  let u := vsub b a
  let D := sqDist a b
  let h := (sqNorm b - sqNorm a) / 2
  let s := Real.sqrt (D - h*h)
  ((h*u.1 + s*u.2) / D, (h*u.2 - s*u.1) / D)

def anchor (z : State) (i : Fin 17) : Point :=
  outerPoint (center z (owner i)) (center z (owner (next i)))

theorem seam_mirror (a b : Point) : seam (mirror b) (mirror a) = seam a b := by
  have hd : sqDist (mirror b) (mirror a) = sqDist a b := by
    rw [sqDist_mirror]
    dsimp [sqDist]
    ring
  have hc : cross (mirror b) (mirror a) = cross a b := by dsimp [mirror, cross]; ring
  dsimp only [seam]
  rw [hd, hc, sqNorm_mirror, sqNorm_mirror]
  have hs : (sqNorm a - sqNorm b) / 2 * ((sqNorm a - sqNorm b) / 2) =
      (sqNorm b - sqNorm a) / 2 * ((sqNorm b - sqNorm a) / 2) := by ring
  rw [hs]
  ring

/-- Incidences for the outer square-root branch in the original contact model. -/
theorem outer_incidence (a b : Point) (hD : 0 < sqDist a b)
    (hsq : 0 ≤ sqDist a b - ((sqNorm b-sqNorm a)/2)*((sqNorm b-sqNorm a)/2)) :
    sqNorm (outerPoint a b) = 1 ∧
      sqDist (outerPoint a b) a = seam a b ∧ sqDist (outerPoint a b) b = seam a b := by
  let D := sqDist a b
  let h := (sqNorm b-sqNorm a)/2
  let u := vsub b a
  let s := Real.sqrt (D-h*h)
  let q := outerPoint a b
  have hd : D ≠ 0 := hD.ne'
  have hs : s^2 = D-h*h := Real.sq_sqrt hsq
  have huv : u.1^2 + u.2^2 = D := by dsimp [u, D, vsub, sqDist]; ring
  have hunit : sqNorm q = 1 := by
    change ((h*u.1+s*u.2)/D)^2 + ((h*u.2-s*u.1)/D)^2 = 1
    field_simp [hd]
    calc
      _ = (h^2+s^2)*(u.1^2+u.2^2) := by ring
      _ = _ := by rw [huv, hs]; ring
  have dotA : dot u a = h-D/2 := by dsimp [u, h, D, dot, vsub, sqDist, sqNorm]; ring
  have dotB : dot u b = h+D/2 := by dsimp [u, h, D, dot, vsub, sqDist, sqNorm]; ring
  have perpA : u.2*a.1-u.1*a.2 = cross a b := by dsimp [u, vsub, cross]; ring
  have perpB : u.2*b.1-u.1*b.2 = cross a b := by dsimp [u, vsub, cross]; ring
  have qdot (v : Point) : dot q v = (h*dot u v+s*(u.2*v.1-u.1*v.2))/D := by
    change (h*u.1+s*u.2)/D*v.1 + (h*u.2-s*u.1)/D*v.2 = _
    dsimp only [dot]
    ring
  refine ⟨hunit, ?_, ?_⟩
  · change sqDist q a = _
    rw [sqDist_eq, hunit, qdot, dotA, perpA]
    change 1+sqNorm a-2*((h*(h-D/2)+s*cross a b)/D) =
      1+(sqNorm a+sqNorm b)/2-2*h*h/D-2*cross a b*s/D
    field_simp [hd]
    dsimp only [h]
    ring
  · change sqDist q b = _
    rw [sqDist_eq, hunit, qdot, dotB, perpB]
    change 1+sqNorm b-2*((h*(h+D/2)+s*cross a b)/D) =
      1+(sqNorm a+sqNorm b)/2-2*h*h/D-2*cross a b*s/D
    field_simp [hd]
    dsimp only [h]
    ring

end
end DiskCovering.N29.Upper
