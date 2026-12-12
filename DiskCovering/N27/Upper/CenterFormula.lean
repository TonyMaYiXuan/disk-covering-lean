module

public import DiskCovering.N27.Root.Definition
public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

/-! One source of centers, evaluated at the same eight-coordinate root.
The pairs before `toPlane` use (x,sqrt(3)*y) coordinates. The orbit is copied
from the exact KKT root coordinates, with no independent rounded center table. -/
namespace DiskCovering.N27.Upper
open Geometry.Basic (sqNorm)
noncomputable section
open Root Root.Chart

namespace Configuration

def a (z : Root.Vector) : ℝ := 1 + z 4 * (unit (z 3)).1
def b (z : Root.Vector) : ℝ := z 4 * (unit (z 3)).2
def reflectionDen (z : Root.Vector) : ℝ := a z ^ 2 + 3 * b z ^ 2
def reflectedX (z : Root.Vector) : ℝ := 2 * a z ^ 2 / reflectionDen z - 1
def reflectedY (z : Root.Vector) : ℝ := 2 * a z * b z / reflectionDen z

def c (z : Root.Vector) : ℝ :=
  reflectedX z + z 4 * (G z - J z - (unit (z 2)).1)
def d (z : Root.Vector) : ℝ :=
  -reflectedY z - z 4 * (H z - (unit (z 2)).2)
def e (z : Root.Vector) : ℝ := z 4 * outer z
def f (z : Root.Vector) : ℝ := z 4 * F z
def g (z : Root.Vector) : ℝ := z 4 * G z
def h (z : Root.Vector) : ℝ := z 4 * H z
def j (z : Root.Vector) : ℝ := z 4 * J z

def weightedCenters (z : Root.Vector) : Fin 27 → Point := (fun | 0 => ((1 : ℝ) * (a z), (1 : ℝ) * (b z)) | 1 => ((1 : ℝ) * (a z), (-1 : ℝ) * (b z)) | 2 => ((1 : ℝ) * (c z), (1 : ℝ) * (d z)) | 3 => (((-1 / 2) : ℝ) * (e z), ((-1 / 2) : ℝ) * (e z)) | 4 => (((-1 / 2) : ℝ) * (c z) + ((3 / 2) : ℝ) * (d z), ((1 / 2) : ℝ) * (c z) + ((1 / 2) : ℝ) * (d z)) | 5 => (((-1 / 2) : ℝ) * (a z) + ((-3 / 2) : ℝ) * (b z), ((1 / 2) : ℝ) * (a z) + ((-1 / 2) : ℝ) * (b z)) | 6 => (((-1 / 2) : ℝ) * (a z) + ((3 / 2) : ℝ) * (b z), ((1 / 2) : ℝ) * (a z) + ((1 / 2) : ℝ) * (b z)) | 7 => (((-1 / 2) : ℝ) * (c z) + ((-3 / 2) : ℝ) * (d z), ((1 / 2) : ℝ) * (c z) + ((-1 / 2) : ℝ) * (d z)) | 8 => ((1 : ℝ) * (e z), 0) | 9 => (((-1 / 2) : ℝ) * (c z) + ((-3 / 2) : ℝ) * (d z), ((-1 / 2) : ℝ) * (c z) + ((1 / 2) : ℝ) * (d z)) | 10 => (((-1 / 2) : ℝ) * (a z) + ((3 / 2) : ℝ) * (b z), ((-1 / 2) : ℝ) * (a z) + ((-1 / 2) : ℝ) * (b z)) | 11 => (((-1 / 2) : ℝ) * (a z) + ((-3 / 2) : ℝ) * (b z), ((-1 / 2) : ℝ) * (a z) + ((1 / 2) : ℝ) * (b z)) | 12 => (((-1 / 2) : ℝ) * (c z) + ((3 / 2) : ℝ) * (d z), ((-1 / 2) : ℝ) * (c z) + ((-1 / 2) : ℝ) * (d z)) | 13 => (((-1 / 2) : ℝ) * (e z), ((1 / 2) : ℝ) * (e z)) | 14 => ((1 : ℝ) * (c z), (-1 : ℝ) * (d z)) | 15 => (((-1 / 2) : ℝ) * (f z), ((1 / 2) : ℝ) * (f z)) | 16 => (((-1 / 2) : ℝ) * (f z), ((-1 / 2) : ℝ) * (f z)) | 17 => ((1 : ℝ) * (f z), 0) | 18 => ((1 : ℝ) * (g z), (1 : ℝ) * (h z)) | 19 => ((1 : ℝ) * (j z), 0) | 20 => ((1 : ℝ) * (g z), (-1 : ℝ) * (h z)) | 21 => (((-1 / 2) : ℝ) * (g z) + ((-3 / 2) : ℝ) * (h z), ((1 / 2) : ℝ) * (g z) + ((-1 / 2) : ℝ) * (h z)) | 22 => (((-1 / 2) : ℝ) * (j z), ((1 / 2) : ℝ) * (j z)) | 23 => (((-1 / 2) : ℝ) * (g z) + ((3 / 2) : ℝ) * (h z), ((1 / 2) : ℝ) * (g z) + ((1 / 2) : ℝ) * (h z)) | 24 => (((-1 / 2) : ℝ) * (g z) + ((3 / 2) : ℝ) * (h z), ((-1 / 2) : ℝ) * (g z) + ((-1 / 2) : ℝ) * (h z)) | 25 => (((-1 / 2) : ℝ) * (j z), ((-1 / 2) : ℝ) * (j z)) | _ => (((-1 / 2) : ℝ) * (g z) + ((-3 / 2) : ℝ) * (h z), ((-1 / 2) : ℝ) * (g z) + ((1 / 2) : ℝ) * (h z)))

def toPlane (p : Point) : Point := (p.1, Real.sqrt 3 * p.2)

theorem sqDist_toPlane (p q : Point) :
    sqDist (toPlane p) (toPlane q) = (p.1 - q.1)^2 + 3*(p.2 - q.2)^2 := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  dsimp [sqDist, toPlane]
  calc
    _ = (p.1-q.1)^2 + (Real.sqrt 3)^2*(p.2-q.2)^2 := by ring
    _ = _ := by rw [hs]

theorem sqNorm_toPlane (p : Point) :
    sqNorm (toPlane p) = Root.Chart.weightedNorm p := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  dsimp [sqNorm, toPlane, Root.Chart.weightedNorm, Root.Chart.weightedDot]
  calc
    _ = p.1*p.1 + (Real.sqrt 3)^2*(p.2*p.2) := by ring
    _ = _ := by rw [hs]; ring

end Configuration

def centersAt (z : Root.Vector) : Fin 27 → Point :=
  fun i => Configuration.toPlane (Configuration.weightedCenters z i)

@[simp] theorem centersAt_apply (z : Root.Vector) (i : Fin 27) :
    centersAt z i = Configuration.toPlane (Configuration.weightedCenters z i) := rfl

end
end DiskCovering.N27.Upper
