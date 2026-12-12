module

public import DiskCovering.N30.Lower.B17.BareCollar.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar
open Geometry.Basic (cross)

open B15.Annulus (Site site)

noncomputable section

def maximumArea : ℝ := 3*Real.sqrt 3/4
def areaLower : ℚ := 12990381056/10^10

theorem areaLower_le : (areaLower : ℝ) ≤ maximumArea := by
  have hh : 4*(12990381056/10^10 : ℝ)/3 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [maximumArea,areaLower] at hh ⊢
  linarith

/-- Three arbitrary points in a closed disk attain their largest oriented area
at the equilateral triangle. The squared residual is the error in a 60° rotation. -/
theorem triangle_bound (u v w q : Point) (R : ℝ)
    (hu : sqDist q u≤R^2) (hv : sqDist q v≤R^2) (hw : sqDist q w≤R^2) :
    (cross u v+cross v w+cross w u)/2 ≤ maximumArea*R^2 := by
  let h := Real.sqrt 3
  let d := u.1-w.1
  let e := u.2-w.2
  let a := v.1-w.1
  let b := v.2-w.2
  let n := sqDist q u+sqDist q v+sqDist q w
  let t := cross u v+cross v w+cross w u
  have hs : h^2=3 := Real.sq_sqrt (by norm_num)
  have hp : 0<h := Real.sqrt_pos.mpr (by norm_num)
  have identity : 3*n-2*h*t =
      (u.1+v.1+w.1-3*q.1)^2+(u.2+v.2+w.2-3*q.2)^2+
      2*(a-d/2+h*e/2)^2+2*(b-e/2-h*d/2)^2 := by
    dsimp only [n,t,a,b,d,e,sqDist,cross]
    linear_combination (-((u.1-w.1)^2+(u.2-w.2)^2)/2) * hs
  have hcross : 2*h*t≤3*n := by
    nlinarith only [identity,sq_nonneg (u.1+v.1+w.1-3*q.1),sq_nonneg (u.2+v.2+w.2-3*q.2),
      sq_nonneg (a-d/2+h*e/2),sq_nonneg (b-e/2-h*d/2)]
  have hn : n≤3*R^2 := by dsimp only [n]; linarith
  change t/2 ≤ 3*h/4*R^2
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hcross,hn,show h^2*R^2=3*R^2 by rw [hs]]

end
end DiskCovering.N30.Lower.B17.BareCollar
