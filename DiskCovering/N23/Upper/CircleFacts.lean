module

public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! Four elementary exact identities used by the original radical chart.
They do not assume numerical root enclosures or a particular contact graph. -/

namespace DiskCovering.N23.Upper
open Geometry.Basic (dot sqNorm vadd vsmul vsub)

noncomputable def stereo (t : ℝ) : Point :=
  ((1-t*t)/(1+t*t), 2*t/(1+t*t))

noncomputable def otherBoundary (w p : Point) : Point :=
  vsub (vsmul (2*dot w p/sqNorm p) p) w

noncomputable def boundaryMinus (p : Point) (r : ℝ) : Point :=
  let d := sqNorm p
  let h := (1+d-r*r)/2
  vsub (vsmul (h/d) p) (vsmul (Real.sqrt (d-h*h)/d) (-p.2,p.1))

noncomputable def equalMinus (a b : Point) (r : ℝ) : Point :=
  let d := vsub b a
  let d2 := sqNorm d
  vsub (vsmul (1/2) (vadd a b))
    (vsmul (Real.sqrt ((r*r-d2/4)/d2)) (-d.2,d.1))

theorem stereo_unit (t : ℝ) : sqNorm (stereo t) = 1 := by
  have h : 1+t*t ≠ 0 := by nlinarith [sq_nonneg t]
  dsimp [stereo, sqNorm]
  field_simp [h]
  ring

theorem otherBoundary_norm (w p : Point) (hp : sqNorm p ≠ 0) :
    sqNorm (otherBoundary w p) = sqNorm w := by
  dsimp [otherBoundary, sqNorm, vsub, vsmul, dot] at *
  field_simp [hp]
  ring

theorem otherBoundary_distance (w p : Point) (hp : sqNorm p ≠ 0) :
    sqDist (otherBoundary w p) p = sqDist w p := by
  dsimp [otherBoundary, sqNorm, sqDist, vsub, vsmul, dot] at *
  field_simp [hp]
  ring

private theorem perpendicular_intersection_norm (p : Point) (h s : ℝ)
    (hp : sqNorm p ≠ 0) (hs : s^2 = sqNorm p-h^2) :
    sqNorm (vsub (vsmul (h/sqNorm p) p)
      (vsmul (s/sqNorm p) (-p.2,p.1))) = 1 := by
  dsimp [sqNorm, vsub, vsmul] at *
  field_simp [hp]
  linear_combination (p.1^2+p.2^2)*hs

private theorem perpendicular_intersection_dot (p : Point) (h s : ℝ)
    (hp : sqNorm p ≠ 0) :
    dot (vsub (vsmul (h/sqNorm p) p)
      (vsmul (s/sqNorm p) (-p.2,p.1))) p = h := by
  dsimp [sqNorm, dot, vsub, vsmul] at *
  field_simp [hp]
  ring

theorem boundaryMinus_incidence (p : Point) (r : ℝ)
    (hp : sqNorm p ≠ 0)
    (hrad : 0 ≤ sqNorm p-((1+sqNorm p-r*r)/2)^2) :
    sqNorm (boundaryMinus p r) = 1 ∧
      sqDist (boundaryMinus p r) p = r^2 := by
  let h := (1+sqNorm p-r*r)/2
  let s := Real.sqrt (sqNorm p-h*h)
  have hs : s^2 = sqNorm p-h^2 := by
    simpa only [s, pow_two] using Real.sq_sqrt (by simpa only [h,pow_two] using hrad)
  have hn := perpendicular_intersection_norm p h s hp hs
  have hd := perpendicular_intersection_dot p h s hp
  change sqNorm (boundaryMinus p r) = 1 at hn
  change dot (boundaryMinus p r) p = h at hd
  refine ⟨hn, ?_⟩
  have hid : sqDist (boundaryMinus p r) p =
      sqNorm (boundaryMinus p r)+sqNorm p-2*dot (boundaryMinus p r) p := by
    dsimp [sqDist,sqNorm,dot]
    ring
  rw [hid,hn,hd]
  dsimp [h]
  ring

theorem equalMinus_incidence (a b : Point) (r : ℝ)
    (hd : sqNorm (vsub b a) ≠ 0)
    (hrad : 0 ≤ (r*r-sqNorm (vsub b a)/4)/sqNorm (vsub b a)) :
    sqDist (equalMinus a b r) a = r^2 ∧
      sqDist (equalMinus a b r) b = r^2 := by
  let d := sqNorm (vsub b a)
  let s := Real.sqrt ((r*r-d/4)/d)
  have hs : s^2*d = r^2-d/4 := by
    rw [show s^2 = (r*r-d/4)/d from Real.sq_sqrt hrad,
      div_mul_cancel₀ _ hd]
    ring
  have ha : sqDist (equalMinus a b r) a = d/4+s^2*d := by
    dsimp [equalMinus,d,s,sqDist,sqNorm,vsub,vadd,vsmul]
    ring
  have hb : sqDist (equalMinus a b r) b = d/4+s^2*d := by
    dsimp [equalMinus,d,s,sqDist,sqNorm,vsub,vadd,vsmul]
    ring
  constructor
  · rw [ha, hs]
    ring
  · rw [hb, hs]
    ring

theorem opposite_intersection (a b x : Point) :
    sqDist (vsub (vadd a b) x) a = sqDist x b ∧
      sqDist (vsub (vadd a b) x) b = sqDist x a := by
  constructor <;> dsimp [sqDist,vadd,vsub] <;> ring

theorem right_axis_intersection (m r : ℝ)
    (hrad : 0 ≤ r*r-(1-(1+m+r)/2)^2) :
    let p : Point := ((1+m+r)/2, Real.sqrt (r*r-(1-(1+m+r)/2)^2))
    sqDist p (1,0) = r^2 ∧ sqDist p (m+r,0) = r^2 := by
  have hs := Real.sq_sqrt hrad
  dsimp [sqDist]
  constructor <;> nlinarith only [hs]

theorem distance_comm (a b : Point) : sqDist a b = sqDist b a := by
  dsimp [sqDist]
  ring

theorem norm_sub_eq_distance (a b : Point) : sqNorm (vsub a b) = sqDist a b := by
  rfl

theorem norm_scaled (r : ℝ) (a : Point) : sqNorm (vsmul r a) = r^2*sqNorm a := by
  dsimp [sqNorm,vsmul]
  ring

end DiskCovering.N23.Upper
