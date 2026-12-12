module

public import DiskCovering.Geometry.Basic.Planar
public import DiskCovering.Exact.Root.BoxContraction
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DiskCovering.N26.Root
open Geometry.Basic (cross dot vadd vsmul vsub)

noncomputable section

abbrev Variables := Fin 3 → ℝ

def midpoint : Variables :=
  ![54953722143940521831739443605633545533836797304013155193633237561 / 10^65,
    13840802072094331297267465884175501359649327478692298589095147247 / 10^65,
    5508413243397857591716321242918953166881139880671474934307907411 / 10^65]

def halfWidth : ℝ := 1 / 10^30

abbrev box := Exact.Root.BoxContraction.box midpoint halfWidth

def axisReflection (c q : Point) : Point :=
  vsub (vsmul (2 * dot c q / dot c c) c) q

def upperMid (u v r t : ℝ) : Point :=
  ((u+v)/2, r + Real.sqrt (t - (u-v)^2/4))

structure Quarter where
  c0 : Point
  c1 : Point
  c2 : Point
  c3 : Point
  c4 : Point
  c16 : Point
  c17 : Point
  c18 : Point
  c24 : Point
  q0 : Point
  q1 : Point
  q2 : Point
  q3 : Point
  w1 : Point
  w3 : Point

/-- Explicit branches, in the order of the frozen three-variable geometry. -/
def quarter (x : Variables) : Quarter :=
  let d := x 0
  let g := x 1
  let t := x 2
  let r := Real.sqrt t
  let a := Real.sqrt (1-t)
  let c1 := upperMid a d r t
  let c17 := upperMid d g r t
  let c18 : Point := (0,r+Real.sqrt (t-g^2))
  let q0 : Point := (a,r)
  let q1 := axisReflection c1 q0
  let w1 := vsub (vadd c1 c17) (d,r)
  let c2 := vsub (vadd q1 w1) c1
  let q2 := axisReflection c2 q1
  let w3 := vsub (vadd c17 c18) (g,r)
  let delta := vsub w3 q2
  let length2 := dot delta delta
  let factor := Real.sqrt ((t-length2/4)/length2)
  let c3 := vsub (vsmul (1/2) (vadd q2 w3)) (vsmul factor (-delta.2,delta.1))
  let q3 := axisReflection c3 q2
  let c4 : Point := (0,q3.2-Real.sqrt (t-q3.1^2))
  ⟨(a,0),c1,c2,c3,c4,(d,0),c17,c18,(g,0),q0,q1,q2,q3,w1,w3⟩

def circumSquared (a b c : Point) : ℝ :=
  sqDist b a * sqDist c a * sqDist c b / (4 * (cross (vsub b a) (vsub c a))^2)

def residual (x : Variables) : ℝ :=
  let q := quarter x
  circumSquared q.c3 q.c4 q.c18 - x 2

def system (x : Variables) : Variables :=
  ![residual x, deriv (fun s => residual (Function.update x 0 s)) (x 0),
    deriv (fun s => residual (Function.update x 1 s)) (x 1)]

def IsRoot (x : Variables) : Prop := x ∈ box ∧ system x = 0

/-- Coordinate projections of the stationary root locus in the frozen box. -/
def coordinates : Variables := fun i => sInf {v : ℝ | ∃ x, IsRoot x ∧ x i = v}

theorem coordinates_eq_of_unique {x : Variables} (hx : IsRoot x)
    (hu : ∀ y, IsRoot y → y = x) : coordinates = x := by
  funext i
  have hset : {v : ℝ | ∃ y, IsRoot y ∧ y i = v} = {x i} := by
    ext v
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [hu y hy]
      rfl
    · rintro (rfl : v = x i)
      exact ⟨x,hx,rfl⟩
  simp [coordinates,hset]

theorem coordinates_isRoot (h : ∃! x, IsRoot x) : IsRoot coordinates := by
  obtain ⟨x,hx,hu⟩ := h
  rwa [coordinates_eq_of_unique hx hu]

theorem residual_eq_zero {x : Variables} (hx : IsRoot x) : residual x = 0 := by
  have h := congrFun hx.2 (0 : Fin 3)
  simpa [system] using h

end
end DiskCovering.N26.Root
