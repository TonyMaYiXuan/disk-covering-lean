module

public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! The affine part of the four-variable chart.  All 99 squared contacts
reduce to seventeen primitive squared lengths.  The first sixteen follow
from unit vectors and circle intersections; the seventeenth is the axis rod.
The remaining seam is explicitly primitive number 15. -/

namespace DiskCovering.N23.Upper
open Geometry.Circle (mirror)
open Geometry.Basic (sqNorm vadd vsub)

structure RawChart where
  r : ℝ
  c : ℝ
  a : Point
  b : Point
  w : Fin 7 → Point
  p8 : Point
  p15 : Point
  p18 : Point

namespace RawChart

def C (q : RawChart) : Point := (q.c,0)
def re (q : RawChart) : Point := (q.r,0)
def Q23 (q : RawChart) : Point := vadd q.C q.b
def M3 (q : RawChart) : Point := vsub q.Q23 q.re
def P22 (q : RawChart) : Point := (2*q.M3.1-q.c,0)
def P21 (q : RawChart) : Point := vadd (q.w 6) (vsub (vsub q.M3 q.re) q.P22)
def M2 (q : RawChart) : Point := vsub (vadd q.Q23 (q.w 5)) q.P21
def Q12 (q : RawChart) : Point := vsub (vadd q.C (q.w 5)) q.P21
def M1 (q : RawChart) : Point := vadd q.Q12 q.a
def M0 (q : RawChart) : Point := vadd q.C (2*q.a.1,0)
def P10 (q : RawChart) : Point := vadd (q.w 5) q.re
def P17 (q : RawChart) : Point := vadd (q.w 4) q.re
def P11 (q : RawChart) : Point := vsub (q.w 2) q.b

def center (q : RawChart) : Fin 23 → Point :=
  fun i =>
  match i.val with
  | 0 => mirror q.M2
  | 1 => q.M2
  | 2 => q.M0
  | 3 => mirror q.M1
  | 4 => q.M1
  | 5 => mirror q.M3
  | 6 => q.C
  | 7 => q.M3
  | 8 => q.p8
  | 9 => mirror q.p8
  | 10 => q.P10
  | 11 => q.P11
  | 12 => mirror q.P17
  | 13 => mirror q.P11
  | 14 => mirror q.P10
  | 15 => q.p15
  | 16 => mirror q.p15
  | 17 => q.P17
  | 18 => q.p18
  | 19 => mirror q.p18
  | 20 => mirror q.P21
  | 21 => q.P21
  | _ => q.P22

def face (q : RawChart) : Fin 23 → Point :=
  fun i =>
  match i.val with
  | 0 => q.Q12
  | 1 => vadd q.C q.a
  | 2 => vadd q.Q12 (2*q.a.1,0)
  | 3 => vadd q.M0 q.re
  | 4 => mirror (vadd q.P10 q.re)
  | 5 => mirror q.Q23
  | 6 => mirror (vsub q.M3 q.re)
  | 7 => mirror (vadd q.P21 q.re)
  | 8 => mirror (vsub q.M2 q.re)
  | 9 => vadd q.P10 q.re
  | 10 => vsub q.p15 q.b
  | 11 => vadd q.M2 q.a
  | 12 => mirror (vadd q.Q12 (2*q.a.1,0))
  | 13 => mirror (vadd q.M2 q.a)
  | 14 => mirror q.Q12
  | 15 => mirror (vadd q.C q.a)
  | 16 => mirror (vsub q.p15 q.b)
  | 17 => vadd q.P21 q.re
  | 18 => vsub q.M2 q.re
  | 19 => vsub q.M3 q.re
  | 20 => vadd q.P22 q.re
  | 21 => q.Q23
  | _ => vsub q.C q.re

def boundary (q : RawChart) : Fin 15 → Point :=
  ![q.w 0,q.w 1,q.w 2,q.w 3,q.w 4,q.w 5,q.w 6,
    mirror (q.w 6),mirror (q.w 5),mirror (q.w 4),mirror (q.w 3),
    mirror (q.w 2),mirror (q.w 1),mirror (q.w 0),(1,0)]

def node (q : RawChart) (i : Fin 61) : Point :=
  if h : i.val < 23 then q.center ⟨i.val,h⟩
  else if h' : i.val < 46 then q.face ⟨i.val-23,by omega⟩
  else q.boundary ⟨i.val-46,by omega⟩

def primitiveVector (q : RawChart) : Fin 17 → Point :=
  fun i =>
  match i.val with
  | 0 => q.a
  | 1 => q.b
  | 2 => vsub (q.w 6) q.P22
  | 3 => vsub (q.w 5) q.P21
  | 4 => vsub (q.w 4) q.P10
  | 5 => vsub (q.w 3) q.P17
  | 6 => vsub q.p15 (vadd q.M2 q.a)
  | 7 => vsub (q.w 3) q.p15
  | 8 => vsub (q.w 2) q.p15
  | 9 => vsub (q.w 1) q.P11
  | 10 => vsub q.p8 (vadd q.Q12 (2*q.a.1,0))
  | 11 => vsub (q.w 1) q.p8
  | 12 => vsub (q.w 0) q.p8
  | 13 => vsub q.p18 (1,0)
  | 14 => vsub q.p18 (vadd q.M0 q.re)
  | 15 => vsub q.p18 (q.w 0)
  | _ => q.re

def primitiveSquared (q : RawChart) (i : Fin 17) : ℝ := sqNorm (q.primitiveVector i)

end RawChart
end DiskCovering.N23.Upper
