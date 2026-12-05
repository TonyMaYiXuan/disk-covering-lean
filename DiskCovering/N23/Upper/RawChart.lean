module

public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! The affine part of the four-variable chart.  All 99 squared contacts
reduce to seventeen primitive squared lengths.  The first sixteen follow
from unit vectors and circle intersections; the seventeenth is the axis rod.
The remaining seam is explicitly primitive number 15. -/

namespace DiskCovering.N23.Upper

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
  ![mirror q.M2, q.M2, q.M0, mirror q.M1, q.M1,
    mirror q.M3, q.C, q.M3, q.p8, mirror q.p8,
    q.P10, q.P11, mirror q.P17, mirror q.P11, mirror q.P10,
    q.p15, mirror q.p15, q.P17, q.p18, mirror q.p18,
    mirror q.P21, q.P21, q.P22]

def face (q : RawChart) : Fin 23 → Point :=
  ![q.Q12,
    vadd q.C q.a,
    vadd q.Q12 (2*q.a.1,0),
    vadd q.M0 q.re,
    mirror (vadd q.P10 q.re),
    mirror q.Q23,
    mirror (vsub q.M3 q.re),
    mirror (vadd q.P21 q.re),
    mirror (vsub q.M2 q.re),
    vadd q.P10 q.re,
    vsub q.p15 q.b,
    vadd q.M2 q.a,
    mirror (vadd q.Q12 (2*q.a.1,0)),
    mirror (vadd q.M2 q.a),
    mirror q.Q12,
    mirror (vadd q.C q.a),
    mirror (vsub q.p15 q.b),
    vadd q.P21 q.re,
    vsub q.M2 q.re,
    vsub q.M3 q.re,
    vadd q.P22 q.re,
    q.Q23,
    vsub q.C q.re]

def boundary (q : RawChart) : Fin 15 → Point :=
  ![q.w 0,q.w 1,q.w 2,q.w 3,q.w 4,q.w 5,q.w 6,
    mirror (q.w 6),mirror (q.w 5),mirror (q.w 4),mirror (q.w 3),
    mirror (q.w 2),mirror (q.w 1),mirror (q.w 0),(1,0)]

def node (q : RawChart) (i : Fin 61) : Point :=
  if h : i.val < 23 then q.center ⟨i.val,h⟩
  else if h' : i.val < 46 then q.face ⟨i.val-23,by omega⟩
  else q.boundary ⟨i.val-46,by omega⟩

def primitiveVector (q : RawChart) : Fin 17 → Point :=
  ![q.a,
    q.b,
    vsub (q.w 6) q.P22,
    vsub (q.w 5) q.P21,
    vsub (q.w 4) q.P10,
    vsub (q.w 3) q.P17,
    vsub q.p15 (vadd q.M2 q.a),
    vsub (q.w 3) q.p15,
    vsub (q.w 2) q.p15,
    vsub (q.w 1) q.P11,
    vsub q.p8 (vadd q.Q12 (2*q.a.1,0)),
    vsub (q.w 1) q.p8,
    vsub (q.w 0) q.p8,
    vsub q.p18 (1,0),
    vsub q.p18 (vadd q.M0 q.re),
    vsub q.p18 (q.w 0),
    q.re]

def primitiveSquared (q : RawChart) (i : Fin 17) : ℝ := sqNorm (q.primitiveVector i)

end RawChart
end DiskCovering.N23.Upper
