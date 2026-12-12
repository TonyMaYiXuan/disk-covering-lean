module

public import DiskCovering.N18.Root.Geometry
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

namespace DiskCovering.N18.Upper
open Geometry.Rod (orient)
open Geometry.Basic (cross dot vadd vsub)
namespace I
open Exact.Interval

abbrev point := pointBounds
abbrev add := addBounds
abbrev sub := subBounds
abbrev mul := mulBounds

abbrev PointBox := Bounds × Bounds
def Has (a : PointBox) (p : Point) : Prop := Contains a.1 p.1 ∧ Contains a.2 p.2
def point2 (x y : ℚ) : PointBox := (point x,point y)
def vsub (a b : PointBox) : PointBox := (sub a.1 b.1,sub a.2 b.2)
def vadd (a b : PointBox) : PointBox := (add a.1 b.1,add a.2 b.2)
def dot (a b : PointBox) : Bounds := add (mul a.1 b.1) (mul a.2 b.2)
def cross (a b : PointBox) : Bounds := sub (mul a.1 b.2) (mul a.2 b.1)
def orient (a b c : PointBox) : Bounds := cross (vsub b a) (vsub c a)
def distSq (a b : PointBox) : Bounds := dot (vsub a b) (vsub a b)

theorem point2_sound (x y : ℚ) : Has (point2 x y) (x,y) :=
  ⟨Exact.Interval.constant x,Exact.Interval.constant y⟩
theorem vsub_sound {a b : PointBox} {x y : Point} (ha : Has a x) (hb : Has b y) :
    Has (vsub a b) (Geometry.Basic.vsub x y) :=
  ⟨subBounds_contains ha.1 hb.1,subBounds_contains ha.2 hb.2⟩
theorem vadd_sound {a b : PointBox} {x y : Point} (ha : Has a x) (hb : Has b y) :
    Has (vadd a b) (Geometry.Basic.vadd x y) :=
  ⟨addBounds_contains ha.1 hb.1,addBounds_contains ha.2 hb.2⟩
theorem dot_sound {a b : PointBox} {x y : Point} (ha : Has a x) (hb : Has b y) :
    Contains (dot a b) (Geometry.Basic.dot x y) :=
  addBounds_contains (mulBounds_contains ha.1 hb.1) (mulBounds_contains ha.2 hb.2)
theorem cross_sound {a b : PointBox} {x y : Point} (ha : Has a x) (hb : Has b y) :
    Contains (cross a b) (Geometry.Basic.cross x y) :=
  subBounds_contains (mulBounds_contains ha.1 hb.2) (mulBounds_contains ha.2 hb.1)
theorem orient_sound {a b c : PointBox} {x y z : Point}
    (ha : Has a x) (hb : Has b y) (hc : Has c z) :
    Contains (orient a b c) (Geometry.Rod.orient x y z) :=
  cross_sound (vsub_sound hb ha) (vsub_sound hc ha)
theorem distSq_sound {a b : PointBox} {x y : Point} (ha : Has a x) (hb : Has b y) :
    Contains (distSq a b) (sqDist x y) := by
  simpa only [distSq,sqDist,Geometry.Basic.dot,Geometry.Basic.vsub,pow_two] using
    dot_sound (vsub_sound ha hb) (vsub_sound ha hb)

end I

noncomputable def vertex (n : ℕ) : Point :=
  if h : n < 46 then Root.node Root.vector ⟨n,h⟩ else (0,0)

def coordinateBounds (i : Root.Dim) : Exact.Interval.Bounds :=
  ⟨Root.x0Q i-Root.innerRadius,Root.x0Q i+Root.innerRadius⟩

def nodeBounds (n : ℕ) : I.PointBox :=
  if h0 : n = 0 then I.point2 1 0
  else if h : n < 46 then
    (coordinateBounds ⟨2*(n-1),by omega⟩,
     coordinateBounds ⟨2*(n-1)+1,by omega⟩)
  else I.point2 0 0

theorem coordinateBounds_sound (i : Root.Dim) :
    Exact.Interval.Contains (coordinateBounds i) (Root.vector i) := by
  simpa [coordinateBounds,Exact.Interval.Contains] using Root.coordinate_bounds i

theorem nodeBounds_sound (n : ℕ) : I.Has (nodeBounds n) (vertex n) := by
  by_cases h0 : n = 0
  · subst n
    simpa [nodeBounds,vertex,Root.node] using I.point2_sound 1 0
  · by_cases h : n < 46
    · simp only [nodeBounds,h0,↓reduceDIte,h,vertex,Root.node]
      exact ⟨coordinateBounds_sound _,coordinateBounds_sound _⟩
    · simpa [nodeBounds,h0,h,vertex] using I.point2_sound 0 0

def orientBounds (a b c : ℕ) : Exact.Interval.Bounds :=
  I.orient (nodeBounds a) (nodeBounds b) (nodeBounds c)

theorem orientBounds_sound (a b c : ℕ) :
    Exact.Interval.Contains (orientBounds a b c) (orient (vertex a) (vertex b) (vertex c)) :=
  I.orient_sound (nodeBounds_sound a) (nodeBounds_sound b) (nodeBounds_sound c)

theorem orient_pos_of_check {a b c : ℕ} (h : 0 < (orientBounds a b c).lo) :
    0 < orient (vertex a) (vertex b) (vertex c) :=
  lt_of_lt_of_le (by exact_mod_cast h) (orientBounds_sound a b c).1

end DiskCovering.N18.Upper
