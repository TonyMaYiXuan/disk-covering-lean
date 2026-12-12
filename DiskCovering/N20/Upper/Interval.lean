module

public import DiskCovering.N20.Root.ActualBounds
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-! A pure rational interval checker for actual-root mesh rewrites.
Only insertion and diagonal flips are accepted.  All four required strict
orientation tests are checked on X80, not just on its midpoint.
-/

namespace DiskCovering.N20.Upper.IntervalMesh
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)

open Exact.Interval Geometry.Rod.MeshCertificate

abbrev PointBox := Bounds × Bounds

def ContainsPoint (b : PointBox) (p : Point) : Prop :=
  Contains b.1 p.1 ∧ Contains b.2 p.2

def pointBox (x y : ℚ) : PointBox := (pointBounds x, pointBounds y)

theorem pointBox_contains (x y : ℚ) : ContainsPoint (pointBox x y) (x,y) :=
  ⟨pointBounds_contains x, pointBounds_contains y⟩

def sub (p q : PointBox) : PointBox := (subBounds p.1 q.1, subBounds p.2 q.2)
def crossBounds (p q : PointBox) : Bounds :=
  subBounds (mulBounds p.1 q.2) (mulBounds p.2 q.1)
def orientBounds (a b c : PointBox) : Bounds := crossBounds (sub b a) (sub c a)
def normBounds (p : PointBox) : Bounds :=
  addBounds (mulBounds p.1 p.1) (mulBounds p.2 p.2)
def distBounds (p q : PointBox) : Bounds := normBounds (sub p q)

theorem sub_contains {a b : PointBox} {p q : Point}
    (ha : ContainsPoint a p) (hb : ContainsPoint b q) :
    ContainsPoint (sub a b) (vsub p q) :=
  ⟨subBounds_contains ha.1 hb.1, subBounds_contains ha.2 hb.2⟩

theorem crossBounds_contains {a b : PointBox} {p q : Point}
    (ha : ContainsPoint a p) (hb : ContainsPoint b q) :
    Contains (crossBounds a b) (cross p q) :=
  subBounds_contains (mulBounds_contains ha.1 hb.2) (mulBounds_contains ha.2 hb.1)

theorem orientBounds_contains {a b c : PointBox} {p q r : Point}
    (ha : ContainsPoint a p) (hb : ContainsPoint b q) (hc : ContainsPoint c r) :
    Contains (orientBounds a b c) (orient p q r) :=
  crossBounds_contains (sub_contains hb ha) (sub_contains hc ha)

theorem distBounds_contains {a b : PointBox} {p q : Point}
    (ha : ContainsPoint a p) (hb : ContainsPoint b q) :
    Contains (distBounds a b) (sqDist p q) := by
  have h := sub_contains ha hb
  have hs := addBounds_contains (mulBounds_contains h.1 h.1) (mulBounds_contains h.2 h.2)
  simpa only [distBounds, normBounds, sqDist, vsub, pow_two] using hs

def Positive (b : Bounds) : Bool := decide (0 < b.lo)

theorem positive_sound {b : Bounds} {x : ℝ} (h : Positive b = true)
    (hx : Contains b x) : 0 < x := by
  unfold Positive at h
  have hq : 0 < b.lo := of_decide_eq_true h
  have hr : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hq
  exact hr.trans_le hx.1

def checkStep (b : ℕ → PointBox) : Step → Bool
  | .insert a c d u =>
      Positive (orientBounds (b a) (b c) (b d)) &&
      Positive (orientBounds (b a) (b c) (b u)) &&
      Positive (orientBounds (b c) (b d) (b u)) &&
      Positive (orientBounds (b d) (b a) (b u))
  | .flip a c d u =>
      Positive (orientBounds (b a) (b c) (b d)) &&
      Positive (orientBounds (b a) (b d) (b u)) &&
      Positive (orientBounds (b a) (b c) (b u)) &&
      Positive (orientBounds (b c) (b d) (b u))
  | .edge .. | .merge .. => false

theorem checkStep_sound (b : ℕ → PointBox) (v : ℕ → Point)
    (hv : ∀ i, ContainsPoint (b i) (v i)) (s : Step) (hs : checkStep b s = true) :
    s.Valid v := by
  cases s with
  | insert a c d u =>
    simp only [checkStep, Bool.and_eq_true, and_assoc] at hs
    exact ⟨positive_sound hs.1 (orientBounds_contains (hv a) (hv c) (hv d)),
      positive_sound hs.2.1 (orientBounds_contains (hv a) (hv c) (hv u)),
      positive_sound hs.2.2.1 (orientBounds_contains (hv c) (hv d) (hv u)),
      positive_sound hs.2.2.2 (orientBounds_contains (hv d) (hv a) (hv u))⟩
  | flip a c d u =>
    simp only [checkStep, Bool.and_eq_true, and_assoc] at hs
    exact ⟨positive_sound hs.1 (orientBounds_contains (hv a) (hv c) (hv d)),
      positive_sound hs.2.1 (orientBounds_contains (hv a) (hv d) (hv u)),
      positive_sound hs.2.2.1 (orientBounds_contains (hv a) (hv c) (hv u)),
      positive_sound hs.2.2.2 (orientBounds_contains (hv c) (hv d) (hv u))⟩
  | edge a c d u => simp [checkStep] at hs
  | merge a c d u => simp [checkStep] at hs

def coordinateBox (i : Root.Index) : Bounds :=
  ⟨Root.Data.midpoint i - Root.Data.tinyRadius,
    Root.Data.midpoint i + Root.Data.tinyRadius⟩

theorem coordinateBox_contains (i : Root.Index) :
    Contains (coordinateBox i) (Root.actualRoot i) := by
  simpa only [coordinateBox, Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add] using Root.actualRoot_bounds i

def nodeBox (v : Root.Vertex) : PointBox :=
  if hv : v.val = 0 then pointBox 1 0 else
    (coordinateBox (Root.freeIndex v hv 0), coordinateBox (Root.freeIndex v hv 1))

theorem nodeBox_contains (v : Root.Vertex) : ContainsPoint (nodeBox v) (Root.nodePos Root.actualRoot v) := by
  by_cases hv : v.val = 0
  · have hv' : v = 0 := Fin.ext hv
    subst v
    simpa [nodeBox, Root.nodePos_zero] using pointBox_contains 1 0
  · simpa [nodeBox, Root.nodePos, Root.nodeCoordinate, hv] using
      (show ContainsPoint
        (coordinateBox (Root.freeIndex v hv 0), coordinateBox (Root.freeIndex v hv 1))
        (Root.actualRoot (Root.freeIndex v hv 0), Root.actualRoot (Root.freeIndex v hv 1)) from
        ⟨coordinateBox_contains _, coordinateBox_contains _⟩)

/-- Natural labels are used by the common rewrite interpreter.  Out-of-range
labels are mapped to the fixed vertex, and the actual mesh separately checks
that every label is less than 33. -/
def vertex (i : ℕ) : Root.Vertex := if hi : i < 52 then ⟨i,hi⟩ else 0
noncomputable def vertices (i : ℕ) : Point := Root.nodePos Root.actualRoot (vertex i)
def boxes (i : ℕ) : PointBox := nodeBox (vertex i)

theorem boxes_contains (i : ℕ) : ContainsPoint (boxes i) (vertices i) := nodeBox_contains _

def check (steps : List Step) : Bool := steps.all (checkStep boxes)

theorem check_sound (steps : List Step) (h : check steps = true) :
    ∀ s ∈ steps, s.Valid vertices := by
  intro s hs
  exact checkStep_sound boxes vertices boxes_contains s (List.all_eq_true.mp h s hs)

end DiskCovering.N20.Upper.IntervalMesh
