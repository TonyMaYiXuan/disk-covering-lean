module

public import DiskCovering.N13.Root.RadiusBounds
public import DiskCovering.N13.Upper.Mesh
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Geometry.Basic.QuadrilateralFiveDisks

@[expose] public section

namespace DiskCovering.N13.Upper
open Root (sourceNode)
open Geometry.Basic (cross dot sqDist_pos sqNorm vadd vsub)
open Geometry.Rod (orient)
open Geometry.Circle (CircularCap unit_pair_orthogonal)

open Exact.Interval Geometry.Rod.MeshCertificate

def nodeIndex (n : Nat) : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩

noncomputable def vertex (n : Nat) : Point := sourceNode (nodeIndex n)

abbrev PointBox := Bounds × Bounds

def inputBox (i : Fin 119) : Bounds :=
  ⟨Root.midpointQ i - Root.boxWidth, Root.midpointQ i + Root.boxWidth⟩

theorem inputBox_mem (i : Fin 119) : Exact.Interval.Contains (inputBox i) (Root.exactRoot i) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (Root.exactRoot_mem i)
  unfold Exact.Interval.Contains inputBox
  simp only [Rat.cast_add, Rat.cast_sub]
  constructor <;> linarith

def box (n : Nat) : PointBox :=
  let v := nodeIndex n
  if v = 0 then (pointBounds 1, pointBounds 0)
  else (inputBox ⟨2*v.val-2, by omega⟩, inputBox ⟨2*v.val-1, by omega⟩)

def Encloses (b : PointBox) (p : Point) : Prop :=
  Exact.Interval.Contains b.1 p.1 ∧ Exact.Interval.Contains b.2 p.2

theorem vertex_mem (n : Nat) : Encloses (box n) (vertex n) := by
  by_cases h : nodeIndex n = 0
  · simp [Encloses, box, vertex, sourceNode, h, Exact.Interval.Contains, pointBounds]
  · simpa [Encloses, box, vertex, sourceNode, h] using
      And.intro (inputBox_mem ⟨2*(nodeIndex n).val-2, by omega⟩)
        (inputBox_mem ⟨2*(nodeIndex n).val-1, by omega⟩)

def diffBox (a b : PointBox) : PointBox := (subBounds a.1 b.1, subBounds a.2 b.2)

def crossBox (a b : PointBox) : Bounds :=
  subBounds (mulBounds a.1 b.2) (mulBounds a.2 b.1)

def dotBox (a b : PointBox) : Bounds :=
  addBounds (mulBounds a.1 b.1) (mulBounds a.2 b.2)

theorem diff_mem {a b : PointBox} {u v : Point} (hu : Encloses a u) (hv : Encloses b v) :
    Encloses (diffBox a b) (vsub u v) :=
  ⟨subBounds_contains hu.1 hv.1, subBounds_contains hu.2 hv.2⟩

theorem cross_mem {a b : PointBox} {u v : Point} (hu : Encloses a u) (hv : Encloses b v) :
    Exact.Interval.Contains (crossBox a b) (cross u v) :=
  subBounds_contains (mulBounds_contains hu.1 hv.2) (mulBounds_contains hu.2 hv.1)

theorem dot_mem {a b : PointBox} {u v : Point} (hu : Encloses a u) (hv : Encloses b v) :
    Exact.Interval.Contains (dotBox a b) (dot u v) :=
  addBounds_contains (mulBounds_contains hu.1 hv.1) (mulBounds_contains hu.2 hv.2)

def areaBox (i j k : Nat) : Bounds :=
  crossBox (diffBox (box j) (box i)) (diffBox (box k) (box i))

def positive (i j k : Nat) : Bool := decide (0 < (areaBox i j k).lo)

theorem positive_sound {i j k : Nat} (hc : positive i j k = true) :
    0 < orient (vertex i) (vertex j) (vertex k) := by
  unfold positive at hc
  have h : 0 < (areaBox i j k).lo := of_decide_eq_true hc
  have hr : (0 : ℝ) < ((areaBox i j k).lo : ℝ) := by exact_mod_cast h
  exact hr.trans_le (cross_mem (diff_mem (vertex_mem j) (vertex_mem i))
    (diff_mem (vertex_mem k) (vertex_mem i))).1

def stepCheck : Step → Bool
  | .insert a b c u => positive a b c && positive a b u && positive b c u && positive c a u
  | .flip a b c d => positive a b c && positive a c d && positive a b d && positive b c d
  | .edge .. | .merge .. => false

theorem step_sound {s : Step} (h : stepCheck s = true) : s.Valid vertex := by
  cases s with
  | insert a b c u =>
    simp only [stepCheck, Bool.and_eq_true, and_assoc] at h
    exact ⟨positive_sound h.1, positive_sound h.2.1,
      positive_sound h.2.2.1, positive_sound h.2.2.2⟩
  | flip a b c d =>
    simp only [stepCheck, Bool.and_eq_true, and_assoc] at h
    exact ⟨positive_sound h.1, positive_sound h.2.1,
      positive_sound h.2.2.1, positive_sound h.2.2.2⟩
  | edge _ _ _ _ => cases h
  | merge _ _ _ _ => cases h

def distanceCheck (wx wy : ℚ) (j : Nat) : Bool :=
  let d := diffBox (pointBounds wx, pointBounds wy) (box j)
  decide ((dotBox d d).hi ≤ (inputBox 62).lo)

theorem distance_sound {wx wy : ℚ} {j : Nat} (h : distanceCheck wx wy j = true) :
    sqDist ((wx : ℝ), (wy : ℝ)) (vertex j) ≤ radius^2 := by
  let d := diffBox (pointBounds wx, pointBounds wy) (box j)
  have hd := diff_mem (show Encloses (pointBounds wx, pointBounds wy) ((wx : ℝ),(wy : ℝ))
    from ⟨pointBounds_contains wx, pointBounds_contains wy⟩) (vertex_mem j)
  have hu := (dot_mem hd hd).2
  unfold distanceCheck at h
  have hq : (dotBox d d).hi ≤ (inputBox 62).lo := of_decide_eq_true h
  have hr : ((dotBox d d).hi : ℝ) ≤ ((inputBox 62).lo : ℝ) := by exact_mod_cast hq
  rw [radius_sq]
  have hh := hu.trans (hr.trans (inputBox_mem 62).1)
  simpa only [dot, vsub, sqDist, pow_two] using hh

/-- On the exterior side of an oriented unit chord, points of the disk lie in its cap. -/
theorem cap_of_side {a b p : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hpos : 0 < cross a b) (hp : inUnitDisk p) (hout : orient a b p ≤ 0) :
    CircularCap a b p := by
  have hne : a ≠ b := by
    rintro rfl
    have hz : cross a a = 0 := by unfold cross; ring
    linarith
  have hd := sqDist_pos hne
  have orth := unit_pair_orthogonal ha hb
  have hid : sqDist a b * (dot (vadd a b) p - dot (vadd a b) a) =
      -(2*cross a b) * orient a b p := by
    dsimp [dot, vadd, vsub, cross, orient, sqDist] at orth ⊢
    linear_combination -((b.1-a.1)*(p.1-a.1)+(b.2-a.2)*(p.2-a.2))*orth
  refine ⟨hp, ?_⟩
  by_contra! hbad
  have hn := mul_neg_of_pos_of_neg hd (sub_neg.mpr hbad)
  have hr := mul_nonneg_of_nonpos_of_nonpos (by linarith : -(2*cross a b) ≤ 0) hout
  linarith

end DiskCovering.N13.Upper
