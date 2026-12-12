module

public import DiskCovering.N15.Root.System
public import DiskCovering.N15.Upper.Data
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N15.Root.System
meta import DiskCovering.N15.Upper.Data
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Exact interval evaluation of the actual mesh certificate on the same
10⁻⁸⁰ root box.  The proof uses the shared rational-interval soundness kernel. -/
namespace DiskCovering.N15.Upper
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Exact.Interval Geometry.Rod.MeshCertificate

abbrev PointBounds := Bounds × Bounds

def PointContains (b : PointBounds) (p : Point) : Prop :=
  Exact.Interval.Contains b.1 p.1 ∧ Exact.Interval.Contains b.2 p.2

def coordinateBounds (i : ℕ) : Bounds :=
  if i < 148 then
    let m : ℚ := (Root.centerNumerators.getD i 0 : ℚ) / Root.centerDenominator
    ⟨m - 1 / 10 ^ 80, m + 1 / 10 ^ 80⟩
  else pointBounds 0

def nodeBounds (i : ℕ) : PointBounds :=
  if i = 0 then (pointBounds 1, pointBounds 0)
  else (coordinateBounds (2 * (i - 1)), coordinateBounds (2 * (i - 1) + 1))

def rationalPoint (p : ℚ × ℚ) : PointBounds := (pointBounds p.1, pointBounds p.2)

def subPoint (a b : PointBounds) : PointBounds :=
  (subBounds a.1 b.1, subBounds a.2 b.2)

def crossBounds (a b : PointBounds) : Bounds :=
  subBounds (mulBounds a.1 b.2) (mulBounds a.2 b.1)

def orientBounds (a b c : PointBounds) : Bounds :=
  crossBounds (subPoint b a) (subPoint c a)

def distanceBounds (a b : PointBounds) : Bounds :=
  let d := subPoint a b
  addBounds (mulBounds d.1 d.1) (mulBounds d.2 d.2)

theorem coordinateBounds_contains (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (i : ℕ) : Exact.Interval.Contains (coordinateBounds i) (Root.extend z i) := by
  by_cases hi : i < 148
  · have h := hz ⟨i, hi⟩
    simpa [coordinateBounds, hi, Root.extend, Root.tightBox, Root.box,
      Root.midpoint, Exact.Interval.Contains, Rat.cast_sub, Rat.cast_add,
      Rat.cast_div, Rat.cast_pow] using h
  · simp [coordinateBounds, Root.extend, hi, pointBounds, Exact.Interval.Contains]

theorem nodeBounds_contains (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (i : ℕ) : PointContains (nodeBounds i) (Root.node z i) := by
  by_cases hi : i = 0
  · simp [nodeBounds, Root.node, hi, PointContains, pointBounds, Exact.Interval.Contains]
  · exact ⟨by simpa [nodeBounds, Root.node, hi] using
        coordinateBounds_contains z hz (2 * (i - 1)),
      by simpa [nodeBounds, Root.node, hi] using
        coordinateBounds_contains z hz (2 * (i - 1) + 1)⟩

theorem rationalPoint_contains (p : ℚ × ℚ) :
    PointContains (rationalPoint p) ((p.1 : ℝ), (p.2 : ℝ)) :=
  ⟨pointBounds_contains _, pointBounds_contains _⟩

theorem subPoint_contains {a b : PointBounds} {p q : Point}
    (hp : PointContains a p) (hq : PointContains b q) :
    PointContains (subPoint a b) (vsub p q) :=
  ⟨subBounds_contains hp.1 hq.1, subBounds_contains hp.2 hq.2⟩

theorem crossBounds_contains {a b : PointBounds} {p q : Point}
    (hp : PointContains a p) (hq : PointContains b q) :
    Exact.Interval.Contains (crossBounds a b) (cross p q) :=
  subBounds_contains (mulBounds_contains hp.1 hq.2) (mulBounds_contains hp.2 hq.1)

theorem orientBounds_contains {a b c : PointBounds} {p q r : Point}
    (hp : PointContains a p) (hq : PointContains b q) (hr : PointContains c r) :
    Exact.Interval.Contains (orientBounds a b c) (orient p q r) :=
  crossBounds_contains (subPoint_contains hq hp) (subPoint_contains hr hp)

theorem distanceBounds_contains {a b : PointBounds} {p q : Point}
    (hp : PointContains a p) (hq : PointContains b q) :
    Exact.Interval.Contains (distanceBounds a b) (sqDist p q) := by
  have h := subPoint_contains hp hq
  simpa only [distanceBounds, sqDist, vsub, pow_two] using
    addBounds_contains (mulBounds_contains h.1 h.1) (mulBounds_contains h.2 h.2)

def checkOrientation (a b c : ℕ) : Bool :=
  decide (0 < (orientBounds (nodeBounds a) (nodeBounds b) (nodeBounds c)).lo)

def checkCross (a b : ℕ) : Bool :=
  decide (0 < (crossBounds (nodeBounds a) (nodeBounds b)).lo)

def checkStep : Step → Bool
  | .insert a b c u => checkOrientation a b c && checkOrientation a b u &&
      checkOrientation b c u && checkOrientation c a u
  | .flip a b c d => checkOrientation a b c && checkOrientation a c d &&
      checkOrientation a b d && checkOrientation b c d
  | .edge _ _ _ _ | .merge _ _ _ _ => false

def checkDistance (i : ℕ) (w : ℚ × ℚ) : Bool :=
  decide ((distanceBounds (nodeBounds i) (rationalPoint w)).hi <
    (coordinateBounds 76).lo)

def checkSlack (w : (ℕ × ℕ × ℕ) × (ℚ × ℚ)) : Bool :=
  checkDistance (11 + w.1.1) w.2 && checkDistance (11 + w.1.2.1) w.2 &&
    checkDistance (11 + w.1.2.2) w.2

def check : Bool :=
  meshSteps.all checkStep &&
  initialFaces.all (fun f => checkOrientation f.a f.b f.c) &&
  (List.finRange 11).all (fun i => checkCross i.val ((i.val + 1) % 11)) &&
  slackWitnesses.all checkSlack

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_check : check = true := by native_decide

theorem orientation_sound (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (a b c : ℕ) (h : checkOrientation a b c = true) :
    0 < orient (Root.node z a) (Root.node z b) (Root.node z c) := by
  have hb := orientBounds_contains (nodeBounds_contains z hz a)
    (nodeBounds_contains z hz b) (nodeBounds_contains z hz c)
  have hq : 0 < (orientBounds (nodeBounds a) (nodeBounds b) (nodeBounds c)).lo :=
    of_decide_eq_true h
  have hr : (0 : ℝ) < ((orientBounds (nodeBounds a) (nodeBounds b) (nodeBounds c)).lo : ℝ) := by
    exact_mod_cast hq
  exact hr.trans_le hb.1

theorem cross_sound (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (a b : ℕ) (h : checkCross a b = true) :
    0 < cross (Root.node z a) (Root.node z b) := by
  have hb := crossBounds_contains (nodeBounds_contains z hz a) (nodeBounds_contains z hz b)
  have hq : 0 < (crossBounds (nodeBounds a) (nodeBounds b)).lo := of_decide_eq_true h
  have hr : (0 : ℝ) < ((crossBounds (nodeBounds a) (nodeBounds b)).lo : ℝ) := by
    exact_mod_cast hq
  exact hr.trans_le hb.1

theorem step_sound (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (s : Step) (h : checkStep s = true) : s.Valid (Root.node z) := by
  cases s with
  | insert a b c u | flip a b c u =>
    simp only [checkStep, Bool.and_eq_true] at h
    exact ⟨orientation_sound z hz _ _ _ h.1.1.1,
      orientation_sound z hz _ _ _ h.1.1.2,
      orientation_sound z hz _ _ _ h.1.2,
      orientation_sound z hz _ _ _ h.2⟩
  | edge a b c u | merge a b c u => simp [checkStep] at h

theorem mesh_valid (z : Root.Vector) (hz : Root.tightBox.Contains z) :
    ∀ s ∈ meshSteps, s.Valid (Root.node z) := by
  have h := actual_check
  simp only [check, Bool.and_eq_true] at h
  intro s hs
  exact step_sound z hz s (List.all_eq_true.mp h.1.1.1 s hs)

theorem initial_orientation (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (f : Geometry.Rod.MeshCertificate.Face) (hf : f ∈ initialFaces) :
    0 < orient (Root.node z f.a) (Root.node z f.b) (Root.node z f.c) := by
  have h := actual_check
  simp only [check, Bool.and_eq_true] at h
  exact orientation_sound z hz _ _ _ (List.all_eq_true.mp h.1.1.2 f hf)

theorem boundary_cross (z : Root.Vector) (hz : Root.tightBox.Contains z) (i : Fin 11) :
    0 < cross (Root.node z i.val) (Root.node z ((i.val + 1) % 11)) := by
  have h := actual_check
  simp only [check, Bool.and_eq_true] at h
  exact cross_sound z hz _ _ (List.all_eq_true.mp h.1.2 i (by simp))

theorem checkedDistance_sound (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (i : ℕ) (w : ℚ × ℚ) (h : checkDistance i w = true) :
    sqDist (Root.node z i) ((w.1 : ℝ), (w.2 : ℝ)) < z 76 := by
  have hb := distanceBounds_contains (nodeBounds_contains z hz i) (rationalPoint_contains w)
  have ht := coordinateBounds_contains z hz 76
  have hq : (distanceBounds (nodeBounds i) (rationalPoint w)).hi <
      (coordinateBounds 76).lo := of_decide_eq_true h
  have hr : ((distanceBounds (nodeBounds i) (rationalPoint w)).hi : ℝ) <
      ((coordinateBounds 76).lo : ℝ) := by exact_mod_cast hq
  exact lt_of_le_of_lt hb.2 (hr.trans_le (by
    simpa only [show Root.extend z 76 = z 76 by rfl] using ht.1))

theorem slack_distance (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (w : (ℕ × ℕ × ℕ) × (ℚ × ℚ)) (hw : w ∈ slackWitnesses) :
    sqDist (Root.node z (11 + w.1.1)) ((w.2.1 : ℝ), (w.2.2 : ℝ)) < z 76 ∧
    sqDist (Root.node z (11 + w.1.2.1)) ((w.2.1 : ℝ), (w.2.2 : ℝ)) < z 76 ∧
    sqDist (Root.node z (11 + w.1.2.2)) ((w.2.1 : ℝ), (w.2.2 : ℝ)) < z 76 := by
  have h := actual_check
  simp only [check, Bool.and_eq_true] at h
  have hs := List.all_eq_true.mp h.2 w hw
  simp only [checkSlack, Bool.and_eq_true] at hs
  exact ⟨checkedDistance_sound z hz _ _ hs.1.1,
    checkedDistance_sound z hz _ _ hs.1.2,
    checkedDistance_sound z hz _ _ hs.2⟩

end DiskCovering.N15.Upper
