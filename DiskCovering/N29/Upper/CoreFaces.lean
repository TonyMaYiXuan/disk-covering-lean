module

public import DiskCovering.N29.Upper.ActiveFaces
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Geometry.Basic.TriangleCoverage
public import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.N29.Upper.ActiveFaces
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.Geometry.Basic.GeneralPosition

@[expose] public section

namespace DiskCovering.N29.Upper
open Geometry.Basic (InTriangle PerturbationCurve circumcenter common_witness_covers cross sqNorm vsub)
open DiskCovering.N29.Upper.Root DiskCovering.N29.Root Exact.Interval

abbrev PairBox := Bounds × Bounds

def SlotBounds : Slot → Bounds
  | .zero => pointBounds 0
  | .pos j => coordBox (paramIndex j)
  | .neg j => negBounds (coordBox (paramIndex j))

def centerBox (i : Fin 29) : PairBox := (SlotBounds (slots i).1, SlotBounds (slots i).2)

def Encloses (u : PairBox) (p : Point) : Prop := Contains u.1 p.1 ∧ Contains u.2 p.2

theorem slot_contains {z : State} (hz : InBox z) (s : Slot) :
    Contains (SlotBounds s) (s.eval z) := by
  cases s with
  | zero => simpa only [SlotBounds, Slot.eval, Rat.cast_zero] using pointBounds_contains 0
  | pos j => exact hz (paramIndex j)
  | neg j => exact negBounds_contains (hz (paramIndex j))

theorem center_contains {z : State} (hz : InBox z) (i : Fin 29) :
    Encloses (centerBox i) (center z i) :=
  ⟨slot_contains hz _, slot_contains hz _⟩

def minusB (a b : PairBox) : PairBox := (subBounds a.1 b.1, subBounds a.2 b.2)

def crossB (u v : PairBox) : Bounds :=
  subBounds (mulBounds u.1 v.2) (mulBounds u.2 v.1)

def squareB (x : Bounds) : Bounds := mulBounds x x

def distB (a b : PairBox) : Bounds :=
  let d := minusB a b
  addBounds (squareB d.1) (squareB d.2)

theorem minus_contains {a b : PairBox} {p q : Point}
    (ha : Encloses a p) (hb : Encloses b q) : Encloses (minusB a b) (vsub p q) :=
  ⟨subBounds_contains ha.1 hb.1, subBounds_contains ha.2 hb.2⟩

theorem cross_contains {a b : PairBox} {p q : Point}
    (ha : Encloses a p) (hb : Encloses b q) : Contains (crossB a b) (cross p q) :=
  subBounds_contains (mulBounds_contains ha.1 hb.2) (mulBounds_contains ha.2 hb.1)

theorem square_contains {a : Bounds} {x : ℝ} (h : Contains a x) :
    Contains (squareB a) (x^2) := by
  rw [squareB, pow_two]
  exact mulBounds_contains h h

theorem dist_contains {a b : PairBox} {p q : Point}
    (ha : Encloses a p) (hb : Encloses b q) : Contains (distB a b) (sqDist p q) :=
  addBounds_contains (square_contains (subBounds_contains ha.1 hb.1))
    (square_contains (subBounds_contains ha.2 hb.2))

def areaB (a b c : PairBox) : Bounds := crossB (minusB b a) (minusB c a)

def clearanceB (a b c : PairBox) : Bounds :=
  subBounds (mulBounds (mulBounds (pointBounds 4) (squareB (areaB a b c)))
    (squareB (coordBox 29)))
    (mulBounds (mulBounds (distB a b) (distB a c)) (distB b c))

def rowCheck (i : Fin 39) : Bool :=
  let f := face i
  let a := centerBox f.1
  let b := centerBox f.2.1
  let c := centerBox f.2.2
  decide (0 < (areaB a b c).lo) &&
    match faceOrbit i with
    | some _ => true
    | none => decide (0 < (clearanceB a b c).lo)

def coreCheck : Bool := Finset.univ.checkAll rowCheck

theorem core_checked : coreCheck = true := by native_decide

theorem positive_of_lower {a : Bounds} {x : ℝ} (hp : 0 < a.lo) (h : Contains a x) :
    0 < x := lt_of_lt_of_le (by exact_mod_cast hp) h.1

theorem row_sound (z : State) (hb : InBox z) (hk : IsKKT z) (i : Fin 39)
    (ok : rowCheck i = true) :
    let a := center z (face i).1
    let b := center z (face i).2.1
    let c := center z (face i).2.2
    0 < cross (vsub b a) (vsub c a) ∧ triangle a b c ≤ (z 29)^2 := by
  dsimp only
  let f := face i
  let a := center z f.1
  let b := center z f.2.1
  let c := center z f.2.2
  have ha := center_contains hb f.1
  have hh := center_contains hb f.2.1
  have hc := center_contains hb f.2.2
  have harea := cross_contains (minus_contains hh ha) (minus_contains hc ha)
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp ok
  have hd : 0 < cross (vsub b a) (vsub c a) :=
    positive_of_lower (of_decide_eq_true u) harea
  refine ⟨hd, ?_⟩
  cases h : faceOrbit i with
  | some k => exact (active_face_equation z hk i k h).le
  | none =>
    have pos : 0 < (clearanceB (centerBox f.1) (centerBox f.2.1) (centerBox f.2.2)).lo := by
      simpa [h, f] using v
    have hc4 : Contains (pointBounds 4) (4 : ℝ) := by simpa using pointBounds_contains 4
    have margin := subBounds_contains
      (mulBounds_contains (mulBounds_contains hc4 (square_contains harea)) (square_contains (hb 29)))
      (mulBounds_contains (mulBounds_contains (dist_contains ha hh) (dist_contains ha hc))
        (dist_contains hh hc))
    have strict := positive_of_lower pos margin
    apply (div_le_iff₀ (show 0 < 4 * cross (vsub b a) (vsub c a)^2 by positivity)).2
    linarith only [strict]

/-- The explicit circumcenter used by the source model gives the same radius
as its contact equation for every genuinely noncollinear triple. -/
theorem circum_distance (a b c : Point) (h : cross (vsub b a) (vsub c a) ≠ 0) :
    sqDist (circumcenter a b c) a = triangle a b c := by
  dsimp only [circumcenter, sqDist, triangle]
  field_simp [h]
  dsimp [vsub, cross, sqNorm]; ring

theorem triangle_covered {a b c p : Point} {r : ℝ}
    (ha : 0 < cross (vsub b a) (vsub c a)) (hr : triangle a b c ≤ r^2)
    (hp : InTriangle a b c p) :
    sqDist p a ≤ r^2 ∨ sqDist p b ≤ r^2 ∨ sqDist p c ≤ r^2 := by
  have h0 := (circum_distance a b c ha.ne').trans_le hr
  obtain ⟨h1, h2⟩ := Geometry.Basic.PerturbationCurve.circum_equidistant a b c ha.ne'
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have hit := common_witness_covers Finset.univ w ![a,b,c] (circumcenter a b c) p r
    (fun j _ => hw j) hs hx hy (by
      intro j _
      fin_cases j
      · exact h0
      · exact h1 ▸ h0
      · exact h2 ▸ h0)
  obtain ⟨j, _, hj⟩ := hit
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

/-- All 39 original closed triangles, at every KKT zero in the stated box.
No selected-root existence lemma enters this module. -/
theorem core_faces_covered (z : State) (hb : InBox z) (hk : IsKKT z)
    (i : Fin 39) (p : Point)
    (hp : InTriangle (center z (face i).1) (center z (face i).2.1)
      (center z (face i).2.2) p) :
    ∃ j : Fin 29, sqDist p (center z j) ≤ (z 29)^2 := by
  have checked : ∀ j ∈ (Finset.univ : Finset (Fin 39)), rowCheck j = true :=
    (Finset.checkAll_eq_true _ _).mp core_checked
  obtain ⟨ha, hr⟩ := row_sound z hb hk i (checked i (Finset.mem_univ _))
  rcases triangle_covered ha hr hp with h | h | h
  · exact ⟨(face i).1, h⟩
  · exact ⟨(face i).2.1, h⟩
  · exact ⟨(face i).2.2, h⟩

end DiskCovering.N29.Upper
