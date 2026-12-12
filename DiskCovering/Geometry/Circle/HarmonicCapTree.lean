module

public import DiskCovering.Geometry.Circle.HarmonicCapEnvelope
public import DiskCovering.Exact.Interval.IntervalPolynomial
public import DiskCovering.Exact.Interval.InverseTrigUpper

@[expose] public section

/-! Rational subdivision trees for the complete harmonic circle-cap function.
The four polynomial coefficients and inverse coefficient are intervals;
thus a single accepted tree proves its bound for every retained parameter
which simultaneously lies in those intervals.  Derivative leaves include
the endpoints, including the singular derivative endpoint `s = 2`, by
continuity of the original cap function. -/
namespace DiskCovering.Geometry.Circle.HarmonicCapTree
open Exact.Interval Exact.Interval.IntervalPolynomial DiskCovering.Geometry.Circle.HarmonicCapEnvelope

def midpoint (a : Bounds) : ℚ := (a.lo + a.hi) / 2
def leftHalf (a : Bounds) : Bounds := ⟨a.lo, midpoint a⟩
def rightHalf (a : Bounds) : Bounds := ⟨midpoint a, a.hi⟩

theorem midpoint_cases {a : Bounds} {x : ℝ} (hx : Contains a x) :
    Contains (leftHalf a) x ∨ Contains (rightHalf a) x := by
  rcases le_total x (midpoint a : ℝ) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

def coefficients (a : Fin 4 → Bounds) : List Bounds := [a 0, a 1, a 2, a 3]
def actualCoefficients (a : Fin 4 → ℝ) : List ℝ := [a 0, a 1, a 2, a 3]
def seriesBounds (a : Fin 4 → Bounds) (z s : Bounds) : Bounds :=
  addBounds (enclose (coefficients a) s) (mulBounds z (positiveInverse s))
def derivativeCoefficients (a : Fin 4 → Bounds) (z : Bounds) : List Bounds :=
  [scaleBounds z (-4), pointBounds 0,
    subBounds (scaleBounds (a 1) 4) (pointBounds 2),
    subBounds (scaleBounds (a 2) 8) (a 0),
    subBounds (scaleBounds (a 3) 12) (scaleBounds (a 1) 2),
    scaleBounds (a 2) (-3), scaleBounds (a 3) (-4)]
def derivativeBounds (a : Fin 4 → Bounds) (z s : Bounds) : Bounds :=
  enclose (derivativeCoefficients a z) s

theorem seriesBounds_sound {a : Fin 4 → Bounds} {z box : Bounds}
    {actual : Fin 4 → ℝ} {actualZ s : ℝ}
    (ha : ∀ i, Contains (a i) (actual i)) (hz : Contains z actualZ)
    (hbox : 0 < box.lo) (hs : Contains box s) :
    Contains (seriesBounds a z box) (series actual actualZ s) := by
  have hp := enclose_sound
    (List.Forall₂.cons (ha 0) (List.Forall₂.cons (ha 1)
      (List.Forall₂.cons (ha 2) (List.Forall₂.cons (ha 3) List.Forall₂.nil)))) hs
  have hi := mulBounds_contains hz (positiveInverse_sound hbox hs)
  have h := addBounds_contains hp hi
  rw [show evaluate [actual 0, actual 1, actual 2, actual 3] s + actualZ * s⁻¹ =
      series actual actualZ s by
    simp only [evaluate, List.foldr_cons, List.foldr_nil, mul_zero, add_zero,
      series, div_eq_mul_inv]
    ring] at h
  exact h

theorem derivativeBounds_sound {a : Fin 4 → Bounds} {z box : Bounds}
    {actual : Fin 4 → ℝ} {actualZ s : ℝ}
    (ha : ∀ i, Contains (a i) (actual i)) (hz : Contains z actualZ)
    (hs : Contains box s) :
    Contains (derivativeBounds a z box) (derivativeNumerator actual actualZ s) := by
  have h0 : Contains (scaleBounds z (-4)) (-4 * actualZ) := by
    simpa using scale_left_sound hz (-4)
  have h2 : Contains (subBounds (scaleBounds (a 1) 4) (pointBounds 2))
      (4 * actual 1 - 2) := by
    exact subBounds_contains (scale_left_sound (ha 1) 4) (pointBounds_contains 2)
  have h3 : Contains (subBounds (scaleBounds (a 2) 8) (a 0))
      (8 * actual 2 - actual 0) :=
    subBounds_contains (scale_left_sound (ha 2) 8) (ha 0)
  have h4 : Contains (subBounds (scaleBounds (a 3) 12) (scaleBounds (a 1) 2))
      (12 * actual 3 - 2 * actual 1) :=
    subBounds_contains (scale_left_sound (ha 3) 12) (scale_left_sound (ha 1) 2)
  have h5 : Contains (scaleBounds (a 2) (-3)) (-3 * actual 2) := by
    simpa using scale_left_sound (ha 2) (-3)
  have h6 : Contains (scaleBounds (a 3) (-4)) (-4 * actual 3) := by
    simpa using scale_left_sound (ha 3) (-4)
  have h := enclose_sound (List.Forall₂.cons h0
    (List.Forall₂.cons (pointBounds_contains 0) (List.Forall₂.cons h2
      (List.Forall₂.cons h3 (List.Forall₂.cons h4
        (List.Forall₂.cons h5 (List.Forall₂.cons h6 List.Forall₂.nil))))))) hs
  rw [show evaluate [-4 * actualZ, ((0 : ℚ) : ℝ), 4 * actual 1 - 2, 8 * actual 2 - actual 0,
      12 * actual 3 - 2 * actual 1, -3 * actual 2, -4 * actual 3] s =
      derivativeNumerator actual actualZ s by
    simp only [evaluate, List.foldr_cons, List.foldr_nil, Rat.cast_zero, derivativeNumerator]
    ring] at h
  exact h

structure ValueCertificate where
  angle : ℚ
  root : Bounds
  deriving Repr, DecidableEq

def ValueCertificate.check (v : ValueCertificate) (a : Fin 4 → Bounds)
    (z s : Bounds) (bound : ℚ) : Bool :=
  decide (0 < s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2 ∧
    0 ≤ v.root.lo ∧ 0 ≤ v.root.hi ∧
    v.root.lo ^ 2 ≤ 1 - s.hi ^ 2 / 4 ∧
    1 - s.lo ^ 2 / 4 ≤ v.root.hi ^ 2 ∧
    v.angle + (mulBounds v.root (seriesBounds a z s)).hi ≤ bound) &&
  Exact.Interval.InverseTrigUpper.acosCheck (s.lo / 2) v.angle

theorem ValueCertificate.sound {v : ValueCertificate} {a : Fin 4 → Bounds}
    {z box : Bounds} {bound : ℚ} (h : v.check a z box bound = true)
    {actual : Fin 4 → ℝ} {actualZ s : ℝ}
    (ha : ∀ i, Contains (a i) (actual i)) (hz : Contains z actualZ)
    (hs : Contains box s) : value actual actualZ s ≤ (bound : ℝ) := by
  obtain ⟨hfinite, hacos⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hlo, horder, hhi, hr0, hr1, hrlo, hrhi, hbudget⟩ := of_decide_eq_true hfinite
  have hloR : (0 : ℝ) < box.lo := by exact_mod_cast hlo
  have hhiR : (box.hi : ℝ) ≤ 2 := by exact_mod_cast hhi
  have hs0 : 0 < s := hloR.trans_le hs.1
  have hrootInput : Contains ⟨1 - box.hi ^ 2 / 4, 1 - box.lo ^ 2 / 4⟩
      (1 - s ^ 2 / 4) := by
    constructor <;> push_cast <;> nlinarith [hs.1, hs.2]
  have hrootCheck : CheckSqrt ⟨1 - box.hi ^ 2 / 4, 1 - box.lo ^ 2 / 4⟩ v.root := by
    refine ⟨?_, hr0, hr1, hrlo, hrhi⟩
    have hbox : 0 < box.hi := hlo.trans_le horder
    nlinarith
  have hroot := Exact.Interval.sqrt hrootCheck hrootInput
  have hproduct := mulBounds_contains hroot (seriesBounds_sound ha hz hlo hs)
  have hangle := Exact.Interval.InverseTrigUpper.acos_sound hacos
    (show ((box.lo / 2 : ℚ) : ℝ) ≤ s / 2 by push_cast; linarith [hs.1])
  have hbudgetR : (v.angle : ℝ) + (mulBounds v.root (seriesBounds a z box)).hi ≤ bound := by
    exact_mod_cast hbudget
  exact (add_le_add hangle hproduct.2).trans hbudgetR

inductive Mode where
  | direct | increasing | decreasing
  deriving Repr, DecidableEq

inductive Tree where
  | leaf (mode : Mode) (certificate : ValueCertificate)
  | split (left right : Tree)
  deriving Repr, DecidableEq

def Tree.check (a : Fin 4 → Bounds) (z s : Bounds) (bound : ℚ) : Tree → Bool
  | .leaf .direct v => v.check a z s bound
  | .leaf .increasing v =>
      decide (0 < s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2 ∧
        0 ≤ (derivativeBounds a z s).lo) && v.check a z (pointBounds s.hi) bound
  | .leaf .decreasing v =>
      decide (0 < s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 2 ∧
        (derivativeBounds a z s).hi ≤ 0) && v.check a z (pointBounds s.lo) bound
  | .split left right => left.check a z (leftHalf s) bound &&
      right.check a z (rightHalf s) bound

theorem Tree.sound (tree : Tree) {a : Fin 4 → Bounds} {z box : Bounds} {bound : ℚ}
    (h : tree.check a z box bound = true)
    {actual : Fin 4 → ℝ} {actualZ s : ℝ}
    (ha : ∀ i, Contains (a i) (actual i)) (hz : Contains z actualZ)
    (hs : Contains box s) : value actual actualZ s ≤ (bound : ℝ) := by
  induction tree generalizing box with
  | leaf mode v =>
    cases mode with
    | direct => exact ValueCertificate.sound h ha hz hs
    | increasing =>
      obtain ⟨hf, hv⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hlo, horder, hhi, hderiv⟩ := of_decide_eq_true hf
      have hloR : (0 : ℝ) < box.lo := by exact_mod_cast hlo
      have hhiR : (box.hi : ℝ) ≤ 2 := by exact_mod_cast hhi
      have hmono := value_monotoneOn actual actualZ (lo := box.lo) (hi := box.hi) hloR hhiR
        (fun q hq => by
          have hd := (derivativeBounds_sound ha hz hq).1
          exact (show (0 : ℝ) ≤ (derivativeBounds a z box).lo by exact_mod_cast hderiv).trans hd)
      have he := ValueCertificate.sound hv ha hz (pointBounds_contains box.hi)
      exact (hmono hs ⟨by exact_mod_cast horder, le_rfl⟩ hs.2).trans he
    | decreasing =>
      obtain ⟨hf, hv⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hlo, horder, hhi, hderiv⟩ := of_decide_eq_true hf
      have hloR : (0 : ℝ) < box.lo := by exact_mod_cast hlo
      have hhiR : (box.hi : ℝ) ≤ 2 := by exact_mod_cast hhi
      have hmono := value_antitoneOn actual actualZ (lo := box.lo) (hi := box.hi) hloR hhiR
        (fun q hq => by
          have hd := (derivativeBounds_sound ha hz hq).2
          exact hd.trans (show ((derivativeBounds a z box).hi : ℝ) ≤ 0 by exact_mod_cast hderiv))
      have he := ValueCertificate.sound hv ha hz (pointBounds_contains box.lo)
      exact (hmono ⟨le_rfl, by exact_mod_cast horder⟩ hs hs.1).trans he
  | split left right ihl ihr =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rcases midpoint_cases hs with hs | hs
    · exact ihl hl hs
    · exact ihr hr hs

end DiskCovering.Geometry.Circle.HarmonicCapTree
