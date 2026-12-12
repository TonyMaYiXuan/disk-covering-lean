module

public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Energy.Graph.GraphEnergy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
Finite certificates for cyclic rotation/reflection of one closed angle
vector.  The certificate contains only index maps and integral periods.
Its checker proves the coefficient identity on every input gap.  Thus
neither phase closure nor the preservation of a continuous angle domain
is supplied as an unproved certificate field.
-/
namespace DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
open DiskCovering.Exact.Interval (GapAngleBox)

open scoped BigOperators

def mask {n : ℕ} (i k : Fin n) : ℚ := if k.val < i.val then 1 else 0

noncomputable def anglePrefix {n : ℕ} (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g 0 i.val

def Domain {n : ℕ} (cap : ℚ) (g : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ g i ∧ g i ≤ (cap : ℝ)) ∧ ∑ i, g i = 2*Real.pi

structure Data (n : ℕ) where
  reverse : Bool
  anchor : Fin n → Fin n
  gap : Fin n → Fin n
  inverseGap : Fin n → Fin n
  base : Fin n
  period : Fin n → ℤ

namespace Data
open DiskCovering.Exact.Interval (GapAngleBox)

def sign {n : ℕ} (d : Data n) : ℚ := if d.reverse then -1 else 1

def Valid {n : ℕ} (d : Data n) : Prop :=
  (∀ i, d.inverseGap (d.gap i) = i) ∧
  (∀ i, d.gap (d.inverseGap i) = i) ∧
  (∀ i k, mask i (d.inverseGap k) =
    d.sign*(mask (d.anchor i) k-mask d.base k)+(d.period i : ℚ))

instance {n : ℕ} (d : Data n) : Decidable d.Valid := by
  unfold Valid
  infer_instance

def check {n : ℕ} (d : Data n) : Bool := decide d.Valid

theorem check_sound {n : ℕ} {d : Data n} (h : d.check = true) : d.Valid :=
  of_decide_eq_true h

def gapEquiv {n : ℕ} (d : Data n) (h : d.Valid) : Fin n ≃ Fin n where
  toFun := d.gap
  invFun := d.inverseGap
  left_inv := h.1
  right_inv := h.2.1

theorem sum_gap {n : ℕ} (d : Data n) (h : d.Valid) (g : Fin n → ℝ) :
    ∑ i, g (d.gap i) = ∑ i, g i :=
  Equiv.sum_comp (d.gapEquiv h) g

theorem domain {n : ℕ} (d : Data n) (h : d.Valid) {cap : ℚ}
    {g : Fin n → ℝ} (hg : Domain cap g) : Domain cap (fun i => g (d.gap i)) := by
  exact ⟨fun i => hg.1 _, by rw [d.sum_gap h, hg.2]⟩

private theorem prefix_eq_sum {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    anglePrefix g i = ∑ k, (mask i k : ℝ)*g k := by
  unfold anglePrefix DiskCovering.Exact.Interval.GapAngleBox.segmentSumR
  change (∑ k : Fin n, if 0 ≤ k.val ∧ k.val < i.val then g k else 0) = _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val < i.val <;> simp [mask, hk]

/-- One coefficient identity transports every gap vector, including
degenerate gaps. The period term uses exactly its total sum. -/
theorem prefix_identity {n : ℕ} (d : Data n) (h : d.Valid)
    (g : Fin n → ℝ) (i : Fin n) :
    anglePrefix (fun j => g (d.gap j)) i =
      (d.sign : ℝ)*(anglePrefix g (d.anchor i)-anglePrefix g d.base)+
        (d.period i : ℝ)*(∑ j, g j) := by
  have hperm := Equiv.sum_comp (d.gapEquiv h)
    (fun k => (mask i (d.inverseGap k) : ℝ)*g k)
  change (∑ j, (mask i (d.inverseGap (d.gap j)) : ℝ)*g (d.gap j)) =
    ∑ k, (mask i (d.inverseGap k) : ℝ)*g k at hperm
  have hsum : (∑ j, (mask i j : ℝ)*g (d.gap j)) =
      ∑ k, (mask i (d.inverseGap k) : ℝ)*g k := by
    simpa only [h.1] using hperm
  rw [prefix_eq_sum, hsum]
  have hc (k : Fin n) : (mask i (d.inverseGap k) : ℝ) =
      (d.sign : ℝ)*((mask (d.anchor i) k : ℝ)-(mask d.base k : ℝ))+
        (d.period i : ℝ) := by
    exact_mod_cast h.2.2 i k
  calc
    (∑ k, (mask i (d.inverseGap k) : ℝ)*g k) =
        ∑ k, ((d.sign : ℝ)*((mask (d.anchor i) k : ℝ)*g k-
          (mask d.base k : ℝ)*g k)+(d.period i : ℝ)*g k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hc]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← prefix_eq_sum, ← prefix_eq_sum]

end Data

noncomputable def circle (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

def reflect (reverse : Bool) (p : Point) : Point :=
  if reverse then (p.1,-p.2) else p

theorem sqDist_reflect (reverse : Bool) (p q : Point) :
    sqDist (reflect reverse p) (reflect reverse q) = sqDist p q := by
  cases reverse
  · simp [reflect]
  · simp [reflect, sqDist]
    ring

theorem reflect_circle {n : ℕ} (d : Data n) (θ : ℝ) :
    reflect d.reverse (circle θ) = circle ((d.sign : ℝ)*θ) := by
  cases hr : d.reverse <;> simp [reflect, Data.sign, circle, hr, Real.cos_neg, Real.sin_neg]

/-- The same plane reflection is used for every anchor, center and face
witness. A single phase is shared by every anchor after reindexing. -/
theorem circle_transport {n : ℕ} (d : Data n) (hd : d.Valid)
    (g : Fin n → ℝ) (hperiod : ∑ i, g i = 2*Real.pi)
    (φ : ℝ) (i : Fin n) :
    reflect d.reverse (circle (φ+anglePrefix g (d.anchor i))) =
      circle ((d.sign : ℝ)*(φ+anglePrefix g d.base)+
        anglePrefix (fun j => g (d.gap j)) i) := by
  rw [reflect_circle, d.prefix_identity hd, hperiod]
  have he : (d.sign : ℝ)*(φ+anglePrefix g d.base)+
      ((d.sign : ℝ)*(anglePrefix g (d.anchor i)-anglePrefix g d.base)+
        (d.period i : ℝ)*(2*Real.pi)) =
      (d.sign : ℝ)*(φ+anglePrefix g (d.anchor i))+(d.period i : ℝ)*(2*Real.pi) := by ring
  rw [he]
  apply Prod.ext
  · exact (Real.cos_add_int_mul_two_pi _ _).symm
  · exact (Real.sin_add_int_mul_two_pi _ _).symm

end DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
