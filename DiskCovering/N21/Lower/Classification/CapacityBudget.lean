module

public import DiskCovering.N21.Lower.Classification.BoundaryBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exact scalar budgets for the 21 disk reduction

This file proves the summation step, including the omitted-owner budget.  It
does not assume that a scalar relaxation is itself a geometric cover.  The
transport from an actual support cycle, and the analytic support lines, are
separate hypotheses at the point at which they are needed.
-/

namespace DiskCovering.N21.Lower.Classification.Capacity

open scoped BigOperators

noncomputable section

def U : ℝ := 131423 / 500000
def arcCap : ℝ := 84661117 / 1000000000

theorem U_eq_upperRadius : U = (upperRadius : ℝ) := by
  norm_num [U, upperRadius]

theorem arcCap_eq_boundaryArcCap : arcCap = (boundaryArcCap : ℝ) := by
  norm_num [arcCap, boundaryArcCap]

/-- Normalized lower bound for an owner's distance, at the fixed top radius. -/
def ownerDistance (a : ℝ) : ℝ :=
  (Real.cos (Real.pi * a) -
    Real.sqrt (U ^ 2 - Real.sin (Real.pi * a) ^ 2)) / U

inductive CapacityKind where
  | single
  | repeated
  | markedSingle
  | markedDouble
  | markedRepeated
  deriving DecidableEq

instance : Fintype CapacityKind where
  elems := {.single, .repeated, .markedSingle, .markedDouble, .markedRepeated}
  complete x := by cases x <;> simp

/-- The four functions F, G, J and M in SUPPORTED_CYCLE_CAPACITY. -/
def capacity (kind : CapacityKind) (a : ℝ) : ℝ :=
  match kind with
  | .single => Real.arcsin (1 / (ownerDistance a - 1)) / Real.pi
  | .repeated => Real.arcsin (2 / ownerDistance a) / Real.pi
  | .markedSingle =>
      (Real.arcsin (1 / (ownerDistance a - 1)) +
        Real.arccos ((ownerDistance a - 1) / 2)) / (2 * Real.pi)
  | .markedDouble =>
      Real.arccos ((ownerDistance a ^ 2 + 3) / (4 * ownerDistance a)) /
        Real.pi + 1 / 6
  | .markedRepeated => Real.arcsin (2 / ownerDistance a) / Real.pi

/-- The extra restriction for a marked owner follows from its actual common
witness with the disk containing the origin.  It must not be discarded. -/
def capacityDomain (kind : CapacityKind) (a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ Real.arcsin U / Real.pi ∧
    ((kind = .markedSingle ∨ kind = .markedDouble ∨ kind = .markedRepeated) →
      ownerDistance a ≤ 3)

def CapacityLine (kind : CapacityKind) (price intercept : ℝ) : Prop :=
  ∀ a, capacityDomain kind a → capacity kind a + price * a ≤ intercept

/-- A partition of the actual owner arcs.  Each owner occurs once: a repeated
support label still contributes only one entry in `usedArc`. -/
structure ArcPartition (owners used : ℕ) where
  used_le : used ≤ owners
  usedArc : Fin used → ℝ
  omittedArc : Fin (owners - used) → ℝ
  used_nonneg : ∀ i, 0 ≤ usedArc i
  used_le_cap : ∀ i, usedArc i ≤ arcCap
  omitted_nonneg : ∀ i, 0 ≤ omittedArc i
  omitted_le_cap : ∀ i, omittedArc i ≤ arcCap
  sum_one : (∑ i, usedArc i) + (∑ i, omittedArc i) = 1

theorem ArcPartition.used_sum_lower {B K : ℕ} (a : ArcPartition B K) :
    1 - ((B - K : ℕ) : ℝ) * arcCap ≤ ∑ i, a.usedArc i := by
  have ho : (∑ i, a.omittedArc i) ≤ ((B - K : ℕ) : ℝ) * arcCap := by
    calc
      (∑ i, a.omittedArc i) ≤ ∑ _i : Fin (B - K), arcCap :=
        Finset.sum_le_sum (fun i _ => a.omitted_le_cap i)
      _ = ((B - K : ℕ) : ℝ) * arcCap := by simp
  linarith [a.sum_one]

/-- A common price uses the same arc variables in every pointwise bound. -/
theorem priced_sum_le {ι : Type*} [Fintype ι] (a q b : ι → ℝ)
    (price lower : ℝ) (hp : 0 ≤ price) (ha : lower ≤ ∑ i, a i)
    (hline : ∀ i, q i + price * a i ≤ b i) :
    (∑ i, q i) ≤ (∑ i, b i) - price * lower := by
  have hs : (∑ i, q i) + price * (∑ i, a i) ≤ ∑ i, b i := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hline i))
  have hm := mul_le_mul_of_nonneg_left ha hp
  linarith

theorem exclude_priced {B K : ℕ} (a : ArcPartition B K)
    (kind : Fin K → CapacityKind) (price : ℝ) (intercept : CapacityKind → ℝ)
    (hp : 0 ≤ price)
    (hdomain : ∀ i, capacityDomain (kind i) (a.usedArc i))
    (hline : ∀ i, CapacityLine (kind i) price (intercept (kind i)))
    (hcycle : 1 ≤ ∑ i, capacity (kind i) (a.usedArc i))
    (hbudget : (∑ i, intercept (kind i)) -
      price * (1 - ((B - K : ℕ) : ℝ) * arcCap) < 1) : False := by
  have hs := priced_sum_le a.usedArc
    (fun i => capacity (kind i) (a.usedArc i))
    (fun i => intercept (kind i)) price
    (1 - ((B - K : ℕ) : ℝ) * arcCap) hp a.used_sum_lower
    (fun i => hline i _ (hdomain i))
  linarith

/-- Ordinary owner budgets after the group multiplicities have been counted.
Here `k` is the number of cycle edges and `K` the number of distinct owners. -/
def ordinaryBudget (B k K : ℕ) (price f g : ℝ) : ℝ :=
  (K : ℝ) * f + ((k - K : ℕ) : ℝ) * (g - f) -
    price * (1 - ((B - K : ℕ) : ℝ) * arcCap)

theorem ordinaryBudget_mono_edges {B k k' K : ℕ} {price f g : ℝ}
    (hkk : k ≤ k') (hfg : f ≤ g) :
    ordinaryBudget B k K price f g ≤ ordinaryBudget B k' K price f g := by
  have hk : ((k - K : ℕ) : ℝ) ≤ ((k' - K : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hkk K
  dsimp [ordinaryBudget]
  nlinarith

theorem ordinaryBudget_mono_owners {B k K K' : ℕ} {price f g : ℝ}
    (hKK : K ≤ K') (hKk : K' ≤ k) (hKB : K' ≤ B)
    (hcoef : 0 ≤ 2 * f - g - price * arcCap) :
    ordinaryBudget B k K price f g ≤ ordinaryBudget B k K' price f g := by
  have hKk' : K ≤ k := le_trans hKK hKk
  have hKB' : K ≤ B := le_trans hKK hKB
  have hcast : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hKK
  simp only [ordinaryBudget, Nat.cast_sub hKk, Nat.cast_sub hKk',
    Nat.cast_sub hKB, Nat.cast_sub hKB']
  nlinarith [mul_nonneg (sub_nonneg.mpr hcast) hcoef]

end

end DiskCovering.N21.Lower.Classification.Capacity
