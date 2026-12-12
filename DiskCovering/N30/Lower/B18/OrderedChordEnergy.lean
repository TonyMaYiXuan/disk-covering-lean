module

public import DiskCovering.Energy.Graph.RoundedSchurAngles
public import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OrderedChordEnergy

open scoped BigOperators
open Energy

structure Arc (n : ℕ) where
  src : Fin n
  dst : Fin n
  deriving DecidableEq, Repr

def divergence {n k : ℕ} (edges : Fin k → Arc n) (w : Fin k → ℚ) (v : Fin n) : ℚ :=
  (∑ i, if (edges i).dst = v then w i else 0) -
    ∑ i, if (edges i).src = v then w i else 0

theorem sum_by_vertex {n k : ℕ} (edges : Fin k → Arc n) (w : Fin k → ℚ)
    (x : Fin n → ℝ) :
    ∑ v, (divergence edges w v : ℝ)*x v =
      ∑ i, (w i : ℝ)*(x (edges i).dst-x (edges i).src) := by
  classical
  have push (f : Fin k → Fin n) :
      (∑ v, (∑ i, if f i = v then (w i : ℝ) else 0)*x v) =
        ∑ i, (w i : ℝ)*x (f i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [ite_mul]
  simp only [divergence,Rat.cast_sub,Rat.cast_sum,apply_ite,Rat.cast_zero,
    sub_mul,Finset.sum_sub_distrib,mul_sub,push]

structure Line (n : ℕ) where
  arc : Arc n
  conductance : ℚ
  slope : ℚ
  intercept : ℚ
  wrap : ℤ
  lo : ℚ
  hi : ℚ
  certificate : Energy.Graph.RoundedSchurAngles.Certificate

structure Transport (n : ℕ) where
  arc : Arc n
  flow : ℚ
  cost : ℚ

def physicalTurn {n : ℕ} (x : Fin n → ℝ) (l : Line n) : ℝ :=
  x l.arc.dst - x l.arc.src + l.wrap

def paidLower {n k t : ℕ} (l : Fin k → Line n) (f : Fin t → Transport n) : ℚ :=
  (∑ i, ((l i).slope * ((l i).wrap : ℚ) + (l i).intercept)) -
    ∑ i, (f i).flow * (f i).cost

def accepts {n k t : ℕ} (l : Fin k → Line n) (f : Fin t → Transport n) : Bool :=
  decide ((∀ i, Energy.Graph.RoundedSchurAngles.check (l i).conductance (l i).slope (l i).intercept
      (l i).lo (l i).hi (l i).certificate = true) ∧ (∀ i, 0 ≤ (f i).flow) ∧
    ∀ v, divergence (fun i => (l i).arc) (fun i => (l i).slope) v =
      -divergence (fun i => (f i).arc) (fun i => (f i).flow) v)

/-- Each chord's affine price and every transport constraint use the same physical
angles. The flow balance is checked at all eighteen anchors, before summing. -/
theorem paid_lower {n k t : ℕ} (l : Fin k → Line n) (f : Fin t → Transport n)
    (ha : accepts l f = true) (x : Fin n → ℝ)
    (hbox : ∀ i, ((l i).lo : ℝ) ≤ physicalTurn x (l i) ∧ physicalTurn x (l i) ≤ ((l i).hi : ℝ))
    (hcost : ∀ i, x (f i).arc.dst - x (f i).arc.src ≤ ((f i).cost : ℝ)) :
    (paidLower l f : ℝ) ≤ ∑ i, Energy.Graph.RoundedSchurAngles.energy (l i).conductance (physicalTurn x (l i)) := by
  obtain ⟨hline,hpositive,hbal⟩ := of_decide_eq_true ha
  have hlocal := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Energy.Graph.RoundedSchurAngles.sound _ _ _ _ _ _ (hline i) (hbox i))
  have hflow := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hcost i) (Rat.cast_nonneg.mpr (hpositive i)))
  have balance := sum_by_vertex (fun i => (l i).arc) (fun i => (l i).slope) x
  simp_rw [hbal, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib,
    sum_by_vertex (fun i => (f i).arc) (fun i => (f i).flow) x] at balance
  have splitSum : (∑ i, (((l i).slope : ℝ) * physicalTurn x (l i) + (l i).intercept)) =
      (∑ i, ((l i).slope : ℝ)*(x (l i).arc.dst-x (l i).arc.src)) +
        ∑ i, (((l i).slope : ℝ)*((l i).wrap : ℝ)+(l i).intercept) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [physicalTurn]
    ring
  rw [splitSum] at hlocal
  unfold paidLower
  push_cast
  linarith only [hlocal,hflow,balance]

/-- A valid lower price contradicts the realized original-rod energy whenever the
certified upper rod bill lies strictly below that price. -/
theorem excludes {n k t : ℕ} (l : Fin k → Line n) (f : Fin t → Transport n)
    (ha : accepts l f = true) (x : Fin n → ℝ)
    (hbox : ∀ i, ((l i).lo : ℝ) ≤ physicalTurn x (l i) ∧ physicalTurn x (l i) ≤ ((l i).hi : ℝ))
    (hcost : ∀ i, x (f i).arc.dst - x (f i).arc.src ≤ ((f i).cost : ℝ))
    {bill : ℝ} (hrod : (∑ i, Energy.Graph.RoundedSchurAngles.energy (l i).conductance (physicalTurn x (l i))) ≤ bill)
    (hstrict : bill < (paidLower l f : ℝ)) : False :=
  (not_lt_of_ge ((paid_lower l f ha x hbox hcost).trans hrod)) hstrict

end DiskCovering.N30.Lower.B18.OrderedChordEnergy
