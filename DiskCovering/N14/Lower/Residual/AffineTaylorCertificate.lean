module

public import DiskCovering.N14.Lower.Residual.PhaseBudget
public import DiskCovering.N14.Lower.Residual.AffineQuadratic
public import DiskCovering.N14.Lower.Residual.SecondOrder
public import DiskCovering.Exact.Interval.UnitTurnCosineBounds
public import DiskCovering.Exact.Interval.ShiftedTrigBounds

@[expose] public section

/-! One continuous Taylor consumer for all seven original energy branches.
The numerical checker binds its phases, first derivatives and quadratic
coefficients to the same exact cosine polynomial. The domain is closed.
In particular, no stationary point or interior-slack premise is required. -/

namespace DiskCovering.N14.Lower.Residual.AffineTaylor
open scoped BigOperators
open Exact.Interval

structure Certificate (n d m s : ℕ) where
  frequency : Fin m → Fin d → ℤ
  coefficient : Fin m → ℚ
  base : Fin d → ℚ
  constant : Fin n → ℚ
  direction : Fin n → Fin d → ℚ
  slack : Fin s → Fin n → ℚ
  phaseBudget : DiskCovering.N14.Lower.Residual.PhaseBudget.Certificate n m s
  baseShift : Fin m → Fin 5
  baseCosine : Fin m → Bounds
  baseSine : Fin m → Bounds
  modeCosine : Fin m → Bounds
  modeLower : Fin m → ℚ
  correction : Fin d → Fin d → ℚ
  lower : Fin n → Fin n → ℚ
  target : ℚ

def basePhase {n d m s : ℕ} (c : Certificate n d m s) (k : Fin m) : ℚ :=
  ∑ j, (c.frequency k j : ℚ)*c.base j

def slope {n d m s : ℕ} (c : Certificate n d m s) (k : Fin m) (i : Fin n) : ℚ :=
  ∑ j, (c.frequency k j : ℚ)*c.direction i j

def phaseCoefficient {n d m s : ℕ} (c : Certificate n d m s)
    (k : Fin m) (i : Fin n) : ℚ :=
  basePhase c k*c.constant i+slope c k i

def sumBounds {m : ℕ} (a : Fin m → Bounds) : Bounds :=
  ⟨∑ k, (a k).lo, ∑ k, (a k).hi⟩

def piBounds : Bounds :=
  ⟨314159265358979323846 / 10^20,314159265358979323847 / 10^20⟩

def valueBounds {n d m s : ℕ} (c : Certificate n d m s) : Bounds :=
  subBounds (sumBounds (fun k => scaleBounds (c.baseCosine k) (c.coefficient k)))
    (pointBounds c.target)

def firstBounds {n d m s : ℕ} (c : Certificate n d m s) (i : Fin n) : Bounds :=
  sumBounds (fun k => scaleBounds (c.baseSine k) (-c.coefficient k*slope c k i))

def pulledCorrection {n d m s : ℕ} (c : Certificate n d m s)
    (i j : Fin n) : ℚ :=
  ∑ k, ∑ l, c.correction k l*c.direction i k*c.direction j l

def entryBounds {n d m s : ℕ} (c : Certificate n d m s) (i j : Fin n) : Bounds :=
  subBounds
    (addBounds (scaleBounds (valueBounds c) (c.constant i*c.constant j))
      (mulBounds piBounds
        (addBounds (scaleBounds (firstBounds c i) (c.constant j))
          (scaleBounds (firstBounds c j) (c.constant i)))))
    (scaleBounds (mulBounds piBounds piBounds) (2*pulledCorrection c i j))

def check {n d m s : ℕ} (c : Certificate n d m s) : Bool := decide (
  DiskCovering.N14.Lower.Residual.PhaseBudget.check c.phaseBudget c.constant c.slack (phaseCoefficient c) = true ∧
  (∀ k, Exact.Interval.ShiftedTrig.checkCosTurn (basePhase c k) (c.baseShift k)
      (c.baseCosine k).lo (c.baseCosine k).hi = true ∧
    Exact.Interval.ShiftedTrig.checkSinTurn (basePhase c k) (c.baseShift k)
      (c.baseSine k).lo (c.baseSine k).hi = true ∧
    c.phaseBudget.lower k ≤ basePhase c k ∧ basePhase c k ≤ c.phaseBudget.upper k ∧
    Exact.Interval.UnitTurnCosine.check (-c.phaseBudget.upper k) (-c.phaseBudget.lower k)
      (c.modeCosine k).lo (c.modeCosine k).hi = true ∧
    c.modeLower k ≤ (scaleBounds (c.modeCosine k) (-c.coefficient k)).lo) ∧
  (∀ i j, c.lower i j ≤ (entryBounds c i j).lo))

noncomputable section

def baseAngle {n d m s : ℕ} (c : Certificate n d m s) (j : Fin d) : ℝ :=
  2*Real.pi*(c.base j : ℝ)

def directionAngle {n d m s : ℕ} (c : Certificate n d m s)
    (y : Fin n → ℝ) (j : Fin d) : ℝ :=
  2*Real.pi*∑ i, (c.direction i j : ℝ)*y i

def angle {n d m s : ℕ} (c : Certificate n d m s)
    (y : Fin n → ℝ) (j : Fin d) : ℝ :=
  2*Real.pi*((c.base j : ℝ)+∑ i, (c.direction i j : ℝ)*y i)

def realEntry {n d m s : ℕ} (c : Certificate n d m s) (i j : Fin n) : ℝ :=
  (DiskCovering.Energy.Analytic.CosinePolynomial.evaluate (fun k t => (c.frequency k t : ℝ))
      (fun k => (c.coefficient k : ℝ)) (baseAngle c)-(c.target : ℝ)) *
        (c.constant i : ℝ)*c.constant j +
    Real.pi*(DiskCovering.Energy.Analytic.CosinePolynomial.first (fun k t => (c.frequency k t : ℝ))
      (fun k => (c.coefficient k : ℝ)) (baseAngle c)
        (fun t => (c.direction i t : ℝ))*(c.constant j : ℝ)+
      DiskCovering.Energy.Analytic.CosinePolynomial.first (fun k t => (c.frequency k t : ℝ))
        (fun k => (c.coefficient k : ℝ)) (baseAngle c)
          (fun t => (c.direction j t : ℝ))*(c.constant i : ℝ))-
    2*Real.pi^2*(pulledCorrection c i j : ℝ)

theorem sumBounds_sound {m : ℕ} (a : Fin m → Bounds) (x : Fin m → ℝ)
    (hx : ∀ k, Contains (a k) (x k)) : Contains (sumBounds a) (∑ k, x k) := by
  constructor <;> simp only [sumBounds,Rat.cast_sum]
  · exact Finset.sum_le_sum (fun k _ => (hx k).1)
  · exact Finset.sum_le_sum (fun k _ => (hx k).2)

theorem piBounds_sound : Contains piBounds Real.pi := by
  constructor
  · change ((314159265358979323846 / 10^20 : ℚ) : ℝ) ≤ Real.pi
    norm_num
    have h := Real.pi_gt_d20
    norm_num at h
    exact h.le
  · change Real.pi ≤ ((314159265358979323847 / 10^20 : ℚ) : ℝ)
    norm_num
    have h := Real.pi_lt_d20
    norm_num at h
    exact h.le

theorem base_phase {n d m s : ℕ} (c : Certificate n d m s) (k : Fin m) :
    DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ)) (baseAngle c) =
      2*Real.pi*(basePhase c k : ℝ) := by
  simp only [DiskCovering.Energy.Analytic.CosinePolynomial.phase,baseAngle,basePhase,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem slope_cast {n d m s : ℕ} (c : Certificate n d m s)
    (k : Fin m) (i : Fin n) :
    (slope c k i : ℝ) = DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ))
      (fun j => (c.direction i j : ℝ)) := by
  simp only [slope,DiskCovering.Energy.Analytic.CosinePolynomial.phase,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]

theorem direction_phase {n d m s : ℕ} (c : Certificate n d m s)
    (y : Fin n → ℝ) (k : Fin m) :
    DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ)) (directionAngle c y) =
      2*Real.pi*DiskCovering.N14.Lower.Residual.PhaseBudget.linear (slope c k) y := by
  rw [show directionAngle c y = fun j => (2*Real.pi)*
    DiskCovering.N14.Lower.Residual.AffineQuadratic.combine (fun i t => (c.direction i t : ℝ)) y j by rfl,
    DiskCovering.N14.Lower.Residual.AffineQuadratic.phase_scale]
  congr 1
  change DiskCovering.N14.Lower.Residual.AffineQuadratic.linear (fun j => (c.frequency k j : ℝ))
    (DiskCovering.N14.Lower.Residual.AffineQuadratic.combine (fun i t => (c.direction i t : ℝ)) y) = _
  rw [DiskCovering.N14.Lower.Residual.AffineQuadratic.linear_combine]
  simp only [DiskCovering.N14.Lower.Residual.AffineQuadratic.linear,DiskCovering.N14.Lower.Residual.PhaseBudget.linear,slope,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]

theorem phase_coefficient {n d m s : ℕ} (c : Certificate n d m s)
    (y : Fin n → ℝ) (hnormal : DiskCovering.N14.Lower.Residual.PhaseBudget.linear c.constant y=1) (k : Fin m) :
    DiskCovering.N14.Lower.Residual.PhaseBudget.linear (phaseCoefficient c k) y =
      (basePhase c k : ℝ)+DiskCovering.N14.Lower.Residual.PhaseBudget.linear (slope c k) y := by
  have hsplit : DiskCovering.N14.Lower.Residual.PhaseBudget.linear (phaseCoefficient c k) y =
      (basePhase c k : ℝ)*DiskCovering.N14.Lower.Residual.PhaseBudget.linear c.constant y+
        DiskCovering.N14.Lower.Residual.PhaseBudget.linear (slope c k) y := by
    simp only [DiskCovering.N14.Lower.Residual.PhaseBudget.linear,phaseCoefficient,Rat.cast_add,Rat.cast_mul,
      add_mul,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit,hnormal,mul_one]

theorem line_phase {n d m s : ℕ} (c : Certificate n d m s)
    (y : Fin n → ℝ) (hnormal : DiskCovering.N14.Lower.Residual.PhaseBudget.linear c.constant y=1)
    (t : ℝ) (k : Fin m) :
    DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ))
      (DiskCovering.Energy.Analytic.CosinePolynomial.line (baseAngle c) (directionAngle c y) t) =
      2*Real.pi*((1-t)*(basePhase c k : ℝ)+
        t*DiskCovering.N14.Lower.Residual.PhaseBudget.linear (phaseCoefficient c k) y) := by
  have hsplit : DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ))
      (DiskCovering.Energy.Analytic.CosinePolynomial.line (baseAngle c) (directionAngle c y) t) =
      DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ)) (baseAngle c)+
        t*DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ))
          (directionAngle c y) := by
    simp only [DiskCovering.Energy.Analytic.CosinePolynomial.phase,DiskCovering.Energy.Analytic.CosinePolynomial.line,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit,base_phase,direction_phase,phase_coefficient c y hnormal]
  ring

theorem mode_lower {n d m s : ℕ} (c : Certificate n d m s)
    (hc : check c=true) (y : Fin n → ℝ)
    (hnormal : DiskCovering.N14.Lower.Residual.PhaseBudget.linear c.constant y=1)
    (hslack : ∀ l, 0 ≤ DiskCovering.N14.Lower.Residual.PhaseBudget.linear (c.slack l) y)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin m) :
    (c.modeLower k : ℝ) ≤ -(c.coefficient k : ℝ)*Real.cos
      (DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun j => (c.frequency k j : ℝ))
        (DiskCovering.Energy.Analytic.CosinePolynomial.line (baseAngle c) (directionAngle c y) t)) := by
  rcases of_decide_eq_true hc with ⟨hbudget,hmodes,hentry⟩
  rcases hmodes k with ⟨hcos,hsin,hbaselo,hbasehi,hrange,hlower⟩
  have hp := DiskCovering.N14.Lower.Residual.PhaseBudget.sound c.phaseBudget c.constant c.slack
    (phaseCoefficient c) hbudget y hnormal hslack k
  have hb : (c.phaseBudget.lower k : ℝ) ≤ (basePhase c k : ℝ) ∧
      (basePhase c k : ℝ) ≤ c.phaseBudget.upper k :=
    ⟨by exact_mod_cast hbaselo,by exact_mod_cast hbasehi⟩
  have hmix : (c.phaseBudget.lower k : ℝ) ≤
      (1-t)*(basePhase c k : ℝ)+t*DiskCovering.N14.Lower.Residual.PhaseBudget.linear (phaseCoefficient c k) y ∧
      (1-t)*(basePhase c k : ℝ)+t*DiskCovering.N14.Lower.Residual.PhaseBudget.linear (phaseCoefficient c k) y ≤
        (c.phaseBudget.upper k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left hp.1 ht.1
    have h3 := mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr ht.2)
    have h4 := mul_le_mul_of_nonneg_left hp.2 ht.1
    constructor <;> nlinarith
  have htrig := Exact.Interval.UnitTurnCosine.negative_sound _ _ _ _ hrange _ hmix
  have hmul := scaleBounds_contains htrig (-c.coefficient k)
  have hlowR : (c.modeLower k : ℝ) ≤
      (scaleBounds (c.modeCosine k) (-c.coefficient k)).lo := by exact_mod_cast hlower
  rw [line_phase c y hnormal]
  have h := hlowR.trans hmul.1
  push_cast at h
  nlinarith only [h]

theorem value_contains {n d m s : ℕ} (c : Certificate n d m s) (hc : check c=true) :
    Contains (valueBounds c)
      (DiskCovering.Energy.Analytic.CosinePolynomial.evaluate (fun k j => (c.frequency k j : ℝ))
        (fun k => (c.coefficient k : ℝ)) (baseAngle c)-(c.target : ℝ)) := by
  apply subBounds_contains _ (pointBounds_contains _)
  apply sumBounds_sound
  intro k
  have h := Exact.Interval.ShiftedTrig.cos_sound _ _ _ _ ((of_decide_eq_true hc).2.1 k).1
  have hm := scaleBounds_contains h (c.coefficient k)
  rw [← base_phase c k] at hm
  simpa only [mul_comm] using hm

theorem first_contains {n d m s : ℕ} (c : Certificate n d m s)
    (hc : check c=true) (i : Fin n) :
    Contains (firstBounds c i)
      (DiskCovering.Energy.Analytic.CosinePolynomial.first (fun k j => (c.frequency k j : ℝ))
        (fun k => (c.coefficient k : ℝ)) (baseAngle c)
          (fun j => (c.direction i j : ℝ))) := by
  apply sumBounds_sound
  intro k
  have h := Exact.Interval.ShiftedTrig.sin_sound _ _ _ _ ((of_decide_eq_true hc).2.1 k).2.1
  have hm := scaleBounds_contains h (-c.coefficient k*slope c k i)
  rw [← base_phase c k] at hm
  convert hm using 1
  push_cast
  rw [slope_cast]
  ring

theorem entry_contains {n d m s : ℕ} (c : Certificate n d m s)
    (hc : check c=true) (i j : Fin n) :
    Contains (entryBounds c i j) (realEntry c i j) := by
  have hv := scaleBounds_contains (value_contains c hc) (c.constant i*c.constant j)
  have hg := mulBounds_contains piBounds_sound (addBounds_contains
    (scaleBounds_contains (first_contains c hc i) (c.constant j))
    (scaleBounds_contains (first_contains c hc j) (c.constant i)))
  have hq := scaleBounds_contains (mulBounds_contains piBounds_sound piBounds_sound)
    (2*pulledCorrection c i j)
  have h := subBounds_contains (addBounds_contains hv hg) hq
  convert! h using 1
  simp only [realEntry,Rat.cast_mul,Rat.cast_ofNat,pow_two]
  ring

theorem matrix_representation {n d m s : ℕ} (c : Certificate n d m s)
    (y : Fin n → ℝ) (hnormal : DiskCovering.N14.Lower.Residual.PhaseBudget.linear c.constant y=1) :
    DiskCovering.Energy.Graph.GramDomination.quad (realEntry c) y =
      DiskCovering.Energy.Analytic.CosinePolynomial.evaluate (fun k j => (c.frequency k j : ℝ))
        (fun k => (c.coefficient k : ℝ)) (baseAngle c)-(c.target : ℝ)+
      DiskCovering.Energy.Analytic.CosinePolynomial.first (fun k j => (c.frequency k j : ℝ))
        (fun k => (c.coefficient k : ℝ)) (baseAngle c) (directionAngle c y)-
      DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.correction i j : ℝ)) (directionAngle c y)/2 := by
  have hpull (i j : Fin n) : (pulledCorrection c i j : ℝ) =
      DiskCovering.N14.Lower.Residual.AffineQuadratic.pull (fun u v => (c.correction u v : ℝ))
        (fun u v => (c.direction u v : ℝ)) i j := by
    simp only [pulledCorrection,DiskCovering.N14.Lower.Residual.AffineQuadratic.pull,Rat.cast_sum,Rat.cast_mul]
  have hrep := DiskCovering.N14.Lower.Residual.AffineQuadratic.representation
    (DiskCovering.Energy.Analytic.CosinePolynomial.evaluate (fun k j => (c.frequency k j : ℝ))
      (fun k => (c.coefficient k : ℝ)) (baseAngle c)-(c.target : ℝ)) Real.pi
    (fun i => DiskCovering.Energy.Analytic.CosinePolynomial.first (fun k j => (c.frequency k j : ℝ))
      (fun k => (c.coefficient k : ℝ)) (baseAngle c)
        (fun j => (c.direction i j : ℝ)))
    (fun i => (c.constant i : ℝ)) y
    (fun i j => (c.correction i j : ℝ))
    (fun i j => (c.direction i j : ℝ)) hnormal
  have hfirst := DiskCovering.N14.Lower.Residual.AffineQuadratic.first_combine
    (fun k j => (c.frequency k j : ℝ)) (fun k => (c.coefficient k : ℝ))
    (baseAngle c) (fun i j => (c.direction i j : ℝ)) y (2*Real.pi)
  simp_rw [← hpull] at hrep
  change DiskCovering.Energy.Graph.GramDomination.quad (realEntry c) y = _ at hrep
  rw [← hfirst] at hrep
  exact hrep

/-- The complete real energy lower follows from the actual pure checker.
The quadratic premise is discharged by K=-H in six generated providers and
by the one actual 10-dimensional Gram in the seventh. -/
theorem sound {n d m s : ℕ} (c : Certificate n d m s) (hc : check c=true)
    (hpositive : ∀ v : Fin d → ℝ, 0 ≤ DiskCovering.Energy.Graph.GramDomination.quad
      (fun i j => ((DiskCovering.N14.Lower.Residual.SecondOrder.matrix c.frequency c.modeLower i j+
        c.correction i j : ℚ) : ℝ)) v)
    (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hnormal : DiskCovering.N14.Lower.Residual.PhaseBudget.linear c.constant y=1)
    (hslack : ∀ l, 0 ≤ DiskCovering.N14.Lower.Residual.PhaseBudget.linear (c.slack l) y) :
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.lower i j : ℝ)) y ≤
      DiskCovering.Energy.Analytic.CosinePolynomial.evaluate (fun k j => (c.frequency k j : ℝ))
        (fun k => (c.coefficient k : ℝ)) (angle c y)-(c.target : ℝ) := by
  have hmatrix : DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.lower i j : ℝ)) y ≤
      DiskCovering.Energy.Graph.GramDomination.quad (realEntry c) y := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (hy j)
    apply mul_le_mul_of_nonneg_right _ (hy i)
    exact (show (c.lower i j : ℝ) ≤ (entryBounds c i j).lo by
      exact_mod_cast (of_decide_eq_true hc).2.2 i j).trans (entry_contains c hc i j).1
  have hlower := DiskCovering.N14.Lower.Residual.SecondOrder.line_lower_of_quadratic c.frequency c.coefficient
    c.modeLower c.correction hpositive (baseAngle c) (directionAngle c y)
    (mode_lower c hc y hnormal hslack)
  have hline : DiskCovering.Energy.Analytic.CosinePolynomial.line (baseAngle c) (directionAngle c y) 1 = angle c y := by
    funext j
    dsimp [DiskCovering.Energy.Analytic.CosinePolynomial.line,baseAngle,directionAngle,angle]
    ring
  rw [hline] at hlower
  rw [matrix_representation c y hnormal] at hmatrix
  linarith

end
end DiskCovering.N14.Lower.Residual.AffineTaylor
