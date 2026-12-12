module

public import DiskCovering.Energy.Graph.GraphSchurElimination
public import DiskCovering.Energy.Graph.RoundedSchurAngles
public import DiskCovering.Exact.Interval.AffineBound

@[expose] public section

/-!
# Whole-domain lower bounds for a signed boundary response

The input is a rational response on a fixed finite vertex set and the
original rational difference bounds on its boundary turns. Every response
coefficient is accounted for by a checked pair matrix. Each signed chord
term receives an affine lower support throughout its complete interval,
and a common nonnegative DBM dual pays the entire remaining gradient.

The continuous theorem uses the actual boundary points and their original
turn inequalities. It has no radius, feasibility verdict, Schur assumption
or unproved energy lower bound among its premises.
-/

namespace DiskCovering.Energy.Graph.BoundaryResponse
open Geometry.Basic (dot)

open scoped BigOperators
open Exact.Interval

abbrev Matrix (n : Nat) := Fin n → Fin n → ℚ

structure Domain (n : Nat) where
  boundary : Nat
  base : Fin n
  upper : Matrix n

structure PairSupport (n : Nat) where
  first : Fin n
  last : Fin n
  lower : ℚ
  upper : ℚ
  slope : ℚ
  intercept : ℚ
  support : DiskCovering.Energy.Graph.RoundedSchurAngles.Certificate
  deriving Repr, DecidableEq

structure Price (n : Nat) where
  source : Fin n
  target : Fin n
  amount : ℚ
  deriving Repr, DecidableEq

structure Certificate (n : Nat) where
  pairs : Array (PairSupport n)
  prices : Array (Price n)
  deriving Repr, DecidableEq

def pairWeight {n : Nat} (W : Matrix n) (c : Certificate n)
    (p : Fin c.pairs.size) : ℚ := W c.pairs[p].first c.pairs[p].last

def pairMatrix {n : Nat} (W : Matrix n) (c : Certificate n) : Matrix n := fun i j =>
  ∑ p : Fin c.pairs.size,
    let a := c.pairs[p].first
    let b := c.pairs[p].last
    let w := pairWeight W c p
    if a ≠ b then
      (if a=i ∧ b=j then w else 0) + (if a=j ∧ b=i then w else 0)
    else 0

def box {n : Nat} (D : Domain n) (i : Fin n) : Bounds :=
  if i.val < D.boundary then ⟨-D.upper i D.base,D.upper D.base i⟩
  else pointBounds 0

def coefficient {n : Nat} (c : Certificate n) (i : Fin n) : ℚ :=
  ∑ p : Fin c.pairs.size, c.pairs[p].slope *
    ((if c.pairs[p].last=i then 1 else 0)-(if c.pairs[p].first=i then 1 else 0))

def constant {n : Nat} (c : Certificate n) : ℚ :=
  ∑ p : Fin c.pairs.size, c.pairs[p].intercept

def system {n : Nat} (D : Domain n) (c : Certificate n) :
    Exact.Interval.AffineBound.System n c.prices.size :=
  { A := fun r i =>
      (if c.prices[r].source=i then 1 else 0)-(if c.prices[r].target=i then 1 else 0)
    rhs := fun r => -D.upper c.prices[r].source c.prices[r].target
    box := box D }

def price {n : Nat} (c : Certificate n) (r : Fin c.prices.size) : ℚ :=
  max 0 c.prices[r].amount

def residual {n : Nat} (D : Domain n) (c : Certificate n) (i : Fin n) : ℚ :=
  coefficient c i - ∑ r : Fin c.prices.size, price c r * (system D c).A r i

def dual {n : Nat} (D : Domain n) (c : Certificate n) :
    Exact.Interval.AffineBound.Certificate n c.prices.size :=
  { price := price c
    payment := fun i => min (residual D c i * (box D i).lo)
      (residual D c i * (box D i).hi) }

def value {n : Nat} (D : Domain n) (c : Certificate n) : ℚ :=
  constant c + Exact.Interval.AffineBound.value (system D c) (dual D c)

def Shape {n : Nat} (D : Domain n) (c : Certificate n) : Prop :=
  D.boundary ≤ n ∧ D.base.val < D.boundary ∧
  (∀ p : Fin c.pairs.size,
    c.pairs[p].first.val < c.pairs[p].last.val ∧ c.pairs[p].last.val < D.boundary ∧
    c.pairs[p].lower ≤ -D.upper c.pairs[p].last c.pairs[p].first ∧
    D.upper c.pairs[p].first c.pairs[p].last ≤ c.pairs[p].upper) ∧
  (∀ r : Fin c.prices.size,
    c.prices[r].source.val < D.boundary ∧ c.prices[r].target.val < D.boundary)

instance {n : Nat} (D : Domain n) (c : Certificate n) : Decidable (Shape D c) := by
  unfold Shape
  infer_instance

def check {n : Nat} (D : Domain n) (W : Matrix n) (c : Certificate n) : Bool :=
  ((decide (Shape D c) && decide (∀ i j, pairMatrix W c i j = W i j)) &&
    (List.finRange c.pairs.size).all (fun p =>
      DiskCovering.Energy.Graph.RoundedSchurAngles.check (pairWeight W c p) c.pairs[p].slope
        c.pairs[p].intercept c.pairs[p].lower c.pairs[p].upper c.pairs[p].support)) &&
    Exact.Interval.AffineBound.check (system D c) (fun i => pointBounds (coefficient c i)) (dual D c)

noncomputable section

def circlePoint (u : ℝ) : Point := (Real.cos (2*Real.pi*u),Real.sin (2*Real.pi*u))

def coordinates {n : Nat} (D : Domain n) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i.val < D.boundary then u i else 0

def BoundsHold {n : Nat} (D : Domain n) (u : Fin n → ℝ) : Prop :=
  ∀ i j, i.val < D.boundary → j.val < D.boundary → u j-u i ≤ (D.upper i j : ℝ)

theorem circle_chord (a b : ℝ) :
    sqDist (circlePoint a) (circlePoint b) = 2*(1-Real.cos (2*Real.pi*(b-a))) := by
  have ha := Real.sin_sq_add_cos_sq (2*Real.pi*a)
  have hb := Real.sin_sq_add_cos_sq (2*Real.pi*b)
  have ht : 2*Real.pi*(b-a)=2*Real.pi*b-2*Real.pi*a := by ring
  rw [ht,Real.cos_sub]
  dsimp [circlePoint,sqDist]
  nlinarith

private theorem coordinate_difference {n : Nat} (a b : Fin n) (x : Fin n → ℝ) :
    (∑ i : Fin n,
      (((if a=i then 1 else 0)-(if b=i then 1 else 0) : ℚ) : ℝ)*x i) =
      x a-x b := by
  have h (k : Fin n) :
      (∑ i : Fin n, ((if k = i then (1 : ℚ) else 0 : ℚ) : ℝ) * x i) = x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Ne.symm hik]
    · simp
  simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, h]

theorem coordinate_bound {n : Nat} (D : Domain n) (u : Fin n → ℝ)
    (hm : BoundsHold D u) (i j : Fin n)
    (hi : i.val < D.boundary) (hj : j.val < D.boundary) :
    coordinates D u j-coordinates D u i ≤ (D.upper i j : ℝ) := by
  simpa only [coordinates,hi,hj,ite_true] using hm i j hi hj

theorem system_holds {n : Nat} (D : Domain n) (c : Certificate n)
    (hc : Shape D c) (u : Fin n → ℝ) (hz : u D.base = 0) (hm : BoundsHold D u) :
    (system D c).Holds (coordinates D u) := by
  have hz' : coordinates D u D.base = 0 := by simp [coordinates,hc.2.1,hz]
  constructor
  · intro i
    by_cases hi : i.val < D.boundary
    · have hl := coordinate_bound D u hm i D.base hi hc.2.1
      have hh := coordinate_bound D u hm D.base i hc.2.1 hi
      rw [hz'] at hl hh
      change Contains (box D i) (coordinates D u i)
      simp only [box,hi,ite_true,Contains,Rat.cast_neg]
      exact ⟨by linarith, by simpa only [sub_zero] using hh⟩
    · change Contains (box D i) (coordinates D u i)
      simp [box,coordinates,hi,Contains,pointBounds]
  · intro r
    obtain ⟨hs,ht⟩ := hc.2.2.2 r
    have h := coordinate_bound D u hm c.prices[r].source c.prices[r].target hs ht
    have hid := coordinate_difference c.prices[r].source c.prices[r].target (coordinates D u)
    change ((-D.upper c.prices[r].source c.prices[r].target : ℚ) : ℝ) ≤
      ∑ i : Fin n, (((if c.prices[r].source=i then 1 else 0)-
        (if c.prices[r].target=i then 1 else 0) : ℚ) : ℝ)*coordinates D u i
    rw [hid,Rat.cast_neg]
    linarith

theorem pair_domain {n : Nat} (D : Domain n) (c : Certificate n)
    (hc : Shape D c) (u : Fin n → ℝ) (hm : BoundsHold D u) (p : Fin c.pairs.size) :
    (c.pairs[p].lower : ℝ) ≤ coordinates D u c.pairs[p].last-
        coordinates D u c.pairs[p].first ∧
      coordinates D u c.pairs[p].last-coordinates D u c.pairs[p].first ≤
        c.pairs[p].upper := by
  obtain ⟨hab,hb,hl,hh⟩ := hc.2.2.1 p
  have ha := hab.trans hb
  have hf := coordinate_bound D u hm c.pairs[p].first c.pairs[p].last ha hb
  have hr := coordinate_bound D u hm c.pairs[p].last c.pairs[p].first hb ha
  have hlR : (c.pairs[p].lower : ℝ) ≤ -(D.upper c.pairs[p].last c.pairs[p].first : ℝ) := by
    exact_mod_cast hl
  have hhR : (D.upper c.pairs[p].first c.pairs[p].last : ℝ) ≤ c.pairs[p].upper := by
    exact_mod_cast hh
  exact ⟨by linarith,hf.trans hhR⟩

theorem affine_identity {n : Nat} (c : Certificate n) (x : Fin n → ℝ) :
    (constant c : ℝ)+Exact.Interval.AffineBound.dot (fun i => (coefficient c i : ℝ)) x =
      ∑ p : Fin c.pairs.size, ((c.pairs[p].slope : ℝ)*
        (x c.pairs[p].last-x c.pairs[p].first)+c.pairs[p].intercept) := by
  have hgradient : Exact.Interval.AffineBound.dot (fun i => (coefficient c i : ℝ)) x =
      ∑ p : Fin c.pairs.size, (c.pairs[p].slope : ℝ)*
        (x c.pairs[p].last-x c.pairs[p].first) := by
    simp only [Exact.Interval.AffineBound.dot,coefficient,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [← coordinate_difference c.pairs[p].last c.pairs[p].first x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hgradient]
  simp only [constant,Rat.cast_sum,Finset.sum_add_distrib]
  ring

theorem pairMatrix_binding {n : Nat} (W : Matrix n) (c : Certificate n) :
    (fun i j => (pairMatrix W c i j : ℝ)) =
      edgeNetwork (fun p : Fin c.pairs.size => (c.pairs[p].first,c.pairs[p].last))
        (fun p => (pairWeight W c p : ℝ)) := by
  funext i j
  simp only [pairMatrix,edgeNetwork,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> push_cast <;> rfl

theorem pairs_energy_lower {n : Nat} (D : Domain n) (W : Matrix n)
    (c : Certificate n) (hc : Shape D c) (u : Fin n → ℝ) (hm : BoundsHold D u)
    (z : Fin n → Point)
    (hanchor : ∀ i, i.val < D.boundary → z i = circlePoint (u i))
    (hangles : (List.finRange c.pairs.size).all (fun p =>
      DiskCovering.Energy.Graph.RoundedSchurAngles.check (pairWeight W c p) c.pairs[p].slope
        c.pairs[p].intercept c.pairs[p].lower c.pairs[p].upper c.pairs[p].support) = true) :
    (constant c : ℝ)+Exact.Interval.AffineBound.dot (fun i => (coefficient c i : ℝ)) (coordinates D u) ≤
      networkEnergy (fun i j => (pairMatrix W c i j : ℝ)) z := by
  rw [affine_identity,pairMatrix_binding,networkEnergy_edgeNetwork]
  apply Finset.sum_le_sum
  intro p _
  have hp := (List.all_eq_true.mp hangles) p (by simp)
  have hb := DiskCovering.Energy.Graph.RoundedSchurAngles.sound (pairWeight W c p) c.pairs[p].slope
    c.pairs[p].intercept c.pairs[p].lower c.pairs[p].upper c.pairs[p].support hp
    (pair_domain D c hc u hm p)
  have hlast : c.pairs[p].last.val < D.boundary := (hc.2.2.1 p).2.1
  have hfirst : c.pairs[p].first.val < D.boundary := (hc.2.2.1 p).1.trans hlast
  have ha (i : Fin n) (hi : i.val < D.boundary) : z i = circlePoint (coordinates D u i) := by
    simpa only [coordinates,hi,ite_true] using hanchor i hi
  change (c.pairs[p].slope : ℝ)*(coordinates D u c.pairs[p].last-
      coordinates D u c.pairs[p].first)+(c.pairs[p].intercept : ℝ) ≤
    (pairWeight W c p : ℝ)*sqDist (z c.pairs[p].first) (z c.pairs[p].last)
  rw [ha _ hfirst,ha _ hlast,circle_chord]
  simpa [DiskCovering.Energy.Graph.RoundedSchurAngles.energy,mul_assoc,mul_left_comm,mul_comm] using hb

/-- The finite check controls the complete original turn domain. -/
theorem check_sound {n : Nat} (D : Domain n) (W : Matrix n) (c : Certificate n)
    (hcheck : check D W c = true) (u : Fin n → ℝ) (z : Fin n → Point)
    (hz : u D.base = 0) (hm : BoundsHold D u)
    (hanchor : ∀ i, i.val < D.boundary → z i = circlePoint (u i)) :
    (value D c : ℝ) ≤ networkEnergy (fun i j => (W i j : ℝ)) z := by
  simp only [check,Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨⟨hshape,hbinding⟩,hangles⟩,hdual⟩ := hcheck
  have hc : Shape D c := of_decide_eq_true hshape
  have hmat : ∀ i j, pairMatrix W c i j = W i j := of_decide_eq_true hbinding
  have hpairs := pairs_energy_lower D W c hc u hm z hanchor hangles
  have haffine := Exact.Interval.AffineBound.check_sound (system D c)
    (fun i => pointBounds (coefficient c i)) (dual D c) hdual
    (fun i => (coefficient c i : ℝ)) (coordinates D u)
    (fun i => pointBounds_contains (coefficient c i)) (system_holds D c hc u hz hm)
  have he : (fun i j => (pairMatrix W c i j : ℝ)) = (fun i j => (W i j : ℝ)) := by
    funext i j
    rw [hmat i j]
  rw [he] at hpairs
  simp only [value,Rat.cast_add]
  linarith

/-- Combine an independently proved energy budget with the checked
whole-domain lower bound. The numerical gap is also a finite rational gate. -/
theorem excludes {n : Nat} (D : Domain n) (W : Matrix n) (c : Certificate n)
    (budget : ℚ) (hcheck : check D W c = true)
    (hgap : decide (budget < value D c) = true)
    (u : Fin n → ℝ) (z : Fin n → Point) (hz : u D.base = 0)
    (hm : BoundsHold D u)
    (hanchor : ∀ i, i.val < D.boundary → z i = circlePoint (u i))
    (hupper : networkEnergy (fun i j => (W i j : ℝ)) z ≤ (budget : ℝ)) : False := by
  have hlower := check_sound D W c hcheck u z hz hm hanchor
  have hstrict : (budget : ℝ) < (value D c : ℝ) := by
    exact_mod_cast of_decide_eq_true hgap
  linarith

end

end DiskCovering.Energy.Graph.BoundaryResponse
