module

public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Geometry.Rod.OwnerFaceRod
public import Mathlib.Tactic

@[expose] public section

/-!
Actual common-center interpretation for residual phase sources. An edge is
an arm of one recorded face witness or one boundary anchor. A single map
`centerMap` interprets every occurrence of every source center. It need not
be injective: quotient maps and midpoint/point degenerations are allowed.

The Boolean checker checks finite data only. It proves normalization and
well-formed indices, and does not assert any trigonometric lower bound or
that the required physical faces occur in an arbitrary cover.
-/
namespace DiskCovering.N27.Lower.Residual
open Energy.Graph (weightedEnergy)
open DiskCovering.Geometry.Basic (length)
open scoped BigOperators

inductive Hub where
  | anchor (index : ℕ)
  | face (index : ℕ)
  deriving DecidableEq, Repr

structure Geometry where
  B : ℕ
  N : ℕ
  faces : List (List ℕ)
  deriving DecidableEq, Repr

namespace Geometry

def rods (g : Geometry) : List (Hub × ℕ) :=
  (g.faces.zipIdx.flatMap fun fi =>
    fi.1.map fun v => (Hub.face fi.2, v)) ++
  ((List.range g.B).flatMap fun i =>
    [(Hub.anchor i, i), (Hub.anchor i, (i + 1) % g.B)])

abbrev Rod (g : Geometry) := Fin g.rods.length

def endpoints (g : Geometry) (e : g.Rod) : (Hub ⊕ ℕ) × (Hub ⊕ ℕ) :=
  (.inl (g.rods.get e).1, .inr (g.rods.get e).2)

/-- Original source tags adapt to the common roles without reindexing rods. -/
def vertex : Hub ⊕ ℕ → DiskCovering.Geometry.Rod.OwnerFaceRod.Vertex ℕ ℕ ℕ
  | .inl (.anchor i) => .anchor i
  | .inl (.face f) => .face f
  | .inr i => .center i

end Geometry

structure Data where
  geometry : Geometry
  weights : List ℕ
  denominator : ℕ
  /-- `true` retains only strictly positive arms as premises. -/
  positiveScope : Bool := false
  deriving DecidableEq, Repr

namespace Data

abbrev Rod (d : Data) := d.geometry.Rod

def weightNat (d : Data) (e : d.Rod) : ℕ := d.weights.getD e.val 0

/-- Entire face data, not their count, is checked here. All weight entries
are nonnegative because they are natural numbers. -/
def WellFormed (d : Data) : Prop :=
  0 < d.geometry.B ∧ d.geometry.B < d.geometry.N ∧ d.geometry.N ≤ 27 ∧
  (∀ f ∈ d.geometry.faces,
    (f.length = 2 ∨ f.length = 3) ∧ f.Nodup ∧
      ∀ v ∈ f, v < d.geometry.N) ∧
  d.weights.length = d.geometry.rods.length ∧
  0 < d.denominator ∧
  (∑ e : d.Rod, d.weightNat e) = d.denominator

instance (d : Data) : Decidable d.WellFormed := by
  unfold WellFormed
  infer_instance

def check (d : Data) : Bool := decide d.WellFormed

theorem check_sound {d : Data} (h : d.check = true) : d.WellFormed := by
  simpa only [check, decide_eq_true_eq] using h

noncomputable def weight (d : Data) (e : d.Rod) : ℝ :=
  (d.weightNat e : ℝ) / (d.denominator : ℝ)

theorem weight_nonneg (d : Data) (e : d.Rod) : 0 ≤ d.weight e := by
  unfold weight
  positivity

theorem weight_sum {d : Data} (h : d.WellFormed) :
    ∑ e, d.weight e = 1 := by
  have hden : 0 < d.denominator := h.2.2.2.2.2.1
  have hsum : (∑ e : d.Rod, d.weightNat e) = d.denominator := h.2.2.2.2.2.2
  have hsumR : (∑ e : d.Rod, (d.weightNat e : ℝ)) = (d.denominator : ℝ) := by
    exact_mod_cast hsum
  have hdR : (d.denominator : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hden
  simp only [weight, ← Finset.sum_div, hsumR, div_self hdR]

/-- Full sources require even zero-price arms. Positive sources require
only their strictly positive arms. These are distinct geometric scopes. -/
def Required (d : Data) (e : d.Rod) : Prop :=
  d.positiveScope = false ∨ 0 < d.weightNat e

instance (d : Data) (e : d.Rod) : Decidable (d.Required e) := by
  unfold Required
  infer_instance

end Data

/-- Every source center is mapped once into the SAME actual centers.
In particular an unanchored source center is not reselected per arm. -/
structure Placement (actualCount : ℕ) where
  centerMap : ℕ → Fin actualCount
  anchors : ℕ → Point
  faceWitness : ℕ → Point

namespace Placement

variable {actualCount : ℕ}

abbrev RodVertex := DiskCovering.Geometry.Rod.OwnerFaceRod.Vertex ℕ ℕ ℕ

/-- Interpret the common rod roles with the original source's one placement. -/
def point (p : Placement actualCount) (C : Fin actualCount → Point) : RodVertex → Point
  | .anchor i => p.anchors i
  | .center i => C (p.centerMap i)
  | .face f => p.faceWitness f

/-- There is one physical interpretation; the old sum type only stores tags. -/
def position (p : Placement actualCount) (C : Fin actualCount → Point)
    (v : Hub ⊕ ℕ) : Point := p.point C (DiskCovering.N27.Lower.Residual.Geometry.vertex v)

/-- All rods of the geometry share these anchor, center, and witness
functions. This predicate is independent of the chosen leaf weights. -/
def FullPremises (p : Placement actualCount) (g : Geometry) (C : Fin actualCount → Point) (s : ℝ) : Prop :=
  ∀ e : g.Rod, sqDist (p.position C (g.endpoints e).1)
    (p.position C (g.endpoints e).2) ≤ s^2

def Premises (p : Placement actualCount) (d : Data) (C : Fin actualCount → Point) (s : ℝ) : Prop :=
  ∀ e : d.Rod, d.Required e →
    sqDist (p.position C (d.geometry.endpoints e).1)
      (p.position C (d.geometry.endpoints e).2) ≤ s^2

/-- Read each original arm without changing its index, scope or center map.
The common incidence theorem also applies when source centers coincide. -/
theorem premises_of_incidence (p : Placement actualCount) (d : Data)
    (C : Fin actualCount → Point) (s : ℝ)
    (owns member : ℕ → ℕ → Prop)
    (anchorBound : ∀ i v, owns i v → sqDist (p.point C (.anchor i))
      (p.point C (.center v)) ≤ s^2)
    (faceBound : ∀ f v, member f v → sqDist (p.point C (.face f))
      (p.point C (.center v)) ≤ s^2)
    (incidence : ∀ e : d.Rod, d.Required e →
      match d.geometry.rods.get e with
      | (.anchor i, v) => owns i v
      | (.face f, v) => member f v) : p.Premises d C s := by
  intro e he
  have binding := incidence e he
  have swap (u v : Point) : sqDist u v = sqDist v u := by
    dsimp [sqDist]
    ring
  have hi : DiskCovering.Geometry.Rod.OwnerFaceRod.Incidence owns member
      (DiskCovering.N27.Lower.Residual.Geometry.vertex (d.geometry.endpoints e).1)
      (DiskCovering.N27.Lower.Residual.Geometry.vertex (d.geometry.endpoints e).2) := by
    rcases hrow : d.geometry.rods.get e with ⟨hub, v⟩
    cases hub <;>
      simpa only [DiskCovering.N27.Lower.Residual.Geometry.endpoints, hrow, DiskCovering.N27.Lower.Residual.Geometry.vertex, DiskCovering.Geometry.Rod.OwnerFaceRod.Incidence] using binding
  exact DiskCovering.Geometry.Rod.OwnerFaceRod.bound (p.point C) sqDist swap anchorBound faceBound hi

theorem premises_of_full {p : Placement actualCount} {d : Data} {C : Fin actualCount → Point} {s : ℝ}
    (h : p.FullPremises d.geometry C s) : p.Premises d C s := by
  intro e _
  exact h e

theorem full_of_premises {p : Placement actualCount} {d : Data} {C : Fin actualCount → Point} {s : ℝ}
    (hscope : d.positiveScope = false) (h : p.Premises d C s) :
    p.FullPremises d.geometry C s := by
  intro e
  exact h e (Or.inl hscope)

/-- Identical full geometry permits different normalized weight vectors
in different angular leaves, without changing a single physical premise. -/
theorem transport_full {p : Placement actualCount} {d d' : Data} {C : Fin actualCount → Point} {s : ℝ}
    (hscope : d.positiveScope = false) (hg : d.geometry = d'.geometry)
    (h : p.Premises d C s) : p.Premises d' C s := by
  have hf := full_of_premises hscope h
  have hf' : p.FullPremises d'.geometry C s := by simpa only [hg] using hf
  exact premises_of_full hf'

noncomputable def energy (p : Placement actualCount) (d : Data) (C : Fin actualCount → Point) : ℝ :=
  weightedEnergy d.geometry.endpoints d.weight (p.position C)

/-- Every valid actual source has an upper energy bound, including
positive-scope sources whose zero-price arms have no geometric premise. -/
theorem energy_le_sq {p : Placement actualCount} {d : Data} {C : Fin actualCount → Point} {s : ℝ}
    (hd : d.WellFormed) (h : p.Premises d C s) : p.energy d C ≤ s^2 := by
  have hterm (e : d.Rod) :
      d.weight e * sqDist (p.position C (d.geometry.endpoints e).1)
        (p.position C (d.geometry.endpoints e).2) ≤ d.weight e * s^2 := by
    by_cases he : d.weightNat e = 0
    · simp [DiskCovering.N27.Lower.Residual.Data.weight, he]
    · have hepos : 0 < d.weightNat e := Nat.pos_of_ne_zero he
      exact mul_le_mul_of_nonneg_left (h e (Or.inr hepos)) (d.weight_nonneg e)
  calc
    p.energy d C ≤ ∑ e, d.weight e * s^2 := by
      unfold energy weightedEnergy
      exact Finset.sum_le_sum (fun e _ => hterm e)
    _ = s^2 := by rw [← Finset.sum_mul, DiskCovering.N27.Lower.Residual.Data.weight_sum hd, one_mul]

theorem excluded_of_energy_lower {p : Placement actualCount} {d : Data}
    {C : Fin actualCount → Point} {s U : ℝ}
    (hd : d.WellFormed) (h : p.Premises d C s) (hs : 0 ≤ s) (hsU : s ≤ U)
    (hlower : U^2 < p.energy d C) : False := by
  have hupper := energy_le_sq hd h
  have hU : 0 ≤ U := hs.trans hsU
  nlinarith

end Placement

/-- Finite library checker, with soundness quantified over EVERY source.
A source count or digest plays no role in this theorem. -/
def checkList : List Data → Bool
  | [] => true
  | d :: ds => d.check && checkList ds

/-- The original network gate is exactly the shared ordered row predicate. -/
theorem checkList_eq_all (ds : List Data) : checkList ds = ds.all Data.check := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [checkList, List.all_cons, ih]

theorem checkList_sound {ds : List Data} (h : checkList ds = true) :
    ∀ d ∈ ds, d.WellFormed := by
  revert h
  induction ds with
  | nil => intro h; simp
  | cons d ds ih =>
    intro h
    have hc : d.check = true ∧ checkList ds = true := by
      simpa only [checkList, Bool.and_eq_true] using h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Data.check_sound hc.1
    · exact ih hc.2 x hx

theorem checkList_append (a b : List Data) :
    checkList (a ++ b) = (checkList a && checkList b) := by
  induction a with
  | nil => simp [checkList]
  | cons x xs ih => simp [checkList, ih, Bool.and_assoc]

/-- A repeated source vertex is a literal point, not a new disk. -/
noncomputable def midpoint (p q : Point) : Point := ((p.1 + q.1)/2, (p.2 + q.2)/2)

theorem sqDist_midpoint_left (p q : Point) :
    sqDist (midpoint p q) p = sqDist p q / 4 := by
  unfold midpoint sqDist
  ring

theorem sqDist_midpoint_right (p q : Point) :
    sqDist (midpoint p q) q = sqDist p q / 4 := by
  unfold midpoint sqDist
  ring

/-- A true center-edge bound gives the SAME midpoint for both arms. -/
theorem midpoint_rods {p q : Point} {s : ℝ} (h : sqDist p q ≤ 4*s^2) :
    sqDist (midpoint p q) p ≤ s^2 ∧ sqDist (midpoint p q) q ≤ s^2 := by
  rw [sqDist_midpoint_left, sqDist_midpoint_right]
  constructor <;> linarith

/-- Actual triangle images use one actual common witness; if the image
has only one or two centers, the common point/midpoint construction works.
The triangle premise is deliberately restricted to three distinct images. -/
theorem mapped_three_common_witness {actualCount : ℕ}
    (C : Fin actualCount → Point) (a b c : Fin actualCount) (s : ℝ)
    (hab : sqDist (C a) (C b) ≤ 4*s^2)
    (hac : sqDist (C a) (C c) ≤ 4*s^2)
    (hbc : sqDist (C b) (C c) ≤ 4*s^2)
    (hface : a ≠ b → a ≠ c → b ≠ c → ∃ w : Point,
      sqDist w (C a) ≤ s^2 ∧ sqDist w (C b) ≤ s^2 ∧ sqDist w (C c) ≤ s^2) :
    ∃ w : Point, sqDist w (C a) ≤ s^2 ∧
      sqDist w (C b) ≤ s^2 ∧ sqDist w (C c) ≤ s^2 := by
  by_cases hab' : a = b
  · subst b
    exact ⟨midpoint (C a) (C c), (midpoint_rods hac).1,
      (midpoint_rods hac).1, (midpoint_rods hac).2⟩
  by_cases hac' : a = c
  · subst c
    exact ⟨midpoint (C a) (C b), (midpoint_rods hab).1,
      (midpoint_rods hab).2, (midpoint_rods hab).1⟩
  by_cases hbc' : b = c
  · subst c
    exact ⟨midpoint (C a) (C b), (midpoint_rods hab).1,
      (midpoint_rods hab).2, (midpoint_rods hab).2⟩
  exact hface hab' hac' hbc'





end DiskCovering.N27.Lower.Residual
