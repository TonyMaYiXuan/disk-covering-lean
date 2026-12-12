module

public import DiskCovering.N15.Lower.Residual.ArcCaps
public import DiskCovering.N15.Lower.Classification.FiniteModel

@[expose] public section

/-! A finite, forward-indexed angle tree. Every stored contraction is checked
against the incoming box and the same difference matrix. Splits cover both
closed halves, and force certificates use the literal rods of the model.
The data representation contains no reals and no propositions.
-/

namespace DiskCovering.N15.Lower.Residual.Forest
open Classification (Model RodBounds)
open Geometry.Basic (length)

open scoped BigOperators
open Geometry.UnitDiskVoronoi

structure AngleBox where
  lo : Array ℚ
  hi : Array ℚ
  deriving Repr, DecidableEq

def AngleBox.lower (b : AngleBox) (i : Nat) : ℚ := b.lo[i]?.getD 0
def AngleBox.upper (b : AngleBox) (i : Nat) : ℚ := b.hi[i]?.getD 0

def AngleBox.checkSize (b : AngleBox) (n : Nat) : Bool :=
  decide (b.lo.size = n ∧ b.hi.size = n)

def AngleBox.Contains (b : AngleBox) (n : Nat) (u : Nat → ℝ) : Prop :=
  ∀ i, i < n → (b.lower i : ℝ) ≤ u i ∧ u i ≤ (b.upper i : ℝ)

structure DifferenceMatrix where
  n : Nat
  values : Array Int
  deriving Repr, DecidableEq

def DifferenceMatrix.entry (M : DifferenceMatrix) (i j : Nat) : ℚ :=
  ((M.values[i*M.n+j]?.getD 0 : Int) : ℚ) / 100000

def DifferenceMatrix.Holds (M : DifferenceMatrix) (u : Nat → ℝ) : Prop :=
  ∀ i, i < M.n → ∀ j, j < M.n → u j-u i ≤ (M.entry i j : ℝ)

def DifferenceMatrix.rootCheck (M : DifferenceMatrix) (b : AngleBox) : Bool :=
  b.checkSize M.n && (List.range M.n).all (fun i =>
    decide (b.lower i ≤ -M.entry i 0 ∧ M.entry 0 i ≤ b.upper i))

theorem DifferenceMatrix.root_sound {M : DifferenceMatrix} {b : AngleBox}
    (hcheck : M.rootCheck b = true) {u : Nat → ℝ}
    (hM : M.Holds u) (hn : 0 < M.n) (hzero : u 0 = 0) :
    b.Contains M.n u := by
  simp only [DifferenceMatrix.rootCheck, Bool.and_eq_true_iff] at hcheck
  intro i hi
  have hb := of_decide_eq_true
    (List.all_eq_true.mp hcheck.2 i (List.mem_range.mpr hi))
  have hl := hM i hi 0 hn
  have hh := hM 0 hn i hi
  rw [hzero] at hl hh
  have hb0 : (b.lower i : ℝ) ≤ -(M.entry i 0 : ℝ) := by exact_mod_cast hb.1
  have hb1 : (M.entry 0 i : ℝ) ≤ (b.upper i : ℝ) := by exact_mod_cast hb.2
  constructor <;> linarith

/-- Each new lower and upper bound has its own finite source. All source
bounds are from the same incoming box; the operation does not replace the
shared realization with independently chosen witnesses. -/
def tightenCheck (M : DifferenceMatrix) (old new : AngleBox) : Bool :=
  old.checkSize M.n && new.checkSize M.n &&
  (List.range M.n).all (fun j =>
    (List.range M.n).any (fun i =>
      decide (new.lower j ≤ old.lower i - M.entry j i)) &&
    (List.range M.n).any (fun i =>
      decide (old.upper i + M.entry i j ≤ new.upper j)))

theorem tighten_sound {M : DifferenceMatrix} {old new : AngleBox}
    (hcheck : tightenCheck M old new = true)
    {u : Nat → ℝ} (hM : M.Holds u) (hold : old.Contains M.n u) :
    new.Contains M.n u := by
  simp only [tightenCheck, Bool.and_eq_true_iff] at hcheck
  intro j hj
  have hrow := List.all_eq_true.mp hcheck.2 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true_iff] at hrow
  obtain ⟨i, hi, hli⟩ := List.any_eq_true.mp hrow.1
  obtain ⟨k, hk, huk⟩ := List.any_eq_true.mp hrow.2
  have hin := List.mem_range.mp hi
  have hkn := List.mem_range.mp hk
  have hlow : (new.lower j : ℝ) ≤ (old.lower i : ℝ) - (M.entry j i : ℝ) := by
    exact_mod_cast of_decide_eq_true hli
  have hupp : (old.upper k : ℝ) + (M.entry k j : ℝ) ≤ (new.upper j : ℝ) := by
    exact_mod_cast of_decide_eq_true huk
  have hdlo := hM j hj i hin
  have hdhi := hM k hkn j hj
  have hxlo := (hold i hin).1
  have hxhi := (hold k hkn).2
  constructor <;> linarith

/-- Literal parent-to-child interval tests. The inequalities deliberately
allow an outward enlargement, but never discard part of either half. -/
def leftCheck (n axis : Nat) (cut : ℚ) (parent child : AngleBox) : Bool :=
  child.checkSize n && (List.range n).all (fun j => decide
    (child.lower j ≤ parent.lower j ∧
      (if j = axis then cut else parent.upper j) ≤ child.upper j))

def rightCheck (n axis : Nat) (cut : ℚ) (parent child : AngleBox) : Bool :=
  child.checkSize n && (List.range n).all (fun j => decide
    (child.lower j ≤ (if j = axis then cut else parent.lower j) ∧
      parent.upper j ≤ child.upper j))

theorem split_sound {n axis : Nat} {cut : ℚ}
    {parent left right : AngleBox}
    (hl : leftCheck n axis cut parent left = true)
    (hr : rightCheck n axis cut parent right = true)
    {u : Nat → ℝ} (hbox : parent.Contains n u) :
    left.Contains n u ∨ right.Contains n u := by
  simp only [leftCheck, rightCheck, Bool.and_eq_true_iff] at hl hr
  by_cases hcut : u axis ≤ (cut : ℝ)
  · left
    intro j hj
    have hrow := of_decide_eq_true
      (List.all_eq_true.mp hl.2 j (List.mem_range.mpr hj))
    have hlow : (left.lower j : ℝ) ≤ (parent.lower j : ℝ) := by
      exact_mod_cast hrow.1
    refine ⟨hlow.trans (hbox j hj).1, ?_⟩
    by_cases heq : j = axis
    · subst j
      have hupper : (cut : ℝ) ≤ (left.upper axis : ℝ) := by
        exact_mod_cast (by simpa using hrow.2 : cut ≤ left.upper axis)
      exact hcut.trans hupper
    · have hupper : (parent.upper j : ℝ) ≤ (left.upper j : ℝ) := by
        exact_mod_cast (by simpa [heq] using hrow.2 : parent.upper j ≤ left.upper j)
      exact (hbox j hj).2.trans hupper
  · right
    intro j hj
    have hrow := of_decide_eq_true
      (List.all_eq_true.mp hr.2 j (List.mem_range.mpr hj))
    have hupper : (parent.upper j : ℝ) ≤ (right.upper j : ℝ) := by
      exact_mod_cast hrow.2
    refine ⟨?_, (hbox j hj).2.trans hupper⟩
    by_cases heq : j = axis
    · subst j
      have hlow : (right.lower axis : ℝ) ≤ (cut : ℝ) := by
        exact_mod_cast (by simpa using hrow.1 : right.lower axis ≤ cut)
      exact hlow.trans (le_of_not_ge hcut)
    · have hlow : (right.lower j : ℝ) ≤ (parent.lower j : ℝ) := by
        exact_mod_cast (by simpa [heq] using hrow.1 : right.lower j ≤ parent.lower j)
      exact hlow.trans (hbox j hj).1

inductive NodeKind where
  | split (axis : Nat) (cut : ℚ) (left right : Nat)
  | dual (certificate : ForceCertificate)
  | local
  deriving Repr, DecidableEq

structure TreeNode where
  incoming : AngleBox
  box : AngleBox
  kind : NodeKind
  deriving Repr, DecidableEq

def leafArcs (b : AngleBox) (c : ForceCertificate) : List ArcCap :=
  (List.finRange c.caps.length).map (fun i =>
    ⟨b.lower (i.val+1), b.upper (i.val+1),
      (c.caps.get i).normal, (c.caps.get i).offset⟩)

def forceLeafCheck (m : Model) (b : AngleBox) (c : ForceCertificate) : Bool :=
  c.check && decide (c.boundary = m.B) &&
  decide (c.rods.map (fun e => (e.source,e.target)) = m.rods) &&
  (leafArcs b c).all ArcCap.check

structure ForestCase where
  model : Model
  matrix : DifferenceMatrix
  nodes : Array TreeNode
  deriving Repr, DecidableEq

def ForestCase.nodeAt (f : ForestCase) (i : Nat) : Option TreeNode :=
  if hi : i < f.nodes.size then some f.nodes[i] else none

theorem ForestCase.nodeAt_lt {f : ForestCase} {i : Nat} {node : TreeNode}
    (h : f.nodeAt i = some node) : i < f.nodes.size := by
  unfold ForestCase.nodeAt at h
  split at h
  · assumption
  · contradiction

def ForestCase.nodeCheck (f : ForestCase)
    (localCheck : AngleBox → Bool) (i : Nat) : Bool :=
  match f.nodeAt i with
  | none => false
  | some node =>
    tightenCheck f.matrix node.incoming node.box &&
    match node.kind with
    | .dual c => forceLeafCheck f.model node.box c
    | .local => localCheck node.box
    | .split axis cut left right =>
      decide (axis < f.matrix.n ∧ node.box.lower axis < cut ∧
        cut < node.box.upper axis ∧ i < left ∧ i < right ∧ left ≠ right) &&
      match f.nodeAt left, f.nodeAt right with
      | some l, some r =>
        leftCheck f.matrix.n axis cut node.box l.incoming &&
        rightCheck f.matrix.n axis cut node.box r.incoming
      | _, _ => false

def ForestCase.parentCount (f : ForestCase) (child : Nat) : Nat :=
  (f.nodes.toList.map (fun node => match node.kind with
    | .split _ _ l r => (if l = child then 1 else 0) + (if r = child then 1 else 0)
    | _ => 0)).sum

def ForestCase.check (f : ForestCase) (localCheck : AngleBox → Bool) : Bool :=
  f.model.check && decide (f.matrix.n = f.model.B ∧
    f.matrix.values.size = f.matrix.n*f.matrix.n) &&
  (match f.nodeAt 0 with
    | none => false
    | some root => f.matrix.rootCheck root.incoming) &&
  (List.range f.nodes.size).all (f.nodeCheck localCheck) &&
  (List.range f.nodes.size).all (fun i =>
    decide (f.parentCount i = if i = 0 then 0 else 1))

/-- The single real realization consumed by all nodes of a tree. -/
def Realizes (f : ForestCase) (u : Nat → ℝ) (p : Nat → Point) (r : ℝ) : Prop :=
  u 0 = 0 ∧ f.matrix.Holds u ∧
  (∀ i, i < f.model.B → p i = boundaryPoint (u i)) ∧
  RodBounds f.model p r ∧ 0 ≤ r ∧ r ≤ (318142930859264 : ℝ)/10^15

end DiskCovering.N15.Lower.Residual.Forest
