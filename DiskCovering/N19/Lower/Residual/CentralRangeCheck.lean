module

public import DiskCovering.N19.Lower.Residual.CentralRangeBounds
public import DiskCovering.N19.Lower.Residual.CentralTrigEntry
public import DiskCovering.N19.Lower.Residual.BoxPartition
public import DiskCovering.N19.Lower.Residual.HalfCapacityData

@[expose] public section

/-! Finite rational boxes, table indices, and binary splits for the central bound. -/

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker

open Exact.Interval DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeGeometry DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram DiskCovering.N19.Lower.Residual.Hexagon.CentralPrograms DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigTable

structure Leaf where
  cosLo : ℕ
  cosHi : ℕ
  beta : ℕ
  leftLine : ℕ
  rightLine : ℕ
  deriving DecidableEq, Repr

def cosDefault : Entry := ⟨0, ⟨1, 1⟩⟩
def sinDefault : Entry := ⟨0, ⟨0, 0⟩⟩
def cosAt (table : Array Entry) (i : ℕ) : Entry := table[i]?.getD cosDefault
def sinAt (table : Array Entry) (i : ℕ) : Entry := table[i]?.getD sinDefault

def coordinate (box : Box) (i : Fin 3) : Bounds := ⟨box.lower i, box.upper i⟩
def secondRaw (r t : Bounds) : Bounds :=
  ⟨r.lo + (9 / 5 - r.lo) * t.lo, r.hi + (9 / 5 - r.hi) * t.hi⟩
def second (r t : Bounds) : Bounds := rounded (secondRaw r t)

structure Prepared where
  r : Bounds
  t : Bounds
  d : Bounds
  s : Bounds
  c : Bounds
  q : Bounds
  h : Bounds
  m : Bounds
  hh : Bounds
  point : Bounds

def prepare (cosTable : Array Entry) (leaf : Leaf) (box : Box) : Prepared :=
  let r := coordinate box 0
  let t := coordinate box 1
  let d := coordinate box 2
  let s := second r t
  let c : Bounds := ⟨(cosAt cosTable leaf.cosHi).bounds.lo,
    (cosAt cosTable leaf.cosLo).bounds.hi⟩
  let env := geometryBounds r s c
  let q := readBound env geometry_Q_index
  let h := readBound env geometry_h_index
  let m := readBound env geometry_m_index
  let hh := readBound env geometry_hhRaw_index
  ⟨r, t, d, s, c, q, h, m, hh, pointQbounds m.hi h.hi⟩

def Prepared.upperQ (p : Prepared) : ℚ := min p.q.hi p.point.hi
def Prepared.cap1 (p : Prepared) : ℚ := (rounded (pointBounds ((p.r.hi + 1) ^ 2))).hi
def Prepared.cap2 (p : Prepared) : ℚ := (rounded (pointBounds ((p.s.hi + 1) ^ 2))).hi
def Prepared.x (p : Prepared) : ℚ := min p.upperQ p.cap1
def Prepared.y (p : Prepared) : ℚ := min (2 * p.upperQ - p.x) p.cap2

def lineAt (i : ℕ) : DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.CapacityLine :=
  if hi : i < 45 then DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.line ⟨i, hi⟩ else ⟨0, 0⟩

def lineBound (i : ℕ) (z : ℚ) : ℚ := max 0 ((lineAt i).slope * z + (lineAt i).intercept)

def piLo : ℚ := 3141592653589 / 1000000000000
def piHi : ℚ := 3141592653590 / 1000000000000
def piTerm (k : ℚ) : ℚ := if 0 ≤ k then piHi * k else piLo * k
def lowerZLo : ℚ := 2577794898140 / 1000000000000

def BasicFacts (cosTable : Array Entry) (leaf : Leaf) (p : Prepared) : Prop :=
  (0 ≤ p.r.lo ∧ p.r.lo ≤ p.r.hi ∧ p.r.hi ≤ 9 / 5) ∧
  (0 ≤ p.t.lo ∧ p.t.lo ≤ p.t.hi ∧ p.t.hi ≤ 1) ∧
  (0 ≤ p.d.lo ∧ p.d.lo ≤ p.d.hi ∧ p.d.hi ≤ 1) ∧
  CheckSubset (secondRaw p.r p.t) p.s ∧
  leaf.cosLo < cosTable.size ∧ leaf.cosHi < cosTable.size ∧
  (cosAt cosTable leaf.cosLo).argument = p.d.lo ∧
  (cosAt cosTable leaf.cosHi).argument = p.d.hi

def TailFacts (sinTable : Array Entry) (leaf : Leaf) (p : Prepared) : Prop :=
  leaf.leftLine < 45 ∧ leaf.rightLine < 45 ∧
  ((p.r.hi + 1) ^ 2 ≤ p.cap1 ∧ (p.s.hi + 1) ^ 2 ≤ p.cap2 ∧ p.cap1 ≤ p.cap2) ∧
  (p.x ≤ 25 ∧ p.y ≤ 25) ∧
  leaf.beta < sinTable.size ∧
  (0 ≤ (sinAt sinTable leaf.beta).argument ∧ (sinAt sinTable leaf.beta).argument ≤ 1 / 2) ∧
  (sinAt sinTable leaf.beta).bounds.hi ≤ p.h.lo ∧
  lineBound leaf.leftLine p.x + lineBound leaf.rightLine p.y +
    piTerm (3 * p.d.hi / 32 - (sinAt sinTable leaf.beta).argument / 12) ≤ 7 / 30

instance (cs : Array Entry) (l : Leaf) (p : Prepared) : Decidable (BasicFacts cs l p) := by
  unfold BasicFacts
  infer_instance

instance (ss : Array Entry) (l : Leaf) (p : Prepared) : Decidable (TailFacts ss l p) := by
  unfold TailFacts
  infer_instance

def Leaf.check (cosTable sinTable : Array Entry) (leaf : Leaf) (box : Box) : Bool :=
  let p := prepare cosTable leaf box
  (decide (BasicFacts cosTable leaf p) &&
    DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check geometry [p.r, p.s, p.c]) &&
  (if 1 < p.hh.lo then true else
    (DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram.check pointQ [pointBounds p.m.hi, pointBounds p.h.hi] &&
      decide (0 ≤ p.h.hi ∧ p.h.hi ≤ 1)) &&
    (if p.upperQ < lowerZLo then true else decide (TailFacts sinTable leaf p)))

inductive Certificate where
  | leaf (input : Leaf)
  | split (axis : Fin 3) (cut : ℚ) (left right : Certificate)

def check (cs ss : Array Entry) : Certificate → Box → Bool
  | .leaf input, box => input.check cs ss box
  | .split axis cut left right, box =>
      check cs ss left (box.left axis cut) && check cs ss right (box.right axis cut)

end DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeChecker
