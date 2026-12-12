module

public import DiskCovering.N18.Lower.Residual.ForceChecker
public import DiskCovering.N18.Lower.Residual.ForceData
public import DiskCovering.N18.Root.ThresholdBounds
public import DiskCovering.Geometry.Rod.IndexedRodTable
public import DiskCovering.N18.Lower.Exact.RationalBoxTree

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest
open Root (thresholdU)
open Geometry.Basic (dot length vsub)

open DiskCovering.N18.Lower.Exact.RationalBoxTree

abbrev Vertex := Fin 52

def vertex (i : ℕ) : Vertex := ⟨i % 52, Nat.mod_lt _ (by decide)⟩

/-- `a+1` boundary disks, 18 actual centers and `33-a` common face
witnesses.  The face entries are labels of those same 18 centers. -/
structure Graph (a : ℕ) where
  faces : List (List ℕ)
  deriving DecidableEq, Repr

def Graph.edges {a : ℕ} (g : Graph a) : List (ℕ × ℕ) :=
  Geometry.Rod.IndexedRodTable.orderedEdges (a + 1) 18 g.faces id Prod.mk

def Graph.source {a : ℕ} (g : Graph a) (e : Fin g.edges.length) : Vertex :=
  vertex (g.edges.getD e.val (0, 0)).1

def Graph.target {a : ℕ} (g : Graph a) (e : Fin g.edges.length) : Vertex :=
  vertex (g.edges.getD e.val (0, 0)).2

def Graph.check {a : ℕ} (g : Graph a) : Bool :=
  decide (10 ≤ a ∧ a ≤ 12 ∧ g.faces.length = 33-a ∧
    (∀ f ∈ g.faces, f.length = 3 ∧ f.Nodup ∧ ∀ i ∈ f, i < 18) ∧
    (∀ e ∈ g.edges, e.1 < 52 ∧ e.2 < 52))

/-- This is the geometric interface, not a finite-code or a hash interface.
The one point at index `a+1+18+f` serves all three rods of face `f`.
`point` is one assignment for the complete tree and every leaf. -/
structure Realization {a : ℕ} (g : Graph a) (r : ℝ) where
  point : Vertex → Point
  theta : Fin (a+1) → ℝ
  theta_zero : theta 0 = 0
  base : point 0 = (1, 0)
  anchors : ∀ i, point (vertex i.val) = turnPoint (theta i)
  rods : ∀ e, length (vsub (point (g.source e)) (point (g.target e))) ≤ r

def RawForce.toCertificate (d : RawForce) (a e : ℕ) : ForceCertificate a e where
  force i := let p := d.force.getD i.val (0, 0)
    ((p.1 : ℚ)/10^16, (p.2 : ℚ)/10^16)
  forceNorm i := (d.forceNorm.getD i.val 0 : ℚ)/10^16
  lambda i := (d.lambda.getD i.val 0 : ℚ)/10^7
  normal i := let p := d.normal.getD i.val (0, 0)
    ((p.1 : ℚ)/10^9, (p.2 : ℚ)/10^9)
  offset i := (d.offset.getD i.val 0 : ℚ)/10^10
  support i := let p := d.support.getD i.val (0, 0)
    ((p.1 : ℚ)/10^9, (p.2 : ℚ)/10^9)
  supportNorm i := (d.supportNorm.getD i.val 0 : ℚ)/10^9

def RawForce.shapeCheck (d : RawForce) (a e : ℕ) : Bool :=
  decide (d.lambda.length = a ∧ d.normal.length = a ∧ d.offset.length = a ∧
    d.support.length = a ∧ d.supportNorm.length = a ∧
    d.force.length = e ∧ d.forceNorm.length = e)

/-- A failed parse or an absent entry cannot pass the original shape check. -/
theorem emptyForce_shapeCheck {a e : Nat} (ha : 0 < a) :
    emptyForce.shapeCheck a e = false := by
  simp [RawForce.shapeCheck, emptyForce, Nat.ne_of_lt ha]

def nonbaseAnchor {a : ℕ} (i : Fin a) : Vertex := vertex (i.val+1)

def RawForce.check {a : ℕ} (d : RawForce) (g : Graph a) (b : QBox (a+1)) : Bool :=
  d.shapeCheck a g.edges.length &&
  (d.toCertificate a g.edges.length).check g.source g.target nonbaseAnchor 0 thresholdU &&
  decide (∀ i : Fin a, capCheck (b.lo i.succ) (b.hi i.succ)
    ((d.toCertificate a g.edges.length).normal i)
    ((d.toCertificate a g.edges.length).offset i) (1/10^9) = true)

theorem RawForce.excludes_on_support {a : ℕ} (d : RawForce) (g : Graph a)
    (b : QBox (a+1)) (hc : d.check g b = true)
    (point : Vertex → Point) (theta : Fin (a+1) → ℝ)
    (hbase : point 0 = (1, 0))
    (hanchors : ∀ i, point (vertex i.val) = turnPoint (theta i))
    (hrods : ∀ e, (d.toCertificate a g.edges.length).force e ≠ (0, 0) →
      length (vsub (point (g.source e)) (point (g.target e))) ≤ (thresholdU : ℝ))
    (hb : b.Contains theta) : False := by
  have hh : (d.shapeCheck a g.edges.length = true ∧
      (d.toCertificate a g.edges.length).check g.source g.target nonbaseAnchor 0 thresholdU = true) ∧
      (∀ i : Fin a, capCheck (b.lo i.succ) (b.hi i.succ)
        ((d.toCertificate a g.edges.length).normal i)
        ((d.toCertificate a g.edges.length).offset i) (1/10^9) = true) := by
    simpa only [RawForce.check, Bool.and_eq_true, decide_eq_true_eq] using hc
  apply ForceCertificate.excludes (d.toCertificate a g.edges.length)
    g.source g.target nonbaseAnchor 0 thresholdU hh.1.2 point hrods hbase
  · intro i
    change length (point (vertex i.succ.val)) = 1
    rw [hanchors i.succ]
    exact turnPoint_unit _
  · intro i
    change _ ≤ dot _ (point (vertex i.succ.val))
    rw [hanchors i.succ]
    exact capCheck_sound (hh.2 i) (hb i.succ)

theorem RawForce.excludes {a : ℕ} (d : RawForce) (g : Graph a)
    (b : QBox (a+1)) (hc : d.check g b = true)
    {r : ℝ} (R : Realization g r) (hr : r ≤ (thresholdU : ℝ))
    (hb : b.Contains R.theta) : False := by
  exact d.excludes_on_support g b hc R.point R.theta R.base R.anchors
    (fun e _ => (R.rods e).trans hr) hb

structure DirectRecord where
  anchors : ℕ
  graph : Graph anchors
  matrix : QDBM (anchors+1)
  root : QBox (anchors+1)
  tree : ClosedTree (anchors+1) RawForce

/-- The union of the supports of all leaves.  It is computed from the actual
finite tree and its force vectors; it is not a claimed supporting graph. -/
def supportedEdge {n : ℕ} (edge : ℕ) : ClosedTree n RawForce → Bool
  | .leaf _ _ f => decide (f.force.getD edge (0, 0) ≠ (0, 0))
  | .split _ _ _ _ left right => supportedEdge edge left || supportedEdge edge right
  | .empty _ _ _ => false

def DirectRecord.active (d : DirectRecord) (e : Fin d.graph.edges.length) : Bool :=
  supportedEdge e.val d.tree


def DirectRecord.check (d : DirectRecord) : Bool :=
  d.graph.check &&
  decide (∀ i, d.root.lo i ≤ -d.matrix i 0 ∧ d.matrix 0 i ≤ d.root.hi i) &&
  d.tree.check d.matrix (fun b f => f.check d.graph b) d.root

theorem DirectRecord.excludes (d : DirectRecord) (hc : d.check = true)
    {r : ℝ} (R : Realization d.graph r) (hr : r ≤ (thresholdU : ℝ))
    (hm : d.matrix.Contains R.theta) : False := by
  have hh : (d.graph.check = true ∧
      (∀ i, d.root.lo i ≤ -d.matrix i 0 ∧ d.matrix 0 i ≤ d.root.hi i)) ∧
      d.tree.check d.matrix (fun b f => f.check d.graph b) d.root = true := by
    simpa only [DirectRecord.check, Bool.and_eq_true, decide_eq_true_eq] using hc
  have hb := DiskCovering.N18.Lower.Exact.RationalBoxTree.QDBM.box_contains_of_zero hm R.theta_zero hh.1.2
  exact d.tree.excludes_of_check d.matrix (fun b f => f.check d.graph b)
    (fun x => x = R.theta)
    (by
      intro b f _ hf x hx hbox
      subst x
      exact f.excludes d.graph b hf R hr hbox)
    d.root hh.2 R.theta rfl hm hb

end DiskCovering.N18.Lower.Residual.Forest
