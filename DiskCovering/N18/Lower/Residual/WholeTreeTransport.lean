module

public import DiskCovering.N18.Lower.Residual.Model

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest
open Root (thresholdU)
open Geometry.Basic (length vsub)

open DiskCovering.N18.Lower.Exact.RationalBoxTree

private theorem supportedEdge_of_hasLeaf {n : ℕ} {tree : ClosedTree n RawForce}
    {f : RawForce} (h : tree.HasLeaf f) (edge : ℕ)
    (hn : f.force.getD edge (0, 0) ≠ (0, 0)) : supportedEdge edge tree = true := by
  induction tree with
  | leaf _ _ label =>
      change label = f at h
      subst label
      exact decide_eq_true hn
  | split _ _ _ _ left right ihl ihr =>
      rcases h with hl | hr
      · simp [supportedEdge, ihl hl]
      · simp [supportedEdge, ihr hr]
  | empty _ _ _ => exact h.elim

theorem ClosedTree.excludes_supported {a : ℕ} (g : Graph a)
    (tree : ClosedTree (a+1) RawForce) (M : QDBM (a+1))
    (point : Vertex → Point) (theta : Fin (a+1) → ℝ)
    (hbase : point 0 = (1, 0))
    (hanchors : ∀ i, point (vertex i.val) = turnPoint (theta i))
    (hm : M.Contains theta) (incoming : QBox (a+1))
    (hc : tree.check M (fun b f => f.check g b) incoming = true)
    (hx : incoming.Contains theta)
    (hrods : ∀ e : Fin g.edges.length, supportedEdge e.val tree = true →
      length (vsub (point (g.source e)) (point (g.target e))) ≤ (thresholdU : ℝ)) :
    False := by
  refine tree.excludes_of_check M (fun b f => f.check g b) (fun x => x = theta)
    ?_ incoming hc theta rfl hm hx
  intro b f hf hcheck x heq hbox
  subst x
  refine f.excludes_on_support g b hcheck point theta hbase hanchors ?_ hbox
  intro e he
  apply hrods e (supportedEdge_of_hasLeaf hf e.val ?_)
  intro hz
  apply he
  simp only [RawForce.toCertificate, hz, Int.cast_zero, zero_div]

theorem DirectRecord.excludes_on_support (d : DirectRecord) (hc : d.check = true)
    (point : Vertex → Point) (theta : Fin (d.anchors+1) → ℝ)
    (hzero : theta 0 = 0) (hbase : point 0 = (1, 0))
    (hanchors : ∀ i, point (vertex i.val) = turnPoint (theta i))
    (hrods : ∀ e, d.active e = true →
      length (vsub (point (d.graph.source e)) (point (d.graph.target e))) ≤ (thresholdU : ℝ))
    (hm : d.matrix.Contains theta) : False := by
  have hh : (d.graph.check = true ∧
      (∀ i, d.root.lo i ≤ -d.matrix i 0 ∧ d.matrix 0 i ≤ d.root.hi i)) ∧
      d.tree.check d.matrix (fun b f => f.check d.graph b) d.root = true := by
    simpa only [DirectRecord.check, Bool.and_eq_true, decide_eq_true_eq] using hc
  have hb := DiskCovering.N18.Lower.Exact.RationalBoxTree.QDBM.box_contains_of_zero hm hzero hh.1.2
  exact ClosedTree.excludes_supported d.graph d.tree d.matrix point theta
    hbase hanchors hm d.root hh.2 hb hrods

/-- One map for the entire source tree, including every touched common
intersection point.  Only the union of nonzero supports needs to map to rods.
No mapping of unused faces is required. -/
structure TreeTransport (source : DirectRecord) where
  target : Graph source.anchors
  matrix : QDBM (source.anchors+1)
  map : Vertex → Vertex

def TreeTransport.rodCheck {source : DirectRecord} (t : TreeTransport source) : Bool :=
  t.target.check &&
  decide (t.map 0 = 0 ∧ ∀ i : Fin (source.anchors+1),
    t.map (vertex i.val) = vertex i.val) &&
  decide (∀ i j, t.matrix i j ≤ source.matrix i j) &&
  decide (∀ e : Fin source.graph.edges.length, source.active e = true →
    ∃ f : Fin t.target.edges.length,
      (t.target.source f = t.map (source.graph.source e) ∧
        t.target.target f = t.map (source.graph.target e)) ∨
      (t.target.source f = t.map (source.graph.target e) ∧
        t.target.target f = t.map (source.graph.source e)))

/-- All 18 centers map bijectively into actual target centers; boundary
centers are fixed. A touched source face maps to one actual target face,
including all three labels even if some of its three forces vanish. -/
def TreeTransport.faceCheck {source : DirectRecord} (t : TreeTransport source) : Bool :=
  decide (∀ i : Fin 18, ∃ j : Fin 18,
    t.map (vertex (source.anchors+1+i.val)) = vertex (source.anchors+1+j.val)) &&
  decide (∀ i j : Fin 18,
    t.map (vertex (source.anchors+1+i.val)) =
      t.map (vertex (source.anchors+1+j.val)) → i=j) &&
  decide (∀ i : Fin (source.anchors+1),
    t.map (vertex (source.anchors+1+i.val)) = vertex (source.anchors+1+i.val)) &&
  decide (∀ f : Fin source.graph.faces.length,
    (∃ e : Fin source.graph.edges.length, source.active e = true ∧
      source.graph.source e = vertex (source.anchors+1+18+f.val)) →
    ∃ j : Fin t.target.faces.length,
      t.map (vertex (source.anchors+1+18+f.val)) =
        vertex (source.anchors+1+18+j.val) ∧
      ∀ c ∈ source.graph.faces.getD f.val [],
        ∃ d ∈ t.target.faces.getD j.val [],
          t.map (vertex (source.anchors+1+c)) = vertex (source.anchors+1+d))

def TreeTransport.check {source : DirectRecord} (t : TreeTransport source) : Bool :=
  t.rodCheck && t.faceCheck

theorem TreeTransport.touched_face {source : DirectRecord} (t : TreeTransport source)
    (hc : t.check = true) (f : Fin source.graph.faces.length)
    (hactive : ∃ e : Fin source.graph.edges.length, source.active e = true ∧
      source.graph.source e = vertex (source.anchors+1+18+f.val)) :
    ∃ j : Fin t.target.faces.length,
      t.map (vertex (source.anchors+1+18+f.val)) =
        vertex (source.anchors+1+18+j.val) ∧
      ∀ c ∈ source.graph.faces.getD f.val [],
        ∃ d ∈ t.target.faces.getD j.val [],
          t.map (vertex (source.anchors+1+c)) = vertex (source.anchors+1+d) := by
  have hface : t.faceCheck = true := (Bool.and_eq_true_iff.mp hc).2
  unfold TreeTransport.faceCheck at hface
  have hlast := (Bool.and_eq_true_iff.mp hface).2
  exact (of_decide_eq_true hlast) f hactive

/-- A source exclusion transports to the complete target angle domain.  The
same source tree, all its contractions and every one of its force leaves are
retained.  The target may have a different internal kernel. -/
theorem TreeTransport.excludes {source : DirectRecord} (t : TreeTransport source)
    (hs : source.check = true) (hc : t.check = true)
    {r : ℝ} (R : Realization t.target r) (hr : r ≤ (thresholdU : ℝ))
    (hm : t.matrix.Contains R.theta) : False := by
  have hrodCheck : t.rodCheck = true := (Bool.and_eq_true_iff.mp hc).1
  have hh : ((t.target.check = true ∧
      (t.map 0 = 0 ∧ ∀ i : Fin (source.anchors+1),
        t.map (vertex i.val) = vertex i.val)) ∧
      (∀ i j, t.matrix i j ≤ source.matrix i j)) ∧
      (∀ e : Fin source.graph.edges.length, source.active e = true →
        ∃ f : Fin t.target.edges.length,
          (t.target.source f = t.map (source.graph.source e) ∧
            t.target.target f = t.map (source.graph.target e)) ∨
          (t.target.source f = t.map (source.graph.target e) ∧
            t.target.target f = t.map (source.graph.source e))) := by
    simpa only [TreeTransport.rodCheck, Bool.and_eq_true, decide_eq_true_eq] using hrodCheck
  apply source.excludes_on_support hs (fun v => R.point (t.map v)) R.theta
    R.theta_zero
  · simpa only [hh.1.1.2.1] using R.base
  · intro i
    simpa only [hh.1.1.2.2 i] using R.anchors i
  · intro e he
    obtain ⟨f,hf⟩ := hh.2 e he
    have hrod := (R.rods f).trans hr
    rcases hf with hdir | hrev
    · simpa only [hdir.1,hdir.2] using hrod
    · rw [hrev.1,hrev.2,length_vsub_comm] at hrod
      exact hrod
  · exact DiskCovering.N18.Lower.Exact.RationalBoxTree.QDBM.contains_of_entrywise hh.1.2 hm

end DiskCovering.N18.Lower.Residual.Forest
