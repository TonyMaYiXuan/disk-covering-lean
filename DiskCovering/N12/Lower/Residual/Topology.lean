module

public import DiskCovering.N12.Lower.Residual.Row
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N12.Lower.Residual
open scoped BigOperators

/-- This record contains only finite discrete/rational input. -/
structure Topology (tableSize : ℕ) where
  boundary : ℕ
  interior : ℕ
  index : ℕ
  vertices : ℕ
  edgeCount : ℕ
  pairCount : ℕ
  rowCount : ℕ
  faces : List (ℕ × ℕ × ℕ)
  edges : Fin edgeCount → Fin vertices × Fin vertices
  anchorPairs : Fin pairCount → Fin vertices × Fin vertices
  gapPairs : Fin pairCount → ℕ × ℕ
  rows : Fin rowCount → Row vertices edgeCount pairCount
  tree : ForestTree boundary rowCount pairCount tableSize

def Topology.key {t : ℕ} (c : Topology t) : ℕ × ℕ × ℕ :=
  (c.boundary,c.interior,c.index)

/-- Every original coefficient input is decoded once, then all entries are
stored as finite vectors before the forest traverses its leaves. -/
def Topology.coefficientRows {t : ℕ} (c : Topology t) :
    Exact.Certificate.FiniteTable.FiniteMatrix ℚ c.rowCount c.pairCount :=
  ⟨Vector.ofFn (fun k =>
    let values := (c.rows k).coefficientInput.decode.getD (fun _ => 0)
    Vector.ofFn values)⟩

theorem Topology.coefficientRows_get {t : ℕ} (c : Topology t) :
    c.coefficientRows.get = (fun k => (c.rows k).coefficient) := by
  funext k j
  simp only [Topology.coefficientRows, Exact.Certificate.FiniteTable.FiniteMatrix.get]
  rw [Exact.Certificate.FiniteTable.vector_get_ofFn]
  rw [Exact.Certificate.FiniteTable.vector_get_ofFn]
  rfl

def Topology.check {t : ℕ}
    (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (c : Topology t) : Bool :=
  let coefficients := c.coefficientRows
  decide (∀ k, (c.rows k).check c.edges c.anchorPairs = true) &&
  c.tree.check c.gapPairs coefficients.get table (initialBox c.boundary)

theorem Topology.lower {t : ℕ}
    (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (c : Topology t) (ht : tableCheck table = true) (hc : c.check table = true)
    (z : Fin c.vertices → Point) (g : Fin c.boundary → ℝ) (s : ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ))
    (hsum : ∑ i, g i = 2*Real.pi)
    (hrods : ∀ k, sqDist (z (c.edges k).1) (z (c.edges k).2) ≤ s^2)
    (harcs : ∀ k, sqDist (z (c.anchorPairs k).1) (z (c.anchorPairs k).2) =
      2*(1-Real.cos (Exact.Interval.GapAngleBox.segmentSumR g
        (c.gapPairs k).1 (c.gapPairs k).2))) :
    (target : ℝ) < s^2 := by
  have h : (∀ k, (c.rows k).check c.edges c.anchorPairs = true) ∧
      c.tree.check c.gapPairs (fun k => (c.rows k).coefficient) table
        (initialBox c.boundary) = true := by
    simpa only [Topology.check, Topology.coefficientRows_get, Bool.and_eq_true, decide_eq_true_eq] using hc
  exact forest_rod_lower c.edges c.anchorPairs c.gapPairs c.rows table c.tree
    h.1 ht h.2 z g s hg hsum hrods harcs

end DiskCovering.N12.Lower.Residual
