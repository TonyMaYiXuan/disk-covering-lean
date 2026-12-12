module

public import DiskCovering.N20.Lower.Classification.AngularDerivation
public import DiskCovering.N20.Lower.Residual.ActualForest
public import DiskCovering.N20.Lower.Residual.CandidateTree
meta import DiskCovering.N20.Lower.Residual.ActualForest
meta import DiskCovering.N20.Lower.Residual.CandidateTree

@[expose] public section

namespace DiskCovering.N20.Lower.Classification.AngularDomain

open DiskCovering.N20.Lower.Classification.AngularGeometry Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport Geometry.UnitDiskVoronoi

theorem actual_row_domain (index n : ℕ) (row : RawRecord)
    (hrow : Residual.Forest.ActualForest.rows[index]? = some row) (h : row.ValidAt n)
    {r : ℝ} (x : Realization (networkAt n row h) r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (hu : OrderedAngles u)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i)) :
    RowInDifferenceAt n row u := by
  have hc := Residual.Forest.ActualForest.angular_checked index row hrow
  have hn : row.boundary-1 = n := by have := h.1; omega
  rw [hn] at hc
  exact rowCheckAt_sound n row h hc x u hr hrU hu hbase hangle

theorem candidateCheck_true : check Residual.Forest.CandidateTree.network Residual.Forest.CandidateTree.raw = true := by
  native_decide

theorem candidate_domain {r : ℝ} (x : Realization Residual.Forest.CandidateTree.network r)
    (u : Fin 12 → ℝ) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hu : OrderedAngles u) (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i)) :
    InDifference Residual.Forest.CandidateTree.difference u := by
  obtain ⟨M,hM,hm⟩ := check_sound Residual.Forest.CandidateTree.network Residual.Forest.CandidateTree.raw
    candidateCheck_true x u hr hrU hu hbase hangle
  simpa [Residual.Forest.CandidateTree.difference,hM] using hm

end DiskCovering.N20.Lower.Classification.AngularDomain
