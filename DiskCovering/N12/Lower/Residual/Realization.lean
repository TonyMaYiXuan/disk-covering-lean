module

public import DiskCovering.N12.Lower.Energy.Partition
public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
public import DiskCovering.N12.Lower.Classification.CyclicGeometry

@[expose] public section

/-! Apply each original energy forest to an actual realization of its
literal face list.  The node count, every rod endpoint and every angular
pair are obtained from the finite input binding, not from additional
geometric assumptions on the competitor. -/

namespace DiskCovering.N12.Lower.Residual
open Root (angleCap)
open scoped BigOperators
open DiskCovering.N12.Lower.Classification DiskCovering.N12.Lower.Energy.Metric DiskCovering.N12.Lower.Energy.Inputs.Metric

noncomputable section

theorem realization_lower (c : Topology 202)
    (hc : c ∈ ActualData.Actual.certificates) (e : CatalogEntry)
    (he : (tableAt c.boundary c.interior)[c.index]? = some e)
    (ht : tableCheck ActualData.Inputs.Actual.trigTable = true)
    (hcheck : c.check ActualData.Inputs.Actual.trigTable = true)
    {r : ℝ} (R : Realization c.boundary c.interior e.faces r) :
    (target : ℝ) < r^2 := by
  have hb := actual_residual_binding c hc
  have hb' : e.metricIndex = none ∧ e.faces.map DiskCovering.N12.Lower.Energy.Metric.Face.asTriple = c.faces ∧
      c.vertices = graphVertexCount c.boundary c.interior e.faces ∧
      List.ofFn (fun k => ((c.edges k).1.val,(c.edges k).2.val)) =
        graphEdges c.boundary c.interior e.faces ∧
      (∀ k, (c.anchorPairs k).1.val = (c.gapPairs k).1 ∧
        (c.anchorPairs k).2.val = (c.gapPairs k).2 ∧
        (c.gapPairs k).1 < (c.gapPairs k).2 ∧
        (c.gapPairs k).2 < c.boundary) := by
    simpa only [residualBindingCheck,he,decide_eq_true_eq] using hb
  let vertex := Fin.cast hb'.2.2.1
  let z : Fin c.vertices → Point := fun v => R.point (vertex v)
  have hrods : ∀ k, sqDist (z (c.edges k).1) (z (c.edges k).2) ≤ r^2 := by
    intro k
    have hm : ((c.edges k).1.val,(c.edges k).2.val) ∈
        graphEdges c.boundary c.interior e.faces := by
      rw [← hb'.2.2.2.1]
      exact List.mem_ofFn.mpr ⟨k,rfl⟩
    exact R.rods _ hm (vertex (c.edges k).1).isLt (vertex (c.edges k).2).isLt
  have harcs : ∀ k, sqDist (z (c.anchorPairs k).1) (z (c.anchorPairs k).2) =
      2*(1-Real.cos (Exact.Interval.GapAngleBox.segmentSumR R.gap
        (c.gapPairs k).1 (c.gapPairs k).2)) := by
    intro k
    obtain ⟨hfirst,hsecond,hlt,hbound⟩ := hb'.2.2.2.2 k
    let i : Fin c.boundary := ⟨(c.gapPairs k).1,hlt.trans hbound⟩
    let j : Fin c.boundary := ⟨(c.gapPairs k).2,hbound⟩
    have hi : vertex (c.anchorPairs k).1 =
        anchorVertex c.boundary c.interior e.faces i := Fin.ext hfirst
    have hj : vertex (c.anchorPairs k).2 =
        anchorVertex c.boundary c.interior e.faces j := Fin.ext hsecond
    dsimp only [z]
    rw [hi,hj]
    exact R.arcs i j hlt.le
  apply Topology.lower ActualData.Inputs.Actual.trigTable c ht hcheck z R.gap r _ R.gap_sum hrods harcs
  intro i
  exact ⟨(R.gap_pos i).le,by simpa only [gapCap,angleCap] using R.gap_le i⟩

end
end DiskCovering.N12.Lower.Residual
