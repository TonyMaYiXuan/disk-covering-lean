module

public import DiskCovering.N16.Lower.Classification.InnerBoundaryWinding
public import DiskCovering.N16.Lower.Classification.InnerBoundarySupport

@[expose] public section

/-! Extract a real supported simple cycle from the nonzero III-face chain;
the finite count uses the same actual centers as the boundary owner walk. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

theorem CyclicBoundaryOwnerWalk.exists_actual_inner_cycle
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1) :
    ∃ c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle
        (actualDirectedBoundary (innerVoronoiFaces centers)),
      3 ≤ c.length ∧
      (∑ i : Fin c.length, signedIncrement (centers (c.vertex i))
        (centers (c.vertex (finRotate c.length i)))) ≠ 0 ∧
      model.ownerEntrySequence.length + c.length ≤ m ∧
      ∀ i, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (c.vertex i) q := by
  classical
  let E := actualDirectedBoundary (innerVoronoiFaces centers)
  have hbal : Geometry.FiniteComplex.FiniteDirectedCycles.Balanced E := by
    intro v
    exact actualDirectedBoundary_balanced model.centers_injective hnoThree hnoFour
      hnoBoundary (innerVoronoiFaces centers) v
  have hsum : (∑ e ∈ E, (fun u v => boundaryAngleWeight centers (u,v)) e.1 e.2) ≠ 0 :=
    model.inner_boundary_angle_nonzero hnoThree hnoFour hnoBoundary hsmall
  obtain ⟨c, hweight⟩ := Geometry.FiniteComplex.FiniteDirectedCycles.exists_nonzero_weight_cycle E
    (fun u v => boundaryAngleWeight centers (u,v)) hbal hsum
  have hsimple := actualDirectedBoundary_simple hnoThree (innerVoronoiFaces centers)
  have hself : ∀ u, (u,u) ∉ E := by
    intro u he
    exact hsimple.1 (u,u) he rfl
  have hrev : ∀ u v, (u,v) ∈ E → (v,u) ∉ E := by
    intro u v he
    exact hsimple.2 (u,v) he
  have hlen := c.length_ge_three hself hrev
  have htrue : (∑ i : Fin c.length, boundaryAngleWeight centers
      (c.vertex i,c.vertex (finRotate c.length i))) =
      ∑ i : Fin c.length, signedIncrement (centers (c.vertex i))
        (centers (c.vertex (finRotate c.length i))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (inner_boundary_angle_and_segment model.cover model.centers_injective
      model.centers_in_disk hnoThree hnoFour hnoBoundary hsmall _ (c.edge_mem i)).1
  rw [htrue] at hweight
  have hinner (i : Fin c.length) :
      ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers (c.vertex i) q := by
    have he := c.edge_mem i
    have hkeep := Finset.mem_filter.mp he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp hkeep.1
    have hsites := (Finset.mem_filter.mp hf).2
    obtain ⟨_, _, _, _, hi, _, _, _⟩ := f.positive_edge_side hnoThree _ hef
    exact hsites _ hi
  let b := model.boundaryCycleSiteIndex
  let O : Finset (Fin m) := Finset.univ.image b
  let C : Finset (Fin m) := Finset.univ.image c.vertex
  have hdisj : Disjoint O C := by
    apply Finset.disjoint_left.mpr
    intro v hvO hvC
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvO
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvC
    have heq : c.vertex i = b j := hi.trans hj.symm
    have htie := model.owner_cycle_tie hnoBoundary j
    have hcell : VoronoiCell centers (c.vertex i) (boundaryPoint (model.entryTurn j)) := by
      rw [heq]
      exact htie.2.1
    exact hinner i ⟨_, htie.1, hcell⟩
  have hO : O.card = model.ownerEntrySequence.length := by
    simpa [O] using Finset.card_image_of_injective Finset.univ
      model.boundaryCycleSiteIndex_injective
  have hC : C.card = c.length := by
    simpa [C] using Finset.card_image_of_injective Finset.univ c.vertex_injective
  have hcount := Finset.card_le_univ (O ∪ C)
  rw [Finset.card_union_of_disjoint hdisj, hO, hC] at hcount
  have hcount' : model.ownerEntrySequence.length + c.length ≤ m := by simpa using hcount
  exact ⟨c, hlen, hweight, hcount', hinner⟩

end
end DiskCovering.N16.Lower.Classification
