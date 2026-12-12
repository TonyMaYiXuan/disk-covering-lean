module

public import DiskCovering.Geometry.UnitDiskVoronoi.OrientedFaces

@[expose] public section

/-! The reduced boundary of a finite family of actual positive-oriented
faces: opposite internal occurrences cancel before angles are evaluated. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open scoped BigOperators

noncomputable section

def actualDirectedEdges {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (VoronoiFace centers)) : Finset (Fin m × Fin m) :=
  faces.biUnion VoronoiFace.positiveEdges

def actualDirectedBoundary {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (VoronoiFace centers)) : Finset (Fin m × Fin m) := by
  classical
  exact (actualDirectedEdges faces).filter (fun e => e.swap ∉ actualDirectedEdges faces)

private def edgeFlow {m : ℕ} (v : Fin m) (e : Fin m × Fin m) : ℤ :=
  (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0)

/-- Each positively oriented triangular boundary has zero net flow. -/
private theorem VoronoiFace.positive_edges_flow {m : ℕ}
    {centers : Fin m → Point} (f : VoronoiFace centers) (v : Fin m) :
    (∑ e ∈ f.positiveEdges, edgeFlow v e) = 0 := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have hABBC : (a,b) ≠ (b,c) := fun h => hab (congrArg Prod.fst h)
  have hABCA : (a,b) ≠ (c,a) := fun h => hac (congrArg Prod.fst h)
  have hBCCA : (b,c) ≠ (c,a) := fun h => hbc (congrArg Prod.fst h)
  have hsum : (∑ e ∈ f.positiveEdges, edgeFlow v e) =
      edgeFlow v (a,b) + edgeFlow v (b,c) + edgeFlow v (c,a) := by
    simp [VoronoiFace.positiveEdges, a, b, c,
      hABBC, hABCA, hBCCA, add_assoc]
  rw [hsum]
  dsimp [edgeFlow]
  ring

/-- The reduced directed boundary has no loop and never keeps both directions. -/
theorem actualDirectedBoundary_simple {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (faces : Finset (VoronoiFace centers)) :
    (∀ e ∈ actualDirectedBoundary faces, e.1 ≠ e.2) ∧
      (∀ e ∈ actualDirectedBoundary faces, e.swap ∉ actualDirectedBoundary faces) := by
  classical
  constructor
  · intro e he
    have heall : e ∈ actualDirectedEdges faces := (Finset.mem_filter.mp he).1
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp heall
    exact (f.positive_edge_side hnoThree e hef).1
  · intro e he hrev
    have hnot := (Finset.mem_filter.mp he).2
    exact hnot (Finset.mem_filter.mp hrev).1

/-- The remaining directed boundary is balanced at every actual site. -/
theorem actualDirectedBoundary_balanced {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (v : Fin m) :
    ((actualDirectedBoundary faces).filter (fun e => e.1 = v)).card =
      ((actualDirectedBoundary faces).filter (fun e => e.2 = v)).card := by
  classical
  let all := actualDirectedEdges faces
  let paired := all.filter (fun e => e.swap ∈ all)
  let boundary := actualDirectedBoundary faces
  have hdisj : (↑faces : Set (VoronoiFace centers)).PairwiseDisjoint
      VoronoiFace.positiveEdges := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hef heg
    exact hfg (positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g e hef heg)
  have hall : (∑ e ∈ all, edgeFlow v e) = 0 := by
    change (∑ e ∈ faces.biUnion VoronoiFace.positiveEdges, edgeFlow v e) = 0
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_eq_zero
    intro f _
    exact f.positive_edges_flow v
  have hnoloop : ∀ e ∈ all, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
    exact (f.positive_edge_side hnoThree e hef).1
  have hpaired : (∑ e ∈ paired, edgeFlow v e) = 0 := by
    apply Finset.sum_involution (fun e _ => e.swap)
    · intro e he
      dsimp [edgeFlow]
      ring
    · intro e he hn hswap
      have heq : e.2 = e.1 := by simpa using congrArg Prod.fst hswap
      exact (hnoloop e (Finset.mem_filter.mp he).1) heq.symm
    · intro e he
      exact Prod.swap_swap e
    · intro e he
      have hp := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      exact ⟨hp.2, by simpa using hp.1⟩
  have hpart : (∑ e ∈ boundary, edgeFlow v e) +
      (∑ e ∈ paired, edgeFlow v e) = ∑ e ∈ all, edgeFlow v e := by
    simpa [boundary, paired, actualDirectedBoundary, all] using
      (Finset.sum_filter_add_sum_filter_not all
        (fun e => e.swap ∉ all) (edgeFlow v))
  have hflow : (∑ e ∈ boundary, edgeFlow v e) = 0 := by linarith
  have hout : (∑ e ∈ boundary, if e.1 = v then (1 : ℤ) else 0) =
      ((boundary.filter (fun e => e.1 = v)).card : ℤ) := by simp
  have hin : (∑ e ∈ boundary, if e.2 = v then (1 : ℤ) else 0) =
      ((boundary.filter (fun e => e.2 = v)).card : ℤ) := by simp
  simp only [edgeFlow, Finset.sum_sub_distrib] at hflow
  rw [hout, hin] at hflow
  exact_mod_cast (sub_eq_zero.mp hflow)

/-- An antisymmetric weight can be evaluated after all opposite face edges
have canceled. No geometric interpretation of the canceled edges is needed. -/
theorem actualDirectedBoundary_sum {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (w : Fin m × Fin m → ℝ)
    (hw : ∀ e, w e.swap = -w e) :
    (∑ e ∈ actualDirectedBoundary faces, w e) =
      ∑ f ∈ faces, ∑ e ∈ f.positiveEdges, w e := by
  classical
  let all := actualDirectedEdges faces
  let paired := all.filter (fun e => e.swap ∈ all)
  have hdisj : (↑faces : Set (VoronoiFace centers)).PairwiseDisjoint
      VoronoiFace.positiveEdges := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hef heg
    exact hfg (positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g e hef heg)
  have hall : (∑ e ∈ all, w e) =
      ∑ f ∈ faces, ∑ e ∈ f.positiveEdges, w e := by
    change (∑ e ∈ faces.biUnion VoronoiFace.positiveEdges, w e) = _
    rw [Finset.sum_biUnion hdisj]
  have hpaired : (∑ e ∈ paired, w e) = 0 := by
    apply Finset.sum_involution (fun e _ => e.swap)
    · intro e he
      rw [hw]
      ring
    · intro e he hn hswap
      have h := hw e
      rw [hswap] at h
      exact hn (by linarith)
    · intro e he
      exact Prod.swap_swap e
    · intro e he
      have hp := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      exact ⟨hp.2, by simpa using hp.1⟩
  have hpart : (∑ e ∈ actualDirectedBoundary faces, w e) +
      (∑ e ∈ paired, w e) = ∑ e ∈ all, w e := by
    simpa [paired, actualDirectedBoundary, all] using
      (Finset.sum_filter_add_sum_filter_not all
        (fun e => e.swap ∉ all) w)
  linarith

end
end DiskCovering.Geometry.UnitDiskVoronoi
