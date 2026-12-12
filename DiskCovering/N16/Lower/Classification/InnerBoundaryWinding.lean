module

public import DiskCovering.N16.Lower.Classification.BoundaryAngleWeight
public import DiskCovering.N16.Lower.Classification.BoundaryFaceSupport
public import DiskCovering.N16.Lower.Classification.BoundaryOwnerRotation
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-! The actual inner-face chain carries one nonzero turn.  Its value is
derived from the owner cycle, not supplied as a geometric premise. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

theorem CyclicBoundaryOwnerWalk.actual_boundary_angle_sum
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1) :
    let E := actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers))
    (∑ e ∈ E, boundaryAngleWeight centers e) = 2*Real.pi ∨
      (∑ e ∈ E, boundaryAngleWeight centers e) = -(2*Real.pi) := by
  classical
  let B := model.ownerEntrySequence.length
  let b := model.boundaryCycleSiteIndex
  let next := model.nextEntryIndex
  let E := actualDirectedBoundary (Finset.univ : Finset (VoronoiFace centers))
  have hB : 3 ≤ B := by dsimp [B]; have := model.ownerEntrySequence_length_ge_eleven; omega
  have hb : Function.Injective b := model.boundaryCycleSiteIndex_injective
  have hnext (i : Fin B) : finRotate B i = next i := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    rfl
  have hbal : Geometry.FiniteComplex.FiniteDirectedCycles.Balanced E := by
    intro v
    exact actualDirectedBoundary_balanced model.centers_injective hnoThree hnoFour
      hnoBoundary Finset.univ v
  have hsimple := actualDirectedBoundary_simple hnoThree
    (Finset.univ : Finset (VoronoiFace centers))
  have hrev : ∀ u v, (u,v) ∈ E → (v,u) ∉ E := by
    intro u v he
    exact hsimple.2 (u,v) he
  have hsupport : ∀ u v, (u,v) ∈ E → ∃ i : Fin B,
      (u = b i ∧ v = b (finRotate B i)) ∨
        (v = b i ∧ u = b (finRotate B i)) := by
    intro u v he
    have hne : u ≠ v := hsimple.1 (u,v) he
    have hedge := (model.actual_boundary_edge_support hnoThree hnoFour hnoBoundary u v).mp
      (Or.inl he)
    change ({u,v} : Finset (Fin m)) ∈ Finset.univ.image
      (fun i : Fin B => ({b i, b (next i)} : Finset (Fin m))) at hedge
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hedge
    have hu : u = b i ∨ u = b (next i) := by
      have : u ∈ ({b i, b (next i)} : Finset (Fin m)) := by rw [hi]; simp
      simpa using this
    have hv : v = b i ∨ v = b (next i) := by
      have : v ∈ ({b i, b (next i)} : Finset (Fin m)) := by rw [hi]; simp
      simpa using this
    refine ⟨i, ?_⟩
    rw [hnext]
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hv, hu⟩
    · exact (hne (hu.trans hv.symm)).elim
  have hcover : ∀ i : Fin B, (b i, b (finRotate B i)) ∈ E ∨
      (b (finRotate B i), b i) ∈ E := by
    intro i
    have hedge : ({b i, b (next i)} : Finset (Fin m)) ∈ model.boundaryEdges := by
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ _, rfl⟩
    simpa only [hnext] using
      (model.actual_boundary_edge_support hnoThree hnoFour hnoBoundary _ _).mpr hedge
  have hne (i : Fin B) : b i ≠ b (next i) := by
    rcases hcover i with h | h
    · rw [hnext] at h
      exact hsimple.1 _ h
    · rw [hnext] at h
      exact Ne.symm (hsimple.1 _ h)
  have hw (i : Fin B) : boundaryAngleWeight centers (b i,b (next i)) =
      signedIncrement (centers (b i)) (centers (b (next i))) := by
    let q := boundaryPoint (model.entryTurn i)
    have htie := model.owner_cycle_tie hnoBoundary i
    have hq : sqNorm q = 1 := htie.1
    have hfar : r^2 < sqNorm q := by
      rw [hq]
      nlinarith [model.cover.1, sq_nonneg (r-1/2)]
    have hx : sqDist (centers (b i)) q ≤ r^2 := by
      have h := cell_distance_le model.cover htie.2.1
      have hsym : sqDist (centers (b i)) q = sqDist q (centers (b i)) := by
        dsimp [sqDist]; ring
      rw [hsym]
      exact h
    have hy : sqDist (centers (b (next i))) q ≤ r^2 := by
      have h := cell_distance_le model.cover htie.2.2
      have hsym : sqDist (centers (b (next i))) q = sqDist q (centers (b (next i))) := by
        dsimp [sqDist]; ring
      rw [hsym]
      exact h
    exact boundaryAngleWeight_eq_signed centers (b i,b (next i)) (hne i) hfar hx hy
  have hforward_sum : (∑ i : Fin B, boundaryAngleWeight centers (b i,b (next i))) =
      2*Real.pi := by
    calc
      _ = ∑ i : Fin B, signedIncrement (centers (b i)) (centers (b (next i))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hw i
      _ = 2*Real.pi := model.boundary_site_winding hnoBoundary
  have hreverse_sum : (∑ i : Fin B, boundaryAngleWeight centers (b (next i),b i)) =
      -(2*Real.pi) := by
    calc
      _ = ∑ i : Fin B, -boundaryAngleWeight centers (b i,b (next i)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact boundaryAngleWeight_swap centers (b i,b (next i))
      _ = -(2*Real.pi) := by rw [Finset.sum_neg_distrib, hforward_sum]
  have horient := Geometry.FiniteComplex.FiniteDirectedCycles.coherent_cycle_orientation hB b hb E hbal hrev hsupport hcover
  rcases horient with hf | hr
  · left
    have hE : E = Finset.univ.image (fun i : Fin B => (b i,b (next i))) := by
      ext ⟨u,v⟩
      constructor
      · intro he
        obtain ⟨i, hi | hi⟩ := hsupport u v he
        · apply Finset.mem_image.mpr
          refine ⟨i, Finset.mem_univ _, ?_⟩
          rw [hnext] at hi
          exact Prod.ext hi.1.symm hi.2.symm
        · rw [hnext] at hi
          have hback : (b (next i),b i) ∈ E := by simpa [hi.1, hi.2] using he
          have hfront := hf i
          rw [hnext] at hfront
          exact (hrev _ _ hfront hback).elim
      · intro he
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
        have hfront := hf i
        rw [hnext] at hfront
        simpa [hi] using hfront
    have hinj : Function.Injective (fun i : Fin B => (b i,b (next i))) := by
      intro i j hij
      exact hb (congrArg Prod.fst hij)
    change (∑ e ∈ E, boundaryAngleWeight centers e) = 2*Real.pi
    rw [hE, Finset.sum_image hinj.injOn]
    exact hforward_sum
  · right
    have hE : E = Finset.univ.image (fun i : Fin B => (b (next i),b i)) := by
      ext ⟨u,v⟩
      constructor
      · intro he
        obtain ⟨i, hi | hi⟩ := hsupport u v he
        · rw [hnext] at hi
          have hfront : (b i,b (next i)) ∈ E := by simpa [hi.1, hi.2] using he
          have hback := hr i
          rw [hnext] at hback
          exact (hrev _ _ hback hfront).elim
        · apply Finset.mem_image.mpr
          refine ⟨i, Finset.mem_univ _, ?_⟩
          rw [hnext] at hi
          exact Prod.ext hi.2.symm hi.1.symm
      · intro he
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
        have hback := hr i
        rw [hnext] at hback
        simpa [hi] using hback
    have hinj : Function.Injective (fun i : Fin B => (b (next i),b i)) := by
      intro i j hij
      exact hb (congrArg Prod.snd hij)
    change (∑ e ∈ E, boundaryAngleWeight centers e) = -(2*Real.pi)
    rw [hE, Finset.sum_image hinj.injOn]
    exact hreverse_sum

/-- The uncanceled actual III boundary has nonzero weight, with no assumption
on the discarded III–III edges. -/
theorem CyclicBoundaryOwnerWalk.inner_boundary_angle_nonzero
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hsmall : 3*r < 1) :
    (∑ e ∈ actualDirectedBoundary (innerVoronoiFaces centers),
      boundaryAngleWeight centers e) ≠ 0 := by
  have heq := innerVoronoiFaces_boundary_angle_sum model.cover model.centers_injective
    hnoThree hnoFour hnoBoundary hsmall
  have hw := model.actual_boundary_angle_sum hnoThree hnoFour hnoBoundary hsmall
  rcases hw with h | h <;> rw [heq] at h <;> rw [h] <;> nlinarith [Real.pi_pos]

end
end DiskCovering.N16.Lower.Classification
