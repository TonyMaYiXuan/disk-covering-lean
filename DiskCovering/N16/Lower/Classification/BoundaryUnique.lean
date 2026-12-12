module

public import DiskCovering.N16.Lower.Classification.BoundaryOwner

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

/-- The same unordered pair of actual owner cells cannot meet the unit
circle at two different points. -/
theorem CyclicBoundaryOwnerWalk.boundary_pair_tie_unique
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p q : Point}
    (hpunit : sqNorm p = 1) (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p)
    (hqunit : sqNorm q = 1) (hqi : VoronoiCell centers i q) (hqj : VoronoiCell centers j q) :
    p = q := by
  classical
  obtain ⟨a, ha, hap⟩ := model.boundary_pair_is_cycle_edge hnoBoundary hij hpunit hpi hpj
  obtain ⟨b, hb, hbq⟩ := model.boundary_pair_is_cycle_edge hnoBoundary hij hqunit hqi hqj
  have hB : 3 ≤ model.ownerEntrySequence.length := by
    have := model.ownerEntrySequence_length_ge_eleven
    omega
  have hnext (x : Fin model.ownerEntrySequence.length) :
      model.nextEntryIndex x = cyclicSuccessor (by omega) x := by
    apply Fin.ext
    rfl
  have hab : a = b := by
    apply cyclic_owner_edge_unique hB model.boundaryCycleSiteIndex
      model.boundaryCycleSiteIndex_injective a b
    have heq := ha.symm.trans hb
    simpa only [← hnext a, ← hnext b] using heq
  rw [hab] at hap
  exact hap.trans hbq.symm

/-- Each actual boundary edge is incident to exactly one actual face. -/
theorem CyclicBoundaryOwnerWalk.boundary_pair_faces_eq_one
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hpunit : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card = 1 := by
  apply pair_faces_eq_one_of_unique_boundary centers model.centers_injective
    model.centers_in_disk hnoThree hnoFour hnoBoundary hij hpunit hpi hpj
  intro q hqunit hqi hqj
  exact model.boundary_pair_tie_unique hnoBoundary hij hqunit hqi hqj hpunit hpi hpj

end DiskCovering.N16.Lower.Classification
