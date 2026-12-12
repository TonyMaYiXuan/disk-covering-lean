module

public import DiskCovering.N16.Lower.Classification.PairIncidence

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

/-- When an actual adjacent pair has exactly one common boundary point,
its other endpoint is the witness of exactly one actual triangular face. -/
theorem pair_faces_eq_one_of_unique_boundary {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hpunit : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p)
    (hunique : ∀ q, sqNorm q = 1 → VoronoiCell centers i q →
      VoronoiCell centers j q → q = p) :
    (voronoiPairFaces centers i j).card = 1 := by
  classical
  obtain ⟨e⟩ := actual_pair_has_extrema centers hinj hcenters
    hnoThree hnoFour hnoBoundary hij ⟨p, hpi, hpj⟩
  have hface : ∃ f : VoronoiFace centers, i ∈ f.val ∧ j ∈ f.val := by
    rcases e.boundary_at_endpoint hinj hij hpunit hpi hpj with hpmin | hpmax
    · rcases e.maximum_kind with hboundary | ⟨f, hfi, hfj, _⟩
      · have heq := hunique e.maximum hboundary e.maximum_i e.maximum_j
        exact False.elim (e.distinct (hpmin.symm.trans heq.symm))
      · exact ⟨f, hfi, hfj⟩
    · rcases e.minimum_kind with hboundary | ⟨f, hfi, hfj, _⟩
      · have heq := hunique e.minimum hboundary e.minimum_i e.minimum_j
        exact False.elim (e.distinct (heq.trans hpmax))
      · exact ⟨f, hfi, hfj⟩
  obtain ⟨f, hfi, hfj⟩ := hface
  have hmem : f.val ∈ voronoiPairFaces centers i j := by
    simp [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces, f.prop, hfi, hfj]
  have hlower : 0 < (voronoiPairFaces centers i j).card := Finset.card_pos.mpr ⟨f.val, hmem⟩
  have hupper := pair_faces_le_one_of_boundary centers hinj hcenters
    hnoThree hnoFour hnoBoundary hij hpunit hpi hpj
  omega

end DiskCovering.N16.Lower.Classification
