module

public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

namespace DiskCovering.Geometry.Rod.MeshCertificate

/-- Cover a point already classified into the initial mesh or a boundary cap.
The classification can concern a fundamental region whose coverage is later
transported to the full disk by symmetry. -/
theorem point_covered_of_regions {n : ℕ} {centers : Fin n → Point} {radius : ℝ}
    {steps : List Step} {v : ℕ → Point} {faces : List Face}
    {ι : Type*} {cap : ι → Point → Prop} {p : Point}
    (region : Contains v faces p ∨ ∃ i, cap i p)
    (valid : ∀ s ∈ steps, s.Valid v)
    (terminal : ∀ f ∈ run steps faces, f.Contains v p →
      ∃ i, sqDist p (centers i) ≤ radius ^ 2)
    (boundary : ∀ i, cap i p → ∃ j, sqDist p (centers j) ≤ radius ^ 2) :
    ∃ i, sqDist p (centers i) ≤ radius ^ 2 := by
  rcases region with mesh | ⟨i, hi⟩
  · exact run_elim valid mesh terminal
  · exact boundary i hi

end DiskCovering.Geometry.Rod.MeshCertificate
