module

public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary

@[expose] public section

/-! Compatibility entry point for the authoritative orientation providers.

FaceSides, OrientedFaces and DirectedBoundary contain the common proofs.
This entry point retains only the additional reverse-edge lemma, avoiding
duplicate declarations when the generic finite-complex and radial-diagram
constructions are imported together. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi

theorem VoronoiFace.positive_edge_not_reverse {m : ℕ}
    {centers : Fin m → Point} (f : VoronoiFace centers) (e : Fin m × Fin m)
    (he : e ∈ f.positiveEdges) : e.swap ∉ f.positiveEdges := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have he' : e = (a,b) ∨ e = (b,c) ∨ e = (c,a) := by
    simpa [VoronoiFace.positiveEdges, a, b, c] using he
  rcases he' with h | h | h <;> subst e <;>
    simp [VoronoiFace.positiveEdges, a, b, c,
      hab, hab.symm, hbc, hbc.symm, hac, hac.symm]

end DiskCovering.Geometry.UnitDiskVoronoi
