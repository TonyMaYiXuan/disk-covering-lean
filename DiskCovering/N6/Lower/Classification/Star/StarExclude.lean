module

public import DiskCovering.N6.Lower.Classification.ActualShapes
public import DiskCovering.N6.Lower.Classification.Star.StarActual

@[expose] public section

/-! The three-ear representative cannot be the complete real face family. -/

namespace DiskCovering.N6.Lower.Classification.Star.StarActual
open Root (radius)

open Geometry.SixDisk

open Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.SixDisk.FiniteShapes
noncomputable section

theorem star_center_parity (offset : Vertex) (reversed : Bool) :
    ({0,2,4} : Face) ∈ relabelFamily star offset reversed ∨
    ({1,3,5} : Face) ∈ relabelFamily star offset reversed := by
  fin_cases offset <;> cases reversed <;> decide +kernel

theorem actual_face_of_triangle {centers : Fin 6 → Point}
    (C : BoundaryCycle centers) (hcount : C.count = 6) (i j k : Fin 6)
    (hmem : ({i,j,k} : Finset (Fin 6)) ∈ cycleFaces C hcount) :
    ∃ f : VoronoiFace centers,
      cycleLabelEquiv C hcount i ∈ f.val ∧
      cycleLabelEquiv C hcount j ∈ f.val ∧
      cycleLabelEquiv C hcount k ∈ f.val := by
  classical
  obtain ⟨g, hg, heq⟩ := Finset.mem_map.mp hmem
  simp only [Equiv.toEmbedding_apply] at heq
  let f : VoronoiFace centers := ⟨g,hg⟩
  have hi : i ∈ (cycleLabelEquiv C hcount).symm.finsetCongr g := by rw [heq]; simp
  have hj : j ∈ (cycleLabelEquiv C hcount).symm.finsetCongr g := by rw [heq]; simp
  have hk : k ∈ (cycleLabelEquiv C hcount).symm.finsetCongr g := by rw [heq]; simp
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa [f, Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hi
  · simpa [f, Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hj
  · simpa [f, Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hk

theorem actual_faces_not_star {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : C.count = 6) (offset : Vertex) (reversed : Bool) :
    cycleFaces C hcount ≠ relabelFamily star offset reversed := by
  intro heq
  have hcenter := star_center_parity offset reversed
  rw [← heq] at hcenter
  rcases hcenter with heven | hodd
  · obtain ⟨f,h0,h2,h4⟩ := actual_face_of_triangle C hcount 0 2 4 heven
    apply no_even_face h C hcount f
    · simpa [cycleLabelEquiv_apply, Geometry.SixDisk.index] using h0
    · simpa [cycleLabelEquiv_apply, Geometry.SixDisk.index] using h2
    · simpa [cycleLabelEquiv_apply, Geometry.SixDisk.index] using h4
  · obtain ⟨f,h1,h3,h5⟩ := actual_face_of_triangle C hcount 1 3 5 hodd
    apply no_odd_face h C hcount f
    · simpa [cycleLabelEquiv_apply, Geometry.SixDisk.index] using h1
    · simpa [cycleLabelEquiv_apply, Geometry.SixDisk.index] using h3
    · simpa [cycleLabelEquiv_apply, Geometry.SixDisk.index] using h5

end
end DiskCovering.N6.Lower.Classification.Star.StarActual

namespace DiskCovering.N6.Lower.Classification.Star
open Root (radius)

open Geometry.SixDisk
open Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

/-- An actual normalized six-disk cover has a fan or a path as its
complete four-face family.  No symmetry of the physical centers is assumed. -/
theorem actual_faces_two_types {centers : Fin 6 → Point}
    (h : NormalizedCover centers radius) (C : BoundaryCycle centers)
    (hcount : C.count = 6) : Geometry.SixDisk.FiniteShapes.TwoTypes (cycleFaces C hcount) := by
  exact Geometry.SixDisk.FiniteShapes.threeTypes_to_twoTypes _
    (actual_faces_three_types h C hcount)
    (StarActual.actual_faces_not_star h C hcount)

end
end DiskCovering.N6.Lower.Classification.Star
