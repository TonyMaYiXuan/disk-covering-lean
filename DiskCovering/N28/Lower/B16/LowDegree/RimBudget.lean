module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SegmentBudget
public import DiskCovering.N28.Lower.B16.DeepCount

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.RimBudget
open Root (upperRadius)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem eleven_le {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
    (h16 : C.count=16) (hu : σ≤upperRadius) (h11 : A.rim.size=11) :
    originalBlock A.root=interiorSites d ∧
      ∃ z, deepSites d={z} ∧ sqNorm (d z)≤(5*upperRadius-1)^2 := by
  have hcard := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card,h16] at hcard
  have hQ := Finset.card_le_card (originalBlock_subset A.root)
  have hc := DiskCovering.N28.Lower.B16.DeepCount.count_patch A
  have hroot := A.root_off_rim
  have one : (deepSites d).card=1 := by omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
  refine ⟨Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega),z,hz,?_⟩
  exact DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.deep_norm A.diagram.normalized.covering hu hz

end
end DiskCovering.N28.Lower.B16.LowDegree.RimBudget
