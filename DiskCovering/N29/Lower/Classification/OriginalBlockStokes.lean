module

public import DiskCovering.N29.Lower.B18.K9.Cycle
public import DiskCovering.N29.Lower.Classification.ShellPatchStokes
public import DiskCovering.N29.Lower.Classification.OriginalAreaAngles

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.BlockStokes
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {K : DiagramLabels n}

theorem scaled {m : ℕ} (a : Orientation K) {Q : Finset (Fin n)} {d : Fin n→Point} {v : Fin m→Fin n}
    (positive : ∀ f,0<tripleArea d (a.val f)) (h : Identity a Q d v) :
    ((B17Unit22.OrdinaryFoot.q:ℝ)^2/2)*(∑ i,cross (d (v i)) (d (v (finRotate m i))))=
      ∑ f∈onBlock K.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.area a d f := by
  unfold Identity at h
  rw [h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  have mem := (Finset.mem_filter.mp hf).1
  rw [mass,dite_eq_left mem,abs_of_pos (positive ⟨f,mem⟩),DiskCovering.N29.Lower.Classification.OriginalArea.area,dite_eq_left mem]
  simp only [tripleArea,DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient]; ring

end
end DiskCovering.N29.Lower.Classification.BlockStokes
