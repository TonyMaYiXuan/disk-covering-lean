module

public import DiskCovering.N29.Lower.Classification.OriginalScaledFaceArea
public import DiskCovering.N29.Lower.B15.AnnularAngles
public import DiskCovering.N29.Lower.Classification.OriginalOrientation
public import DiskCovering.N29.Lower.B15.Star
public import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints
public import DiskCovering.N29.Lower.Classification.OriginalOwnerAdvance

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OriginalArea
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler Geometry.Wheel.WheelTriangleGeometry Geometry.Basic.VectorAngle
open B17Unit22.OrdinaryFoot
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem owner_total {m : ℕ} (M : CappedMinimum m n r d) :
    (∑ f∈D.labels.1,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle d f)=
      ((D.labels.1.card:ℝ)-2*((Finset.univ \ positiveOwners d).card:ℝ))*Real.pi := by
  have h (f) (hf : f∈D.labels.1) :
      DiskCovering.N29.Lower.Classification.FifteenOuter.innerAngle d f+DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle d f=Real.pi := by
    rw [DiskCovering.N29.Lower.Classification.FifteenOuter.innerAngle,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
    exact DiskCovering.N29.Lower.Classification.OriginalAngles.face D M hf
  have S := Finset.sum_congr rfl h
  rw [Finset.sum_add_distrib,B15.Classification.FifteenOuter.inner_total (D:=D) M,Finset.sum_const,nsmul_eq_mul] at S
  linarith only [S]

end
end DiskCovering.N29.Lower.Classification.OriginalArea
