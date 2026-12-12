module

public import DiskCovering.N28.Lower.Classification.PatchDegrees

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenChart
open Root (upperRadius)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Classification.AnnularReading Classification.OneDeepPatch

abbrev Node := Classification.OneDeepPatch.Node 10
abbrev Tile := Classification.OneDeepPatch.Tile 10
abbrev shell := @Classification.OneDeepPatch.shell 10
abbrev space := Classification.OneDeepPatch.space 10

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading 10 A.rim.size rev) (D : deepSites d={A.root.val})

theorem onShell (i : Fin 10) : (chart S D).node (shell i)=label A S i:=by
  exact Classification.OneDeepPatch.onShell S D i

theorem represents (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    space.Represents (chart S D).patch :=
  Classification.OneDeepPatch.represents S D h10 hu hn

theorem count (_h17 : C.count=17) (h10 : A.rim.size=10) : (chart S D).patch.card=10 := by
  have c := (chart S D).count
  have Qsize := (chart S D).image
  have sz := congrArg Finset.card Qsize
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at sz
  omega

include S D in
theorem full (h17 : C.count=17) : originalBlock A.root=interiorSites d := by
  have h := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17] at h
  have sz := congrArg Finset.card (chart S D).image
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at sz
  exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)

theorem degree : Classification.OneDeepPatch.internal (chart S D).patch 10=(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card :=by
  change Classification.OneDeepPatch.internal (chart S D).patch (Fin.last 10) = _
  exact Classification.OneDeepPatch.original_degree S D

end
end DiskCovering.N28.Lower.B17.K10.TenChart
