module

public import DiskCovering.N28.Lower.Classification.OneDeepPatch
public import DiskCovering.N28.Lower.B16.LowDegree.InsideDegree

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open DiskCovering.N28.Lower.Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

open scoped BigOperators

def adjacent {size : Nat} (X : Finset (Finset (Fin size))) (i j : Fin size) := i≠j ∧ ∃ t∈X,i∈t ∧ j∈t
instance {size : Nat} (X : Finset (Finset (Fin size))) (i j : Fin size) :
    Decidable (adjacent X i j) :=
  @instDecidableAnd _ _ inferInstance Finset.decidableExistsAndFinset

def internal {size : Nat} (X : Finset (Finset (Fin size))) (i : Fin size) := (Finset.univ.filter (adjacent X i)).card
noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
namespace Chart
variable {size : Nat} (T : Chart A size)

theorem land (i : Fin size) : T.node i∈originalBlock A.root :=
  T.image ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem adjacent_iff (i j : Fin size) : adjacent T.patch i j ↔ VoronoiAdjacent d (T.node i) (T.node j) := by
  constructor
  · rintro ⟨ne,f,hf,hi,hj⟩
    let F : VoronoiFace d:=⟨T.push f,(Finset.mem_filter.mp (Finset.mem_filter.mp hf).2).1⟩
    exact B16.LowDegree.InsideDegree.in_face A F (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩) (T.node.injective.ne ne)
  · intro e
    obtain ⟨f,hi,hj,sub⟩:=Geometry.CentralPatch.CentralPatchLink.original_edge_has_face A.diagram.normalized A.root A.rootDeep A.deep
      (by have:=A.ten; omega) (T.land i) (T.land j) e
    have base : f.val∈faceSets d (originalBlock A.root):=Finset.mem_filter.mpr ⟨f.property,sub⟩
    obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp (T.push_patch.symm ▸ base)
    have get (a : Fin size) (h : T.node a∈f.val) : a∈t := by
      obtain ⟨v,hv,va⟩:=Finset.mem_map.mp (eq.symm ▸ h)
      exact T.node.injective va ▸ hv
    exact ⟨fun he=>e.1 (congrArg T.node he),t,ht,get _ hi,get _ hj⟩

theorem degree_inside (i : Fin size) : internal T.patch i=B16.LowDegree.InsideDegree.inside A (T.node i) := by
  let a:=Finset.univ.filter (adjacent T.patch i)
  have eq : a.map T.node=neighbors d (T.node i)∩originalBlock A.root := by
    ext j
    constructor
    · rintro hm
      obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hm
      exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr ((T.adjacent_iff i u).mp (Finset.mem_filter.mp hu).2),T.land _⟩
    · intro h
      obtain ⟨e,mem⟩:=Finset.mem_inter.mp h
      obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp (T.image.symm ▸ mem)
      exact Finset.mem_map.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(T.adjacent_iff _ _).mpr (mem_neighbors.mp e)⟩,rfl⟩
  rw [B16.LowDegree.InsideDegree.inside,←eq,Finset.card_map]
  rfl

theorem clique (hp : PrivateWitnesses d σ) (i j l : Fin size)
    (ab : adjacent T.patch i j) (bc : adjacent T.patch j l) (ca : adjacent T.patch l i) :
    ({i,j,l}:Finset (Fin size))∈T.patch := by
  obtain ⟨f,hf⟩:=Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
    ((T.adjacent_iff _ _).mp ab) ((T.adjacent_iff _ _).mp bc) ((T.adjacent_iff _ _).mp ca)
  have push : T.push {i,j,l}=f.val:=by simp [push,hf]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [ab.1,bc.1,ca.1.symm]⟩,?_⟩
  rw [push]
  refine Finset.mem_filter.mpr ⟨f.property, ?_⟩
  rw [hf]
  exact Finset.insert_subset_iff.mpr
    ⟨T.land i, Finset.insert_subset_iff.mpr ⟨T.land j, Finset.singleton_subset_iff.mpr (T.land l)⟩⟩
end Chart

theorem original_degree {k : Nat} [NeZero k] {rev : Bool} (S : DiskCovering.N28.Lower.Classification.AnnularReading.Reading k A.rim.size rev)
    (D : deepSites d={A.root.val}) :
    internal (chart S D).patch (Fin.last k)=(neighbors d A.root.val).card := by
  rw [(chart S D).degree_inside]
  have last : (chart S D).node (Fin.last k)=A.root.val := by
    change (if h : k < k then label A S ⟨k,h⟩ else A.root.val) = A.root.val
    exact dite_eq_right (lt_irrefl _)
  rw [last]
  exact B16.LowDegree.InsideDegree.deep_count A _ (Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩)

end
end DiskCovering.N28.Lower.Classification.OneDeepPatch
