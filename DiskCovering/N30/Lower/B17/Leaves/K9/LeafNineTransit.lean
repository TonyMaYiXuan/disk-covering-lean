module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles
public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterWalk
meta import DiskCovering.N30.Lower.Classification.EighteenFan.OuterWalk

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Classification.BoundaryFacePrices Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (i : Fin P.size)
local notation "T" => DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i

theorem three : 3≤((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length) := by
  have base:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length_ge_two)
  by_contra! h
  have len:((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)=2:=by omega
  let j : Fin (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-1):=⟨0,by omega⟩
  apply ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_allowed) j
  rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices)]
  have e : (⟨j.val+1,by dsimp [j];omega⟩ : Fin ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length))=⟨((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-1,by omega⟩:=Fin.ext (by dsimp [j];omega)
  rw [e]
  change ({P.vertex i,((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨0,by omega⟩,((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-1,by omega⟩} : Finset (Fin M.diagram.m))⊆_
  rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).first_eq),((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).last_eq)]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨(Finset.mem_inter.mp (P.vertex_mem _)).1,(Finset.mem_inter.mp (P.vertex_mem _)).1,
    (Finset.mem_inter.mp (P.vertex_mem _)).1⟩

/-- The first interior star port is the original support on the preceding shell edge,
including when the center of the star is the parent itself. -/
theorem inlet : ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨1,by have :=three M P A i;omega⟩=P.support (previous P i) := by
  have size:=three M P A i
  let j : Fin (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-1):=⟨0,by omega⟩
  have edge:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_direction) j
  change (P.vertex i,((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨0,_⟩)∈_ at edge
  rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).first_eq)] at edge
  have outer:=P.outside_edge (previous P i)
  rw [next_previous] at outer
  have eq:=directed_edge_unique M.diagram.normalizedCover (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) j) _ _ edge outer
  let s:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨1,by omega⟩
  have hit : s∈(((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) j).val:=by rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices)];simp [s,j]
  rw [eq,P.outside_vertices,next_previous] at hit
  have n1 : s≠P.vertex i:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex_ne) _
  have n2 : s≠P.vertex (previous P i):=by
    rw [←((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).first_eq)];intro e;have h:=congrArg Fin.val (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex.injective) e);change 1=0 at h;omega
  simpa [n1,n2] using hit

theorem outlet : ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-2,by have :=three M P A i;omega⟩=P.support i := by
  have size:=three M P A i
  let j : Fin (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-1):=⟨((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-2,by omega⟩
  let s:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val,by omega⟩
  have last : ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val+1,by omega⟩=P.vertex (finRotate P.size i):=by
    convert ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).last_eq) using 2
    apply Fin.ext; dsimp [j]; omega
  have hit : P.vertex (finRotate P.size i)∈(positiveTriangle (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) j)).vertices:=by
    have hmem : ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val+1,by omega⟩∈
        ({P.vertex i,((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val,by omega⟩,
          ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val+1,by omega⟩} : Finset (Fin M.diagram.m)) := by simp
    rw [positiveTriangle_vertices,((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices)]
    simp [last]
  have ne : P.vertex (finRotate P.size i)≠s:=by
    rw [←last];intro h;have eq:=congrArg Fin.val (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex.injective) h);change j.val+1=j.val at eq;omega
  have edge:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover _)
    (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_direction) j) hit (P.consecutive_ne M.diagram.normalizedCover i).symm ne).2
  have eq:=directed_edge_unique M.diagram.normalizedCover _ _ _ edge (P.outside_edge i)
  have mem : s∈(((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) j).val:=by rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices)];simp [s]
  rw [eq,P.outside_vertices] at mem
  rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with h|h|h
  · exact False.elim (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex_ne _) h)
  · exact False.elim (ne h.symm)
  · exact h

/-- Extract an oriented original SOO and its real one-step boundary edge or two-step ear
whenever two neighbouring labels on the exterior path are owners. -/
theorem atom (j : Fin (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-1)) {u v : Fin M.diagram.B}
    (left : M.diagram.boundary.owner u=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val,by omega⟩)
    (right : M.diagram.boundary.owner v=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val+1,by omega⟩) :
    (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) j).val={P.vertex i,M.diagram.boundary.owner u,M.diagram.boundary.owner v} ∧
      Classification.EighteenFan.OuterPairs.Step D (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) j) u v := by
  let f:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) j
  have xy : M.diagram.boundary.owner u≠M.diagram.boundary.owner v:=by
    rw [left,right];intro eq;have h:=congrArg Fin.val (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex.injective) eq);change j.val=j.val+1 at h;omega
  have labels : f.val={P.vertex i,M.diagram.boundary.owner u,M.diagram.boundary.owner v}:=by
    rw [left,right];exact ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices) _
  have inside:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  have uf : M.diagram.boundary.owner u∈f.val:=by rw [labels];simp
  have vf : M.diagram.boundary.owner v∈f.val:=by rw [labels];simp
  have lay : f∈layer D (Q D) 1:=by
    apply (Finset.mem_union.mp (Classification.EighteenFan.OuterPairs.family_of_owners D (fun e=>xy (congrArg M.diagram.boundary.owner e)) uf vf)).resolve_left
    exact fun h=>mem_interiorSites.mp inside ((pure_iff D f).mpr h (by rw [labels];simp))
  have dir:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover f)
    (show (P.vertex i,M.diagram.boundary.owner u)∈_ by rw [left];exact ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_direction) _)
    (positiveTriangle_vertices f ▸ vf) (by rw [right];exact ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex_ne) _) xy.symm).1
  exact ⟨labels,Classification.EighteenFan.OuterPairs.directed_step D
    (mixed_span_seventeen D A.boundary A.budget (M.diagram.rho_lt.trans radius_lt_upperRadius)) lay dir⟩

theorem owner_leg (j : Fin ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)) : VoronoiAdjacent M.diagram.center (P.vertex i) (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) j) := by
  have lo:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length_ge_two)
  by_cases first : j.val=0
  · let f:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) ⟨0,by omega⟩
    have j0 : j=⟨0,by omega⟩:=Fin.ext first
    exact original_pair D (f:=f) (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex_ne) _).symm (by rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices)];simp)
      (by rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices),j0];simp)
  · let k : Fin (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-1):=⟨j.val-1,by have :=j.isLt;omega⟩
    have last : (⟨k.val+1,by omega⟩ : Fin ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length))=j:=Fin.ext (by dsimp [k];omega)
    apply original_pair D (f:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) k) (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex_ne) _).symm
    · rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices)];simp
    · rw [((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face_vertices),last];simp

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit
