module

public import DiskCovering.N30.Lower.B15.PositiveCells.OwnerCluster
public import DiskCovering.N30.Lower.Classification.BoundaryFacePrices
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root))
variable (hall : originalBlock M.root=interiorSites M.diagram.center)
variable (i : Fin P.size)

abbrev index := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex M.diagram.boundary P

include hall in
theorem deep : deepSites M.diagram.center⊆originalBlock M.root := by
  rw [hall]
  exact Finset.sdiff_subset

theorem three : 3≤(originalBlock M.root).card:=(by decide : 3≤11).trans M.block_size

abbrev star := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.inner M.diagram.normalizedCover M.root M.deep (deep M hall)
  (three M) P i

theorem length_three : 3≤(star M P hall i).length := by
  let T:=star M P hall i
  have h:=T.length_ge_two
  by_contra! hn
  have len : T.length=2:=by change T.length<3 at hn;omega
  let j : Fin (T.length-1):=⟨0,by omega⟩
  have f:=T.face_vertices j
  have out:=T.face_allowed j
  apply out
  rw [f]
  have first:=T.first_eq
  have last:=T.last_eq
  have e : (⟨j.val+1,by dsimp [j];omega⟩ : Fin T.length)=⟨T.length-1,by omega⟩:=by apply Fin.ext;dsimp [j];omega
  have e0 : (⟨j.val,by omega⟩ : Fin T.length)=⟨0,by omega⟩:=rfl
  rw [e,e0,first,last]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨(Finset.mem_inter.mp (P.vertex_mem _)).1,(Finset.mem_inter.mp (P.vertex_mem _)).1,
    (Finset.mem_inter.mp (P.vertex_mem _)).1⟩

def atOwner (k : Fin ((star M P hall i).length-2)) :=
  (star M P hall i).vertex ⟨k.val+1,by omega⟩

private theorem exterior_adjacency (k : Fin ((star M P hall i).length-2)) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Adjacent M.diagram.center (originalBlock M.root) (P.vertex i) (atOwner M P hall i k) := by
  let T:=star M P hall i
  let j : Fin (T.length-1):=⟨k.val+1,by have := k.isLt;change k.val<T.length-2 at this;omega⟩
  exact ⟨(T.vertex_ne _).symm,T.face j,T.face_allowed j,
    by rw [T.face_vertices];simp,by rw [T.face_vertices];simp [atOwner,j,T]⟩

theorem owner_mem (k : Fin ((star M P hall i).length-2)) :
    atOwner M P hall i k∈unitBoundaryCells M.diagram.center := by
  let T:=star M P hall i
  let s:=atOwner M P hall i k
  by_contra hn
  have hin : s∈originalBlock M.root:=hall.symm ▸ mem_interiorSites.mpr hn
  rcases inner_exterior_neighbor M.diagram.normalizedCover M.root M.deep (deep M hall) (three M) P i
      hin (exterior_adjacency M P hall i k) with a|b
  · have h:=T.vertex.injective (a.trans T.first_eq.symm)
    have z:=congrArg Fin.val h
    change k.val+1=0 at z
    omega
  · have h:=T.vertex.injective (b.trans T.last_eq.symm)
    have z:=congrArg Fin.val h
    change k.val+1=T.length-1 at z
    have :=k.isLt
    change k.val<T.length-2 at this
    omega

def serial (k : Fin ((star M P hall i).length-2)) : Fin M.diagram.B :=
  ((M.diagram.boundary.owner_range _).mp (owner_mem M P hall i k)).choose

theorem serial_eq (k : Fin ((star M P hall i).length-2)) :
    M.diagram.boundary.owner (serial M P hall i k)=atOwner M P hall i k :=
  ((M.diagram.boundary.owner_range _).mp (owner_mem M P hall i k)).choose_spec

theorem length_five (hB : M.diagram.B=15) : (star M P hall i).length≤5 := by
  let T:=star M P hall i
  let A:=DiskCovering.N30.Lower.B15.PositiveCells.OwnerCluster.adjacentOwners M.diagram (P.vertex i)
  let f (k : Fin (T.length-2)) : A := ⟨serial M P hall i k,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [serial_eq];exact adjacent_original M.diagram.normalizedCover (exterior_adjacency M P hall i k)⟩⟩
  have inj : Function.Injective f:=by
    intro a b h
    have eq:=congrArg M.diagram.boundary.owner (congrArg Subtype.val h)
    change M.diagram.boundary.owner (serial M P hall i a)=M.diagram.boundary.owner (serial M P hall i b) at eq
    rw [serial_eq,serial_eq] at eq
    have raw:=congrArg Fin.val (T.vertex.injective eq)
    apply Fin.ext;change a.val+1=b.val+1 at raw;omega
  have lo:=Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_coe] at lo
  have hi:=DiskCovering.N30.Lower.B15.PositiveCells.OwnerCluster.neighbor_count M.diagram hB (M.diagram.rho_lt.trans radius_lt_upperRadius) (P.vertex i)
  change A.card≤3 at hi
  change T.length≤5
  omega

/-- The number of SOO faces between the two actual SSO faces of this shell. -/
def width := (star M P hall i).length-3

theorem width_le (hB : M.diagram.B=15) : width M P hall i≤2 := by
  unfold width;have h:=length_five M P hall i hB;omega

theorem first_serial :
    serial M P hall i ⟨0,by have :=length_three M P hall i;omega⟩=index M P (previous P i) := by
  let T:=star M P hall i
  have lo : 3≤T.length:=length_three M P hall i
  let j:Fin (T.length-1):=⟨0,by omega⟩
  have edge:=T.face_direction j
  change (P.vertex i,T.vertex ⟨0,_⟩)∈_ at edge
  rw [T.first_eq] at edge
  have outer:=P.outside_edge (previous P i)
  rw [next_previous] at outer
  have eq:=directed_edge_unique M.diagram.normalizedCover (T.face j) _ _ edge outer
  let k : Fin (T.length-2):=⟨0,by omega⟩
  have inside : atOwner M P hall i k∈(T.face j).val:=by rw [T.face_vertices];simp [atOwner,k,j,T]
  rw [eq,P.outside_vertices,next_previous] at inside
  have n (v : Fin P.size) : atOwner M P hall i k≠P.vertex v:=fun h=>
    (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem v)).1)) (h ▸ owner_mem M P hall i k)
  have hit : atOwner M P hall i k=P.support (previous P i):=by simpa [n] using inside
  exact M.diagram.boundary.owner_injective ((serial_eq M P hall i k).trans
    (hit.trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _).symm))

theorem last_serial :
    serial M P hall i ⟨width M P hall i,by have :=length_three M P hall i;unfold width;omega⟩=index M P i := by
  let T:=star M P hall i
  have lo : 3≤T.length:=length_three M P hall i
  let j:Fin (T.length-1):=⟨T.length-2,by omega⟩
  let k:Fin (T.length-2):=⟨width M P hall i,by change T.length-3<T.length-2;omega⟩
  let v:=T.vertex ⟨j.val,by omega⟩
  have last : T.vertex ⟨j.val+1,by omega⟩=P.vertex (finRotate P.size i):=by
    have hidx : (⟨j.val+1,by omega⟩ : Fin T.length)=⟨T.length-1,by omega⟩:=by apply Fin.ext;dsimp only [j];omega
    rw [hidx];exact T.last_eq
  have atV : atOwner M P hall i k=v:=by
    apply congrArg T.vertex;apply Fin.ext;change T.length-3+1=T.length-2;omega
  have mem : P.vertex (finRotate P.size i)∈(positiveTriangle (T.face j)).vertices:=by
    rw [positiveTriangle_vertices,T.face_vertices]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr last.symm))
  have ne0 := (P.consecutive_ne M.diagram.normalizedCover i).symm
  have ne1 : P.vertex (finRotate P.size i)≠v :=by
    rw [←last];intro h;have eq:=congrArg Fin.val (T.vertex.injective h);change j.val+1=j.val at eq;omega
  have edge:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover _)
    (T.face_direction j) mem ne0 ne1).2
  have eq:=directed_edge_unique M.diagram.normalizedCover _ _ _ edge (P.outside_edge i)
  have inside : v∈(T.face j).val:=by rw [T.face_vertices];simp [v]
  rw [eq,P.outside_vertices,←atV] at inside
  have n (z : Fin P.size) : atOwner M P hall i k≠P.vertex z:=fun h=>
    (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem z)).1)) (h ▸ owner_mem M P hall i k)
  have hit : atOwner M P hall i k=P.support i:=by simpa [n] using inside
  exact M.diagram.boundary.owner_injective ((serial_eq M P hall i k).trans
    (hit.trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _).symm))

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
