module

public import DiskCovering.N30.Lower.B16.Leaf.Collar

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf.Walk
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {p x : Fin M.diagram.m} (A : Origin M p x)
variable (P : Data M.diagram.center (originalBlock M.root)) (i : Fin P.size) (away : P.vertex i≠p)

abbrev index := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex M.diagram.boundary P

theorem three : 3≤(originalBlock M.root).card:=(by decide : 3≤11).trans M.block_size

abbrev star := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.inner M.diagram.normalizedCover M.root M.deep A.deep
  (three M) P i

theorem length_three : 3≤(star M A P i).length := by
  let T:=star M A P i
  have h:=T.length_ge_two
  by_contra! hn
  have len : T.length=2:=by dsimp only [T] at h ⊢; omega
  let j : Fin (T.length-1):=⟨0,by omega⟩
  have f:=T.face_vertices j
  have out:=T.face_allowed j
  apply out
  rw [f]
  have first:=T.first_eq
  have last:=T.last_eq
  have e : (⟨j.val+1,by dsimp [j];omega⟩ : Fin T.length)=⟨T.length-1,by omega⟩:=by apply Fin.ext;dsimp [j];omega
  rw [e]
  dsimp only [j]
  rw [first,last]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨(Finset.mem_inter.mp (P.vertex_mem _)).1,(Finset.mem_inter.mp (P.vertex_mem _)).1,
    (Finset.mem_inter.mp (P.vertex_mem _)).1⟩

def atOwner (k : Fin ((star M A P i).length-2)) :=
  (star M A P i).vertex ⟨k.val+1,by omega⟩

private theorem exterior_adjacency (k : Fin ((star M A P i).length-2)) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Adjacent M.diagram.center (originalBlock M.root) (P.vertex i) (atOwner M A P i k) := by
  let T:=star M A P i
  let j : Fin (T.length-1):=⟨k.val+1,by have := k.isLt; dsimp only [T]; omega⟩
  exact ⟨(T.vertex_ne _).symm,T.face j,T.face_allowed j,
    by rw [T.face_vertices];simp,by rw [T.face_vertices];simp [atOwner,j,T]⟩

include away in
theorem owner_mem (k : Fin ((star M A P i).length-2)) :
    atOwner M A P i k∈unitBoundaryCells M.diagram.center := by
  let T:=star M A P i
  let s:=atOwner M A P i k
  by_contra hn
  have actual := adjacent_original M.diagram.normalizedCover (exterior_adjacency M A P i k)
  have different : s≠x:=by
    intro e
    exact away (A.leaf.only_neighbor _ (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1)
      (e ▸ Classification.TwoDeepEdge.symmetry actual))
  have hin : s∈originalBlock M.root:=by
    by_contra out
    exact different (A.outside_eq (mem_interiorSites.mpr hn) out)
  rcases inner_exterior_neighbor M.diagram.normalizedCover M.root M.deep A.deep (three M) P i
      hin (exterior_adjacency M A P i k) with a|b
  · have h:=T.vertex.injective (a.trans T.first_eq.symm)
    have z:=congrArg Fin.val h
    change k.val+1=0 at z
    omega
  · have h:=T.vertex.injective (b.trans T.last_eq.symm)
    have z:=congrArg Fin.val h
    change k.val+1=T.length-1 at z
    have :=k.isLt
    dsimp only [T] at z
    omega

def serial (k : Fin ((star M A P i).length-2)) : Fin M.diagram.B :=
  ((M.diagram.boundary.owner_range _).mp (owner_mem M A P i away k)).choose

theorem serial_eq (k : Fin ((star M A P i).length-2)) :
    M.diagram.boundary.owner (serial M A P i away k)=atOwner M A P i k :=
  ((M.diagram.boundary.owner_range _).mp (owner_mem M A P i away k)).choose_spec

/-- The number of SOO faces between the two actual SSO faces of this shell. -/
def width := (star M A P i).length-3

theorem first_serial :
    serial M A P i away ⟨0,by have :=length_three M A P i;omega⟩=index M P (previous P i) := by
  let T:=star M A P i
  have lo : 3≤T.length:=length_three M A P i
  let j:Fin (T.length-1):=⟨0,by omega⟩
  have edge:=T.face_direction j
  change (P.vertex i,T.vertex ⟨0,_⟩)∈_ at edge
  rw [T.first_eq] at edge
  have outer:=P.outside_edge (previous P i)
  rw [next_previous] at outer
  have eq:=directed_edge_unique M.diagram.normalizedCover (T.face j) _ _ edge outer
  let k : Fin (T.length-2):=⟨0,by omega⟩
  have inside : atOwner M A P i k∈(T.face j).val:=by rw [T.face_vertices];simp [atOwner,k,j,T]
  rw [eq,P.outside_vertices,next_previous] at inside
  have n (v : Fin P.size) : atOwner M A P i k≠P.vertex v:=fun h=>
    (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem v)).1)) (h ▸ owner_mem M A P i away k)
  have hit : atOwner M A P i k=P.support (previous P i):=by simpa [n] using inside
  exact M.diagram.boundary.owner_injective ((serial_eq M A P i away k).trans
    (hit.trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _).symm))

theorem last_serial :
    serial M A P i away ⟨width M A P i,by have :=length_three M A P i;unfold width;omega⟩=index M P i := by
  let T:=star M A P i
  have lo : 3≤T.length:=length_three M A P i
  let j:Fin (T.length-1):=⟨T.length-2,by omega⟩
  let k:Fin (T.length-2):=⟨width M A P i,by unfold width; dsimp only [T] at lo ⊢; omega⟩
  let v:=T.vertex ⟨j.val,by omega⟩
  have last : T.vertex ⟨j.val+1,by omega⟩=P.vertex (finRotate P.size i):=by
    have hidx : (⟨j.val+1,by omega⟩ : Fin T.length)=⟨T.length-1,by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hidx,T.last_eq]
  have atV : atOwner M A P i k=v:=by
    dsimp only [atOwner,k,width,v,j,T]
    dsimp only [T] at lo
    apply congrArg _;apply Fin.ext;dsimp only;omega
  have mem : P.vertex (finRotate P.size i)∈(positiveTriangle (T.face j)).vertices:=by
    rw [positiveTriangle_vertices,T.face_vertices]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr last.symm))))
  have ne0 := (P.consecutive_ne M.diagram.normalizedCover i).symm
  have ne1 : P.vertex (finRotate P.size i)≠v :=by
    intro h
    have h' : T.vertex ⟨j.val+1,by omega⟩=T.vertex ⟨j.val,by omega⟩:=last.trans h
    have eq:=congrArg Fin.val (T.vertex.injective h')
    change j.val+1=j.val at eq;omega
  have edge:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover _)
    (T.face_direction j) mem ne0 ne1).2
  have eq:=directed_edge_unique M.diagram.normalizedCover _ _ _ edge (P.outside_edge i)
  have inside : v∈(T.face j).val:=by rw [T.face_vertices];simp [v]
  rw [eq,P.outside_vertices,←atV] at inside
  have n (z : Fin P.size) : atOwner M A P i k≠P.vertex z:=fun h=>
    (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem z)).1)) (h ▸ owner_mem M A P i away k)
  have hit : atOwner M A P i k=P.support i:=by simpa [n] using inside
  exact M.diagram.boundary.owner_injective ((serial_eq M A P i away k).trans
    (hit.trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _).symm))

private theorem point_step (j : ℕ) (hj : j<width M A P i) :
    let T:=star M A P i
    let u:=serial M A P i away ⟨j,by unfold width at hj; omega⟩
    let v:=serial M A P i away ⟨j+1,by unfold width at hj; omega⟩
    v=M.diagram.boundary.next u ∧ Classification.BoundaryFacePrices.face M.diagram u=T.face ⟨j+1,by unfold width at hj; dsimp only [T]; omega⟩ := by
  let T:=star M A P i
  have h : j<T.length-3:=hj
  let u:=serial M A P i away ⟨j,by dsimp only [T] at h; omega⟩
  let v:=serial M A P i away ⟨j+1,by dsimp only [T] at h; omega⟩
  let x:=M.diagram.boundary.owner u
  let y:=M.diagram.boundary.owner v
  let f:=T.face ⟨j+1,by omega⟩
  have xy : x≠y:=by
    intro eq
    change M.diagram.boundary.owner (serial M A P i away _)=M.diagram.boundary.owner (serial M A P i away _) at eq
    rw [serial_eq,serial_eq] at eq
    have hval:=congrArg Fin.val (T.vertex.injective eq)
    change j+1=j+1+1 at hval;omega
  have vx : x=T.vertex ⟨j+1,by omega⟩:=serial_eq M A P i away _
  have vy : y=T.vertex ⟨j+1+1,by omega⟩:=serial_eq M A P i away _
  have xf : x∈f.val:=by rw [vx,T.face_vertices];simp
  have yf : y∈f.val:=by rw [vy,T.face_vertices];simp
  have dir : (x,y)∈directedEdges (positiveTriangle f):=by
    apply (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover f)
      (show (P.vertex i,x)∈_ by rw [vx];exact T.face_direction _)
      (positiveTriangle_vertices f ▸ yf)
      (by rw [vy];exact T.vertex_ne _) xy.symm).1
  have adj:=Classification.ShortCaps.original_pair M.diagram xy xf yf
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  rcases A.consecutive adj with a|b
  · have step : M.diagram.boundary.next u=v:=(path_step M.diagram u 0).symm.trans a
    refine ⟨step.symm,?_⟩
    apply directed_edge_unique M.diagram.normalizedCover _ _ _ (Classification.BoundaryFacePrices.directed M.diagram u)
    rwa [step]
  · have step : M.diagram.boundary.next v=u:=(path_step M.diagram v 0).symm.trans b
    have neg:=boundary_face_directed M.diagram.boundary M.diagram.normalizedCover M.diagram.rho_half v f yf
      (show M.diagram.boundary.owner (M.diagram.boundary.next v)∈f.val by rw [step];exact xf)
    rw [step] at neg
    exact False.elim (positive_no_reverse M.diagram.normalizedCover f dir neg)

theorem order (j : ℕ) (hj : j≤width M A P i) :
    serial M A P i away ⟨j,by have lo:=length_three M A P i; unfold width at hj;omega⟩ =
      path M.diagram (index M P (previous P i)) j := by
  induction j with
  | zero => exact first_serial M A P i away
  | succ j ih =>
    have step:= (point_step M A P i away j (by omega)).1
    rw [path_step,←ih (by omega)]
    exact step

include away in
/-- The physical run advances the true boundary order through the original owner intervals.
Its SOO faces all lie in the same original diagram. -/
theorem run :
    path M.diagram (index M P (previous P i)) (width M A P i)=index M P i ∧
    ∀ j<width M A P i,P.vertex i∈(Classification.BoundaryFacePrices.face M.diagram (path M.diagram (index M P (previous P i)) j)).val := by
  refine ⟨(order M A P i away _ le_rfl).symm.trans (last_serial M A P i away),?_⟩
  intro j hj
  have ps := (point_step M A P i away j hj).2
  rw [←order M A P i away j hj.le,ps,(star M A P i).face_vertices]
  simp

include away in
theorem width_cap : width M A P i≤3 := by
  by_contra! large
  let D:=M.diagram
  let T:=star M A P i
  let u:=index M P (previous P i)
  have next (j : ℕ) (hj : j≤width M A P i) :
      VoronoiAdjacent D.center (P.vertex i) (D.boundary.owner (path D u j)):=by
    rw [←order M A P i away j hj,serial_eq]
    exact adjacent_original D.normalizedCover (exterior_adjacency M A P i _)
  have h:=common_three D A.sixteen A.budget (D.rho_lt.trans radius_lt_upperRadius)
    (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1)
    (next 0 (by omega)) (next 4 (by omega))
  let := u.neZero
  have hb:=A.sixteen
  have iv : u.val<M.diagram.B:=u.isLt
  rw [hb] at iv
  change delta D u (path D u 4)≤3 ∨ 13≤delta D u (path D u 4) at h
  simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,D,hb] at h
  omega

end
end DiskCovering.N30.Lower.B16.Leaf.Walk
