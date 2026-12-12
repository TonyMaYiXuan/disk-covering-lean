module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineChart
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
public import DiskCovering.N30.Lower.Classification.ShortCapsDegree

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m}

structure Leaf (M : StrictModel ρ) (p x : Fin M.diagram.m) : Prop where
  one : annex M={x}
  parent : p∈originalBlock M.root
  leaf : PhysicalLeaf M.diagram p x
  budget : M.diagram.m≤30
  boundary : M.diagram.B=17

variable (A : Leaf M p x)

include A in
theorem deep : deepSites M.diagram.center⊆originalBlock M.root := by
  have size:=M.block_size
  have count:=A.budget
  have owners:=A.boundary
  exact Classification.PhysicalRim.deep_in_block D M.root (by omega)

include A in
theorem outside : x∉originalBlock M.root := by
  have h : x∈annex M:=A.one.symm ▸ Finset.mem_singleton_self _
  exact (Finset.mem_sdiff.mp h).2

include A in
theorem parent_shell : p∈shellSites M.diagram.center := by
  obtain ⟨W⟩:=leaf_wedge D A.leaf.parent_mem A.leaf.leaf_mem A.leaf.spoke A.leaf.only_neighbor
  exact Finset.mem_filter.mpr ⟨A.leaf.parent_mem,_,M.diagram.boundary.owner_boundary W.a,W.left.symm⟩

include A in
theorem parent_index : ∃!j : Fin P.size,P.vertex j=p := by
  have h : p∈Finset.univ.image P.vertex:=P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨A.parent,parent_shell M A⟩
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp h
  exact ⟨j,hj,fun i hi=>P.vertex.injective (hi.trans hj.symm)⟩

theorem three : 3≤(originalBlock M.root).card:=(by decide : 3≤11).trans M.block_size

abbrev star (i : Fin P.size) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.inner M.diagram.normalizedCover M.root M.deep (deep M A)
  (three M) P i

theorem interior_label (i : Fin P.size) (j : Fin (star M P A i).length)
    (lo : 0<j.val) (hi : j.val+1<(star M P A i).length) :
    (star M P A i).vertex j∈unitBoundaryCells M.diagram.center ∨
      ((star M P A i).vertex j=x ∧ P.vertex i=p) := by
  let T:=star M P A i
  have hT : T.length=(star M P A i).length:=rfl
  let s:=T.vertex j
  let k : Fin (T.length-1):=⟨j.val,by omega⟩
  have leg : Adjacent M.diagram.center (originalBlock M.root) (P.vertex i) s :=
    ⟨(T.vertex_ne j).symm,T.face k,T.face_allowed k,
      by rw [T.face_vertices];simp,by rw [T.face_vertices];simp [s,k]⟩
  by_cases owner : s∈unitBoundaryCells M.diagram.center
  · exact Or.inl owner
  have orig:=adjacent_original M.diagram.normalizedCover leg
  have off : s∉originalBlock M.root := by
    intro inner
    rcases inner_exterior_neighbor M.diagram.normalizedCover M.root M.deep (deep M A) (three M) P i inner leg with q|q
    · have eq:=congrArg Fin.val (T.vertex.injective (q.trans T.first_eq.symm))
      change j.val=0 at eq
      omega
    · have eq:=congrArg Fin.val (T.vertex.injective (q.trans T.last_eq.symm))
      change j.val=T.length-1 at eq
      omega
  have h : s∈annex M:=Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr owner,off⟩
  have same : s=x:=Finset.mem_singleton.mp (A.one ▸ h)
  exact Or.inr ⟨same,A.leaf.only_neighbor _ (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1)
    (same ▸ Classification.TwoDeepEdge.symmetry orig)⟩

/-- Reading the actual exterior path of the parent encounters the pendant exactly once. Both ends
of that path are original block vertices. Every other intermediate label is an owner. -/
theorem parent_split (i : Fin P.size) (ip : P.vertex i=p) :
    ∃!j : Fin (star M P A i).length,(star M P A i).vertex j=x := by
  let T:=star M P A i
  obtain ⟨W⟩:=leaf_wedge D A.leaf.parent_mem A.leaf.leaf_mem A.leaf.spoke A.leaf.only_neighbor
  have xf : x∈W.f.val:=by rw [W.f_labels];simp
  have pf : P.vertex i∈W.f.val:=by rw [ip,W.f_labels];simp
  obtain ⟨a,eq⟩:=T.face_complete W.f (fun sub=>outside M A (sub xf)) pf
  rw [←eq,T.face_vertices] at xf
  simp only [Finset.mem_insert,Finset.mem_singleton] at xf
  rcases xf with h|h|h
  · exact False.elim (A.leaf.spoke.1 (ip.symm.trans h.symm))
  · exact ⟨_,h.symm,fun _ e=>T.vertex.injective (e.trans h)⟩
  · exact ⟨_,h.symm,fun _ e=>T.vertex.injective (e.trans h)⟩

theorem pendant_bounds (i : Fin P.size) (j : Fin (star M P A i).length)
    (eq : (star M P A i).vertex j=x) :
    0<j.val ∧ j.val+1<(star M P A i).length := by
  let T:=star M P A i
  have hT : T.length=(star M P A i).length:=rfl
  have off:=outside M A
  have inlet (u : Fin P.size) : P.vertex u≠x:=fun e=>off (e ▸ (Finset.mem_inter.mp (P.vertex_mem u)).1)
  have size:=T.length_ge_two
  constructor
  · by_contra! h
    have j0 : j=⟨0,by omega⟩:=Fin.ext (by change j.val=0;omega)
    exact inlet _ (T.first_eq.symm.trans (j0 ▸ eq))
  · by_contra! h
    have jl : j=⟨T.length-1,by omega⟩:=Fin.ext (by have y:=j.isLt;change j.val=T.length-1;omega)
    exact inlet _ (T.last_eq.symm.trans (jl ▸ eq))

/-- The path labels preceding and following the unique pendant in the parent star, as well as
all intermediate labels at every other shell, are genuine original owners. -/
theorem other_owner (i : Fin P.size) (j : Fin (star M P A i).length) (lo : 0<j.val)
    (hi : j.val+1<(star M P A i).length) (ordinary : (star M P A i).vertex j≠x ∨ P.vertex i≠p) :
    ∃ o : Fin M.diagram.B,M.diagram.boundary.owner o=(star M P A i).vertex j := by
  apply (M.diagram.boundary.owner_range _).mp
  apply (interior_label M P A i j lo hi).resolve_right
  rintro ⟨a,b⟩
  exact ordinary.elim (fun neq=>neq a) (fun neq=>neq b)

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
