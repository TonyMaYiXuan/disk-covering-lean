module

public import DiskCovering.N30.Lower.B16.Leaf.Frame
public import DiskCovering.N30.Lower.B15.PositiveCells.BandCells
public import DiskCovering.N30.Lower.Classification.ShortCapsBlockTree

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def Cell (a b c : Fin D.m) :=
  ∃ f : D.Face,(a,b)∈directedEdges (positiveTriangle f) ∧ f.val={a,b,c}

def off {k : ℕ} (t : Fin k→ℕ) (i : Fin k) := B15.Annulus.countBefore (List.ofFn t) i.val

structure Collar (p x : Fin D.m) (k : ℕ) (t : Fin k→ℕ) where
  frame : Frame D p x
  shell : Fin k ↪ Fin D.m
  inside : ∀ j,shell j∈D.interiorSites
  separate : ∀ j,shell j≠p ∧ shell j≠x
  first : ∀ j,j.val=0 → shell j=frame.wing 1
  last : ∀ j,j.val+1=k → shell j=frame.wing 0
  cap : ∀ j,t j≤3
  total : (∑ j,t j)=14
  soo : ∀ j a,a<t j →
    Cell D (ownerAt D frame.start (2+off t j+a)) (ownerAt D frame.start (2+off t j+a+1)) (shell j)
  sso : ∀ j l,l.val=j.val+1 →
    Cell D (shell j) (ownerAt D frame.start (2+off t j+t j)) (shell l)

variable {ρ : ℝ} (M : StrictModel ρ) (p x : Fin M.diagram.m)

structure Origin where
  leaf : PhysicalLeaf M.diagram p x
  parent : p∈originalBlock M.root
  outside : annex M={x}
  frame : Frame M.diagram p x
  sixteen : M.diagram.B=16
  budget : M.diagram.m≤30

namespace Origin
variable {M p x} (A : Origin M p x)
include A

theorem outside_site : x∉originalBlock M.root := by
  have m : x∈annex M:=A.outside.symm ▸ Finset.mem_singleton_self x
  exact (Finset.mem_sdiff.mp m).2

theorem outside_eq {z : Fin M.diagram.m} (hz : z∈M.diagram.interiorSites)
    (no : z∉originalBlock M.root) : z=x :=
  Finset.mem_singleton.mp (A.outside ▸ (show z∈annex M from Finset.mem_sdiff.mpr ⟨hz,no⟩))

theorem original_shell : x∈shellSites M.diagram.center ∧ p∈shellSites M.diagram.center := by
  let D:=M.diagram
  let F:=A.frame
  let o:=ownerAt D F.start 0
  have eq:=F.vertices.2.2.1
  have xo : x≠o:=fun h=>(Finset.mem_sdiff.mp A.leaf.leaf_mem).2 (h ▸ D.boundary.owner_boundary _)
  have po : p≠o:=fun h=>(Finset.mem_sdiff.mp A.leaf.parent_mem).2 (h ▸ D.boundary.owner_boundary _)
  refine ⟨Finset.mem_filter.mpr ⟨A.leaf.leaf_mem,o,D.boundary.owner_boundary _,?_⟩,
    Finset.mem_filter.mpr ⟨A.leaf.parent_mem,o,D.boundary.owner_boundary _,?_⟩⟩
  · exact original_pair D xo (show x ∈ (F.faces 2).val by rw [eq]; simp) (show o ∈ (F.faces 2).val by rw [eq]; simp [o, D])
  · exact original_pair D po (show p ∈ (F.faces 2).val by rw [eq]; simp) (show o ∈ (F.faces 2).val by rw [eq]; simp [o, D])

theorem deep : deepSites M.diagram.center⊆originalBlock M.root := by
  intro v hv
  by_contra h
  have eq:=A.outside_eq (Finset.mem_sdiff.mp hv).1 h
  exact (Finset.mem_sdiff.mp hv).2 (eq.symm ▸ A.original_shell.1)

theorem parent_index (P : Data M.diagram.center (originalBlock M.root)) : ∃ q,P.vertex q=p := by
  have hit : p∈Finset.univ.image P.vertex:=P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨A.parent,A.original_shell.2⟩
  obtain ⟨q,_,eqn⟩:=Finset.mem_image.mp hit
  exact ⟨q,eqn⟩

theorem consecutive {i j : Fin M.diagram.B}
    (adj : VoronoiAdjacent M.diagram.center (M.diagram.boundary.owner i) (M.diagram.boundary.owner j)) :
    path M.diagram i 1=j ∨ path M.diagram j 1=i := by
  let D:=M.diagram
  have avoid (u v : Fin D.B) (e : VoronoiAdjacent D.center (D.boundary.owner u) (D.boundary.owner v))
      (q : delta D u v=2) : False := by
    have same:=path_delta D u v
    rw [q] at same
    obtain ⟨f,eqn⟩:=two_step_ear D (same.symm ▸ e)
    apply A.frame.no_ear f
    rw [IsOwnerFace,eqn]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
  have r:=owner_steps_sixteen D A.sixteen (D.rho_lt.trans radius_lt_upperRadius) adj
  have s:=owner_steps_sixteen D A.sixteen (D.rho_lt.trans radius_lt_upperRadius) (Classification.TwoDeepEdge.symmetry adj)
  have diff:=adj.1
  have ne : i≠j:=fun eq=>diff (congrArg D.boundary.owner eq)
  have sum : delta D i j+delta D j i=16:=by
    have ii:=i.isLt;have jj:=j.isLt;have hb:=A.sixteen
    have neq : i.val≠j.val:=fun h=>ne (Fin.ext h)
    simp only [delta,Fin.val_sub,D,hb] at ii jj ⊢
    omega
  have a:=avoid i j adj
  have b:=avoid j i (Classification.TwoDeepEdge.symmetry adj)
  have one : delta D i j=1 ∨ delta D j i=1 := by
    rcases r with h|h|h|h
    · exact Or.inl h
    · exact False.elim (a h)
    · exact False.elim (b (by omega))
    · exact Or.inr (by omega)
  rcases one with hi|hj
  · exact Or.inl (hi ▸ path_delta D i j)
  · exact Or.inr (hj ▸ path_delta D j i)

end Origin
end
end DiskCovering.N30.Lower.B16.Leaf
