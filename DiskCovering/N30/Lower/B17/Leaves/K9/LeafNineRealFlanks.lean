module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRealFlanks
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open Leaf.FlankPrices DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (V : Roles M.diagram (p:=p) (x:=x))
local notation "O" => DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.owner M V

include A in
private theorem owner_ne {i j : ℕ} (lim : i≤3) (lim' : j≤3) (ij : i≠j) : O i≠O j:=by
  intro e
  have h:=A.boundary
  exact ij (path_injOn D V.a (k:=17) (by omega) (Finset.mem_range.mpr (by omega))
    (Finset.mem_range.mpr (by omega)) (M.diagram.boundary.owner_injective e))

include A in
private theorem end_faces (i : Fin P.size) (ip : P.vertex i=p) :
    (∃f : M.diagram.Face,p∈f.val ∧ O V.l∈f.val ∧ x∉f.val ∧ O (V.l+V.q)∉f.val) ∧
    (∃g : M.diagram.Face,p∈g.val ∧ O (V.l+V.q)∈g.val ∧ x∉g.val) := by
  have width:=V.leafSpan
  have small:=V.small
  have owner_ne_shell (a : ℕ) (s : Fin P.size) : O a≠P.vertex s:=fun e=>
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem s)).1)
      (e ▸ M.diagram.boundary.owner_boundary _)
  have owner_ne_parent (a : ℕ) : O a≠p:=fun e=>(Finset.mem_sdiff.mp A.leaf.parent_mem).2 (e ▸ M.diagram.boundary.owner_boundary _)
  have leaf_ne_owner (a : ℕ) : x≠O a:=fun e=>(Finset.mem_sdiff.mp A.leaf.leaf_mem).2 (e ▸ M.diagram.boundary.owner_boundary _)
  have leaf_ne_shell (s : Fin P.size) : x≠P.vertex s:=fun e=>
    outside M A (e.symm ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1)
  have left_ne : O (V.l+V.q)≠O V.l:=owner_ne M A V (by omega) (by omega) (by omega)
  have right_ne : O (V.l+V.q)≠O 0:=owner_ne M A V (by omega) (by decide) (by omega)
  have left:=congrArg M.diagram.boundary.owner (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.endpoints M P A V i ip).1
  have right:=congrArg M.diagram.boundary.owner (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.endpoints M P A V i ip).2
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq] at left right
  change P.support (previous P i)=O 0 at left
  change P.support i=O (V.l+V.q+V.r) at right
  constructor
  · by_cases l : V.l=0
    · refine ⟨P.outsideFace (previous P i),?_,?_,?_,?_⟩
      · rw [P.outside_vertices,next_previous,ip];simp
      · rw [P.outside_vertices,left,l];simp
      · rw [P.outside_vertices,left];simp [leaf_ne_owner,leaf_ne_shell]
      · rw [P.outside_vertices,left];simp [right_ne,owner_ne_shell]
    · have one : V.l=1:=by omega
      obtain ⟨f,fl,_,_⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.ordinary M A V (j:=0) (by omega) (by omega)
      refine ⟨f,by rw [fl];simp,by rw [fl,one];simp,?_,?_⟩
      · rw [fl];simp [leaf_ne_owner,A.leaf.spoke.1.symm]
      · have n1 : O (V.l+V.q)≠O 1:=owner_ne M A V (by omega) (by decide) (by omega)
        rw [fl];simp [right_ne,n1,owner_ne_parent]
  · by_cases r : V.r=0
    · refine ⟨P.outsideFace i,by rw [P.outside_vertices,ip];simp,?_,?_⟩
      · rw [P.outside_vertices,right,r,Nat.add_zero];simp
      · rw [P.outside_vertices,right];simp [leaf_ne_owner,leaf_ne_shell]
    · obtain ⟨g,gl,_,_⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.ordinary M A V (j:=V.l+V.q) (by omega) (by omega)
      exact ⟨g,by rw [gl];simp,by rw [gl];simp,by rw [gl];simp [leaf_ne_owner,A.leaf.spoke.1.symm]⟩

include A V in
/-- The two distinct sectors containing the true parent–leaf leg have two distinct
opposite faces outside the star. A positive parent prefix or suffix is a real SOO;
a vanishing one uses the neighboring original SSO supplied by the rim. -/
theorem original (i : Fin P.size) (ip : P.vertex i=p) : Nonempty (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill.Sides D x) := by
  obtain ⟨f,g,fg,fl,gl⟩:=V.bridgeFaces
  obtain ⟨⟨u,pu,au,xu,bu⟩,⟨v,pv,bv,xv⟩⟩:=end_faces M P A V i ip
  refine ⟨⟨u,v,f,g,fg,?_,?_,xu,xv,fun e=>bu (e.symm ▸ bv)⟩⟩
  · refine ⟨by rw [fl];simp,?_⟩
    intro w hit off
    rw [fl] at hit
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl|e|rfl
    · exact pu
    · exact (off e).elim
    · exact au
  · refine ⟨by rw [gl];simp,?_⟩
    intro w hit off
    rw [gl] at hit
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl|e|rfl
    · exact pv
    · exact (off e).elim
    · exact bv

include A V in
theorem degree : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center x).card=4 ∨
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center x).card=5 := by
  let S:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.port D V
  have pO (j : ℕ) : p≠S j:=fun e=>(Finset.mem_sdiff.mp A.leaf.parent_mem).2 (e ▸ M.diagram.boundary.owner_boundary _)
  have ij {a b : ℕ} (ha : a≤3) (hb : b≤3) (ne : a≠b) : S a≠S b:=
    DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.separate D V A.boundary ha hb ne
  have H:=LeafNineRoles.Roles.leafNeighbors D A.leaf V
  change (V.q=2 ∧ _={p,S 0,S 1,S 2}) ∨ (V.q=3 ∧ (_={p,S 0,S 1,S 2,S 3} ∨
    _={p,S 0,S 1,S 3} ∨ _={p,S 0,S 2,S 3})) at H
  have ab:=ij (a:=0) (b:=1) (by decide) (by decide) (by decide)
  have ac:=ij (a:=0) (b:=2) (by decide) (by decide) (by decide)
  have ad:=ij (a:=0) (b:=3) (by decide) (by decide) (by decide)
  have bc:=ij (a:=1) (b:=2) (by decide) (by decide) (by decide)
  have bd:=ij (a:=1) (b:=3) (by decide) (by decide) (by decide)
  have cd:=ij (a:=2) (b:=3) (by decide) (by decide) (by decide)
  rcases H with ⟨_,h⟩|⟨_,h|h|h⟩ <;> simp [h,pO,ab,ac,ad,bc,bd,cd]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRealFlanks
