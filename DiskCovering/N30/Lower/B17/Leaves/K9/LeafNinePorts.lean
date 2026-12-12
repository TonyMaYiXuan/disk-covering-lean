module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSides

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSides DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (V : Roles M.diagram (p:=p) (x:=x))

abbrev pin (s : ℕ) := path D V.a s
abbrev owner (s : ℕ) := O D (pin M V s)

include A in
/-- Both orientations of an original one-step parent fan, with its single nonowner site. -/
theorem ordinary {j : ℕ} (width : j+1≤V.l+V.q+V.r)
    (off : j+1≤V.l ∨ V.l+V.q≤j) :
    ∃f : M.diagram.Face,f.val={owner M V j,owner M V (j+1),p} ∧
      EdgeIn D f p (owner M V j) ∧ EdgeIn D f (owner M V (j+1)) p := by
  have at0:=(V.parentAt (pin M V j)).mpr ⟨j,by omega,rfl,by omega⟩
  have at1:=(V.parentAt (pin M V (j+1))).mpr ⟨j+1,width,rfl,by omega⟩
  have move : owner M V (j+1)=O D (N D (pin M V j)):=congrArg M.diagram.boundary.owner (path_step D V.a j)
  rw [show M.diagram.boundary.owner (pin M V (j+1))=_ from move] at at1
  obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan.unit D A.leaf.parent_mem _ at0 at1
  have po (s : ℕ) : p≠owner M V s:=fun e=>(Finset.mem_sdiff.mp A.leaf.parent_mem).2 (e ▸ M.diagram.boundary.owner_boundary _)
  have labels : C.face.val={owner M V j,owner M V (j+1),p}:=by rw [move];exact C.labels
  have old : (owner M V j,owner M V (j+1))∈directedEdges (positiveTriangle C.face):=by
    rw [move];exact C.oriented
  have dirs:=turn D old (show p∈C.face.val by rw [labels];simp) (po _) (po _)
  exact ⟨C.face,labels,dirs.2,dirs.1⟩

def localFace (f : M.diagram.Face) : Prop := x∈f.val ∨ ∃j : ℕ,f.val={owner M V j,owner M V (j+1),p}

include A in
theorem before {s : ℕ} (hs : s<V.l+V.q+V.r) (side : s≤V.l ∨ V.l+V.q≤s) :
    ∃f : M.diagram.Face,localFace M V f ∧ EdgeIn D f p (owner M V s) := by
  by_cases root : s=V.l
  · obtain ⟨⟨f,fl,edge⟩,_⟩:=wedges D A.leaf V A.boundary
    exact ⟨f,Or.inl (by rw [fl];simp),root.symm ▸ edge⟩
  obtain ⟨f,fl,right,_⟩:=ordinary M A V (j:=s) (by omega) (by omega)
  exact ⟨f,Or.inr ⟨s,fl⟩,right⟩

include A in
theorem after {s : ℕ} (hs : 0<s) (size : s≤V.l+V.q+V.r) (side : s≤V.l ∨ V.l+V.q≤s) :
    ∃f : M.diagram.Face,localFace M V f ∧ EdgeIn D f (owner M V s) p := by
  by_cases root : s=V.l+V.q
  · obtain ⟨_,⟨g,fl,edge⟩⟩:=wedges D A.leaf V A.boundary
    exact ⟨g,Or.inl (by rw [fl];simp),root.symm ▸ edge⟩
  have eq : s-1+1=s:=by omega
  obtain ⟨f,fl,_,left⟩:=ordinary M A V (j:=s-1) (by omega) (by omega)
  exact ⟨f,Or.inr ⟨_,fl⟩,eq ▸ left⟩

include A in
theorem different (j : Fin P.size) (f : M.diagram.Face) (hf : localFace M V f) : f≠P.outsideFace j := by
  intro eq
  have sh (i : Fin P.size) : P.vertex i∈M.diagram.interiorSites :=
    originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  have notSite (i : Fin P.size) : x≠P.vertex i:=fun e=>outside M A (e.symm ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1)
  have notSupport : x≠P.support j:=fun e=>(Finset.mem_sdiff.mp A.leaf.leaf_mem).2 (e ▸ P.support_outer _)
  rcases hf with h|⟨s,h⟩
  · simp [eq,P.outside_vertices,notSite,notSupport] at h
  · have recover (i : Fin P.size) (hit : P.vertex i∈(P.outsideFace j).val) : P.vertex i=p:=by
      rw [←eq,h] at hit
      have ne (a : ℕ) : P.vertex i≠owner M V a:=fun e=>DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (sh i)
        (e ▸ M.diagram.boundary.owner_boundary _)
      simpa [ne] using hit
    exact P.consecutive_ne M.diagram.normalizedCover j ((recover j (by rw [P.outside_vertices];simp)).trans
      (recover _ (by rw [P.outside_vertices];simp)).symm)

theorem rim (j : Fin P.size) :
    EdgeIn D (P.outsideFace j) (P.vertex j) (P.support j) ∧
    EdgeIn D (P.outsideFace j) (P.support j) (P.vertex (finRotate P.size j)) := by
  have ne (i : Fin P.size) : P.support j≠P.vertex i:=fun e=>DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1) (e ▸ P.support_outer j)
  exact turn D (P.outside_edge j) (by rw [P.outside_vertices];simp) (ne _) (ne _)

include A in
/-- The true incoming/outgoing SSO edges use exactly the two extremal parent owners. -/
theorem endpoints (i : Fin P.size) (ip : P.vertex i=p) :
    DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.support M P (previous P i)=V.a ∧
      DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.support M P i=pin M V (V.l+V.q+V.r) := by
  let prev:=previous P i
  have last : finRotate P.size prev=i:=next_previous P i
  have indices (j : Fin P.size) (hit : p∈(P.outsideFace j).val) :
      ∃s≤V.l+V.q+V.r,pin M V s=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.support M P j ∧ (s≤V.l ∨ V.l+V.q≤s):=by
    apply (V.parentAt _).mp
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]
    exact original_pair D (fun e=>(Finset.mem_sdiff.mp A.leaf.parent_mem).2 (e ▸ P.support_outer _))
      hit (by rw [P.outside_vertices];simp)
  obtain ⟨a,amax,la,sideA⟩:=indices prev (by rw [P.outside_vertices,last,ip];simp)
  obtain ⟨b,bmax,lb,sideB⟩:=indices i (by rw [P.outside_vertices,ip];simp)
  have legA : owner M V a=P.support prev := (congrArg M.diagram.boundary.owner la).trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _)
  have legB : owner M V b=P.support i := (congrArg M.diagram.boundary.owner lb).trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _)
  have l:=(rim M P prev).2
  have r:=(rim M P i).1
  rw [last,ip,←legA] at l
  rw [ip,←legB] at r
  have left : a=0:=by
    by_contra! no
    obtain ⟨f,outer,e⟩:=after M A V (s:=a) (by omega) amax sideA
    exact different M P A V prev f outer (directed_edge_unique M.diagram.normalizedCover _ _ _ e l)
  have right : b=V.l+V.q+V.r:=by
    by_contra! no
    obtain ⟨f,outer,e⟩:=before M A V (s:=b) (by omega) sideB
    exact different M P A V i f outer (directed_edge_unique M.diagram.normalizedCover _ _ _ e r)
  exact ⟨la.symm.trans (by rw [left]; rfl),lb.symm.trans (by rw [right])⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts
