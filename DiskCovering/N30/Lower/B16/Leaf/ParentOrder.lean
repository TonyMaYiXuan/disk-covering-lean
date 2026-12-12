module

public import DiskCovering.N30.Lower.B16.Leaf.Walk

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped Classical
noncomputable section

section FrameOrder
variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {p x : Fin D.m}

abbrev EdgeIn {m : ℕ} {c : Fin m→Point} (f : VoronoiFace c) (a b : Fin m) := (a,b)∈directedEdges (positiveTriangle f)

private theorem turn (D : RadialStrictVoronoiCover n R) {f : D.Face} {a b c : Fin D.m} (e : EdgeIn f a b)
    (hc : c∈f.val) (ha : c≠a) (hb : c≠b) : EdgeIn f b c ∧ EdgeIn f c a :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f) e
    (positiveTriangle_vertices f ▸ hc) ha hb

private theorem opposite (D : RadialStrictVoronoiCover n R) {f g : D.Face} (fg : f≠g) {a b : Fin D.m}
    (e : EdgeIn f a b) (ha : a∈g.val) (hb : b∈g.val) : EdgeIn g b a := by
  obtain ⟨_,_,_,_,ab,_⟩:=directed_edge_owners D.normalizedCover f e
  exact ((directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover g) a b).mpr
    ⟨ab,positiveTriangle_vertices g ▸ ha,positiveTriangle_vertices g ▸ hb⟩).resolve_left
      (fun h=>fg (directed_edge_unique D.normalizedCover f g _ e h))

theorem frame_order (F : Frame D p x) :
    let O:=ownerAt D F.start
    EdgeIn (F.faces 0) (O 0) (O 1) ∧ EdgeIn (F.faces 1) (O 1) (O 2) ∧
    EdgeIn (F.faces 2) p (O 0) ∧ EdgeIn (F.faces 3) (O 2) p ∧
    EdgeIn (F.faces 4) (O 0) p ∧ EdgeIn (F.faces 5) p (O 2) := by
  let O:=ownerAt D F.start
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=F.vertices
  have outer (j : ℕ) (f : D.Face) (a : O j∈f.val) (b : O (j+1)∈f.val) : EdgeIn f (O j) (O (j+1)):=by
    simp only [O,ownerAt,path_step] at b ⊢
    exact boundary_face_directed D.boundary D.normalizedCover D.rho_half _ f a b
  have e0:=outer 0 (F.faces 0) (by rw [h0];simp [O]) (by rw [h0];simp [O])
  have e1:=outer 1 (F.faces 1) (by rw [h1];simp [O]) (by rw [h1];simp [O])
  have sep (s : Fin D.m) (hs : s∈D.interiorSites) (j : ℕ) : s≠O j:=fun eq=>
    (mem_interiorSites.mp hs) (eq ▸ D.boundary.owner_boundary _)
  have n0:=turn D e0 (show x∈_ by rw [h0];simp) (sep x F.leaf.leaf_mem 0) (sep x F.leaf.leaf_mem 1)
  have n1:=turn D e1 (show x∈_ by rw [h1];simp) (sep x F.leaf.leaf_mem 1) (sep x F.leaf.leaf_mem 2)
  have n2:=opposite D (F.separate.ne (by decide : (0:Fin 6)≠2)) n0.2
    (by rw [h2];simp) (by rw [h2];simp [O])
  have n3:=opposite D (F.separate.ne (by decide : (1:Fin 6)≠3)) n1.1
    (by rw [h3];simp [O]) (by rw [h3];simp)
  have a:=(turn D n2 (show p∈_ by rw [h2];simp) (sep p F.leaf.parent_mem 0) F.leaf.spoke.1).2
  have b:=(turn D n3 (show p∈_ by rw [h3];simp) F.leaf.spoke.1 (sep p F.leaf.parent_mem 2)).1
  exact ⟨e0,e1,a,b,opposite D (F.separate.ne (by decide : (2:Fin 6)≠4)) a
    (by rw [h4];simp) (by rw [h4];simp),opposite D (F.separate.ne (by decide : (3:Fin 6)≠5)) b
    (by rw [h5];simp) (by rw [h5];simp)⟩

end FrameOrder

variable {ρ : ℝ} (M : StrictModel ρ) {p x : Fin M.diagram.m} (A : Origin M p x)
variable (P : Data M.diagram.center (originalBlock M.root))

theorem rim_edges (i : Fin P.size) :
    EdgeIn (P.outsideFace i) (P.vertex i) (P.support i) ∧
    EdgeIn (P.outsideFace i) (P.support i) (P.vertex (finRotate P.size i)) := by
  have ne (v : Fin P.size) : P.support i≠P.vertex v:=fun h=>
    mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem v)).1)
      (h ▸ P.support_outer i)
  exact turn M.diagram (P.outside_edge i) (by rw [P.outside_vertices];simp) (ne _) (ne _)

theorem ports {j : Fin M.diagram.B}
    (h : VoronoiAdjacent M.diagram.center p (M.diagram.boundary.owner j)) :
    j=path M.diagram A.frame.start 0 ∨ j=path M.diagram A.frame.start 2 := by
  let D:=M.diagram
  let F:=A.frame
  obtain ⟨start,only,_⟩:=Classification.ShortCaps.LeafEar.parent_ports D A.leaf A.sixteen A.budget (D.rho_lt.trans radius_lt_upperRadius)
  have adj (k : ℕ) (f : D.Face) (eq : f.val={p,x,ownerAt D F.start k}) :
      VoronoiAdjacent D.center p (D.boundary.owner (path D F.start k)):=by
    apply original_pair D (fun he=>(mem_interiorSites.mp A.leaf.parent_mem) (by dsimp only [D] at he; rw [he]; exact M.diagram.boundary.owner_boundary _))
    · rw [eq];simp
    · rw [eq];simp [ownerAt]
  have z:= (only _).mp (adj 0 _ F.vertices.2.2.1)
  have t:= (only _).mp (adj 2 _ F.vertices.2.2.2.1)
  have ne : path D F.start 0≠path D F.start 2:=by
    intro eq
    have v:=congrArg Fin.val eq
    have hb:=A.sixteen
    have lt : (F.start : ℕ)<16:=Nat.lt_of_lt_of_eq F.start.isLt hb
    simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Nat.add_zero] at v
    have v' : (F.start : ℕ)%16=((F.start : ℕ)+2)%16:=
      (fun (m : ℕ) (hm : m=16) (h : (F.start : ℕ)%m=((F.start : ℕ)+2)%m) => hm ▸ h) _ hb v
    omega
  change j=path D F.start 0 ∨ j=path D F.start 2
  rcases (only _).mp h with e|e <;> rcases z with a|a <;> rcases t with b|b <;> grind

structure PortOrder (q : Fin P.size) : Prop where
  next_index : Walk.index M P q=path M.diagram A.frame.start 2
  prev_index : Walk.index M P (previous P q)=path M.diagram A.frame.start 0
  next_site : P.vertex (finRotate P.size q)=A.frame.wing 1
  prev_site : P.vertex (previous P q)=A.frame.wing 0

theorem parent_order (q : Fin P.size) (pq : P.vertex q=p) : PortOrder M A P q := by
  let D:=M.diagram
  let F:=A.frame
  let u:=previous P q
  have step : finRotate P.size u=q:=next_previous P q
  obtain ⟨_,_,a,b,c,d⟩:=frame_order F
  have port (i : Fin P.size) (hp : p∈(P.outsideFace i).val) :
      Walk.index M P i=path D F.start 0 ∨ Walk.index M P i=path D F.start 2:=by
    apply ports M A
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]
    exact original_pair D (fun h=>(mem_interiorSites.mp A.leaf.parent_mem) (h ▸ P.support_outer _))
      hp (by rw [P.outside_vertices];simp)
  have nox (i : Fin P.size) : x∉(P.outsideFace i).val:=by
    have notVertex (v : Fin P.size) : x≠P.vertex v:=fun h=>
      A.outside_site (h ▸ (Finset.mem_inter.mp (P.vertex_mem v)).1)
    have notOwner : x≠P.support i:=fun h=>(mem_interiorSites.mp A.leaf.leaf_mem) (h ▸ P.support_outer _)
    simp [P.outside_vertices,notVertex,notOwner]
  have translate (i : Fin P.size) (j : ℕ) (eq : Walk.index M P i=path D F.start j) :
      P.support i=ownerAt D F.start j:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P i).symm.trans
        (congrArg D.boundary.owner eq)
  have ed:=(rim_edges M P q).1
  have eu:=(rim_edges M P u).2
  rw [pq] at ed
  rw [step,pq] at eu
  have qs : Walk.index M P q=path D F.start 2:=by
    rcases port q (by rw [P.outside_vertices,pq];simp) with h|h
    · rw [translate q 0 h] at ed
      have eq:=directed_edge_unique D.normalizedCover _ _ _ ed a
      exact False.elim (nox q (by rw [eq,F.vertices.2.2.1];simp))
    · exact h
  have us : Walk.index M P u=path D F.start 0:=by
    rcases port u (by rw [P.outside_vertices,step,pq];simp) with h|h
    · exact h
    · rw [translate u 2 h] at eu
      have eq:=directed_edge_unique D.normalizedCover _ _ _ eu b
      exact False.elim (nox u (by rw [eq,F.vertices.2.2.2.1];simp))
  rw [translate q 2 qs] at ed
  rw [translate u 0 us] at eu
  have eq1:=directed_edge_unique D.normalizedCover _ _ _ ed d
  have eq0:=directed_edge_unique D.normalizedCover _ _ _ eu c
  have away (i : Fin P.size) (j : ℕ) : P.vertex i≠ownerAt D F.start j:=fun h=>
    (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1))
      (h ▸ D.boundary.owner_boundary _)
  have fst : P.vertex (finRotate P.size q)∈(P.outsideFace q).val:=by rw [P.outside_vertices];simp
  have lst : P.vertex u∈(P.outsideFace u).val:=by rw [P.outside_vertices];simp
  have nq : P.vertex (finRotate P.size q)≠p:=pq ▸ (P.consecutive_ne D.normalizedCover q).symm
  have nu:=P.consecutive_ne D.normalizedCover u
  rw [step,pq] at nu
  dsimp only [D,F] at away
  rw [eq1,F.vertices.2.2.2.2.2] at fst
  rw [eq0,F.vertices.2.2.2.2.1] at lst
  exact ⟨qs,us,
    (Finset.mem_insert.mp fst).elim (fun h=>False.elim (nq h)) (fun h=>(Finset.mem_insert.mp h).elim (fun h=>False.elim (away _ _ h)) Finset.mem_singleton.mp),
    (Finset.mem_insert.mp lst).elim (fun h=>False.elim (nu h)) (fun h=>(Finset.mem_insert.mp h).elim (fun h=>False.elim (away _ _ h)) Finset.mem_singleton.mp)⟩

end
end DiskCovering.N30.Lower.B16.Leaf
