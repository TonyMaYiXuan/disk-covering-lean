module

public import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Exclusion

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem junction {x y p q : Fin D.m} (xy : x≠y) (xp : VoronoiAdjacent D.center x p)
    (yp : VoronoiAdjacent D.center y p) (xq : VoronoiAdjacent D.center x q) (yq : VoronoiAdjacent D.center y q)
    (dx : x∈deepSites D.center) (dy : y∈deepSites D.center) (sp : p∈shellSites D.center)
    (sq : q∈shellSites D.center) (t : D.Face) (deep : t.val=deepSites D.center) : p=q := by
  have tx : x∈t.val:=deep.symm ▸ dx
  have ty : y∈t.val:=deep.symm ▸ dy
  have ab:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t xy tx ty
  obtain ⟨f,hf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points ab yp (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry xp)
  obtain ⟨g,hg⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points ab yq (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry xq)
  have pf : p∈f.val:=by rw [hf]; simp
  have qg : q∈g.val:=by rw [hg]; simp
  have tf : t≠f:=fun e=> (Finset.mem_sdiff.mp (deep ▸ (e.symm ▸ pf))).2 sp
  have tg : t≠g:=fun e=> (Finset.mem_sdiff.mp (deep ▸ (e.symm ▸ qg))).2 sq
  have eq : f=g:=by
    by_contra ne
    let faces:=pairFaces D.center Finset.univ x y
    have t0 : t∈faces:=mem_pairFaces.mpr ⟨Finset.subset_univ _,tx,ty⟩
    have t1 : f∈faces:=mem_pairFaces.mpr ⟨Finset.subset_univ _,by rw [hf]; simp,by rw [hf]; simp⟩
    have t2 : g∈faces:=mem_pairFaces.mpr ⟨Finset.subset_univ _,by rw [hg]; simp,by rw [hg]; simp⟩
    have s : ({t,f,g}:Finset D.Face)⊆faces:=Finset.insert_subset t0 (Finset.insert_subset t1 (Finset.singleton_subset_iff.mpr t2))
    have count:=(Finset.card_le_card s).trans (pair_card_le_two D.normalizedCover Finset.univ xy)
    simp [tf,tg,ne] at count
  rw [eq,hg,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at pf
  exact (pf.resolve_left xp.1.symm).resolve_left yp.1.symm

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

structure Colored (t : M.diagram.Face) where
  apex : Fin P.size → Fin M.diagram.m
  labels : ∀ i,(P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),apex i}
  deep : ∀ i,apex i∈t.val

variable {M P}
theorem port_affinity {t : M.diagram.Face} (H : Colored M P t)
    (trueDeep : t.val=deepSites M.diagram.center) (i : Fin P.size) :
    VoronoiAdjacent M.diagram.center (H.apex i) (P.vertex i) ∧
    VoronoiAdjacent M.diagram.center (H.apex i) (P.vertex (finRotate P.size i)) := by
  have q:=Finset.mem_sdiff.mp (trueDeep ▸ H.deep i)
  have ne (j : Fin P.size) : H.apex i≠P.vertex j:=fun e=>q.2 (e.symm ▸ (Finset.mem_inter.mp (P.vertex_mem j)).2)
  have ia : H.apex i∈(P.insideFace i).val:=by rw [H.labels]; simp
  exact ⟨DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent M.diagram _ (ne i) ia (by rw [H.labels]; simp),
    DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent M.diagram _ (ne _) ia (by rw [H.labels]; simp)⟩

theorem unique_transition {t : M.diagram.Face} (H : Colored M P t) (deep : t.val=deepSites M.diagram.center)
    {i j : Fin P.size} (ne : H.apex i≠H.apex (finRotate P.size i))
    (pair : ({H.apex i,H.apex (finRotate P.size i)}:Finset _)=
      {H.apex j,H.apex (finRotate P.size j)}) : i=j := by
  let r:=finRotate P.size
  have a : H.apex i∈({H.apex j,H.apex (r j)}:Finset _):=by
    dsimp only [r]; rw [←pair]; exact Finset.mem_insert_self _ _
  have b : H.apex (r i)∈({H.apex j,H.apex (r j)}:Finset _):=by
    dsimp only [r]; rw [←pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have both {v : Fin M.diagram.m} (h : v∈({H.apex j,H.apex (r j)}:Finset _)) :
      VoronoiAdjacent M.diagram.center v (P.vertex (r j)):=by
    rw [Finset.mem_insert,Finset.mem_singleton] at h
    exact h.elim (fun e=>e.symm ▸ (port_affinity H deep j).2) (fun e=>e.symm ▸ (port_affinity H deep (r j)).1)
  have e:=junction M.diagram ne (port_affinity H deep i).2 (port_affinity H deep (r i)).1 (both a) (both b)
    (deep ▸ H.deep i) (deep ▸ H.deep (r i)) (Finset.mem_inter.mp (P.vertex_mem (r i))).2
    (Finset.mem_inter.mp (P.vertex_mem (r j))).2 t deep
  exact r.injective (P.vertex.injective e)

end
end DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile
