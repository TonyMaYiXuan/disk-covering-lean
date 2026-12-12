module

public import DiskCovering.N30.Lower.Classification.B16Profile.OneShell

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem tip_face (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {i : Fin P.size} (hi : i∈tips M P) :
    P.insideFace i∈shellTriangles M.diagram := by
  have H:=labels M P whole (Or.inl hk) hi (P.insideFace i) (whole ▸ P.inside_subset i) (rim_inside M P i).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (H.symm ▸ hx)
  exact (Finset.mem_inter.mp (P.vertex_mem j)).2

theorem count (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) :
    (tips M P).card=(shellTriangles M.diagram).card ∧ (tips M P).card≤1 := by
  have eq : (tips M P).image P.insideFace=shellTriangles M.diagram:=Finset.Subset.antisymm
    (by intro f hf; obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hf; exact tip_face M P whole hk hi)
    (actual_shell_count M hn hb P whole hk).1
  have inj : Set.InjOn P.insideFace ↑(tips M P):=by
    intro i hi j hj e
    exact separate M P whole (Or.inl hk) hi hj (P.insideFace i) (rim_inside M P i).1
      (e.symm ▸ (rim_inside M P j).1)
  have c : (tips M P).card=(shellTriangles M.diagram).card:=by rw [←eq,Finset.card_image_of_injOn inj]
  exact ⟨c,c.symm ▸ at_most_one_shell M hn hb⟩

theorem true_third (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10)
    (i : Fin P.size) (left : i∉tips M P) (right : finRotate P.size i∉tips M P)
    (classified : shellTriangles M.diagram⊆(tips M P).image P.insideFace) :
    ∃ z∈deepSites M.diagram.center,(P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),z} := by
  let D:=M.diagram
  let f:=P.insideFace i
  obtain ⟨z,zf,af,bf,ab,bz,az,_⟩:=directed_edge_owners D.normalizedCover f (P.inside_edge i)
  refine ⟨z,Finset.mem_sdiff.mpr ⟨(by change _∈Q M.diagram; rw [←whole]; exact P.inside_subset i zf),?_⟩,
    face_vertices_of_three D.normalizedCover f ab az bz af bf zf⟩
  intro sh
  have ss : f∈shellTriangles D:=by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [face_vertices_of_three D.normalizedCover f ab az bz af bf zf]
    exact Finset.insert_subset (Finset.mem_inter.mp (P.vertex_mem i)).2
      (Finset.insert_subset (Finset.mem_inter.mp (P.vertex_mem _)).2 (Finset.singleton_subset_iff.mpr sh))
  obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp (classified ss)
  have lab:=labels M P whole (Or.inl hk) hj f (whole ▸ P.inside_subset i) (eq ▸ (rim_inside M P j).1)
  have orig (l : Fin P.size) (mem : P.vertex l∈f.val) : l∈tripleVertices P.size j:=by
    obtain ⟨x,hx,same⟩:=Finset.mem_image.mp (lab.symm ▸ mem)
    exact P.vertex.injective same ▸ hx
  have seq (k : ℕ) (h : k=10) : ∀ i j : Fin k,i∈tripleVertices k j → finRotate k i∈tripleVertices k j →
      i=j ∨ finRotate k i=j:=by subst k; decide +kernel
  rcases seq P.size hk i j (orig i af) (orig _ bf) with l|r
  · exact left (l.symm ▸ hj)
  · exact right (r.symm ▸ hj)

theorem chord_faces_inside (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10)
    (i : Fin P.size) (f : M.diagram.Face) (a : P.vertex i∈f.val)
    (b : P.vertex (finRotate P.size (finRotate P.size i))∈f.val) : f.val⊆Q M.diagram := by
  let d:=finRotate P.size
  have distinct (k : ℕ) (h : k=10) : ∀ j : Fin k,j≠finRotate k (finRotate k j):=by subst k; decide +kernel
  have anb : P.vertex i≠P.vertex (d (d i)):=P.vertex.injective.ne (distinct P.size hk i)
  by_contra no
  have n : (f.val∩originalBlock M.root).card=2:=by
    have sub : ({P.vertex i,P.vertex (d (d i))}:Finset _)⊆f.val∩originalBlock M.root:=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨a,(Finset.mem_inter.mp (P.vertex_mem i)).1⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨b,(Finset.mem_inter.mp (P.vertex_mem _)).1⟩))
    have lo:=Finset.card_le_card sub; rw [Finset.card_pair anb] at lo
    have lt : (f.val∩originalBlock M.root).card<f.val.card:=by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun e=>no (whole ▸ Finset.inter_eq_left.mp e)⟩
    rw [f.card] at lt; omega
  obtain ⟨j,eq⟩:=(two_iff_rim M P whole f).mp n
  have side (l : Fin P.size) (mem : P.vertex l∈f.val) : l=j ∨ l=d j:=by
    rw [eq,P.outside_vertices,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with h|h|h
    · exact Or.inl (P.vertex.injective h)
    · exact Or.inr (P.vertex.injective h)
    · exact (mem_interiorSites.mp (by rw [show interiorSites M.diagram.center=Q M.diagram from rfl,←whole]; exact (Finset.mem_inter.mp (P.vertex_mem l)).1)
        (h.symm ▸ P.support_outer j)).elim
  have far (k : ℕ) (h : k=10) : ∀ i j : Fin k,(i=j ∨ i=finRotate k j) →
      ¬(finRotate k (finRotate k i)=j ∨ finRotate k (finRotate k i)=finRotate k j):=by subst k; decide +kernel
  exact far P.size hk i j (side i a) (side _ b)

/-- The base chord of the unique true ear has a second, original incident face.
Its third site is deep. A two-shell one-owner face would have to use a rim edge. -/
theorem across (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (i : Fin P.size)
    (tip : finRotate P.size i∈tips M P) :
    ∃ f : M.diagram.Face,∃ z∈deepSites M.diagram.center,
      f.val={P.vertex i,P.vertex (finRotate P.size (finRotate P.size i)),z} := by
  let D:=M.diagram
  let d:=finRotate P.size
  let t:=P.insideFace (d i)
  have eq:=labels M P whole (Or.inl hk) tip t (whole ▸ P.inside_subset (d i)) (rim_inside M P (d i)).1
  have tri : t.val={P.vertex i,P.vertex (d i),P.vertex (d (d i))}:=by
    simpa only [d,tripleVertices,Finset.image_insert,Finset.image_singleton,Equiv.symm_apply_apply] using eq.symm
  have a : P.vertex i∈t.val:=by rw [tri]; simp
  have b : P.vertex (d (d i))∈t.val:=by rw [tri]; simp
  have neq (k : ℕ) (h : k=10) : ∀ j : Fin k,j≠finRotate k (finRotate k j):=by subst k; decide +kernel
  have ab:=P.vertex.injective.ne (neq P.size hk i)
  let F:=Finset.univ.filter fun f : D.Face=>P.vertex i∈f.val ∧ P.vertex (d (d i))∈f.val
  have c : F.card=2:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
    (mem_interiorSites.mp (by rw [show interiorSites M.diagram.center=Q M.diagram from rfl,←whole]; exact (Finset.mem_inter.mp (P.vertex_mem i)).1))
    (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t ab a b)
  have tf : t∈F:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩
  obtain ⟨f,hf⟩:=Finset.card_pos.mp (by rw [Finset.card_erase_of_mem tf,c]; decide : 0<(F.erase t).card)
  obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hf
  obtain ⟨af,bf⟩:=(Finset.mem_filter.mp mem).2
  have ns : ¬f.val⊆shellSites D.center:=by
    intro all
    exact ne (Finset.card_le_one.mp (at_most_one_shell M hn hb) f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,all⟩)
      t (tip_face M P whole hk tip))
  obtain ⟨z,zf,zs⟩:=Finset.not_subset.mp ns
  have distinct (j : Fin P.size) : P.vertex j≠z:=fun h=>zs (h ▸ (Finset.mem_inter.mp (P.vertex_mem j)).2)
  exact ⟨f,z,Finset.mem_sdiff.mpr ⟨chord_faces_inside M P whole hk i f af bf zf,zs⟩,
    face_vertices_of_three D.normalizedCover f ab (distinct _) (distinct _) af bf zf⟩

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
