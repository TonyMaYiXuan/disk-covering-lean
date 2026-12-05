module

public import DiskCovering.N27.Lower.Classification.BlockLinks

@[expose] public section

/-!
The complete original block complex is connected by shared faces.
Every block edge has a block face, proved by filling a cycle formed from
two original deletion paths.  A simple path to the original root stays
in the original root block.  Together with connected block links, these
facts give shared-edge connectivity of all actual block faces.
-/

namespace DiskCovering.N27.Classification.RootBlockPaths

open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem walk_avoids (G : SimpleGraph V) (s : V) {a b : V} (p : G.Walk a b) :
    (∀ x ∈ p.support, x ≠ s) → RootBlock.Avoid G.Adj s a b := by
  induction p with
  | nil =>
      intro hs
      exact RootBlock.avoid_refl G.Adj (hs _ (by simp))
  | @cons a x b hax p ih =>
      intro hs
      have hs' : ∀ y ∈ p.support, y ≠ s := by
        intro y hy
        exact hs y (by simp only [SimpleGraph.Walk.support_cons,List.mem_cons]; exact Or.inr hy)
      have ht := ih hs'
      exact (RootBlock.avoid_single G.Adj (hs a (by simp)) ht.1 hax).trans G.Adj ht

theorem predecessor_in_block (G : SimpleGraph V) (root : V) {v u : V}
    (hv : v ∈ RootBlock.block G.Adj root)
    (hav : RootBlock.Avoid G.Adj v root u) (huv : G.Adj u v) :
    u ∈ RootBlock.block G.Adj root := by
  apply (RootBlock.mem_block G.Adj).mpr
  refine ⟨hav.reachable G.Adj,?_⟩
  intro s hsroot hsu
  by_cases hsv : s = v
  · simpa only [hsv] using hav
  · exact (((RootBlock.mem_block G.Adj).mp hv).2 s hsroot hsv).tail
      G.Adj hsu.symm huv.symm

/-- A no-repeat original path ending at root stays in its original root
block whenever its starting vertex belongs to that block. -/
theorem walk_support_in_block (G : SimpleGraph V) (root : V) {v : V}
    (p : G.Walk v root) : p.support.Nodup → v ∈ RootBlock.block G.Adj root →
      ∀ x ∈ p.support, x ∈ RootBlock.block G.Adj root := by
  induction p with
  | nil =>
      intro _ hv x hx
      exact SimpleGraph.Walk.mem_support_nil_iff.mp hx ▸ hv
  | @cons u v root huv p ih =>
      intro hn hu x hx
      have hnp : u ∉ p.support ∧ p.support.Nodup := by
        simpa only [SimpleGraph.Walk.support_cons,List.nodup_cons] using hn
      have hav : RootBlock.Avoid G.Adj u v root := walk_avoids G u p (by
        intro y hy hyu
        exact hnp.1 (hyu ▸ hy))
      have hv := predecessor_in_block G root hu
        (hav.symm G.Adj (fun _ _ h => h.symm)) huv.symm
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hu
      · exact ih hnp.2 hv x hx

end
end DiskCovering.N27.Classification.RootBlockPaths

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi ActualFaceGeometry FiniteLinkEuler CentralRootBlock
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def nonownerSkeleton : SimpleGraph (InteriorVertex C.centers) where
  Adj := adj C.centers
  symm := ⟨adj_symm C.centers⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem block_walk_to_root (v : InteriorVertex C.centers) (hv : v.val ∈ C.block) :
    ∃ p : C.nonownerSkeleton.Walk v C.root, p.support.Nodup ∧
      ∀ x ∈ p.support, x.val ∈ C.block := by
  have hvB := (mem_originalBlock C.root v).mp hv
  have hp := ((RootBlock.mem_block (adj C.centers)).mp hvB).1
  have hreach : C.nonownerSkeleton.Reachable v C.root := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact RootBlock.reachable_symm (adj C.centers) (adj_symm C.centers) hp
  obtain ⟨p,hpPath⟩ := hreach.exists_isPath
  refine ⟨p,hpPath.support_nodup,?_⟩
  intro x hx
  exact (mem_originalBlock C.root x).mpr
    (RootBlockPaths.walk_support_in_block C.nonownerSkeleton C.root p
      hpPath.support_nodup hvB x hx)

/-- Each original edge with both ends in the central block has at least
one genuine block face.  The two deletion paths make a nonowner cycle
whose coefficient on this edge is one, forcing an actual incident face. -/
theorem blockEdge_has_blockFace {v a : Fin C.siteCount}
    (hv : v ∈ C.block) (ha : a ∈ C.block)
    (hva : (actualLinkSkeleton C.centers).Adj v a) :
    ∃ f : C.Face, f ∈ C.blockFaces ∧ v ∈ f.val ∧ a ∈ f.val := by
  have hpair : ({v,a} : Finset (Fin C.siteCount)) ⊆ C.block := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h | h
    · exact h.symm ▸ hv
    · exact h.symm ▸ ha
  have hpos : 0 < (C.block \ {v,a}).card := by
    rw [Finset.card_sdiff_of_subset hpair]
    have h := C.block_card_ge_nine
    simp only [Finset.card_pair hva.1]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hpos
  have hwB := (Finset.mem_sdiff.mp hw).1
  have hwne : w ≠ v ∧ w ≠ a := by simpa using (Finset.mem_sdiff.mp hw).2
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hv⟩
  let ai : InteriorVertex C.centers := ⟨a,C.block_subset_nonowners ha⟩
  let wi : InteriorVertex C.centers := ⟨w,C.block_subset_nonowners hwB⟩
  have hav := C.block_pair_avoids vi wi ai hv hwB
    (fun h => hva.1 (congrArg Subtype.val h).symm)
    (fun h => hwne.2 (congrArg Subtype.val h).symm)
  have hvw := C.block_pair_avoids wi ai vi hwB ha
    (fun h => hwne.1 (congrArg Subtype.val h).symm)
    (fun h => hva.1 (congrArg Subtype.val h))
  obtain ⟨q₁,hb₁,ho₁,havoidA⟩ := C.avoidingPathChain ai vi wi hav.2.2
  obtain ⟨q₂,hb₂,ho₂,havoidV⟩ := C.avoidingPathChain vi wi ai hvw.2.2
  let e := C.actualPairEdge v a hva
  let cycle := q₁ + q₂ + C.edgeIndicator e
  have hclosed : C.edgeBoundary cycle = 0 := by
    dsimp [cycle]
    rw [map_add,map_add,hb₁,hb₂,C.edgeIndicator_boundary]
    change (C.vertexIndicator v + C.vertexIndicator w) +
      (C.vertexIndicator w + C.vertexIndicator a) +
      (C.vertexIndicator v + C.vertexIndicator a) = 0
    calc
      (C.vertexIndicator v + C.vertexIndicator w) +
          (C.vertexIndicator w + C.vertexIndicator a) +
          (C.vertexIndicator v + C.vertexIndicator a) =
        (C.vertexIndicator v + C.vertexIndicator v) +
          (C.vertexIndicator w + C.vertexIndicator w) +
          (C.vertexIndicator a + C.vertexIndicator a) := by abel
      _ = 0 := by simp only [C.vertexIndicator_add_self,add_zero]
  have howner : ∀ (q : ActualEdge C.centers) (o : Fin C.siteCount),
      o ∈ C.owners → o ∈ q.val → cycle q = 0 := by
    intro q o ho hoq
    change (q₁ q + q₂ q) + C.edgeIndicator e q = 0
    simp only [ho₁ q o ho hoq,ho₂ q o ho hoq,
      show C.edgeIndicator e q = 0 from
        C.pairIndicator_owner_zero vi.property ai.property hva q o ho hoq,zero_add]
  let F := C.fillNonownerChain cycle hclosed howner
  have he : F.chain e = 1 := by
    change (q₁ e + q₂ e) + C.edgeIndicator e e = 1
    rw [havoidA e (Sym2.mem_iff.mpr (Or.inr rfl)),
      havoidV e (Sym2.mem_iff.mpr (Or.inl rfl))]
    simp [edgeIndicator]
  have hnonempty : (F.faces.filter (fun f => e.val ∈ f.linkTriangle.edges)).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have hp := F.edge_parity e
    rw [hz,Finset.card_empty,Nat.cast_zero,he] at hp
    exact zero_ne_one hp
  obtain ⟨f,hf⟩ := hnonempty
  have hfFill := (Finset.mem_filter.mp hf).1
  have hfe := (Finset.mem_filter.mp hf).2
  have hlabels := (f.linkTriangle_edge v a).mp hfe
  refine ⟨f,(C.mem_blockFaces f).mpr ?_,hlabels.2.1,hlabels.2.2⟩
  intro x hx
  by_cases hxv : x = v
  · simpa only [hxv] using hv
  by_cases hxa : x = a
  · simpa only [hxa] using ha
  exact C.block_closed_under_two_neighbors hv ha hva.1 (F.faces_nonowners hfFill hx)
    (C.face_adjacency f hx hlabels.2.1 hxv)
    (C.face_adjacency f hx hlabels.2.2 hxa)

theorem fullBlock_origin_face_exists :
    ∃ f : C.Face, f ∈ C.blockFaces ∧ C.originLabel ∈ f.val := by
  have hrootI : C.originLabel ∉ unitBoundaryCells C.centers :=
    TwoLayerBoundaryCount.mem_interiorSites.mp C.root.property
  obtain ⟨j,hj⟩ := InteriorVoronoiDegree.neighbors_nonempty
    C.prepared.private_points C.originLabel hrootI
  obtain ⟨f,hrootf,_⟩ := InteriorVoronoiDegree.neighbor_has_face
    C.prepared.normalizedCover hrootI hj
  refine ⟨f,(C.mem_blockFaces f).mpr ?_,hrootf⟩
  intro i hi
  by_cases hir : i = C.originLabel
  · simpa only [hir] using C.originLabel_mem_block
  · exact C.cutData.deep_neighbors C.originLabel C.originLabel_mem_block
      (Finset.mem_sdiff.mp C.originLabel_deep).2 i
      (C.face_adjacency f hrootf hi (Ne.symm hir))

theorem block_vertex_has_face (v : Fin C.siteCount) (hv : v ∈ C.block) :
    ∃ f : C.Face, f ∈ C.blockFaces ∧ v ∈ f.val := by
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hv⟩
  obtain ⟨p,_hp,hinside⟩ := C.block_walk_to_root vi hv
  by_cases he : vi = C.root
  · have hval : v = C.originLabel := congrArg Subtype.val he
    simpa only [hval] using C.fullBlock_origin_face_exists
  · have first {w : InteriorVertex C.centers} (q : C.nonownerSkeleton.Walk vi w)
        (hne : vi ≠ w) : ∃ x ∈ q.support, C.nonownerSkeleton.Adj vi x := by
      cases q with
      | nil => exact False.elim (hne rfl)
      | @cons _ x _ hvx q =>
          exact ⟨x, SimpleGraph.Walk.support_subset_support_cons q hvx q.start_mem_support, hvx⟩
    obtain ⟨x,hx,hvx⟩ := first p he
    obtain ⟨f,hf,hvf,_⟩ := C.blockEdge_has_blockFace hv (hinside x hx) hvx
    exact ⟨f,hf,hvf⟩

/-- A face path can be transported along any actual block-vertex path,
using the complete original block links at every shared vertex. -/
theorem blockFaces_reachable_along_walk {v w : InteriorVertex C.centers}
    (p : C.nonownerSkeleton.Walk v w) :
    (∀ x ∈ p.support, x.val ∈ C.block) →
    ∀ (f g : ↥C.blockFaces), v.val ∈ f.val.val → w.val ∈ g.val.val →
      C.blockFaceGraph.Reachable f g := by
  induction p with
  | nil =>
      intro _ f g hf hg
      exact C.blockFaces_reachable_of_shared_vertex f g hf hg
  | @cons v x w hvx p ih =>
      intro hinside f g hf hg
      have hvB : v.val ∈ C.block := hinside v (by simp)
      have hxB : x.val ∈ C.block := hinside x (by simp)
      obtain ⟨h,hh,hvh,hxh⟩ := C.blockEdge_has_blockFace hvB hxB hvx
      let H : ↥C.blockFaces := ⟨h,hh⟩
      have hstart := C.blockFaces_reachable_of_shared_vertex f H hf hvh
      have htail : ∀ y ∈ p.support, y.val ∈ C.block := by
        intro y hy
        exact hinside y (by simp only [SimpleGraph.Walk.support_cons,List.mem_cons]; exact Or.inr hy)
      exact hstart.trans (ih htail H g hxh hg)

theorem blockFaceGraph_connected : C.blockFaceGraph.Connected := by
  obtain ⟨f,hf,hrootf⟩ := C.fullBlock_origin_face_exists
  let anchor : ↥C.blockFaces := ⟨f,hf⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨anchor,?_⟩
  intro g
  let v := g.val.labels 0
  have hvg : v ∈ g.val.val := g.val.labels_mem 0
  have hvB := (C.mem_blockFaces g.val).mp g.property hvg
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hvB⟩
  obtain ⟨p,_hp,hinside⟩ := C.block_walk_to_root vi hvB
  exact (C.blockFaces_reachable_along_walk p hinside g anchor hvg hrootf).symm



end
end DiskCovering.N27.Classification.ActualCompetitor
