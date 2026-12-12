module

public import DiskCovering.N30.Lower.Classification.ShortCapsFan

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N30.Lower.Classification.ShortSeparator
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

private theorem attachment_contact {x : Fin M.diagram.m} (hx : x∈annex M)
    (conn : ∀ u v : InteriorVertex M.diagram.center,Relation.ReflTransGen (adj M.diagram.center) u v) :
    ∃ a∈annex M, ∃ p∈originalBlock M.root, VoronoiAdjacent M.diagram.center p a := by
  by_contra! hn
  let X : InteriorVertex M.diagram.center := ⟨x,(Finset.mem_sdiff.mp hx).1⟩
  have stay (t : InteriorVertex M.diagram.center) (h : Relation.ReflTransGen (adj M.diagram.center) X t) :
      t.val∈annex M := by
    induction h with
    | refl => exact hx
    | @tail t u _ he ih =>
        exact Finset.mem_sdiff.mpr ⟨u.property,fun hQ => hn t.val ih u.val hQ he.symm⟩
  exact (Finset.mem_sdiff.mp (stay M.root (conn X M.root))).2 (origin_mem M.root)

private theorem attached_pair_impossible {x y p : Fin M.diagram.m} (hx : x∈annex M) (hy : y∈annex M)
    (hset : annex M={x,y}) (hp : p∈originalBlock M.root)
    (px : VoronoiAdjacent M.diagram.center p x) (xy : VoronoiAdjacent M.diagram.center x y)
    (h16 : M.diagram.B=16) (hN : M.diagram.m≤30) : False := by
  let D := M.diagram
  have hI := originalBlock_subset M.root hp
  obtain ⟨ix,ox⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨iy,oy⟩ := Finset.mem_sdiff.mp hy
  have hU := D.rho_lt.trans radius_lt_upperRadius
  have hsize := M.block_size
  obtain ⟨u,hu,pu⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_neighbor_exists M.root (by omega) hp
  obtain ⟨v,hv,vu,pv⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.another_original_neighbor D.normalizedCover M.root M.deep
    (by omega) hp hu pu
  have uI := originalBlock_subset M.root hu
  have vI := originalBlock_subset M.root hv
  have px' := px.1
  have ux : u≠x := fun h=>ox (h ▸ hu)
  have uy : u≠y := fun h=>oy (h ▸ hu)
  have vx : v≠x := fun h=>ox (h ▸ hv)
  have vy : v≠y := fun h=>oy (h ▸ hv)
  have cand {a b : Fin D.m} (ha : a∈annex M) (hpA : VoronoiAdjacent D.center p a)
      (hpair : annex M={a,b}) (z : Fin D.m) (hz : z∈D.interiorSites)
      (pz : VoronoiAdjacent D.center p z) (az : VoronoiAdjacent D.center a z) : z=b := by
    by_cases hq : z∈originalBlock M.root
    · have hh := unique_block_neighbor M ha hq hp az hpA.symm
      exact (pz.1 hh.symm).elim
    · have h : z∈annex M := Finset.mem_sdiff.mpr ⟨hz,hq⟩
      rw [hpair] at h
      simpa [az.1.symm] using h
  have common := cand hx px hset
  have hB : 16≤D.B ∧ D.B≤18 := by change 16≤M.diagram.B ∧ M.diagram.B≤18; omega
  by_cases py : VoronoiAdjacent D.center p y
  · have hrev : annex M={y,x} := by rw [hset,Finset.pair_comm x y]
    obtain ⟨W⟩ := triangle_wedge D hI ix iy px py xy common (cand hy py hrev)
    exact triangle_fan_exit D W hI ix iy px.1 py.1 xy.1 hB hN hU uI vI ux uy vx vy vu.symm pu pv
  · obtain ⟨W⟩ := common_wedge D hI ix px (by
      intro z hz xz pz
      exact py ((common z hz pz xz) ▸ pz))
    obtain ⟨W,k,h₀,hk,_,hb⟩ := oriented_leaf_wedge D W hB.2
    let P : Bridge D W.a (path D W.a k) := ⟨p,hI,W.left,by rw [hb]; exact W.right⟩
    have hin := leaf_inside D W hI ix px.1 h₀ hk hb P rfl hB hN hU uI vI ux.symm vx.symm vu.symm pu pv
    have he := inside_only_parent D (l:=D.B-k) (by omega) h₀ (by omega) hB hN P hU hin iy xy
    exact oy (show y∈originalBlock M.root from he ▸ hp)

/-- The complete original sixteen-owner block tree. Any annex consists of at most one
vertex, directly attached by one true nonowner edge. The two-site chain, triangular
attachment and two disjoint or common-parent leaf attachments are all excluded. -/
theorem block_tree_sixteen (h16 : M.diagram.B=16) (hN : M.diagram.m≤30) :
    (annex M).card≤1 ∧ ∀ x∈annex M,∃ p∈originalBlock M.root,PhysicalLeaf M.diagram p x := by
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  obtain ⟨_,hb⟩ := attachments_budget M hN (by omega) (by omega)
  have hc : (annex M).card≤2 := by unfold annex; omega
  have conn := nonowner_connected_sixteen M.diagram h16 hU
  have hle : (annex M).card≤1 := by
    by_contra! hm
    obtain ⟨x,y,hxy,hs⟩ := Finset.card_eq_two.mp (by omega : (annex M).card=2)
    have hx : x∈annex M := by rw [hs]; simp
    have hy : y∈annex M := by rw [hs]; simp
    have xy := adjacent_annex M hx hy hxy h16 hN
    obtain ⟨a,ha,p,hp,pa⟩ := attachment_contact M hx conn
    rw [hs] at ha
    rcases Finset.mem_insert.mp ha with h|h
    · rw [h] at pa
      exact attached_pair_impossible M hx hy hs hp pa xy h16 hN
    · rw [Finset.mem_singleton.mp h] at pa
      exact attached_pair_impossible M hy hx (hs.trans (Finset.pair_comm _ _)) hp pa xy.symm h16 hN
  refine ⟨hle,?_⟩
  intro x hx
  exact isolated_annex_leaf M hx conn (fun y hy e=> e.1 (Finset.card_le_one_iff.mp hle hx hy))

/-- All thirteen nonowners lie in the autonomous block for a 29-site,
16-owner representative. Both possible leaf spans overrun the true face count. -/
theorem sixteen_twenty_nine_no_annex (h16 : M.diagram.B=16) (hN : M.diagram.m≤29) :
    originalBlock M.root=M.diagram.interiorSites := by
  apply Finset.Subset.antisymm (originalBlock_subset M.root)
  intro x hx
  by_contra ho
  have hA : x∈annex M := Finset.mem_sdiff.mpr ⟨hx,ho⟩
  obtain ⟨p,_,L⟩ := (block_tree_sixteen M h16 (by omega)).2 x hA
  have hB : 16≤M.diagram.B ∧ M.diagram.B≤18 := by omega
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  obtain ⟨W,k,P,_,_,hspan,hx'⟩ := actual_leaf_cap M.diagram L hB (by omega) hU
  rcases hspan with rfl|rfl
  · have he := two_step_empty_twenty_nine M.diagram P hB hN hU
    rw [hx'] at he
    exact Finset.singleton_ne_empty x he
  · have hc := (large_cap_counts M.diagram (l:=M.diagram.B-3) (by omega) (by decide)
      hB (by omega) P hU).2.2.2 rfl hN (by omega)
    rw [hx',Finset.card_singleton] at hc
    omega

end
end DiskCovering.N30.Lower.Classification.ShortCaps
