module

public import DiskCovering.N30.Lower.Classification.ShortCapsConnected
public import DiskCovering.N30.Lower.Classification.AttachedBlock

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchLink
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

def annex := M.diagram.interiorSites \ originalBlock M.root

theorem root_pair {p : Fin M.diagram.m} (hp : p∈originalBlock M.root) :
    ∃ u∈originalBlock M.root, ∃ v∈originalBlock M.root,u≠v ∧
      VoronoiAdjacent M.diagram.center p u ∧ VoronoiAdjacent M.diagram.center p v := by
  have hc := M.block_size
  obtain ⟨a,ha,hea⟩ := original_neighbor_exists M.root (by omega) hp
  obtain ⟨b,hb,hba,heb⟩ := another_original_neighbor M.diagram.normalizedCover M.root M.deep
    (by omega) hp ha hea
  exact ⟨a,ha,b,hb,hba.symm,hea,heb⟩

private theorem neighbor_on_path {v w : InteriorVertex M.diagram.center}
    (h : Relation.ReflTransGen (adj M.diagram.center) v w) (hne : v≠w) :
    ∃ u : InteriorVertex M.diagram.center, adj M.diagram.center v u := by
  rcases h.cases_head with eq|⟨u,he,_⟩
  · exact (hne eq).elim
  · exact ⟨u,he⟩

/-- A site outside the root block cannot have two distinct neighbors inside that block.
Avoiding any deleted vertex uses the other original neighbor. -/
theorem unique_block_neighbor {x u v : Fin M.diagram.m} (hx : x∈annex M)
    (hu : u∈originalBlock M.root) (hv : v∈originalBlock M.root)
    (eu : VoronoiAdjacent M.diagram.center x u) (ev : VoronoiAdjacent M.diagram.center x v) : u=v := by
  by_contra hne
  obtain ⟨hI,hout⟩ := Finset.mem_sdiff.mp hx
  let X : InteriorVertex M.diagram.center := ⟨x,hI⟩
  let U : InteriorVertex M.diagram.center := ⟨u,originalBlock_subset M.root hu⟩
  let V : InteriorVertex M.diagram.center := ⟨v,originalBlock_subset M.root hv⟩
  let E := adj M.diagram.center
  have hU := (Combinatorics.RootBlock.mem_block E).mp ((mem_originalBlock M.root U).mp hu)
  have hV := (Combinatorics.RootBlock.mem_block E).mp ((mem_originalBlock M.root V).mp hv)
  apply hout
  apply (mem_originalBlock M.root X).mpr
  apply (Combinatorics.RootBlock.mem_block E).mpr
  refine ⟨hU.1.tail eu.symm,?_⟩
  intro s hs hx'
  by_cases su : s=U
  · have sv : s≠V := by intro h; exact hne (congrArg Subtype.val (su.symm.trans h))
    exact (hV.2 s hs sv).tail E hx'.symm ev.symm
  · exact (hU.2 s hs su).tail E hx'.symm eu.symm

/-- If no other annex site is adjacent to x, x is a genuine physical leaf. Both other
spokes of its parent inside the original block are obtained by original block paths. -/
theorem isolated_annex_leaf {x : Fin M.diagram.m} (hx : x∈annex M)
    (hconn : ∀ u v : InteriorVertex M.diagram.center,Relation.ReflTransGen (adj M.diagram.center) u v)
    (hiso : ∀ y∈annex M, ¬VoronoiAdjacent M.diagram.center x y) :
    ∃ p∈originalBlock M.root, PhysicalLeaf M.diagram p x := by
  obtain ⟨hI,hout⟩ := Finset.mem_sdiff.mp hx
  let X : InteriorVertex M.diagram.center := ⟨x,hI⟩
  have hne : X≠M.root := fun h => hout (by rw [show x = M.root.val from congrArg Subtype.val h]; exact origin_mem M.root)
  obtain ⟨U,hU⟩ := neighbor_on_path M (hconn X M.root) hne
  have mem (z : Fin M.diagram.m) (hz : z∈M.diagram.interiorSites)
      (e : VoronoiAdjacent M.diagram.center x z) : z∈originalBlock M.root := by
    by_contra hn
    exact hiso _ (Finset.mem_sdiff.mpr ⟨hz,hn⟩) e
  have hp := mem U.val U.property hU
  obtain ⟨a,ha,b,hb,hab,hea,heb⟩ := root_pair M hp
  refine ⟨U.val,hp,⟨U.property,hI,hU.symm,?_,?_⟩⟩
  · intro z hz e
    exact unique_block_neighbor M hx (mem _ hz e) hp e hU
  · refine ⟨a,originalBlock_subset M.root ha,b,originalBlock_subset M.root hb,
      (fun h=>hout (h ▸ ha)),(fun h=>hout (h ▸ hb)),hab,hea,heb⟩

/-- At sixteen owners two separate annex leaves are impossible. Consequently a two-site
annex, if present, has an actual edge between its sites. -/
theorem adjacent_annex {x y : Fin M.diagram.m} (hx : x∈annex M) (hy : y∈annex M) (hxy : x≠y)
    (h16 : M.diagram.B=16) (hN : M.diagram.m≤30) : VoronoiAdjacent M.diagram.center x y := by
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  obtain ⟨_,hb⟩ := attachments_budget M hN (by omega) (by omega)
  have hc : (annex M).card≤2 := by unfold annex; omega
  have heq : annex M={x,y} := by
    have hs : ({x,y}:Finset _)⊆annex M := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hs (by simpa [hxy] using hc)).symm
  have conn := nonowner_connected_sixteen M.diagram h16 hU
  by_contra h
  have ix (z : Fin M.diagram.m) (hz : z∈annex M) : ¬VoronoiAdjacent M.diagram.center x z := by
    rw [heq] at hz; rcases Finset.mem_insert.mp hz with rfl|hz
    · exact fun e=>e.1 rfl
    · exact (Finset.mem_singleton.mp hz) ▸ h
  have iy (z : Fin M.diagram.m) (hz : z∈annex M) : ¬VoronoiAdjacent M.diagram.center y z := by
    rw [heq] at hz; rcases Finset.mem_insert.mp hz with rfl|hz
    · exact fun e=>h e.symm
    · have hz' := Finset.mem_singleton.mp hz; subst z; exact fun e=>e.1 rfl
  obtain ⟨p,_,hpx⟩ := isolated_annex_leaf M hx conn ix
  obtain ⟨q,_,hqy⟩ := isolated_annex_leaf M hy conn iy
  exact no_two_physical_leaves M.diagram hpx hqy hxy h16 hN hU

end
end DiskCovering.N30.Lower.Classification.ShortCaps
