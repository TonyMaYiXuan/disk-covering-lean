module

public import DiskCovering.N23.Lower.Classification.SixChargePatchPartition
public import DiskCovering.N23.Lower.Classification.ShortPatchIncidenceBudget

@[expose] public section

/-! If every actual patch is short, the selected rim edges are closed
under the original rim successor. A selected edge reaching a nonneighbor
belongs to a short patch, whose original ear supplies the next selected
edge. The nonempty original cycle is therefore selected in full.

This is a topology statement on the extracted triangulation. It has no
owner-injectivity premise, no scalar budget and no list of cyclic words.
In particular, eight rim vertices and seven charges have exactly one
genuine long patch, rather than merely at most one.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- The successor step uses the original short partner and its actual
ear index. A normal face cannot end at a root nonneighbor.
-/
theorem all_short_selected_successor (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1)
    (hall : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (i : Fin D.centralBoundary.size) (hi : i∈selectedRimEdges D S hz) :
    finRotate D.centralBoundary.size i∈selectedRimEdges D S hz := by
  by_cases hn : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))
  · exact (mem_selectedRimEdges_iff D S hz _).mpr (Or.inl hn)
  have hroot : VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) :=
    ((mem_selectedRimEdges_iff D S hz i).mp hi).resolve_right hn
  obtain ⟨p,q,_,_,_,_,_,hq⟩:=root_neighbor_rim_ports D S hz i hroot
  have hpatch : ¬normal D S q.1 := by
    intro hnormal
    have hne : normalEdge D S i := by
      have hh:=normalIndex_normal D S q.1 hnormal
      rw [←normal_portEdge D S hz q.1 hnormal q.2,hq] at hh
      exact hh
    obtain ⟨_,_,_,hb,_,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
      D.normalizedCover (D.centralBoundary.insideFace i)
      (D.centralBoundary.inside_edge i)
    exact hn ⟨S.ne_rim _,(D.centralBoundary.insideFace i).witness,
      D.witness_nearest _ hne,D.witness_nearest _ hb⟩
  let f : PatchFace D S:=⟨q.1,hpatch⟩
  have hf : ShortPatch D S hz f:=hall f
  have he : portEdge D S hz f.val q.2=i:=hq
  have hend:=short_patch_port_endpoints D S hz f hf q.2
  rw [he] at hend
  rcases hend with ⟨_,hear⟩ | ⟨_,hother⟩
  · have hi' : earIndex D S hd f=finRotate D.centralBoundary.size i :=
      D.centralBoundary.vertex.injective ((earIndex_eq D S hd f).trans hear)
    exact hi' ▸ (short_patch_ear_isolated D S hz hd f hf).2.1
  · exact (hn (hother ▸ endpoint_neighbor D S f.val q.2)).elim

private theorem successor_closed_eq_univ {n : ℕ} (T : Finset (Fin n))
    (hne : T.Nonempty) (hnext : ∀ i∈T,finRotate n i∈T) : T=Finset.univ := by
  obtain ⟨i,hi⟩:=hne
  have hit (k : ℕ) : (finRotate n)^[k] i∈T := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hnext _ ih
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  have he : (finRotate n)^[n-i.val+j.val] i=j := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hsum : i.val+(n-i.val+j.val)=n+j.val := by have h:=i.isLt;omega
    rw [hsum,Nat.add_mod_left]
    exact Nat.mod_eq_of_lt j.isLt
  exact he ▸ hit (n-i.val+j.val)

/-- The nonempty selected set comes from a real port of the original
origin carrier. Successor induction then reaches every original rim edge.
-/
theorem all_short_selectedRimEdges_eq_univ (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1)
    (hall : ∀ f : PatchFace D S,ShortPatch D S hz f) :
    selectedRimEdges D S hz=Finset.univ := by
  let f : Face D S:=⟨S.face,S.site_mem⟩
  apply successor_closed_eq_univ
  · exact ⟨portEdge D S hz f 0,portEdge_mem_selectedRimEdges D S hz (f,0)⟩
  · exact fun i hi=>all_short_selected_successor D S hz hd hall i hi

/-- All short patches force exactly as many original charges as rim
vertices, without any assumption on their support owners.
-/
theorem all_short_charge_card_eq_shell (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1)
    (hall : ∀ f : PatchFace D S,ShortPatch D S hz f) :
    Fintype.card (Charge D S)=D.centralShell.card := by
  rw [←selectedRimEdges_card D S hz,
    all_short_selectedRimEdges_eq_univ D S hz hd hall,
    Finset.card_univ,Fintype.card_fin,D.centralBoundary_size]

/-- A genuinely incomplete selected rim must contain a genuine long
patch. This does not infer a long patch from the N/P counts alone.
-/
theorem incomplete_charge_has_long_patch (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1)
    (hc : Fintype.card (Charge D S)<D.centralShell.card) :
    ∃ f : PatchFace D S,¬ShortPatch D S hz f := by
  by_contra hnone
  have hall : ∀ f : PatchFace D S,ShortPatch D S hz f := by
    intro f
    by_contra hf
    exact hnone ⟨f,hf⟩
  have hfull:=all_short_charge_card_eq_shell D S hz hd hall
  omega

theorem eight_rim_seven_charge_exactly_one_long (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=8)
    (hc : Fintype.card (Charge D S)=7) : (longPatchFaces D S hz).card=1 := by
  have hle:=eight_rim_seven_charge_at_most_one_long D S hz hd hs hc
  obtain ⟨f,hf⟩:=incomplete_charge_has_long_patch D S hz hd (by omega)
  have hpos : 0<(longPatchFaces D S hz).card :=
    Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  omega

theorem eight_rim_seven_charge_unique_long (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=8)
    (hc : Fintype.card (Charge D S)=7) :
    ∃! f : PatchFace D S,¬ShortPatch D S hz f := by
  obtain ⟨f,hset⟩:=Finset.card_eq_one.mp
    (eight_rim_seven_charge_exactly_one_long D S hz hd hs hc)
  have hf : f∈longPatchFaces D S hz := by rw [hset];simp
  refine ⟨f,(Finset.mem_filter.mp hf).2,?_⟩
  intro g hg
  have hm : g∈longPatchFaces D S hz :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  simpa only [hset,Finset.mem_singleton] using hm

theorem eight_rim_seven_charge_short_card (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=8)
    (hc : Fintype.card (Charge D S)=7) :
    (shortPatchFaces D S hz).card+1=Fintype.card (PatchFace D S) := by
  have h:=short_long_patch_card D S hz
  rwa [eight_rim_seven_charge_exactly_one_long D S hz hd hs hc] at h

/-- In the N5/P1 row its sole physical patch is therefore long. -/
theorem eight_rim_seven_charge_one_patch_long (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=8)
    (hc : Fintype.card (Charge D S)=7)
    (hp : Fintype.card (PatchFace D S)=1) (f : PatchFace D S) :
    ¬ShortPatch D S hz f := by
  obtain ⟨g,hg⟩:=incomplete_charge_has_long_patch D S hz hd (by omega)
  obtain ⟨k,hset⟩:=Finset.card_eq_one.mp
    (show (Finset.univ : Finset (PatchFace D S)).card=1 by simpa using hp)
  have hf' : f=k := by
    have hm : f∈(Finset.univ : Finset (PatchFace D S)):=Finset.mem_univ _
    simpa only [hset,Finset.mem_singleton] using hm
  have hg' : g=k := by
    have hm : g∈(Finset.univ : Finset (PatchFace D S)):=Finset.mem_univ _
    simpa only [hset,Finset.mem_singleton] using hm
  exact (hg'.trans hf'.symm) ▸ hg

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
