module

public import DiskCovering.N30.Lower.Classification.B16Profile.ThreeDeep
public import DiskCovering.N30.Lower.Classification.B17Profile.ThreeStars

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem next_side (k : ℕ) (hk : k=10) : ∀ i j l : Fin k,i≠j → i≠l → j≠l →
    (3≤(j-i).val → (j-i).val≤k-3 → False) → (3≤(l-i).val → (l-i).val≤k-3 → False) →
    j≠finRotate k l → l≠finRotate k j →
    j=finRotate k i ∨ l=finRotate k i ∨ j=finRotate k (finRotate k i) ∨ l=finRotate k (finRotate k i) := by
  subst k; decide +kernel

private theorem rim_step (i : Fin P.size) :
    VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex (finRotate P.size i)) :=
  DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent M.diagram _ (P.consecutive_ne M.diagram.normalizedCover i)
    (Shell.rim_inside M P i).1 (Shell.rim_inside M P i).2

theorem skipped (whole : originalBlock M.root=Q M.diagram) {i : Fin P.size}
    (chord : VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex (finRotate P.size (finRotate P.size i)))) :
    finRotate P.size i∈Shell.tips M P := by
  let d:=finRotate P.size
  obtain ⟨f,hf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover
    M.diagram.prepared.private_points (rim_step M P i) (rim_step M P (d i)) chord.symm
  apply (Shell.consecutive_tip M P whole (d i) f ?_).1
  simpa only [Shell.tripleVertices,Finset.image_insert,Finset.image_singleton,Equiv.symm_apply_apply,d] using hf

/-- A deep vertex without a deep neighbor has a ring of shell neighbors.
Each one-step gap in this ring occupies an actual single-face shell tip. -/
theorem lonely_degree (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {z : Fin M.diagram.m}
    (dz : z∈deepSites M.diagram.center) (lonely : ∀ w∈deepSites M.diagram.center,¬VoronoiAdjacent M.diagram.center z w) :
    8≤(neighbors M.diagram.center z).card := by
  let D:=M.diagram
  let d:=finRotate P.size
  let S:=fun i : Fin P.size=>VoronoiAdjacent D.center z (P.vertex i)
  let G:=activeLink D.center z
  have inz:=(Finset.mem_sdiff.mp dz).1
  have name {w : Fin D.m} (e : VoronoiAdjacent D.center z w) : ∃ i : Fin P.size,P.vertex i=w:=by
    have int:=deep_neighbor_interior inz (Finset.mem_sdiff.mp dz).2 e
    have shell : w∈shellSites D.center:=by by_contra no; exact lonely w (Finset.mem_sdiff.mpr ⟨int,no⟩) e
    have both : w∈originalBlock M.root∩shellSites D.center:=Finset.mem_inter.mpr ⟨whole.symm ▸ int,shell⟩
    rw [←P.vertex_image] at both; obtain ⟨i,_,eq⟩:=Finset.mem_image.mp both; exact ⟨i,eq⟩
  have advance (i : Fin P.size) (si : S i) :
      S (d i) ∨ ((d i)∈Shell.tips M P ∧ S (d (d i))) := by
    let u : Neighbor D.center z:=⟨P.vertex i,si⟩
    obtain ⟨v,w,ne,eq⟩:=Finset.card_eq_two.mp (activeLink_degree_two D.normalizedCover (mem_interiorSites.mp inz) u)
    have v' : v∈G.neighborFinset u:=by rw [eq]; simp
    have w' : w∈G.neighborFinset u:=by rw [eq]; simp
    have pair {v : Neighbor D.center z} (hv : v∈G.neighborFinset u) :
        VoronoiAdjacent D.center (P.vertex i) v.val:=by
      obtain ⟨dif,f,_,fu,fv⟩:=(activeLink_adj_iff _ _).mp ((G.mem_neighborFinset u v).mp hv)
      exact DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f (fun eq=>dif (Subtype.ext eq)) fu fv
    obtain ⟨j,jv⟩:=name v.property
    obtain ⟨l,lw⟩:=name w.property
    have sj : S j:=by dsimp only [S]; rw [jv]; exact v.property
    have sl : S l:=by dsimp only [S]; rw [lw]; exact w.property
    have ej : VoronoiAdjacent D.center (P.vertex i) (P.vertex j):=jv.symm ▸ pair v'
    have el : VoronoiAdjacent D.center (P.vertex i) (P.vertex l):=lw.symm ▸ pair w'
    have forbid : ¬VoronoiAdjacent D.center (P.vertex j) (P.vertex l):=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points si sj sl ej el
    have short:=no_long M hn hb P whole hk
    have next:=next_side P.size hk i j l (fun eq=>ej.1 (congrArg P.vertex eq))
      (fun eq=>el.1 (congrArg P.vertex eq)) (fun eq=>ne (Subtype.ext (jv.symm.trans ((congrArg P.vertex eq).trans lw))))
      (fun lo hi=>short i j lo hi ej) (fun lo hi=>short i l lo hi el)
      (fun eq=>forbid (eq.symm ▸ (rim_step M P l).symm)) (fun eq=>forbid (eq.symm ▸ rim_step M P j))
    rcases next with e|e|e|e
    · exact Or.inl (e ▸ sj)
    · exact Or.inl (e ▸ sl)
    · exact Or.inr ⟨skipped M P whole (e ▸ ej),e ▸ sj⟩
    · exact Or.inr ⟨skipped M P whole (e ▸ el),e ▸ sl⟩
  have deg:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points z (mem_interiorSites.mp inz)
  obtain ⟨w,ew⟩:=Finset.card_pos.mp (by omega : 0<(neighbors D.center z).card)
  obtain ⟨a,aw⟩:=name (mem_neighbors.mp ew)
  have seed : S a:=by dsimp only [S]; rw [aw]; exact mem_neighbors.mp ew
  let covered:=fun t=>S t ∨ (t∈Shell.tips M P ∧ S (d t))
  have step (t : Fin P.size) (ht : covered t) : covered (d t):=ht.elim (advance t) (fun h=>Or.inl h.2)
  have iter (k : ℕ) : covered (d^[k] a):=by
    induction k with
    | zero => exact Or.inl seed
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  let:=a.neZero
  have all (i : Fin P.size) : covered i:=by
    have here : d^[(i-a).val] a=i:=by
      change (finRotate P.size)^[(i-a).val] a=i
      rw [←finCycle_eq_finRotate_iterate]; change a+(i-a)=i; abel
    exact here ▸ iter _
  have sub : Finset.univ.image P.vertex⊆(neighbors D.center z)∪(Shell.tips M P).image P.vertex:=by
    intro x hx; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_union.mpr ((all i).imp (fun h=>mem_neighbors.mpr h) (fun h=>Finset.mem_image_of_mem P.vertex h.1))
  have cnt:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ P.vertex.injective,Finset.card_univ,Fintype.card_fin,
    Finset.card_image_of_injective _ P.vertex.injective] at cnt
  have two:=Shell.at_most_two M P hn hb whole (Or.inl hk)
  dsimp only [D] at cnt
  omega

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
