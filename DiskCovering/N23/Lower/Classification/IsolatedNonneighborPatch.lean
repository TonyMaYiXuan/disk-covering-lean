module

public import DiskCovering.N23.Lower.Classification.LocalEarRimIncidence
public import DiskCovering.Geometry.CentralPatch.CentralPatchLink

@[expose] public section

/-! An isolated nonneighbor of the unique deep root is an actual short
patch ear. The proof fills only the four ORIGINAL labels consisting of
the root and three consecutive rim vertices. All deep labels belong to
this four-point set. The proved same-set link theorem therefore supplies
the ear face; no abstract polygon, cyclic catalogue, or charge equality
is assumed. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem isolated_face_adjacent (f : D.Face) {a b : Fin D.m}
    (hne : a≠b) (ha : a∈f.val) (hb : b∈f.val) :
    VoronoiAdjacent D.center a b :=
  ⟨hne,f.witness,D.witness_nearest f ha,D.witness_nearest f hb⟩

/-- The local four-cycle uses all actual deep sites, which is the
geometric hypothesis needed by the existing same-patch filling theorem.
-/
theorem single_deep_sites_eq (hd : D.centralDeep.card=1) :
    deepSites D.center={S.site} := by
  rw [←D.centralDeep_eq]
  ext x
  constructor
  · intro hx
    apply Finset.mem_singleton.mpr
    exact Finset.card_le_one.mp (by omega : D.centralDeep.card≤1)
      x hx S.site S.central_deep
  · intro hx
    have he:=Finset.mem_singleton.mp hx
    exact he.symm ▸ S.central_deep

/-- If the two rim neighbors of a nonneighbor are root neighbors,
the two actual inside faces at that vertex are the SAME ear triangle.
-/
theorem isolated_nonneighbor_inside_faces (hd : D.centralDeep.card=1)
    (i : Fin D.centralBoundary.size)
    (hi : ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i))
    (hp : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex (previous D.centralBoundary i)))
    (hn : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :
    ∃ g : D.Face,
      g.val={D.centralBoundary.vertex (previous D.centralBoundary i),
        D.centralBoundary.vertex i,
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i)} ∧
      D.centralBoundary.insideFace (previous D.centralBoundary i)=g ∧
      D.centralBoundary.insideFace i=g := by
  let p:=D.centralBoundary.vertex (previous D.centralBoundary i)
  let x:=D.centralBoundary.vertex i
  let n:=D.centralBoundary.vertex (finRotate D.centralBoundary.size i)
  let Q : Finset (Fin D.m):={S.site,p,x,n}
  have hpx : VoronoiAdjacent D.center p x := by
    simpa only [p,x,next_previous] using D.centralRim_adjacent (previous D.centralBoundary i)
  have hxn : VoronoiAdjacent D.center x n:=D.centralRim_adjacent i
  have hpn : p≠n:=previous_ne_next D.centralBoundary i
  have hQcentral : Q⊆D.centralBlock := by
    intro a ha
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact S.central_mem
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
  have hdeep : deepSites D.center⊆Q := by
    rw [single_deep_sites_eq D S hd]
    simp only [Finset.singleton_subset_iff]
    simp [Q]
  let w : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center).Walk p n :=
    .cons (voronoiDualGraph_symmetric D.center hp) (.cons hn .nil)
  have hwQ : ∀ a∈w.support,a∈Q := by
    intro a ha
    change a∈[p,S.site,n] at ha
    rcases List.mem_cons.mp ha with he | htail
    · rw [he]
      simp [Q]
    · rcases List.mem_cons.mp htail with he | hlast
      · rw [he]
        simp [Q]
      · rw [List.mem_singleton.mp hlast]
        simp [Q]
  have hwx : x∉w.support := by
    change x∉[p,S.site,n]
    intro hx
    rcases List.mem_cons.mp hx with hxp | htail
    · exact hpx.1 hxp.symm
    · rcases List.mem_cons.mp htail with hxS | hlast
      · exact S.ne_rim i hxS.symm
      · exact hxn.1 (List.mem_singleton.mp hlast)
  obtain ⟨v⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.reachable_of_avoiding_path D.normalizedCover Q
    (fun a ha=>D.centralBlock_interior (hQcentral ha)) hdeep
    (by simp [Q]) (by simp [Q]) (by simp [Q])
    (voronoiDualGraph_symmetric D.center hpx) hxn w hwQ hwx
  obtain ⟨t,hpt,v',hv⟩:=SimpleGraph.Walk.exists_eq_cons_of_ne hpn v
  have htQ: t∈Q:=(DiskCovering.Geometry.CentralPatch.CentralPatchLink.link_endpoints D.normalizedCover hpt).2.2
  have hxt:= (DiskCovering.Geometry.CentralPatch.CentralPatchLink.link_endpoints D.normalizedCover hpt).2.1
  have htn : t=n := by
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at htQ
    rcases htQ with h | h | h | h
    · exact (hi (voronoiDualGraph_symmetric D.center (h ▸ hxt))).elim
    · exact (hpt.1 h.symm).elim
    · exact (hxt.1 h.symm).elim
    · exact h
  obtain ⟨_,_,_,g,hxg,hpg,htg,hgQ⟩:=hpt
  have hng : n∈g.val:=htn ▸ htg
  have hverts : g.val={p,x,n}:=g.eq_three_members hpx.1 hpn hxn.1 hpg hxg hng
  have hgcentral : g.val⊆D.centralBlock:=fun a ha=>hQcentral (hgQ ha)
  have hleft := D.centralRim_face_unique (previous D.centralBoundary i) g hgcentral
    hpg (by simpa only [next_previous] using hxg)
  have hright := D.centralRim_face_unique i g hgcentral hxg hng
  exact ⟨g,hverts,hleft.symm,hright.symm⟩

/-- An original nonroot face sharing the two nonroot vertices of a
root face is exactly that root face's existing partner. Both faces are
real faces of the same central block. -/
private theorem root_pair_partner
    (f : Face D S) (g : NonRootFace D S)
    (hother : ∀ j : Fin 2,other f j∈g.val.val) :
    ∃ hf : ¬normal D S f,partner D S ⟨f,hf⟩=g := by
  have hnon : ¬normal D S f := by
    rintro ⟨i,hi⟩
    have hmem (k : Fin D.centralBoundary.size)
        (hk : D.centralBoundary.vertex k∈f.val.val) :
        D.centralBoundary.vertex k∈g.val.val := by
      rw [face_eq] at hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with h | h | h
      · exact (S.ne_rim k h.symm).elim
      · exact h.symm ▸ hother 0
      · exact h.symm ▸ hother 1
    obtain ⟨_,_,ha,hb,_,_⟩:=directed_edge_owners D.normalizedCover
      (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
    rw [hi] at ha hb
    have he:=D.centralRim_face_unique i g.val
      ((D.mem_centralFaces _).mp g.property.1) (hmem i ha) (hmem _ hb)
    have hfg : g.val=f.val:=he.trans hi
    exact g.property.2 (hfg.symm ▸ f.property)
  let p : PatchFace D S:=⟨f,hnon⟩
  let F:=DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center D.centralBlock (other f 0) (other f 1)
  have hfF : f.val∈F:=DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
    ⟨(D.mem_centralFaces _).mp (root_face_central D S f),other_mem f 0,other_mem f 1⟩
  have hgF : g.val∈F:=DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
    ⟨(D.mem_centralFaces _).mp g.property.1,hother 0,hother 1⟩
  have hpF : (partner D S p).val∈F:=DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
    ⟨(D.mem_centralFaces _).mp (partner D S p).property.1,
      partner_left D S p,partner_right D S p⟩
  have hgf : g.val≠f.val:=fun h=>g.property.2 (h.symm ▸ f.property)
  have hpf : (partner D S p).val≠f.val:=
    fun h=>(partner D S p).property.2 (h.symm ▸ f.property)
  have he : (partner D S p).val=g.val := by
    by_contra hne
    have hsub : ({f.val,g.val,(partner D S p).val} : Finset D.Face)⊆F := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact hfF
      · exact hgF
      · exact hpF
    have hc:=Finset.card_le_card hsub
    have hF : F.card=2:=patch_opposite_pair_card D S p
    have hthree : ({f.val,g.val,(partner D S p).val} : Finset D.Face).card=3 := by
      have hfne : f.val ∉ ({g.val,(partner D S p).val} : Finset D.Face) := by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨hgf.symm,hpf.symm⟩
      have hgp : g.val ≠ (partner D S p).val := fun h => hne h.symm
      rw [Finset.card_insert_of_notMem hfne, Finset.card_pair hgp]
    rw [hthree,hF] at hc
    omega
  exact ⟨hnon,Subtype.ext he⟩

/-- The isolated nonneighbor is the original ear of an actual short
patch, including its actual rim index. No full-charge hypothesis occurs.
-/
theorem isolated_nonneighbor_short_patch (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (i : Fin D.centralBoundary.size)
    (hi : ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i))
    (hp : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex (previous D.centralBoundary i)))
    (hn : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :
    ∃ f : PatchFace D S,ShortPatch D S hz f ∧ earIndex D S hd f=i := by
  obtain ⟨g,hg,hl,hr⟩:=isolated_nonneighbor_inside_faces D S hd i hi hp hn
  let p:=D.centralBoundary.vertex (previous D.centralBoundary i)
  let x:=D.centralBoundary.vertex i
  let n:=D.centralBoundary.vertex (finRotate D.centralBoundary.size i)
  have hpn : p≠n:=previous_ne_next D.centralBoundary i
  have hpadj : VoronoiAdjacent D.center p n:=isolated_face_adjacent D g hpn
    (by rw [hg];simp [p]) (by rw [hg];simp [n])
  obtain ⟨f,hf⟩:=D.three_cycle_is_face hp hpadj (voronoiDualGraph_symmetric D.center hn)
  have hroot : S.site∈f.val:=by rw [hf];simp
  have hgcentral : g∈D.centralFaces := by
    rw [←hr]
    exact (D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset i)
  have hgroot : S.site∉g.val := by
    rw [hg]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨S.ne_rim _,S.ne_rim _,S.ne_rim _⟩
  let F : Face D S:=⟨f,hroot⟩
  let G : NonRootFace D S:=⟨g,hgcentral,hgroot⟩
  have hother (j : Fin 2) : other F j∈G.val.val := by
    have hm:=other_mem F j
    change other F j∈f.val at hm
    rw [hf] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact (other_ne F j h).elim
    · change other F j∈g.val
      rw [hg]
      simp [h]
    · change other F j∈g.val
      rw [hg]
      simp [h,n]
  obtain ⟨hFn,hpartner⟩:=root_pair_partner D S F G hother
  let P : PatchFace D S:=⟨F,hFn⟩
  have hpg : (partner D S P).val=g:=congrArg Subtype.val hpartner
  have hxear : earVertex D S P=x := by
    have hx : x∈(partner D S P).val.val:=by rw [hpg,hg];simp [x]
    rw [partner_vertices] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · exfalso
      apply hi
      change VoronoiAdjacent D.center S.site x
      rw [h]
      exact endpoint_neighbor D S P.val 0
    · exfalso
      apply hi
      change VoronoiAdjacent D.center S.site x
      rw [h]
      exact endpoint_neighbor D S P.val 1
    · exact h.symm
  have hidx : earIndex D S hd P=i := D.centralBoundary.vertex.injective
    ((earIndex_eq D S hd P).trans hxear)
  have hinside :
      D.centralBoundary.insideFace ((finRotate D.centralBoundary.size).symm
        (earIndex D S hd P))=(partner D S P).val ∧
      D.centralBoundary.insideFace (earIndex D S hd P)=(partner D S P).val := by
    rw [hidx,hpg]
    exact ⟨hl,hr⟩
  obtain ⟨j,k,hjk,hj,hk⟩:=local_ear_ports D S hz hd P hinside
  have hshort : ShortPatch D S hz P := by
    intro l
    have hcase : l=j ∨ l=k := by fin_cases l <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases hcase with rfl | rfl
    · rw [hj]
      exact hinside.1
    · rw [hk]
      exact hinside.2
  exact ⟨P,hshort,hidx⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
