module

public import DiskCovering.N22.Lower.Classification.ActualBoundaryIncidence
public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists

@[expose] public section

/-!
The link of every actual site is connected, including boundary owners.
Two boundary faces first connect by the finite handshaking argument.  The
actual free-edge theorem then connects every face, and the original Euler
equality rules out splitting any site into two link components.  All graph
vertices, edges and triangles retain their actual Voronoi identities.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def faceAdjacency : SimpleGraph D.Face :=
  DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e∈f.linkTriangle.edges)

theorem boundary_faces_reachable (i : Fin D.B) (f g : D.Face)
    (hf : s(D.boundary.owner ((finRotate D.B).symm i),D.boundary.owner i)∈f.linkTriangle.edges)
    (hg : s(D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈g.linkTriangle.edges) :
    D.faceAdjacency.Reachable f g := by
  let a := D.boundary.owner i
  let e₀ := s(D.boundary.owner ((finRotate D.B).symm i),a)
  let e₁ := s(a,D.boundary.owner (D.boundary.next i))
  let near : Sym2 (Fin D.m) → Prop := fun e => a∈e
  let inc : D.Face → Sym2 (Fin D.m) → Prop := fun h e => e∈h.linkTriangle.edges
  have hcount (e : Sym2 (Fin D.m)) (he : ∃ h,inc h e) :
      (Finset.univ.filter (fun h : D.Face => inc h e)).card=
        if e∈D.ownerBoundaryEdges then 1 else 2 := by
    obtain ⟨x,y⟩ := e
    obtain ⟨h,hh⟩ := he
    have hpair := (h.linkTriangle_edge x y).mp hh
    exact D.actual_pair_incidence x y
      ⟨hpair.1,D.witness h,D.witness_nearest h hpair.2.1,D.witness_nearest h hpair.2.2⟩
  have hboundaryCount (e : Sym2 (Fin D.m)) (he : e∈D.ownerBoundaryEdges) :
      (Finset.univ.filter (fun h : D.Face => inc h e)).card=1 := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    have hex : ∃ h : D.Face,inc h e := ⟨D.boundaryFace j,by
      simpa only [← hj] using D.boundaryFace_edge j⟩
    simpa only [ite_eq_left he] using hcount e hex
  have hboundary (e : Sym2 (Fin D.m)) (he : near e) :
      ((Finset.univ.filter (fun h : D.Face => inc h e)).card=1 ↔ e=e₀ ∨ e=e₁) := by
    constructor
    · intro hc
      have hex : ∃ h : D.Face,inc h e := by
        obtain ⟨h,hh⟩ := Finset.card_pos.mp (by omega :
          0<(Finset.univ.filter (fun h : D.Face => inc h e)).card)
        exact ⟨h,(Finset.mem_filter.mp hh).2⟩
      have hbound : e∈D.ownerBoundaryEdges := by
        by_contra hn
        have hh := hcount e hex
        rw [ite_eq_right hn] at hh
        omega
      have hh := (D.ownerBoundaryEdges_at_owner i e).mp ⟨hbound,he⟩
      simpa only [e₀,e₁,a,or_comm] using hh
    · intro heq
      have hbound := (D.ownerBoundaryEdges_at_owner i e).mpr (by
        simpa only [e₀,e₁,a,or_comm] using heq)
      exact hboundaryCount e hbound.1
  have hlocal := DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence.two_boundary_faces_reachable near inc e₀ e₁ f g
    (by simp [near,e₀,a]) (by simp [near,e₁,a]) hf hg
    (fun h => h.local_edge_card a)
    (by
      intro e he hex
      have hh := hcount e hex
      by_cases hb : e∈D.ownerBoundaryEdges
      · exact Or.inl (by simpa only [ite_eq_left hb] using hh)
      · exact Or.inr (by simpa only [ite_eq_right hb] using hh))
    hboundary (actualLink_unique_face_of_two_edges D.prepared.general_position.no_three)
  have hle : DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph near inc≤D.faceAdjacency := by
    intro x y hxy
    obtain ⟨hne,e,_,hx,hy⟩ := hxy
    exact ⟨hne,e,hx,hy⟩
  exact hlocal.mono hle

theorem actual_faces_connected : D.faceAdjacency.Connected := by
  let zero : Fin D.B := ⟨0,D.boundary.count_pos⟩
  have hstep (i : Fin D.B) :
      D.faceAdjacency.Reachable (D.boundaryFace i) (D.boundaryFace (finRotate D.B i)) := by
    let j := finRotate D.B i
    have hp : (finRotate D.B).symm j=i := (finRotate D.B).symm_apply_apply i
    apply D.boundary_faces_reachable j (D.boundaryFace i) (D.boundaryFace j)
    · rw [hp]
      simpa only [D.boundary_next_eq_rotate] using D.boundaryFace_edge i
    · exact D.boundaryFace_edge j
  have hseq : ∀ k : ℕ,D.faceAdjacency.Reachable (D.boundaryFace zero)
      (D.boundaryFace ((finRotate D.B)^[k] zero)) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using ih.trans (hstep ((finRotate D.B)^[k] zero))
  have hreach (i : Fin D.B) : D.faceAdjacency.Reachable (D.boundaryFace zero) (D.boundaryFace i) := by
    have hi : (finRotate D.B)^[i.val] zero=i := by
      apply Fin.ext
      rw [finRotate_iterate_val]
      simp [zero,Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq i.val
  apply DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph_connected_of_free_edges
    (fun f : D.Face => fun e => e∈f.linkTriangle.edges) (D.boundaryFace zero)
  · exact actualLink_faces_free D.distinct D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
  · intro e f hcount hfe
    obtain ⟨x,y⟩ := e
    have hpair := (f.linkTriangle_edge x y).mp hfe
    have hformula := D.actual_pair_incidence x y
      ⟨hpair.1,D.witness f,D.witness_nearest f hpair.2.1,D.witness_nearest f hpair.2.2⟩
    have hbound : s(x,y)∈D.ownerBoundaryEdges := by
      by_contra hn
      rw [ite_eq_right hn] at hformula
      exact (by decide : (1 : ℕ) ≠ 2) (hcount.symm.trans hformula)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hbound
    have hfe' : s(D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈
        f.linkTriangle.edges := by simpa only [hi] using hfe
    rw [D.boundaryFace_unique i f hfe']
    exact hreach i

theorem actual_vertex_has_face (x : Fin D.m) : ∃ f : D.Face,x∈f.val := by
  have hm : 2≤D.m := by
    have hB := D.thirteen_le_boundary
    have hBm := D.boundary_count_lt_sites
    omega
  let _ : NeZero D.m := ⟨by omega⟩
  let _ : Nontrivial (Fin D.m) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro h
    have hv := congrArg Fin.val h
    change (0:ℕ)=1 at hv
    omega⟩
  have hconnected : (actualLinkSkeleton D.center).Preconnected := by
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact voronoiDualGraph_reachable D.center D.base.normalized a b
  obtain ⟨y,hxy⟩ := hconnected.exists_adj_of_nontrivial x
  obtain ⟨f,hxf,_⟩ := D.actual_edge_has_face hxy
  exact ⟨f,hxf⟩

theorem actual_neighbor_link_connected (v : Fin D.m) :
    ∀ a b,voronoiDualGraph D.center v a → voronoiDualGraph D.center v b →
      (triangleLinkGraph (fun f : D.Face => f.linkTriangle) v).Reachable a b := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.actual_neighbor_link_connected
    (fun f : D.Face => f.linkTriangle) (actualLinkSkeleton D.center) v
  · exact fun f => f.linkTriangle_valid D.prepared.general_position.no_three
  · intro x
    obtain ⟨f,hf⟩ := D.actual_vertex_has_face x
    exact ⟨f,by simpa only [f.linkTriangle_vertices] using hf⟩
  · intro x y hxy
    obtain ⟨f,hx,hy⟩ := D.actual_edge_has_face hxy
    exact ⟨f,by simpa only [f.linkTriangle_vertices] using hx,
      by simpa only [f.linkTriangle_vertices] using hy⟩
  · exact actualLink_faces_free D.distinct D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
  · exact D.actual_faces_connected
  · exact D.actualLink_euler

/-- This is the same activeLink as for an interior site; boundary owners
now receive its connectedness without an additional hypothesis. -/
theorem all_site_activeLink_connected (v : Fin D.m) :
    (activeLink D.center v).Connected := by
  apply activeLinkGraph_connected (faceTriangle (centers:=D.center))
    (siteGraph D.center) (faceTriangle_valid D.normalizedCover) v
  · obtain ⟨f,hvf⟩ := D.actual_vertex_has_face v
    obtain ⟨a,ha,hav,_⟩ := face_exists_third_label f v v
    exact ⟨a,⟨hav.symm,D.witness f,D.witness_nearest f hvf,D.witness_nearest f ha⟩⟩
  · exact D.actual_neighbor_link_connected v

/-- The degree is one at either original boundary neighbor and two at
every other actual neighbor. -/
theorem all_site_activeLink_degree (v : Fin D.m) (a : Neighbor D.center v) :
    (activeLink D.center v).degree a=
      if s(v,a.val)∈D.ownerBoundaryEdges then 1 else 2 := by
  calc
    _ = (triangleLinkGraph (faceTriangle (centers:=D.center)) v).degree a.val :=
      activeLinkGraph_degree (faceTriangle (centers:=D.center)) (siteGraph D.center)
        (faceTriangle_valid D.normalizedCover) v a
    _ = (D.pairFaces v a.val).card := by
      simpa only [faceTriangle_vertices,pairFaces] using
        triangleLink_degree (faceTriangle (centers:=D.center)) (siteGraph D.center)
          v a.val a.property.1 (faceTriangle_valid D.normalizedCover) faceTriangle_unique
    _ = _ := by
      have hh := D.actual_pair_incidence v a.val a.property
      have heq : Finset.univ.filter (fun f : D.Face => s(v,a.val)∈f.linkTriangle.edges)=
          D.pairFaces v a.val := by
        ext f
        simp [pairFaces,DiskCovering.N22.Lower.Classification.ActualFace.linkTriangle_edge,a.property.1]
      rwa [heq] at hh

def previousOwnerNeighbor (i : Fin D.B) : Neighbor D.center (D.boundary.owner i) := by
  let j := (finRotate D.B).symm i
  have hj : D.boundary.next j=i := by
    rw [D.boundary_next_eq_rotate]
    exact (finRotate D.B).apply_symm_apply i
  refine ⟨D.boundary.owner j,?_,D.boundary.switch j,?_,?_⟩
  · have h := D.boundary.neighbor_labels_ne (le_trans (by decide) (show 13 ≤ D.boundary.count from D.thirteen_le_boundary)) j
    simpa only [hj] using h.symm
  · simpa only [hj] using (D.boundary.switch_cells j).2
  · exact (D.boundary.switch_cells j).1

def nextOwnerNeighbor (i : Fin D.B) : Neighbor D.center (D.boundary.owner i) :=
  ⟨D.boundary.owner (D.boundary.next i),
    D.boundary.neighbor_labels_ne (le_trans (by decide) (show 13 ≤ D.boundary.count from D.thirteen_le_boundary)) i,
    D.boundary.switch i,(D.boundary.switch_cells i).1,(D.boundary.switch_cells i).2⟩

theorem owner_link_endpoints_ne (i : Fin D.B) :
    D.previousOwnerNeighbor i≠D.nextOwnerNeighbor i := by
  intro he
  have hv : D.boundary.owner ((finRotate D.B).symm i)=D.boundary.owner (D.boundary.next i) :=
    congrArg Subtype.val he
  have hi := D.owner_injective hv
  have hn : D.boundary.next ((finRotate D.B).symm i)=i := by
    rw [D.boundary_next_eq_rotate]
    exact (finRotate D.B).apply_symm_apply i
  rw [hi] at hn
  exact D.boundary.next_next_ne_self (le_trans (by decide) (show 13 ≤ D.boundary.count from D.thirteen_le_boundary)) i hn

theorem owner_link_boundary_neighbor_iff (i : Fin D.B)
    (a : Neighbor D.center (D.boundary.owner i)) :
    s(D.boundary.owner i,a.val)∈D.ownerBoundaryEdges ↔
      a=D.previousOwnerNeighbor i ∨ a=D.nextOwnerNeighbor i := by
  constructor
  · intro h
    have hh := (D.ownerBoundaryEdges_at_owner i s(D.boundary.owner i,a.val)).mp ⟨h,by simp⟩
    rcases hh with hh | hh
    · rcases Sym2.eq_iff.mp hh with ⟨_,hval⟩ | ⟨_,hval⟩
      · exact Or.inr (Subtype.ext hval)
      · exact (a.property.1 hval.symm).elim
    · rcases Sym2.eq_iff.mp hh with ⟨_,hval⟩ | ⟨_,hval⟩
      · exact (a.property.1 hval.symm).elim
      · exact Or.inl (Subtype.ext hval)
  · rintro (rfl | rfl)
    · exact ((D.ownerBoundaryEdges_at_owner i _).mpr
        (Or.inr (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)))).1
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- A literal path through all and only the original owner neighbors.
Its consecutive pairs are exactly the actual incident faces. -/
theorem exists_ordered_boundary_link (i : Fin D.B) :
    ∃ xs : List (Neighbor D.center (D.boundary.owner i)),xs.Nodup ∧ 2≤xs.length ∧
      xs.head?=some (D.previousOwnerNeighbor i) ∧
      xs.getLast?=some (D.nextOwnerNeighbor i) ∧ (∀ x,x∈xs) ∧
      (∀ x y,(activeLink D.center (D.boundary.owner i)).Adj x y ↔
        s(x,y)∈(xs.zip xs.tail).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : D.Face => D.boundary.owner i∈f.val)).image Subtype.val =
        ((xs.zip xs.tail).map
          (fun ab => ({D.boundary.owner i,ab.1.val,ab.2.val}:Finset (Fin D.m)))).toFinset := by
  have hdegree (a : Neighbor D.center (D.boundary.owner i)) :
      (activeLink D.center (D.boundary.owner i)).degree a=
        if a=D.previousOwnerNeighbor i ∨ a=D.nextOwnerNeighbor i then 1 else 2 := by
    simp only [D.all_site_activeLink_degree,D.owner_link_boundary_neighbor_iff]
  obtain ⟨xs,hn,hl,hfirst,hlast,hall,hedges⟩ :=
    DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees
      (activeLink D.center (D.boundary.owner i))
      (D.previousOwnerNeighbor i) (D.nextOwnerNeighbor i) (D.owner_link_endpoints_ne i)
      (D.all_site_activeLink_connected _)
      (by simp [hdegree]) (by simp [hdegree])
      (by intro x hxa hxb; simp [hdegree,hxa,hxb])
  refine ⟨xs,hn,hl,hfirst,hlast,hall,hedges,?_⟩
  have hf := incident_faces_eq_link_pairs (faceTriangle (centers:=D.center))
    (siteGraph D.center) (D.boundary.owner i) (faceTriangle_valid D.normalizedCover)
    (xs.zip xs.tail) hedges
  simp only [Finset.ext_iff,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,faceTriangle_vertices] at hf ⊢
  exact hf

end StrictVoronoiCover


end
end DiskCovering.N22.Lower.Classification
