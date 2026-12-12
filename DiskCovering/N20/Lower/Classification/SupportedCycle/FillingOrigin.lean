module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.FaceRegion
public import DiskCovering.N20.Lower.Classification.SupportedCycle.CycleFilling
public import DiskCovering.N20.Lower.Classification.SupportedCycle.OriginBudget

@[expose] public section

/-! The uniquely selected III filling contains an actual face at the
origin. Its own common witness supplies an origin-serving vertex, so in
the short case the one omitted inner label belongs to this same filling.
Consequently the filling uses every actual inner label. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
open Geometry.Basic (blend common_witness_covers length length_le_of_sq_le sqNorm vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

theorem filling_boundary_avoids_origin (hRU : R ≤ radiusUpper)
    (e : Fin D.prepared.m × Fin D.prepared.m) (he : e ∈ actualDirectedBoundary E.filling)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.prepared.center e.1) (D.prepared.center e.2) ≠ (0,0) := by
  rcases E.filling_oriented_boundary with h | h
  · rw [h] at he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact E.edge_avoids_origin hRU i (t := t) ht0 ht1
  · rw [h] at he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    have hswap : blend t (E.point (E.next i)) (E.point i)=
        blend (1-t) (E.point i) (E.point (E.next i)) := by
      ext <;> dsimp [blend] <;> ring
    rw [hswap]
    exact E.edge_avoids_origin hRU i (t := 1-t) (by linarith) (by linarith)

theorem filling_sideAngle_nonzero :
    sideAngle D.prepared.toPreparedCover E.filling (0,0) ≠ 0 := by
  classical
  have hf : Function.Injective (fun i : Fin E.k => (E.vertex i,E.vertex (E.next i))) := by
    intro i j h
    exact E.cycle.vertex_injective (congrArg Prod.fst h)
  have hr : Function.Injective (fun i : Fin E.k => (E.vertex (E.next i),E.vertex i)) := by
    intro i j h
    exact E.cycle.vertex_injective (congrArg Prod.snd h)
  rcases E.filling_oriented_boundary with h | h
  · unfold sideAngle
    rw [h,Finset.sum_image hf.injOn]
    simpa [atPoint,vsub] using E.nonzero_angle
  · unfold sideAngle
    rw [h,Finset.sum_image hr.injOn]
    have hsum : (∑ i : Fin E.k, atPoint (E.point (E.next i)) (E.point i) (0,0)) =
        ∑ i : Fin E.k, -atPoint (E.point i) (E.point (E.next i)) (0,0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact atPoint_swap _ _ _
    change (∑ i : Fin E.k, atPoint (E.point (E.next i)) (E.point i) (0,0)) ≠ 0
    rw [hsum,Finset.sum_neg_distrib]
    apply neg_ne_zero.mpr
    simpa [atPoint,vsub] using E.nonzero_angle

theorem filling_origin_face (hRU : R ≤ radiusUpper) :
    ∃ f ∈ E.filling,(0,0) ∈ faceRegion f :=
  exists_face_of_sideAngle_ne_zero D.prepared.toPreparedCover E.filling (0,0)
    (E.filling_boundary_avoids_origin hRU) E.filling_sideAngle_nonzero

def fillingVertices : Finset (Fin D.prepared.m) :=
  E.filling.biUnion Subtype.val

theorem mem_fillingVertices {v : Fin D.prepared.m} :
    v ∈ E.fillingVertices ↔ ∃ f ∈ E.filling,v ∈ f.val := Finset.mem_biUnion

theorem fillingVertices_inner (hRU : R ≤ radiusUpper) :
    E.fillingVertices ⊆ interiorSites D.prepared.center := by
  intro v hv
  obtain ⟨f,hf,hvf⟩ := E.mem_fillingVertices.mp hv
  exact mem_interiorSites.mpr (E.filling_all_inner hRU hf v hvf)

theorem cycle_vertex_in_filling (i : Fin E.k) : E.vertex i ∈ E.fillingVertices := by
  classical
  by_contra hnot
  have hno : ∀ f ∈ E.filling,E.vertex i ∉ f.val := by
    intro f hf hv
    exact hnot (E.mem_fillingVertices.mpr ⟨f,hf,hv⟩)
  let e := E.chainEdge i
  have hzero : (∑ f ∈ E.filling,actualEdgeFaceBoundary f e)=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hn : e.val ∉ f.linkTriangle.edges := by
      intro he
      have hpair := (f.linkTriangle_edge (E.vertex i) (E.vertex (E.next i))).1 he
      exact hno f hf hpair.2.1
    simp [actualEdgeFaceBoundary,hn]
  rw [E.filling_boundary_apply] at hzero
  exact ((E.chain_nonzero_iff e).2 ⟨i,rfl⟩) hzero

/-- The witness belongs to the selected actual face; the point covering
zero is therefore one of that same face's original site labels. -/
theorem filling_origin_owner (hRU : R ≤ radiusUpper) :
    ∃ o ∈ E.fillingVertices,length (D.prepared.center o) ≤ D.workingRadius := by
  obtain ⟨f,hf,w,hw,hs,hx,hy⟩ := E.filling_origin_face hRU
  let label : Fin 3 → Fin D.prepared.m := ![f.labels 0,f.positiveSecond,f.positiveThird]
  have hlabel (j : Fin 3) : label j ∈ f.val := by
    have h := f.positive_labels
    fin_cases j
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  have hrod (j : Fin 3) : sqDist f.witness (D.prepared.center (label j)) ≤
      D.workingRadius^2 := D.prepared.toPreparedCover.faceWitness_rods f (hlabel j)
  obtain ⟨j,_,hj⟩ := common_witness_covers Finset.univ w
    (fun j => D.prepared.center (label j)) f.witness (0,0) D.workingRadius
    (fun j _ => hw j) hs hx hy (fun j _ => hrod j)
  refine ⟨label j,E.mem_fillingVertices.mpr ⟨f,hf,hlabel j⟩,?_⟩
  apply length_le_of_sq_le D.workingRadius_pos.le
  simpa [sqNorm,sqDist] using hj

/-- All original inner labels occur in the one selected filling. In the
short cases its extra label is the actual origin-serving label above. -/
theorem fillingVertices_eq_inner (hRU : R ≤ radiusUpper) :
    E.fillingVertices=interiorSites D.prepared.center := by
  classical
  let V : Finset (Fin D.prepared.m) := Finset.univ.image E.vertex
  have hV : V ⊆ E.fillingVertices := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact E.cycle_vertex_in_filling i
  have hVcard : V.card=E.k := by
    simp only [V,Finset.card_image_of_injective _ E.cycle.vertex_injective,
      Finset.card_univ,Fintype.card_fin]
  have hlarge : E.k ≤ E.fillingVertices.card := by
    have h := Finset.card_le_card hV
    rwa [hVcard] at h
  have hextra (hexcluded : ∀ i : Fin E.k,radiusUpper < length (E.point i)) :
      E.k+1 ≤ E.fillingVertices.card := by
    obtain ⟨o,ho,hlen⟩ := E.filling_origin_owner hRU
    have honot : o ∉ V := by
      intro hv
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
      have hnear := hexcluded i
      change radiusUpper < length (D.prepared.center (E.vertex i)) at hnear
      rw [hi] at hnear
      have hsmall := D.below_ceiling.trans_le hRU
      linarith
    have hsub : insert o V ⊆ E.fillingVertices := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ho
      · exact hV hv
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem honot,hVcard] at hc
    omega
  apply Finset.eq_of_subset_of_card_le (E.fillingVertices_inner hRU)
  obtain ⟨_,hcases⟩ := E.count_twenty hRU
  rcases hcases with h | h | h | h | h
  · omega
  · have h' := hextra (E.origin_excluded_short12 hRU h.1 h.2.2.1)
    omega
  · omega
  · have h' := hextra (E.origin_excluded_short13 hRU h.1 h.2.2.1)
    omega
  · omega

theorem filling_boundary_forward (hRU : R ≤ radiusUpper) :
    actualDirectedBoundary E.filling=
      Finset.univ.image (fun i : Fin E.k => (E.vertex i,E.vertex (E.next i))) := by
  classical
  rcases E.filling_oriented_boundary with h | h
  · exact h
  · exfalso
    let i : Fin E.k := ⟨0,by have := E.k_lower; omega⟩
    have hreverse : (E.vertex (E.next i),E.vertex i) ∈ actualDirectedBoundary E.filling := by
      rw [h]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hreverse).1
    have hfinner : f ∈ innerFaces D.prepared.center :=
      mem_innerFaces.mpr (fun i hi =>
        mem_interiorSites.mpr (E.filling_all_inner hRU hf i hi))
    have hall : (E.vertex (E.next i),E.vertex i) ∈
        actualDirectedEdges (innerFaces D.prepared.center) :=
      Finset.mem_biUnion.mpr ⟨f,hfinner,hfe⟩
    exact (Finset.mem_filter.mp (E.cycle.edge_mem i)).2 hall

private theorem other_label (f : ActualFace D.prepared.center) (v : Fin D.prepared.m) :
    ∃ a,a ∈ f.val ∧ a ≠ v := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by rw [f.card]; decide)
  by_cases h : a=v
  · exact ⟨b,hb,by intro hb'; exact hab (h.trans hb'.symm)⟩
  · exact ⟨a,ha,h⟩

/-- At an omitted cycle label there is no mod-two boundary edge. Link
connectivity therefore puts EVERY incident real face in the same filling. -/
theorem off_cycle_faces_in_filling (hRU : R ≤ radiusUpper)
    (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center)
    (hoff : ∀ i : Fin E.k,E.vertex i ≠ v)
    (g : ActualFace D.prepared.center) (hvg : v ∈ g.val) : g ∈ E.filling := by
  classical
  have hvfill : v ∈ E.fillingVertices := by rw [E.fillingVertices_eq_inner hRU]; exact hv
  obtain ⟨f,hf,hvf⟩ := E.mem_fillingVertices.mp hvfill
  obtain ⟨a,ha,hav⟩ := other_label f v
  obtain ⟨b,hb,hbv⟩ := other_label g v
  have hzero (e : ActualEdge D.prepared.center) (he : v ∈ e.val) : E.chain e=0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := (E.chain_nonzero_iff e).1 hn
    rw [hi,Sym2.mem_iff] at he
    rcases he with he | he
    · exact hoff i he.symm
    · exact hoff (E.next i) he.symm
  have hadj {h : ActualFace D.prepared.center} {a : Fin D.prepared.m}
      (hav : a ≠ v) (hvh : v ∈ h.val) (hah : a ∈ h.val) :
      (actualLinkSkeleton D.prepared.center).Adj v a :=
    ⟨hav.symm,h.witness,h.witness_mem D.prepared.general_position.no_three v hvh,
      h.witness_mem D.prepared.general_position.no_three a hah⟩
  let M := D.boundaryModel hRU
  have hpath := M.actualLink_connected D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    v a b (hadj hav hvf ha) (hadj hbv hvg hb)
  have heq := filling_coeff_eq_along_link D.prepared.toPreparedCover E.fillingCoeff E.chain
    E.fillingCoeff_boundary v hzero hpath f g hav hbv hvf ha hvg hb
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have hfcoeff := (Finset.mem_filter.mp hf).2
  rwa [← heq]

theorem off_cycle_no_outer_neighbor (hRU : R ≤ radiusUpper)
    (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center)
    (hoff : ∀ i : Fin E.k,E.vertex i ≠ v)
    (b : Fin D.prepared.m) (hadj : VoronoiAdjacent D.prepared.center v b) :
    b ∉ unitBoundaryCells D.prepared.center := by
  let M := D.boundaryModel hRU
  obtain ⟨f,hvf,hbf⟩ := M.actualLink_edge_has_face D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three v b hadj
  rw [f.linkTriangle_vertices] at hvf hbf
  exact E.filling_all_inner hRU (E.off_cycle_faces_in_filling hRU v hv hoff f hvf) b hbf

def fillingNeighbors (v : Fin D.prepared.m) : Finset (Fin D.prepared.m) := by
  classical
  exact Finset.univ.filter (fun b => v ≠ b ∧ ∃ f ∈ E.filling,v ∈ f.val ∧ b ∈ f.val)

theorem off_cycle_neighbors_eq (hRU : R ≤ radiusUpper)
    (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center)
    (hoff : ∀ i : Fin E.k,E.vertex i ≠ v) :
    E.fillingNeighbors v=Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.prepared.center v := by
  classical
  ext b
  simp only [fillingNeighbors,Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hvb,f,hf,hvf,hbf⟩
    exact ⟨hvb,f.witness,f.witness_mem D.prepared.general_position.no_three v hvf,
      f.witness_mem D.prepared.general_position.no_three b hbf⟩
  · intro hadj
    let M := D.boundaryModel hRU
    obtain ⟨f,hvf,hbf⟩ := M.actualLink_edge_has_face D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three v b hadj
    rw [f.linkTriangle_vertices] at hvf hbf
    exact ⟨hadj.1,f,E.off_cycle_faces_in_filling hRU v hv hoff f hvf,hvf,hbf⟩

theorem off_cycle_degree_ge_four (hRU : R ≤ radiusUpper)
    (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center)
    (hoff : ∀ i : Fin E.k,E.vertex i ≠ v) : 4 ≤ (E.fillingNeighbors v).card := by
  rw [E.off_cycle_neighbors_eq hRU v hv hoff]
  exact D.inner_degree (mem_interiorSites.mp hv)

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
