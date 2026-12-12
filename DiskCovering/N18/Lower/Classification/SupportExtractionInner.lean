module

public import DiskCovering.N18.Lower.Classification.SupportExtraction
public import DiskCovering.N18.Lower.Classification.InnerDiskSaturation

@[expose] public section

/-!
The selected supported circle fills the entire actual inner disk.

The only additional vertex in the two deep branches is obtained from the
same selected origin face.  The F/J inequalities exclude that vertex from
the circle.  Counting therefore places every original inner site in the
selected filling.  Free-edge connectivity and the II projection argument
then recover every actual II edge and every actual III face.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length sqNorm)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def InnerCycle.vertices (C : InnerCycle P) : Finset (Vertex P) :=
  Finset.univ.image C.vertex

theorem InnerCycle.vertex_mem (C : InnerCycle P) (i : Fin C.length) :
    C.vertex i ∈ C.vertices P := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem InnerCycle.vertices_card (C : InnerCycle P) :
    (C.vertices P).card=C.length := by
  simpa only [InnerCycle.vertices,Finset.card_univ,Fintype.card_fin] using
    Finset.card_image_of_injective Finset.univ C.vertex_injective

theorem InnerCycle.vertices_inner (C : InnerCycle P) : C.vertices P ⊆ P.innerSites := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  have h := (innerBoundary_endpoints P _ (C.edge_mem i)).1
  simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,h]

theorem InnerCycle.edge_injective (C : InnerCycle P) :
    Function.Injective (C.edge P) := by
  intro i j hij
  have hpair : s(C.vertex i,C.vertex (finRotate C.length i)) =
      s(C.vertex j,C.vertex (finRotate C.length j)) := congrArg Subtype.val hij
  rcases Sym2.eq_iff.mp hpair with ⟨hfirst,hsecond⟩ | ⟨hfirst,hsecond⟩
  · exact C.vertex_injective hfirst
  · have hreverse :
        (C.vertex i,C.vertex (finRotate C.length i)).swap ∈ innerBoundary P := by
      change (C.vertex (finRotate C.length i),C.vertex i) ∈ innerBoundary P
      rw [hsecond,hfirst]
      exact C.edge_mem j
    exact False.elim (innerBoundary_no_reverse P _ (C.edge_mem i) hreverse)

theorem InnerCycle.chain_edge (C : InnerCycle P) (i : Fin C.length) :
    C.chain P (C.edge P i)=1 := by
  rw [InnerCycle.chain,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [edgeUnit]
  · intro j _ hji
    have hne : C.edge P i≠C.edge P j := by
      intro h
      exact hji ((C.edge_injective P) h).symm
    simp [edgeUnit,hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem InnerCycle.chain_nonzero_iff (C : InnerCycle P) (e : Edge P) :
    C.chain P e≠0 ↔ ∃ i : Fin C.length,
      e.val=s(C.vertex i,C.vertex (finRotate C.length i)) := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := C.chain_supported P e he
    exact ⟨i,rfl⟩
  · rintro ⟨i,hi⟩
    have he : e=C.edge P i := Subtype.ext hi
    rw [he,C.chain_edge P]
    norm_num

theorem InnerCycle.chain_supportedOn (C : InnerCycle P) :
    SupportedOn P (C.chain P) (C.vertices P) := by
  intro e he v hv
  obtain ⟨i,rfl⟩ := C.chain_supported P e he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact C.vertex_mem P i
  · exact C.vertex_mem P (finRotate C.length i)

namespace SupportedExtraction

variable (S : SupportedExtraction P)

/-- A nonzero boundary coefficient is incident to a genuinely selected
actual face.  This fact is used before any saturation conclusion. -/
theorem chain_retained (e : Edge P) (he : S.circle.chain P e≠0) :
    retainedEdge P S.coeff e := by
  by_contra hnone
  apply he
  rw [← S.fill_eq]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hfe : incident P f e.val
  · have hfzero : S.coeff f=0 := by
      by_contra hf
      exact hnone ⟨f,hf,hfe⟩
    simp [hfzero]
  · simp [faceBoundary,hfe]

theorem circle_adj (i : Fin S.circle.length) :
    (selectedGraph P S.coeff).Adj (S.circle.vertex i)
      (S.circle.vertex (finRotate S.circle.length i)) := by
  have hchain : S.circle.chain P (S.circle.edge P i)≠0 := by
    rw [S.circle.chain_edge P]
    norm_num
  obtain ⟨f,hf,hfe⟩ := S.chain_retained P _ hchain
  have hm := (pair_incident_iff P f (S.circle.vertex i)
    (S.circle.vertex (finRotate S.circle.length i))).1 hfe
  exact ⟨hm.1,f,hf,hm.2.1,hm.2.2⟩

theorem circle_vertex_selected (i : Fin S.circle.length) :
    S.circle.vertex i ∈ fillingVertices (fun f : Face P => f.val) S.coeff := by
  obtain ⟨_,f,hf,hi,_⟩ := S.circle_adj P i
  exact (mem_fillingVertices _ _ _).2 ⟨f,hf,hi⟩

theorem circle_reachable (i j : Fin S.circle.length) :
    (selectedGraph P S.coeff).Reachable (S.circle.vertex i) (S.circle.vertex j) := by
  obtain ⟨n,hn⟩ := (S.toSupportedCircle P).connected i j
  change (finRotate S.circle.length : Fin S.circle.length → Fin S.circle.length)^[n] i=j at hn
  have hpath (t : Nat) : (selectedGraph P S.coeff).Reachable (S.circle.vertex i)
      (S.circle.vertex ((finRotate S.circle.length : Fin S.circle.length →
        Fin S.circle.length)^[t] i)) := by
    induction t with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (SimpleGraph.Adj.reachable (S.circle_adj P _))
  simpa only [hn] using hpath n

/-- Following the selected simple circle supplies the root condition of
the finite free-edge connectivity theorem. -/
theorem filling_reachable (i : Fin S.circle.length) :
    ∀ v ∈ fillingVertices (fun f : Face P => f.val) S.coeff,
      (selectedGraph P S.coeff).Reachable (S.circle.vertex i) v := by
  apply filling_skeleton_reachable P S.coeff (S.circle.chain P) S.fill_eq
    (S.circle.vertex i)
  intro e he
  obtain ⟨j,rfl⟩ := S.circle.chain_supported P e he
  have hends := edge_endpoints P (S.circle.edge P j)
  rcases Sym2.eq_iff.mp hends with ⟨hs,_⟩ | ⟨hs,_⟩
  · rw [hs]
    exact S.circle_reachable P i j
  · rw [hs]
    exact S.circle_reachable P i (finRotate S.circle.length j)

theorem fillingVertices_subset_inner :
    fillingVertices (fun f : Face P => f.val) S.coeff ⊆ P.innerSites := by
  intro v hv
  obtain ⟨f,hf,hvf⟩ := (mem_fillingVertices _ _ _).1 hv
  exact III_vertex_inner P f (S.onlyIII f hf) v hvf

/-- Retain membership in the very selected origin face, rather than only
the weaker assertion that some original disk covers zero. -/
theorem selected_origin_site : ∃ v : Vertex P,
    v∈S.origin.face.val ∧ sqNorm (P.diagram.center v)≤P.rho^2 := by
  exact DiskCovering.N18.Lower.Classification.Origin.vertex_covers_origin S.origin.face.val P.diagram.center
    S.origin.weight (P.facePoint S.origin.face) P.rho S.origin.nonnegative
    S.origin.mass S.origin.barycenter_x S.origin.barycenter_y
    (fun v hv => P.face_rods S.origin.face hv)

private theorem small_circle_exclusion {k : Nat} (C : SupportedCircle P k)
    (hRay : C.RayCover)
    (hsmall : (P.boundary.count=11 ∧ k=6) ∨ (P.boundary.count=12 ∧ k=5)) :
    ∀ i, P.rho^2<sqNorm (P.diagram.center (C.vertex i)) := by
  rcases hsmall with ⟨hB,hk⟩ | ⟨hB,hk⟩
  · subst k
    exact six_circle_no_origin C hB (C.guards_injective_six hRay hB rfl)
  · subst k
    exact five_circle_no_origin C hB (C.guards_injective_five hRay hB rfl)

theorem inner_count_alternatives :
    P.innerSites.card=S.circle.length ∨
      (P.innerSites.card=S.circle.length+1 ∧
       ((P.boundary.count=11 ∧ S.circle.length=6) ∨
        (P.boundary.count=12 ∧ S.circle.length=5))) := by
  have h := (S.actual_eighteen P).2
  rcases h with h | h | h | h | h <;> omega

theorem deep_circle_no_origin
    (hdeep : P.innerSites.card=S.circle.length+1) :
    ∀ i, P.rho^2<sqNorm (P.diagram.center (S.circle.vertex i)) := by
  have hsmall : (P.boundary.count=11 ∧ S.circle.length=6) ∨
      (P.boundary.count=12 ∧ S.circle.length=5) := by
    rcases S.inner_count_alternatives P with h | ⟨_,h⟩
    · omega
    · exact h
  exact small_circle_exclusion P (S.toSupportedCircle P)
    (S.toSupportedCircle_rayCover P) hsmall

/-- In the no-deep branches the circle already exhausts the inner sites.
In the deep branches the selected origin face supplies the unique missing
site; the same-origin F/J exclusion proves it is missing from the circle. -/
theorem all_inner_selected : ∀ v∈P.innerSites,
    v∈fillingVertices (fun f : Face P => f.val) S.coeff := by
  have hcsub := S.circle.vertices_inner P
  have hccard := S.circle.vertices_card P
  have hcselected : S.circle.vertices P ⊆
      fillingVertices (fun f : Face P => f.val) S.coeff := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact S.circle_vertex_selected P i
  rcases S.inner_count_alternatives P with hsame | ⟨hdeep,hsmall⟩
  · have heq : S.circle.vertices P=P.innerSites :=
      Finset.eq_of_subset_of_card_le hcsub (by omega)
    intro v hv
    exact hcselected (heq.symm ▸ hv)
  · obtain ⟨z,hzface,hzorigin⟩ := S.selected_origin_site P
    have hzinner : z∈P.innerSites := S.origin.inner z hzface
    have hzselected : z∈fillingVertices (fun f : Face P => f.val) S.coeff :=
      (mem_fillingVertices _ _ _).2 ⟨S.origin.face,S.origin_selected,hzface⟩
    have hznot : z∉S.circle.vertices P := by
      intro hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (not_lt_of_ge hzorigin) (S.deep_circle_no_origin P hdeep i)
    have hinsert : insert z (S.circle.vertices P) ⊆ P.innerSites := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hzinner
      · exact hcsub hv
    have hcard : (insert z (S.circle.vertices P)).card=P.innerSites.card := by
      rw [Finset.card_insert_of_notMem hznot,hccard,hdeep]
    have heq : insert z (S.circle.vertices P)=P.innerSites :=
      Finset.eq_of_subset_of_card_le hinsert hcard.ge
    intro v hv
    rw [← heq] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hzselected
    · exact hcselected hv

theorem fillingVertices_eq_inner :
    fillingVertices (fun f : Face P => f.val) S.coeff=P.innerSites := by
  apply Finset.ext
  intro v
  exact ⟨fun hv => S.fillingVertices_subset_inner P hv,S.all_inner_selected P v⟩

theorem selected_connected : ∀ u∈P.innerSites, ∀ v∈P.innerSites,
    (selectedGraph P S.coeff).Reachable u v := by
  intro u hu v hv
  let i : Fin S.circle.length := ⟨0,S.circle.length_pos⟩
  exact (S.filling_reachable P i u (S.all_inner_selected P u hu)).symm.trans
    (S.filling_reachable P i v (S.all_inner_selected P v hv))

theorem chain_has_actual_support : ∀ e : Edge P, S.circle.chain P e≠0 →
    ∃ f : Face P, incident P f e.val ∧ ¬III P f := by
  intro e he
  obtain ⟨i,rfl⟩ := S.circle.chain_supported P e he
  let q := S.support P i
  have hne := innerBoundary_ne P _ (S.circle.edge_mem i)
  refine ⟨q.face,(pair_incident_iff P q.face _ _).2
    ⟨hne,q.first_mem,q.second_mem⟩,?_⟩
  intro hIII
  exact Finset.disjoint_left.mp hIII q.owner_mem
    ((P.boundary.owner_range _).2 ⟨q.guard,rfl⟩)

theorem all_II_edges_retained : ∀ e : Edge P,
    (∀ v, v∈e.val → v∈P.innerSites) → retainedEdge P S.coeff e :=
  DiskCovering.N18.Lower.Classification.ActualDisk.all_II_edges_retained P S.coeff (S.circle.chain P) S.fill_eq
    (S.circle.chain_II P) (S.chain_has_actual_support P) (S.selected_connected P)

theorem all_III_faces_selected : ∀ f : Face P, III P f → S.coeff f≠0 :=
  DiskCovering.N18.Lower.Classification.ActualDisk.all_III_faces_selected P S.coeff (S.circle.chain P) S.fill_eq
    (S.circle.chain_II P) (S.chain_has_actual_support P) (S.selected_connected P)

theorem coeff_nonzero_iff (f : Face P) : S.coeff f≠0 ↔ III P f :=
  ⟨S.onlyIII f,S.all_III_faces_selected P f⟩

theorem coeff_indicator (f : Face P) : S.coeff f=if III P f then 1 else 0 := by
  by_cases hf : III P f
  · rw [ite_eq_left hf]
    have hn := S.all_III_faces_selected P f hf
    have hx : S.coeff f=0 ∨ S.coeff f=1 := by
      generalize S.coeff f=x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact hx.resolve_left hn
  · rw [ite_eq_right hf]
    by_contra hn
    exact hf (S.onlyIII f hn)

theorem deep_no_outer_neighbor (v : Vertex P) (hv : v∈P.innerSites)
    (hcircle : v∉S.circle.vertices P) :
    ∀ a∈P.diagram.toPreparedCover.boundaryOwners, ¬(graph P).Adj v a :=
  ii_filling_no_outer_neighbor P S.coeff (S.circle.chain P) S.fill_eq
    (S.circle.chain_II P) (S.circle.vertices P) (S.circle.chain_supportedOn P)
    v hcircle (S.all_inner_selected P v hv)

theorem unique_deep_origin (hdeep : P.innerSites.card=S.circle.length+1) :
    ∃! v : Vertex P, sqNorm (P.diagram.center v)≤P.rho^2 := by
  apply P.unique_actual_origin_site (S.toSupportedCircle P) S.origin
  · change (P.innerSites \ S.circle.vertices P).card≤1
    rw [Finset.card_sdiff_of_subset (S.circle.vertices_inner P),
      S.circle.vertices_card P,hdeep]
    omega
  · exact S.deep_circle_no_origin P hdeep

def innerIncident (_S : SupportedExtraction P) (e : Edge P) : Finset (Face P) :=
  Finset.univ.filter (fun f => III P f ∧ incident P f e.val)

theorem innerIncident_card_le_two (e : Edge P) : (S.innerIncident P e).card≤2 := by
  calc
    (S.innerIncident P e).card ≤ (incidentFaces (incident P) e.val).card := by
      apply Finset.card_le_card
      intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2.2⟩
    _ ≤ 2 := incident_card_le_two P e.val

theorem innerIncident_cast_chain (e : Edge P) :
    ((S.innerIncident P e).card : ZMod 2)=S.circle.chain P e := by
  have hraw : rawBoundary P S.coeff e.val=((S.innerIncident P e).card : ZMod 2) := by
    unfold rawBoundary DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary
    simp_rw [S.coeff_indicator P]
    calc
      _ = ∑ f ∈ S.innerIncident P e, (1 : ZMod 2) := by
        rw [innerIncident,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hi : incident P f e.val <;> by_cases hIII : III P f <;>
          simp [hi,hIII]
      _ = _ := by simp
  have h := congrFun (rawBoundary_eq_lift P S.coeff (S.circle.chain P) S.fill_eq) e.val
  simpa only [hraw,liftChain,dite_eq_left e.property] using h

/-- This is the exact boundary incidence statement consumed by the finite
inner-disk classifier.  Every face in the count is an original actual face. -/
theorem inner_boundary_exact (e : Edge P) :
    (Finset.univ.filter (fun f : Face P => III P f ∧ incident P f e.val)).card =
      if (∃ i : Fin S.circle.length,
        e.val=s(S.circle.vertex i,S.circle.vertex (finRotate S.circle.length i))) then 1
      else if (∀ v, v∈e.val → v∈P.innerSites) then 2 else 0 := by
  change (S.innerIncident P e).card = _
  have hle := S.innerIncident_card_le_two P e
  have hcast := S.innerIncident_cast_chain P e
  by_cases hc : ∃ i : Fin S.circle.length,
      e.val=s(S.circle.vertex i,S.circle.vertex (finRotate S.circle.length i))
  · rw [ite_eq_left hc]
    have hnonzero := (S.circle.chain_nonzero_iff P e).2 hc
    have hn0 : (S.innerIncident P e).card≠0 := by
      intro hzero
      rw [hzero] at hcast
      exact hnonzero (by simpa using hcast.symm)
    have hn2 : (S.innerIncident P e).card≠2 := by
      intro htwo
      rw [htwo] at hcast
      have hz : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [hz] at hcast
      exact hnonzero hcast.symm
    omega
  · rw [ite_eq_right hc]
    have hzero : S.circle.chain P e=0 := by
      by_contra hn
      exact hc ((S.circle.chain_nonzero_iff P e).1 hn)
    by_cases hII : ∀ v, v∈e.val → v∈P.innerSites
    · rw [ite_eq_left hII]
      obtain ⟨f,hf,hfe⟩ := S.all_II_edges_retained P e hII
      have hpositive : 0<(S.innerIncident P e).card := Finset.card_pos.mpr
        ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,S.onlyIII f hf,hfe⟩⟩
      have hn1 : (S.innerIncident P e).card≠1 := by
        intro hone
        rw [hone,hzero] at hcast
        norm_num at hcast
      omega
    · rw [ite_eq_right hII]
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨f, hf⟩
      obtain ⟨hIII,hfe⟩ := (Finset.mem_filter.mp hf).2
      exact hII (retained_edge_inner P S.coeff S.onlyIII e
        ⟨f,S.all_III_faces_selected P f hIII,hfe⟩)

end SupportedExtraction

end
end DiskCovering.N18.Lower.Classification.ActualDisk
