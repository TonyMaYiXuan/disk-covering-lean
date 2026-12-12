module

public import DiskCovering.N18.Lower.Classification.ActualMixedCycle

@[expose] public section

/-!
The BII faces are exactly the complementary actual faces along the full
inner boundary.  The boundary order used here is the literal forward
`finRotate` order; a reflected supported-circle record is handled by
retaining its incoming actual supporting face.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

theorem edge_at_inner_incidence_two (e : Sym2 (Vertex P)) {v : Vertex P}
    (hv : v∈P.innerSites) (hve : v∈e) (hactual : ∃ f : Face P, incident P f e) :
    (Finset.univ.filter (fun f : Face P => incident P f e)).card=2 := by
  have hnot : ¬boundaryEdge P e := by
    intro hb
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
    rw [← hi] at hve
    apply (inner_iff_not_outer P v).1 hv
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact (P.boundary.owner_range _).2 ⟨i,rfl⟩
    · exact (P.boundary.owner_range _).2 ⟨next P i,rfl⟩
  rcases incidence_one_or_two P e hactual with h | h
  · exact False.elim (hnot ((incidence_one_iff_boundary P e hactual).1 h))
  · exact h

def complementIncident (f : Face P) (e : Sym2 (Vertex P)) : Prop :=
  ¬III P f ∧ incident P f e

def complementLocalGraph (v : Vertex P) : SimpleGraph (Face P) :=
  Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph (fun e : Sym2 (Vertex P) => v∈e)
    (complementIncident P)

theorem actual_incidence_partition (e : Sym2 (Vertex P)) :
    (Finset.univ.filter (fun f : Face P => III P f ∧ incident P f e)).card+
      (Finset.univ.filter (fun f : Face P => complementIncident P f e)).card =
        (Finset.univ.filter (fun f : Face P => incident P f e)).card := by
  let all : Finset (Face P) := Finset.univ.filter (fun f => incident P f e)
  have h := Finset.card_filter_add_card_filter_not (s := all) (III P)
  simpa only [all,Finset.filter_filter,complementIncident,and_comm] using h

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem circle_length_ge_five : 5≤L.branch.k := by
  have h := L.branch_mem
  simp only [DiskCovering.N18.Lower.Classification.Census.branches,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

theorem circle_forward_ne (i : Fin L.branch.k) : finRotate L.branch.k i≠i := by
  intro h
  have hv := congrArg Fin.val h
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  have hi := i.isLt
  have hk := L.circle_length_ge_five P
  by_cases hs : i.val+1<L.branch.k
  · rw [Nat.mod_eq_of_lt hs] at hv
    omega
  · have he : i.val+1=L.branch.k := by omega
    rw [he,Nat.mod_self] at hv
    omega

theorem circle_vertex_inner (i : Fin L.branch.k) : L.circle.vertex i∈P.innerSites :=
  (inner_iff_not_outer P _).2 (L.circle.inner i)

theorem circle_vertex_forward_ne (i : Fin L.branch.k) :
    L.circle.vertex i≠L.circle.vertex (finRotate L.branch.k i) := by
  intro h
  exact L.circle_forward_ne P i (L.circle.injective h).symm

def circleSupportDatum (i : Fin L.branch.k) :
    EdgeSupport P (L.circle.vertex i) (L.circle.vertex (finRotate L.branch.k i)) := by
  by_cases h : L.circle.next=finRotate L.branch.k
  · exact ⟨L.circle.guard i,L.circle.face i,L.circle.first_mem i,
      by simpa only [h] using L.circle.second_mem i,L.circle.owner_mem i⟩
  · have hrev : L.circle.next=(finRotate L.branch.k).symm := L.circle_next.resolve_left h
    let j := finRotate L.branch.k i
    exact ⟨L.circle.guard j,L.circle.face j,
      by simpa only [hrev,j,(finRotate L.branch.k).symm_apply_apply]
        using L.circle.second_mem j,
      L.circle.first_mem j,L.circle.owner_mem j⟩

def circleSupport (i : Fin L.branch.k) : MixedFace P := by
  let q := L.circleSupportDatum P i
  exact ⟨q.face,⟨⟨_,q.first_mem,L.circle_vertex_inner P i⟩,
    ⟨_,q.owner_mem,(P.boundary.owner_range _).2 ⟨q.guard,rfl⟩⟩⟩⟩

theorem circleSupport_incident (i : Fin L.branch.k) :
    incident P (L.circleSupport P i).val
      s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i)) :=
  (pair_incident_iff P _ _ _).2 ⟨L.circle_vertex_forward_ne P i,
    (L.circleSupportDatum P i).first_mem,(L.circleSupportDatum P i).second_mem⟩

theorem circleSupport_BII (i : Fin L.branch.k) : IsBII P (L.circleSupport P i).val :=
  ⟨L.circle.vertex i,(L.circleSupportDatum P i).first_mem,
    L.circle.vertex (finRotate L.branch.k i),(L.circleSupportDatum P i).second_mem,
    L.circle_vertex_forward_ne P i,L.circle_vertex_inner P i,
    L.circle_vertex_inner P (finRotate L.branch.k i)⟩

def circleEdge (i : Fin L.branch.k) : Edge P :=
  ⟨s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i)),
    incident_edge P (L.circleSupport P i).val _ (L.circleSupport_incident P i)⟩

theorem circleEdge_III_count (i : Fin L.branch.k) :
    (Finset.univ.filter (fun f : Face P =>
      III P f ∧ incident P f (L.circleEdge P i).val)).card=1 := by
  have h := L.boundary_exact (L.circleEdge P i)
  have hex : ∃ j : Fin L.branch.k,
      (L.circleEdge P i).val = s(L.circle.vertex j,L.circle.vertex (finRotate L.branch.k j)) :=
    ⟨i,rfl⟩
  simpa only [ite_eq_left hex] using h

theorem II_edge_has_III (L : RawInnerLabeling P) (e : Edge P)
    (he : ∀ v, v∈e.val → v∈P.innerSites) :
    ∃ f : Face P, III P f ∧ incident P f e.val := by
  have hc := L.boundary_exact e
  have hp : 0<(Finset.univ.filter (fun f : Face P =>
      III P f ∧ incident P f e.val)).card := by
    rw [hc]
    split_ifs <;> simp_all
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
  exact ⟨f,(Finset.mem_filter.mp hf).2⟩

theorem inner_vertex_has_III (L : RawInnerLabeling P) (v : Vertex P) (hv : v∈P.innerSites) :
    ∃ f : Face P, III P f ∧ v∈f.val := by
  let i : Fin L.branch.k := ⟨0,by have h := L.circle_length_ge_five P; omega⟩
  have hanchor : ∃ f : Face P, III P f ∧ L.circle.vertex i∈f.val := by
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (by
      rw [L.circleEdge_III_count P i]
      norm_num : 0<(Finset.univ.filter (fun f : Face P =>
        III P f ∧ incident P f (L.circleEdge P i).val)).card)
    have hh := (Finset.mem_filter.mp hf).2
    exact ⟨f,hh.1,incident_endpoint P f hh.2 (by simp [circleEdge])⟩
  obtain ⟨p⟩ := L.connected.preconnected (⟨v,hv⟩ : InnerVertex P)
    ⟨L.circle.vertex i,L.circle_vertex_inner P i⟩
  cases p with
  | nil => exact hanchor
  | @cons a b c hab tail =>
      change (graph P).Adj v b.val at hab
      let e : Edge P := ⟨s(v,b.val), by simpa only [SimpleGraph.mem_edgeSet] using hab⟩
      have hII : ∀ w, w∈e.val → w∈P.innerSites := by
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hv
        · exact b.property
      obtain ⟨f,hf,hfe⟩ := L.II_edge_has_III P e hII
      exact ⟨f,hf,incident_endpoint P f hfe (by simp [e])⟩

theorem complement_count_at_inner (e : Edge P) {v : Vertex P}
    (hv : v∈P.innerSites) (hve : v∈e.val) :
    (Finset.univ.filter (fun f : Face P => complementIncident P f e.val)).card =
      if (∃ i : Fin L.branch.k,
        e.val=s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i))) then 1
      else if (∀ w, w∈e.val → w∈P.innerSites) then 0 else 2 := by
  have hpart := actual_incidence_partition P e.val
  have hactual : ∃ f : Face P, incident P f e.val := by
    obtain ⟨f,hs,ht⟩ := edge_faces_nonempty P (edge_adj P e)
    exact ⟨f,by
      rw [← edge_endpoints P e,pair_incident_iff]
      exact ⟨(edge_adj P e).ne,by simpa only [vertices_eq] using hs,
        by simpa only [vertices_eq] using ht⟩⟩
  rw [edge_at_inner_incidence_two P e.val hv hve hactual,L.boundary_exact e] at hpart
  split_ifs at hpart ⊢ <;> omega

theorem complement_circle_count (i : Fin L.branch.k) :
    (Finset.univ.filter (fun f : Face P => complementIncident P f
      s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i)))).card=1 := by
  have h := L.complement_count_at_inner P (L.circleEdge P i)
    (L.circle_vertex_inner P i) (by simp [circleEdge])
  have hex : ∃ j : Fin L.branch.k,
      (L.circleEdge P i).val = s(L.circle.vertex j,L.circle.vertex (finRotate L.branch.k j)) :=
    ⟨i,rfl⟩
  change (Finset.univ.filter (fun f : Face P => complementIncident P f
    (L.circleEdge P i).val)).card=1
  simpa only [ite_eq_left hex] using h

theorem circleSupport_unique (i : Fin L.branch.k) (f : Face P)
    (hf : ¬III P f) (hfe : incident P f
      s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i))) :
    f=(L.circleSupport P i).val := by
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (L.complement_circle_count P i)
  have hfm : f∈({g} : Finset (Face P)) := by
    rw [← hg]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,hfe⟩
  have hsm : (L.circleSupport P i).val∈({g} : Finset (Face P)) := by
    rw [← hg]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      DiskCovering.N18.Lower.Classification.ActualDisk.IsMixed.not_III P (L.circleSupport P i).property,L.circleSupport_incident P i⟩
  exact (Finset.mem_singleton.mp hfm).trans (Finset.mem_singleton.mp hsm).symm

theorem BII_iff_circleSupport (f : MixedFace P) :
    IsBII P f.val ↔ ∃ i : Fin L.branch.k, f=L.circleSupport P i := by
  constructor
  · rintro ⟨u,hu,v,hv,huv,hui,hvi⟩
    have hfe : incident P f.val s(u,v) := (pair_incident_iff P f.val u v).2 ⟨huv,hu,hv⟩
    let e : Edge P := ⟨s(u,v),incident_edge P f.val _ hfe⟩
    have hII : ∀ w, w∈e.val → w∈P.innerSites := by
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    have hc := L.complement_count_at_inner P e hui (by simp [e])
    have hpositive : 0<(Finset.univ.filter (fun g : Face P =>
        complementIncident P g e.val)).card := Finset.card_pos.mpr
      ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,DiskCovering.N18.Lower.Classification.ActualDisk.IsMixed.not_III P f.property,hfe⟩⟩
    have hex : ∃ i : Fin L.branch.k,
        e.val=s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i)) := by
      by_contra hn
      rw [ite_eq_right hn,ite_eq_left hII] at hc
      omega
    obtain ⟨i,hi⟩ := hex
    refine ⟨i,Subtype.ext (L.circleSupport_unique P i f.val
      (DiskCovering.N18.Lower.Classification.ActualDisk.IsMixed.not_III P f.property) ?_)⟩
    rwa [← hi]
  · rintro ⟨i,rfl⟩
    exact L.circleSupport_BII P i

theorem circle_edges_at_vertex (i : Fin L.branch.k) (e : Sym2 (Vertex P)) :
    ((∃ j : Fin L.branch.k,
        e=s(L.circle.vertex j,L.circle.vertex (finRotate L.branch.k j))) ∧
      L.circle.vertex i∈e) ↔
      e=s(L.circle.vertex ((finRotate L.branch.k).symm i),L.circle.vertex i) ∨
      e=s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i)) := by
  constructor
  · rintro ⟨⟨j,rfl⟩,he⟩
    rcases Sym2.mem_iff.mp he with h | h
    · have hji : i=j := L.circle.injective h
      subst j
      exact Or.inr rfl
    · have hij : i=finRotate L.branch.k j := L.circle.injective h
      have hj : j=(finRotate L.branch.k).symm i :=
        (finRotate L.branch.k).eq_symm_apply.mpr hij.symm
      left
      simp only [hj,(finRotate L.branch.k).apply_symm_apply]
  · rintro (rfl | rfl)
    · refine ⟨⟨(finRotate L.branch.k).symm i,?_⟩,by simp⟩
      rw [Equiv.apply_symm_apply]
    · exact ⟨⟨i,rfl⟩,by simp⟩

theorem complement_adj_BI (L : RawInnerLabeling P) {v : Vertex P} (hv : v∈P.innerSites)
    {f g : Face P} (h : (complementLocalGraph P v).Adj f g) :
    ∃ e : Sym2 (Vertex P), IsBI P e ∧ incident P f e ∧ incident P g e := by
  obtain ⟨hfg,e,hve,hf,hg⟩ := h
  rcases edge_at_inner_cases P hv hve with hBI | hII
  · exact ⟨e,hBI,hf.2,hg.2⟩
  · let ee : Edge P := ⟨e,incident_edge P f e hf.2⟩
    obtain ⟨q,hq,hqe⟩ := L.II_edge_has_III P ee hII
    have hpair := incidentFaces_eq_pair (incident P) hfg hf.2 hg.2
      (incident_card_le_two P e)
    have hqm : q∈incidentFaces (incident P) e := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [ee] using hqe⟩
    rw [hpair] at hqm
    rcases Finset.mem_insert.mp hqm with rfl | hqg
    · exact False.elim (hf.1 hq)
    · have heq : q=g := Finset.mem_singleton.mp hqg
      subst q
      exact False.elim (hg.1 hq)

end RawInnerLabeling

end
end DiskCovering.N18.Lower.Classification.ActualDisk
