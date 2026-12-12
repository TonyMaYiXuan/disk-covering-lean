module

public import DiskCovering.N18.Lower.Classification.ActualMixedBoundary

@[expose] public section

/-!
All actual mixed faces form one BI cycle.

At a circle vertex, the complementary local face family has exactly two
boundary edges.  The finite odd-degree lemma joins their two BII faces.
Any further mixed component would contain only BBI faces; its unique inner
vertex then propagates across its entire actual link, contradicting an
actual III face at that vertex.  No annulus or cap decomposition is assumed.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

theorem complement_local_edge_card (v : Vertex P) (f : Face P) :
    (Finset.univ.filter (fun e : Sym2 (Vertex P) =>
      v∈e ∧ complementIncident P f e)).card=0 ∨
    (Finset.univ.filter (fun e : Sym2 (Vertex P) =>
      v∈e ∧ complementIncident P f e)).card=2 := by
  by_cases hf : III P f
  · left
    simp [complementIncident,hf]
  · simpa only [complementIncident,not_false_eq_true,hf,true_and] using local_edge_card P f v

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

include L

theorem complement_incidence_one_or_two {v : Vertex P} (hv : v∈P.innerSites)
    (e : Sym2 (Vertex P)) (hve : v∈e)
    (he : ∃ f : Face P, complementIncident P f e) :
    (Finset.univ.filter (fun f : Face P => complementIncident P f e)).card=1 ∨
    (Finset.univ.filter (fun f : Face P => complementIncident P f e)).card=2 := by
  obtain ⟨f,hf⟩ := he
  let ee : Edge P := ⟨e,incident_edge P f e hf.2⟩
  have hc := L.complement_count_at_inner P ee hv hve
  have hp : 0<(Finset.univ.filter (fun f : Face P => complementIncident P f e)).card :=
    Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  change (Finset.univ.filter (fun f : Face P => complementIncident P f e)).card = _ at hc
  split_ifs at hc <;> omega

theorem complement_boundary_at_circle (i : Fin L.branch.k) (e : Sym2 (Vertex P))
    (hve : L.circle.vertex i∈e) :
    (Finset.univ.filter (fun f : Face P => complementIncident P f e)).card=1 ↔
      e=s(L.circle.vertex ((finRotate L.branch.k).symm i),L.circle.vertex i) ∨
      e=s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i)) := by
  constructor
  · intro hone
    have hp : 0<(Finset.univ.filter (fun f : Face P =>
        complementIncident P f e)).card := by omega
    obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
    have hfe := (Finset.mem_filter.mp hf).2.2
    let ee : Edge P := ⟨e,incident_edge P f e hfe⟩
    have hc := L.complement_count_at_inner P ee (L.circle_vertex_inner P i) hve
    have hcircle : ∃ j : Fin L.branch.k,
        e=s(L.circle.vertex j,L.circle.vertex (finRotate L.branch.k j)) := by
      by_contra hn
      change (Finset.univ.filter (fun f : Face P => complementIncident P f e)).card = _ at hc
      rw [ite_eq_right hn] at hc
      split_ifs at hc <;> omega
    exact (L.circle_edges_at_vertex P i e).1 ⟨hcircle,hve⟩
  · rintro (rfl | rfl)
    · simpa only [(finRotate L.branch.k).apply_symm_apply] using
        L.complement_circle_count P ((finRotate L.branch.k).symm i)
    · exact L.complement_circle_count P i

theorem consecutive_circleSupport_complement (i : Fin L.branch.k) :
    (complementLocalGraph P (L.circle.vertex i)).Reachable
      (L.circleSupport P ((finRotate L.branch.k).symm i)).val
      (L.circleSupport P i).val := by
  let e₀ := s(L.circle.vertex ((finRotate L.branch.k).symm i),L.circle.vertex i)
  let e₁ := s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i))
  apply Geometry.FiniteComplex.FiniteLinkIncidence.two_boundary_faces_reachable
    (fun e : Sym2 (Vertex P) => L.circle.vertex i∈e) (complementIncident P)
    e₀ e₁ _ _ (by simp [e₀]) (by simp [e₁])
  · refine ⟨DiskCovering.N18.Lower.Classification.ActualDisk.IsMixed.not_III P (L.circleSupport P _).property,?_⟩
    simpa only [e₀,(finRotate L.branch.k).apply_symm_apply] using
      L.circleSupport_incident P ((finRotate L.branch.k).symm i)
  · exact ⟨DiskCovering.N18.Lower.Classification.ActualDisk.IsMixed.not_III P (L.circleSupport P i).property,L.circleSupport_incident P i⟩
  · exact complement_local_edge_card P (L.circle.vertex i)
  · intro e he hs
    exact L.complement_incidence_one_or_two P (L.circle_vertex_inner P i) e he hs
  · intro e he
    exact L.complement_boundary_at_circle P i e he
  · intro f g e d hfg hed hfe hge hfd hgd
    exact unique_face_of_two_edges P f g e d hfg hed hfe.2 hge.2 hfd.2 hgd.2

theorem complement_reachable_mixed {v : Vertex P} (hv : v∈P.innerSites)
    {f g : MixedFace P}
    (hpath : (complementLocalGraph P v).Reachable f.val g.val) :
    (mixedGraph P).Reachable f g := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  have htransport : ∀ (x : Face P),
      Relation.ReflTransGen (complementLocalGraph P v).Adj f.val x →
        ∀ q : MixedFace P, q.val=x → (mixedGraph P).Reachable f q := by
    intro x hpath
    induction hpath with
    | refl =>
        intro q hq
        have heq : q=f := Subtype.ext hq
        subst q
        exact SimpleGraph.Reachable.rfl
    | @tail u w hprev hstep ih =>
        intro q hq
        obtain ⟨hne,e,hve,hu,hw⟩ := hstep
        let a : MixedFace P := ⟨u,mixed_of_inner_not_III P
          (incident_endpoint P u hu.2 hve) hv hu.1⟩
        have hreach : (mixedGraph P).Reachable f a := ih a rfl
        obtain ⟨d,hd,hud,hwd⟩ := L.complement_adj_BI P hv
          (show (complementLocalGraph P v).Adj u w from ⟨hne,e,hve,hu,hw⟩)
        apply hreach.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨?_,d,hd,hud,?_⟩
        · intro haq
          apply hne
          exact (congrArg Subtype.val haq).trans hq
        · change incident P q.val d
          rwa [hq]
  exact htransport g.val hpath g rfl

theorem consecutive_circleSupport_reachable (i : Fin L.branch.k) :
    (mixedGraph P).Reachable (L.circleSupport P ((finRotate L.branch.k).symm i))
      (L.circleSupport P i) :=
  L.complement_reachable_mixed P (L.circle_vertex_inner P i)
    (L.consecutive_circleSupport_complement P i)

theorem circleSupport_reachable (i j : Fin L.branch.k) :
    (mixedGraph P).Reachable (L.circleSupport P i) (L.circleSupport P j) := by
  have hstep (a : Fin L.branch.k) :
      (mixedGraph P).Reachable (L.circleSupport P a)
        (L.circleSupport P (finRotate L.branch.k a)) := by
    simpa only [(finRotate L.branch.k).symm_apply_apply] using
      L.consecutive_circleSupport_reachable P (finRotate L.branch.k a)
  have hseq (n : Nat) : (mixedGraph P).Reachable (L.circleSupport P i)
      (L.circleSupport P ((finRotate L.branch.k : Fin L.branch.k → Fin L.branch.k)^[n] i)) := by
    induction n with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ n ih =>
        simpa only [Function.iterate_succ_apply'] using ih.trans (hstep _)
  let n := L.branch.k-i.val+j.val
  have hn : (finRotate L.branch.k : Fin L.branch.k → Fin L.branch.k)^[n] i=j := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    have heq : i.val+n=L.branch.k+j.val := by dsimp [n]; omega
    rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]
  simpa only [hn] using hseq n

/-- A component containing only BBI faces is closed under the full local
face graph at its unique inner vertex.  The actual III face at that same
vertex rules out such a component. -/
theorem mixed_reaches_BII (f : MixedFace P) :
    ∃ g : MixedFace P, (mixedGraph P).Reachable f g ∧ IsBII P g.val := by
  by_contra hnone
  have hnotBII : ∀ g : MixedFace P,
      (mixedGraph P).Reachable f g → ¬IsBII P g.val := by
    intro g hreach hBII
    exact hnone ⟨g,hreach,hBII⟩
  obtain ⟨v,hvf,hvi⟩ := f.property.1
  obtain ⟨q,hqIII,hvq⟩ := L.inner_vertex_has_III P v hvi
  have hpath := localFaceReach P v f.val q hvf hvq
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  have htransport : ∀ (x : Face P), Relation.ReflTransGen (localFaceGraph P v).Adj f.val x →
      ∃ g : MixedFace P, g.val=x ∧ (mixedGraph P).Reachable f g := by
    intro x hp
    induction hp with
    | refl => exact ⟨f,rfl,SimpleGraph.Reachable.rfl⟩
    | @tail u w hprev hstep ih =>
        obtain ⟨a,ha,haReach⟩ := ih
        obtain ⟨hne,e,hve,hue,hwe⟩ := hstep
        have hae : incident P a.val e := by rwa [ha]
        have heBI : IsBI P e := BBI_local_edge_BI P a
          (hnotBII a haReach) hvi hve hae
        let b : MixedFace P := ⟨w,BI_incident_mixed P heBI hwe⟩
        refine ⟨b,rfl,haReach.trans (SimpleGraph.Adj.reachable ?_)⟩
        refine ⟨?_,e,heBI,hae,hwe⟩
        intro hab
        apply hne
        exact ha.symm.trans (congrArg Subtype.val hab)
  obtain ⟨g,hg,_⟩ := htransport q hpath
  exact DiskCovering.N18.Lower.Classification.ActualDisk.IsMixed.not_III P g.property (hg.symm ▸ hqIII)

theorem mixed_connected : (mixedGraph P).Connected := by
  let i : Fin L.branch.k := ⟨0,by have h := L.circle_length_ge_five P; omega⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨L.circleSupport P i,?_⟩
  intro f
  obtain ⟨g,hfg,hgBII⟩ := L.mixed_reaches_BII P f
  obtain ⟨j,rfl⟩ := (L.BII_iff_circleSupport P g).1 hgBII
  exact (L.circleSupport_reachable P i j).trans hfg.symm

end RawInnerLabeling

/-- Literal cyclic order of every actual mixed face, with exact original
BI adjacency and with no repeated starting face. -/
theorem mixed_cycle (L : RawInnerLabeling P) :
    ∃ xs : List (MixedFace P), xs.Nodup ∧ 3≤xs.length ∧
      (∀ f : MixedFace P, f∈xs) ∧ ∀ f g : MixedFace P,
        (mixedGraph P).Adj f g ↔
          s(f,g)∈(Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2)) :=
  Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_cycle_of_degree_two (mixedGraph P)
    (L.mixed_connected P) (mixed_degree_two P)

end
end DiskCovering.N18.Lower.Classification.ActualDisk
