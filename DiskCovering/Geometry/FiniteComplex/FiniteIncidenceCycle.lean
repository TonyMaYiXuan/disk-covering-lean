module

public import DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList

@[expose] public section

/-! A complete cyclic ordering of the *edges* of a two-by-two incidence
system.  Its transitions are in bijection with the original faces.
This is the finite core of the mixed-annulus parameter extraction.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System

open SimpleGraph DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical

noncomputable section

variable {F E : Type*} [Fintype F] [DecidableEq F]
  [Fintype E] [DecidableEq E] (S : System F E)

def transpose : System E F where
  incident := fun e => Finset.univ.filter (fun f => e ∈ S.incident f)
  face_two := S.edge_two
  edge_two := by
    intro f
    have he : (Finset.univ.filter (fun e : E =>
        f ∈ Finset.univ.filter (fun g : F => e ∈ S.incident g))) = S.incident f := by
      ext e
      simp
    rw [he]
    exact S.face_two f
  one_shared := by
    intro e d hed f hfe hfd g hge hgd
    have hf : e ∈ S.incident f ∧ d ∈ S.incident f := by
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using And.intro hfe hfd
    have hg : e ∈ S.incident g ∧ d ∈ S.incident g := by
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using And.intro hge hgd
    by_contra hfg
    exact hed (S.one_shared f g hfg e hf.1 hg.1 d hf.2 hg.2)

theorem transpose_adj (e d : E) :
    S.transpose.graph.Adj e d ↔ e ≠ d ∧ ∃ f,e ∈ S.incident f ∧ d ∈ S.incident f := by
  simp only [graph,transpose,Finset.mem_filter,Finset.mem_univ,true_and]

theorem within_face (f : F) {e d : E}
    (he : e ∈ S.incident f) (hd : d ∈ S.incident f) :
    S.transpose.graph.Reachable e d := by
  by_cases hed : e = d
  · subst d
    exact SimpleGraph.Reachable.rfl
  · exact ((S.transpose_adj e d).mpr ⟨hed,f,he,hd⟩).reachable

theorem transfer_reachable (f g : F) (h : S.graph.Reachable f g) :
    ∀ e d,e ∈ S.incident f → d ∈ S.incident g →
      S.transpose.graph.Reachable e d := by
  obtain ⟨p⟩ := h
  induction p with
  | nil =>
      intro e d he hd
      exact S.within_face _ he hd
  | @cons a b c hab p ih =>
      intro e d he hd
      obtain ⟨_,k,hka,hkb⟩ := hab
      exact (S.within_face a he hka).trans (ih k d hkb hd)

theorem transpose_connected (hconn : S.graph.Connected) : S.transpose.graph.Connected := by
  obtain ⟨f₀⟩ := hconn.nonempty
  have hf₀ : (S.incident f₀).Nonempty := Finset.card_pos.mp (by rw [S.face_two]; decide)
  obtain ⟨e₀,he₀⟩ := hf₀
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨e₀,?_⟩
  intro d
  have hd : (Finset.univ.filter (fun g => d ∈ S.incident g)).Nonempty :=
    Finset.card_pos.mp (by rw [S.edge_two]; decide)
  obtain ⟨g,hg⟩ := hd
  exact S.transfer_reachable f₀ g (hconn.preconnected f₀ g) e₀ d he₀
    (Finset.mem_filter.mp hg).2

theorem edge_enumeration (hconn : S.graph.Connected) :
    Nonempty (Enumeration S.transpose.graph) := by
  obtain ⟨xs,hnd,hlen,hfull,hedges⟩ :=
    S.transpose.ordered_faces (S.transpose_connected hconn)
  exact enumeration_of_list S.transpose.graph xs hnd hlen hfull hedges

variable (C : Enumeration S.transpose.graph)

def transitionFace (i : Fin C.length) : F :=
  Classical.choose ((S.transpose_adj _ _).mp (C.adjacent i)).2

theorem transitionFace_incident (i : Fin C.length) :
    C.vertex i ∈ S.incident (S.transitionFace C i) ∧
    C.vertex (finRotate C.length i) ∈ S.incident (S.transitionFace C i) :=
  Classical.choose_spec ((S.transpose_adj _ _).mp (C.adjacent i)).2

theorem transition_vertices_ne (i : Fin C.length) :
    C.vertex i ≠ C.vertex (finRotate C.length i) :=
  (C.adjacent i).ne

theorem transitionFace_edges (i : Fin C.length) :
    S.incident (S.transitionFace C i) =
      {C.vertex i,C.vertex (finRotate C.length i)} := by
  have hs := S.transitionFace_incident C i
  have hsub : ({C.vertex i,C.vertex (finRotate C.length i)} : Finset E) ⊆
      S.incident (S.transitionFace C i) := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hs.1
    · exact hs.2
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [S.face_two,Finset.card_pair (S.transition_vertices_ne C i)]

theorem transitionFace_injective : Function.Injective (S.transitionFace C) := by
  intro i j hij
  apply C.edge_injective
  have hset : ({C.vertex i,C.vertex (finRotate C.length i)} : Finset E) =
      {C.vertex j,C.vertex (finRotate C.length j)} := by
    rw [← S.transitionFace_edges C i,← S.transitionFace_edges C j,hij]
  apply Sym2.ext
  intro e
  simpa only [Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] using
    (Finset.ext_iff.mp hset e)

theorem transitionFace_surjective : Function.Surjective (S.transitionFace C) := by
  intro f
  obtain ⟨e,d,hed,hpair⟩ := Finset.card_eq_two.mp (S.face_two f)
  have he : e ∈ S.incident f := by rw [hpair]; simp
  have hd : d ∈ S.incident f := by rw [hpair]; simp
  have hadj : S.transpose.graph.Adj e d := (S.transpose_adj e d).mpr ⟨hed,f,he,hd⟩
  obtain ⟨i,hi⟩ := (C.edges e d).mp hadj
  refine ⟨i,?_⟩
  by_contra hif
  have hs := S.transitionFace_incident C i
  have hif' : S.transitionFace C i ≠ f := hif
  have hm : C.vertex i ∈ S.incident f ∧
      C.vertex (finRotate C.length i) ∈ S.incident f := by
    rcases Sym2.eq_iff.mp hi with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨by simpa only [h₀] using he,by simpa only [h₁] using hd⟩
    · exact ⟨by simpa only [h₀] using hd,by simpa only [h₁] using he⟩
  exact S.transition_vertices_ne C i
    (S.one_shared (S.transitionFace C i) f hif' _ hs.1 hm.1 _ hs.2 hm.2)

/-- Each mixed face is one and only one step of the original BI-edge
cycle.  Both kinds of triangle, including zero-fan BII steps, are kept. -/
def transitionEquiv : Fin C.length ≃ F :=
  Equiv.ofBijective (S.transitionFace C)
    ⟨S.transitionFace_injective C,S.transitionFace_surjective C⟩

end
end DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System
