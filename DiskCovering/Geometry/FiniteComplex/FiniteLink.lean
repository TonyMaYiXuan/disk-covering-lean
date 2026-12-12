module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic

@[expose] public section

/-! Parity fact used before assuming that a vertex link is connected. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If a finite graph has only two possible odd-degree vertices, every
odd-degree vertex reaches the other one.  This remains valid with isolated
vertices or extra cycle components. -/
theorem reachable_of_only_two_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (ha : Odd (G.degree a))
    (hodd : ∀ v, Odd (G.degree v) → v = a ∨ v = b) :
    G.Reachable a b := by
  classical
  let C : Set V := {v | G.Reachable a v}
  let H : SimpleGraph C := G.induce C
  let aC : C := ⟨a, SimpleGraph.Reachable.rfl⟩
  have hdegree (v : C) : H.degree v = G.degree v := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro w hw
    exact v.property.trans ((G.mem_neighborSet v.val w).mp hw).reachable
  have ha' : Odd (H.degree aC) := by
    rw [hdegree]
    exact ha
  have hcard := H.odd_card_odd_degree_vertices_ne aC ha'
  have hpos : 0 < (Finset.univ.filter (fun v : C => v ≠ aC ∧ Odd (H.degree v))).card := by
    rcases hcard with ⟨k, hk⟩
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  have hc' : c ≠ aC ∧ Odd (H.degree c) := (Finset.mem_filter.mp hc).2
  have hcodd : Odd (G.degree c.val) := by
    simpa [hdegree] using hc'.2
  rcases hodd c.val hcodd with hc_eq | hc_eq
  · exact False.elim (hc'.1 (Subtype.ext hc_eq))
  · simpa [C, hc_eq] using c.property

/-- The dual graph of faces, with adjacency given by a shared edge. -/
def faceGraph {F E : Type*} (incident : F → E → Prop) : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ e, incident f e ∧ incident g e
  symm := ⟨by
    intro f g h
    obtain ⟨hne, e, hfe, hge⟩ := h
    exact ⟨hne.symm, e, hge, hfe⟩⟩
  loopless := ⟨by
    intro f h
    exact h.1 rfl⟩

/-- If every nonempty face family has a free edge and the faces on all
globally free edges are connected to one anchor, then every face is connected
to that anchor.  No prior connectedness of an individual link is assumed. -/
theorem faceGraph_connected_of_free_edges {F E : Type*}
    [Fintype F] [DecidableEq F]
    (incident : F → E → Prop) [DecidableRel incident] (anchor : F)
    (hfree : ∀ s : Finset F, s.Nonempty →
      ∃ e, (s.filter (fun f => incident f e)).card = 1)
    (hboundary : ∀ e f, (Finset.univ.filter (fun g => incident g e)).card = 1 →
      incident f e → (faceGraph incident).Reachable anchor f) :
    (faceGraph incident).Connected := by
  classical
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨anchor, ?_⟩
  intro target
  by_contra htarget
  let s : Finset F := Finset.univ.filter (fun f => ¬ (faceGraph incident).Reachable anchor f)
  have hs : s.Nonempty := ⟨target, by simp [s, htarget]⟩
  obtain ⟨e, he⟩ := hfree s hs
  obtain ⟨f, hf, _⟩ := Finset.card_eq_one_iff_existsUnique.mp he
  have hfs : f ∈ s := (Finset.mem_filter.mp hf).1
  have hfe : incident f e := (Finset.mem_filter.mp hf).2
  have hfnot : ¬ (faceGraph incident).Reachable anchor f := (Finset.mem_filter.mp hfs).2
  have heq : Finset.univ.filter (fun g => incident g e) =
      s.filter (fun g => incident g e) := by
    ext g
    constructor
    · intro hg
      have hge : incident g e := (Finset.mem_filter.mp hg).2
      have hgnot : ¬ (faceGraph incident).Reachable anchor g := by
        intro hreach
        have hne : g ≠ f := by
          intro h
          subst g
          exact hfnot hreach
        have hadj : (faceGraph incident).Adj g f := ⟨hne, e, hge, hfe⟩
        exact hfnot (hreach.trans hadj.reachable)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgnot⟩, hge⟩
    · intro hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
  have hglobal : (Finset.univ.filter (fun g => incident g e)).card = 1 := by
    rw [heq]
    exact he
  exact hfnot (hboundary e f hglobal hfe)

end DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph

/-! The two local edges of a triangular face account for its degree in the
face adjacency graph around a vertex. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence

open SimpleGraph

variable {F E : Type*} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E]

/-- Faces are locally adjacent when they share an edge at the chosen vertex. -/
def localFaceGraph (near : E → Prop) (incident : F → E → Prop) : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ e, near e ∧ incident f e ∧ incident g e
  symm := ⟨by
    intro f g h
    obtain ⟨hne, e, he, hf, hg⟩ := h
    exact ⟨hne.symm, e, he, hg, hf⟩⟩
  loopless := ⟨by
    intro f h
    exact h.1 rfl⟩

omit [Fintype E] [DecidableEq E] in
/-- Two distinct triangles cannot contribute the same neighboring face
through both local edges.  The abstract uniqueness hypothesis is discharged
by the actual three-vertex face identities. -/
theorem degree_of_two_local_edges (near : E → Prop) [DecidablePred near]
    (incident : F → E → Prop) [DecidableRel incident]
    [DecidableRel (localFaceGraph near incident).Adj] (f : F) (e₁ e₂ : E)
    (hlocal : ∀ e, (near e ∧ incident f e) ↔ e = e₁ ∨ e = e₂)
    (hunique : ∀ g, g ≠ f → incident g e₁ → incident g e₂ → False) :
    (localFaceGraph near incident).degree f =
      ((Finset.univ.filter (fun g => incident g e₁)).erase f).card +
      ((Finset.univ.filter (fun g => incident g e₂)).erase f).card := by
  classical
  let S₁ : Finset F := (Finset.univ.filter (fun g => incident g e₁)).erase f
  let S₂ : Finset F := (Finset.univ.filter (fun g => incident g e₂)).erase f
  have hnbr : (localFaceGraph near incident).neighborFinset f = S₁ ∪ S₂ := by
    ext g
    rw [(localFaceGraph near incident).mem_neighborFinset f g]
    simp only [localFaceGraph, Finset.mem_union,
      S₁, S₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfg, e, he, hf, hg⟩
      rcases (hlocal e).mp ⟨he, hf⟩ with rfl | rfl
      · exact Or.inl ⟨hfg.symm, hg⟩
      · exact Or.inr ⟨hfg.symm, hg⟩
    · rintro (⟨hgf, hg⟩ | ⟨hgf, hg⟩)
      · obtain ⟨he, hf⟩ := (hlocal e₁).mpr (Or.inl rfl)
        exact ⟨hgf.symm, e₁, he, hf, hg⟩
      · obtain ⟨he, hf⟩ := (hlocal e₂).mpr (Or.inr rfl)
        exact ⟨hgf.symm, e₂, he, hf, hg⟩
  have hdisj : Disjoint S₁ S₂ := by
    apply Finset.disjoint_left.mpr
    intro g hg₁ hg₂
    have hg₁' := Finset.mem_erase.mp hg₁
    have hg₂' := Finset.mem_erase.mp hg₂
    exact hunique g hg₁'.1 (Finset.mem_filter.mp hg₁'.2).2
      (Finset.mem_filter.mp hg₂'.2).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj]

omit [Fintype E] [DecidableEq E] in
/-- Equivalently, the two incident-face counts equal the local degree plus
two, because the chosen face occurs once at each local edge. -/
theorem degree_add_two_eq_incidence_counts (near : E → Prop) [DecidablePred near]
    (incident : F → E → Prop) [DecidableRel incident]
    [DecidableRel (localFaceGraph near incident).Adj] (f : F) (e₁ e₂ : E)
    (hlocal : ∀ e, (near e ∧ incident f e) ↔ e = e₁ ∨ e = e₂)
    (hunique : ∀ g, g ≠ f → incident g e₁ → incident g e₂ → False) :
    (localFaceGraph near incident).degree f + 2 =
      (Finset.univ.filter (fun g => incident g e₁)).card +
      (Finset.univ.filter (fun g => incident g e₂)).card := by
  classical
  have hf₁ : f ∈ Finset.univ.filter (fun g => incident g e₁) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hlocal e₁).mpr (Or.inl rfl)).2⟩
  have hf₂ : f ∈ Finset.univ.filter (fun g => incident g e₂) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hlocal e₂).mpr (Or.inr rfl)).2⟩
  have h₁ := Finset.card_erase_add_one hf₁
  have h₂ := Finset.card_erase_add_one hf₂
  have hd := degree_of_two_local_edges near incident f e₁ e₂ hlocal hunique
  omega

omit [DecidableEq F] [Fintype E] [DecidableEq E] in
theorem degree_zero_of_no_local_edges (near : E → Prop) [DecidablePred near]
    (incident : F → E → Prop) [DecidableRel incident]
    [DecidableRel (localFaceGraph near incident).Adj] (f : F)
    (hlocal : ∀ e, near e → ¬ incident f e) :
    (localFaceGraph near incident).degree f = 0 := by
  rw [SimpleGraph.degree_eq_zero]
  intro g hg
  obtain ⟨_, e, he, hfe, _⟩ := hg
  exact hlocal e he hfe

/-- Two boundary faces at a vertex are connected through the actual local
face graph.  This uses the handshaking lemma before any claim that the link
itself is connected. -/
theorem two_boundary_faces_reachable (near : E → Prop) [DecidablePred near]
    (incident : F → E → Prop) [DecidableRel incident]
    [DecidableRel (localFaceGraph near incident).Adj]
    (e₀ e₁ : E) (f₀ f₁ : F) (he₀ : near e₀) (he₁ : near e₁)
    (hf₀ : incident f₀ e₀) (hf₁ : incident f₁ e₁)
    (hlocalCard : ∀ f, (Finset.univ.filter (fun e => near e ∧ incident f e)).card = 0 ∨
      (Finset.univ.filter (fun e => near e ∧ incident f e)).card = 2)
    (hincCard : ∀ e, near e → (∃ f, incident f e) →
      (Finset.univ.filter (fun f => incident f e)).card = 1 ∨
      (Finset.univ.filter (fun f => incident f e)).card = 2)
    (hboundary : ∀ e, near e →
      ((Finset.univ.filter (fun f => incident f e)).card = 1 ↔ e = e₀ ∨ e = e₁))
    (huniquePair : ∀ f g e d, f ≠ g → e ≠ d →
      incident f e → incident g e → incident f d → incident g d → False) :
    (localFaceGraph near incident).Reachable f₀ f₁ := by
  classical
  by_cases heq : f₀ = f₁
  · subst f₁
    exact SimpleGraph.Reachable.rfl
  have hcount₀ := (hboundary e₀ he₀).mpr (Or.inl rfl)
  have hcount₁ := (hboundary e₁ he₁).mpr (Or.inr rfl)
  have hunique₀ : ∀ f, incident f e₀ → f = f₀ := by
    intro f hf
    obtain ⟨u, hu, hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp hcount₀
    have hfu := hunique f (by simp [hf])
    have hf₀u := hunique f₀ (by simp [hf₀])
    exact hfu.trans hf₀u.symm
  have hunique₁ : ∀ f, incident f e₁ → f = f₁ := by
    intro f hf
    obtain ⟨u, hu, hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp hcount₁
    have hfu := hunique f (by simp [hf])
    have hf₁u := hunique f₁ (by simp [hf₁])
    exact hfu.trans hf₁u.symm
  have htwo (f : F) (e : E) (he : near e) (hf : incident f e) :
      ∃ a b, a ≠ b ∧ ∀ d, (near d ∧ incident f d) ↔ d = a ∨ d = b := by
    let S : Finset E := Finset.univ.filter (fun d => near d ∧ incident f d)
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, by simp [S, he, hf]⟩
    have hcard : S.card = 2 := by
      rcases hlocalCard f with h | h
      · change S.card = 0 at h
        omega
      · exact h
    obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp hcard
    refine ⟨a,b,hab,?_⟩
    intro d
    have hd : d ∈ S ↔ d = a ∨ d = b := by rw [heq]; simp
    simpa [S] using hd
  have hcount₂ (f : F) (e : E) (he : near e) (hf : incident f e)
      (h₀ : e ≠ e₀) (h₁ : e ≠ e₁) :
      (Finset.univ.filter (fun g => incident g e)).card = 2 := by
    rcases hincCard e he ⟨f,hf⟩ with h | h
    · rcases (hboundary e he).mp h with h | h
      · exact False.elim (h₀ h)
      · exact False.elim (h₁ h)
    · exact h
  have hdegree (f : F) (a b : E) (hab : a ≠ b)
      (hloc : ∀ d, (near d ∧ incident f d) ↔ d = a ∨ d = b) :
      (localFaceGraph near incident).degree f + 2 =
        (Finset.univ.filter (fun g => incident g a)).card +
        (Finset.univ.filter (fun g => incident g b)).card := by
    apply degree_add_two_eq_incidence_counts near incident f a b hloc
    intro g hgf hga hgb
    exact huniquePair f g a b hgf.symm hab ((hloc a).mpr (Or.inl rfl)).2 hga
      ((hloc b).mpr (Or.inr rfl)).2 hgb
  have hodd₀ : Odd ((localFaceGraph near incident).degree f₀) := by
    have hnot₁ : ¬ incident f₀ e₁ := fun h => heq (hunique₁ f₀ h)
    obtain ⟨a,b,hab,hloc⟩ := htwo f₀ e₀ he₀ hf₀
    have hdeg := hdegree f₀ a b hab hloc
    rcases (hloc e₀).mp ⟨he₀,hf₀⟩ with ha | hb
    · have hb₀ : b ≠ e₀ := by intro h; exact hab (ha.symm.trans h.symm)
      have hb₁ : b ≠ e₁ := by intro h; subst b; exact hnot₁ ((hloc e₁).mpr (Or.inr rfl)).2
      have hcntb := hcount₂ f₀ b ((hloc b).mpr (Or.inr rfl)).1
        ((hloc b).mpr (Or.inr rfl)).2 hb₀ hb₁
      rw [← ha, hcount₀, hcntb] at hdeg
      have h : (localFaceGraph near incident).degree f₀ = 1 := by omega
      simp [h]
    · have ha₀ : a ≠ e₀ := by intro h; exact hab (h.trans hb)
      have ha₁ : a ≠ e₁ := by intro h; subst a; exact hnot₁ ((hloc e₁).mpr (Or.inl rfl)).2
      have hcnta := hcount₂ f₀ a ((hloc a).mpr (Or.inl rfl)).1
        ((hloc a).mpr (Or.inl rfl)).2 ha₀ ha₁
      rw [← hb, hcount₀, hcnta] at hdeg
      have h : (localFaceGraph near incident).degree f₀ = 1 := by omega
      simp [h]
  apply DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd (localFaceGraph near incident) f₀ f₁ hodd₀
  intro f hfodd
  by_contra hnot
  have hne₀ : f ≠ f₀ := fun h => hnot (Or.inl h)
  have hne₁ : f ≠ f₁ := fun h => hnot (Or.inr h)
  have hnot₀ : ¬ incident f e₀ := fun h => hne₀ (hunique₀ f h)
  have hnot₁ : ¬ incident f e₁ := fun h => hne₁ (hunique₁ f h)
  by_cases hsome : ∃ e, near e ∧ incident f e
  · obtain ⟨e, he, hf⟩ := hsome
    obtain ⟨a,b,hab,hloc⟩ := htwo f e he hf
    have ha : near a ∧ incident f a := (hloc a).mpr (Or.inl rfl)
    have hb : near b ∧ incident f b := (hloc b).mpr (Or.inr rfl)
    have ha₀ : a ≠ e₀ := fun h => hnot₀ (h ▸ ha.2)
    have ha₁ : a ≠ e₁ := fun h => hnot₁ (h ▸ ha.2)
    have hb₀ : b ≠ e₀ := fun h => hnot₀ (h ▸ hb.2)
    have hb₁ : b ≠ e₁ := fun h => hnot₁ (h ▸ hb.2)
    have hca := hcount₂ f a ha.1 ha.2 ha₀ ha₁
    have hcb := hcount₂ f b hb.1 hb.2 hb₀ hb₁
    have hdeg := hdegree f a b hab hloc
    rw [hca,hcb] at hdeg
    rcases hfodd with ⟨k,hk⟩
    omega
  · have hzero := degree_zero_of_no_local_edges near incident f (by
      intro e he hf
      exact hsome ⟨e,he,hf⟩)
    rw [hzero] at hfodd
    norm_num at hfodd

end DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence

/-! Split one vertex in two according to the component of each neighboring
vertex.  Edges are transported injectively and retain their exact identity
under the collapse map. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The endpoint `v` moves to the new copy precisely on the selected side. -/
def splitEnd (v : V) (side : V → Bool) (x y : V) : V ⊕ Unit :=
  if x = v ∧ side y = true then Sum.inr () else Sum.inl x

def collapseVertex (v : V) : V ⊕ Unit → V := Sum.elim id (fun _ => v)

omit [Fintype V] in
@[simp] theorem collapse_splitEnd (v : V) (side : V → Bool) (x y : V) :
    collapseVertex v (splitEnd v side x y) = x := by
  unfold splitEnd
  split
  · rename_i h
    simp [collapseVertex, h.1]
  · rfl

/-- The induced unordered edge map is independent of the endpoint order. -/
def splitEdge (v : V) (side : V → Bool) : Sym2 V → Sym2 (V ⊕ Unit) :=
  Sym2.lift ⟨fun x y => s(splitEnd v side x y, splitEnd v side y x),
    fun _ _ => Sym2.eq_swap⟩

omit [Fintype V] in
@[simp] theorem splitEdge_mk (v : V) (side : V → Bool) (x y : V) :
    splitEdge v side s(x, y) = s(splitEnd v side x y, splitEnd v side y x) := rfl

omit [Fintype V] in
@[simp] theorem collapse_splitEdge (v : V) (side : V → Bool) (e : Sym2 V) :
    Sym2.map (collapseVertex v) (splitEdge v side e) = e := by
  refine Sym2.ind (fun x y => ?_) e
  simp

omit [Fintype V] in
theorem splitEdge_injective (v : V) (side : V → Bool) : Function.Injective (splitEdge v side) := by
  intro e d heq
  have h := congrArg (Sym2.map (collapseVertex v)) heq
  simpa using h

/-- Splitting an edge does not manufacture or delete any edges. -/
def splitGraph (G : SimpleGraph V) (v : V) (side : V → Bool) : SimpleGraph (V ⊕ Unit) :=
  SimpleGraph.fromEdgeSet (splitEdge v side '' G.edgeSet)

omit [Fintype V] in
theorem splitGraph_edgeSet (G : SimpleGraph V) (v : V) (side : V → Bool) :
    (splitGraph G v side).edgeSet = splitEdge v side '' G.edgeSet := by
  rw [splitGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Set.mem_image, Sym2.mem_diagSet]
  constructor
  · exact fun h => h.1
  · rintro ⟨d, hd, rfl⟩
    refine ⟨⟨d, hd, rfl⟩, ?_⟩
    intro hdiag
    have hcollapsed : (Sym2.map (collapseVertex v) (splitEdge v side d)).IsDiag := hdiag.map
    rw [collapse_splitEdge] at hcollapsed
    exact (G.not_isDiag_of_mem_edgeSet hd) hcollapsed

omit [Fintype V] in
theorem splitGraph_edge_card (G : SimpleGraph V) (v : V) (side : V → Bool) :
    Nat.card (splitGraph G v side).edgeSet = Nat.card G.edgeSet := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, splitGraph_edgeSet]
  exact Set.ncard_image_of_injective _ (splitEdge_injective v side)

/-- A face containing `v` can be split iff its other two vertices choose
the same side; a face not containing `v` needs no extra condition. -/
def Triangle.SplitCompatible (v : V) (side : V → Bool) (t : Triangle V) : Prop :=
  (t.a = v → side t.b = side t.c) ∧
  (t.b = v → side t.c = side t.a) ∧
  (t.c = v → side t.a = side t.b)

def Triangle.split (v : V) (side : V → Bool) (t : Triangle V) : Triangle (V ⊕ Unit) :=
  let other := if t.a = v then t.b else t.a
  ⟨splitEnd v side t.a other, splitEnd v side t.b other, splitEnd v side t.c other⟩

omit [Fintype V] in
/-- Each split face uses the images of the very same three original edges. -/
theorem Triangle.split_edges (G : SimpleGraph V) (v : V) (side : V → Bool)
    (t : Triangle V) (ht : t.Valid G) (hc : t.SplitCompatible v side) :
    (t.split v side).edges = t.edges.image (splitEdge v side) := by
  rcases t with ⟨a,b,c⟩
  rcases ht with ⟨hab, hbc, hca⟩
  rcases hc with ⟨hca', hcb', hcc'⟩
  by_cases ha : a = v
  · have hb : b ≠ v := by intro h; exact hab.ne (ha.trans h.symm)
    have hc : c ≠ v := by intro h; exact hca.ne (h.trans ha.symm)
    have hside := hca' ha
    simp [Triangle.split, Triangle.edges, splitEnd, ha, hb, hc, hside]
  · by_cases hb : b = v
    · have hc : c ≠ v := by intro h; exact hbc.ne (hb.trans h.symm)
      have hside := hcb' hb
      simp [Triangle.split, Triangle.edges, splitEnd, ha, hb, hc, hside]
    · by_cases hc : c = v
      · have hside := hcc' hc
        simp [Triangle.split, Triangle.edges, splitEnd, ha, hb, hc, hside]
      · simp [Triangle.split, Triangle.edges, splitEnd, ha, hb, hc]

omit [Fintype V] in
theorem Triangle.split_valid (G : SimpleGraph V) (v : V) (side : V → Bool)
    (t : Triangle V) (ht : t.Valid G) (hc : t.SplitCompatible v side) :
    (t.split v side).Valid (splitGraph G v side) := by
  apply ((t.split v side).valid_iff_edges_subset (splitGraph G v side)).mpr
  intro e he
  rw [t.split_edges G v side ht hc] at he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  rw [splitGraph_edgeSet]
  exact ⟨d, (t.valid_iff_edges_subset G).mp ht d hd, rfl⟩

omit [Fintype V] in
/-- The free-edge condition transports without changing a face or edge ID. -/
theorem split_free_edges {F : Type*} [DecidableEq F] (tri : F → Triangle V)
    (faces : Finset F) (G : SimpleGraph V) (v : V) (side : V → Bool)
    (hvalid : ∀ f ∈ faces, (tri f).Valid G)
    (hcompat : ∀ f ∈ faces, (tri f).SplitCompatible v side)
    (hfree : ∀ s ⊆ faces, s.Nonempty →
      ∃ e, (s.filter (fun f => e ∈ (tri f).edges)).card = 1) :
    ∀ s ⊆ faces, s.Nonempty →
      ∃ e, (s.filter (fun f => e ∈ ((tri f).split v side).edges)).card = 1 := by
  classical
  intro s hs hne
  obtain ⟨e, he⟩ := hfree s hs hne
  refine ⟨splitEdge v side e, ?_⟩
  have heq : (s.filter (fun f => splitEdge v side e ∈ ((tri f).split v side).edges)) =
      s.filter (fun f => e ∈ (tri f).edges) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hedge⟩
      rw [(tri f).split_edges G v side (hvalid f (hs hf)) (hcompat f (hs hf))] at hedge
      obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hedge
      have : d = e := (splitEdge_injective v side) hde
      exact ⟨hf, this ▸ hd⟩
    · rintro ⟨hf, hedge⟩
      rw [(tri f).split_edges G v side (hvalid f (hs hf)) (hcompat f (hs hf))]
      exact ⟨hf, Finset.mem_image_of_mem _ hedge⟩
  rw [heq]
  exact he

/-- A connected two-copy split contradicts the original Euler equality. -/
theorem no_connected_two_way_split {F : Type*} [DecidableEq F]
    (tri : F → Triangle V) (faces : Finset F) (G : SimpleGraph V)
    (v : V) (side : V → Bool)
    (hvalid : ∀ f ∈ faces, (tri f).Valid G)
    (hcompat : ∀ f ∈ faces, (tri f).SplitCompatible v side)
    (hfree : ∀ s ⊆ faces, s.Nonempty →
      ∃ e, (s.filter (fun f => e ∈ (tri f).edges)).card = 1)
    (heuler : Fintype.card V + faces.card = Nat.card G.edgeSet + 1) :
    ¬ (splitGraph G v side).Connected := by
  intro hconn
  have hfree' := split_free_edges tri faces G v side hvalid hcompat hfree
  have hvalid' : ∀ f ∈ faces, ((tri f).split v side).Valid (splitGraph G v side) := by
    intro f hf
    exact (tri f).split_valid G v side (hvalid f hf) (hcompat f hf)
  have hbound := free_triangle_euler_bound (fun f => (tri f).split v side) faces
    hfree' (splitGraph G v side) hconn hvalid'
  rw [Fintype.card_sum, Fintype.card_unit, splitGraph_edge_card] at hbound
  omega

end DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

/-! Connected face adjacency implies a connected triangular skeleton when
every vertex belongs to an actual face. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open SimpleGraph

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

omit [Fintype V] in
theorem Triangle.edge_endpoint_mem (t : Triangle V) {e : Sym2 V} {x : V}
    (he : e ∈ t.edges) (hx : x ∈ e) : x ∈ t.vertices := by
  simp only [Triangle.edges, Finset.mem_insert, Finset.mem_singleton] at he
  simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton]
  rcases he with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hx <;> tauto

omit [Fintype V] in
theorem Triangle.card_vertices (G : SimpleGraph V) (t : Triangle V)
    (ht : t.Valid G) : t.vertices.card = 3 := by
  rcases ht with ⟨hab,hbc,hca⟩
  simp [Triangle.vertices, hab.ne, hbc.ne, 
    Ne.symm hca.ne]

omit [Fintype V] in
/-- Two different edges of a triangle cover all three of its vertices. -/
theorem Triangle.two_edges_cover_vertices (t : Triangle V) {e d : Sym2 V}
    (he : e ∈ t.edges) (hd : d ∈ t.edges) (hne : e ≠ d)
    {x : V} (hx : x ∈ t.vertices) : x ∈ e ∨ x ∈ d := by
  rcases t with ⟨a,b,c⟩
  simp only [Triangle.edges, Finset.mem_insert, Finset.mem_singleton] at he hd
  simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases he with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    simp_all only [Sym2.mem_iff] <;> aesop

omit [Fintype V] in
/-- Actual triangular faces sharing two different edges have the same site
set; no planarity or orientation assumption is needed for this fact. -/
theorem Triangle.eq_vertices_of_two_shared_edges (G : SimpleGraph V)
    (t u : Triangle V) (ht : t.Valid G) (hu : u.Valid G)
    {e d : Sym2 V} (hne : e ≠ d)
    (hte : e ∈ t.edges) (hue : e ∈ u.edges)
    (htd : d ∈ t.edges) (hud : d ∈ u.edges) : t.vertices = u.vertices := by
  have hsub : t.vertices ⊆ u.vertices := by
    intro x hx
    rcases t.two_edges_cover_vertices hte htd hne hx with h | h
    · exact u.edge_endpoint_mem hue h
    · exact u.edge_endpoint_mem hud h
  apply Finset.eq_of_subset_of_card_le hsub
  rw [t.card_vertices G ht, u.card_vertices G hu]

omit [Fintype V] in
theorem Triangle.vertex_reachable (G : SimpleGraph V) (t : Triangle V)
    (ht : t.Valid G) {x : V} (hx : x ∈ t.vertices) : G.Reachable t.a x := by
  simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact SimpleGraph.Reachable.rfl
  · exact ht.1.reachable
  · exact ht.2.2.symm.reachable

omit [Fintype F] [DecidableEq F] in
omit [Fintype V] in
/-- The representatives of any pair of face-adjacent triangles are
connected in their common skeleton. -/
theorem face_adjacent_representatives_reachable (tri : F → Triangle V)
    (G : SimpleGraph V) (ht : ∀ f, (tri f).Valid G) {f g : F}
    (hfg : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (tri f).edges)).Adj f g) :
    G.Reachable (tri f).a (tri g).a := by
  obtain ⟨_, e, hef, heg⟩ := hfg
  have hxf : e.out.1 ∈ (tri f).vertices :=
    (tri f).edge_endpoint_mem hef (Sym2.out_fst_mem e)
  have hxg : e.out.1 ∈ (tri g).vertices :=
    (tri g).edge_endpoint_mem heg (Sym2.out_fst_mem e)
  exact ((tri f).vertex_reachable G (ht f) hxf).trans
    ((tri g).vertex_reachable G (ht g) hxg).symm

omit [Fintype F] [DecidableEq F] [Fintype V] in
theorem face_reachable_representatives_reachable (tri : F → Triangle V)
    (G : SimpleGraph V) (ht : ∀ f, (tri f).Valid G) {f g : F}
    (hfg : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (tri f).edges)).Reachable f g) :
    G.Reachable (tri f).a (tri g).a := by
  obtain ⟨p⟩ := hfg
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons h p ih => exact (face_adjacent_representatives_reachable tri G ht h).trans ih

omit [Fintype F] [DecidableEq F] [Fintype V] in
theorem connected_skeleton_of_faces (tri : F → Triangle V) (G : SimpleGraph V)
    (ht : ∀ f, (tri f).Valid G)
    (hcover : ∀ x, ∃ f, x ∈ (tri f).vertices)
    (hfaces : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (tri f).edges)).Connected) :
    G.Connected := by
  obtain ⟨f₀⟩ := hfaces.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨(tri f₀).a, ?_⟩
  intro x
  obtain ⟨f, hf⟩ := hcover x
  exact (face_reachable_representatives_reachable tri G ht (hfaces.preconnected f₀ f)).trans
    ((tri f).vertex_reachable G (ht f) hf)

end DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

/-! A binary split preserving triangle edge identities also preserves face
adjacency.  A connected face family and vertex coverage then force the split
skeleton to be connected, contradicting Euler equality. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open SimpleGraph

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] [Fintype V] in
theorem split_faceGraph_eq (tri : F → Triangle V) (G : SimpleGraph V)
    (v : V) (side : V → Bool) (ht : ∀ f, (tri f).Valid G)
    (hc : ∀ f, (tri f).SplitCompatible v side) :
    DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (tri f).edges) =
      DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ ((tri f).split v side).edges) := by
  classical
  ext f g
  constructor
  · rintro ⟨hne, e, hef, heg⟩
    refine ⟨hne, splitEdge v side e, ?_, ?_⟩
    · change splitEdge v side e ∈ ((tri f).split v side).edges
      rw [(tri f).split_edges G v side (ht f) (hc f)]
      exact Finset.mem_image_of_mem _ hef
    · change splitEdge v side e ∈ ((tri g).split v side).edges
      rw [(tri g).split_edges G v side (ht g) (hc g)]
      exact Finset.mem_image_of_mem _ heg
  · rintro ⟨hne, e, hef, heg⟩
    rw [(tri f).split_edges G v side (ht f) (hc f)] at hef
    rw [(tri g).split_edges G v side (ht g) (hc g)] at heg
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hef
    obtain ⟨d', hd', hde⟩ := Finset.mem_image.mp heg
    have : d' = d := (splitEdge_injective v side) hde
    subst d'
    exact ⟨hne, d, hd, hd'⟩

/-- A hypothetical nontrivial link partition would provide compatible
triangles and coverage of both copies; the resulting connected split is
impossible under the original Euler equality and free-edge property. -/
theorem no_face_compatible_binary_split (tri : F → Triangle V) (G : SimpleGraph V)
    (v : V) (side : V → Bool)
    (ht : ∀ f, (tri f).Valid G)
    (hc : ∀ f, (tri f).SplitCompatible v side)
    (hfree : ∀ s : Finset F, s.Nonempty →
      ∃ e, (s.filter (fun f => e ∈ (tri f).edges)).card = 1)
    (hfaces : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (tri f).edges)).Connected)
    (hcover : ∀ x : V ⊕ Unit, ∃ f, x ∈ ((tri f).split v side).vertices)
    (heuler : Fintype.card V + Fintype.card F = Nat.card G.edgeSet + 1) : False := by
  classical
  have ht' : ∀ f, ((tri f).split v side).Valid (splitGraph G v side) :=
    fun f => (tri f).split_valid G v side (ht f) (hc f)
  have hfaces' : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f e => e ∈ ((tri f).split v side).edges)).Connected := by
    rw [← split_faceGraph_eq tri G v side ht hc]
    exact hfaces
  have hconn := connected_skeleton_of_faces (fun f => (tri f).split v side)
    (splitGraph G v side) ht' hcover hfaces'
  have hfree' : ∀ s ⊆ (Finset.univ : Finset F), s.Nonempty →
      ∃ e, (s.filter (fun f => e ∈ (tri f).edges)).card = 1 := by
    intro s _ hs
    exact hfree s hs
  have h := no_connected_two_way_split tri Finset.univ G v side
    (by simpa using ht) (by simpa using hc) hfree' (by simpa using heuler)
  exact h hconn

end DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

/-! A disconnected vertex link yields a compatible binary split of the
original triangular complex. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open SimpleGraph

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

def triangleLinkGraph (tri : F → Triangle V) (v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
    ∃ f, v ∈ (tri f).vertices ∧ x ∈ (tri f).vertices ∧ y ∈ (tri f).vertices
  symm := ⟨by
    intro x y h
    obtain ⟨hne, hx, hy, f, hvf, hxf, hyf⟩ := h
    exact ⟨hne.symm, hy, hx, f, hvf, hyf, hxf⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

omit [Fintype V] [Fintype F] [DecidableEq F] in
private theorem reachable_iff_of_link_adj (tri : F → Triangle V) (v a x y : V)
    (hxy : (triangleLinkGraph tri v).Adj x y) :
    (triangleLinkGraph tri v).Reachable a x ↔
      (triangleLinkGraph tri v).Reachable a y :=
  ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩

omit [Fintype V] in
theorem Triangle.split_preserves_inl (v : V) (side : V → Bool) (t : Triangle V)
    {x : V} (hx : x ≠ v) (hmem : x ∈ t.vertices) :
    Sum.inl x ∈ (t.split v side).vertices := by
  rcases t with ⟨a,b,c⟩
  simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    simp [Triangle.split, Triangle.vertices, splitEnd, hx]

omit [Fintype V] in
theorem Triangle.split_contains_copy (G : SimpleGraph V) (v : V) (side : V → Bool)
    (t : Triangle V) (ht : t.Valid G) (hc : t.SplitCompatible v side)
    {y : V} (hy : y ≠ v) (hv : v ∈ t.vertices) (hmem : y ∈ t.vertices) :
    (if side y then Sum.inr () else Sum.inl v) ∈ (t.split v side).vertices := by
  rcases t with ⟨a,b,c⟩
  rcases ht with ⟨hab,hbc,hca⟩
  rcases hc with ⟨hca',hcb',hcc'⟩
  simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hv hmem
  rcases hv with ha | hb | hc
  · subst a
    have hb : b ≠ v := hab.ne.symm
    have hc : c ≠ v := hca.ne
    have hside := hca' rfl
    rcases hmem with h | h | h
    · exact False.elim (hy h)
    · subst y
      simp [Triangle.split, Triangle.vertices, splitEnd, hb, hc]
    · subst y
      simp [Triangle.split, Triangle.vertices, splitEnd, hb, hc, hside]
  · subst b
    have ha : a ≠ v := hab.ne
    have hc : c ≠ v := hbc.ne.symm
    have hside := hcb' rfl
    rcases hmem with h | h | h
    · subst y
      simp [Triangle.split, Triangle.vertices, splitEnd, ha, hc]
    · exact False.elim (hy h)
    · subst y
      simp [Triangle.split, Triangle.vertices, splitEnd, ha, hc, hside]
  · subst c
    have ha : a ≠ v := hca.ne.symm
    have hb : b ≠ v := hbc.ne
    have hside := hcc' rfl
    rcases hmem with h | h | h
    · subst y
      simp [Triangle.split, Triangle.vertices, splitEnd, ha, hb]
    · subst y
      simp [Triangle.split, Triangle.vertices, splitEnd, ha, hb, hside]
    · exact False.elim (hy h)

/-- The link is connected on actual neighbors whenever all faces and edges
retain their geometric identity, faces are connected, free-edge elimination
holds, and the original skeleton has Euler characteristic one. -/
theorem actual_neighbor_link_connected (tri : F → Triangle V) (G : SimpleGraph V)
    (v : V)
    (ht : ∀ f, (tri f).Valid G)
    (hvertex : ∀ x : V, ∃ f, x ∈ (tri f).vertices)
    (hedge : ∀ x y, G.Adj x y → ∃ f,
      x ∈ (tri f).vertices ∧ y ∈ (tri f).vertices)
    (hfree : ∀ s : Finset F, s.Nonempty →
      ∃ e, (s.filter (fun f => e ∈ (tri f).edges)).card = 1)
    (hfaces : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (tri f).edges)).Connected)
    (heuler : Fintype.card V + Fintype.card F = Nat.card G.edgeSet + 1) :
    ∀ a b, G.Adj v a → G.Adj v b → (triangleLinkGraph tri v).Reachable a b := by
  classical
  intro a b hva hvb
  by_contra hnot
  let side : V → Bool := fun x => decide ((triangleLinkGraph tri v).Reachable a x)
  have ha : side a = true := by simp [side]
  have hb : side b = false := by simp [side, hnot]
  have hcompat : ∀ f, (tri f).SplitCompatible v side := by
    intro f
    let t := tri f
    have hvalid := ht f
    rcases hvalid with ⟨hab,hbc,hca⟩
    constructor
    · intro ha'
      have hlink : (triangleLinkGraph tri v).Adj t.b t.c := by
        refine ⟨hbc.ne, ?_, ?_, f, ?_, ?_, ?_⟩
        · exact fun h => hab.ne (ha'.trans h.symm)
        · exact fun h => hca.ne (h.trans ha'.symm)
        · simp [Triangle.vertices, ← ha']
        · simp [Triangle.vertices, t]
        · simp [Triangle.vertices, t]
      change decide ((triangleLinkGraph tri v).Reachable a t.b) =
        decide ((triangleLinkGraph tri v).Reachable a t.c)
      exact decide_eq_decide.mpr (reachable_iff_of_link_adj tri v a t.b t.c hlink)
    constructor
    · intro hb'
      have hlink : (triangleLinkGraph tri v).Adj t.c t.a := by
        refine ⟨hca.ne, ?_, ?_, f, ?_, ?_, ?_⟩
        · exact fun h => hbc.ne (hb'.trans h.symm)
        · exact fun h => hab.ne (h.trans hb'.symm)
        · simp [Triangle.vertices, ← hb']
        · simp [Triangle.vertices, t]
        · simp [Triangle.vertices, t]
      change decide ((triangleLinkGraph tri v).Reachable a t.c) =
        decide ((triangleLinkGraph tri v).Reachable a t.a)
      exact decide_eq_decide.mpr (reachable_iff_of_link_adj tri v a t.c t.a hlink)
    · intro hc'
      have hlink : (triangleLinkGraph tri v).Adj t.a t.b := by
        refine ⟨hab.ne, ?_, ?_, f, ?_, ?_, ?_⟩
        · exact fun h => hca.ne (hc'.trans h.symm)
        · exact fun h => hbc.ne (h.trans hc'.symm)
        · simp [Triangle.vertices, ← hc']
        · simp [Triangle.vertices, t]
        · simp [Triangle.vertices, t]
      change decide ((triangleLinkGraph tri v).Reachable a t.a) =
        decide ((triangleLinkGraph tri v).Reachable a t.b)
      exact decide_eq_decide.mpr (reachable_iff_of_link_adj tri v a t.a t.b hlink)
  have hcover : ∀ x : V ⊕ Unit, ∃ f, x ∈ ((tri f).split v side).vertices := by
    intro x
    cases x with
    | inl x =>
      by_cases hx : x = v
      · subst x
        obtain ⟨f, hv, hmem⟩ := hedge v b hvb
        have h := (tri f).split_contains_copy G v side (ht f) (hcompat f)
          hvb.ne.symm hv hmem
        exact ⟨f, by simpa [hb] using h⟩
      · obtain ⟨f, hf⟩ := hvertex x
        exact ⟨f, (tri f).split_preserves_inl v side hx hf⟩
    | inr x =>
      cases x
      obtain ⟨f, hv, hmem⟩ := hedge v a hva
      have h := (tri f).split_contains_copy G v side (ht f) (hcompat f)
        hva.ne.symm hv hmem
      exact ⟨f, by simpa [ha] using h⟩
  exact no_face_compatible_binary_split tri G v side ht hcompat hfree hfaces hcover heuler

end DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
