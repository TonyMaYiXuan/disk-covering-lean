module

public import DiskCovering.Geometry.FiniteComplex.FiniteLink

@[expose] public section

/-! Incidence counts give the degrees of a triangular-complex link. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open SimpleGraph
open scoped Classical

noncomputable section

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- A third vertex, defined on all triangles so that it can be used in a
finite image. Its specifications are only asserted for valid triangles. -/
noncomputable def Triangle.thirdVertex (t : Triangle V) (v a : V) : V :=
  if h : ∃ x, x ∈ t.vertices ∧ x ≠ v ∧ x ≠ a then Classical.choose h else v

omit [Fintype V] in
theorem Triangle.exists_third (G : SimpleGraph V) (t : Triangle V)
    (ht : t.Valid G) (v a : V) (hva : v ≠ a)
    (hv : v ∈ t.vertices) (ha : a ∈ t.vertices) :
    ∃ x, x ∈ t.vertices ∧ x ≠ v ∧ x ≠ a := by
  classical
  have hsub : ({v,a} : Finset V) ⊆ t.vertices := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : (t.vertices \ ({v,a} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, t.card_vertices G ht]
    simp [hva]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hcard
  have hmem : x ∈ t.vertices \ ({v,a} : Finset V) := by rw [hx]; simp
  have h := Finset.mem_sdiff.mp hmem
  have hne : x ≠ v ∧ x ≠ a := by simpa using h.2
  exact ⟨x, h.1, hne⟩

omit [Fintype V] in
theorem Triangle.third_spec (G : SimpleGraph V) (t : Triangle V)
    (ht : t.Valid G) (v a : V) (hva : v ≠ a)
    (hv : v ∈ t.vertices) (ha : a ∈ t.vertices) :
    t.thirdVertex v a ∈ t.vertices ∧ t.thirdVertex v a ≠ v ∧
      t.thirdVertex v a ≠ a ∧ t.vertices = {v, a, t.thirdVertex v a} := by
  classical
  have hex := t.exists_third G ht v a hva hv ha
  have hthird : t.thirdVertex v a ∈ t.vertices ∧ t.thirdVertex v a ≠ v ∧
      t.thirdVertex v a ≠ a := by
    simpa only [Triangle.thirdVertex, dite_eq_left hex] using Classical.choose_spec hex
  refine ⟨hthird.1, hthird.2.1, hthird.2.2, ?_⟩
  have hsub : ({v,a,t.thirdVertex v a} : Finset V) ⊆ t.vertices := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv
    · exact ha
    · exact hthird.1
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [t.card_vertices G ht]
  simp [hva, Ne.symm hthird.2.1,
    Ne.symm hthird.2.2]

omit [DecidableEq F] in
/-- Each link edge at `a` corresponds to exactly one original triangle
containing `v` and `a`; triangle identities are not discarded. -/
theorem triangleLink_degree (tri : F → Triangle V) (G : SimpleGraph V)
    (v a : V) (hva : v ≠ a) (hvalid : ∀ f, (tri f).Valid G)
    (hunique : ∀ f g, (tri f).vertices = (tri g).vertices → f = g) :
    (triangleLinkGraph tri v).degree a =
      (Finset.univ.filter (fun f => v ∈ (tri f).vertices ∧ a ∈ (tri f).vertices)).card := by
  classical
  let Q : Finset F := Finset.univ.filter
    (fun f => v ∈ (tri f).vertices ∧ a ∈ (tri f).vertices)
  let other : F → V := fun f => (tri f).thirdVertex v a
  have hs (f : F) (hf : f ∈ Q) :
      other f ∈ (tri f).vertices ∧ other f ≠ v ∧ other f ≠ a ∧
        (tri f).vertices = {v,a,other f} := by
    have h := (Finset.mem_filter.mp hf).2
    exact (tri f).third_spec G (hvalid f) v a hva h.1 h.2
  have himage : Q.image other = (triangleLinkGraph tri v).neighborFinset a := by
    ext b
    rw [(triangleLinkGraph tri v).mem_neighborFinset a b]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f,hf,rfl⟩
      have h := hs f hf
      have hf' := (Finset.mem_filter.mp hf).2
      exact ⟨h.2.2.1.symm, hva.symm, h.2.1, f, hf'.1, hf'.2, h.1⟩
    · intro h
      obtain ⟨hba, hav, hbv, f, hvf, haf, hbf⟩ := h
      have hf : f ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, haf⟩
      have hspec := hs f hf
      have hbmem : b ∈ ({v,a,other f} : Finset V) := hspec.2.2.2 ▸ hbf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
      rcases hbmem with hb | hb | hb
      · exact False.elim (hbv hb)
      · exact False.elim (hba.symm hb)
      · exact ⟨f,hf,hb.symm⟩
  have hinj : Set.InjOn other Q := by
    intro f hf g hg hfg
    apply hunique
    rw [(hs f hf).2.2.2, (hs g hg).2.2.2, hfg]
  have hcard := Finset.card_image_of_injOn hinj
  rw [himage, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard

omit [Fintype V] in
/-- Any two different vertices of a valid triangle are joined by an edge of
its original skeleton. -/
theorem Triangle.adj_of_mem_vertices (G : SimpleGraph V) (t : Triangle V)
    (ht : t.Valid G) {x y : V} (hxy : x ≠ y)
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) : G.Adj x y := by
  rcases t with ⟨a,b,c⟩
  rcases ht with ⟨hab,hbc,hca⟩
  simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | exact hab | exact hab.symm | exact hbc | exact hbc.symm |
      exact hca | exact hca.symm

/-- The actual link lives on the neighbors of the selected original site. -/
def activeLinkGraph (tri : F → Triangle V) (G : SimpleGraph V) (v : V) :
    SimpleGraph {x : V // G.Adj v x} :=
  (triangleLinkGraph tri v).induce {x | G.Adj v x}

omit [Fintype F] [DecidableEq F] [Fintype V] in
theorem triangleLink_adj_active (tri : F → Triangle V) (G : SimpleGraph V)
    (hvalid : ∀ f, (tri f).Valid G) (v x y : V)
    (hxy : (triangleLinkGraph tri v).Adj x y) : G.Adj v x ∧ G.Adj v y := by
  obtain ⟨hne, hxv, hyv, f, hv, hx, hy⟩ := hxy
  exact ⟨(tri f).adj_of_mem_vertices G (hvalid f) hxv.symm hv hx,
    (tri f).adj_of_mem_vertices G (hvalid f) hyv.symm hv hy⟩

omit [Fintype F] [DecidableEq F] [Fintype V] in
theorem activeLinkGraph_connected (tri : F → Triangle V) (G : SimpleGraph V)
    (hvalid : ∀ f, (tri f).Valid G) (v : V)
    (hne : ∃ x, G.Adj v x)
    (hlink : ∀ a b, G.Adj v a → G.Adj v b →
      (triangleLinkGraph tri v).Reachable a b) : (activeLinkGraph tri G v).Connected := by
  classical
  have hwalk {a b : V} (p : (triangleLinkGraph tri v).Walk a b) :
      G.Adj v a → ∀ x ∈ p.support, G.Adj v x := by
    induction p with
    | nil => simp
    | cons h p ih =>
      intro ha x hx
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih (triangleLink_adj_active tri G hvalid v _ _ h).2 x hx
  obtain ⟨x,hx⟩ := hne
  have : Nonempty {x // G.Adj v x} := ⟨⟨x,hx⟩⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨p⟩ := hlink a.val b.val a.property b.property
  exact ⟨p.induce {x | G.Adj v x} (hwalk p a.property)⟩

omit [Fintype F] [DecidableEq F] in
theorem activeLinkGraph_degree (tri : F → Triangle V) (G : SimpleGraph V)
    (hvalid : ∀ f, (tri f).Valid G) (v : V) (a : {x : V // G.Adj v x}) :
    (activeLinkGraph tri G v).degree a = (triangleLinkGraph tri v).degree a.val := by
  classical
  apply SimpleGraph.degree_induce_of_neighborSet_subset
  intro x hx
  exact (triangleLink_adj_active tri G hvalid v a.val x hx).2

end
end DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
