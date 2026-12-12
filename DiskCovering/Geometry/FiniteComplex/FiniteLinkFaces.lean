module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkDegree

@[expose] public section

/-! An ordered active-link edge list represents exactly the original
incident triangular faces, in both directions. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open SimpleGraph
open scoped Classical

noncomputable section

variable {V F : Type*} [DecidableEq V] [Fintype F] [DecidableEq F]

theorem Triangle.vertices_eq_three (G : SimpleGraph V) (t : Triangle V) (ht : t.Valid G)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : v ∈ t.vertices) (ha : a ∈ t.vertices) (hb : b ∈ t.vertices) :
    t.vertices = {v,a,b} := by
  have hsub : ({v,a,b} : Finset V) ⊆ t.vertices := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [t.card_vertices G ht]
  simp [hva, hvb, hab]

theorem Triangle.exists_other_two (G : SimpleGraph V) (t : Triangle V) (ht : t.Valid G)
    (v : V) (hv : v ∈ t.vertices) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ t.vertices = {v,a,b} := by
  rcases t with ⟨x,y,z⟩
  rcases ht with ⟨hxy,hyz,hzx⟩
  simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨y,z,hyz.ne,hxy,hzx.symm,rfl⟩
  · refine ⟨z,x,hzx.ne,hyz,hxy.symm,?_⟩
    ext w
    simp [Triangle.vertices, or_comm, or_left_comm]
  · refine ⟨x,y,hxy.ne,hzx,hyz.symm,?_⟩
    ext w
    simp [Triangle.vertices, or_comm, or_left_comm]

omit [DecidableEq F] in
/-- `pairs` may be path pairs or path pairs followed by the closing pair.
The equality states that all and only genuine incident face vertex sets
are represented. -/
theorem incident_faces_eq_link_pairs (tri : F → Triangle V) (G : SimpleGraph V)
    (v : V) (hvalid : ∀ f, (tri f).Valid G)
    (pairs : List ({x : V // G.Adj v x} × {x : V // G.Adj v x}))
    (hedges : ∀ a b, (activeLinkGraph tri G v).Adj a b ↔
      s(a,b) ∈ pairs.map (fun ab => s(ab.1,ab.2))) :
    (Finset.univ.filter (fun f => v ∈ (tri f).vertices)).image (fun f => (tri f).vertices) =
      (pairs.map (fun ab => ({v,ab.1.val,ab.2.val} : Finset V))).toFinset := by
  ext s
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨f,hvf,rfl⟩
    obtain ⟨a,b,hab,hva,hvb,htri⟩ := (tri f).exists_other_two G (hvalid f) v hvf
    let a' : {x : V // G.Adj v x} := ⟨a,hva⟩
    let b' : {x : V // G.Adj v x} := ⟨b,hvb⟩
    have hlink : (activeLinkGraph tri G v).Adj a' b' := by
      change (triangleLinkGraph tri v).Adj a b
      refine ⟨hab,hva.ne.symm,hvb.ne.symm,f,hvf,?_,?_⟩
      · rw [htri]; simp
      · rw [htri]; simp
    have he := (hedges a' b').mp hlink
    obtain ⟨⟨x,y⟩,hxy,heq⟩ := List.mem_map.mp he
    have heq' : (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') := by
      simpa [Sym2.eq_iff] using heq
    refine ⟨(x,y),hxy,?_⟩
    rcases heq' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact htri.symm
    · rw [htri]
      ext w
      simp [a', b', or_comm]
  · rintro ⟨⟨a,b⟩,hab,rfl⟩
    have he : s(a,b) ∈ pairs.map (fun ab => s(ab.1,ab.2)) :=
      List.mem_map.mpr ⟨(a,b),hab,rfl⟩
    have hlink := (hedges a b).mpr he
    change (triangleLinkGraph tri v).Adj a.val b.val at hlink
    obtain ⟨hne, hav, hbv, f, hvf, haf, hbf⟩ := hlink
    refine ⟨f,hvf,?_⟩
    exact (tri f).vertices_eq_three G (hvalid f) hav.symm hbv.symm hne hvf haf hbf

end
end DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
