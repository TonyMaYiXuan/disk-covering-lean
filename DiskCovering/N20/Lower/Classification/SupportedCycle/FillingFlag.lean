module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.CycleFilling
public import DiskCovering.N20.Lower.Classification.SupportedCycle.OwnerBudget
meta import DiskCovering.N20.Lower.Classification.SupportedCycle.CycleFilling
meta import DiskCovering.N20.Lower.Classification.SupportedCycle.OwnerBudget

@[expose] public section

/-! The selected filling inherits three-clique closure from the actual
Voronoi graph. If the genuine triangle lay outside the filling, all three
of its edges would lie on the selected simple boundary ring, impossible
for the actual six-, seven- or eight-vertex ring. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle

open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler
noncomputable section

def RingEdge {k m : ℕ} (v : Fin k → Fin m) (a b : Fin m) : Prop :=
  ∃ i : Fin k,s(a,b)=s(v i,v (finRotate k i))

def RingAdjacent {k : ℕ} (a b : Fin k) : Prop :=
  b=finRotate k a ∨ a=finRotate k b

instance {k : ℕ} (a b : Fin k) : Decidable (RingAdjacent a b) := by
  unfold RingAdjacent
  infer_instance

theorem small_ring_triangle_free : ∀ k : Fin 9,4 ≤ k.val →
    ∀ a b c : Fin k.val,a ≠ b → b ≠ c → a ≠ c →
      RingAdjacent a b → RingAdjacent b c → RingAdjacent c a → False := by
  native_decide

theorem ringEdge_vertex {k m : ℕ} {v : Fin k → Fin m} {a b : Fin m}
    (h : RingEdge v a b) : ∃ i,v i=a := by
  obtain ⟨i,hi⟩ := h
  rcases Sym2.eq_iff.mp hi with h | h
  · exact ⟨i,h.1.symm⟩
  · exact ⟨finRotate k i,h.1.symm⟩

theorem ringEdge_on_indices {k m : ℕ} {v : Fin k → Fin m}
    (hv : Function.Injective v) {a b : Fin k}
    (h : RingEdge v (v a) (v b)) : RingAdjacent a b := by
  obtain ⟨i,hi⟩ := h
  rcases Sym2.eq_iff.mp hi with h | h
  · have ha := hv h.1
    have hb := hv h.2
    exact Or.inl (by rw [ha]; exact hb)
  · have ha := hv h.1
    have hb := hv h.2
    exact Or.inr (by rw [hb]; exact ha)

theorem ring_three_edges_impossible {k m : ℕ} {v : Fin k → Fin m}
    (hk0 : 4 ≤ k) (hk1 : k ≤ 8) (hv : Function.Injective v)
    {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hAB : RingEdge v a b) (hBC : RingEdge v b c) (hCA : RingEdge v c a) : False := by
  obtain ⟨i,hi⟩ := ringEdge_vertex hAB
  obtain ⟨j,hj⟩ := ringEdge_vertex hBC
  obtain ⟨l,hl⟩ := ringEdge_vertex hCA
  have hij : i ≠ j := by intro h; subst j; exact hab (hi.symm.trans hj)
  have hjl : j ≠ l := by intro h; subst l; exact hbc (hj.symm.trans hl)
  have hil : i ≠ l := by intro h; subst l; exact hac (hi.symm.trans hl)
  apply small_ring_triangle_free ⟨k,by omega⟩ hk0 i j l hij hjl hil
  · apply ringEdge_on_indices hv
    simpa only [hi,hj] using hAB
  · apply ringEdge_on_indices hv
    simpa only [hj,hl] using hBC
  · apply ringEdge_on_indices hv
    simpa only [hl,hi] using hCA

namespace GuardedCycle

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

theorem face_pair_on_ring_of_other_outside
    (f g : ActualFace D.prepared.center) (hf : f ∈ E.filling) (hg : g ∉ E.filling)
    (i j : Fin D.prepared.m) (hij : i ≠ j)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hig : i ∈ g.val) (hjg : j ∈ g.val) :
    RingEdge E.vertex i j := by
  classical
  let e := edgeOfFacePair D.prepared.toPreparedCover f i j hij hif hjf
  have hfcoeff : E.fillingCoeff f ≠ 0 := (Finset.mem_filter.mp hf).2
  have hgcoeff : E.fillingCoeff g=0 := by
    simpa only [filling,selectedFilling,Finset.mem_filter,Finset.mem_univ,true_and,
      not_not] using hg
  have he : E.chain e ≠ 0 := by
    intro hezero
    have heq := filling_coeff_eq_on_pair D.prepared.toPreparedCover
      E.fillingCoeff E.chain E.fillingCoeff_boundary f g i j hij hif hjf hig hjg hezero
    exact hfcoeff (heq.trans hgcoeff)
  obtain ⟨q,hq⟩ := (E.chain_nonzero_iff e).1 he
  exact ⟨q,hq⟩

/-- Three actual pair witnesses produce actual adjacency, and the global
irredundant-triangle theorem can therefore be used without identifying a
canonical face in advance. -/
theorem filling_clique_closed (hRU : R ≤ radiusUpper)
    (hclique : ∀ a b c : Fin D.prepared.m,a ≠ b → b ≠ c → a ≠ c →
      VoronoiAdjacent D.prepared.center a b → VoronoiAdjacent D.prepared.center b c →
      VoronoiAdjacent D.prepared.center c a →
      ∃ f : ActualFace D.prepared.center,f.val={a,b,c})
    (a b c : Fin D.prepared.m) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (fAB fBC fCA : ActualFace D.prepared.center)
    (hfAB : fAB ∈ E.filling) (hfBC : fBC ∈ E.filling) (hfCA : fCA ∈ E.filling)
    (haAB : a ∈ fAB.val) (hbAB : b ∈ fAB.val)
    (hbBC : b ∈ fBC.val) (hcBC : c ∈ fBC.val)
    (hcCA : c ∈ fCA.val) (haCA : a ∈ fCA.val) :
    ∃ f ∈ E.filling,f.val={a,b,c} := by
  have hadj {i j : Fin D.prepared.m} (hij : i ≠ j)
      (f : ActualFace D.prepared.center) (hi : i ∈ f.val) (hj : j ∈ f.val) :
      VoronoiAdjacent D.prepared.center i j :=
    ⟨hij,f.witness,f.witness_mem D.prepared.general_position.no_three i hi,
      f.witness_mem D.prepared.general_position.no_three j hj⟩
  obtain ⟨f,hf⟩ := hclique a b c hab hbc hac
    (hadj hab fAB haAB hbAB) (hadj hbc fBC hbBC hcBC) (hadj hac.symm fCA hcCA haCA)
  by_cases hmem : f ∈ E.filling
  · exact ⟨f,hmem,hf⟩
  have ha : a ∈ f.val := by rw [hf]; simp
  have hb : b ∈ f.val := by rw [hf]; simp
  have hc : c ∈ f.val := by rw [hf]; simp
  have hAB := E.face_pair_on_ring_of_other_outside fAB f hfAB hmem a b hab haAB hbAB ha hb
  have hBC := E.face_pair_on_ring_of_other_outside fBC f hfBC hmem b c hbc hbBC hcBC hb hc
  have hCA := E.face_pair_on_ring_of_other_outside fCA f hfCA hmem c a hac.symm hcCA haCA hc ha
  have hk4 : 4 ≤ E.k := by
    have hshape := E.shape hRU
    rcases hshape with ⟨_,h | h⟩ | ⟨_,h | h⟩ | ⟨_,h,_⟩ <;> omega
  have hk8 : E.k ≤ 8 := by have hB := D.owners_lower; have hk := E.total_budget; omega
  exact False.elim (ring_three_edges_impossible hk4 hk8 E.cycle.vertex_injective
    hab hbc hac hAB hBC hCA)

end GuardedCycle
end
end DiskCovering.N20.Lower.Classification.SupportedCycle
