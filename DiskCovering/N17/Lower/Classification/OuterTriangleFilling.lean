module

public import DiskCovering.N17.Lower.Classification.OuterChords

@[expose] public section

/-! An actual all-outer triangle with a nonboundary chord contains an
actual all-outer face; the inner graph is not cut by the outer cycle. -/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteLinkEuler
open Geometry.FiniteComplex.FiniteCycleFilling
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

open scoped Classical

namespace PreparedCover
open Geometry.Basic (length)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem outer_owner_not_inner (i : Fin G.boundary.count) :
    ¬ G.InnerSite (G.boundary.owner i) := by
  exact fun h => h ((G.boundary.owner_range _).mpr ⟨i, rfl⟩)

theorem next_injective : Function.Injective G.next := by
  intro i j h
  exact (finRotate G.boundary.count).injective
    (by simpa only [G.next_eq_finRotate] using h)

theorem boundaryPair_next (i : Fin G.boundary.count) :
    G.BoundaryPair (G.boundary.owner i) (G.boundary.owner (G.next i)) :=
  ⟨G.anchor i, G.anchor_unit i, G.anchor_left_cell i, G.anchor_right_cell i⟩

/-- Any chain carried only by outer edges is invisible in every inner
star.  The actual supported Hamiltonian cycle joins all those stars. -/
theorem filling_constant_on_inner_incident_faces
    (S : SupportedCycle G) (coeff : G.Face → ZMod 2)
    (z : ActualEdge G.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = z)
    (hz : ∀ v, G.InnerSite v → ∀ e : ActualEdge G.centers, v ∈ e.val → z e = 0) :
    ∃ color : ZMod 2, ∀ f : G.Face,
      (∃ v ∈ f.val, G.InnerSite v) → coeff f = color := by
  let zero : Fin S.cycle.length := ⟨0, by have := S.length_ge_three; omega⟩
  have hstar (i : Fin S.cycle.length) (f g : G.Face)
      (hf : S.cycle.vertex i ∈ f.val) (hg : S.cycle.vertex i ∈ g.val) :
      coeff f = coeff g :=
    G.filling_constant_at_site coeff z hfill (S.cycle.vertex i)
      (hz _ (S.vertex_inner i)) f g hf hg
  have hstep (i : Fin S.cycle.length) :
      coeff (S.supportFace i) = coeff (S.supportFace (finRotate S.cycle.length i)) :=
    hstar (finRotate S.cycle.length i) _ _ (S.second_mem i)
      (S.first_mem (finRotate S.cycle.length i))
  have hiter : ∀ k : ℕ,
      coeff (S.supportFace zero) = coeff (S.supportFace ((finRotate S.cycle.length)^[k] zero)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using
          ih.trans (hstep ((finRotate S.cycle.length)^[k] zero))
  have hall (i : Fin S.cycle.length) : coeff (S.supportFace i) = coeff (S.supportFace zero) := by
    have he : (finRotate S.cycle.length)^[i.val] zero = i := by
      apply Fin.ext
      rw [finRotate_iterate_val]
      simp [zero, Nat.mod_eq_of_lt i.isLt]
    simpa only [he] using (hiter i.val).symm
  refine ⟨coeff (S.supportFace zero), ?_⟩
  rintro f ⟨v, hvf, hv⟩
  obtain ⟨i, hi⟩ := S.all_inner_sites v hv
  exact (hstar i f (S.supportFace i) (by simpa only [hi] using hvf)
    (S.first_mem i)).trans (hall i)

/-- Three actual graph edges, with no assertion that they already bound
an actual face.  This is precisely the missing face tested by F₂ filling. -/
structure EdgeTriangle where
  a : Fin 17
  b : Fin 17
  c : Fin 17
  ab : VoronoiAdjacent G.centers a b
  bc : VoronoiAdjacent G.centers b c
  ac : VoronoiAdjacent G.centers a c

namespace EdgeTriangle

variable {G} (T : G.EdgeTriangle)

def edgeAB : ActualEdge G.centers := ⟨s(T.a, T.b), by rw [SimpleGraph.mem_edgeSet]; exact T.ab⟩
def edgeBC : ActualEdge G.centers := ⟨s(T.b, T.c), by rw [SimpleGraph.mem_edgeSet]; exact T.bc⟩
def edgeAC : ActualEdge G.centers := ⟨s(T.a, T.c), by rw [SimpleGraph.mem_edgeSet]; exact T.ac⟩

def singletonChain (e : ActualEdge G.centers) : ActualEdge G.centers → ZMod 2 :=
  fun q => if q = e then 1 else 0

def chain : ActualEdge G.centers → ZMod 2 :=
  singletonChain T.edgeAB + singletonChain T.edgeBC + singletonChain T.edgeAC

theorem singleton_incidence (e : ActualEdge G.centers) (v : Fin 17) :
    ((incidence (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)).mulVecLin
      (singletonChain e)) v = if v ∈ e.val then 1 else 0 := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, singletonChain,
    mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, incidence, actualEdge_mem]

theorem chain_closed :
    (incidence (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)).mulVecLin
      T.chain = 0 := by
  rw [chain, map_add, map_add]
  funext v
  simp only [Pi.add_apply, singleton_incidence, Pi.zero_apply, edgeAB, edgeBC, edgeAC,
    Sym2.mem_iff]
  have hab : T.a ≠ T.b := T.ab.1
  have hbc : T.b ≠ T.c := T.bc.1
  have hac : T.a ≠ T.c := T.ac.1
  by_cases ha : v = T.a <;> by_cases hb : v = T.b <;> by_cases hc : v = T.c
  all_goals
    simp_all only [or_true, or_false, ite_true, ite_false]
    first | contradiction | decide

theorem edges_distinct : T.edgeAC ≠ T.edgeAB ∧ T.edgeAC ≠ T.edgeBC := by
  constructor
  · intro h
    have he := congrArg Subtype.val h
    change s(T.a, T.c) = s(T.a, T.b) at he
    rcases Sym2.eq_iff.mp he with ⟨_, hcb⟩ | ⟨hab, _⟩
    · exact T.bc.1 hcb.symm
    · exact T.ab.1 hab
  · intro h
    have he := congrArg Subtype.val h
    change s(T.a, T.c) = s(T.b, T.c) at he
    rcases Sym2.eq_iff.mp he with ⟨hab, _⟩ | ⟨hac, _⟩
    · exact T.ab.1 hab
    · exact T.ac.1 hac

theorem chain_at_chord : T.chain T.edgeAC = 1 := by
  simp only [chain, Pi.add_apply, singletonChain, T.edges_distinct.1,
    T.edges_distinct.2, ite_false, ite_true, zero_add]

theorem chain_zero_at (v : Fin 17) (ha : v ≠ T.a) (hb : v ≠ T.b) (hc : v ≠ T.c)
    (e : ActualEdge G.centers) (he : v ∈ e.val) : T.chain e = 0 := by
  have hab : e ≠ T.edgeAB := by
    intro h
    rw [h] at he
    have hv : v = T.a ∨ v = T.b := by simpa only [edgeAB, Sym2.mem_iff] using he
    exact hv.elim ha hb
  have hbc : e ≠ T.edgeBC := by
    intro h
    rw [h] at he
    have hv : v = T.b ∨ v = T.c := by simpa only [edgeBC, Sym2.mem_iff] using he
    exact hv.elim hb hc
  have hac : e ≠ T.edgeAC := by
    intro h
    rw [h] at he
    have hv : v = T.a ∨ v = T.c := by simpa only [edgeAC, Sym2.mem_iff] using he
    exact hv.elim ha hc
  simp only [chain, Pi.add_apply, singletonChain, hab, hbc, hac, ite_false, add_zero]

/-- An outer triangle cycle has an all-outer face at any nonboundary
edge.  Neither side of the chord has been declared empty in advance. -/
theorem chord_has_outer_face (S : SupportedCycle G)
    (ha : ¬ G.InnerSite T.a) (hb : ¬ G.InnerSite T.b) (hc : ¬ G.InnerSite T.c)
    (hnonboundary : ¬ G.BoundaryPair T.a T.c) :
    ∃ f : G.Face, T.a ∈ f.val ∧ T.c ∈ f.val ∧ ∀ v ∈ f.val, ¬ G.InnerSite v := by
  obtain ⟨coeff, hfill, _⟩ := G.cycle_filling T.chain T.chain_closed
  obtain ⟨color, hcolor⟩ := G.filling_constant_on_inner_incident_faces S coeff T.chain hfill
    (by
      intro v hv e he
      exact T.chain_zero_at v (fun h => ha (h ▸ hv)) (fun h => hb (h ▸ hv))
        (fun h => hc (h ▸ hv)) e he)
  let faces : Finset G.Face := Finset.univ.filter
    (fun f => T.edgeAC.val ∈ f.linkTriangle.edges)
  have hcard : faces.card = 2 := by
    have h := G.actualLink_pair_incidence G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter T.a T.c T.ac
    have hn : ({T.a, T.c} : Finset (Fin 17)) ∉ G.boundaryEdges :=
      fun hmem => hnonboundary ((G.pair_mem_boundaryEdges T.ac.1).mp hmem)
    change (Finset.univ.filter (fun f : G.Face =>
      s(T.a,T.c) ∈ f.linkTriangle.edges)).card = 2
    simpa only [hn, ite_false] using h
  by_contra hnone
  have hinner (f : G.Face) (hf : f ∈ faces) : ∃ v ∈ f.val, G.InnerSite v := by
    have hedge : s(T.a, T.c) ∈ f.linkTriangle.edges := (Finset.mem_filter.mp hf).2
    have hends := (f.linkTriangle_edge T.a T.c).mp hedge
    by_contra hn
    have hall : ∀ v ∈ f.val, ¬ G.InnerSite v := by
      intro v hv hin
      exact hn ⟨v, hv, hin⟩
    exact hnone ⟨f, hends.2.1, hends.2.2, hall⟩
  have hsum := actualFace_coeff_sum_at_edge coeff T.chain hfill T.edgeAC
  have hzero : (∑ f ∈ faces, coeff f) = 0 := by
    calc
      _ = ∑ _f ∈ faces, color := Finset.sum_congr rfl (fun f hf => hcolor f (hinner f hf))
      _ = 0 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard]
        have hz : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [hz, zero_mul]
  change (∑ f ∈ faces, coeff f) = T.chain T.edgeAC at hsum
  rw [hzero, T.chain_at_chord] at hsum
  exact zero_ne_one hsum

end EdgeTriangle

end PreparedCover

end

end DiskCovering.N17.Lower.Classification
