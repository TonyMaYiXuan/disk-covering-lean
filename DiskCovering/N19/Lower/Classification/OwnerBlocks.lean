module

public import DiskCovering.N19.Lower.Classification.OwnerGeometry
public import DiskCovering.N19.Lower.Classification.GeometryCensus

@[expose] public section

/-! Actual support-owner contiguity.  The numerical census leaves at most
one extra occurrence among all used owners, hence every fibre has at most
two edges.  The connected actual BII link prevents two such edges from
being disjoint.  The original cyclic index is retained in the resulting
block description, including a block crossing the chosen seam. -/

namespace DiskCovering.N19.Lower.Classification.OwnerBlocks

open DiskCovering.N19.Lower.Classification.Model Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.CentralPatch.CentralPatchLink
open scoped Classical BigOperators
noncomputable section

theorem supportCount_lower {ρ : ℝ} (base : ScalarBase) (raw : RawCircle ρ) :
    raw.k ≤ raw.supportCount + 1 := by
  have hf := DiskCovering.N19.Lower.Classification.GeometryCensus.numerical_families base raw
  rcases hf with (h | h | h | h) | h
  all_goals
    rcases h with ⟨hB, hI, hk, hK⟩
    omega

theorem multiplicity_le_two {ρ : ℝ} (base : ScalarBase) (raw : RawCircle ρ)
    (o : Fin raw.B) : raw.supportMultiplicity o ≤ 2 := by
  let S := Finset.univ.image raw.supportOwner
  by_cases ho : o ∈ S
  · have hpos (i : Fin raw.B) (hi : i ∈ S) : 1 ≤ raw.supportMultiplicity i := by
      obtain ⟨j, _hj, hj⟩ := Finset.mem_image.mp hi
      apply Finset.card_pos.mpr
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hrest : (S.erase o).card ≤ ∑ i ∈ S.erase o, raw.supportMultiplicity i := by
      calc
        _ = ∑ _i ∈ S.erase o, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i hi => hpos i (Finset.mem_erase.mp hi).2)
    have hsum : (∑ i ∈ S.erase o, raw.supportMultiplicity i) + raw.supportMultiplicity o = raw.k := by
      rw [Finset.sum_erase_add _ _ ho]
      exact DiskCovering.N19.Lower.Classification.GeometryCensus.sum_multiplicity_used raw
    have hcard : (S.erase o).card = raw.supportCount - 1 := by
      rw [Finset.card_erase_of_mem ho]
      rfl
    have hK := supportCount_lower base raw
    rw [hcard] at hrest
    omega
  · have hz : raw.supportMultiplicity o = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact ho (Finset.mem_image.mpr
        ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    omega

def endpoints {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    Finset (Fin (raw.B + raw.I)) :=
  {raw.cycleSiteIndex j, raw.cycleSiteIndex (raw.next j)}

theorem support_owner_adjacent {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    VoronoiAdjacent raw.sites
      (boundaryIndex raw.B raw.I (raw.supportOwner j)) (raw.cycleSiteIndex j) := by
  obtain ⟨f, hf⟩ := DiskCovering.N19.Lower.Classification.OwnerGeometry.support_face raw j
  have hne : boundaryIndex raw.B raw.I (raw.supportOwner j) ≠ raw.cycleSiteIndex j := by
    intro he
    exact DiskCovering.N19.Lower.Classification.OwnerGeometry.boundary_not_interior raw (raw.supportOwner j)
      (he.symm ▸ DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_mem raw j)
  exact ⟨hne, f.witness,
    f.witness_mem (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw).no_three_collinear _ (by rw [hf]; simp),
    f.witness_mem (DiskCovering.N19.Lower.Classification.RawGeometry.normalized raw).no_three_collinear _ (by rw [hf]; simp)⟩

theorem repeated_edges_meet {ρ : ℝ} (base : ScalarBase) (raw : RawCircle ρ)
    (hall : raw.k = raw.I) {j l : Fin raw.k} (hjl : j ≠ l)
    (hsame : raw.supportOwner j = raw.supportOwner l) :
    ¬ Disjoint (endpoints raw j) (endpoints raw l) := by
  let o := raw.supportOwner j
  let S := Finset.univ.filter (fun i : Fin raw.k => raw.supportOwner i = o)
  have hS : S = {j, l} := by
    have hsub : ({j, l} : Finset (Fin raw.k)) ⊆ S := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · have hil := Finset.mem_singleton.mp hi
        subst i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm⟩
    have hc : S.card ≤ ({j, l} : Finset (Fin raw.k)).card := by
      have hh := multiplicity_le_two base raw o
      change S.card ≤ 2 at hh
      simpa only [Finset.card_pair hjl] using hh
    exact (Finset.eq_of_subset_of_card_le hsub hc).symm
  have howner (t : Fin raw.k) (ht : raw.supportOwner t = o) : t = j ∨ t = l := by
    have hm : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    rw [hS] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  intro hdisj
  have hstable {a b : Fin (raw.B + raw.I)} (ha : a ∈ endpoints raw j)
      (hab : (link raw.sites (DiskCovering.N19.Lower.Classification.OwnerGeometry.ownerPatch raw o)
        (boundaryIndex raw.B raw.I o)).Adj a b) : b ∈ endpoints raw j := by
    obtain ⟨t, hto, ht⟩ := DiskCovering.N19.Lower.Classification.OwnerGeometry.owner_link_edge raw hall o hab
    rcases howner t hto with htj | htl
    · subst t
      rcases ht with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rw [← hb']; simp [endpoints]
      · rw [← ha']; simp [endpoints]
    · subst t
      have hal : a ∈ endpoints raw l := by
        rcases ht with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · rw [← ha']; simp [endpoints]
        · rw [← hb']; simp [endpoints]
      exact False.elim (Finset.disjoint_left.mp hdisj ha hal)
  have hjadj := support_owner_adjacent raw j
  have hladj : VoronoiAdjacent raw.sites (boundaryIndex raw.B raw.I o)
      (raw.cycleSiteIndex l) := by
    simpa only [o, hsame] using support_owner_adjacent raw l
  obtain ⟨p⟩ := DiskCovering.N19.Lower.Classification.OwnerGeometry.owner_link_reachable raw hall o
    (DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_mem raw j) (DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_mem raw l) hjadj hladj
  have along : ∀ {a b : Fin (raw.B + raw.I)},
      (link raw.sites (DiskCovering.N19.Lower.Classification.OwnerGeometry.ownerPatch raw o)
        (boundaryIndex raw.B raw.I o)).Walk a b →
      a ∈ endpoints raw j → b ∈ endpoints raw j := by
    intro a b q
    induction q with
    | nil => exact id
    | cons h q ih => exact fun ha => ih (hstable ha h)
  have hl := along p (by simp [endpoints])
  exact Finset.disjoint_left.mp hdisj hl (by simp [endpoints])

theorem repeated_adjacent {ρ : ℝ} (base : ScalarBase) (raw : RawCircle ρ)
    (hall : raw.k = raw.I) {j l : Fin raw.k} (hjl : j ≠ l)
    (hsame : raw.supportOwner j = raw.supportOwner l) :
    raw.next j = l ∨ raw.next l = j := by
  obtain ⟨v, hvj, hvl⟩ := Finset.not_disjoint_iff.mp
    (repeated_edges_meet base raw hall hjl hsame)
  simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hvj hvl
  rcases hvj with hvj | hvj <;> rcases hvl with hvl | hvl
  · exact False.elim (hjl (DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_injective raw (hvj.symm.trans hvl)))
  · exact Or.inr (DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_injective raw (hvl.symm.trans hvj))
  · exact Or.inl (DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_injective raw (hvj.symm.trans hvl))
  · have hh := DiskCovering.N19.Lower.Classification.RawGeometry.cycleSiteIndex_injective raw (hvj.symm.trans hvl)
    rw [DiskCovering.N19.Lower.Classification.RawGeometry.next_eq_rotate, DiskCovering.N19.Lower.Classification.RawGeometry.next_eq_rotate] at hh
    exact False.elim (hjl ((finRotate raw.k).injective hh))

private theorem one_block {k : ℕ} (_hk : 0 < k) (s j : Fin k) :
    j = s ↔ ∃ t : ℕ, t < 1 ∧ j.val = (s.val + t) % k := by
  constructor
  · intro h
    subst j
    exact ⟨0, by decide, by simp [Nat.mod_eq_of_lt s.isLt]⟩
  · rintro ⟨t, ht, he⟩
    have ht0 : t = 0 := by omega
    apply Fin.ext
    simpa only [ht0, add_zero, Nat.mod_eq_of_lt s.isLt] using he

private theorem two_block {ρ : ℝ} (raw : RawCircle ρ) (s j : Fin raw.k) :
    (j = s ∨ j = raw.next s) ↔
      ∃ t : ℕ, t < 2 ∧ j.val = (s.val + t) % raw.k := by
  constructor
  · intro h
    rcases h with h | h
    · subst j
      exact ⟨0, by decide, by simp [Nat.mod_eq_of_lt s.isLt]⟩
    · subst j
      exact ⟨1, by decide, rfl⟩
  · rintro ⟨t, ht, he⟩
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · exact Or.inl (Fin.ext (by simpa only [add_zero, Nat.mod_eq_of_lt s.isLt] using he))
    · exact Or.inr (Fin.ext he)

theorem owner_blocks {ρ : ℝ} (base : ScalarBase) (raw : RawCircle ρ)
    (hall : raw.k = raw.I) (o : Fin raw.B) :
    ∃ start : Fin raw.k, ∃ len : ℕ, len ≤ raw.k ∧
      ∀ j : Fin raw.k, raw.supportOwner j = o ↔
        ∃ t : ℕ, t < len ∧ j.val = (start.val + t) % raw.k := by
  let S := Finset.univ.filter (fun j : Fin raw.k => raw.supportOwner j = o)
  have hcard : S.card ≤ 2 := multiplicity_le_two base raw o
  have hmem (j : Fin raw.k) : raw.supportOwner j = o ↔ j ∈ S := by simp [S]
  by_cases hzero : S.card = 0
  · have hS := Finset.card_eq_zero.mp hzero
    refine ⟨⟨0, by have := raw.cycle_min; omega⟩, 0, by omega, ?_⟩
    intro j
    rw [hmem, hS]
    simp
  by_cases hone : S.card = 1
  · obtain ⟨s, hS⟩ := Finset.card_eq_one.mp hone
    refine ⟨s, 1, by have := raw.cycle_min; omega, ?_⟩
    intro j
    rw [hmem, hS, Finset.mem_singleton]
    exact one_block (by have := raw.cycle_min; omega) s j
  have htwo : S.card = 2 := by omega
  obtain ⟨s, t, hst, hS⟩ := Finset.card_eq_two.mp htwo
  have hso : raw.supportOwner s = o := (hmem s).mpr (by rw [hS]; simp)
  have hto : raw.supportOwner t = o := (hmem t).mpr (by rw [hS]; simp)
  rcases repeated_adjacent base raw hall hst (hso.trans hto.symm) with hst' | hts'
  · refine ⟨s, 2, by have := raw.cycle_min; omega, ?_⟩
    intro j
    rw [hmem, hS]
    simpa only [Finset.mem_insert, Finset.mem_singleton, ← hst'] using two_block raw s j
  · refine ⟨t, 2, by have := raw.cycle_min; omega, ?_⟩
    intro j
    rw [hmem, hS, Finset.pair_comm]
    simpa only [Finset.mem_insert, Finset.mem_singleton, ← hts'] using two_block raw t j

end
end DiskCovering.N19.Lower.Classification.OwnerBlocks
