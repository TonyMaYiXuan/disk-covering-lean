module

public import DiskCovering.N23.Lower.Geometry.B13GlobalStars
public import DiskCovering.N23.Lower.Classification.EarNineBudget

@[expose] public section

/-! The remaining B13 degree sequence is forced by the actual Euler
ledger.  No chosen abstract graph, ear decomposition, or degree
assumption is inserted.  The only possible sequence has one five and
nine sixes.  The single-deep nine-rim branch is also assembled here from
its distinct-support and repeated-support proofs. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (b13_eight_low_degree_excludes b13_nine_repeated_excludes)

open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b13_nine_excludes (hB : D.B = 13) (hs : D.centralShell.card = 9) :
    False := by
  have hz : D.centralDeep.card = 1 := by
    rcases (D.b13_complete_counts hB).2.2.2.2 with h | h
    · omega
    · exact h.2
  by_cases hinj : Function.Injective D.supportOwner
  · exact EarStar.b13_single_deep_nine_distinct_false D hB hs hz hinj
  · exact (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b13_nine_repeated_excludes D) hB hs hinj

theorem b13_eight_two_counts (hB : D.B = 13) :
    D.m = 23 ∧ D.I = 10 ∧ D.centralShell.card = 8 ∧
      D.centralDeep.card = 2 ∧ D.outsideCentral.card = 0 ∧ D.capCount = 0 := by
  obtain ⟨hm,hI,hq,hc,hcases⟩ := D.b13_complete_counts hB
  rcases hcases with ⟨hs,hz⟩ | ⟨hs,hz⟩
  · exact ⟨hm,hI,hs,hz,hq,hc⟩
  · exact (D.b13_nine_excludes hB hs).elim

theorem b13_eight_unique_five (hB : D.B = 13) (hs : D.centralShell.card = 8) :
    ∃ t ∈ D.interiorSites, D.degree t = 5 ∧
      ∀ i ∈ D.interiorSites, i ≠ t → D.degree i = 6 := by
  have nofour (a : Fin D.m) (ha : a ∈ D.interiorSites) : D.degree a ≠ 4 := by
    intro hd
    exact (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b13_eight_low_degree_excludes D) hB hs (Or.inl ⟨a,ha,hd⟩)
  obtain ⟨t,ht,htsmall⟩ := D.b13_small_degree hB (D.b13_no_outside hB)
  have ht5 : D.degree t = 5 := htsmall.resolve_left (nofour t ht)
  have other_lower (i : Fin D.m) (hi : i ∈ D.interiorSites) (hit : i ≠ t) :
      6 ≤ D.degree i := by
    have hd := D.interior_degree_four i hi
    change 4 ≤ D.degree i at hd
    have h4 := nofour i hi
    have h5 : D.degree i ≠ 5 := by
      intro h5
      exact (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b13_eight_low_degree_excludes D) hB hs
        (Or.inr ⟨t,ht,i,hi,hit.symm,ht5,h5⟩)
    omega
  refine ⟨t,ht,ht5,?_⟩
  intro i hi hit
  have hlow := other_lower i hi hit
  have hi' : i ∈ D.interiorSites.erase t := Finset.mem_erase.mpr ⟨hit,hi⟩
  have hrest (j : Fin D.m) (hj : j ∈ (D.interiorSites.erase t).erase i) :
      6 ≤ D.degree j := by
    have hjI := Finset.mem_erase.mp (Finset.mem_erase.mp hj).2
    exact other_lower j hjI.2 hjI.1
  have hsum := Finset.sum_le_sum hrest
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  have htcard := Finset.card_erase_add_one ht
  have hicard := Finset.card_erase_add_one hi'
  have htsum := Finset.sum_erase_add D.interiorSites D.degree ht
  have hisum := Finset.sum_erase_add (D.interiorSites.erase t) D.degree hi'
  have htotal := D.b13_degree_sum_exact hB
  have hI := (D.b13_complete_counts hB).2.1
  change D.interiorSites.card = 10 at hI
  omega

theorem b13_eight_degree_bounds (hB : D.B = 13) (hs : D.centralShell.card = 8)
    {i : Fin D.m} (hi : i ∈ D.interiorSites) :
    5 ≤ D.degree i ∧ D.degree i ≤ 6 := by
  obtain ⟨t,ht,ht5,hother⟩ := D.b13_eight_unique_five hB hs
  by_cases he : i = t
  · subst i
    omega
  · have hd := hother i hi he
    omega

theorem b13_unique_degree_sequence (hB : D.B = 13) :
    ∃ t ∈ D.interiorSites, D.degree t = 5 ∧
      ∀ i ∈ D.interiorSites, i ≠ t → D.degree i = 6 :=
  D.b13_eight_unique_five hB (D.b13_eight_two_counts hB).2.2.1

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
