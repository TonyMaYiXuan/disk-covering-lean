module

public import DiskCovering.N23.Lower.Residual.R2.CapResources
public import DiskCovering.N23.Lower.Classification.B15ShortCapOwners

@[expose] public section

/-! The final original-cap phase reductions. A six-root short cap uses
a real port of the unique short patch, and no two genuine cap windows
can be disjoint. Consequently all long caps and all three-cap covers
are excluded before the fixed one-cap and two-cap area catalogues. -/
namespace DiskCovering.N23.Lower.Residual.R2

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open Classification.StrictVoronoiCover.OriginEarStar Classification.B15ShortEars
open Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

theorem degree_six_normal_cap_excludes (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 15) (hd : D.rootDegree = 6) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts)
    (hp : portCapCharges D S hz (window a) = ∅) : False := by
  have hcounts := degree_six_face_counts D S hB hd
  have hport : (portCapCharges D S hz (window a)).card = 0 := by rw [hp,Finset.card_empty]
  have hnormal : (normalCapCharges D S hz (window a)).card = 2 := by
    have h := cap_packet_card D S hz (window a)
    rw [hport,selected_cap_card D S hB hz ha] at h
    omega
  let cost : Charge D S → ℝ := fun c =>
    if c ∈ shadowCapCharges D S hz (window a) then packetCost D S (1677/8000) 0 c
    else packetCost D S (185507/1000000) (88281/500000) c
  have hpoint (c : Charge D S) :
      phaseShadowValue D S hz (83/2000) (capArcs D (window a)) c+
        (903/1000 : ℝ)*capResource D S hz (window a) c ≤ cost c := by
    cases c with
    | inl f =>
      by_cases ho : chargeOwner D S hz (.inl f) ∈ window a
      · simpa only [cost,phaseShadowValue,packetCost,shadowCapCharges,Finset.mem_filter,
          Finset.mem_univ,true_and,ho,ite_true,capArcs,capResource] using
          DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.sixCap (D.ownerFootprint_physical (chargeOwner D S hz (.inl f)))
      · simpa only [cost,phaseShadowValue,packetCost,shadowCapCharges,Finset.mem_filter,
          Finset.mem_univ,true_and,ho,ite_false,capArcs,capResource] using
          DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.sixNormal (D.physical_arc (chargeOwner D S hz (.inl f)))
    | inr p =>
      have ho : chargeOwner D S hz (.inr p) ∉ window a := by
        intro hm
        have hh : p ∈ portCapCharges D S hz (window a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
        rw [hp] at hh
        exact Finset.notMem_empty _ hh
      simpa only [cost,phaseShadowValue,packetCost,shadowCapCharges,Finset.mem_filter,
        Finset.mem_univ,true_and,ho,ite_false,capArcs,capResource] using
        DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.sixPort (D.physical_arc (chargeOwner D S hz (.inr p)))
  have hbudget := phase_resource_budget D S hz (b15_all_patches_short D S hB hz)
    (capArcs D (window a)) (cap_arcs_physical D (window a)) (cap_arcs_radial D (window a))
    (η:=83/2000) (price:=903/1000) (q:=7) (by norm_num) (by norm_num)
    (capResource D S hz (window a)) cost (cap_resource_single D S hB hz ha) hpoint
  have hsum := cap_cost_sum D S hz (window a) (185507/1000000) (88281/500000) (1677/8000) 0
  change (∑ c : Charge D S,cost c) = _ at hsum
  rw [hcounts.1,hcounts.2,hnormal,hport] at hsum
  rw [hsum,phaseCorrection,hcounts.2] at hbudget
  have hnum := DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.six_normal_budget
  norm_num only [Nat.cast_ofNat] at hbudget
  linarith only [hbudget,hnum]

theorem degree_six_cap_meets_patch (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 15) (hd : D.rootDegree = 6) (hz : ShellNeighbors D S)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    (portCapCharges D S hz (window a)).Nonempty := by
  by_contra hn
  exact degree_six_normal_cap_excludes D S hB hd hz ha (Finset.not_nonempty_iff_eq_empty.mp hn)

theorem degree_six_disjoint_caps_excludes (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 15) (hd : D.rootDegree = 6) (hz : ShellNeighbors D S)
    {a b : Fin D.B} (ha : a ∈ D.shortEarStarts) (hb : b ∈ D.shortEarStarts)
    (hdis : Disjoint (window a) (window b)) : False := by
  let K := window a∪window b
  have hcounts := degree_six_face_counts D S hB hd
  have htype : Fintype.card (PatchFace D S × Fin 2) = 2 := by
    rw [Fintype.card_prod,hcounts.2,Fintype.card_fin]
  obtain ⟨p,hp⟩ := degree_six_cap_meets_patch D S hB hd hz ha
  obtain ⟨q,hq⟩ := degree_six_cap_meets_patch D S hB hd hz hb
  have hpq : p ≠ q := by
    intro he
    subst q
    exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hpk : p ∈ portCapCharges D S hz K :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_filter.mp hp).2⟩
  have hqk : q ∈ portCapCharges D S hz K :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_union_right _ (Finset.mem_filter.mp hq).2⟩
  have hport : (portCapCharges D S hz K).card = 2 := by
    have hlo := Finset.one_lt_card.mpr ⟨p,hpk,q,hqk,hpq⟩
    have hhi := Finset.card_le_univ (portCapCharges D S hz K)
    omega
  have hfull : portCapCharges D S hz K = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,htype,hport]
  have hnormal : (normalCapCharges D S hz K).card = 2 := by
    have h := cap_packet_card D S hz K
    have hc : (shadowCapCharges D S hz K).card = 4 := selected_double_cap_card D S hB hz ha hb hdis
    rw [hport,hc] at h
    omega
  let cost : Charge D S → ℝ := fun c =>
    if c ∈ shadowCapCharges D S hz K then packetCost D S (266489/1000000) (31132/125000) c
    else packetCost D S (24171/100000) 0 c
  have hpoint (c : Charge D S) :
      phaseShadowValue D S hz 0 (capArcs D K) c+
        (3/2 : ℝ)*capResource D S hz K c ≤ cost c := by
    cases c with
    | inl f =>
      by_cases ho : chargeOwner D S hz (.inl f) ∈ K
      · simpa only [cost,phaseShadowValue,packetCost,shadowCapCharges,Finset.mem_filter,
          Finset.mem_univ,true_and,ho,ite_true,capArcs,capResource] using
          DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.mixedCap (D.ownerFootprint_physical (chargeOwner D S hz (.inl f)))
      · simpa only [cost,phaseShadowValue,packetCost,shadowCapCharges,Finset.mem_filter,
          Finset.mem_univ,true_and,ho,ite_false,capArcs,capResource] using
          DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.mixedNormal (D.physical_arc (chargeOwner D S hz (.inl f)))
    | inr p =>
      have hp : p ∈ portCapCharges D S hz K := by rw [hfull];exact Finset.mem_univ _
      have ho := (Finset.mem_filter.mp hp).2
      have hport := DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.mixedPort
        (D.ownerFootprint_physical (chargeOwner D S hz (.inr p)))
      simp only [cost,phaseShadowValue,packetCost,shadowCapCharges,Finset.mem_filter,
        Finset.mem_univ,true_and,ho,ite_true,capArcs,capResource]
      norm_num at hport ⊢
      exact hport
  have hbudget := phase_resource_budget D S hz (b15_all_patches_short D S hB hz)
    (capArcs D K) (cap_arcs_physical D K) (cap_arcs_radial D K)
    (η:=0) (price:=3/2) (q:=6) (by norm_num) (by norm_num)
    (capResource D S hz K) cost (cap_resource_double D S hB hz ha hb hdis) hpoint
  have hsum := cap_cost_sum D S hz K (24171/100000) 0 (266489/1000000) (31132/125000)
  change (∑ c : Charge D S,cost c) = _ at hsum
  rw [hcounts.1,hcounts.2,hnormal,hport] at hsum
  rw [hsum,phaseCorrection,hcounts.2] at hbudget
  have hnum := DiskCovering.N23.Lower.Geometry.SharedCapPhasePrice.six_disjoint_budget
  norm_num only [Nat.cast_ofNat,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hbudget
  linarith only [hbudget,hnum]

theorem short_caps_not_disjoint (D : StrictVoronoiCover) (hB : D.B = 15)
    {a b : Fin D.B} (ha : a ∈ D.shortEarStarts) (hb : b ∈ D.shortEarStarts) :
    ¬Disjoint (window a) (window b) := by
  intro hdis
  rcases root_degree_six_or_seven D hB with hd | hd
  · let S := D.chosenOriginStar
    let hz := single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
    exact degree_six_disjoint_caps_excludes D S hB hd hz ha hb hdis
  · have hs : 0 < D.shortEarStarts.card := Finset.card_pos.mpr ⟨a,ha⟩
    have hc : 0 < D.capCount := by have he := D.b15_cap_count_eq hB;omega
    exact D.b15_positive_caps_seven_wheel_short_caps_not_disjoint hB hc hd ha hb hdis

theorem cap_count_one_or_two (D : StrictVoronoiCover) (hB : D.B = 15)
    (hc : 0 < D.capCount) : D.capCount = 1 ∨ D.capCount = 2 := by
  have hle := D.b15_capCount_le_three hB
  have hl := no_long_caps D hB
  have he := D.b15_cap_count_eq hB
  have hne : D.capCount ≠ 3 := by
    intro h3
    have hs : D.shortEarStarts.card = 3 := by omega
    obtain ⟨a,ha,b,hb,hdis⟩ := D.b15_three_short_ears_disjoint_pair hB hs
    exact short_caps_not_disjoint D hB ha hb hdis
  omega

theorem cap_intersection_one (D : StrictVoronoiCover) (hB : D.B = 15)
    {a b : Fin D.B} (ha : a ∈ D.shortEarStarts) (hb : b ∈ D.shortEarStarts) (hab : a ≠ b) :
    (window a∩window b).card = 1 := by
  have hle := D.short_ear_inter_le_one hB ha hb hab
  have hn : (window a∩window b).card ≠ 0 := by
    intro hz
    exact short_caps_not_disjoint D hB ha hb
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz))
  omega

end
end DiskCovering.N23.Lower.Residual.R2
