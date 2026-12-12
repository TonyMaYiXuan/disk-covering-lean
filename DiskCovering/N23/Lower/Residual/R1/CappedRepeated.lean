module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideClosure
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61SharedClosure
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62OutsideClosure
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat62SharedClosure
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71OutsideClosure
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat71SharedClosure
public import DiskCovering.N23.Lower.Residual.R1.CappedDistinct
public import DiskCovering.N23.Lower.Residual.R1.CappedSharedEndpoint
public import DiskCovering.N23.Lower.Residual.R1.SevenNPCap

@[expose] public section

/-! Actual repeated-owner closure for the capped six- and seven-root
stars. The two mixed routes retain one common root phase and the seven
original distinct owner resources. The residual common cap endpoint
is discharged by the seventeen original collar certificates. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedRepeated

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget DiskCovering.N23.Lower.Residual.R1.CappedMixedTags DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D) (E : D.B14Ear)

include E in
theorem normal_patch_excludes (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hm : D.rootDegree=6 ∨ D.rootDegree=7)
    (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2)
    (he : chargeOwner D S (single_deep_shell_neighbors D S hd) (.inl n)=
      chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (f,j))) : False := by
  let hz := single_deep_shell_neighbors D S hd
  let P : SharedNormalPatch D S hz := Classification.StrictVoronoiCover.OriginEarStar.SharedNormalPatch.of_collision hB hd hq n f j he
  have hne : (Sum.inl n : Charge D S) ≠ .inr (f,j) := by intro h; cases h
  have howners := owners_eq_selected D S hz hne he
  have hjle := cap_inter_card_le_two E hq (owners D S hz (.inr (f,j)))
    (owners_supported D S hz (.inr (f,j)))
  have hsingle := cap_singleton (retained D S (.inr (f,j)))
    (npTag D S n f) (isCap D S hz E) (.inl n) (np_shared_filter D S n f j)
  have hshort := r1_all_patches_short D S hB hs hd hq
  obtain ⟨hfull,hdegree,hcounts⟩ := DiskCovering.N23.Lower.Residual.R1.CappedDistinct.face_counts D S hB hs hd hq
  rcases hm with hm | hm
  · have hN : Fintype.card (NormalFace D S)=4 := by omega
    have hP : Fintype.card (PatchFace D S)=2 := by omega
    have htags := np_counts D S n f j
    rw [hN,hP] at htags
    norm_num only [Nat.reduceSub,Nat.reduceMul] at htags
    have hdem := DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand.np_demand D S hz P hshort
      (arcs E) (arcs_physical E) (arcs_radial E)
      (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
      (by positivity : (0 : ℝ) ≤ Real.pi*(8/125))
    by_cases hcap : chargeOwner D S hz (.inl n) ∈ E.capIndices
    · rw [ite_eq_left (show isCap D S hz E (.inl n) from hcap)] at hsingle
      exact CappedMixed.Repeat61SharedClosure.excludes D S hz E hs hq hfull hne he
        (npTag D S n f) htags.1 htags.2.1 htags.2.2.1 htags.2.2.2 hsingle hjle hdem
    · rw [ite_eq_right (show ¬isCap D S hz E (.inl n) from hcap)] at hsingle
      exact CappedMixed.Repeat61OutsideClosure.excludes D S hz E hs hq hfull hne he
        (npTag D S n f) htags.1 htags.2.1 htags.2.2.1 htags.2.2.2 hsingle hjle hdem
  · have hN : Fintype.card (NormalFace D S)=6 := by omega
    have hP : Fintype.card (PatchFace D S)=1 := by omega
    have htags := np_counts D S n f j
    rw [hN,hP] at htags
    norm_num only [Nat.reduceSub,Nat.reduceMul] at htags
    by_cases hjtwo : ((owners D S hz (.inr (f,j))) ∩ E.capIndices).card=2
    · have hjselected : ((selectedUsedOwners D S hz) ∩ E.capIndices).card=2 := by
        rwa [howners] at hjtwo
      by_cases hcap : chargeOwner D S hz (.inl n) ∈ E.capIndices
      · exact DiskCovering.N23.Lower.Residual.R1.CappedSharedEndpoint.selected_collision_cap_excludes E S hz hs hq
          hjselected hne he hcap
      · have hout : chargeOwner D S hz (.inr (f,j)) ∉ E.capIndices := by rwa [←he]
        exact DiskCovering.N23.Lower.Residual.R1.SevenNPCap.excludes D S E hB hs hd hq hm n f j he hjselected hout
    · have hjone : ((owners D S hz (.inr (f,j))) ∩ E.capIndices).card≤1 := by omega
      by_cases hcap : chargeOwner D S hz (.inl n) ∈ E.capIndices
      · rw [ite_eq_left (show isCap D S hz E (.inl n) from hcap)] at hsingle
        have hmem : chargeOwner D S hz (.inl n) ∈
            owners D S hz (.inr (f,j)) ∩ E.capIndices := by
          refine Finset.mem_inter.mpr ⟨?_,hcap⟩
          exact Finset.mem_image.mpr
            ⟨.inl n,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,rfl⟩
        have hjpos := Finset.card_pos.mpr ⟨_,hmem⟩
        have hj : ((owners D S hz (.inr (f,j))) ∩ E.capIndices).card=1 := by omega
        have hdem := DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand.np_demand D S hz P hshort
          (arcs E) (arcs_physical E) (arcs_radial E)
          (by norm_num : (8/25 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
          (by norm_num : (19/100 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
          (by nlinarith only [Real.pi_gt_three] : (19/100 : ℝ) ≤ Real.pi*(8/125))
        exact CappedMixed.Repeat71SharedClosure.excludes D S hz E hs hq hfull hne he
          (npTag D S n f) htags.1 htags.2.1 htags.2.2.1 htags.2.2.2 hsingle hj hdem
      · rw [ite_eq_right (show ¬isCap D S hz E (.inl n) from hcap)] at hsingle
        have hdem := DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand.np_demand D S hz P hshort
          (arcs E) (arcs_physical E) (arcs_radial E)
          (by norm_num : (16/25 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
          (by norm_num : (31/200 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
          (by nlinarith only [Real.pi_gt_three] : (31/200 : ℝ) ≤ Real.pi*(8/125))
        exact CappedMixed.Repeat71OutsideClosure.excludes D S hz E hs hq hfull hne he
          (npTag D S n f) htags.1 htags.2.1 htags.2.2.1 htags.2.2.2 hsingle hjone hdem

include E in
theorem patch_pair_excludes (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) (hm : D.rootDegree=6)
    (P : SharedPatchPair D S (single_deep_shell_neighbors D S hd)) : False := by
  let hz := single_deep_shell_neighbors D S hd
  have hne : (Sum.inr (P.left,P.leftPort) : Charge D S) ≠ .inr (P.right,P.rightPort) := by
    intro h
    exact P.distinct (congrArg Prod.fst (Sum.inr.inj h))
  have howners := owners_eq_selected D S hz hne P.repeated
  have hjle := cap_inter_card_le_two E hq (owners D S hz (.inr (P.right,P.rightPort)))
    (owners_supported D S hz (.inr (P.right,P.rightPort)))
  have hsingle := cap_singleton (retained D S (.inr (P.right,P.rightPort)))
    (ppTag D S P) (isCap D S hz E) (.inr (P.left,P.leftPort)) (pp_shared_filter D S P)
  have hshort := r1_all_patches_short D S hB hs hd hq
  obtain ⟨hfull,hdegree,hcounts⟩ := DiskCovering.N23.Lower.Residual.R1.CappedDistinct.face_counts D S hB hs hd hq
  have hN : Fintype.card (NormalFace D S)=4 := by omega
  have hP : Fintype.card (PatchFace D S)=2 := by omega
  have htags := pp_counts D S P
  rw [hN,hP] at htags
  norm_num only [Nat.reduceSub,Nat.reduceMul] at htags
  by_cases hcap : P.owner ∈ E.capIndices
  · rw [ite_eq_left (show isCap D S hz E (.inr (P.left,P.leftPort)) from hcap)] at hsingle
    by_cases hjtwo : ((owners D S hz (.inr (P.right,P.rightPort))) ∩ E.capIndices).card=2
    · have hjselected : ((selectedUsedOwners D S hz) ∩ E.capIndices).card=2 := by
        rwa [howners] at hjtwo
      exact DiskCovering.N23.Lower.Residual.R1.CappedSharedEndpoint.selected_collision_cap_excludes E S hz hs hq
        hjselected hne P.repeated hcap
    · have hmem : P.owner ∈ owners D S hz (.inr (P.right,P.rightPort)) ∩ E.capIndices := by
        refine Finset.mem_inter.mpr ⟨?_,hcap⟩
        exact Finset.mem_image.mpr
          ⟨.inr (P.left,P.leftPort),Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,rfl⟩
      have hjpos := Finset.card_pos.mpr ⟨_,hmem⟩
      have hj : ((owners D S hz (.inr (P.right,P.rightPort))) ∩ E.capIndices).card=1 := by omega
      have hdem := DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand.pp_demand D S hz P hshort
        (arcs E) (arcs_physical E) (arcs_radial E)
        (by norm_num : (41/100 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
        (by norm_num : (27/250 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
        (by nlinarith only [Real.pi_gt_three] : (27/250 : ℝ) ≤ Real.pi*(8/125))
      exact CappedMixed.Repeat62SharedClosure.excludes D S hz E hs hq hfull hne P.repeated
        (ppTag D S P) htags.1 htags.2.1 htags.2.2.1 htags.2.2.2 hsingle hj hdem
  · rw [ite_eq_right (show ¬isCap D S hz E (.inr (P.left,P.leftPort)) from hcap)] at hsingle
    have hdem := DiskCovering.N23.Lower.Residual.R1.CappedMixedDemand.pp_demand D S hz P hshort
      (arcs E) (arcs_physical E) (arcs_radial E)
      (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (by norm_num : (2/25 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
      (by nlinarith only [Real.pi_gt_three] : (2/25 : ℝ) ≤ Real.pi*(8/125))
    exact CappedMixed.Repeat62OutsideClosure.excludes D S hz E hs hq hfull hne P.repeated
      (ppTag D S P) htags.1 htags.2.1 htags.2.2.1 htags.2.2.2 hsingle hjle hdem

end
end DiskCovering.N23.Lower.Residual.R1.CappedRepeated
