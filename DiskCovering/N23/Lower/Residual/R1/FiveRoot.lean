module

public import DiskCovering.N23.Lower.Classification.R1SevenChargeExclusion
public import DiskCovering.N23.Lower.Classification.SharedEarShadow
public import DiskCovering.N23.Lower.Classification.SharedEarNormalPair

@[expose] public section

/-! The five-neighbour branch of the original fourteen-owner,
single-deep cover.  The first reduction below consumes the actual
eight charges and their actual outside witnesses.  It excludes the
zero-repeat case using the shared-ear shadow prices. -/

namespace DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar (NormalFace PatchFace chargeOwner charge_card r1_all_patches_short r1_at_most_six_root_normal_owner_injective r1_charge_count_eq_eight r1_full_charge_degree_patch_identity shared_shadow_budget single_deep_shell_neighbors)
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (OriginStar b14_repeated_support_count_le_one b14_support_injective_of_repeat_zero centralAngularCycle centralDeep centralShell outsideCentral rootDegree)
open Root (gapCap)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)

open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem r1_five_root_face_counts
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hd : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hm : D.rootDegree = 5) :
    Fintype.card (NormalFace D S) = 2 ∧
      Fintype.card (PatchFace D S) = 3 := by
  have hc := r1_charge_count_eq_eight D S hB hs hd hq
  have hp := r1_full_charge_degree_patch_identity D S hd hc
  have hn := charge_card D S
  omega

include S in
theorem r1_five_root_zero_repeat_impossible
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hd : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hm : D.rootDegree = 5)
    (hr : D.centralAngularCycle.repeatedOwners.card = 0) : False := by
  obtain ⟨hn, hp⟩ := r1_five_root_face_counts D S hB hs hd hq hm
  have h := shared_shadow_budget D S (single_deep_shell_neighbors D S hd)
    (D.b14_support_injective_of_repeat_zero hB hq hr)
    (r1_all_patches_short D S hB hs hd hq)
  rw [hn, hp, hB] at h
  norm_num [gapCap] at h

include S in
theorem r1_five_root_repeat_count_eq_one
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hd : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hm : D.rootDegree = 5) :
    D.centralAngularCycle.repeatedOwners.card = 1 := by
  have hle := D.b14_repeated_support_count_le_one hB hs hq
  have hne : D.centralAngularCycle.repeatedOwners.card ≠ 0 := by
    intro hr
    exact r1_five_root_zero_repeat_impossible D S hB hs hd hq hm hr
  omega

theorem r1_five_root_normal_owner_injective
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hd : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hm : D.rootDegree = 5) :
    Function.Injective (fun n : NormalFace D S =>
      chargeOwner D S (single_deep_shell_neighbors D S hd) (.inl n)) := by
  exact r1_at_most_six_root_normal_owner_injective D S hB hs hd hq (by omega)

end
end DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
