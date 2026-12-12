module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootNormalPatch
public import DiskCovering.N23.Lower.Residual.R1.FiveRootPatchPair
public import DiskCovering.N23.Lower.Classification.SharedEarSelectedShadow

@[expose] public section

/-! Complete five-root exclusion in the original single-deep parent.
Every possible equality between its eight selected owners is discharged
by the actual NN, NP, or PP geometry. The resulting selected-owner
budget then contradicts one full turn of the original root star. -/

namespace DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar (chargeOwner patch_terminal_owner_injective r1_all_patches_short selected_shared_shadow_budget single_deep_shell_neighbors)
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (OriginStar centralDeep centralShell outsideCentral rootDegree)
open Root (gapCap)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)

open DiskCovering.Energy.SupportCapacity
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem r1_five_root_charge_owner_injective
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hm : D.rootDegree=5) :
    Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hd)) := by
  intro c d he
  cases c with
  | inl n =>
    cases d with
    | inl m =>
      exact congrArg Sum.inl (r1_five_root_normal_owner_injective D S hB hs hd hq hm he)
    | inr p =>
      exact (r1_five_root_normal_patch_excludes D S hB hs hd hq hm n p.1 p.2 he).elim
  | inr p =>
    cases d with
    | inl n =>
      exact (r1_five_root_normal_patch_excludes D S hB hs hd hq hm n p.1 p.2 he.symm).elim
    | inr q =>
      rcases p with ⟨f,j⟩
      rcases q with ⟨g,k⟩
      by_cases hfg : f=g
      · subst g
        have hjk := patch_terminal_owner_injective D S
          (single_deep_shell_neighbors D S hd) f he
        subst k
        rfl
      · exact (r1_five_root_patch_pair_excludes D S hB hs hd hq hm f g j k hfg he).elim

include S in
theorem r1_five_root_excludes
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hm : D.rootDegree=5) : False := by
  obtain ⟨hn,hp⟩ := r1_five_root_face_counts D S hB hs hd hq hm
  have h := selected_shared_shadow_budget D S (single_deep_shell_neighbors D S hd)
    (r1_five_root_charge_owner_injective D S hB hs hd hq hm)
    (r1_all_patches_short D S hB hs hd hq)
  rw [hn,hp,hB] at h
  norm_num [gapCap] at h

end
end DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
