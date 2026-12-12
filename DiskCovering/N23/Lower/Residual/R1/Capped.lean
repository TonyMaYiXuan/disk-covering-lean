module

public import DiskCovering.N23.Lower.Residual.R1.RootRange
public import DiskCovering.N23.Lower.Residual.R1.CappedRepeated
public import DiskCovering.N23.Lower.Classification.SharedEarNormalPair
public import DiskCovering.N23.Lower.Classification.SharedNormalPairPhase
public import DiskCovering.N23.Lower.Classification.R1CapMixedEndpoint

@[expose] public section

/-! Complete R1 capped-star exclusion. The six- and seven-root stars
have no surviving equality between their selected physical owners;
the full eight-wheel already has positive original collar fans. The
three actual distinct-owner mixed-phase budgets then finish the case. -/

namespace DiskCovering.N23.Lower.Residual.R1.Capped

open DiskCovering.N23.Lower.Classification DiskCovering.N23.Lower.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
open scoped Classical
noncomputable section

theorem six_selected_injective (D : StrictVoronoiCover) (S : OriginStar D) (E : D.B14Ear)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=6) :
    Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hd)) := by
  let hz := single_deep_shell_neighbors D S hd
  intro c d he
  cases c with
  | inl n =>
    cases d with
    | inl m =>
      exact congrArg Sum.inl
        (r1_at_most_six_root_normal_owner_injective D S hB hs hd hq hm.le he)
    | inr p =>
      exact (DiskCovering.N23.Lower.Residual.R1.CappedRepeated.normal_patch_excludes D S E hB hs hd hq
        (Or.inl hm) n p.1 p.2 he).elim
  | inr p =>
    cases d with
    | inl n =>
      exact (DiskCovering.N23.Lower.Residual.R1.CappedRepeated.normal_patch_excludes D S E hB hs hd hq
        (Or.inl hm) n p.1 p.2 he.symm).elim
    | inr q =>
      rcases p with ⟨f,j⟩
      rcases q with ⟨g,k⟩
      by_cases hfg : f=g
      · subst g
        have hjk := patch_terminal_owner_injective D S hz f he
        subst k
        rfl
      · let P : SharedPatchPair D S hz :=
          ⟨f,g,j,k,hfg,patch_collision_mate_b14 D S hz hB hd hq f g j k hfg he,he⟩
        exact (DiskCovering.N23.Lower.Residual.R1.CappedRepeated.patch_pair_excludes D S E hB hs hd hq hm P).elim

theorem seven_selected_injective (D : StrictVoronoiCover) (S : OriginStar D) (E : D.B14Ear)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=7) :
    Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hd)) := by
  let hz := single_deep_shell_neighbors D S hd
  obtain ⟨_,hdegree,_⟩ := DiskCovering.N23.Lower.Residual.R1.CappedDistinct.face_counts D S hB hs hd hq
  have hpatch : Fintype.card (PatchFace D S)=1 := by omega
  intro c d he
  cases c with
  | inl n =>
    cases d with
    | inl m =>
      exact congrArg Sum.inl (r1_seven_root_normal_owner_injective D S hB hs hd hq hm he)
    | inr p =>
      exact (DiskCovering.N23.Lower.Residual.R1.CappedRepeated.normal_patch_excludes D S E hB hs hd hq
        (Or.inr hm) n p.1 p.2 he).elim
  | inr p =>
    cases d with
    | inl n =>
      exact (DiskCovering.N23.Lower.Residual.R1.CappedRepeated.normal_patch_excludes D S E hB hs hd hq
        (Or.inr hm) n p.1 p.2 he.symm).elim
    | inr q =>
      rcases p with ⟨f,j⟩
      rcases q with ⟨g,k⟩
      have hfg : f=g := by
        by_contra hne
        have hcard := Finset.card_le_card
          (Finset.subset_univ ({f,g} : Finset (PatchFace D S)))
        rw [Finset.card_pair hne,Finset.card_univ,hpatch] at hcard
        omega
      subst g
      have hjk := patch_terminal_owner_injective D S hz f he
      subst k
      rfl

theorem excludes (D : StrictVoronoiCover) (hB : D.B=14)
    (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : 0<D.capCount) : False := by
  let S := D.chosenOriginStar
  let E : D.B14Ear := Classical.choice (D.b14_ear_exists hB hc)
  rcases root_degree_cases D hB hs hd hq with hm | hm | hm
  · exact DiskCovering.N23.Lower.Residual.R1.CappedDistinct.six_excludes D S E hB hs hd hq hm
      (six_selected_injective D S E hB hs hd hq hm)
  · exact DiskCovering.N23.Lower.Residual.R1.CappedDistinct.seven_excludes D S E hB hs hd hq hm
      (seven_selected_injective D S E hB hs hd hq hm)
  · have hrepeat := r1_one_cap_eight_wheel_no_repeat D S E hs hd hq hm
    have hinj : Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hd)) :=
      (D.b14_support_injective_of_repeat_zero hB hq hrepeat).comp
        (chargeEdge_injective D S (single_deep_shell_neighbors D S hd))
    exact DiskCovering.N23.Lower.Residual.R1.CappedDistinct.eight_excludes D S E hB hs hd hq hm hinj

end
end DiskCovering.N23.Lower.Residual.R1.Capped
