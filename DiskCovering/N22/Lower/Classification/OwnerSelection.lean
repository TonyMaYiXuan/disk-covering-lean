module

public import DiskCovering.N22.Lower.Classification.OwnerFanCapacity

@[expose] public section

/-! Finite selection of the original physical owners. The preimage in the
used-owner enumeration retains exact cardinalities and the same actual arcs.
These identities transport geometric ear/fan resources without relabeling. -/

namespace DiskCovering.N22.Lower.Classification

open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def ownerSelection (S : Finset (Fin D.B)) : Finset (Fin C.K) :=
  Finset.univ.filter (fun j => C.usedOwner j∈S)

theorem mem_ownerSelection (S : Finset (Fin D.B)) (j : Fin C.K) :
    j∈C.ownerSelection S ↔ C.usedOwner j∈S := by simp [ownerSelection]

theorem ownerSelection_image (S : Finset (Fin D.B)) :
    (C.ownerSelection S).image C.usedOwner=S∩C.supportOwners := by
  classical
  ext o
  constructor
  · intro ho
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_inter.mpr ⟨(C.mem_ownerSelection S j).mp hj,C.usedOwner_mem j⟩
  · intro ho
    obtain ⟨hoS,hoU⟩ := Finset.mem_inter.mp ho
    obtain ⟨e,he⟩ := (C.mem_supportOwners o).mp hoU
    obtain ⟨j,hj⟩ := C.support_owner_used e
    have hj' : C.usedOwner j=o := hj.trans he
    exact Finset.mem_image.mpr ⟨j,(C.mem_ownerSelection S j).mpr (hj'.symm ▸ hoS),hj'⟩

theorem ownerSelection_card (S : Finset (Fin D.B)) :
    (C.ownerSelection S).card=(S∩C.supportOwners).card := by
  rw [← C.ownerSelection_image S,Finset.card_image_of_injective _ C.usedOwner_injective]

theorem ownerSelection_arc_sum (S : Finset (Fin D.B)) :
    (∑ j∈C.ownerSelection S,C.arcPartition.usedArc j)=∑ o∈S∩C.supportOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  rw [← C.ownerSelection_image S,Finset.sum_image C.usedOwner_injective.injOn]
  rfl

theorem complement_ownerSelection_image (S : Finset (Fin D.B)) :
    (Finset.univ\C.ownerSelection S).image C.usedOwner=C.supportOwners\S := by
  classical
  ext o
  constructor
  · intro ho
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ho
    have hn : C.usedOwner j∉S := by
      intro hs
      exact (Finset.mem_sdiff.mp hj).2 ((C.mem_ownerSelection S j).mpr hs)
    exact Finset.mem_sdiff.mpr ⟨C.usedOwner_mem j,hn⟩
  · intro ho
    obtain ⟨hoU,hoS⟩ := Finset.mem_sdiff.mp ho
    obtain ⟨e,he⟩ := (C.mem_supportOwners o).mp hoU
    obtain ⟨j,hj⟩ := C.support_owner_used e
    have hj' : C.usedOwner j=o := hj.trans he
    refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,hj'⟩
    intro hs
    exact hoS (hj' ▸ (C.mem_ownerSelection S j).mp hs)

theorem complement_ownerSelection_arc_sum (S : Finset (Fin D.B)) :
    (∑ j∈Finset.univ\C.ownerSelection S,C.arcPartition.usedArc j)=
      ∑ o∈C.supportOwners\S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  rw [← C.complement_ownerSelection_image S,Finset.sum_image C.usedOwner_injective.injOn]
  rfl

theorem selected_omitted_card (S : Finset (Fin D.B)) :
    (S\C.supportOwners).card=S.card-(C.ownerSelection S).card := by
  classical
  have hdis : Disjoint (S\C.supportOwners) (S∩C.supportOwners) := by
    apply Finset.disjoint_left.mpr
    intro o ho1 ho2
    exact (Finset.mem_sdiff.mp ho1).2 (Finset.mem_inter.mp ho2).2
  have heq : (S\C.supportOwners)∪(S∩C.supportOwners)=S := by
    ext o
    simp
  have hcard := Finset.card_union_of_disjoint hdis
  rw [heq,← C.ownerSelection_card S] at hcard
  omega

theorem selected_arc_decomposition (S : Finset (Fin D.B)) :
    (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=
      (∑ j∈C.ownerSelection S,C.arcPartition.usedArc j)+
        ∑ o∈S\C.supportOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  classical
  rw [C.ownerSelection_arc_sum S]
  have hdis : Disjoint (S∩C.supportOwners) (S\C.supportOwners) := by
    apply Finset.disjoint_left.mpr
    intro o ho1 ho2
    exact (Finset.mem_sdiff.mp ho2).2 (Finset.mem_inter.mp ho1).2
  have heq : (S∩C.supportOwners)∪(S\C.supportOwners)=S := by
    ext o
    simp
  rw [← Finset.sum_union hdis,heq]

theorem selected_omitted_arc_bound (S : Finset (Fin D.B)) :
    (∑ o∈S\C.supportOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤
      ((S.card-(C.ownerSelection S).card:ℕ):ℝ)*DiskCovering.N22.Lower.Residual.arcCap := by
  calc
    _ ≤ ∑ _o∈S\C.supportOwners,DiskCovering.N22.Lower.Residual.arcCap := by
      apply Finset.sum_le_sum
      intro o _
      simpa [DiskCovering.N22.Lower.Residual.arcCap,boundaryArcCap] using (D.arc_lt_cap o).le
    _ = _ := by rw [Finset.sum_const,C.selected_omitted_card S]; simp

theorem ownerSelection_disjoint {S T : Finset (Fin D.B)} (hST : Disjoint S T) :
    Disjoint (C.ownerSelection S) (C.ownerSelection T) := by
  apply Finset.disjoint_left.mpr
  intro j hjS hjT
  exact (Finset.disjoint_left.mp hST)
    ((C.mem_ownerSelection S j).mp hjS) ((C.mem_ownerSelection T j).mp hjT)

theorem ownerSelection_union (S T : Finset (Fin D.B)) :
    C.ownerSelection (S∪T)=C.ownerSelection S∪C.ownerSelection T := by
  ext j
  simp [ownerSelection]

theorem complement_support_arc_lower (S : Finset (Fin D.B)) :
    1-((D.B-(S.card+C.K-(C.ownerSelection S).card):ℕ):ℝ)*DiskCovering.N22.Lower.Residual.arcCap-
      (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤∑ j∈Finset.univ\C.ownerSelection S,C.arcPartition.usedArc j := by
  classical
  have hc := Finset.card_union_add_card_inter S C.supportOwners
  have hcard : (S∪C.supportOwners).card=S.card+C.K-(C.ownerSelection S).card := by
    rw [← C.ownerSelection_card S] at hc
    change (S∪C.supportOwners).card+(C.ownerSelection S).card=S.card+C.K at hc
    omega
  have hlow := D.fan_selected_arc_lower (S∪C.supportOwners)
  rw [hcard] at hlow
  have hdis : Disjoint S (C.supportOwners\S) := by
    apply Finset.disjoint_left.mpr
    intro o hoS hoU
    exact (Finset.mem_sdiff.mp hoU).2 hoS
  have heq : S∪(C.supportOwners\S)=S∪C.supportOwners := by
    ext o
    by_cases ho : o∈S <;> simp [ho]
  have hsum : (∑ o∈S∪C.supportOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=
      (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+∑ j∈Finset.univ\C.ownerSelection S,C.arcPartition.usedArc j := by
    rw [C.complement_ownerSelection_arc_sum S,← Finset.sum_union hdis,heq]
  rw [hsum] at hlow
  linarith

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
