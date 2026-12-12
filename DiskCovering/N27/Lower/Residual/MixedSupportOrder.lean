module

public import DiskCovering.N27.Lower.Residual.MixedSupportSampling

@[expose] public section

/-!
# Actual support words are cyclically weakly ordered

The outer projection is cut into a monotone or antitone word, and exactly
the actual OII transitions are sampled in that linear order.  The inner
projection advances one original shell slot at each sample.  Thus the
sampled word is the original support word read from one shell start, in
one of the two shell directions.  Repeated physical supporters are kept.

The statement uses only `a = 0`, at most seventeen owners, and at least
six distinct physical supporters.  It applies to B14 and B15 as well as
the four phase parents.
-/
namespace DiskCovering.N27.Lower.Residual.MixedSupportOrder
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.Residual.MixedIncidence DiskCovering.N27.Lower.Residual.MixedSupportSampling

/-- A finite cyclic word becomes weakly monotone after a cyclic cut and
one choice of direction.  Both possible owner orientations are explicit. -/
def CyclicOrdered {b k : ℕ} (u : Fin k → Fin b) : Prop :=
  ∃ start : Fin k,
    (Monotone (fun j : Fin k => u ((finRotate k)^[j.val] start)) ∨
     Antitone (fun j : Fin k => u ((finRotate k)^[j.val] start))) ∨
    (Monotone (fun j : Fin k => u (((finRotate k).symm)^[j.val] start)) ∨
     Antitone (fun j : Fin k => u (((finRotate k).symm)^[j.val] start)))

instance {b k : ℕ} (u : Fin k → Fin b) : Decidable (CyclicOrdered u) := by
  unfold CyclicOrdered Monotone Antitone
  infer_instance

open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_cyclic_ordered (ha : C.outsideBlock.card=0)
    (hB : C.ownerCycle.count≤17) (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card) :
    CyclicOrdered (DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C) := by
  have hlarge : 3≤(active C).card := by
    have hc := supporters_card_le_active C
    omega
  obtain ⟨start,hordered⟩ := cyclic_word_ordered_cut hlarge (outerWord C ha)
    (outerWord_surjective C ha) (outer_steps C ha hB hcount)
    (outer_steps_unique C ha hB hcount)
  have hsamples :
      Monotone (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C (sampleIndex C ha start j)) ∨
      Antitone (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C (sampleIndex C ha start j)) := by
    rcases hordered with hmono|hanti
    · left
      intro i j hij
      dsimp only
      rw [sample_support_index,sample_support_index]
      apply (activeOrder C).monotone
      exact hmono ((position C ha start).monotone hij)
    · right
      intro i j hij
      dsimp only
      rw [sample_support_index,sample_support_index]
      apply (activeOrder C).monotone
      exact hanti ((position C ha start).monotone hij)
  let zero : Fin (actualMixedCycle C ha).length :=
    ⟨0,by have := (actualMixedCycle C ha).length_ge_three; omega⟩
  rcases inner_orientation C ha with hfor|hback
  · have hf (i : Fin (actualMixedCycle C ha).length) :
        innerAt C ha start i=innerAt C ha start (finRotate (actualMixedCycle C ha).length i) ∨
        innerAt C ha start (finRotate (actualMixedCycle C ha).length i)=
          finRotate C.actualBoundary.size (innerAt C ha start i) := by
      simpa only [innerAt,rotateAt_next] using hfor (rotateAt start i)
    let shift := innerAt C ha start zero
    have he : (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C (sampleIndex C ha start j))=
        (fun j : Fin C.actualBoundary.size => DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C
          ((finRotate C.actualBoundary.size)^[j.val] shift)) := by
      funext j
      rw [sample_forward C ha start hf j]
    rw [he] at hsamples
    exact ⟨shift,Or.inl hsamples⟩
  · have hb (i : Fin (actualMixedCycle C ha).length) :
        innerAt C ha start i=innerAt C ha start (finRotate (actualMixedCycle C ha).length i) ∨
        innerAt C ha start i=finRotate C.actualBoundary.size
          (innerAt C ha start (finRotate (actualMixedCycle C ha).length i)) := by
      simpa only [innerAt,rotateAt_next] using hback (rotateAt start i)
    let shift := (finRotate C.actualBoundary.size).symm (innerAt C ha start zero)
    have he : (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C (sampleIndex C ha start j))=
        (fun j : Fin C.actualBoundary.size => DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C
          (((finRotate C.actualBoundary.size).symm)^[j.val] shift)) := by
      funext j
      rw [sample_backward C ha start hb j]
    rw [he] at hsamples
    exact ⟨shift,Or.inr hsamples⟩

/-- Cardinality-indexed public exit for the original raw support word.
Its owners and shell slots are exactly BoundaryLabels' established two
index transports; no additional physical-label choices are introduced. -/
theorem raw_cyclic_ordered {b k : ℕ}
    (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (ha : C.outsideBlock.card=0) (hb : b≤17)
    (hused : 6≤(Classification.SupportAccounting.used (Classification.BoundaryLabels.support C hB hk)).card) :
    CyclicOrdered (Classification.BoundaryLabels.support C hB hk) := by
  have howner : C.ownerCycle.count≤17 := by rw [Classification.BoundaryLabels.ownerCount C hB]; exact hb
  have hsupport : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card := by
    rw [DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters_card C hB hk]
    exact hused
  have horder := actual_cyclic_ordered C ha howner hsupport
  have hc := Classification.BoundaryLabels.ownerCount C hB
  have hs := Classification.BoundaryLabels.shellCount C hk
  cases hc
  cases hs
  have he : Classification.BoundaryLabels.support C hB hk=DiskCovering.N27.Lower.Residual.MixedSupportSampling.supportIndex C := by
    funext j
    have hl := Classification.BoundaryLabels.support_label C hB hk j
    change C.ownerCycle.owner (Classification.BoundaryLabels.support C hB hk j)=C.actualBoundary.support j at hl
    apply C.ownerCycle.owner_injective
    exact hl.trans (C.supportCycleIndex_label C.actualBoundary j).symm
  rw [he]
  exact horder

/-- The supporter bound is already certified for all four phase parents. -/
theorem phase_raw_cyclic_ordered {b k : ℕ}
    (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (hp : (b,k)∈DiskCovering.N27.Lower.Residual.PhaseSupportDomain.parents) (ha : C.outsideBlock.card=0) :
    CyclicOrdered (Classification.BoundaryLabels.support C hB hk) := by
  apply raw_cyclic_ordered C hB hk ha ?_ ?_
  · simp only [DiskCovering.N27.Lower.Residual.PhaseSupportDomain.parents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with hp|hp|hp|hp <;> omega
  · rw [← DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters_card C hB hk]
    exact DiskCovering.N27.Lower.Residual.OwnerArcFilling.phase_supporters_ge_six C hB hk hp



end
end DiskCovering.N27.Lower.Residual.MixedSupportOrder
