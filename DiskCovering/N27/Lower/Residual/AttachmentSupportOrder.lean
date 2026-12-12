module

public import DiskCovering.N27.Lower.Residual.AttachmentSupportSampling
public import DiskCovering.N27.Lower.Residual.MixedSupportOrder

@[expose] public section

/-!
# Actual support words are cyclically weakly ordered

The outer projection is cut into a monotone or antitone word, and exactly
the actual OII transitions are sampled in that linear order.  The inner
projection advances one original shell slot at each sample.  Thus the
sampled word is the original support word read from one shell start, in
one of the two shell directions.  Repeated physical supporters are kept.

The statement uses one actual outside label, at most seventeen owners,
and at least six distinct physical supporters.  It reads the main actual
mixed component; an independent component is not silently discarded from
the physical face family.
-/
namespace DiskCovering.N27.Lower.Residual.AttachmentSupportOrder
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.Residual.AttachmentBoundary DiskCovering.N27.Lower.Residual.AttachmentSupportSampling DiskCovering.N27.Lower.Residual.MixedSupportOrder

open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_cyclic_ordered (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤17) (hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card) :
    CyclicOrdered (DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C) := by
  have hlarge : 3≤(active C).card := by
    have hc := supporters_card_le_active C ha
    omega
  obtain ⟨start,hordered⟩ := cyclic_word_ordered_cut hlarge (outerWord C)
    (outerWord_surjective C) (outer_steps C ha hB hcount)
    (outer_steps_unique C ha hB hcount)
  have hsamples :
      Monotone (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C (sampleIndex C ha start j)) ∨
      Antitone (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C (sampleIndex C ha start j)) := by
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
  let zero : Fin (cycle C).length :=
    ⟨0,by have := (cycle C).length_ge_three; omega⟩
  rcases inner_orientation C ha with hfor|hback
  · have hf (i : Fin (cycle C).length) :
        innerAt C ha start i=innerAt C ha start (finRotate (cycle C).length i) ∨
        innerAt C ha start (finRotate (cycle C).length i)=
          finRotate C.actualBoundary.size (innerAt C ha start i) := by
      simpa only [innerAt,rotateAt_next] using hfor (rotateAt start i)
    let shift := innerAt C ha start zero
    have he : (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C (sampleIndex C ha start j))=
        (fun j : Fin C.actualBoundary.size => DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C
          ((finRotate C.actualBoundary.size)^[j.val] shift)) := by
      funext j
      rw [sample_forward C ha start hf j]
    rw [he] at hsamples
    exact ⟨shift,Or.inl hsamples⟩
  · have hb (i : Fin (cycle C).length) :
        innerAt C ha start i=innerAt C ha start (finRotate (cycle C).length i) ∨
        innerAt C ha start i=finRotate C.actualBoundary.size
          (innerAt C ha start (finRotate (cycle C).length i)) := by
      simpa only [innerAt,rotateAt_next] using hback (rotateAt start i)
    let shift := (finRotate C.actualBoundary.size).symm (innerAt C ha start zero)
    have he : (fun j : Fin C.actualBoundary.size =>
        DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C (sampleIndex C ha start j))=
        (fun j : Fin C.actualBoundary.size => DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C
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
    (ha : C.outsideBlock.card=1) (hb : b≤17)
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
  have he : Classification.BoundaryLabels.support C hB hk=DiskCovering.N27.Lower.Residual.AttachmentSupportSampling.supportIndex C := by
    funext j
    have hl := Classification.BoundaryLabels.support_label C hB hk j
    change C.ownerCycle.owner (Classification.BoundaryLabels.support C hB hk j)=C.actualBoundary.support j at hl
    apply C.ownerCycle.owner_injective
    exact hl.trans (C.supportCycleIndex_label C.actualBoundary j).symm
  rw [he]
  exact horder


end
end DiskCovering.N27.Lower.Residual.AttachmentSupportOrder
