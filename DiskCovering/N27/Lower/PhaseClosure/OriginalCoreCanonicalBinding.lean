module

public import DiskCovering.N27.Lower.PhaseClosure.OriginalCoreFramesNine
public import DiskCovering.N27.Lower.PhaseClosure.OriginalCoreFramesEight
public import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalTarget

@[expose] public section

/-! The reframed original central catalogue and the actual canonical OII
target use ONE physical function. Its only remaining central relabelling
is a single global exchange of the two deep labels. Owners and both shell
endpoints therefore retain the already chosen support-word frame. -/
namespace DiskCovering.N27.PhaseClosure.OriginalCoreCanonicalBinding

open Classification UnitDiskVoronoi CoreTransport OriginalCoreFrames
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)
  (D : CentralPatchBoundary.Data C.centers C.block)

/-- Embed an original core label into the canonical owner-prefix numbering.
Only the original core's two deep labels are exchanged. -/
def label (B k : ℕ) (flip : Bool) (a : Fin (k+2)) : Fin 27 :=
  CanonicalOII.label (B+(labelPermutation k flip a).val)

@[simp] theorem label_shell (B k : ℕ) (flip : Bool) (a : Fin k) :
    label B k flip (a.castAdd 2) = CanonicalOII.label (B+a.val) := by
  simp only [label,labelPermutation_shell]
  rfl

@[simp] theorem label_deep (B k : ℕ) (flip : Bool) (d : Fin 2) :
    label B k flip (Fin.natAdd k d) =
      CanonicalOII.label (B+(k+(deepFrame flip d).val)) := by
  simp only [label,labelPermutation_deep]
  rfl

theorem same_physical {k : ℕ} (hk : D.size=k) (hd : C.blockDeep.card=2)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse flip : Bool) (a : Fin (k+2)) :
    OriginalCoreFrames.physical C D hk hd f.shift f.reverse flip a =
      ActualCanonicalTarget.physical C D hsize f base ownerReverse
        (label C.ownerCycle.count k flip a) := by
  refine Fin.addCases ?_ ?_ a
  · intro a
    rw [OriginalCoreFrames.physical_shell,label_shell]
    exact (ActualCanonicalTarget.physical_shell C D hsize f base ownerReverse
      (Fin.cast hk.symm a)).symm
  · intro d
    rw [OriginalCoreFrames.physical_deep,label_deep]
    have he : C.ownerCycle.count+(k+(deepFrame flip d).val) =
        C.ownerCycle.count+D.size+(Fin.cast hd.symm (deepFrame flip d)).val := by
      change C.ownerCycle.count+(k+(deepFrame flip d).val) =
        C.ownerCycle.count+D.size+(deepFrame flip d).val
      omega
    rw [he]
    exact (ActualCanonicalTarget.physical_deep C D hsize f base ownerReverse
      (Fin.cast hd.symm (deepFrame flip d))).symm

theorem label_injective {k : ℕ} (hk : D.size=k) (hd : C.blockDeep.card=2)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse flip : Bool) :
    Function.Injective (label C.ownerCycle.count k flip) := by
  intro a b he
  apply OriginalCoreFrames.physical_injective C D hk hd f.shift f.reverse flip
  rw [same_physical C D hk hd hsize f base ownerReverse flip a,
    same_physical C D hk hd hsize f base ownerReverse flip b,he]

/-- B16, nine shells: the ORIGINAL 6435-key graph sits on the very same
27-center map as the chosen canonical support word. No new D is chosen. -/
theorem nine_actual_canonical_entry (hk : D.size=9) (hd : C.blockDeep.card=2)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse : Bool) :
    ∃ t : CoreTransport.Target 6435, ∀ a b : Fin 11,
      (OriginalCentralData.entries t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers
          (ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 9 t.flip a))
          (ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 9 t.flip b)) := by
  obtain ⟨t,ht⟩ := OriginalCoreFramesNine.actual_entry_reframed C D hk hd hdeep f.shift f.reverse
  refine ⟨t,?_⟩
  intro a b
  rw [←same_physical C D hk hd hsize f base ownerReverse t.flip a,
    ←same_physical C D hk hd hsize f base ownerReverse t.flip b]
  exact ht a b

/-- B17, eight shells, with the identical physical-map contract. -/
theorem eight_actual_canonical_entry (hk : D.size=8) (hd : C.blockDeep.card=2)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse : Bool) :
    ∃ t : CoreTransport.Target 1320, ∀ a b : Fin 10,
      (EightOriginalData.original t.original).graph.adj a b = true ↔
        VoronoiAdjacent C.centers
          (ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 8 t.flip a))
          (ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 8 t.flip b)) := by
  obtain ⟨t,ht⟩ := OriginalCoreFramesEight.actual_entry_reframed C D hk hd hdeep f.shift f.reverse
  refine ⟨t,?_⟩
  intro a b
  rw [←same_physical C D hk hd hsize f base ownerReverse t.flip a,
    ←same_physical C D hk hd hsize f base ownerReverse t.flip b]
  exact ht a b





end
end DiskCovering.N27.PhaseClosure.OriginalCoreCanonicalBinding
