module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNine
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesTen
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget
public import DiskCovering.N27.Lower.Classification.Bundle02

@[expose] public section

/-! Both one-deep original catalogues share the exact canonical OII map.
The unique deep center is the original originLabel and the unique common
blockDeep label. No second numbering or independently chosen face witness
is introduced by the finite canonical-frame entrance. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)
  (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)

def label (B k : ℕ) (a : Fin (k+1)) : Fin 27 := DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (B+a.val)

theorem same_physical {k : ℕ} (hk : D.size=k) (hd : C.blockDeep.card=1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse : Bool) (a : Fin (k+1)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames.physical C D hk f.shift f.reverse a =
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize f base ownerReverse
        (label C.ownerCycle.count k a) := by
  refine Fin.addCases ?_ ?_ a
  · intro a
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames.physical_shell]
    change D.vertex (Classification.SupportWordEncoding.shellVertex f.shift f.reverse
      (Fin.cast hk.symm a)) =
        DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize f base ownerReverse
          (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+a.val))
    exact (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical_shell C D hsize f base ownerReverse
      (Fin.cast hk.symm a)).symm
  · intro d
    have hl : label C.ownerCycle.count k (Fin.natAdd k d) =
        DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+D.size+(Fin.cast hd.symm d).val) := by
      apply congrArg DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label
      change C.ownerCycle.count+(k+d.val) = C.ownerCycle.count+D.size+d.val
      omega
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames.physical_deep,hl,DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical_deep,
      Classification.OneDeepPhysicalLabels.unique_numbered_deep C hd]

theorem label_injective {k : ℕ} (hk : D.size=k) (hd : C.blockDeep.card=1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse : Bool) :
    Function.Injective (label C.ownerCycle.count k) := by
  intro a b he
  apply DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames.physical_injective C D hk f.shift f.reverse
  rw [same_physical C D hk hd hsize f base ownerReverse a,
    same_physical C D hk hd hsize f base ownerReverse b,he]

/-- B17 nine shells, original 2002 complete central graph keys. -/
theorem nine_actual_canonical_entry (hk : D.size=9) (hd : C.blockDeep.card=1)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse : Bool) :
    ∃ i : Fin 2002, ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj a b = true ↔
        VoronoiAdjacent C.centers
          (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 9 a))
          (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 9 b)) := by
  obtain ⟨i,hi⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNine.actual_entry_reframed C D hk hd hdeep f.shift f.reverse
  refine ⟨i,?_⟩
  intro a b
  rw [←same_physical C D hk hd hsize f base ownerReverse a,
    ←same_physical C D hk hd hsize f base ownerReverse b]
  exact hi a b

/-- B16 ten shells, all 8008 original neighbor/empty-sector graph keys. -/
theorem ten_actual_canonical_entry (hk : D.size=10) (hd : C.blockDeep.card=1)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (ownerReverse : Bool) :
    ∃ i : Fin 8008, ∀ a b : Fin 11,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesTenData.original i).adj a b = true ↔
        VoronoiAdjacent C.centers
          (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 10 a))
          (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize f base ownerReverse
            (label C.ownerCycle.count 10 b)) := by
  obtain ⟨i,hi⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesTen.actual_entry_reframed C D hk hd hdeep f.shift f.reverse
  refine ⟨i,?_⟩
  intro a b
  rw [←same_physical C D hk hd hsize f base ownerReverse a,
    ←same_physical C D hk hd hsize f base ownerReverse b]
  exact hi a b





end
end DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding
