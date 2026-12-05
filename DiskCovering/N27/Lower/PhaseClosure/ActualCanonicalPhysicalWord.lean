module

public import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalTarget

@[expose] public section

/-! A canonical word choice which RETAINS its original cyclic lift,
physical support binding, original OII faces, and exact Relabel label.
This is actual geometric data, not a finite certificate or a new premise
on ActualCompetitor. The same caller-supplied L can be used by outer fans. -/
namespace DiskCovering.N27.PhaseClosure.ActualCanonicalPhysicalWord

open Classification UnitDiskVoronoi CentralPatchBoundary
open Classification.SupportWordEncoding Classification.SupportWordCensus
open Classification.SupportRunOrder
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)
  (D : CentralPatchBoundary.Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

structure Binding (L : ActualSupportLift C D) where
  owner_count : C.ownerCycle.count=16 ∨ C.ownerCycle.count=17
  f : SupportWordCensus.Frame C.ownerCycle.count D.size
  base : Fin C.ownerCycle.count
  reverse : Bool
  base_formula : base = OwnerFrames.composeShift (C.supportCycleIndex D 0)
    L.reverse (wordSupport L f.shift)
  direction_formula : reverse = OwnerFrames.composeReverse L.reverse f.reverse
  «matches» : f.Matches C.ownerCycle.count_pos L.increment
  frame_checked : (OwnerFrames.frame base reverse).check=true
  support_binding : ∀ i, OwnerFrames.owner base reverse
    (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i) =
      C.supportCycleIndex D (shellEdge f.shift f.reverse i)
  face_binding : ∀ i, (D.outsideFace (shellEdge f.shift f.reverse i)).val =
    {D.vertex (shellVertex f.shift f.reverse i),
      D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)),
      C.ownerCycle.owner (OwnerFrames.owner base reverse
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i))}

/-- The same supplied L, not a second existential choice of lift. -/
theorem actual_binding_of_lift
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (L : ActualSupportLift C D) : Nonempty (Binding C D L) := by
  have hB : C.ownerCycle.count=16 ∨ C.ownerCycle.count=17 := by
    rw [C.ownerCycle_count]
    rcases hp with h | h | h | h <;> omega
  obtain ⟨f,hm,hchecked,hbind,hface⟩ :=
    SupportWordCensus.actual_original_word_of_lift C D hp L
  exact ⟨{
    owner_count := hB
    f := f
    base := OwnerFrames.composeShift (C.supportCycleIndex D 0) L.reverse (wordSupport L f.shift)
    reverse := OwnerFrames.composeReverse L.reverse f.reverse
    base_formula := rfl
    direction_formula := rfl
    «matches» := hm
    frame_checked := hchecked
    support_binding := hbind
    face_binding := hface }⟩

/-- When the caller has not yet fixed a lift, choose it exactly once and
return it together with the complete physical word binding. -/
theorem actual_binding
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : CentralBarrier.deepSites C.centers ⊆ C.block) :
    ∃ L : ActualSupportLift C D, Nonempty (Binding C D L) := by
  obtain ⟨L⟩ := SupportRunOrder.actual_support_lift C D hdeep
  exact ⟨L,actual_binding_of_lift C D hp L⟩

namespace Binding
variable {C D} {L : ActualSupportLift C D} (A : Binding C D L)

def sectorIndex (i : Fin D.size) : Fin D.size :=
  shellVertex A.f.shift A.f.reverse (finRotate D.size i)

theorem sectorIndex_injective : Function.Injective A.sectorIndex :=
  (shellVertex_injective (ShellChordFilling.shell_size_le_twelve C D) A.f.shift A.f.reverse).comp
    (finRotate D.size).injective

/-- Exact raw width of the SAME actual outer sector, including zero
widths, repetitions, the terminal seam and the global reflection. -/
theorem source_sector_width (i : Fin D.size) :
    sourceWord C.ownerCycle.count D.size A.f.index i =
      L.increment ((finRotate D.size).symm (A.sectorIndex i)) :=
  (A.«matches».2 i).trans (SupportWordCensus.reframedWord_sector_index
    (ShellChordFilling.shell_size_le_twelve C D) D.size_ge_three L.increment A.f.shift i A.f.reverse)

def relabel {n : ℕ} (hcount : C.ownerCycle.count=n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    FrameGraphTransport.Relabel
      (CanonicalOII.graph (n+1) (ActualCanonicalTarget.word C D A.f))
      (ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount A.base) A.reverse :=
  ActualCanonicalTarget.relabel C D hcount hsize ha A.owner_count A.f A.base A.reverse A.face_binding

/-- The Relabel field is the explicitly constructed physical pullback.
This equality is retained for consumers; it is not inferred from Nonempty. -/
theorem relabel_label {n : ℕ} (hcount : C.ownerCycle.count=n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    (A.relabel hcount hsize ha).label =
      ActualCanonicalTarget.label C D hsize ha A.f A.base A.reverse := rfl

theorem physical_eq {n : ℕ} (hcount : C.ownerCycle.count=n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) (v : Fin 27) :
    ActualPhaseNetwork.site27 C D hsize ((A.relabel hcount hsize ha).label v) =
      ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse v :=
  ActualCanonicalTarget.site_label C D hsize ha A.f A.base A.reverse v

theorem original_oii_face {n : ℕ} (hcount : C.ownerCycle.count=n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (j : Fin (ActualCanonicalTarget.word C D A.f).length) :
    (CanonicalOII.face (n+1) (ActualCanonicalTarget.word C D A.f) j).image
        (ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse) =
      (D.outsideFace (shellEdge A.f.shift A.f.reverse
        (Fin.cast (ActualCanonicalTarget.word_length C D A.f) j))).val :=
  ActualCanonicalTarget.face_image C D hcount hsize A.f A.base A.reverse A.face_binding j

end Binding








end
end DiskCovering.N27.PhaseClosure.ActualCanonicalPhysicalWord
