module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalPhysicalWord
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalPhysicalWord
public import DiskCovering.N27.Lower.Classification.OuterFanSymmetry
meta import DiskCovering.N27.Lower.Classification.OuterFanSymmetry

@[expose] public section


/-! Transport each actual CLOSED outer sector through the ONE word
binding retained by ActualCanonicalPhysicalWord. The shell head is the
canonical next vertex, the first owner is the canonical support of i,
and all subsequent owners use the original forward cyclic order. The
global owner reflection, rather than a fresh sector frame, determines
the head-fixed reversal. No geometric compatibility premise is added. The only new finite
gate is elementary owner arithmetic for B=16,17 and widths at most five.
It does not enumerate or modify any original source/frontier records. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open Classification.SupportRunOrder Classification.SupportWordEncoding
open Classification.SupportWordCensus Classification.ActualSectorFilling
open Classification.ActualOuterArc Classification.AnnularCutFilling

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Complete small arithmetic statement, including t=0, t=d, d=0,
and both wrap seams. No physical or incidence field is checked here. -/
def ownerArcCheck (B : ℕ) [NeZero B] : Bool := decide
  (∀ (base p start : Fin B) (d : Fin 6) (t : Fin (d.val+1)) (rev : Bool),
    DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev p =
        (if rev then Classification.ShellArcData.point start d.val else start) →
      DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev (Classification.ShellArcData.point p t.val) =
        Classification.ShellArcData.point start (if rev then d.val-t.val else t.val))

theorem owner_arc_sixteen_checked : ownerArcCheck 16=true := by native_decide
theorem owner_arc_seventeen_checked : ownerArcCheck 17=true := by native_decide

theorem owner_arc_checked {B : ℕ} [NeZero B] (hB : B=16 ∨ B=17) :
    ownerArcCheck B=true := by
  rcases hB with rfl | rfl
  · exact owner_arc_sixteen_checked
  · exact owner_arc_seventeen_checked

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)
  (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

variable (L : ActualSupportLift C D)
  (A : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalPhysicalWord.Binding C D L) (i : Fin D.size)

/-- Exact original source-word width, not an independently selected
canonical sector width. -/
theorem width_binding : width C D L (A.sectorIndex i) =
    sourceWord C.ownerCycle.count D.size A.f.index i :=
  (A.source_sector_width i).symm

/-- The first canonical owner is the start in a forward physical frame
and the finish in a reflected physical frame. Both shell reflections
include their required vertex/edge offset. -/
theorem first_owner_binding :
    DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner A.base A.reverse
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos A.f.index i) =
      if A.reverse then finish C D L (A.sectorIndex i)
      else start C D L (A.sectorIndex i) := by
  rw [A.support_binding]
  have hframe := (of_decide_eq_true shellFrame_checked)
    ⟨D.size,by have := Classification.ShellChordFilling.shell_size_le_twelve C D; omega⟩
      D.size_ge_three A.f.shift i A.f.reverse
  have hdir := A.direction_formula
  cases hf : A.f.reverse
  · simp only [hf,Bool.false_eq_true,ite_false] at hframe
    have hj : A.sectorIndex i = finRotate D.size (shellEdge A.f.shift false i) := by
      simpa only [ActualCanonicalPhysicalWord.Binding.sectorIndex,hf] using hframe.2
    cases hr : L.reverse <;>
      simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.composeReverse,hr,hf,Bool.false_eq_true,ite_false,ite_true,
        Bool.not_false] at hdir
    all_goals
      simp only [hdir,start,finish,sectorStart,sectorEnd,hr,Bool.false_eq_true,ite_false,ite_true,
        hj,Classification.ActualShellOuterLink.previous,Equiv.symm_apply_apply]
  · simp only [hf,ite_true] at hframe
    have hj : A.sectorIndex i = shellEdge A.f.shift true i := by
      simpa only [ActualCanonicalPhysicalWord.Binding.sectorIndex,hf] using hframe.2
    cases hr : L.reverse <;>
      simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.composeReverse,hr,hf,Bool.false_eq_true,ite_false,ite_true,
        Bool.not_true] at hdir
    all_goals
      simp only [hdir,start,finish,sectorStart,sectorEnd,hr,Bool.false_eq_true,ite_false,ite_true,hj]

/-- All owner labels in the complete closed arc, in the very same
global frame. This includes both end owners and a possible cyclic seam. -/
theorem owner_arc_binding
    (t : Fin (width C D L (A.sectorIndex i)+1)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner A.base A.reverse
      (Classification.ShellArcData.point
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos A.f.index i) t.val) =
      Classification.ShellArcData.point (start C D L (A.sectorIndex i))
        (if A.reverse then width C D L (A.sectorIndex i)-t.val else t.val) := by
  have hw := Classification.SupportWordBounds.single_step C D A.owner_count L
    (Classification.ActualShellOuterLink.previous D (A.sectorIndex i))
  change width C D L (A.sectorIndex i) ≤ C.ownerCycle.count-12 at hw
  have hw5 : width C D L (A.sectorIndex i) ≤ 5 := by
    rcases A.owner_count with hB | hB <;> omega
  let d : Fin 6 := ⟨width C D L (A.sectorIndex i),by omega⟩
  have hend : Classification.ShellArcData.point (start C D L (A.sectorIndex i))
      (width C D L (A.sectorIndex i)) = finish C D L (A.sectorIndex i) := by
    rw [width_eq]
    exact owner_point_position C _ _
  apply (of_decide_eq_true (owner_arc_checked A.owner_count))
    A.base (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos A.f.index i)
      (start C D L (A.sectorIndex i)) d t A.reverse
  simpa only [d,hend] using first_owner_binding C D L A i

/-- The raw source-sector labels: head B+next(i), followed by p_i,
p_i+1,...,p_i+width modulo B. Owner and shell ranges are justified by
ActualCanonicalTarget.physical_owner/physical_shell; modulo does not
silently repair a label outside the corresponding physical class. -/
def canonicalLabel : Fin (Classification.ActualSectorLabels.count C D L (A.sectorIndex i)) → Fin 27 :=
  Fin.addCases
    (fun _ : Fin 1 => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+(finRotate D.size i).val))
    (fun t : Fin (width C D L (A.sectorIndex i)+1) =>
      DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (Classification.ShellArcData.point
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos A.f.index i) t.val).val)

/-- The needed local physical identity is proved from the actual
binding. It is not left as a geometric premise of the Catalan consumer. -/
theorem label_binding
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hw : 0 < width C D L (A.sectorIndex i))
    (q : Fin (Classification.ActualSectorLabels.count C D L (A.sectorIndex i))) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse
        (canonicalLabel C D L A i q) =
      Classification.ActualSectorLabels.site C D L (A.sectorIndex i)
        (if A.reverse then Classification.OuterFanSymmetry.headReverse q else q) := by
  have hn := Classification.ActualSectorLabels.count_bounds C D L (A.sectorIndex i) hp hw
  refine Fin.addCases ?_ ?_ q
  · intro q
    have hq : q.val = 0 := by have := q.isLt; omega
    let j := A.sectorIndex i
    let head : Fin (Classification.ActualSectorLabels.count C D L j) :=
      q.castAdd (width C D L j + 1)
    have hfix : Classification.OuterFanSymmetry.headReverse head = head := by
      apply Fin.ext
      rw [Classification.OuterFanSymmetry.headReverse_val hn.1 hn.2 head]
      simp only [head, Fin.val_castAdd, hq, ite_true]
    have he : (if A.reverse then Classification.OuterFanSymmetry.headReverse head else head) = head := by
      split
      · exact hfix
      · rfl
    rw [canonicalLabel, Fin.addCases_left, DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical_shell]
    change _ = Classification.ActualSectorLabels.site C D L j
      (if A.reverse then Classification.OuterFanSymmetry.headReverse head else head)
    rw [he, Classification.ActualSectorLabels.site_shell]
    rfl
  · intro t
    rw [canonicalLabel, Fin.addCases_right, DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical_owner]
    have ht := owner_arc_binding C D L A i t
    let j := A.sectorIndex i
    let k : Fin (Classification.ActualSectorLabels.count C D L j) := Fin.natAdd 1 t
    change _ = Classification.ActualSectorLabels.site C D L j (if A.reverse then Classification.OuterFanSymmetry.headReverse k else k)
    by_cases hr : A.reverse = true
    · have htle : t.val < width C D L (A.sectorIndex i) + 1 := t.isLt
      let t' : Fin (width C D L j + 1) :=
        ⟨width C D L (A.sectorIndex i) - t.val, by change _ < width C D L (A.sectorIndex i) + 1; omega⟩
      have he : Classification.OuterFanSymmetry.headReverse k = Fin.natAdd 1 t' := by
        have hk : k.val = 1 + t.val := rfl
        have hk' : (Fin.natAdd 1 t').val = 1 + (width C D L (A.sectorIndex i) - t.val) := rfl
        have hcount : Classification.ActualSectorLabels.count C D L j = 1 + (width C D L (A.sectorIndex i) + 1) := rfl
        have hne : k.val ≠ 0 := by rw [hk]; omega
        apply Fin.ext
        rw [Classification.OuterFanSymmetry.headReverse_val hn.1 hn.2 k, ite_eq_right hne, hk, hk', hcount]
        omega
      rw [ite_eq_left hr, he, Classification.ActualSectorLabels.site_owner, ownerPoint]
      rw [ite_eq_left hr] at ht
      exact congrArg C.ownerCycle.owner ht
    · rw [ite_eq_right hr]
      dsimp only [k]
      rw [Classification.ActualSectorLabels.site_owner, ownerPoint]
      rw [ite_eq_right hr] at ht
      exact congrArg C.ownerCycle.owner ht

/-- Every positive actual sector is a literal canonical Catalan choice
under the SAME 27-label physical map. The resulting entire face set is
the original sector part, not merely an isomorphic abstract graph. -/
theorem actual_canonical_catalan
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card=0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L (A.sectorIndex i)) :
    ∃ G ∈ Classification.OuterFanGrammar.catalog (Classification.ActualSectorLabels.count C D L (A.sectorIndex i)),
      Classification.OuterFanProduct.table
        (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse ∘
          canonicalLabel C D L A i) G =
        Classification.ActualOuterProduct.part C D L (A.sectorIndex i) := by
  have hn := Classification.ActualSectorLabels.count_bounds C D L (A.sectorIndex i) hp hw
  have hG := (Classification.ActualSectorIncidence.actual_catalan_and_all_oi
    C D L (A.sectorIndex i) hp ha hdeep hw).1
  obtain ⟨G,hmem,hGphys⟩ := Classification.OuterFanSymmetry.transport_catalog hn.1 hn.2
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C D hsize A.f A.base A.reverse)
    (canonicalLabel C D L A i) (Classification.ActualSectorLabels.site C D L (A.sectorIndex i))
    A.reverse (label_binding C D L A i hsize hp hw)
    (Classification.ActualSectorFaceData.selected C D L (A.sectorIndex i)) hG
  exact ⟨G,hmem,hGphys.trans
    (Classification.ActualOuterProduct.part_eq_selected_table C D L hp ha hdeep (A.sectorIndex i) hw).symm⟩








end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector
