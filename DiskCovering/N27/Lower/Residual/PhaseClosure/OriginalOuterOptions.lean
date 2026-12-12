module

public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent

@[expose] public section


/-! Exact original local option numbers. The generated data retain the
ordered triangle list of every option; the finite gates bind their
underlying face sets to the complete literal Catalan grammar. The actual
consumer uses one already constructed canonical parent state P.

These are the unfiltered original choices. B16 nine-shell uses precisely
this list. The other parents also apply their short-owner-chord filter;
its original order is independently replayed, but this module does not
assert that the full filtered original frontier has been assembled. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open Classification.OuterFanGrammar Classification.OuterFanProduct
open DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def check (n : ℕ) : Bool :=
  ((catalog n).checkAll fun F =>
    decide (∃ i : Fin (rows n).length, ((rows n).get i).toFinset=F)) &&
  decide (∀ i : Fin (rows n).length, ((rows n).get i).toFinset ∈ catalog n)

theorem all_checked :
    check 2=true ∧ check 3=true ∧ check 4=true ∧ check 5=true ∧
      check 6=true ∧ check 7=true := by native_decide

theorem checked {n : ℕ} (h2 : 2≤n) (h7 : n≤7) : check n=true := by
  have hn : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact all_checked.1
  · exact all_checked.2.1
  · exact all_checked.2.2.1
  · exact all_checked.2.2.2.1
  · exact all_checked.2.2.2.2.1
  · exact all_checked.2.2.2.2.2

theorem complete {n : ℕ} (h2 : 2≤n) (h7 : n≤7)
    (F : Faces n) (hF : F ∈ catalog n) :
    ∃ i : Fin (rows n).length, ((rows n).get i).toFinset=F := by
  have h := (Bool.and_eq_true_iff.mp (checked h2 h7)).1
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp h F hF)

theorem index_valid {n : ℕ} (h2 : 2≤n) (h7 : n≤7)
    (i : Fin (rows n).length) : ((rows n).get i).toFinset ∈ catalog n :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (checked h2 h7)).2 i

noncomputable section
open scoped Classical
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)
local instance : NeZero P.D.size := ⟨by have := P.D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

def localSize (i : Fin P.D.size) : ℕ :=
  Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex i)

theorem localSize_bounds (i : Fin P.D.size) : 2≤localSize P i ∧ localSize P i≤7 := by
  have hw := Classification.SupportWordBounds.single_step C P.D P.hcount P.L
    (Classification.ActualShellOuterLink.previous P.D (P.A.sectorIndex i))
  change Classification.ActualSectorFilling.width C P.D P.L (P.A.sectorIndex i) ≤ C.ownerCycle.count-12 at hw
  have hw5 : Classification.ActualSectorFilling.width C P.D P.L (P.A.sectorIndex i) ≤ 5 := by
    rcases P.hcount with hc | hc <;> omega
  simp only [localSize,Classification.ActualSectorLabels.count]
  omega

/-- A genuine actual sector has a bounded ORIGINAL option number,
including the unique empty option at width zero. The ordered original
triangle list maps to the same original physical face family. -/
theorem actual_option (i : Fin P.D.size) :
    ∃ q : Fin (rows (localSize P i)).length,
      table (P.physical ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
        ((rows (localSize P i)).get q).toFinset =
          Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i) := by
  have hb := localSize_bounds P i
  have hf : ∃ G ∈ catalog (localSize P i),
      table (P.physical ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i) G =
        Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i) := by
    by_cases hw : 0 < Classification.ActualSectorFilling.width C P.D P.L (P.A.sectorIndex i)
    · exact P.canonical_sector i hw
    · have hw0 : Classification.ActualSectorFilling.width C P.D P.L (P.A.sectorIndex i)=0 := by omega
      have hn : localSize P i=2 := by simp only [localSize,Classification.ActualSectorLabels.count]; omega
      refine ⟨∅,?_,?_⟩
      · rw [hn]
        native_decide
      · simp only [table,Finset.image_empty,Classification.ActualOuterProduct.part,
          Classification.ActualOuterData.sectorFaces,ite_eq_right hw]
        exact Finset.image_empty _
  obtain ⟨G,hG,hphysical⟩ := hf
  obtain ⟨q,hq⟩ := complete hb.1 hb.2 G hG
  exact ⟨q,by rw [hq]; exact hphysical⟩

/-- All original option numbers are chosen on the same P, so their
product does not silently choose new owner or shell frames. -/
theorem actual_option_state :
    ∃ q : (i : Fin P.D.size) → Fin (rows (localSize P i)).length,
      ∀ i, table (P.physical ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
        ((rows (localSize P i)).get (q i)).toFinset =
          Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i) := by
  choose q hq using actual_option P
  exact ⟨q,hq⟩







end
end DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions
