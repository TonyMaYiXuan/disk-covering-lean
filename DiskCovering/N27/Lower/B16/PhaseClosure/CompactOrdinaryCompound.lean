module

public import DiskCovering.N27.Lower.B16.PhaseClosure.Bundle00
meta import DiskCovering.N27.Lower.B16.PhaseClosure.Bundle00
public import DiskCovering.N27.Lower.Residual.CompoundPhaseBatch
meta import DiskCovering.N27.Lower.Residual.CompoundPhaseBatch

@[expose] public section

/-! B16[2245] consumes four compact records through the unchanged ordinary
mathematical checker. Every original cut is closed, the right branch
reverses endpoints and sign, and every branch retains its own weights.
All four records use the same actual source, augmentation and angle vector.
-/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompound
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open Elimination.Residual DiskCovering.N27.Lower.Residual Residual.PhaseLeaf Residual.SourcePathDomain Residual.ProjectionCover
open Elimination.Residual.B16CompoundCover DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundData
open DiskCovering.N27.Lower.Classification Residual.CompetitorGeometry

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def reversedCut (i : Fin 3) : DiskCovering.N27.Lower.Exact.PhaseDifference.Difference 16 :=
  ⟨(b16CompoundCuts i).right,(b16CompoundCuts i).left,-(b16CompoundCuts i).upper⟩

def expectedCuts (i : Fin 4) : List (DiskCovering.N27.Lower.Exact.PhaseDifference.Difference 16) :=
  match i.val with
  | 0 => [b16CompoundCuts 0]
  | 1 => [reversedCut 0,b16CompoundCuts 1]
  | 2 => [reversedCut 0,reversedCut 1,b16CompoundCuts 2]
  | _ => [reversedCut 0,reversedCut 1,reversedCut 2]

theorem cuts_identity : ∀ i,
    (List.finRange (packed i).cutRows).map (packed i).cuts = expectedCuts i := by
  change ∀ i, (List.finRange (piece i).cutRows).map (piece i).cuts = expectedCuts i
  native_decide

noncomputable section

theorem expected_cuts_hold (i : Fin 4) (x : RVec 15)
    (h : Domain vector (pieceBox i) x) :
    ∀ cut ∈ expectedCuts i, cut.Holds (Residual.SourcePhysical.turns x) := by
  fin_cases i
  · intro cut hc
    simp only [expectedCuts,List.mem_cons,List.not_mem_nil,or_false] at hc
    subst cut
    exact Residual.CompoundPhaseBatch.upper_cut (vector 0) (b16CompoundCuts 0).left
      (b16CompoundCuts 0).right (b16CompoundCuts 0).upper rfl x (h 0).2
  · intro cut hc
    simp only [expectedCuts,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact Residual.CompoundPhaseBatch.lower_cut (vector 0) (b16CompoundCuts 0).left
        (b16CompoundCuts 0).right (b16CompoundCuts 0).upper rfl x (h 0).1
    · exact Residual.CompoundPhaseBatch.upper_cut (vector 1) (b16CompoundCuts 1).left
        (b16CompoundCuts 1).right (b16CompoundCuts 1).upper rfl x (h 1).2
  · intro cut hc
    simp only [expectedCuts,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact Residual.CompoundPhaseBatch.lower_cut (vector 0) (b16CompoundCuts 0).left
        (b16CompoundCuts 0).right (b16CompoundCuts 0).upper rfl x (h 0).1
    · exact Residual.CompoundPhaseBatch.lower_cut (vector 1) (b16CompoundCuts 1).left
        (b16CompoundCuts 1).right (b16CompoundCuts 1).upper rfl x (h 1).1
    · exact Residual.CompoundPhaseBatch.upper_cut (vector 2) (b16CompoundCuts 2).left
        (b16CompoundCuts 2).right (b16CompoundCuts 2).upper rfl x (h 2).2
  · intro cut hc
    simp only [expectedCuts,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact Residual.CompoundPhaseBatch.lower_cut (vector 0) (b16CompoundCuts 0).left
        (b16CompoundCuts 0).right (b16CompoundCuts 0).upper rfl x (h 0).1
    · exact Residual.CompoundPhaseBatch.lower_cut (vector 1) (b16CompoundCuts 1).left
        (b16CompoundCuts 1).right (b16CompoundCuts 1).upper rfl x (h 1).1
    · exact Residual.CompoundPhaseBatch.lower_cut (vector 2) (b16CompoundCuts 2).left
        (b16CompoundCuts 2).right (b16CompoundCuts 2).upper rfl x (h 2).1

theorem cut_domain (i : Fin 4) (x : RVec 15) (h : Domain vector (pieceBox i) x) :
    (packed i).pathCertificate.CutDomain x := by
  intro j
  apply expected_cuts_hold i x h
  rw [← cuts_identity i]
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩

theorem cyclic_augmented_excluded :
    CyclicAugmentedExclusion 15 (packed 0).source (packed 0).augmentation := by
  intro actualCount centers p aux radius hr hrU hp haux x hcyclic hangle hauxangle
  have htarget : radius^2 ≤ ((upperRadiusQ^2 : ℚ) : ℝ) := by
    simpa only [pow_two,upperRadius,Rat.cast_mul] using mul_self_le_mul_self hr hrU
  obtain ⟨box,i,hnetwork,hchecked,hbox⟩ :=
    Residual.CompoundPhaseBatch.exists_checked_leaf vector b16CompoundReference.geometry
      (fun i => (alternative i).geometry) leafCheck tree rootBox x
      tree_checked (root_domain x hcyclic)
  have hboxeq : box = pieceBox i := by
    funext j
    exact (of_decide_eq_true hchecked) j
  have hi : Domain vector (pieceBox i) x := by simpa only [hboxeq] using hbox
  have hsource : p.Premises (packed i).source centers radius := by
    simpa only [source_identity i,source_identity 0] using hp
  have hauxiliary : aux.Premises (packed i).augmentation centers radius := by
    simpa only [augmentation_identity i] using haux
  exact (packed i).excludes_on_cuts (upperRadiusQ^2) (checked i)
    centers p aux radius hr hrU hsource hauxiliary x hcyclic hangle hauxangle
    (cut_domain i x hi) htarget

theorem excluded : Residual.PhaseClosure.FramedSourceFamily.Excluded 15 b16CompoundReference := by
  intro R C hcount frame hframe I
  have source : FramedIncidence C hcount (packed 0).source frame := by
    simpa only [source_identity 0] using I
  exact excluded_of_framed_augmentation (packed 0).transport transport_checked
    cyclic_augmented_excluded C hcount frame hframe source

end
end DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompound
