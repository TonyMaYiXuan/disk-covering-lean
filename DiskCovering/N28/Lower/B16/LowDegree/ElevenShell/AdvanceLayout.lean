module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
public import DiskCovering.N28.Lower.Classification.ActualWord

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral
open scoped BigOperators

noncomputable section

/-- The positive reading of the true shell fans determines the exterior
cut and every support and intermediate owner. -/
theorem layout_of_advance {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c}
    (A : Frame c r C) (h16 : C.count = 16)
    (rimPos : Fin 11 ≃ Fin A.rim.size)
    (rim_next : ∀ i, rimPos (i + 1) = finRotate A.rim.size (rimPos i))
    (word : ∀ i, A.advance (rimPos i) = advance i) :
    ∃ ownerPos : Fin 16 ≃ Fin C.count, Layout (C := C) (D := A.rim) ownerPos rimPos := by
  have h11 : A.rim.size = 11 := by simpa using (Fintype.card_congr rimPos).symm
  have hQ := patch_full C h16 A.root A.rootDeep A.rim h11
  have hsum : (∑ i, A.advance i) = 16 := by
    rw [← rimPos.sum_comp A.advance]
    simp_rw [word]
    decide +kernel
  have htotal := A.advance_sum hQ
  have ho : IsEmpty (OwnerFace c) := Fintype.card_eq_zero_iff.mp (by omega)
  let before (i : Fin 11) := A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (rimPos i))
  have : NeZero C.count := ⟨by omega⟩
  let castOwner := finCongr h16.symm
  let order := castOwner.trans (finCycle (before 0))
  have next_eq (i : Fin C.count) : C.next i = finRotate C.count i :=
    Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have hstep (j : Fin 16) : order (j+1) = C.next (order j) := by
    have castStep : castOwner (j+1) = finRotate C.count (castOwner j) := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      simp [castOwner, Fin.val_add, h16]
    change finCycle (before 0) (castOwner (j+1)) = C.next (finCycle (before 0) (castOwner j))
    rw [castStep, next_eq]
    simp only [finCycle_apply, finRotate_apply]
    abel
  have step_iterate (j : Fin 16) (k : ℕ) :
      C.next^[k] (order j) = order (j + Fin.ofNat 16 k) := by
    induction k with
    | zero => simp [Fin.ofNat]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← hstep]
      congr 1
      apply Fin.ext
      simp [Fin.val_add, Fin.ofNat, Nat.add_mod_mod, Nat.add_assoc]
  have before_next (i : Fin 11) : before (i+1) = A.supportOwner (rimPos i) := by
    change A.supportOwner ((finRotate A.rim.size).symm (rimPos (i+1))) = _
    rw [rim_next, Equiv.symm_apply_apply]
  have after_match (i : Fin 11) (hb : before i = order (incoming i)) :
      A.supportOwner (rimPos i) = order (outgoing i) := by
    rw [A.support_advance hQ ho (rimPos i)]
    change C.next^[A.advance (rimPos i)] (before i) = _
    rw [word i, hb, step_iterate]
    rfl
  have in_next (i : Fin 11) : incoming (i+1) = outgoing i := by
    revert i
    decide +kernel
  have before_match (i : Fin 11) : before i = order (incoming i) := by
    induction i using Fin.induction with
    | zero => simp [order, castOwner, incoming, finCycle_apply]
    | succ i ih =>
      have he : i.castSucc + 1 = i.succ := Fin.ext (by simp)
      rw [← he, before_next, in_next]
      exact after_match i.castSucc ih
  refine ⟨order, ⟨hstep,rim_next,?_,?_⟩⟩
  · intro i
    rw [← A.supportOwner_eq (rimPos i), after_match i (before_match i)]
  · intro i hi
    let j : Fin (A.advance (rimPos i)) := ⟨0, by rw [word, hi]; decide⟩
    let f := A.middleFace (rimPos i) j
    have hj : (j.succ : Fin (A.advance (rimPos i)+1)).val = 1 := rfl
    have howner : A.ownerAt hQ (rimPos i) j.succ = order (incoming i + 1) := by
      rw [A.ownerAt_iterate hQ ho (rimPos i), hj]
      change C.next (before i) = _
      rw [before_match, hstep]
    have hf : f.val = {A.rim.vertex (rimPos i),
        C.owner (A.ownerAt hQ (rimPos i) j.castSucc),
        C.owner (A.ownerAt hQ (rimPos i) j.succ)} := by
      rw [A.ownerAt_eq hQ (rimPos i) j.castSucc, A.ownerAt_eq hQ (rimPos i) j.succ]
      exact (A.star (rimPos i)).face_vertices _
    have hv : A.rim.vertex (rimPos i) ∈ f.val := by rw [hf]; simp
    have hw : C.owner (order (incoming i + 1)) ∈ f.val := by rw [hf, howner]; simp
    refine ⟨?_, f.witness, f.witness_mem A.diagram.normalized.no_three_collinear _ hv,
      f.witness_mem A.diagram.normalized.no_three_collinear _ hw⟩
    intro he
    exact rim_not_boundary A.rim (rimPos i) (he.symm ▸ C.owner_boundary _)

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
