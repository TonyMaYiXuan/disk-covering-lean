module

public import DiskCovering.N28.Lower.Classification.ActualWord

@[expose] public section

namespace DiskCovering.N28.Lower.B18.UniformRim

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralPatchBoundary Classification.ActualCentral
open scoped BigOperators

noncomputable section

def even (i : Fin 9) : Fin 18 := ⟨2 * i.val, by omega⟩

theorem even_next (i : Fin 9) : even (i+1) = even i + 2 := by
  revert i
  decide +kernel

/-- The indexed faces are actual outside faces of the same diagram. A
single rotation of the shell and of its owners is used for all of them. -/
structure Layout {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} (A : Frame c r C) where
  shell : Fin 9 ≃ Fin A.rim.size
  owner : Fin 18 ≃ Fin C.count
  shell_next : ∀ i, shell (i+1) = finRotate A.rim.size (shell i)
  owner_next : ∀ i, owner (i+1) = C.next (owner i)
  support : ∀ i, A.rim.support (shell i) = C.owner (owner (even i+2))
  fan : Fin 9 → Fin 2 → VoronoiFace c
  fan_eq : ∀ (i : Fin 9) (j : Fin 2), (fan i j).val =
    {C.owner (owner (even i+Fin.ofNat 18 j.val)),
      C.owner (owner (even i+Fin.ofNat 18 (j.val+1))), A.rim.vertex (shell i)}

/-- Any cut in the true nine-shell cycle fixes the corresponding cut in
the owner cycle. Its support positions are even by the original two faces
of every advancing shell fan. -/
theorem Layout.exists_uniform {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c}
    (A : Frame c r C) (h18 : C.count = 18) (h9 : A.rim.size = 9)
    (two : ∀ i, A.advance i = 2) (cut : Fin 9) :
    ∃ L : Layout A, ∀ i, L.shell i = Fin.cast h9.symm (i+cut) := by
  have hQ := (A.saturated (by omega)).1
  have hsum := A.advance_sum hQ
  simp only [two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h9, h18] at hsum
  have ho : IsEmpty (OwnerFace c) := Fintype.card_eq_zero_iff.mp (by omega)
  let shell := (finCycle cut).trans (finCongr h9.symm)
  have hshell (i : Fin 9) : shell (i+1) = finRotate A.rim.size (shell i) := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change ((i+1+cut : Fin 9).val) = ((i+cut : Fin 9).val + 1) % A.rim.size
    rw [h9]
    show (i+1+cut : Fin 9).val = (i+cut+1 : Fin 9).val
    exact congrArg Fin.val (by abel)
  let before (i : Fin 9) := A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (shell i))
  have : NeZero C.count := ⟨by omega⟩
  let owner := (finCongr h18.symm).trans (finCycle (before 0))
  have next_eq (i : Fin C.count) : C.next i = finRotate C.count i :=
    Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have howner (i : Fin 18) : owner (i+1) = C.next (owner i) := by
    let castOwner := finCongr h18.symm
    have castStep : castOwner (i+1) = finRotate C.count (castOwner i) := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      simp [castOwner, Fin.val_add, h18]
    change finCycle (before 0) (castOwner (i+1)) = C.next (finCycle (before 0) (castOwner i))
    rw [castStep,next_eq]
    simp only [finCycle_apply, finRotate_apply]
    abel
  have owner_iterate (i : Fin 18) (k : ℕ) :
      C.next^[k] (owner i) = owner (i + Fin.ofNat 18 k) := by
    induction k with
    | zero => simp [Fin.ofNat]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← howner]
      congr 1
      apply Fin.ext
      simp [Fin.val_add, Fin.ofNat, Nat.add_mod_mod, Nat.add_assoc]
  have before_next (i : Fin 9) :
      before (i+1) = A.supportOwner (shell i) := by
    change A.supportOwner ((finRotate A.rim.size).symm (shell (i+1))) = _
    rw [hshell, Equiv.symm_apply_apply]
  have after_match (i : Fin 9) (hb : before i = owner (even i)) :
      A.supportOwner (shell i) = owner (even i+2) := by
    rw [A.support_advance hQ ho, two]
    change C.next^[2] (before i) = _
    rw [hb, owner_iterate]
    rfl
  have before_match (i : Fin 9) : before i = owner (even i) := by
    induction i using Fin.induction with
    | zero => simp [owner,even,finCycle_apply]
    | succ i ih =>
      have he : i.castSucc + 1 = i.succ := Fin.ext (by simp)
      rw [← he, before_next, even_next]
      exact after_match i.castSucc ih
  let slot (i : Fin 9) := Fin.cast (two (shell i)).symm
  let fan (i : Fin 9) (j : Fin 2) := A.middleFace (shell i) (slot i j)
  refine ⟨⟨shell, owner, hshell, howner, ?_, fan, ?_⟩,fun _ => rfl⟩
  · intro i
    rw [← A.supportOwner_eq, after_match i (before_match i)]
  · intro i j
    have labels (k : Fin (A.advance (shell i)+1)) :
        A.ownerAt hQ (shell i) k = owner (even i + Fin.ofNat 18 k.val) := by
      rw [A.ownerAt_iterate hQ ho]
      change C.next^[k.val] (before i) = _
      rw [before_match, owner_iterate]
    have faces : (fan i j).val =
          {A.rim.vertex (shell i), C.owner (A.ownerAt hQ (shell i) (slot i j).castSucc),
            C.owner (A.ownerAt hQ (shell i) (slot i j).succ)} := by
      rw [A.ownerAt_eq, A.ownerAt_eq]
      exact (A.star (shell i)).face_vertices _
    rw [faces, labels, labels]
    ext x
    simp only [Fin.val_succ, Finset.mem_insert, Finset.mem_singleton]
    tauto

end
end DiskCovering.N28.Lower.B18.UniformRim
