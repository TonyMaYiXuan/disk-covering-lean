module

public import DiskCovering.N28.Lower.Classification.ActualWord
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase

/-- Read the actual owners of successive fan slots on a saturated annulus.
The first incoming slot fixes the same oriented cyclic reading for every
slot. The indices on the numerical word just specify its cumulative steps. -/
theorem Frame.read_advances {n k b : ℕ} [NeZero b] {d : Fin n → Point} {σ : ℝ}
    {C : BoundaryCycle d} (A : Frame d σ C) (hb : C.count = b)
    (hQ : originalBlock A.root = interiorSites d) (ho : IsEmpty (OwnerFace d))
    (rim : Fin (k+1) ≃ Fin A.rim.size)
    (rim_next : ∀ i, rim (i+1) = finRotate A.rim.size (rim i))
    (incoming : Fin (k+1) → Fin b)
    (step : ∀ i, incoming (i+1) = incoming i + Fin.ofNat b (A.advance (rim i))) :
    ∃ owner : Fin b ≃ Fin C.count, ∃ m : CyclicMap b,
      (∀ j, owner j = ⟨m.index j.val,hb.symm ▸ m.index_lt j.val⟩) ∧
      (∀ j, owner (j+1) = C.next (owner j)) ∧
      ∀ i (j : Fin (A.advance (rim i)+1)),
        A.ownerAt hQ (rim i) j = owner (incoming i + Fin.ofNat b j.val) := by
  let before (i : Fin (k+1)) :=
    A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (rim i))
  have : NeZero C.count := hb.symm ▸ ‹NeZero b›
  let castOwner := finCongr hb.symm
  let start := before 0 - castOwner (incoming 0)
  let owner := castOwner.trans (finCycle start)
  let m : CyclicMap b := ⟨Fin.cast hb start,false⟩
  have pos (j : Fin b) : owner j = ⟨m.index j.val,hb.symm ▸ m.index_lt j.val⟩ := by
    apply Fin.ext
    simp [owner,castOwner,m,Geometry.Rod.BoundaryPhase.CyclicMap.index,finCycle_apply,Fin.val_add,hb,Nat.add_comm]
  have hnext (j : Fin b) : owner (j+1) = C.next (owner j) := by
    have hcast : castOwner (j+1) = finRotate C.count (castOwner j) := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      simp [castOwner,Fin.val_add,hb]
    change finCycle start (castOwner (j+1)) = C.next (finCycle start (castOwner j))
    have hn (i : Fin C.count) : C.next i = finRotate C.count i :=
      Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
    rw [hcast, hn]
    simp only [finCycle_apply,finRotate_apply]
    abel
  have iterate (j : Fin b) (t : ℕ) :
      C.next^[t] (owner j) = owner (j+Fin.ofNat b t) := by
    induction t with
    | zero => simp [Fin.ofNat]
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih,←hnext]
      congr 1
      apply Fin.ext
      simp [Fin.val_add,Fin.ofNat,Nat.add_mod_mod,Nat.add_assoc]
  have next_before (i : Fin (k+1)) : before (i+1) = A.supportOwner (rim i) := by
    change A.supportOwner ((finRotate A.rim.size).symm (rim (i+1))) = _
    rw [rim_next,Equiv.symm_apply_apply]
  have after (i : Fin (k+1)) (hi : before i=owner (incoming i)) :
      A.supportOwner (rim i) = owner (incoming (i+1)) := by
    rw [A.support_advance hQ ho]
    change C.next^[A.advance (rim i)] (before i) = _
    rw [hi,iterate,step]
  have same (i : Fin (k+1)) : before i = owner (incoming i) := by
    induction i using Fin.induction with
    | zero =>
      change before 0 = castOwner (incoming 0)+start
      dsimp only [start]
      abel
    | succ i ih =>
      have he : i.castSucc+1=i.succ := Fin.ext (by simp)
      rw [←he,next_before]
      exact after i.castSucc ih
  refine ⟨owner,m,pos,hnext,fun i j => ?_⟩
  rw [A.ownerAt_iterate hQ ho]
  change C.next^[j.val] (before i)=_
  rw [same,iterate]

end DiskCovering.N28.Lower.Classification.ActualCentral
