module

public import DiskCovering.N28.Lower.Classification.SupportEnds

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral

open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical

noncomputable section

variable {n : Nat} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) (hQ : originalBlock A.root = interiorSites d)
    (ho : IsEmpty (OwnerFace d))

private theorem rim_next_ne (i : Fin A.rim.size) : finRotate A.rim.size i ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  have hs := A.eight
  have hi := i.isLt
  by_cases h : i.val + 1 < A.rim.size
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · rw [show i.val + 1 = A.rim.size by omega, Nat.mod_self] at hv
    omega

include hQ in
private theorem unchanged_before (i : Fin A.rim.size) (hz : A.advance (finRotate _ i) = 0) :
    A.supportOwner i = A.supportOwner (finRotate _ i) := by
  simpa only [Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous, Equiv.symm_apply_apply] using A.incoming_eq_outgoing hQ hz

include hQ ho in
/-- A shell edge has a unique original supporting owner occurrence precisely when
the two fans on its sides both advance along the exterior owner cycle. -/
theorem Frame.single_at_iff (i : Fin A.rim.size) :
    A.multiplicity (A.supportOwner i) = 1 ↔
      0 < A.advance i ∧ 0 < A.advance (finRotate _ i) := by
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (A.fiber (A.supportOwner i)).card = 1 from hm)
    have only (p : Fin A.rim.size) (he : A.supportOwner p = A.supportOwner i) : p = j := by
      apply Finset.mem_singleton.mp
      rw [←hj]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    have ij := only i rfl
    constructor
    · by_contra! hz
      let t := (finRotate A.rim.size).symm i
      have eq : t = i := (only t (A.incoming_eq_outgoing hQ (by omega))).trans ij.symm
      apply rim_next_ne A t
      exact ((finRotate _).apply_symm_apply i).trans eq.symm
    · by_contra! hz
      apply rim_next_ne A i
      exact (only _ (unchanged_before A hQ i (by omega)).symm).trans ij.symm
  · rintro ⟨pi,pn⟩
    change (A.fiber (A.supportOwner i)).card = 1
    apply Finset.card_eq_one.mpr
    refine ⟨i,?_⟩
    have solitary (x : Fin A.rim.size) (hx : A.supportOwner x = A.supportOwner i) : x = i := by
      let S := finRotate A.rim.size
      have prop (k : Nat) : A.supportOwner (S^[k] i) = A.supportOwner i → S^[k] i = i := by
        induction k with
        | zero => exact fun _ => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          intro eq
          by_cases h : 0 < A.advance (S (S^[k] i))
          · exact A.support_injective_on_positive hQ ho
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pi⟩) eq
          · have zero : A.advance (finRotate _ (S^[k] i)) = 0 := Nat.eq_zero_of_not_pos h
            have same := unchanged_before A hQ (S^[k] i) zero
            have back := ih (same.trans eq)
            rw [back] at h
            exact (h pn).elim
      let k := x.val + A.rim.size - i.val
      have eq : S^[k] i = x := by
        apply Fin.ext
        change ((finRotate A.rim.size)^[k] i).val = x.val
        rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
        rw [show i.val+k = x.val+A.rim.size by dsimp [k]; have := i.isLt; omega]
        simp [Nat.mod_eq_of_lt x.isLt]
      exact eq.symm.trans (prop k ((congrArg A.supportOwner eq).trans hx))
    ext p
    simp only [Frame.fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨solitary p,fun e => e ▸ rfl⟩

include hQ ho in
/-- Count singly used original supporters directly on the cyclic advance word.
This uses the original physical support map, including the wrap-around pair. -/
theorem Frame.single_count_eq :
    (Finset.univ.filter (fun i => 0 < A.advance i ∧ 0 < A.advance (finRotate _ i))).card =
      DiskCovering.N28.Lower.Classification.SupportPrice.single A := by
  let P := Finset.univ.filter (fun i => 0 < A.advance i ∧ 0 < A.advance (finRotate _ i))
  let T := Finset.univ.filter (fun a => A.multiplicity a = 1)
  have image_eq : P.image A.supportOwner = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(A.single_at_iff hQ ho i).2 (Finset.mem_filter.mp hi).2⟩
    · intro ha
      have one : (A.fiber a).card = 1 := (Finset.mem_filter.mp ha).2
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (A.fiber a).card by omega)
      have eq := (Finset.mem_filter.mp hi).2
      have m : A.multiplicity (A.supportOwner i) = 1 := by
        change A.supportOwner i = a at eq
        rw [eq]
        exact one
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (A.single_at_iff hQ ho i).1 m⟩,eq⟩
  have inj : Set.InjOn A.supportOwner (↑P : Set (Fin A.rim.size)) := by
    intro i hi j hj e
    exact A.support_injective_on_positive hQ ho
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩) e
  exact (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card image_eq)

end
end DiskCovering.N28.Lower.Classification.ActualCentral
