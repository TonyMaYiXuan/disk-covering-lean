module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusNormalForm
public import DiskCovering.N21.Lower.Classification.SupportedLabels

@[expose] public section

/-! Recast the actual mixed annulus to a literal source-cycle size.
No geometry is lost by the casts: the same centers, outside faces,
original boundary owner frame and original integer steps are retained. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N21.Lower.Classification.GuardWordReindex
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm

variable {R : ℝ} {D : StrictVoronoiCover R} {C : D.ActualAngularCycle}
    {hR : R≤(upperRadius : ℝ)} {hBs : D.B=12 ∨ D.B=13 ∨ D.B=14}
    (N : C.MixedAnnulusNormalForm hR hBs)
    {k B : ℕ} [NeZero k] [NeZero B] (hk : C.cycle.length=k) (hB : D.B=B)

def wordAt : Fin k→ℕ := fun i=>N.step ((finCongr hk).symm i)

include hB in
omit [NeZero k] [NeZero B] in
theorem word_sum : (∑ i,N.wordAt hk i)=B := by
  calc
    _ = ∑ i,N.step i := Equiv.sum_comp (finCongr hk).symm N.step
    _ = D.B := N.step_sum
    _ = B := hB

include hB in
omit [NeZero k] [NeZero B] in
theorem word_bound (i : Fin k) : N.wordAt hk i+10≤B := by
  rw [← hB]
  exact N.step_bound ((finCongr hk).symm i)

omit [NeZero k] in
theorem word_count : DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount (N.wordAt hk)=C.K := by
  classical
  have he : (Finset.univ.filter (fun i : Fin k=>0<N.wordAt hk i))=
      (Finset.univ.filter (fun i : Fin C.cycle.length=>0<N.step i)).image
        (finCongr hk) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hi
      exact ⟨(finCongr hk).symm i,hi,by simp⟩
    · rintro ⟨j,hj,rfl⟩
      simpa only [wordAt,Equiv.symm_apply_apply] using hj
  unfold DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount
  rw [he,Finset.card_image_of_injective _ (finCongr hk).injective]
  exact N.positive_count

theorem prefix_cast (i : Fin k) :
    N.mark ((finCongr hk).symm i)=
      ∑ j : Fin k, if 0 < j.val ∧ j.val ≤ i.val then N.wordAt hk j else 0 := by
  subst k
  rfl

theorem cast_annulusOwner (p : ℕ) :
    Fin.cast hB (D.annulusOwner N.frame N.reversed p)=
      ownerIndex (Fin.cast hB N.frame) N.reversed
        ⟨p%B,Nat.mod_lt _ (NeZero.pos B)⟩ := by
  subst B
  rfl

theorem cast_cycle_next (i : Fin k) :
    (finCongr hk).symm (i+1)=
      finRotate C.cycle.length ((finCongr hk).symm i) := by
  subst k
  change i+1=finRotate C.cycle.length i
  simp [finRotate_apply]

theorem cast_support_owner (i : Fin k) :
    Fin.cast hB (C.support ((finCongr hk).symm i)).owner=
      ownerIndex (Fin.cast hB N.frame) N.reversed
        (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark B (NeZero.pos B) (N.wordAt hk) i) := by
  rw [N.support_eq,N.cast_annulusOwner hB]
  apply congrArg (ownerIndex (Fin.cast hB N.frame) N.reversed)
  apply Fin.ext
  exact congrArg (· % B) (N.prefix_cast hk i)

def supportedLabels : SupportedLabels D hB (N.wordAt hk) where
  inner := fun i=>C.cycle.vertex ((finCongr hk).symm i)
  support := fun i=>(C.support ((finCongr hk).symm i)).outside
  frame := Fin.cast hB N.frame
  reversed := N.reversed
  owner_mem := by
    intro i
    have hm := N.cast_support_owner hk hB i
    have he : Fin.cast hB.symm
        (ownerIndex (Fin.cast hB N.frame) N.reversed
          (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark B (NeZero.pos B) (N.wordAt hk) i))=
        (C.support ((finCongr hk).symm i)).owner := by
      rw [←hm]
      simp
    change D.boundary.owner (Fin.cast hB.symm _)∈_
    rw [he,(C.support ((finCongr hk).symm i)).outside_eq]
    simp
  first_mem := by
    intro i
    rw [(C.support ((finCongr hk).symm i)).outside_eq]
    simp
  second_mem := by
    intro i
    rw [cast_cycle_next hk i,(C.support ((finCongr hk).symm i)).outside_eq]
    simp

@[simp] theorem supportedLabels_inner (i : Fin k) :
    (N.supportedLabels hk hB).inner i=
      C.cycle.vertex ((finCongr hk).symm i) := rfl

omit [NeZero k] in
theorem word_positive_of_full (hK : C.K=k) (i : Fin k) :
    0<N.wordAt hk i := by
  classical
  have hc : (Finset.univ.filter (fun i : Fin k=>0<N.wordAt hk i)).card=k :=
    (N.word_count hk).trans hK
  have he : Finset.univ.filter (fun i : Fin k=>0<N.wordAt hk i)=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by simpa only [Finset.card_univ,Fintype.card_fin] using hc.ge)
  have hi : i∈Finset.univ.filter (fun i : Fin k=>0<N.wordAt hk i) := by
    rw [he]
    exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

end StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm
end
end DiskCovering.N21.Lower.Classification
