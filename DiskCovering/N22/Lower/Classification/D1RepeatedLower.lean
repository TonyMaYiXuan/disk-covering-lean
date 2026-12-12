module

public import DiskCovering.N22.Lower.Classification.D1RepeatedNormalForm
public import DiskCovering.N22.Lower.Classification.FullWheelExclusion
public import DiskCovering.N22.Lower.Certificates.D1RepeatedRealization

@[expose] public section

/-! The K=7 D1 branch, with the unique actual repeated middle vertex
rotated to index zero.  Every retained face is the original actual face;
the seven retained owners and six omitted owners are obtained from the
proved original boundary fan order. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open Certificates.D1DistinctNetwork Certificates.D1RepeatedNetwork
noncomputable section

private theorem repeat_cast_rotate {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h (finRotate n i)=finRotate m (Fin.cast h i) := by subst m; rfl

private theorem repeat_cast_rotate_iterate {n m : ℕ} (h : n=m) (i : Fin n) (k : ℕ) :
    Fin.cast h ((finRotate n)^[k] i)=(finRotate m)^[k] (Fin.cast h i) := by subst m; rfl

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem d1_repeated_inner_ear_impossible
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7)
    (hear : C.InnerEar) : False := by
  classical
  obtain ⟨z,hsame,hunique⟩ := C.thirteen_repeated_owner_consecutive hB hk hK
  let shift : Fin 8 := Fin.cast hk z
  let idxEquiv : Fin 8 ≃ Fin C.cycle.length :=
    (Equiv.addRight shift).trans (finCongr hk.symm)
  let idx : Fin 8 → Fin C.cycle.length := idxEquiv
  have hidx (i : Fin 8) : idx i=Fin.cast hk.symm (i+shift) := rfl
  have hzero : idx 0=z := by
    change Fin.cast hk.symm ((0:Fin 8)+Fin.cast hk z)=z
    rw [zero_add]
    simp
  have hnext (i : Fin 8) : idx (next8 i)=finRotate C.cycle.length (idx i) := by
    rw [hidx,hidx]
    change Fin.cast hk.symm (finRotate 8 i+shift)=_
    rw [finRotate_apply]
    have he : i+1+shift=(i+shift)+1 := by ac_rfl
    rw [he,← finRotate_apply]
    exact repeat_cast_rotate hk.symm _
  have hprev (i : Fin 8) : idx (previous8 i)=C.previous (idx i) := by
    apply (finRotate C.cycle.length).injective
    rw [C.next_previous,← hnext]
    change idx (finRotate 8 ((finRotate 8).symm i))=idx i
    rw [Equiv.apply_symm_apply]
  have hlast : idx 7=C.previous z := by
    have hp := hprev 0
    have hp0 : previous8 (0:Fin 8)=7 := by decide +kernel
    simpa only [hp0,hzero] using hp
  have hstepzero : C.fanSteps (idx 0)=0 := by
    rw [hzero]
    exact (D.ownerSteps_zero_iff (Or.inl hB) _ _).mpr hsame
  have hpositive (j : Fin 7) : 0<C.fanSteps (idx j.succ) := by
    by_contra hn
    have hz : C.fanSteps (idx j.succ)=0 := by omega
    have he := (D.ownerSteps_zero_iff (Or.inl hB) _ _).mp hz
    have hjz : idx j.succ=z := hunique (idx j.succ) he
    have hji : j.succ=(0:Fin 8) := idxEquiv.injective (hjz.trans hzero.symm)
    have hv := congrArg Fin.val hji
    simp only [Fin.val_succ,Fin.val_zero] at hv
    omega
  let a : Fin 8 → Fin D.m := fun i => C.cycle.vertex (idx i)
  let v : Fin 7 → Fin 13 := fun i => Fin.cast hB (C.nextOwner (idx i.castSucc))
  let g : Fin 7 → Fin 2 := fun i => ⟨C.fanSteps (idx i.succ)-1,by
    have h := C.thirteen_repeated_fanSteps_le_two hB hk hK (idx i.succ)
    omega⟩
  have hg (i : Fin 7) : (g i).val+1=C.fanSteps (idx i.succ) := by
    have h := hpositive i
    change C.fanSteps (idx i.succ)-1+1=C.fanSteps (idx i.succ)
    omega
  have hsumsteps : (∑ i : Fin 8,C.fanSteps (idx i))=13 := by
    rw [show (∑ i : Fin 8,C.fanSteps (idx i))=
        ∑ i : Fin C.cycle.length,C.fanSteps i from
      Equiv.sum_comp idxEquiv C.fanSteps]
    rw [C.thirteen_fanSteps_sum hB hk (by omega),hB]
  have hsum : (∑ i,(g i).val)=6 := by
    rw [Fin.sum_univ_succ,hstepzero,zero_add] at hsumsteps
    have hs : (∑ i : Fin 7,(g i).val)+7=∑ i : Fin 7,C.fanSteps (idx i.succ) := by
      calc
        _ = ∑ i : Fin 7,((g i).val+1) := by simp [Finset.sum_add_distrib]
        _ = _ := Finset.sum_congr rfl (fun i _ => hg i)
    omega
  have hrec (i : Fin 6) :
      v i.succ=advance13 (v i.castSucc) ((g i.castSucc).val+1) := by
    have hsmall : next8 i.castSucc.castSucc=i.castSucc.succ := by
      apply Fin.ext
      change (finRotate 8 i.castSucc.castSucc).val=(i.castSucc.succ).val
      rw [finRotate_val]
      simp only [Fin.val_castSucc,Fin.val_succ]
      exact Nat.mod_eq_of_lt (by have h := i.isLt; omega)
    have hpoint : i.succ.castSucc=i.castSucc.succ := by apply Fin.ext; rfl
    have hprevious : C.previous (idx i.castSucc.succ)=idx i.castSucc.castSucc := by
      rw [← hsmall,hnext,C.previous_next]
    have hr := D.ownerAdvance_steps (Or.inl hB)
      (C.previousOwner (idx i.castSucc.succ)) (C.nextOwner (idx i.castSucc.succ))
    calc
      v i.succ = Fin.cast hB (C.nextOwner (idx i.castSucc.succ)) := by
        simp only [v,hpoint]
      _ = Fin.cast hB (D.ownerAdvance (C.previousOwner (idx i.castSucc.succ))
          (C.fanSteps (idx i.castSucc.succ))) := congrArg (Fin.cast hB) hr.symm
      _ = advance13 (Fin.cast hB (C.previousOwner (idx i.castSucc.succ)))
          ((g i.castSucc).val+1) := by
        rw [hg]
        exact repeat_cast_rotate_iterate hB _ _
      _ = _ := by
        change advance13 (Fin.cast hB (C.nextOwner (C.previous (idx i.castSucc.succ)))) _ =
          advance13 (Fin.cast hB (C.nextOwner (idx i.castSucc.castSucc))) _
        rw [hprevious]
  have hv := owner7_of_successive v g hrec
  have howner (i : Fin 8) :
      Fin.cast hB.symm (owner7 (v 0) g (edgeOwnerIndex i))=C.nextOwner (idx i) := by
    rw [← hv]
    by_cases hi : i.val<7
    · have he : (edgeOwnerIndex i).castSucc=i := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hi
      simp only [v,Fin.cast_cast,Fin.cast_refl,id_eq,he]
    · have hi7 : i=(7:Fin 8) := by apply Fin.ext; have h := i.isLt; omega
      subst i
      have he : edgeOwnerIndex (7:Fin 8)=(0:Fin 7) := by decide +kernel
      rw [he]
      simp only [v,Fin.cast_cast,Fin.cast_refl]
      change C.nextOwner (idx 0)=C.nextOwner (idx 7)
      rw [hzero,hlast]
      exact hsame.symm
  have hsupport (i : Fin 8) : ((C.support (idx i)).outside).val=
      {D.boundary.owner (Fin.cast hB.symm (owner7 (v 0) g (edgeOwnerIndex i))),
        a i,a (next8 i)} := by
    rw [(C.support (idx i)).outside_eq,howner]
    ext x
    simp only [a,hnext,nextOwner,Finset.mem_insert,Finset.mem_singleton]
    tauto
  obtain ⟨e,f,hf,hface⟩ := hear
  let ear : Fin 8 := idxEquiv.symm e
  have hearidx : idx ear=e := idxEquiv.apply_symm_apply e
  have hearface : f.val={a (previous8 ear),a ear,a (next8 ear)} := by
    simpa only [a,hprev,hnext,hearidx] using hface
  let E : Certificates.D1RepeatedNetwork.Physical D := {
    boundary_count := hB
    inner := a
    gap := g
    gap_sum := hsum
    base := v 0
    supportFace := fun i => (C.support (idx i)).outside
    support_eq := hsupport
    ear := ear
    earFace := f
    ear_eq := hearface }
  exact E.excludes

theorem d1_repeated_impossible
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7) : False := by
  rcases C.thirteen_eight_inner_ear_or_full_wheel hB hk with hear | hwheel
  · exact C.d1_repeated_inner_ear_impossible hB hk hK hear
  · exact C.d1_full_wheel_impossible hB hk hwheel

end StrictVoronoiCover.ActualAngularCycle


end
end DiskCovering.N22.Lower.Classification
