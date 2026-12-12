module

public import DiskCovering.N22.Lower.Classification.D1GapCounts
public import DiskCovering.N22.Lower.Classification.FullWheelExclusion
public import DiskCovering.N22.Lower.Certificates.D1DistinctRealization

@[expose] public section

/-! The complete D1 branch with eight distinct support owners. The actual
fan steps determine the same original owner word used by the nine checked
partial networks; the actual inner-ear alternative supplies their ear.
No abstract graph or retained-network existence is assumed. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open Certificates.D1DistinctNetwork
noncomputable section

private theorem cast_rotate {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h (finRotate n i)=finRotate m (Fin.cast h i) := by subst m; rfl

private theorem cast_rotate_symm {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h ((finRotate n).symm i)=(finRotate m).symm (Fin.cast h i) := by subst m; rfl

private theorem cast_rotate_iterate {n m : ℕ} (h : n=m) (i : Fin n) (k : ℕ) :
    Fin.cast h ((finRotate n)^[k] i)=(finRotate m)^[k] (Fin.cast h i) := by subst m; rfl

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem d1_distinct_inner_ear_impossible
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8)
    (hear : C.InnerEar) : False := by
  classical
  let idx : Fin 8 → Fin C.cycle.length := Fin.cast hk.symm
  let a : Fin 8 → Fin D.m := fun i => C.cycle.vertex (idx i)
  let v : Fin 8 → Fin 13 := fun i => Fin.cast hB (C.nextOwner (idx i))
  let g : Fin 8 → Fin 2 := fun i => ⟨C.fanSteps (idx i)-1,by
    have hu := C.thirteen_distinct_fanSteps_le_two hB hk hK (idx i)
    omega⟩
  have hnext (i : Fin 8) : idx (next8 i)=finRotate C.cycle.length (idx i) :=
    cast_rotate hk.symm i
  have hprev (i : Fin 8) : idx (previous8 i)=C.previous (idx i) :=
    cast_rotate_symm hk.symm i
  have hg (i : Fin 8) : (g i).val+1=C.fanSteps (idx i) := by
    have hp := C.thirteen_distinct_fanSteps_pos hB hk hK (idx i)
    change C.fanSteps (idx i)-1+1=C.fanSteps (idx i)
    omega
  have hsum : (∑ i,(g i).val)=5 := by
    have hsteps : (∑ i : Fin 8,C.fanSteps (idx i))=13 := by
      rw [show (∑ i : Fin 8,C.fanSteps (idx i))=
          ∑ i : Fin C.cycle.length,C.fanSteps i from
        Equiv.sum_comp (finCongr hk.symm) C.fanSteps]
      rw [C.thirteen_fanSteps_sum hB hk (by omega),hB]
    have hsumg : (∑ i : Fin 8,(g i).val)+8=∑ i : Fin 8,C.fanSteps (idx i) := by
      calc
        _ = ∑ i : Fin 8,((g i).val+1) := by simp [Finset.sum_add_distrib]
        _ = _ := Finset.sum_congr rfl (fun i _ => hg i)
    omega
  have hvrec (i : Fin 8) : v i=advance13 (v (previous8 i)) ((g i).val+1) := by
    have hr := D.ownerAdvance_steps (Or.inl hB) (C.previousOwner (idx i)) (C.nextOwner (idx i))
    have hprevOwner : Fin.cast hB (C.previousOwner (idx i))=v (previous8 i) := by
      change Fin.cast hB (C.nextOwner (C.previous (idx i)))=
        Fin.cast hB (C.nextOwner (idx (previous8 i)))
      rw [hprev]
    calc
      v i = Fin.cast hB (D.ownerAdvance (C.previousOwner (idx i)) (C.fanSteps (idx i))) :=
        congrArg (Fin.cast hB) hr.symm
      _ = advance13 (Fin.cast hB (C.previousOwner (idx i))) ((g i).val+1) := by
        rw [hg]
        exact cast_rotate_iterate hB _ _
      _ = _ := by rw [hprevOwner]
  have hv := owner_of_recurrence v g hvrec
  have howner (i : Fin 8) : Fin.cast hB.symm (owner (v 7) g i)=C.nextOwner (idx i) := by
    rw [← hv i]
    simp [v]
  have hpreviousOwner (i : Fin 8) :
      Fin.cast hB.symm (owner (v 7) g (previous8 i))=C.previousOwner (idx i) := by
    rw [howner,hprev]
    rfl
  have hsupport (i : Fin 8) : ((C.support (idx i)).outside).val=
      {D.boundary.owner (Fin.cast hB.symm (owner (v 7) g i)),a i,a (next8 i)} := by
    rw [(C.support (idx i)).outside_eq,howner]
    ext x
    simp only [a,hnext,ActualAngularCycle.nextOwner,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  obtain ⟨e,f,hf,hface⟩ := hear
  let ear : Fin 8 := Fin.cast hk e
  have hearidx : idx ear=e := by simp [idx,ear]
  have hearface : f.val={a (previous8 ear),a ear,a (next8 ear)} := by
    simpa only [a,hprev,hnext,hearidx] using hface
  have hzeroFaces : ∀ i : Fin 8,g i=0 → ∃ z:D.Face,z.val=
      {a i,D.boundary.owner (Fin.cast hB.symm (owner (v 7) g (previous8 i))),
        D.boundary.owner (Fin.cast hB.symm (owner (v 7) g i))} := by
    intro i hi
    have hs : C.fanSteps (idx i)=1 := by have h := hg i; simpa [hi] using h.symm
    obtain ⟨z,hz⟩ := C.thirteen_fan_face hB hk (idx i) 0 (by omega)
    have hend : D.ownerAdvance (C.previousOwner (idx i)) 1=C.nextOwner (idx i) := by
      have hh := D.ownerAdvance_steps (Or.inl hB)
        (C.previousOwner (idx i)) (C.nextOwner (idx i))
      change D.ownerAdvance (C.previousOwner (idx i)) (C.fanSteps (idx i))=
        C.nextOwner (idx i) at hh
      simpa only [hs] using hh
    refine ⟨z,?_⟩
    rw [hpreviousOwner,howner]
    simp only [D.ownerAdvance_zero,zero_add,hend] at hz
    exact hz
  let E : Certificates.D1DistinctNetwork.Physical D := {
    boundary_count := hB
    inner := a
    gap := g
    gap_sum := hsum
    base := v 7
    supportFace := fun i => (C.support (idx i)).outside
    support_eq := hsupport
    ear := ear
    earFace := f
    ear_eq := hearface
    zeroFace := fun i hi => Classical.choose (hzeroFaces i hi)
    zero_eq := fun i hi => Classical.choose_spec (hzeroFaces i hi) }
  exact E.excludes

theorem d1_distinct_impossible
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8) : False := by
  rcases C.thirteen_eight_inner_ear_or_full_wheel hB hk with hear | hwheel
  · exact C.d1_distinct_inner_ear_impossible hB hk hK hear
  · exact C.d1_full_wheel_impossible hB hk hwheel

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
