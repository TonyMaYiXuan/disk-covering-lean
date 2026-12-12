module

public import DiskCovering.N18.Lower.Classification.ActualFanOwnerCycle

@[expose] public section

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators Classical
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N18.Lower.Geometry.FiniteWalkRows DiskCovering.Geometry.FiniteComplex.FiniteWalkRows
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace OwnerWordProduction

variable (L : RawInnerLabeling P)

def natIndex (n : Nat) : Fin L.branch.k :=
  ⟨n%L.branch.k,Nat.mod_lt _ (by have h := L.circle_length_ge_five P; omega)⟩

theorem natIndex_nat (i : Fin L.branch.k) : natIndex P L i.val=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem natIndex_succ (n : Nat) : natIndex P L (n+1)=finRotate L.branch.k (natIndex P L n) := by
  apply Fin.ext
  rw [finRotate_val]
  change (n+1)%L.branch.k = ((n%L.branch.k)+1)%L.branch.k
  exact (Nat.mod_add_mod n L.branch.k 1).symm

def cursor (n : Nat) : Fin P.boundary.count :=
  L.supportGuard P ((finRotate L.branch.k).symm (natIndex P L n))

def row (n : Nat) : List (BBIWalkStep P) :=
  (actualMixedFan P L (natIndex P L n)).ownerSteps P

def prefixSteps (n : Nat) : List (BBIWalkStep P) := appendRows (row P L) n
def prefixSize (n : Nat) : Nat := (prefixSteps P L n).length
def allSteps : List (BBIWalkStep P) := prefixSteps P L L.branch.k

theorem row_length (i : Fin L.branch.k) :
    (row P L i.val).length=((actualMixedFan P L i).bbi P).length := by
  rw [row,natIndex_nat,DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerSteps_length]

theorem row_faces (n : Nat) :
    (row P L n).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face=actualBBIRun P L (natIndex P L n) := by
  simp [row,DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerSteps,actualBBIRun,List.map_ofFn,
    Function.comp_def,DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerStep]

theorem prefixSize_succ (i : Fin L.branch.k) :
    prefixSize P L (i.val+1)=prefixSize P L i.val+((actualMixedFan P L i).bbi P).length := by
  simp only [prefixSize,prefixSteps,appendRows,List.length_append]
  rw [row_length]

theorem row_walk (n : Nat) :
    Walk DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.source DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.target (cursor P L n)
      (row P L n) (cursor P L (n+1)) := by
  let A := actualMixedFan P L (natIndex P L n)
  have h := DiskCovering.Geometry.FiniteComplex.FiniteWalkRows.Walk.ofFn (source := DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.source) (target := DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.target)
    (A.ownerPath P) (A.ownerStep P) (fun _ => rfl) (fun _ => rfl)
  rw [A.ownerPath_first P,A.ownerPath_last P] at h
  have hcursor : cursor P L (n+1) = L.supportGuard P (natIndex P L n) := by
    change L.supportGuard P ((finRotate L.branch.k).symm (natIndex P L (n+1))) = _
    rw [natIndex_succ]
    exact congrArg (L.supportGuard P) ((finRotate L.branch.k).symm_apply_apply _)
  rw [hcursor]
  simpa only [row,DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerSteps,cursor,DiskCovering.N18.Lower.Classification.ActualDisk.RawInnerLabeling.supportGuard,A] using h

theorem prefix_walk (n : Nat) :
    Walk DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.source DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.target (cursor P L 0)
      (prefixSteps P L n) (cursor P L n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact ih.append (row_walk P L n)

theorem all_walk : Walk DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.source DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.target
    (cursor P L 0) (allSteps P L) (cursor P L 0) := by
  have h := prefix_walk P L L.branch.k
  simpa only [allSteps,cursor,natIndex,Nat.mod_self,Nat.zero_mod] using h

theorem row_faces_nodup (n : Nat) : ((row P L n).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face).Nodup := by
  rw [row_faces]
  exact actualBBIRun_nodup P L _

theorem rows_faces_disjoint {m n : Nat} (hm : m<L.branch.k) (hn : n<L.branch.k)
    (hmn : m≠n) : List.Disjoint ((row P L m).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face)
      ((row P L n).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face) := by
  intro f hfm hfn
  rw [row_faces] at hfm hfn
  have hm' := (actualBBIRun_mem_iff P L _ f).1 hfm
  have hn' := (actualBBIRun_mem_iff P L _ f).1 hfn
  obtain ⟨i,_,hu⟩ := L.BBI_unique_fan P f.val f.property
  have heq : natIndex P L m=natIndex P L n := (hu _ hm').trans (hu _ hn').symm
  have hv := congrArg Fin.val heq
  simp only [natIndex,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] at hv
  exact hmn hv

theorem prefix_faces_nodup (n : Nat) (hn : n≤L.branch.k) :
    ((prefixSteps P L n).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face).Nodup := by
  induction n with
  | zero => simp [prefixSteps,appendRows]
  | succ n ih =>
      rw [prefixSteps,appendRows,List.map_append,List.nodup_append]
      refine ⟨ih (by omega),row_faces_nodup P L n,?_⟩
      intro f hf g hg hfg
      subst g
      obtain ⟨s,hs,hface⟩ := List.mem_map.mp hf
      obtain ⟨m,hm,hsm⟩ := (appendRows_mem (row P L) n s).1 hs
      have hfm : f∈(row P L m).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face := List.mem_map.mpr ⟨s,hsm,hface⟩
      exact rows_faces_disjoint P L (m := m) (n := n) (by omega) (by omega) (by omega) hfm hg

theorem all_faces_complete (f : BBIFace P) : f∈(allSteps P L).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face := by
  obtain ⟨i,hi,_⟩ := L.BBI_unique_fan P f.val f.property
  have hrun : f∈actualBBIRun P L i := (actualBBIRun_mem_iff P L i f).2 hi
  have hrow : f∈(row P L i.val).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face := by
    rw [row_faces,natIndex_nat]
    exact hrun
  obtain ⟨s,hs,hf⟩ := List.mem_map.mp hrow
  exact List.mem_map.mpr ⟨s,(appendRows_mem (row P L) L.branch.k s).2
    ⟨i.val,i.isLt,hs⟩,hf⟩

theorem some_nonempty_fan : ∃ i : Fin L.branch.k, (actualMixedFan P L i).bbi P≠[] := by
  by_contra! hall
  have hstep (i : Fin L.branch.k) : L.supportGuard P i=L.supportGuard P (finRotate L.branch.k i) := by
    have h := ((actualMixedFan P L (finRotate L.branch.k i)).empty_iff_equal_guards P).1
      (hall (finRotate L.branch.k i))
    change (L.circleSupportDatum P ((finRotate L.branch.k).symm
      (finRotate L.branch.k i))).guard =
      (L.circleSupportDatum P (finRotate L.branch.k i)).guard at h
    change (L.circleSupportDatum P i).guard =
      (L.circleSupportDatum P (finRotate L.branch.k i)).guard
    exact (congrArg (fun j => (L.circleSupportDatum P j).guard)
      ((finRotate L.branch.k).symm_apply_apply i)).symm.trans h
  have hseq (n : Nat) : L.supportGuard P (natIndex P L n)=L.supportGuard P (natIndex P L 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [natIndex_succ,← hstep,ih]
  have hconst (i : Fin L.branch.k) : L.supportGuard P i=L.supportGuard P (natIndex P L 0) := by
    simpa only [natIndex_nat] using hseq i.val
  have hcard : (Finset.univ.image (L.supportGuard P)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact (hconst i).trans (hconst j).symm
  have hlower := (L.circle.distinct_guard_bounds L.circle_ray).1
  rw [← L.supportGuardSet_eq P] at hlower
  omega

theorem allSteps_pos : 0<(allSteps P L).length := by
  obtain ⟨i,hi⟩ := some_nonempty_fan P L
  have hlen : 0<((actualMixedFan P L i).bbi P).length := List.length_pos_iff.mpr hi
  let j : Fin ((actualMixedFan P L i).bbi P).length := ⟨0,hlen⟩
  let s := (actualMixedFan P L i).ownerStep P j
  have hrow : s∈row P L i.val := by
    rw [row,natIndex_nat]
    exact List.mem_ofFn.mpr ⟨j,rfl⟩
  have hall : s∈allSteps P L := (appendRows_mem (row P L) L.branch.k s).2
    ⟨i.val,i.isLt,hrow⟩
  exact List.length_pos_iff.mpr (fun hn => by simp only [hn, List.not_mem_nil] at hall)

theorem segment_get (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    ∃ hbound : prefixSize P L i.val+j.val<(allSteps P L).length,
      (allSteps P L).get ⟨prefixSize P L i.val+j.val,hbound⟩=
        (actualMixedFan P L i).ownerStep P j := by
  let jr : Fin (row P L i.val).length := ⟨j.val,by rw [row_length]; exact j.isLt⟩
  obtain ⟨hb,hget⟩ := appendRows_get_segment (row P L) i.isLt jr
  refine ⟨hb,?_⟩
  change (allSteps P L).get ⟨prefixSize P L i.val+j.val,hb⟩=(row P L i.val).get jr at hget
  rw [hget]
  simp only [List.get_eq_getElem]
  rw [List.getElem_of_eq (show row P L i.val = (actualMixedFan P L i).ownerSteps P by
    rw [row,natIndex_nat])]
  simp [DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerSteps,jr]

def globalIndex (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) : Fin (allSteps P L).length :=
  ⟨prefixSize P L i.val+j.val,(segment_get P L i j).choose⟩

theorem global_step (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    (allSteps P L).get (globalIndex P L i j)=(actualMixedFan P L i).ownerStep P j :=
  (segment_get P L i j).choose_spec

theorem face_index_bijective : Function.Bijective
    (fun j : Fin (allSteps P L).length => ((allSteps P L).get j).face) := by
  have hnodup := prefix_faces_nodup P L L.branch.k le_rfl
  constructor
  · intro i j hij
    have hget : ((allSteps P L).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face).get
        ⟨i.val,by simpa only [List.length_map] using i.isLt⟩=
        ((allSteps P L).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face).get
          ⟨j.val,by simpa only [List.length_map] using j.isLt⟩ := by
      simpa only [List.get_eq_getElem,List.getElem_map] using hij
    have h := List.nodup_iff_injective_get.mp hnodup hget
    exact Fin.ext (congrArg (fun x : Fin ((allSteps P L).map DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.face).length => x.val) h)
  · intro f
    obtain ⟨j,hj⟩ := (List.exists_mem_iff_get
      (p := fun q : BBIFace P => q=f)).mp ⟨f,all_faces_complete P L f,rfl⟩
    refine ⟨⟨j.val,by simpa using j.isLt⟩,?_⟩
    simpa only [List.get_eq_getElem,List.getElem_map] using hj

theorem source_at_prefix (i : Fin L.branch.k) :
    ((allSteps P L).get ⟨prefixSize P L i.val%(allSteps P L).length,
      Nat.mod_lt _ (allSteps_pos P L)⟩).source=
      (actualMixedFan P L i).ownerPath P ⟨0,by omega⟩ := by
  obtain ⟨ys,hy⟩ := appendRows_prefix (row P L) i.isLt.le
  change allSteps P L = prefixSteps P L i.val++ys at hy
  have hw : Walk DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.source DiskCovering.N18.Lower.Classification.ActualDisk.BBIWalkStep.target (cursor P L 0)
      (prefixSteps P L i.val++ys) (cursor P L 0) := by
    rw [← hy]
    exact all_walk P L
  have hp : 0<(prefixSteps P L i.val++ys).length := by rw [← hy]; exact allSteps_pos P L
  have h := (DiskCovering.N18.Lower.Geometry.FiniteWalkRows.Walk.source_at_prefix hw) (prefix_walk P L i.val) hp
  rw [DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerPath_first]
  have hc : cursor P L i.val=
      (L.circleSupportDatum P ((finRotate L.branch.k).symm i)).guard := by
    unfold cursor
    rw [natIndex_nat]
    rfl
  rw [← hc]
  have hlen : (prefixSteps P L i.val++ys).length = (allSteps P L).length :=
    (congrArg List.length hy).symm
  simp only [List.get_eq_getElem]
  rw [List.getElem_of_eq hy]
  simpa only [List.get_eq_getElem,prefixSize,hlen] using h

end OwnerWordProduction

theorem actualBBIOwnerCycle_exists (L : RawInnerLabeling P) :
    Nonempty (ActualBBIOwnerCycle P L) := by
  let steps := OwnerWordProduction.allSteps P L
  let ix : Fin steps.length ≃ BBIFace P := Equiv.ofBijective
    (fun j => (steps.get j).face) (OwnerWordProduction.face_index_bijective P L)
  refine ⟨{
    count := steps.length
    count_pos := OwnerWordProduction.allSteps_pos P L
    index := ix
    owner := fun j => (steps.get j).source
    root_pair := ?_
    «prefix» := OwnerWordProduction.prefixSize P L
    prefix_zero := rfl
    prefix_succ := OwnerWordProduction.prefixSize_succ P L
    prefix_last := rfl
    globalIndex := OwnerWordProduction.globalIndex P L
    globalIndex_val := fun _ _ => rfl
    index_global := ?_
    owner_global := ?_
    owner_prefix := OwnerWordProduction.source_at_prefix P L }⟩
  · intro j
    change (steps.get j).face.root P=_
    rw [(steps.get j).root_eq]
    have h := (DiskCovering.N18.Lower.Geometry.FiniteWalkRows.Walk.cyclic (OwnerWordProduction.all_walk P L))
      (OwnerWordProduction.allSteps_pos P L) j
    rw [h]
  · intro i j
    change ((OwnerWordProduction.allSteps P L).get
      (OwnerWordProduction.globalIndex P L i j)).face=_
    rw [OwnerWordProduction.global_step]
    rfl
  · intro i j
    change ((OwnerWordProduction.allSteps P L).get
      (OwnerWordProduction.globalIndex P L i j)).source=_
    rw [OwnerWordProduction.global_step]
    rfl

def actualBBIOwnerCycle (L : RawInnerLabeling P) : ActualBBIOwnerCycle P L :=
  Classical.choice (actualBBIOwnerCycle_exists P L)

namespace ActualBBIOwnerCycle

variable {L : RawInnerLabeling P} (C : ActualBBIOwnerCycle P L)

theorem owner_local (i : Fin L.branch.k)
    (j : Fin (((actualMixedFan P L i).bbi P).length+1)) :
    C.owner ⟨(C.prefix i.val+j.val)%C.count,Nat.mod_lt _ C.count_pos⟩=
      (actualMixedFan P L i).ownerPath P j := by
  by_cases hj : j.val<((actualMixedFan P L i).bbi P).length
  · let jj : Fin ((actualMixedFan P L i).bbi P).length := ⟨j.val,hj⟩
    have hbound : C.prefix i.val+j.val<C.count := by
      have h := (C.globalIndex i jj).isLt
      rwa [C.globalIndex_val] at h
    have heq : (⟨(C.prefix i.val+j.val)%C.count,Nat.mod_lt _ C.count_pos⟩ : Fin C.count)=
        C.globalIndex i jj := by
      apply Fin.ext
      change (C.prefix i.val+j.val)%C.count = (C.globalIndex i jj).val
      rw [C.globalIndex_val,Nat.mod_eq_of_lt hbound]
    rw [heq,C.owner_global]
    congr 1
  · have hjlast : j=Fin.last ((actualMixedFan P L i).bbi P).length := by
      apply Fin.ext
      have hb := j.isLt
      simp only [Fin.val_last]
      omega
    subst j
    have hprefix : (C.prefix i.val+((actualMixedFan P L i).bbi P).length)%C.count=
        C.prefix (finRotate L.branch.k i).val%C.count := by
      rw [← C.prefix_succ i]
      by_cases hi : i.val+1<L.branch.k
      · rw [finRotate_val,Nat.mod_eq_of_lt hi]
      · have he : i.val+1=L.branch.k := by have := i.isLt; omega
        rw [finRotate_val,he,Nat.mod_self,C.prefix_last,C.prefix_zero,Nat.mod_self,Nat.zero_mod]
    have hindex : (⟨(C.prefix i.val+(Fin.last ((actualMixedFan P L i).bbi P).length).val)%C.count,
        Nat.mod_lt _ C.count_pos⟩ : Fin C.count)=
        ⟨C.prefix (finRotate L.branch.k i).val%C.count,Nat.mod_lt _ C.count_pos⟩ :=
      Fin.ext hprefix
    rw [hindex,C.owner_prefix]
    exact (L.ownerPaths_glue P i).symm

end ActualBBIOwnerCycle

end
end DiskCovering.N18.Lower.Classification.ActualDisk
