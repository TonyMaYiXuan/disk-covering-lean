module

public import DiskCovering.N22.Lower.Classification.D3AnnulusOriginalOrder
public import DiskCovering.N22.Lower.Residual.D3Shape
public import DiskCovering.N22.Lower.Residual.D3InnerEarLower

@[expose] public section

/-! Construction of the common finite D3 shape from the same actual
Voronoi cycle, actual full wheel and actual outer annulus. -/

namespace DiskCovering.N22.Classification

open UnitDiskVoronoi FiniteDirectedCycles
open Residual.D3Shape
open scoped BigOperators Classical
noncomputable section

private theorem cast_rotate {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h (finRotate n i)=finRotate m (Fin.cast h i) := by subst m; rfl

private theorem cast_previous {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h ((finRotate n).symm i)=(finRotate m).symm (Fin.cast h i) := by subst m; rfl

private theorem cast_iterate {n m : ℕ} (h : n=m) (i : Fin n) (t : ℕ) :
    Fin.cast h ((finRotate n)^[t] i)=(finRotate m)^[t] (Fin.cast h i) := by subst m; rfl

namespace StrictVoronoiCover.ActualAngularCycle.D3Annulus

variable {D : StrictVoronoiCover} {C : D.ActualAngularCycle} (A : C.D3Annulus)

def shapeIndex (_annulus : C.D3Annulus) (hk : C.cycle.length=7) :
    Fin 7 → Fin C.cycle.length := Fin.cast hk.symm

def shapeGap (hk : C.cycle.length=7) (i : Fin 7) : Fin 3 :=
  ⟨A.gap (A.shapeIndex hk i),by have h := A.gap_le_two (A.shapeIndex hk i); omega⟩

def shapeEar (hk : C.cycle.length=7) : Option (Fin 7) := A.earFan.map (Fin.cast hk)

def shapeSupport (hB : D.B=14) (hk : C.cycle.length=7) (i : Fin 7) : Fin 14 :=
  Fin.cast hB (C.nextOwner (A.shapeIndex hk i))

def shapeBase (hB : D.B=14) (hk : C.cycle.length=7) : Fin 14 :=
  A.shapeSupport hB hk 6

theorem shapeIndex_next (hk : C.cycle.length=7) (i : Fin 7) :
    A.shapeIndex hk (next7 i)=finRotate C.cycle.length (A.shapeIndex hk i) :=
  cast_rotate hk.symm i

theorem shapeIndex_previous (hk : C.cycle.length=7) (i : Fin 7) :
    A.shapeIndex hk (previous7 i)=C.previous (A.shapeIndex hk i) :=
  cast_previous hk.symm i

theorem shapeEar_some (hk : C.cycle.length=7) (i : Fin 7) :
    A.shapeEar hk=some i ↔ A.earFan=some (A.shapeIndex hk i) := by
  cases he:A.earFan with
  | none => simp [shapeEar,he]
  | some j =>
      simp only [shapeEar,he,Option.map_some,Option.some.injEq]
      constructor
      · intro h
        simpa [shapeIndex] using congrArg (Fin.cast hk.symm) h
      · intro h
        simpa [shapeIndex] using congrArg (Fin.cast hk) h

theorem shape_valid (hB : D.B=14) (hk : C.cycle.length=7) :
    Valid (A.shapeGap hk) (A.shapeEar hk) := by
  have hsum : (∑ i : Fin 7,(A.shapeGap hk i).val)+7=A.count := by
    calc
      _ = ∑ i : Fin 7,(A.gap (A.shapeIndex hk i)+1) := by
        simp [shapeGap,Finset.sum_add_distrib]
      _ = ∑ i : Fin C.cycle.length,(A.gap i+1) :=
        Equiv.sum_comp (finCongr hk.symm) (fun i => A.gap i+1)
      _ = A.count := A.gap_sum
  have hearCount : (∑ i : Fin 7,if A.shapeEar hk=some i then 1 else 0)=
      if A.ear.isSome then 1 else 0 := by
    have hs : (A.shapeEar hk).isSome=A.ear.isSome := by
      rw [← A.earFan_isSome]
      cases he:A.earFan <;> simp [shapeEar,he]
    rw [← hs]
    cases A.shapeEar hk <;> simp
  constructor
  · change (∑ i,((A.shapeGap hk i).val+
        if A.shapeEar hk=some i then 1 else 0))=7
    rw [Finset.sum_add_distrib,hearCount]
    have hc := A.count_ear.trans hB
    omega
  · intro i hi
    apply Fin.ext
    exact A.earFan_gap ((A.shapeEar_some hk i).mp hi)

theorem shape_support_recurrence (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) :
    A.shapeSupport hB hk i=advance14
      (A.shapeSupport hB hk (previous7 i))
      (midCount (A.shapeGap hk) (A.shapeEar hk) i+1) := by
  have hi := A.original_support_successor hcount (A.shapeIndex hk i)
  have hprevious : Fin.cast hB (C.previousOwner (A.shapeIndex hk i))=
      A.shapeSupport hB hk (previous7 i) := by
    dsimp [shapeSupport,StrictVoronoiCover.ActualAngularCycle.previousOwner,
      StrictVoronoiCover.ActualAngularCycle.nextOwner]
    rw [A.shapeIndex_previous]
  have hsteps : midCount (A.shapeGap hk) (A.shapeEar hk) i+1=
      A.gap (A.shapeIndex hk i)+1+
        if A.earFan=some (A.shapeIndex hk i) then 1 else 0 := by
    simp only [midCount,shapeGap,A.shapeEar_some]
    omega
  rw [hsteps]
  change Fin.cast hB (C.nextOwner (A.shapeIndex hk i))=_
  rw [hi]
  have hc := cast_iterate hB (C.previousOwner (A.shapeIndex hk i))
    (A.gap (A.shapeIndex hk i)+1+if A.earFan=some (A.shapeIndex hk i) then 1 else 0)
  change Fin.cast hB (D.ownerAdvance _ _)=advance14 _ _ at hc
  rw [hprevious] at hc
  exact hc

theorem shape_owner (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) :
    Fin.cast hB.symm (Residual.D3Shape.owner (A.shapeBase hB hk) (A.shapeGap hk) (A.shapeEar hk) i)=
      C.nextOwner (A.shapeIndex hk i) := by
  have h := owner_of_recurrence (A.shapeSupport hB hk)
    (A.shapeGap hk) (A.shapeEar hk) (A.shape_support_recurrence hB hk hcount) i
  apply Fin.ext
  exact congrArg (fun k : Fin 14 => k.val) h.symm

theorem shape_previous_owner (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) :
    Fin.cast hB.symm
        (Residual.D3Shape.owner (A.shapeBase hB hk) (A.shapeGap hk) (A.shapeEar hk) (previous7 i))=
      C.previousOwner (A.shapeIndex hk i) := by
  rw [A.shape_owner hB hk hcount,A.shapeIndex_previous]
  rfl

theorem shape_fanOwner (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) (t : ℕ) :
    Fin.cast hB.symm
        (Residual.D3Shape.fanOwner (A.shapeBase hB hk) (A.shapeGap hk) (A.shapeEar hk) i t)=
      D.ownerAdvance (C.previousOwner (A.shapeIndex hk i))
        (t+if A.earFan=some (A.shapeIndex hk i) ∧ 0<t then 1 else 0) := by
  unfold Residual.D3Shape.fanOwner
  simp only [A.shapeEar_some]
  have hc := cast_iterate hB.symm
    (Residual.D3Shape.owner (A.shapeBase hB hk) (A.shapeGap hk) (A.shapeEar hk) (previous7 i))
    (t+if A.earFan=some (A.shapeIndex hk i) ∧ 0<t then 1 else 0)
  rw [A.shape_previous_owner hB hk hcount] at hc
  exact hc

/-- Every face source of the canonical finite shape is this competitor's
actual face. No new witnesses, fitted centers or inferred pins are added. -/
def physical (hB : D.B=14) (hk : C.cycle.length=7) : Physical D where
  boundary_count := hB
  inner := fun i => C.cycle.vertex (A.shapeIndex hk i)
  origin := D.originSite
  gap := A.shapeGap hk
  ear := A.shapeEar hk
  valid := A.shape_valid hB hk
  base := A.shapeBase hB hk
  face_exists := by
    have hK := C.d3_seven_owner_count hB hk
    have hcount : C.cycle.length=C.K := hk.trans hK.symm
    intro s hs
    cases s with
    | wheel i =>
        obtain ⟨f,hf⟩ := C.fourteen_seven_full_wheel hB hk (A.shapeIndex hk i)
        refine ⟨f,?_⟩
        simpa only [faceNodes,Finset.image_insert,Finset.image_singleton,
          A.shapeIndex_next] using hf
    | support i =>
        refine ⟨(C.support (A.shapeIndex hk i)).outside,?_⟩
        rw [(C.support (A.shapeIndex hk i)).outside_eq]
        ext x
        simp only [faceNodes,Finset.image_insert,Finset.image_singleton,
          A.shape_owner hB hk hcount,A.shapeIndex_next,
          StrictVoronoiCover.ActualAngularCycle.nextOwner,
          Finset.mem_insert,Finset.mem_singleton]
        tauto
    | fan i t =>
        have ht : t.val<A.gap (A.shapeIndex hk i)+1 := by
          change t.val≤A.gap (A.shapeIndex hk i) at hs
          omega
        let u : Fin (A.gap (A.shapeIndex hk i)+1) := ⟨t.val,ht⟩
        refine ⟨A.face (A.shapeIndex hk i) u,?_⟩
        have hf := A.actual_fan_face_original hcount (A.shapeIndex hk i) u
        simpa only [faceNodes,Finset.image_insert,Finset.image_singleton,
          A.shape_fanOwner hB hk hcount,u] using hf
    | ear i =>
        change A.shapeEar hk=some i at hs
        obtain ⟨o,ho,hg,hprev,hnext⟩ :=
          A.earFan_spec ((A.shapeEar_some hk i).mp hs)
        obtain ⟨f,hf⟩ := (A.ear_iff o).mp ho
        have hmid : Fin.cast hB.symm
            (advance14 (Residual.D3Shape.owner (A.shapeBase hB hk) (A.shapeGap hk)
              (A.shapeEar hk) (previous7 i)) 1)=o := by
          rw [advance14,cast_iterate,A.shape_previous_owner hB hk hcount]
          change D.ownerAdvance (C.previousOwner (A.shapeIndex hk i)) 1=o
          rw [D.ownerAdvance_one,hprev,D.owner_next_previous]
        refine ⟨f,?_⟩
        simpa only [faceNodes,Finset.image_insert,Finset.image_singleton,
          A.shape_previous_owner hB hk hcount,A.shape_owner hB hk hcount,
          hmid,hprev,hnext] using hf

end StrictVoronoiCover.ActualAngularCycle.D3Annulus
end
end DiskCovering.N22.Classification
