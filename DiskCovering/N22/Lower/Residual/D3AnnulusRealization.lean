module

public import DiskCovering.N22.Lower.Classification.D3AnnulusOriginalOrder
public import DiskCovering.N22.Lower.Residual.D3Shape
public import DiskCovering.N22.Lower.Residual.D3InnerEarLower

@[expose] public section

/-! Construction of the common finite D3 shape from the same actual
Voronoi cycle, actual full wheel and actual outer annulus. -/

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N22.Lower.Residual.D3Shape
open scoped BigOperators Classical
noncomputable section

private theorem cast_rotate {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h (finRotate n i)=finRotate m (Fin.cast h i) := by subst m; rfl

private theorem cast_previous {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h ((finRotate n).symm i)=(finRotate m).symm (Fin.cast h i) := by subst m; rfl

private theorem cast_iterate {n m : ℕ} (h : n=m) (i : Fin n) (t : ℕ) :
    Fin.cast h ((finRotate n)^[t] i)=(finRotate m)^[t] (Fin.cast h i) := by subst m; rfl

namespace StrictVoronoiCover.ActualAngularCycle.D3Annulus
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.D3Annulus (actual_fan_face_original count count_ear ear earFan earFan_gap earFan_isSome earFan_spec ear_iff face gap gap_le_two gap_sum original_support_successor)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (D3Annulus K d3_seven_owner_count nextOwner previous previousOwner)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle originSite ownerAdvance ownerAdvance_one owner_next_previous)

variable {D : StrictVoronoiCover} {C : D.ActualAngularCycle} (A : C.D3Annulus)

def shapeIndex (_annulus : C.D3Annulus) (hk : C.cycle.length=7) :
    Fin 7 → Fin C.cycle.length := Fin.cast hk.symm

def shapeGap (hk : C.cycle.length=7) (i : Fin 7) : Fin 3 :=
  ⟨A.gap ((shapeIndex A) hk i),by have h := A.gap_le_two ((shapeIndex A) hk i); omega⟩

def shapeEar (hk : C.cycle.length=7) : Option (Fin 7) := A.earFan.map (Fin.cast hk)

def shapeSupport (hB : D.B=14) (hk : C.cycle.length=7) (i : Fin 7) : Fin 14 :=
  Fin.cast hB (C.nextOwner ((shapeIndex A) hk i))

def shapeBase (hB : D.B=14) (hk : C.cycle.length=7) : Fin 14 :=
  (shapeSupport A) hB hk 6

theorem shapeIndex_next (hk : C.cycle.length=7) (i : Fin 7) :
    (shapeIndex A) hk (next7 i)=finRotate C.cycle.length ((shapeIndex A) hk i) :=
  cast_rotate hk.symm i

theorem shapeIndex_previous (hk : C.cycle.length=7) (i : Fin 7) :
    (shapeIndex A) hk (previous7 i)=C.previous ((shapeIndex A) hk i) :=
  cast_previous hk.symm i

theorem shapeEar_some (hk : C.cycle.length=7) (i : Fin 7) :
    (shapeEar A) hk=some i ↔ A.earFan=some ((shapeIndex A) hk i) := by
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
    Valid ((shapeGap A) hk) ((shapeEar A) hk) := by
  have hsum : (∑ i : Fin 7,((shapeGap A) hk i).val)+7=A.count := by
    calc
      _ = ∑ i : Fin 7,(A.gap ((shapeIndex A) hk i)+1) := by
        simp [shapeGap,Finset.sum_add_distrib]
      _ = ∑ i : Fin C.cycle.length,(A.gap i+1) :=
        Equiv.sum_comp (finCongr hk.symm) (fun i => A.gap i+1)
      _ = A.count := A.gap_sum
  have hearCount : (∑ i : Fin 7,if (shapeEar A) hk=some i then 1 else 0)=
      if A.ear.isSome then 1 else 0 := by
    have hs : ((shapeEar A) hk).isSome=A.ear.isSome := by
      rw [← A.earFan_isSome]
      cases he:A.earFan <;> simp [shapeEar,he]
    rw [← hs]
    cases (shapeEar A) hk <;> simp
  constructor
  · change (∑ i,(((shapeGap A) hk i).val+
        if (shapeEar A) hk=some i then 1 else 0))=7
    rw [Finset.sum_add_distrib,hearCount]
    have hc := A.count_ear.trans hB
    omega
  · intro i hi
    apply Fin.ext
    exact A.earFan_gap (((shapeEar_some A) hk i).mp hi)

theorem shape_support_recurrence (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) :
    (shapeSupport A) hB hk i=advance14
      ((shapeSupport A) hB hk (previous7 i))
      (midCount ((shapeGap A) hk) ((shapeEar A) hk) i+1) := by
  have hi := A.original_support_successor hcount ((shapeIndex A) hk i)
  have hprevious : Fin.cast hB (C.previousOwner ((shapeIndex A) hk i))=
      (shapeSupport A) hB hk (previous7 i) := by
    dsimp [shapeSupport,DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.previousOwner,
      DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.nextOwner]
    rw [(shapeIndex_previous A)]
  have hsteps : midCount ((shapeGap A) hk) ((shapeEar A) hk) i+1=
      A.gap ((shapeIndex A) hk i)+1+
        if A.earFan=some ((shapeIndex A) hk i) then 1 else 0 := by
    simp only [midCount,shapeGap,(shapeEar_some A)]
    omega
  rw [hsteps]
  change Fin.cast hB (C.nextOwner ((shapeIndex A) hk i))=_
  rw [hi]
  have hc := cast_iterate hB (C.previousOwner ((shapeIndex A) hk i))
    (A.gap ((shapeIndex A) hk i)+1+if A.earFan=some ((shapeIndex A) hk i) then 1 else 0)
  change Fin.cast hB (D.ownerAdvance _ _)=advance14 _ _ at hc
  rw [hprevious] at hc
  exact hc

theorem shape_owner (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) :
    Fin.cast hB.symm (DiskCovering.N22.Lower.Residual.D3Shape.owner ((shapeBase A) hB hk) ((shapeGap A) hk) ((shapeEar A) hk) i)=
      C.nextOwner ((shapeIndex A) hk i) := by
  have h := owner_of_recurrence ((shapeSupport A) hB hk)
    ((shapeGap A) hk) ((shapeEar A) hk) ((shape_support_recurrence A) hB hk hcount) i
  apply Fin.ext
  exact congrArg (fun k : Fin 14 => k.val) h.symm

theorem shape_previous_owner (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) :
    Fin.cast hB.symm
        (DiskCovering.N22.Lower.Residual.D3Shape.owner ((shapeBase A) hB hk) ((shapeGap A) hk) ((shapeEar A) hk) (previous7 i))=
      C.previousOwner ((shapeIndex A) hk i) := by
  rw [(shape_owner A) hB hk hcount,(shapeIndex_previous A)]
  rfl

theorem shape_fanOwner (hB : D.B=14) (hk : C.cycle.length=7)
    (hcount : C.cycle.length=C.K) (i : Fin 7) (t : ℕ) :
    Fin.cast hB.symm
        (DiskCovering.N22.Lower.Residual.D3Shape.fanOwner ((shapeBase A) hB hk) ((shapeGap A) hk) ((shapeEar A) hk) i t)=
      D.ownerAdvance (C.previousOwner ((shapeIndex A) hk i))
        (t+if A.earFan=some ((shapeIndex A) hk i) ∧ 0<t then 1 else 0) := by
  unfold DiskCovering.N22.Lower.Residual.D3Shape.fanOwner
  simp only [(shapeEar_some A)]
  have hc := cast_iterate hB.symm
    (DiskCovering.N22.Lower.Residual.D3Shape.owner ((shapeBase A) hB hk) ((shapeGap A) hk) ((shapeEar A) hk) (previous7 i))
    (t+if A.earFan=some ((shapeIndex A) hk i) ∧ 0<t then 1 else 0)
  rw [(shape_previous_owner A) hB hk hcount] at hc
  exact hc

/-- Every face source of the canonical finite shape is this competitor's
actual face. No new witnesses, fitted centers or inferred pins are added. -/
def physical (hB : D.B=14) (hk : C.cycle.length=7) : Physical D where
  boundary_count := hB
  inner := fun i => C.cycle.vertex ((shapeIndex A) hk i)
  origin := D.originSite
  gap := (shapeGap A) hk
  ear := (shapeEar A) hk
  valid := (shape_valid A) hB hk
  base := (shapeBase A) hB hk
  face_exists := by
    have hK := C.d3_seven_owner_count hB hk
    have hcount : C.cycle.length=C.K := hk.trans hK.symm
    intro s hs
    cases s with
    | wheel i =>
        obtain ⟨f,hf⟩ := (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.fourteen_seven_full_wheel C) hB hk ((shapeIndex A) hk i)
        refine ⟨f,?_⟩
        simpa only [faceNodes,Finset.image_insert,Finset.image_singleton,
          (shapeIndex_next A)] using hf
    | support i =>
        refine ⟨(C.support ((shapeIndex A) hk i)).outside,?_⟩
        rw [(C.support ((shapeIndex A) hk i)).outside_eq]
        ext x
        simp only [faceNodes,Finset.image_insert,Finset.image_singleton,
          (shape_owner A) hB hk hcount,(shapeIndex_next A),
          DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.nextOwner,
          Finset.mem_insert,Finset.mem_singleton]
        tauto
    | fan i t =>
        have ht : t.val<A.gap ((shapeIndex A) hk i)+1 := by
          change t.val≤A.gap ((shapeIndex A) hk i) at hs
          omega
        let u : Fin (A.gap ((shapeIndex A) hk i)+1) := ⟨t.val,ht⟩
        refine ⟨A.face ((shapeIndex A) hk i) u,?_⟩
        have hf := A.actual_fan_face_original hcount ((shapeIndex A) hk i) u
        simpa only [faceNodes,Finset.image_insert,Finset.image_singleton,
          (shape_fanOwner A) hB hk hcount,u] using hf
    | ear i =>
        change (shapeEar A) hk=some i at hs
        obtain ⟨o,ho,hg,hprev,hnext⟩ :=
          A.earFan_spec (((shapeEar_some A) hk i).mp hs)
        obtain ⟨f,hf⟩ := (A.ear_iff o).mp ho
        have hmid : Fin.cast hB.symm
            (advance14 (DiskCovering.N22.Lower.Residual.D3Shape.owner ((shapeBase A) hB hk) ((shapeGap A) hk)
              ((shapeEar A) hk) (previous7 i)) 1)=o := by
          rw [advance14,cast_iterate,(shape_previous_owner A) hB hk hcount]
          change D.ownerAdvance (C.previousOwner ((shapeIndex A) hk i)) 1=o
          rw [D.ownerAdvance_one,hprev,D.owner_next_previous]
        refine ⟨f,?_⟩
        simpa only [faceNodes,Finset.image_insert,Finset.image_singleton,
          (shape_previous_owner A) hB hk hcount,(shape_owner A) hB hk hcount,
          hmid,hprev,hnext] using hf

end StrictVoronoiCover.ActualAngularCycle.D3Annulus
end
end DiskCovering.N22.Lower.Residual.Classification
