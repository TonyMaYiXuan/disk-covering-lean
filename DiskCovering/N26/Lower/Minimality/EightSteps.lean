module

public import DiskCovering.N26.Lower.Minimality.EightOrder
public import DiskCovering.N26.Lower.B15.Macro.Supports
meta import DiskCovering.N26.Lower.Minimality.EightOrder
meta import DiskCovering.N26.Lower.B15.Macro.Supports

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.EightSteps
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Minimality.OwnerCuts DiskCovering.N26.Lower.Minimality.EightOrder DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

private theorem beginning : ∀ a b : Fin 15, a≠b → before a b a := by native_decide
private theorem advance : ∀ a b t : Fin 15, before a b t →
    before a b (finRotate 15 t) ∨ finRotate 15 t=b := by native_decide
private theorem overlap : ∀ a b c d t : Fin 15, before a b t → before c d t →
    before a b c ∨ before c d a := by native_decide
private theorem total : ∀ a b : Fin 15, (∑ t : Fin 15,if before a b t then 1 else 0 : ℕ)=distance a b := by
  native_decide
private theorem iterate_label : ∀ a b : Fin 15, (finRotate 15)^[distance a b] a=b := by native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=15) (h8 : A.rim.size=8)

def step (i : Fin A.rim.size) : ℕ :=
  distance (mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) (mark D hb A i)

theorem owner_transport (i : Fin A.rim.size) :
    A.supportOwner i=D.boundary.next^[step D A hb i] (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) := by
  let w := step D A hb i
  let a := mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  let b := mark D hb A i
  have conjugate (t : ℕ) : finCongr hb.symm ((finRotate 15)^[t] a)=
      D.boundary.next^[t] (finCongr hb.symm a) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',DiskCovering.N26.Lower.Minimality.OwnerCuts.next D hb,ih]
  have walk := conjugate w
  rw [show (finRotate 15)^[w] a=b from iterate_label a b] at walk
  exact walk

include hR hm hb h8

/-- The actual support arcs partition all fifteen original outer edges:
each endpoint starts the next arc, and overlapping arcs would contain
one another's starting owner. -/
theorem wind_once : ∑ i,step D A hb i=15 := by
  let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim
  let m := mark D hb A
  let live := fun (i : Fin A.rim.size) (t : Fin 15) => before (m (p i)) (m i) t
  obtain ⟨X⟩ := DiskCovering.N26.Lower.Classification.original_cycle D hR
  have inj : Function.Injective m :=
    (finCongr hb).injective.comp (DiskCovering.N26.Lower.Minimality.EightSupport.support_injective D hR hm hb A X h8)
  have pInj : Function.Injective p := (finRotate A.rim.size).symm.injective
  have source (i : Fin A.rim.size) : live i (m (p i)) := by
    apply beginning
    apply inj.ne
    intro eq
    have rotation := (finRotate A.rim.size).apply_symm_apply i
    change finRotate A.rim.size (p i)=i at rotation
    rw [eq] at rotation
    exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i rotation
  have forward {t : Fin 15} (h : ∃ i,live i t) : ∃ i,live i (finRotate 15 t) := by
    obtain ⟨i,hi⟩ := h
    rcases advance _ _ _ hi with stay|atEnd
    · exact ⟨i,stay⟩
    · refine ⟨finRotate A.rim.size i,?_⟩
      rw [atEnd]
      simpa only [p,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using source (finRotate A.rim.size i)
  have covered (t : Fin 15) : ∃ i,live i t := by
    let i : Fin A.rim.size := ⟨0,by omega⟩
    let b := m (p i)
    have loop (n : ℕ) : ∃ j,live j ((finRotate 15)^[n] b) := by
      induction n with
      | zero => exact ⟨i,source i⟩
      | succ n ih => rw [Function.iterate_succ_apply']; exact forward ih
    obtain ⟨k,hk⟩ := (rotateAt_bijective b).surjective t
    exact hk ▸ loop k.val
  have only {i j : Fin A.rim.size} {t : Fin 15} (hi : live i t) (hj : live j t) : i=j := by
    by_contra ne
    have forbidden (u v : Fin A.rim.size) (uv : u≠v) :
        ¬before (m (p u)) (m u) (m (p v)) :=
      no_mark D hb A hR hm h8 u (p v) (pInj.ne uv.symm)
    exact (overlap _ _ _ _ _ hi hj).elim (forbidden i j ne) (forbidden j i (fun eq => ne eq.symm))
  have unit (t : Fin 15) : (∑ i,if live i t then 1 else 0 : ℕ)=1 := by
    obtain ⟨i,hi⟩ := covered t
    have single (j : Fin A.rim.size) : live j t ↔ j=i := ⟨fun hj => only hj hi,fun eq => eq.symm ▸ hi⟩
    simp only [single,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  calc
    (∑ i,step D A hb i) = ∑ i,∑ t : Fin 15,if live i t then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (total (m (p i)) (m i)).symm
    _ = ∑ t : Fin 15, ∑ i,if live i t then 1 else 0 := Finset.sum_comm
    _ = 15 := by simp [unit]

/-- The eight-shell B15 branch is impossible for the original frame,
including its original ear and every nonsaturated root block. -/
theorem excludes : False :=
  B15.Macro.Residual.B15Macro.eight_from_original_supports D A hm hb h8 (step D A hb)
    (owner_transport D A hb) (wind_once D A hR hm hb h8) hR

end
end DiskCovering.N26.Lower.Minimality.EightSteps
