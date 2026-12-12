module

public import DiskCovering.N26.Lower.B16.Ring.Original
public import DiskCovering.N26.Lower.B16.Ring.Winding
meta import DiskCovering.N26.Lower.B16.Ring.Original
meta import DiskCovering.N26.Lower.B16.Ring.Winding

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open Uniform.Residual.B16Uniform.Census B15.Macro.Residual.B15Macro DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim Minimality.RimCounts
open scoped Classical BigOperators

def weakWords : Nat → Nat → List (List Nat)
  | 0,s => if s=0 then [[]] else []
  | k+1,s => (List.range (s+1)).flatMap fun a => (weakWords k (s-a)).map (a::·)

theorem words_complete (w : List Nat) : w∈weakWords w.length w.sum := by
  induction w with
  | nil => simp [weakWords]
  | cons a w ih =>
    simp only [List.length_cons,List.sum_cons,weakWords]
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    rw [show a+w.sum-a=w.sum by omega]
    exact List.mem_map.mpr ⟨w,ih,rfl⟩

def wordPins (w : List Nat) : List Anchor :=
  List.ofFn fun i : Fin w.length => cyclicPin (advanceBefore w i.val)

private theorem iterate_label : ∀ a b : Fin 16, (finRotate 16)^[Cuts.distance a b] a=b := by native_decide

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16)

theorem transport : SupportSteps D A (Winding.step D A hb) := by
  intro i
  let w := Winding.step D A hb i
  let a := Order.mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  let b := Order.mark D hb A i
  have move (n : Nat) :
      finCongr hb.symm ((finRotate 16)^[n] a)=D.boundary.next^[n] (finCongr hb.symm a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Cuts.next D hb,ih]
  have h := move w
  rw [show (finRotate 16)^[w] a=b from iterate_label a b] at h
  exact h

def word (cut : Fin A.rim.size) := supportWord A (Winding.step D A hb) cut

theorem pins_eq (cut : Fin A.rim.size) :
    wordPins (word D A hb cut)=positions D A hb cut := by
  apply List.ext_getElem
  · simp [wordPins,word,supportWord,positions]
  · intro i hl hr
    have hi : i<A.rim.size := by simpa [positions] using hr
    simp only [wordPins,positions,List.getElem_ofFn]
    apply (arcOf D hb (firstOwner (D:=D) A cut)).injective
    rw [Equiv.apply_symm_apply,arc_iter]
    exact (support_address D A (Winding.step D A hb) (transport D A hb) cut i hi.le).symm

theorem actual_word (cap : R≤workingUpper) (hm : D.m=26) (cut : Fin A.rim.size) :
    word D A hb cut∈weakWords A.rim.size 16 ∧ wordPins (word D A hb cut)=positions D A hb cut := by
  let w := word D A hb cut
  have hk : w.length=A.rim.size := by simp [w,word,supportWord]
  have total : w.sum=16 := by
    change (List.ofFn fun i : Fin A.rim.size => Winding.step D A hb (sector A cut i.val)).sum=16
    rw [List.sum_ofFn]
    exact ((Equiv.ofBijective (rotateAt cut) (rotateAt_bijective cut)).sum_comp _).trans
      (Winding.wind_all D A hb cap hm)
  exact ⟨by simpa only [hk,total] using words_complete w,pins_eq D A hb cut⟩

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
