module

public import DiskCovering.N26.Lower.B16.Ring.Fans
meta import DiskCovering.N26.Lower.B16.Ring.Fans

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Minimality.FullRim
open Uniform.Residual.B16Uniform.Census DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.Macro.Residual.B15Macro
open scoped Classical

def ordinaryFaces (w : List Nat) : List (Finset Center) := (List.range w.length).flatMap fun i =>
  (List.range (w.getD i 0)).map fun j =>
    let start := advanceBefore w i+j
    Classification.Uniform.triple (start%16) ((start+1)%16) (16+i)

private theorem distance_iter : ∀(a t : Fin 16),Cuts.distance a ((finRotate 16)^[t.val] a)=t.val :=
  by native_decide

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))

include hb full in
private theorem fan_size (i : Fin A.rim.size) : A.advance i<16 := by
  have inj : Function.Injective (A.ownerAt full i) := by
    intro x y h
    have eq := congrArg D.boundary.owner h
    rw [A.ownerAt_eq,A.ownerAt_eq] at eq
    have hit := congrArg Fin.val ((A.star i).vertex.injective eq)
    change x.val+1=y.val+1 at hit
    exact Fin.ext (by omega)
  have count := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at count
  change A.advance i+1≤D.B at count
  omega

include full uncap

theorem uncapped_step (i : Fin A.rim.size) : Winding.step D A hb i=A.advance i := by
  let v := A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  let t : Fin 16 := ⟨A.advance i,fan_size D A hb full i⟩
  have move (n : Nat) : finCongr hb (D.boundary.next^[n] v)=(finRotate 16)^[n] (finCongr hb v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ih]
      rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate]
  unfold Winding.step Order.mark
  rw [A.support_advance full uncap i,move (A.advance i)]
  exact distance_iter (finCongr hb v) t

theorem ordinary_real (cut : Fin A.rim.size) :
    ∀f∈ordinaryFaces (word D A hb cut), f∈fanFaces D A hb full cut := by
  let w := word D A hb cut
  intro f hf
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  have il : i<A.rim.size := by simpa [w,word,supportWord] using List.mem_range.mp hi
  let ii : Fin A.rim.size := ⟨i,il⟩
  let s := sector A cut i
  have len : (w.getD i 0)=A.advance s := by
    simpa [w,word,supportWord,List.getD,il,s] using uncapped_step D A hb full uncap s
  let jj : Fin (A.advance s) := ⟨j,len ▸ List.mem_range.mp hj⟩
  apply List.mem_flatMap.mpr
  refine ⟨ii,List.mem_finRange _,List.mem_map.mpr ⟨jj,List.mem_finRange _,?_⟩⟩
  let p := advanceBefore w i
  let b := firstOwner (D:=D) A cut
  have source : A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim s)=D.boundary.next^[p] b :=
    support_address D A (Winding.step D A hb) (transport D A hb) cut i il.le
  have address (t : Fin (A.advance s+1)) :
      fanOwner D A hb full cut ii t=cyclicPin (p+t.val) := by
    apply (arcOf D hb b).injective
    rw [arc_iter]
    change arcOf D hb b ((arcOf D hb b).symm (A.ownerAt full s t))=_
    rw [Equiv.apply_symm_apply,A.ownerAt_iterate full uncap,source,Nat.add_comm p,Function.iterate_add_apply]
  simp only [fanFace,address,cyclicPin]; rfl

theorem uncapped_metric (small : A.rim.size≤10) (cut : Fin A.rim.size) (cap : R≤workingUpper) :
    Metric.consistent (centralNet (positions D A hb cut) (centralCode D A hb cut) ++
      ordinaryFaces (word D A hb cut))=true := by
  let fs := centralNet (positions D A hb cut) (centralCode D A hb cut) ++ ordinaryFaces (word D A hb cut)
  have inc (f) (h : f∈fs) := List.mem_append.mpr ((List.mem_append.mp h).imp_right
    (ordinary_real D A hb full uncap cut f))
  obtain ⟨T⟩ := full_face_realization D A hb full cut small inc
  exact Metric.actual_consistent T cap

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
