module

public import DiskCovering.N26.Lower.B16.K9.Linked.Catalog
public import DiskCovering.N26.Lower.B16.Ring.Central

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (Embedding)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.Candidate Ring.Residual.B16Ring Minimality.FullRim DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

theorem rotated_image {k : Nat} {X : Type*} [DecidableEq X]
    (b : Fin k) (f : Fin k → X) :
    Finset.univ.image (fun i => f (rotateAt b i))=Finset.univ.image f := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,rfl⟩ := (rotateAt_bijective b).surjective i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

/-- A change of first index in the original, positively oriented boundary.
Each inside face, outside face and supporter keeps its original site labels. -/
@[reducible]
def recutRim {m : Nat} {d : Fin m → Point} {Q : Finset (Fin m)}
    (r : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data d Q) (b : Fin r.size) : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data d Q where
  size := r.size
  size_ge_three := r.size_ge_three
  vertex := ⟨fun i => r.vertex (rotateAt b i),r.vertex.injective.comp (rotateAt_bijective b).injective⟩
  vertex_image := (rotated_image b r.vertex).trans r.vertex_image
  insideFace i := r.insideFace (rotateAt b i)
  outsideFace i := r.outsideFace (rotateAt b i)
  inside_subset i := r.inside_subset _
  inside_edge i := by simpa only [Function.Embedding.coeFn_mk,rotateAt_next] using r.inside_edge (rotateAt b i)
  outside_edge i := by simpa only [Function.Embedding.coeFn_mk,rotateAt_next] using r.outside_edge (rotateAt b i)
  support i := r.support (rotateAt b i)
  support_outer i := r.support_outer _
  outside_vertices i := by simpa only [Function.Embedding.coeFn_mk,rotateAt_next] using r.outside_vertices (rotateAt b i)
  rim_complete := by
    simp only [Function.Embedding.coeFn_mk,rotateAt_next]
    exact r.rim_complete.trans (rotated_image b (fun i => (r.vertex i,r.vertex (finRotate _ i)))).symm

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
    (b : Fin A.rim.size)

@[reducible]
def recut : Frame D.center D.rho D.boundary := {A with rim:=recutRim A.rim b}

private theorem owner_at (i : Fin A.rim.size) :
    (recut A b).supportOwner i=A.supportOwner (rotateAt b i) := by
  apply D.boundary.owner_injective
  calc
    D.boundary.owner ((recut A b).supportOwner i)=(recut A b).rim.support i := Classification.ActualCentral.Frame.supportOwner_eq _ _
    _ = A.rim.support (rotateAt b i) := rfl
    _ = D.boundary.owner (A.supportOwner (rotateAt b i)) := (Classification.ActualCentral.Frame.supportOwner_eq A _).symm

private theorem prev_at (i : Fin A.rim.size) :
    rotateAt b (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous (recut A b).rim i)=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (rotateAt b i) := by
  change rotateAt b ((finRotate A.rim.size).symm i)=(finRotate A.rim.size).symm (rotateAt b i)
  apply (finRotate A.rim.size).injective
  rw [←rotateAt_next b ((finRotate A.rim.size).symm i)]
  simp only [Equiv.apply_symm_apply]

theorem step_at (hb : D.B=16) (i : Fin A.rim.size) :
    Ring.Residual.B16Ring.Winding.step D (recut A b) hb i=Ring.Residual.B16Ring.Winding.step D A hb (rotateAt b i) := by
  unfold Ring.Residual.B16Ring.Winding.step Ring.Residual.B16Ring.Order.mark
  rw [owner_at A b (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous (recut A b).rim i),owner_at A b i,prev_at A b i]

def address (w : List Nat) (i : Shell) : Anchor := at16 (mark w i.val)
def width (w : List Nat) (i : Shell) := w[i.val]?.getD 0

private theorem prefix_mark (w : List Nat) (n : Nat) : B15.Macro.Residual.B15Macro.advanceBefore w n=mark w n := by
  induction n with
  | zero => simp [B15.Macro.Residual.B15Macro.advanceBefore,mark]
  | succ n ih =>
    change B15.Macro.Residual.B15Macro.advanceBefore w n+w[n]?.getD 0=(w.take (n+1)).sum
    rw [ih]
    change (w.take n).sum+w[n]?.getD 0=(w.take (n+1)).sum
    by_cases h : n<w.length
    · rw [List.getElem?_eq_getElem h,Option.getD_some,List.take_succ_eq_append_getElem h,List.sum_append]
      simp
    · have hn : w.length≤n := by omega
      rw [List.getElem?_eq_none hn,Option.getD_none,add_zero,
        List.take_of_length_le hn,List.take_of_length_le (Nat.le_succ_of_le hn)]

theorem actual_width (s9 : A.rim.size=9) (hb : D.B=16) (i : Shell) :
    Ring.Residual.B16Ring.Winding.step D (recut A b) hb (Fin.cast s9.symm i)=width (word D A hb b) i := by
  rw [step_at A b hb (Fin.cast s9.symm i)]
  have hi : i.val < A.rim.size := by omega
  simp only [width,Ring.Residual.B16Ring.word,B15.Macro.Residual.B15Macro.supportWord,List.getElem?_ofFn,hi,dite_eq_left,Option.getD_some]
  rfl

theorem recut_arcs (s9 : A.rim.size=9) (hb : D.B=16) :
    pinMap (recut A b) s9 hb=Uniform.Residual.B16Uniform.Census.arcOf D hb (Ring.Residual.B16Ring.firstOwner (D:=D) A b) := by
  have cut0 : rotateAt b (Fin.cast s9.symm (0:Shell))=b := by rfl
  unfold DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.pinMap DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.startOwner Ring.Residual.B16Ring.firstOwner
  rw [owner_at A b,prev_at A b,cut0]

theorem actual_position (s9 : A.rim.size=9) (hb : D.B=16) (i : Shell) :
    position (recut A b) s9 hb i=address (word D A hb b) i := by
  let k := Fin.cast s9.symm i
  have hi : i.val < A.rim.size := by omega
  have hw : i.val<(Ring.Residual.B16Ring.word D A hb b).length := by
    simpa only [Ring.Residual.B16Ring.word,B15.Macro.Residual.B15Macro.supportWord,List.length_ofFn] using hi
  have eq := congrArg (fun t : List Anchor => t[i.val]?.getD 0) (pins_eq D A hb b)
  simp only [Ring.Residual.B16Ring.positions,wordPins,List.getElem?_ofFn,hi,hw,dite_eq_left,Option.getD_some] at eq
  unfold DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.position
  rw [recut_arcs A b s9 hb,owner_at A b,prev_at A b]
  change (Uniform.Residual.B16Uniform.Census.arcOf D hb (Ring.Residual.B16Ring.firstOwner (D:=D) A b)).symm
    (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (rotateAt b k)))=_
  have sameIndex : rotateAt b k=sector A b i.val := rfl
  rw [sameIndex]
  simpa only [address,←prefix_mark,Uniform.Residual.B16Uniform.Census.cyclicPin,at16] using eq.symm

theorem actual_core (s9 : A.rim.size=9) (hb : D.B=16) :
    code (actualFaces (recut A b) s9)=centralCode D A hb b := by
  have eq : DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.label (recut A b) s9=Ring.Residual.B16Ring.label D A hb b ∘ centerLabel := by
    funext v
    have outer : ¬16+v.val<16 := by omega
    by_cases small : v.val<9
    · have hi : 16+v.val<16+A.rim.size := by omega
      simp only [DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.label,dite_eq_left small,Function.comp_apply,centerLabel,Ring.Residual.B16Ring.label,
        ite_eq_right outer,ite_eq_left hi,Nat.add_sub_cancel_left]
      rfl
    · have lo : ¬16+v.val<16+A.rim.size := by omega
      have eight : ¬(A.rim.size=8 ∧ (originalBlock A.root).card=10) := by omega
      simp only [DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.label,dite_eq_right small,Function.comp_apply,centerLabel,Ring.Residual.B16Ring.label,
        ite_eq_right outer,ite_eq_right lo,dite_eq_right eight]
  change code (Uniform.Residual.B16Uniform.Census.realFaces (A:=A) (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.label (recut A b) s9))=_
  rw [eq]
  rfl

theorem at_cut (s9 : A.rim.size=9) (hb : D.B=16) (cap : R≤workingUpper) (hm : D.m=26)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (e : Entry) (inc : e∈charts) :
    e.active (centralCode D A hb b) (address (word D A hb b)) (width (word D A hb b))≠true := by
  have h := original D (recut A b) s9 hb cap hm ten full e inc
  rw [actual_core A b s9 hb,show position (recut A b) s9 hb=address (word D A hb b) from
    funext (actual_position A b s9 hb),show (fun i => Ring.Residual.B16Ring.Winding.step D (recut A b) hb (Fin.cast s9.symm i))=
    width (word D A hb b) from funext (actual_width A b s9 hb)] at h
  exact h

end
end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
