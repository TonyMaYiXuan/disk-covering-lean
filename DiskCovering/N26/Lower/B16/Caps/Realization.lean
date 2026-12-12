module

public import DiskCovering.N26.Lower.B16.Caps.Fans
public import DiskCovering.N26.Lower.B16.K9.Prices.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Uniform.Residual.B16Uniform.Census
open DiskCovering.N26.Lower.Minimality Minimality.LocalStars Minimality.FullRim Ring.Residual.B16Ring B15.Macro.Residual.B15Macro DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators

def sectorFaces (i offset : Nat) (ds : List Nat) := (List.finRange ds.length).flatMap fun j =>
  let x := offset+advanceBefore ds j.val
  let w := ds[j.val]
  Classification.Uniform.triple (x%16) ((x+w)%16) (16+i) ::
    (if w=2 then [Classification.Uniform.triple (x%16) ((x+1)%16) ((x+2)%16)] else [])

def outerFaces (fs : List (List Nat)) := (List.finRange fs.length).flatMap fun i =>
  sectorFaces i.val (advanceBefore (fs.map List.sum) i.val) fs[i.val]

def network (fs : List (List Nat)) (mask : Nat) :=
  centralNet (wordPins (fs.map List.sum)) mask ++ outerFaces fs

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (cut : Fin A.rim.size)
  (cap : R≤workingUpper) (hm : D.m=26)

private theorem move (a : Fin 16) (n : Nat) :
    finCongr hb.symm ((finRotate 16)^[n] a)=D.boundary.next^[n] (finCongr hb.symm a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Ring.Residual.B16Ring.Cuts.next D hb,ih]

include cap hm in
theorem address (i j : Nat) (hi : i<A.rim.size) (hj : j≤A.advance (sector A cut i)) :
    let p := advanceBefore ((fan D hb A full cut).map List.sum) i
    let s := sector A cut i
    let ds := hops D hb A full s
    D.boundary.next^[p+advanceBefore ds j] (firstOwner (D:=D) A cut)=A.ownerAt full s ⟨j,Nat.lt_succ_of_le hj⟩ := by
  let s := sector A cut i
  have head := support_address D A (Ring.Residual.B16Ring.Winding.step D A hb) (transport D A hb) cut i hi.le
  have addr := congrArg (finCongr hb.symm) (advance_address D hb A full s j hj)
  rw [move D hb] at addr
  have cancel (q : Fin D.B) : finCongr hb.symm (finCongr hb q)=q := (finCongr hb).symm_apply_apply q
  have shifted : A.ownerAt full s ⟨j,Nat.lt_succ_of_le hj⟩=
      D.boundary.next^[advanceBefore (hops D hb A full s) j] (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim s)) := by
    simpa only [Ring.Residual.B16Ring.Order.mark,cancel] using addr
  dsimp only
  rw [shifted,fan_sums D hb cap hm A full,
    Nat.add_comm (advanceBefore (word D A hb cut) i),Function.iterate_add_apply]
  exact congrArg _ head.symm

theorem labelled_owner (n : Nat) :
    label D A hb cut (modCenter (n%16))=D.boundary.owner (D.boundary.next^[n] (firstOwner (D:=D) A cut)) := by
  rw [show n%16=(cyclicPin n).val from rfl,lab_outer,arc_iter]

private theorem true_subset {u v z : Nat} (h : TrueFace D (label D A hb cut (modCenter u))
    (label D A hb cut (modCenter v)) (label D A hb cut (modCenter z))) :
    ∃f : D.Face, ∀j∈Classification.Uniform.triple u v z,label D A hb cut j∈f.val := by
  obtain ⟨f,shape,_⟩ := h
  refine ⟨f,?_⟩
  intro j hj
  simp only [Classification.Uniform.triple,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl <;> rw [shape] <;> simp

include cap hm in
private theorem sector_real (small : A.rim.size≤10) (i : Nat) (hi : i<A.rim.size) {face : Finset Center}
    (hit : face∈sectorFaces i (advanceBefore ((fan D hb A full cut).map List.sum) i)
      (hops D hb A full (sector A cut i))) :
    ∃ f : D.Face, ∀j∈face,label D A hb cut j∈f.val := by
  let p := advanceBefore ((fan D hb A full cut).map List.sum) i
  let s := sector A cut i
  let ds := hops D hb A full s
  obtain ⟨j,_,which⟩ := List.mem_flatMap.mp hit
  let idx : Fin (A.advance s) := ⟨j.val,by simpa only [hops,List.length_ofFn] using j.isLt⟩
  let slot : Steps A := ⟨s,idx⟩
  let x := p+advanceBefore ds j.val
  have hop : ds[j.val]=amount D hb A full slot := by simp [ds,hops,slot,idx]
  let lbl := label D A hb cut
  have left : lbl (modCenter (x%16))=D.boundary.owner (start D A full slot) :=
    (labelled_owner D A hb cut x).trans (congrArg _ (address D A hb full cut cap hm i j.val hi idx.isLt.le))
  have right : lbl (modCenter ((x+ds[j.val])%16))=D.boundary.owner (finish D A full slot) := by
    dsimp only [lbl]
    rw [labelled_owner]
    apply congrArg _
    have addr := address D A hb full cut cap hm i (j.val+1) hi idx.isLt
    change D.boundary.next^[p+advanceBefore ds (j.val+1)] (firstOwner (D:=D) A cut)=
      finish D A full slot at addr
    have bound : j.val<ds.length := j.isLt
    have entry : ds[j.val]?.getD 0=ds[j.val] := by simp [bound]
    simpa only [x,advanceBefore,entry,←Nat.add_assoc] using addr
  rcases List.mem_cons.mp which with same|tip
  · subst face
    apply true_subset
    change TrueFace D (lbl (modCenter (x%16))) (lbl (modCenter ((x+ds[j.val])%16)))
      (lbl (modCenter (16+i)))
    rw [left,right,show lbl (modCenter (16+i))=A.rim.vertex s from lab_shell D A hb cut small i hi]
    exact trueFace D A full slot
  · split at tip <;> rename_i jump
    · obtain rfl := List.mem_singleton.mp tip
      have doubled : amount D hb A full slot=2 := hop.symm.trans jump
      have ear := K9.Residual.B16Nine.TwoEars.actualEar D hb (earStart D hb A full slot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,doubled⟩))
      obtain ⟨e⟩ := ear
      apply true_subset
      change TrueFace D (lbl (modCenter (x%16))) (lbl (modCenter ((x+1)%16))) (lbl (modCenter ((x+2)%16)))
      let a := start D A full slot
      have before : D.boundary.next^[x] (firstOwner (D:=D) A cut)=a :=
        address D A hb full cut cap hm i j.val hi idx.isLt.le
      rw [left,show lbl (modCenter ((x+1)%16))=_ from labelled_owner D A hb cut (x+1),
        show lbl (modCenter ((x+2)%16))=_ from labelled_owner D A hb cut (x+2)]
      simp only [show x+2=(x+1)+1 by omega,Function.iterate_succ_apply',before]
      have shape : e.front.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
          D.boundary.owner (D.boundary.next (D.boundary.next a))} := e.shape
      refine ⟨e.front,shape,?_⟩
      apply DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half a e.front
      · rw [shape]; exact Finset.mem_insert_self _ _
      · rw [shape]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact (List.not_mem_nil tip).elim

include cap hm in
/-- Every face emitted by a refined fan, including each pure ear, has an
original face witness with the unchanged pin and center labelling. -/
theorem realization (small : A.rim.size≤10) :
    ∃ T : RealizationOf D (network (fan D hb A full cut) (centralCode D A hb cut)),
      T.label=label D A hb cut := by
  obtain ⟨T,lab⟩ := labelled_central D A hb small cut
  refine ⟨⟨T.arc,T.forward,T.label,T.outer,?_⟩,lab⟩
  intro f hf
  rcases List.mem_append.mp hf with inner|out
  · exact T.faces f (by simpa only [fan_sums D hb cap hm A full,pins_eq] using inner)
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp out
    have idx : i.val<A.rim.size := by simpa only [fan,List.length_ofFn] using i.isLt
    obtain ⟨face,h⟩ := sector_real D A hb full cut cap hm small i.val idx
      (by
        simp only [fan,List.getElem_ofFn] at hi
        exact hi)
    exact ⟨face,by simpa only [lab] using h⟩

include cap hm in
/-- Original annular consumers may select any cap-indexed frozen packet
that has all its claimed physical faces in this very fan and filled core. -/
theorem priced (small : A.rim.size≤10) (entry : K9.Prices.Residual.B16NinePrices.Entry) (ok : entry.check=true)
    (m : Nat) (member : m∈entry.caps) (s : entry.central=centralCode D A hb cut)
    (wordEq : entry.word=word D A hb cut)
    (rows : ∀ f∈K9.Prices.Residual.B16NinePrices.capFaces entry.word m, f∈outerFaces (fan D hb A full cut)) : False := by
  obtain ⟨T,_⟩ := realization D A hb full cut cap hm small
  apply K9.Prices.Residual.B16NinePrices.excludes entry ok member T _ cap
  intro f h
  rcases List.mem_append.mp h with core|ring
  · exact List.mem_append_left _ (by simpa only [fan_sums D hb cap hm A full,←wordEq,←s] using core)
  · exact List.mem_append_right _ (rows f ring)

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
