module

public import DiskCovering.N21.Lower.Classification.B13WheelRotation
meta import DiskCovering.N21.Lower.Classification.B13WheelRotation

@[expose] public section

/-!
The final finite dispatch for one physically labelled complete seven-wheel.
Ordinary fan faces and the two actual faces of a two-step cap are the only
local inputs.  Every relabelling is applied to the entire wheel and to its
one boundary frame before invoking a checked residual network or the sharp
same-root 68-rod theorem.

This module is a transport theorem.  The preceding annulus construction
must prove the actual local fan alternative; it is not an assumption of
the final N21 theorem.
-/

namespace DiskCovering.N21.Lower.Classification.B13WheelDispatch

open DiskCovering.N21.Lower.Classification.B13WheelClassification DiskCovering.N21.Lower.Classification.B13WheelRotation DiskCovering.N21.Lower.Classification.B13WheelFaces
open scoped BigOperators

private def RotationSpec : Prop := ∀ (s : Word) (o : Fin 7),
  Admissible s → rotate s o = regular →
  (∀ i : Fin 7,
    mark (values s) o+DiskCovering.N21.Lower.Classification.SharpTransport.fanStart i=mark (values s) (o+i-1) ∧
      DiskCovering.N21.Lower.Classification.SharpTransport.fanSteps i=(s (o+i)).val) ∧
  (∀ e : Fin 7,(s e).val=2→
    e-o≠0 ∧ mark (values s) o+DiskCovering.N21.Lower.Classification.B13WheelSymmetry.start (e-o)=
      mark (values s) (e-1))

private instance : Decidable RotationSpec := by
  unfold RotationSpec
  infer_instance

private def checkProp (p : Prop) [Decidable p] : Bool := decide p

private theorem checkProp_sound (p : Prop) [Decidable p] (h : checkProp p = true) : p :=
  @of_decide_eq_true p _ h

@[no_expose] def rotationCheck : Bool := checkProp RotationSpec

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_rotationCheck : rotationCheck=true := by native_decide

private theorem rotationSpec_checked : RotationSpec :=
  checkProp_sound RotationSpec actual_rotationCheck

noncomputable section

variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)

def OrdinaryFan (s : Word) (ring : Fin 7→Fin D.m) (i : Fin 7) : Prop :=
  ∀ t : Fin 3,t.val<(s i).val→∃ f : D.Face,f.val=
    {ring i,
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (i-1)+⟨t.val,by omega⟩),
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed
        (mark (values s) (i-1)+⟨t.val,by omega⟩+1)}

def EarFan (s : Word) (ring : Fin 7→Fin D.m) (i : Fin 7) : Prop :=
  (∃ f : D.Face,f.val=
    {ring i,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (i-1)),
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (i-1)+2)}) ∧
  (∃ f : D.Face,f.val=
    {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (i-1)),
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (i-1)+1),
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (i-1)+2)})

theorem regular_ordinary_radius_le (hR : R≤(upperRadius : ℝ))
    (s : Word) (hs : Admissible s) (o : Fin 7) (hregular : rotate s o=regular)
    (ring : Fin 7→Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i,∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i,∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) i),ring i,ring (i+1)})
    (hfan : ∀ i,OrdinaryFan D hB offset reversed s ring i) : radius≤D.rho := by
  let ring' : Fin 7→Fin D.m := fun i=>ring (o+i)
  let offset' := shiftedOffset offset reversed (mark (values s) o)
  have H := rotationSpec_checked s o hs hregular
  have hfan' (i : Fin 7) (t : Fin 2) (ht : t.val<DiskCovering.N21.Lower.Classification.SharpTransport.fanSteps i) :
      ∃ f : D.Face,f.val=
        {ring' i,
          DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed
            (DiskCovering.N21.Lower.Classification.SharpTransport.fanStart i+⟨t.val,by omega⟩),
          DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed
            (DiskCovering.N21.Lower.Classification.SharpTransport.fanStart i+⟨t.val,by omega⟩+1)} := by
    have ht' : t.val<(s (o+i)).val := by simpa only [(H.1 i).2] using ht
    obtain ⟨f,hf⟩ := hfan (o+i) ⟨t.val,by omega⟩ ht'
    refine ⟨f,?_⟩
    simpa only [offset',ring',shifted_owner,←add_assoc,(H.1 i).1] using hf
  obtain ⟨L⟩ := DiskCovering.N21.Lower.Classification.SharpTransport.of_physical_faces D hB offset' reversed ring' deep
    (stars_rotate D ring deep hstar o)
    (regular_supports D hB offset reversed s hs ring hsupport o hregular) hfan'
  exact L.radius_le hR

theorem regular_ear_impossible (hR : R≤(upperRadius : ℝ))
    (s : Word) (hs : Admissible s) (o : Fin 7) (hregular : rotate s o=regular)
    (ring : Fin 7→Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i,∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i,∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) i),ring i,ring (i+1)})
    (e : Fin 7) (hstep : (s e).val=2)
    (hear : EarFan D hB offset reversed s ring e) : False := by
  let ring' : Fin 7→Fin D.m := fun i=>ring (o+i)
  let offset' := shiftedOffset offset reversed (mark (values s) o)
  have H := (rotationSpec_checked s o hs hregular).2 e hstep
  have hring : ring' (e-o)=ring e := by
    change ring (o+(e-o))=ring e
    congr 1
    abel
  have howner (t : Fin 13) :
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed
        (DiskCovering.N21.Lower.Classification.B13WheelSymmetry.start (e-o)+t)=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed
        (mark (values s) (e-1)+t) := by
    dsimp only [offset']
    rw [shifted_owner,←add_assoc,H.2]
  have howner0 :
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed (DiskCovering.N21.Lower.Classification.B13WheelSymmetry.start (e-o))=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (e-1)) := by
    simpa only [add_zero] using howner 0
  apply DiskCovering.N21.Lower.Classification.B13WheelSymmetry.outerear_impossible D hB offset' reversed hR ring' deep
    (stars_rotate D ring deep hstar o)
    (regular_supports D hB offset reversed s hs ring hsupport o hregular) (e-o) H.1
  · simpa only [hring,howner0,howner] using hear.1
  · simpa only [howner0,howner] using hear.2

/-- Exhaustive dispatch of the actual local ordinary/ear alternatives.
The 396-entry and three-entry families eliminate their branches; the
remaining physical no-cap wheel gives the same exact-root radius bound.
No continuous or certificate-validity premise is supplied here. -/
theorem lower_bound (hR : R≤(upperRadius : ℝ))
    (s : Word) (hs : Admissible s)
    (ring : Fin 7→Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i,∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i,∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) i),ring i,ring (i+1)})
    (hfan : ∀ i,OrdinaryFan D hB offset reversed s ring i ∨
      ((s i).val=2 ∧ EarFan D hB offset reversed s ring i)) : radius≤D.rho := by
  classical
  rcases steps_three_or_regular s hs with ⟨o,ho⟩ | ⟨o,hregular⟩
  · have hf : OrdinaryFan D hB offset reversed s ring o := by
      rcases hfan o with hh | ⟨hh,_⟩
      · exact hh
      · omega
    exact (DiskCovering.N21.Lower.Classification.B13WheelRotation.bigfan_impossible D hB offset reversed hR s hs ring deep
      hstar hsupport o ho (fun t=>hf t (by simpa only [ho] using t.isLt))).elim
  · by_cases he : ∃ e,(s e).val=2 ∧ EarFan D hB offset reversed s ring e
    · obtain ⟨e,hstep,hear⟩ := he
      exact (regular_ear_impossible D hB offset reversed hR s hs o hregular
        ring deep hstar hsupport e hstep hear).elim
    · apply regular_ordinary_radius_le D hB offset reversed hR s hs o hregular
        ring deep hstar hsupport
      intro i
      rcases hfan i with hh | hh
      · exact hh
      · exact False.elim (he ⟨i,hh⟩)

end
end DiskCovering.N21.Lower.Classification.B13WheelDispatch
