module

public import DiskCovering.N21.Lower.Classification.B13WheelClassification
meta import DiskCovering.N21.Lower.Classification.B13WheelClassification
public import DiskCovering.N21.Lower.Classification.B13WheelSymmetry
meta import DiskCovering.N21.Lower.Classification.B13WheelSymmetry

@[expose] public section

/-! A physical three-step fan may be chosen anywhere on the seven-wheel.
The original entire cyclic word, every guard owner, and every ring label
are rotated together.  Exact finite prefix identities bind the selected
word to one of the actual 396 residual inputs. -/

namespace DiskCovering.N21.Lower.Classification.B13WheelRotation

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.B13WheelFaces DiskCovering.N21.Lower.Classification.B13WheelClassification

def values (s : Word) (i : Fin 7) : ℕ := (s i).val
def shiftedOffset (o : Fin 13) (r : Bool) (k : Fin 13) : Fin 13 :=
  DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex o r k

def check : Bool := decide (
  (∀ (o k p : Fin 13) (r : Bool),
    DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex (shiftedOffset o r k) r p=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex o r (k+p)) ∧
  (∀ s : Word, (∑ i, (s i).val)=13 → ∀ o : Fin 7,
    (∀ i, mark (values s) o+mark (values (rotate s o)) i=mark (values s) (o+i)) ∧
    ((s o).val=3 → ∀ t : Fin 3,
      mark (values s) o+⟨10+t.val,by omega⟩=
        mark (values s) (o-1)+⟨t.val,by omega⟩)) ∧
  (∀ i : Fin 7, mark (values regular) i=DiskCovering.N21.Lower.Classification.B13WheelSymmetry.guard i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_check : check=true := by native_decide

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)

theorem shifted_owner (k p : Fin 13) :
    DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB (shiftedOffset offset reversed k) reversed p=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (k+p) := by
  have h := (of_decide_eq_true actual_check).1 offset k p reversed
  simp only [DiskCovering.N21.Lower.Classification.CyclicBoundary.owner,h]

theorem stars_rotate (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i, ∃ f : D.Face,f.val={deep,ring i,ring (i+1)}) (o : Fin 7) :
    ∀ i, ∃ f : D.Face,f.val={deep,ring (o+i),ring (o+(i+1))} := by
  intro i
  simpa only [add_assoc] using hstar (o+i)

theorem supports_rotate (s : Word) (hs : (∑ i, (s i).val)=13)
    (ring : Fin 7 → Fin D.m)
    (hsupport : ∀ i, ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) i),ring i,ring (i+1)})
    (o : Fin 7) : ∀ i, ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB
        (shiftedOffset offset reversed (mark (values s) o)) reversed
        (mark (values (rotate s o)) i),ring (o+i),ring (o+(i+1))} := by
  intro i
  have hm := ((of_decide_eq_true actual_check).2.1 s hs o).1 i
  simpa only [shifted_owner,hm,add_assoc] using hsupport (o+i)

/-- Every real three-step fan, with its original three ordinary BBI
faces, is excluded by the complete 396-source family. -/
theorem bigfan_impossible (hR : R≤(upperRadius : ℝ))
    (s : Word) (hs : Admissible s)
    (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i, ∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i, ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) i),ring i,ring (i+1)})
    (o : Fin 7) (ho : (s o).val=3)
    (hfan : ∀ t : Fin 3, ∃ f : D.Face,f.val=
      {ring o,
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) (o-1)+⟨t.val,by omega⟩),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed
          (mark (values s) (o-1)+⟨t.val,by omega⟩+1)}) : False := by
  obtain ⟨j,hj⟩ := DiskCovering.N21.Lower.Classification.B13WheelClassification.bigfan_source s hs o ho
  have hword : Residual.B13WheelExclusion.bigSteps j=values (rotate s o) := by
    funext i
    exact hj i
  let ring' : Fin 7 → Fin D.m := fun i => ring (o+i)
  let offset' := shiftedOffset offset reversed (mark (values s) o)
  have hstar' : ∀ i, ∃ f : D.Face,f.val={deep,ring' i,ring' (i+1)} :=
    stars_rotate D ring deep hstar o
  have hsupport' : ∀ i, ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed
        (mark (Residual.B13WheelExclusion.bigSteps j) i),ring' i,ring' (i+1)} := by
    simpa only [hword] using supports_rotate D hB offset reversed s hs.1 ring hsupport o
  have hfan' (t : Fin 3) : ∃ f : D.Face,f.val=
      {ring' 0,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed ⟨10+t.val,by omega⟩,
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed (⟨10+t.val,by omega⟩+1)} := by
    have hp := ((of_decide_eq_true actual_check).2.1 s hs.1 o).2 ho t
    have hq : mark (values s) o+(⟨10+t.val,by omega⟩+1 : Fin 13)=
        mark (values s) (o-1)+⟨t.val,by omega⟩+1 := by
      rw [← add_assoc,hp]
    simpa only [ring',add_zero,offset',shifted_owner,hp,hq] using hfan t
  obtain ⟨L⟩ := DiskCovering.N21.Lower.Classification.B13WheelFaces.bigfan_of_physical_faces D hB offset' reversed j ring' deep
    hstar' hsupport' hfan'
  exact DiskCovering.N21.Lower.Classification.B13WheelCyclicTransport.bigfan_impossible j L hR

/-- In the no-three-step case the same physical relabeling yields the
regular seven-wheel's exact guards 0,2,4,...,12. -/
theorem regular_supports (s : Word) (hs : Admissible s)
    (ring : Fin 7 → Fin D.m)
    (hsupport : ∀ i, ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (mark (values s) i),ring i,ring (i+1)})
    (o : Fin 7) (hregular : rotate s o=regular) : ∀ i, ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB
        (shiftedOffset offset reversed (mark (values s) o)) reversed
        (DiskCovering.N21.Lower.Classification.B13WheelSymmetry.guard i),ring (o+i),ring (o+(i+1))} := by
  have h := supports_rotate D hB offset reversed s hs.1 ring hsupport o
  simpa only [hregular,(of_decide_eq_true actual_check).2.2] using h

end
end DiskCovering.N21.Lower.Classification.B13WheelRotation
