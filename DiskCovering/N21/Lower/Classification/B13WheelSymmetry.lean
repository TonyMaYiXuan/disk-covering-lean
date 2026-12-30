module

public import DiskCovering.N21.Lower.Classification.B13WheelFaces
meta import DiskCovering.N21.Lower.Classification.B13WheelFaces

@[expose] public section

/-! The six possible regular two-step ear positions reduce to the three
literal source positions by one simultaneous physical reflection.  The
reflection acts on the inner ring, all thirteen owners, and their endpoint
frame.  No local patch is reflected independently of the other rods. -/

namespace DiskCovering.N21.Lower.Classification.B13WheelSymmetry

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.B13WheelFaces

def guard (i : Fin 7) : Fin 13 := ⟨2*i.val,by omega⟩
def start (e : Fin 7) : Fin 13 := ⟨2*e.val-2,by omega⟩
def reflectedOffset (o : Fin 13) (r : Bool) : Fin 13 :=
  DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex o r 12
def reflectedCircle (i : Fin 7) : Fin 7 := -i
def reflectedSupport (i : Fin 7) : Fin 7 := -i-1

def check : Bool := decide (
  (∀ (o p : Fin 13) (r : Bool),
    DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex (reflectedOffset o r) (!r) p=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex o r (12-p)) ∧
  (∀ i : Fin 7,
    reflectedSupport i+1=reflectedCircle i ∧
    reflectedSupport i=reflectedCircle (i+1) ∧
    12-guard i=guard (reflectedSupport i)) ∧
  (∀ e : Fin 7, e≠0 →
    12-start (-e)=start e+2 ∧
    12-(start (-e)+1)=start e+1 ∧
    12-(start (-e)+2)=start e) ∧
  (∀ (j : Fin 3) (i : Fin 7),
    mark (Residual.B13WheelExclusion.earSteps j) i=guard i) ∧
  (∀ e : Fin 7,e≠0 → ∃ j : Fin 3,ear j=e ∨ ear j=-e))

theorem actual_check : check=true := by native_decide

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)

theorem reflected_owner (p : Fin 13) :
    DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB (reflectedOffset offset reversed) (!reversed) p=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (12-p) := by
  have h := (of_decide_eq_true actual_check).1 offset p reversed
  simp only [DiskCovering.N21.Lower.Classification.CyclicBoundary.owner,h]

private theorem swap_tail {α : Type*} [DecidableEq α] (a b c : α) :
    ({a,b,c} : Finset α)={a,c,b} := by
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

/-- Every actual regular ear, including positions 4,5,6, is transported
to its one literal source orbit before the full-domain continuous gate. -/
theorem outerear_impossible
    (hR : R≤(upperRadius : ℝ))
    (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i, ∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i, ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (guard i),ring i,ring (i+1)})
    (e : Fin 7) (he : e≠0)
    (hroot : ∃ f : D.Face,f.val=
      {ring e,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (start e),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (start e+2)})
    (hcap : ∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (start e),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (start e+1),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (start e+2)}) : False := by
  classical
  have H := of_decide_eq_true actual_check
  have hsourcestart (j : Fin 3) : earStart j=start (ear j) := rfl
  obtain ⟨j,hj|hj⟩ := H.2.2.2.2 e he
  · have hstart : earStart j=start e := by rw [hsourcestart,hj]
    obtain ⟨L⟩ := DiskCovering.N21.Lower.Classification.B13WheelFaces.outerear_of_physical_faces D hB offset reversed j ring deep
      hstar (fun i => by simpa only [H.2.2.2.1 j i] using hsupport i)
      (by simpa only [hj,hstart] using hroot)
      (by simpa only [hstart] using hcap)
    exact DiskCovering.N21.Lower.Classification.B13WheelCyclicTransport.outerear_impossible j L hR
  · let ring' : Fin 7 → Fin D.m := fun i => ring (reflectedCircle i)
    let offset' := reflectedOffset offset reversed
    let reversed' := !reversed
    have hstar' (i : Fin 7) : ∃ f : D.Face,f.val={deep,ring' i,ring' (i+1)} := by
      obtain ⟨f,hf⟩ := hstar (reflectedSupport i)
      refine ⟨f,?_⟩
      rw [hf,(H.2.1 i).1,(H.2.1 i).2.1]
      exact swap_tail _ _ _
    have hsupport' (i : Fin 7) : ∃ f : D.Face,f.val=
        {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed' (guard i),ring' i,ring' (i+1)} := by
      obtain ⟨f,hf⟩ := hsupport (reflectedSupport i)
      refine ⟨f,?_⟩
      rw [show DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed' (guard i)=
          DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed (12-guard i) from
            reflected_owner D hB offset reversed (guard i),
        (H.2.1 i).2.2,hf,(H.2.1 i).1,(H.2.1 i).2.1]
      exact swap_tail _ _ _
    have hroot' : ∃ f : D.Face,f.val=
        {ring' (-e),DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed' (start (-e)),
          DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed' (start (-e)+2)} := by
      obtain ⟨f,hf⟩ := hroot
      refine ⟨f,?_⟩
      rw [show ring' (-e)=ring e by simp [ring',reflectedCircle],
        reflected_owner D hB offset reversed,
        reflected_owner D hB offset reversed,
        (H.2.2.1 e he).1,(H.2.2.1 e he).2.2,hf]
      exact swap_tail _ _ _
    have hcap' : ∃ f : D.Face,f.val=
        {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed' (start (-e)),
          DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed' (start (-e)+1),
          DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset' reversed' (start (-e)+2)} := by
      obtain ⟨f,hf⟩ := hcap
      refine ⟨f,?_⟩
      rw [reflected_owner D hB offset reversed,
        reflected_owner D hB offset reversed,
        reflected_owner D hB offset reversed,
        (H.2.2.1 e he).1,(H.2.2.1 e he).2.1,(H.2.2.1 e he).2.2,hf]
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    have hstart : earStart j=start (-e) := by rw [hsourcestart,hj]
    obtain ⟨L⟩ := DiskCovering.N21.Lower.Classification.B13WheelFaces.outerear_of_physical_faces D hB offset' reversed' j ring' deep
      hstar' (fun i => by simpa only [H.2.2.2.1 j i] using hsupport' i)
      (by simpa only [hj,hstart] using hroot')
      (by simpa only [hstart] using hcap')
    exact DiskCovering.N21.Lower.Classification.B13WheelCyclicTransport.outerear_impossible j L hR

end
end DiskCovering.N21.Lower.Classification.B13WheelSymmetry
