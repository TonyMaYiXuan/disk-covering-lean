module

public import DiskCovering.N21.Lower.Classification.B13WheelCyclicTransport
meta import DiskCovering.N21.Lower.Classification.B13WheelCyclicTransport
public import DiskCovering.N21.Lower.Classification.SharpTransport
meta import DiskCovering.N21.Lower.Classification.SharpTransport

@[expose] public section

/-! Literal actual-face bridges for the three surviving wheel forms.
The source arrays use inner labels 0..6 and deep label 7; the sharp root
uses its independent 21-label table.  These changes of labels are checked
as finite identities, then transported to the same physical sites. -/

namespace DiskCovering.N21.Classification.B13WheelFaces

open scoped BigOperators
open Residual B13WheelData B13WheelTransport

def innerLabel (i : Fin 8) : Fin 21 := ⟨i.val,by omega⟩
def outerLabel (i : Fin 13) : Fin 21 := ⟨8+i.val,by omega⟩
def circleLabel (i : Fin 7) : Fin 8 := ⟨i.val,by omega⟩
def mark (s : Fin 7 → ℕ) (i : Fin 7) : Fin 13 :=
  ⟨PhysicalGraphs.mark s i.val, Nat.mod_lt _ (by decide)⟩

def starLabels (i : Fin 7) : Finset (Fin 21) :=
  {innerLabel 7,innerLabel (circleLabel i),innerLabel (circleLabel (i+1))}
def supportLabels (s : Fin 7 → ℕ) (i : Fin 7) : Finset (Fin 21) :=
  {outerLabel (mark s i),innerLabel (circleLabel i),innerLabel (circleLabel (i+1))}
def bigfanLabels (t : Fin 3) : Finset (Fin 21) :=
  {innerLabel 0,outerLabel ⟨10+t.val,by omega⟩,
    outerLabel (⟨10+t.val,by omega⟩+1)}

theorem ear_range (j : Fin 3) : OuterEar.positions.getD j.val 0<7 := by
  have h : ∀ j : Fin 3, OuterEar.positions.getD j.val 0<7 := by native_decide
  exact h j

def ear (j : Fin 3) : Fin 7 := ⟨OuterEar.positions.getD j.val 0,ear_range j⟩
def earStart (j : Fin 3) : Fin 13 :=
  ⟨2*(ear j).val-2,by have h := (ear j).isLt; omega⟩
def rootLabels (j : Fin 3) : Finset (Fin 21) :=
  {innerLabel (circleLabel (ear j)),outerLabel (earStart j),outerLabel (earStart j+2)}
def capLabels (j : Fin 3) : Finset (Fin 21) :=
  {outerLabel (earStart j),outerLabel (earStart j+1),outerLabel (earStart j+2)}

def faceLabels {f v e : ℕ} (d : OwnerFaceNetwork.Data 13 8 f v e) (q : Fin f) :
    Finset (Fin 21) := Finset.univ.image (d.faceSite q)

private def BigfanFaceSpec (j : Fin 396) (q : Fin 17) : Prop :=
  (∃ i, faceLabels (bigfanLayout j) q=starLabels i) ∨
  (∃ i, faceLabels (bigfanLayout j) q=supportLabels (B13WheelActual.bigSteps j) i) ∨
  (∃ t, faceLabels (bigfanLayout j) q=bigfanLabels t)

private instance (j : Fin 396) (q : Fin 17) : Decidable (BigfanFaceSpec j q) := by
  unfold BigfanFaceSpec
  infer_instance

private def OuterearFaceSpec (j : Fin 3) (q : Fin 16) : Prop :=
  (∃ i, faceLabels (outerearLayout j) q=starLabels i) ∨
  (∃ i, faceLabels (outerearLayout j) q=supportLabels (B13WheelActual.earSteps j) i) ∨
  faceLabels (outerearLayout j) q=rootLabels j ∨
  faceLabels (outerearLayout j) q=capLabels j

private instance (j : Fin 3) (q : Fin 16) : Decidable (OuterearFaceSpec j q) := by
  unfold OuterearFaceSpec
  infer_instance

private def allFacesCheck {n f : ℕ} (p : Fin n → Fin f → Prop)
    [Decidable (∀ j q, p j q)] : Bool :=
  decide (∀ j q, p j q)

private theorem allFacesCheck_sound {n f : ℕ} (p : Fin n → Fin f → Prop)
    [Decidable (∀ j q, p j q)] (h : allFacesCheck p = true)
    (j : Fin n) (q : Fin f) : p j q :=
  (@of_decide_eq_true (∀ j q, p j q) _ h) j q

@[no_expose] def bigfanFaceCheck : Bool := allFacesCheck BigfanFaceSpec

@[no_expose] def outerearFaceCheck : Bool := allFacesCheck OuterearFaceSpec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_bigfanFaceCheck : bigfanFaceCheck=true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_outerearFaceCheck : outerearFaceCheck=true := by native_decide

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)

def inner (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 8) : Fin D.m :=
  if hi : i.val<7 then ring ⟨i.val,hi⟩ else deep

theorem inner_circle (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 7) :
    inner D ring deep (circleLabel i)=ring i := by simp [inner,circleLabel,i.isLt]

theorem inner_deep (ring : Fin 7 → Fin D.m) (deep : Fin D.m) :
    inner D ring deep 7=deep := by simp [inner]

def site (ring : Fin 7 → Fin D.m) (deep : Fin D.m) : Fin 21 → Fin D.m :=
  CyclicOwnerFaceNetwork.site D hB offset reversed (inner D ring deep)

theorem site_inner (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 8) :
    site D hB offset reversed ring deep (innerLabel i)=inner D ring deep i := by
  simp [site,CyclicOwnerFaceNetwork.site,innerLabel,i.isLt]

theorem site_outer (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 13) :
    site D hB offset reversed ring deep (outerLabel i)=
      CyclicBoundary.owner D hB offset reversed i := by
  simp [site,CyclicOwnerFaceNetwork.site,outerLabel]

theorem star_image (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 7) :
    (starLabels i).image (site D hB offset reversed ring deep)=
      {deep,ring i,ring (i+1)} := by
  simp only [starLabels,Finset.image_insert,Finset.image_singleton,
    site_inner,inner_circle,inner_deep]

theorem support_image (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (s : Fin 7 → ℕ) (i : Fin 7) :
    (supportLabels s i).image (site D hB offset reversed ring deep)=
      {CyclicBoundary.owner D hB offset reversed (mark s i),ring i,ring (i+1)} := by
  simp only [supportLabels,Finset.image_insert,Finset.image_singleton,
    site_inner,site_outer,inner_circle]

theorem bigfan_image (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (t : Fin 3) :
    (bigfanLabels t).image (site D hB offset reversed ring deep)=
      {ring 0,CyclicBoundary.owner D hB offset reversed ⟨10+t.val,by omega⟩,
        CyclicBoundary.owner D hB offset reversed (⟨10+t.val,by omega⟩+1)} := by
  simp only [bigfanLabels,Finset.image_insert,Finset.image_singleton,
    site_inner,site_outer]
  simp [inner]

theorem root_image (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (j : Fin 3) :
    (rootLabels j).image (site D hB offset reversed ring deep)=
      {ring (ear j),CyclicBoundary.owner D hB offset reversed (earStart j),
        CyclicBoundary.owner D hB offset reversed (earStart j+2)} := by
  simp only [rootLabels,Finset.image_insert,Finset.image_singleton,
    site_inner,site_outer,inner_circle]

theorem cap_image (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (j : Fin 3) :
    (capLabels j).image (site D hB offset reversed ring deep)=
      {CyclicBoundary.owner D hB offset reversed (earStart j),
        CyclicBoundary.owner D hB offset reversed (earStart j+1),
        CyclicBoundary.owner D hB offset reversed (earStart j+2)} := by
  simp only [capLabels,Finset.image_insert,Finset.image_singleton,site_outer]

theorem incidences_of_actual_faces {f v e : ℕ}
    (d : OwnerFaceNetwork.Data 13 8 f v e)
    (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (hf : ∀ q, ∃ g : D.Face,
      g.val=(faceLabels d q).image (site D hB offset reversed ring deep)) :
    Nonempty (CyclicOwnerFaceNetwork.Incidences D hB d offset reversed) := by
  classical
  let faces (q : Fin f) := Classical.choose (hf q)
  refine ⟨⟨inner D ring deep,faces,?_⟩⟩
  intro q h
  rw [Classical.choose_spec (hf q)]
  refine Finset.mem_image.mpr ⟨d.faceSite q h,?_,rfl⟩
  exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩

theorem bigfan_of_physical_faces (j : Fin 396)
    (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i, ∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i, ∃ f : D.Face,f.val=
      {CyclicBoundary.owner D hB offset reversed
        (mark (B13WheelActual.bigSteps j) i),ring i,ring (i+1)})
    (hfan : ∀ t : Fin 3, ∃ f : D.Face,f.val=
      {ring 0,CyclicBoundary.owner D hB offset reversed ⟨10+t.val,by omega⟩,
        CyclicBoundary.owner D hB offset reversed (⟨10+t.val,by omega⟩+1)}) :
    Nonempty (CyclicOwnerFaceNetwork.Incidences D hB (bigfanLayout j) offset reversed) := by
  apply incidences_of_actual_faces D hB offset reversed (bigfanLayout j) ring deep
  intro q
  rcases allFacesCheck_sound BigfanFaceSpec actual_bigfanFaceCheck j q with
    ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨t,ht⟩
  · simpa only [hi,star_image] using hstar i
  · simpa only [hi,support_image] using hsupport i
  · simpa only [ht,bigfan_image] using hfan t

theorem outerear_of_physical_faces (j : Fin 3)
    (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i, ∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i, ∃ f : D.Face,f.val=
      {CyclicBoundary.owner D hB offset reversed
        (mark (B13WheelActual.earSteps j) i),ring i,ring (i+1)})
    (hroot : ∃ f : D.Face,f.val=
      {ring (ear j),CyclicBoundary.owner D hB offset reversed (earStart j),
        CyclicBoundary.owner D hB offset reversed (earStart j+2)})
    (hcap : ∃ f : D.Face,f.val=
      {CyclicBoundary.owner D hB offset reversed (earStart j),
        CyclicBoundary.owner D hB offset reversed (earStart j+1),
        CyclicBoundary.owner D hB offset reversed (earStart j+2)}) :
    Nonempty (CyclicOwnerFaceNetwork.Incidences D hB (outerearLayout j) offset reversed) := by
  apply incidences_of_actual_faces D hB offset reversed (outerearLayout j) ring deep
  intro q
  rcases allFacesCheck_sound OuterearFaceSpec actual_outerearFaceCheck j q with
    ⟨i,hi⟩ | ⟨i,hi⟩ | hr | hc
  · simpa only [hi,star_image] using hstar i
  · simpa only [hi,support_image] using hsupport i
  · simpa only [hr,root_image] using hroot
  · simpa only [hc,cap_image] using hcap

end
end DiskCovering.N21.Classification.B13WheelFaces

namespace DiskCovering.N21.Classification.SharpTransport

open Candidate

/-- Inverse of the actual candidate's thirteen outer and eight inner
labels.  The deep site is the last inner role. -/
def role : Fin 21 → Fin 8 ⊕ Fin 13 :=
  ![.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,
    .inr 9,.inr 10,.inr 11,.inr 12,.inl 3,.inl 5,.inl 6,
    .inl 0,.inl 1,.inl 2,.inl 7,.inl 4,.inr 8,.inr 7]

def roleCheck : Bool := decide (
  (∀ i : Fin 13,role (Data.outerOrder i)=.inr i) ∧
  (∀ i : Fin 7,role (Data.circleOrder i)=.inl (B13WheelFaces.circleLabel i)) ∧
  role Data.deepCenter=.inl 7)

theorem actual_roleCheck : roleCheck=true := by native_decide

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=13)
    (offset : Fin 13) (reversed : Bool)

def physicalSite (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 21) : Fin D.m :=
  Sum.elim (B13WheelFaces.inner D ring deep)
    (CyclicBoundary.owner D hB offset reversed) (role i)

theorem physicalSite_outer (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 13) :
    physicalSite D hB offset reversed ring deep (Data.outerOrder i)=
      CyclicBoundary.owner D hB offset reversed i := by
  have h := of_decide_eq_true actual_roleCheck
  simp only [physicalSite,h.1 i,Sum.elim_inr]

theorem physicalSite_circle (ring : Fin 7 → Fin D.m) (deep : Fin D.m) (i : Fin 7) :
    physicalSite D hB offset reversed ring deep (Data.circleOrder i)=ring i := by
  have h := of_decide_eq_true actual_roleCheck
  simp only [physicalSite,h.2.1 i,Sum.elim_inl,B13WheelFaces.inner_circle]

theorem physicalSite_deep (ring : Fin 7 → Fin D.m) (deep : Fin D.m) :
    physicalSite D hB offset reversed ring deep Data.deepCenter=deep := by
  have h := of_decide_eq_true actual_roleCheck
  simp only [physicalSite,h.2.2,Sum.elim_inl,B13WheelFaces.inner_deep]

/-- The complete physical no-cap wheel constructs the actual 27-face
model used by the 68-bar same-root theorem, with the checked inverse labels. -/
theorem of_physical_faces (ring : Fin 7 → Fin D.m) (deep : Fin D.m)
    (hstar : ∀ i, ∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i : Fin 7, ∃ f : D.Face,f.val=
      {CyclicBoundary.owner D hB offset reversed ⟨2*i.val,by omega⟩,
        ring i,ring (i+1)})
    (hfan : ∀ (i : Fin 7) (t : Fin 2), t.val<fanSteps i → ∃ f : D.Face,f.val=
      {ring i,CyclicBoundary.owner D hB offset reversed (fanStart i+⟨t.val,by omega⟩),
        CyclicBoundary.owner D hB offset reversed (fanStart i+⟨t.val,by omega⟩+1)}) :
    Nonempty (Incidences D hB offset reversed) := by
  apply incidences_of_actual_faces D hB offset reversed
    (physicalSite D hB offset reversed ring deep)
    (physicalSite_outer D hB offset reversed ring deep)
  · intro i
    simpa only [starLabels,Finset.image_insert,Finset.image_singleton,
      physicalSite_deep,physicalSite_circle] using hstar i
  · intro i
    simpa only [supportLabels,Finset.image_insert,Finset.image_singleton,
      physicalSite_outer,physicalSite_circle] using hsupport i
  · intro i t ht
    simpa only [fanLabels,Finset.image_insert,Finset.image_singleton,
      physicalSite_outer,physicalSite_circle] using hfan i t ht

end
end DiskCovering.N21.Classification.SharpTransport
