module

public import DiskCovering.N20.Lower.Classification.ActualRelabel
public import DiskCovering.N20.Lower.Classification.ModelTransport
public import DiskCovering.N20.Lower.Classification.NormalForms.LabelledCoverage
public import DiskCovering.N20.Lower.Classification.NormalForms.OriginModel
public import DiskCovering.N20.Lower.Classification.ProofInterface

@[expose] public section

/-! Complete actual transport for the supplementary labelled-core entrance.
The cap/fan model uses the same real sites and every actual face.  Continuous
windows, irredundancy, the origin filter, the exhaustive labelled gate,
literal target binding and ordered angle normalization are all proved here.
-/

namespace DiskCovering.N20.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.LiteralTransport DiskCovering.N20.Lower.Classification.NormalForms DiskCovering.N20.Lower.Classification.CoreEnumeration Residual.Forest
open DiskCovering.N20.Lower.Classification.AngularGeometry NormalForms.WindowGeometry
noncomputable section

theorem target_of_realized_labelled_presentation (branch : Fin 5) (p : Parameter)
    (hp : LabelledPresentation branch p) {n F : ℕ}
    (hB : (CoreData.actual branch).boundary=n+1)
    (G : Network 20 (n+1) F) {r : ℝ} (x : OrderedRealization G r)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hfaces : model (n+1) (CoreData.actual branch).circle p ⊆ networkFaces G)
    (hirred : Irredundant (CoreData.actual branch).boundary
      (model (CoreData.actual branch).boundary (CoreData.actual branch).circle p))
    (hroot : (CoreData.actual branch).deep=true ∨
      ∃ j,j<p.fans.length ∧
        length (extendCenters x.realization.center ((n+1)+j))≤r) :
    ∃ (index : ℕ) (target : RawRecord),NormalForms.Matching.targets[index]?=some target ∧
      ∃ ht : target.ValidAt n,Nonempty (OrderedRealization (networkAt n target ht) r) := by
  have hbounds := branch_boundaries branch
  have hn : 11≤n ∧ n≤13 := by omega
  let physical := modelOfNetwork hn G x.realization hr howner x.anchors hfaces
  obtain ⟨M,hwindow,hreal,_⟩ := labelled_windows_of_network hp hB G x.realization
    hr hrU howner x.anchors x.ordered hfaces
  have hshape := NormalForms.Windows.run_shape _ _ hwindow
  have horigin : (CoreData.actual branch).deep=true ∨
      NormalForms.OriginLens.originAccept (CoreData.actual branch).boundary
        (NormalForms.Windows.fanNeighbors (CoreData.actual branch).boundary p.fans) M=true := by
    rcases hroot with hdeep | hroot
    · exact Or.inl hdeep
    · right
      have hroot' : ∃ j,j<p.fans.length ∧ length (physical.center ((n+1)+j))≤r := by
        simpa only [physical,modelOfNetwork_center] using hroot
      have h := originAccept_of_origin_vertex physical hn x.ordered hr hrU hroot' M
        (by simpa only [hB] using hreal) (by simpa only [hB] using hshape)
      simpa only [hB] using h
  have hmatched := surviving_labelled_presentation_binding branch p hp M hwindow hirred horigin
  have hdim : (CoreData.actual branch).boundary-1=n := by omega
  rw [hdim] at hmatched
  obtain ⟨hrow,hs,index,target,htarget,ht,⟨binding⟩⟩ := hmatched
  let source := modelRow_orderedRealization hB hrow hs G x howner hfaces
  exact ⟨index,target,htarget,ht,⟨binding.transportOrdered hn source⟩⟩

theorem censusOutput_of_labelled_presentation (D : Data radius)
    (branch : Fin 5) (p : Parameter) (hp : LabelledPresentation branch p) {n F : ℕ}
    (hB : (CoreData.actual branch).boundary=n+1)
    (G : Network 20 (n+1) F) (x : OrderedRealization G D.workingRadius)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hfaces : model (n+1) (CoreData.actual branch).circle p ⊆ networkFaces G)
    (hirred : Irredundant (CoreData.actual branch).boundary
      (model (CoreData.actual branch).boundary (CoreData.actual branch).circle p))
    (hroot : (CoreData.actual branch).deep=true ∨
      ∃ j,j<p.fans.length ∧
        length (extendCenters x.realization.center ((n+1)+j))≤D.workingRadius) :
    Nonempty (DiskCovering.N20.Lower.Classification.ProofInterface.CensusOutput D) := by
  have hR : radius≤radiusUpper := by
    simpa [radiusUpper,radiusUpperQ] using DiskCovering.N20.Root.radius_lt_searchBound.le
  obtain ⟨index,target,hactual,ht,⟨actual⟩⟩ :=
    target_of_realized_labelled_presentation branch p hp hB G x
      D.workingRadius_pos.le (D.below_ceiling.trans_le hR).le howner hfaces hirred hroot
  exact ⟨⟨n,index,target,hactual,ht,actual⟩⟩

theorem target_of_labelled_actual_model {R : ℝ} (D : Data R) (hRU : R≤radiusUpper)
    (h20 : D.prepared.m=20) {n : ℕ} (hB : D.cycle.count=n+1)
    (branch : Fin 5) (p : Parameter) (hp : LabelledPresentation branch p)
    (hbranch : (CoreData.actual branch).boundary=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i))
    (hmodel : model (CoreData.actual branch).boundary (CoreData.actual branch).circle p=
      NormalForms.ActualModel.faces D labels) :
    ∃ (index : ℕ) (target : RawRecord),NormalForms.Matching.targets[index]?=some target ∧
      ∃ ht : target.ValidAt n,
        Nonempty (OrderedRealization (networkAt n target ht) D.workingRadius) := by
  let G := LiteralTransport.Actual.relabeledNetwork D hB labels
  let x := LiteralTransport.Actual.relabeledOrderedRealization D hRU h20 hB labels β reflected howner hcycle
  have hfaces : model (n+1) (CoreData.actual branch).circle p ⊆ networkFaces G := by
    have hfull : model (n+1) (CoreData.actual branch).circle p=networkFaces G := by
      calc
        _ = model (CoreData.actual branch).boundary (CoreData.actual branch).circle p :=
          congrArg (fun b => model b (CoreData.actual branch).circle p) hbranch.symm
        _ = NormalForms.ActualModel.faces D labels := hmodel
        _ = networkFaces G := (LiteralTransport.Actual.relabeledNetwork_faces D hB labels).symm
    intro f hf
    rwa [←hfull]
  have hirred : Irredundant (CoreData.actual branch).boundary
      (model (CoreData.actual branch).boundary (CoreData.actual branch).circle p) := by
    apply NormalForms.ActualModel.irredundant_of_faces_eq D labels hRU _ _ _ hmodel
    intro v
    rw [hbranch]
    exact LiteralTransport.Actual.relabeled_boundary_iff D hB labels β howner v
  have hroot : (CoreData.actual branch).deep=true ∨
      ∃ j,j<p.fans.length ∧
        length (extendCenters x.realization.center ((n+1)+j))≤D.workingRadius := by
    cases hdeep : (CoreData.actual branch).deep with
    | true => exact Or.inl rfl
    | false =>
      right
      have ht : (n+1)+p.fans.length=20 := by
        rw [hp.count,←hbranch]
        exact LiteralTransport.Actual.nondeep_total branch hdeep
      exact LiteralTransport.Actual.relabeled_origin_vertex D hRU h20 hB ht labels β reflected howner hcycle
  exact target_of_realized_labelled_presentation branch p hp hbranch G x
    D.workingRadius_pos.le (D.below_ceiling.trans_le hRU).le
    (LiteralTransport.Actual.relabeledNetwork_owner D hB labels) hfaces hirred hroot

theorem censusOutput_of_labelled_actual_model (D : Data radius)
    (h20 : D.prepared.m=20) {n : ℕ} (hB : D.cycle.count=n+1)
    (branch : Fin 5) (p : Parameter) (hp : LabelledPresentation branch p)
    (hbranch : (CoreData.actual branch).boundary=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (β : Fin (n+1) ≃ Fin (n+1)) (reflected : Bool)
    (howner : ∀ i,(labels (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB i))).val=(β i).val)
    (hcycle : ∀ i,if reflected then
      β (finRotate (n+1) i)=(finRotate (n+1)).symm (β i)
      else β (finRotate (n+1) i)=finRotate (n+1) (β i))
    (hmodel : model (CoreData.actual branch).boundary (CoreData.actual branch).circle p=
      NormalForms.ActualModel.faces D labels) : Nonempty (DiskCovering.N20.Lower.Classification.ProofInterface.CensusOutput D) := by
  have hRU : radius≤radiusUpper := by
    simpa [radiusUpper,radiusUpperQ] using DiskCovering.N20.Root.radius_lt_searchBound.le
  obtain ⟨index,target,hactual,ht,⟨x⟩⟩ := target_of_labelled_actual_model D hRU h20 hB branch p hp
    hbranch labels β reflected howner hcycle hmodel
  exact ⟨⟨n,index,target,hactual,ht,x⟩⟩

end
end DiskCovering.N20.Lower.Classification
