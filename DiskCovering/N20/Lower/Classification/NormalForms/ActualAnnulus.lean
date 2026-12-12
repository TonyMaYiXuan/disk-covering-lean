module

public import DiskCovering.N20.Lower.Classification.NormalForms.FanFaceBinding
public import DiskCovering.N20.Lower.Classification.NormalForms.FanFootprint
public import DiskCovering.N20.Lower.Classification.NormalForms.ModelDegree
public import DiskCovering.N20.Lower.Classification.NormalForms.ModelNecessity
public import DiskCovering.N20.Lower.Classification.ActualLabelledPresentation
public import DiskCovering.N20.Lower.Classification.ActualRelabel

@[expose] public section

/-! Complete actual annulus presentation. The model is formed from all
original mixed faces and all complete outer caps. Its remaining finite
entry conditions follow from the same physical ordered realization,
actual irredundancy, and the actual guard count. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ActualAnnulus
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.CoreEnumeration DiskCovering.N20.Lower.Classification.LiteralTransport
open DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R}

theorem deep_minimum (branch : Fin 5) (hdeep : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep=true) :
    (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle ≤ (DiskCovering.N20.Lower.Classification.CoreData.actual branch).minimumGuards := by
  fin_cases branch <;>
    norm_num [DiskCovering.N20.Lower.Classification.CoreData.actual,DiskCovering.N20.Lower.Classification.CoreData.branch0,DiskCovering.N20.Lower.Classification.CoreData.branch1,DiskCovering.N20.Lower.Classification.CoreData.branch2,
      DiskCovering.N20.Lower.Classification.CoreData.branch3,DiskCovering.N20.Lower.Classification.CoreData.branch4] at hdeep <;>
    norm_num [DiskCovering.N20.Lower.Classification.CoreData.actual,DiskCovering.N20.Lower.Classification.CoreData.branch0,DiskCovering.N20.Lower.Classification.CoreData.branch1,DiskCovering.N20.Lower.Classification.CoreData.branch2,
      DiskCovering.N20.Lower.Classification.CoreData.branch3,DiskCovering.N20.Lower.Classification.CoreData.branch4]

/-- The complete physical model discharges fan footprint and degree
filters. Its site bijection and original owner cycle fix the realization
used by both arguments. This helper is instantiated below by the actual
fan construction; no model equality remains in the existence theorem. -/
theorem labelled_of_full_model {n : ℕ} (hRU : R ≤ radiusUpper)
    (hB : D.cycle.count=n+1) (branch : Fin 5) (p : Parameter)
    (hbranch : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary=n+1)
    (labels : Fin D.prepared.m ≃ Fin 20) (owners : Fin (n+1) ≃ Fin (n+1))
    (howner : ∀ i,(labels (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB i))).val=(owners i).val)
    (hcycle : ∀ i,owners (finRotate (n+1) i)=finRotate (n+1) (owners i))
    (hcore : p.core ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep)
    (hcount : p.fans.length=(DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle)
    (hfull : rowWeight p.fans=(DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary)
    (hcaps : ∀ fan ∈ p.fans,FanPresented ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-12) fan)
    (hguards : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).minimumGuards ≤ guards p.fans)
    (hfaces : DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.faces D labels=model (n+1) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p) :
    LabelledPresentation branch p := by
  have h20 : D.prepared.m=20 := by
    have h := Fintype.card_congr labels
    simpa only [Fintype.card_fin] using h
  have hn : 11 ≤ n ∧ n ≤ 13 := by
    have hl := D.owners_lower
    have hu := D.owners_upper
    omega
  let G := LiteralTransport.Actual.relabeledNetwork D hB labels
  let x : OrderedRealization G D.workingRadius :=
    LiteralTransport.Actual.relabeledOrderedRealization D hRU h20 hB labels owners false howner
      (by intro i; exact hcycle i)
  have hmodel : model (n+1) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ⊆ networkFaces G := by
    intro f hf
    change f ∈ networkFaces (LiteralTransport.Actual.relabeledNetwork D hB labels)
    rw [LiteralTransport.Actual.relabeledNetwork_faces,hfaces]
    exact hf
  let y : Realized n (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p x.angles D.workingRadius :=
    modelOfNetwork hn G x.realization D.workingRadius_pos.le
      (LiteralTransport.Actual.relabeledNetwork_owner D hB labels) x.anchors hmodel
  have hweights : ∀ fan ∈ p.fans,weight fan ≤ (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-9 := by
    have hw := model_fan_weight_bounds y hn x.ordered D.workingRadius_pos.le
      (D.below_ceiling.trans_le hRU).le
      (fun fan hf => by simpa only [hbranch] using hcaps fan hf)
    simpa only [hbranch] using hw
  have hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p) := by
    rw [hbranch]
    exact DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.irredundant_of_faces_eq D labels hRU (n+1) _
      (LiteralTransport.Actual.relabeled_boundary_iff D hB labels owners howner) hfaces.symm
  have hnonempty : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep=true → ∀ fan ∈ p.fans,fan≠[] := by
    intro hd
    apply DiskCovering.N20.Lower.Classification.NormalForms.ModelNecessity.all_fans_nonempty_of_guard_count
    rw [hcount]
    exact (deep_minimum branch hd).trans hguards
  refine ⟨hcore,hcount,hfull,?_,hguards,?_⟩
  · intro fan hf
    exact ⟨hcaps fan hf,hweights fan hf,fun hd => hnonempty hd fan hf⟩
  · exact DiskCovering.N20.Lower.Classification.NormalForms.ModelDegree.degreeOK_of_irredundant branch p hcore hcount hfull hirred

def castOwners {a b : ℕ} (h : a=b) (owners : Fin a ≃ Fin a) : Fin b ≃ Fin b :=
  (finCongr h.symm).trans (owners.trans (finCongr h))

@[simp] theorem castOwners_val {a b : ℕ} (h : a=b) (owners : Fin a ≃ Fin a) (i : Fin b) :
    (castOwners h owners i).val=(owners (Fin.cast h.symm i)).val := rfl

theorem castOwners_next {a b : ℕ} (h : a=b) (owners : Fin a ≃ Fin a)
    (hnext : ∀ i,owners (finRotate a i)=finRotate a (owners i)) (i : Fin b) :
    castOwners h owners (finRotate b i)=finRotate b (castOwners h owners i) := by
  cases h
  exact hnext i

def dimension (D : DiskCovering.N20.Lower.Classification.Data R) : ℕ := D.cycle.count-1

theorem dimension_eq (D : DiskCovering.N20.Lower.Classification.Data R) : D.cycle.count=dimension D+1 := by
  have h := D.owners_lower
  change D.cycle.count=D.cycle.count-1+1
  omega

namespace Assembled

variable {W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)} {E : GuardedCycle D} {hRU : R ≤ radiusUpper}
  (N : DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly.Normalization W E hRU)

def owners : Fin (dimension D+1) ≃ Fin (dimension D+1) :=
  castOwners (dimension_eq D) (E.cycleOwners N.outerStart)

theorem owner_binding (i : Fin (dimension D+1)) :
    (N.labels (D.cycle.owner (LiteralTransport.Actual.ownerIndex D (dimension_eq D) i))).val=((owners N) i).val := by
  change (E.cycleLabels hRU N.outerStart N.reflected
    (D.cycle.owner (LiteralTransport.Actual.ownerIndex D (dimension_eq D) i))).val=
      (E.cycleOwners N.outerStart (LiteralTransport.Actual.ownerIndex D (dimension_eq D) i)).val
  exact E.cycleLabels_owner hRU N.outerStart N.reflected _

theorem owner_cycle (i : Fin (dimension D+1)) :
    owners N (finRotate (dimension D+1) i)=finRotate (dimension D+1) (owners N i) :=
  castOwners_next (dimension_eq D) (E.cycleOwners N.outerStart)
    (E.cycleOwners_next N.outerStart) i

theorem labelled (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU) :
    LabelledPresentation (E.catalogueIndex hRU) N.parameter := by
  apply labelled_of_full_model hRU (dimension_eq D) (E.catalogueIndex hRU) N.parameter
    ((E.catalogue_boundary hRU).symm.trans (dimension_eq D)) N.labels (owners N)
    (owner_binding N) (owner_cycle N)
  · exact E.cycleCore_mem hRU N.reflected
  · exact N.fans_length.trans (E.catalogue_circle hRU)
  · exact N.fullCycle.trans (E.catalogue_boundary hRU)
  · simpa only [N.parameter_fans,E.catalogue_boundary hRU] using N.fans_presented
  · exact (E.catalogue_guards hRU).trans (DiskCovering.N20.Lower.Classification.NormalForms.FanPositions.usedOwners_le_guards N hForward)
  · simpa only [dimension_eq D,E.catalogue_circle hRU] using N.actual_model_eq hForward

/-- All fields are supplied by actual constructions and their proved
identities. The final record has no finite-enumeration membership,
window, rooted-lens, orientation or missing-face assumption. -/
def presentation (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU) : ActualLabelledPresentation D where
  branch := E.catalogueIndex hRU
  parameter := N.parameter
  presented := labelled N hForward
  dimension := dimension D
  actual_boundary := dimension_eq D
  branch_boundary := (E.catalogue_boundary hRU).symm.trans (dimension_eq D)
  labels := N.labels
  owners := owners N
  reflected := false
  owner_binding := owner_binding N
  cycle_binding := by intro i; exact owner_cycle N i
  all_faces := by
    simpa only [dimension_eq D,E.catalogue_circle hRU] using N.actual_model_eq hForward

end Assembled

/-- Unconditional actual annulus completion for every strict-cover
entrance below the search bound. All original sites and faces are kept. -/
theorem actual_labelled_presentation (D : DiskCovering.N20.Lower.Classification.Data R) (hRU : R ≤ radiusUpper) :
    Nonempty (ActualLabelledPresentation D) := by
  obtain ⟨E⟩ := guardedCycle_exists D hRU
  obtain ⟨W,hForward⟩ := DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.exists_forward E hRU
  obtain ⟨N⟩ := DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly.normalization_exists W E hRU
  exact ⟨Assembled.presentation N hForward⟩

end
end DiskCovering.N20.Lower.Classification.NormalForms.ActualAnnulus
