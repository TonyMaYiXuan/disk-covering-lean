module

public import DiskCovering.N23.Lower.Classification.EarAdjacentCycle
public import DiskCovering.N23.Lower.Classification.EarSelectedBudget
public import DiskCovering.N23.Lower.Geometry.EarJointGeometry
public import DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput
meta import DiskCovering.N23.Lower.Classification.EarAdjacentCycle
meta import DiskCovering.N23.Lower.Classification.EarSelectedBudget
meta import DiskCovering.N23.Lower.Geometry.EarJointGeometry
meta import DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput

@[expose] public section

/-! The remaining B14 seven-shell star is now excluded using its actual
five-face cycle and seven distinct physical support owners. The common
chord at each patch is retained all the way to the exact price gate. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos gapCap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.EarJointEnvelope
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem common_patch_capacity (hz : ShellNeighbors D S) (f : Face D S) :
    edgeView D S f ≤ commonChord (pairedArc D S hz (f,0)) (pairedArc D S hz (f,1)) (edgePhase D S f) := by
  have hm := normalized_chord_mem D.normalizedCover U_pos D.rho_lt.le f
  have hsin : Real.sin (Real.pi*edgePhase D S f)=
      edgeLength (D.center (other f 0)) (D.center (other f 1))/(2*U) := by
    unfold edgePhase
    rw [show Real.pi*(Real.arcsin (oppositeLength f/(2*U))/Real.pi)=
      Real.arcsin (oppositeLength f/(2*U)) by field_simp [Real.pi_ne_zero]]
    rw [Real.sin_arcsin (by linarith [hm.1]) hm.2]
    rfl
  exact DiskCovering.N23.Lower.Geometry.EarJointGeometry.viewShare_le_commonChord
    (pairedArc_mem D S hz (f,0)) (pairedArc_mem D S hz (f,1))
    (paired_radius D S hz (f,0)) (paired_radius D S hz (f,1)) hsin

theorem patch_joint_priced (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (f : Face D S) :
    edgeView D S f≤joint η (pairedArc D S hz (f,0)) (pairedArc D S hz (f,1))+
      η*edgePhase D S f := by
  have h₁ := common_patch_capacity D S hz f
  have h₂ := commonChord_le_envelope hη
    (pairedArc_mem D S hz (f,0)) (pairedArc_mem D S hz (f,1)) (edgePhase_mem D S f)
  linarith only [h₁,h₂]

namespace AdjacentCycle
variable {D S} (C : AdjacentCycle D S)

def index7 : Fin 7 → Fin 3 ⊕ (Fin 2 × Fin 2) :=
  ![.inl 1,.inl 0,.inl 2,.inr (0,0),.inr (1,1),.inr (0,1),.inr (1,0)]
theorem index7_bijective : Function.Bijective index7 := by native_decide

def patchPortEquiv : (Fin 2 × Fin 2) ≃ (PatchFace D S × Fin 2) where
  toFun := fun p => (C.patchEquiv p.1,C.port ⟨p.1.val+3,by omega⟩ p.2)
  invFun := fun p => (C.patchEquiv.symm p.1,
    (C.port ⟨(C.patchEquiv.symm p.1).val+3,by have := (C.patchEquiv.symm p.1).isLt; omega⟩).symm p.2)
  left_inv := by intro p; simp only [Equiv.symm_apply_apply]
  right_inv := by intro p; simp only [Equiv.apply_symm_apply]

def chargeEquiv : Fin 7 ≃ Charge D S :=
  (Equiv.ofBijective index7 index7_bijective).trans
    (Equiv.sumCongr C.normalEquiv C.patchPortEquiv)

def arcs (hz : ShellNeighbors D S) (i : Fin 7) : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (C.chargeEquiv i))

theorem arcs_mem (hz : ShellNeighbors D S) (i : Fin 7) : C.arcs hz i∈physicalDomain U := D.physical_arc _

@[simp] theorem arcs_zero (hz : ShellNeighbors D S) : C.arcs hz 0=portArc D S hz (C.face 1,0) := by
  exact (normal_portArc D S hz (C.face 1) ((C.normal_iff 1).mpr (by decide)) 0).symm
@[simp] theorem arcs_one (hz : ShellNeighbors D S) : C.arcs hz 1=portArc D S hz (C.face 0,0) := by
  exact (normal_portArc D S hz (C.face 0) ((C.normal_iff 0).mpr (by decide)) 0).symm
@[simp] theorem arcs_two (hz : ShellNeighbors D S) : C.arcs hz 2=portArc D S hz (C.face 2,0) := by
  exact (normal_portArc D S hz (C.face 2) ((C.normal_iff 2).mpr (by decide)) 0).symm
@[simp] theorem arcs_three (hz : ShellNeighbors D S) : C.arcs hz 3=portArc D S hz (C.face 3,C.incoming 3) := rfl
@[simp] theorem arcs_four (hz : ShellNeighbors D S) : C.arcs hz 4=portArc D S hz (C.face 4,C.outgoing 4) := rfl
@[simp] theorem arcs_five (hz : ShellNeighbors D S) : C.arcs hz 5=portArc D S hz (C.face 3,C.outgoing 3) := rfl
@[simp] theorem arcs_six (hz : ShellNeighbors D S) : C.arcs hz 6=portArc D S hz (C.face 4,C.incoming 4) := rfl

theorem arcs_sum_lower_selected (hz : ShellNeighbors D S) (hB : D.B=14)
    (hinj : Function.Injective (chargeOwner D S hz)) :
    1-7*(gapCap : ℝ)≤∑ i : Fin 7,C.arcs hz i := by
  have hd := charged_deficit_selected D S hz hinj
  have hs := Equiv.sum_comp C.chargeEquiv
    (fun c : Charge D S => (gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))
  change (∑ i : Fin 7,((gapCap : ℝ)-C.arcs hz i))= _ at hs
  rw [←hs,hB] at hd
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
  norm_num at hd
  linarith

theorem arcs_sum_lower (hz : ShellNeighbors D S) (hB : D.B=14)
    (hinj : Function.Injective D.supportOwner) :
    1-7*(gapCap : ℝ)≤∑ i : Fin 7,C.arcs hz i :=
  C.arcs_sum_lower_selected hz hB (hinj.comp (chargeEdge_injective D S hz))

theorem normal_priced (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (i : Fin 3) :
    edgeView D S (C.normalFace i).val≤
      pricedEnvelope .E U η (portArc D S hz ((C.normalFace i).val,0))+
      η*edgePhase D S (C.normalFace i).val := by
  have hg := normal_capacity D S (C.normalFace i)
  have hm := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (D.physical_arc (D.supportOwner (normalIndex D S (C.normalFace i).val (C.normalFace i).property)))
    hη (edgePhase_mem D S (C.normalFace i).val)
  rw [normal_portArc D S hz _ (C.normalFace i).property]
  linarith only [hg,hm]

private theorem joint_reorder (η : ℝ) (a : Fin 2 → ℝ) (j k : Fin 2) (h : j≠k) :
    joint η (a 0) (a 1)=joint η (a j) (a k) := by
  fin_cases j <;> fin_cases k
  · exact (h rfl).elim
  · rfl
  · exact joint_symm _ _ _
  · exact (h rfl).elim

theorem patch_priced (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (i : Fin 5) :
    edgeView D S (C.face i)≤
      joint η (pairedArc D S hz (C.face i,C.incoming i))
        (pairedArc D S hz (C.face i,C.outgoing i))+η*edgePhase D S (C.face i) := by
  have h := patch_joint_priced D S hz hη (C.face i)
  rwa [joint_reorder η (fun j=>pairedArc D S hz (C.face i,j))
    (C.incoming i) (C.outgoing i) (C.ports_ne i)] at h

theorem paired_three_in (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 3,C.incoming 3)=max (C.arcs hz 2) (C.arcs hz 3) := by
  rw [pairedArc,C.mate_incoming]
  have hprev : (finRotate 5).symm 3=(2 : Fin 5) := by decide
  rw [hprev,normal_portArc_shared D S hz _ ((C.normal_iff 2).mpr (by decide)),C.arcs_two,C.arcs_three]
  exact max_comm _ _

theorem paired_three_out (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 3,C.outgoing 3)=max (C.arcs hz 5) (C.arcs hz 6) := by
  rw [pairedArc,C.mate_outgoing]
  have hnext : finRotate 5 3=(4 : Fin 5) := by decide
  rw [hnext,C.arcs_five,C.arcs_six]

theorem paired_four_in (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 4,C.incoming 4)=max (C.arcs hz 5) (C.arcs hz 6) := by
  rw [pairedArc,C.mate_incoming]
  have hprev : (finRotate 5).symm 4=(3 : Fin 5) := by decide
  rw [hprev,C.arcs_five,C.arcs_six]
  exact max_comm _ _

theorem paired_four_out (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 4,C.outgoing 4)=max (C.arcs hz 1) (C.arcs hz 4) := by
  rw [pairedArc,C.mate_outgoing]
  have hnext : finRotate 5 4=(0 : Fin 5) := by decide
  rw [hnext,normal_portArc_shared D S hz _ ((C.normal_iff 0).mpr (by decide)),C.arcs_one,C.arcs_four]
  exact max_comm _ _

/-- All five original face capacities, with their original phases, are
assembled before either resource is discharged. -/
theorem capacity_demand (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    1≤DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.capacity η (C.arcs hz)+
      η*∑ f : Face D S,edgePhase D S f := by
  have h₀ := C.normal_priced hz hη (0 : Fin 3)
  have h₁ := C.normal_priced hz hη (1 : Fin 3)
  have h₂ := C.normal_priced hz hη (2 : Fin 3)
  have h₃ := C.patch_priced hz hη (3 : Fin 5)
  have h₄ := C.patch_priced hz hη (4 : Fin 5)
  rw [C.paired_three_in,C.paired_three_out] at h₃
  rw [C.paired_four_in,C.paired_four_out,joint_symm] at h₄
  have hd := edgeView_demand D S hz
  have hs := Equiv.sum_comp C.face (edgeView D S)
  have hp := Equiv.sum_comp C.face (edgePhase D S)
  rw [←hs] at hd
  rw [←hp]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.isValue] at hd ⊢
  simp only [Fin.reduceSucc] at hd ⊢
  dsimp only [normalFace] at h₀ h₁ h₂
  rw [show (⟨(0 : Fin 3).val,by omega⟩ : Fin 5)=0 from rfl] at h₀
  rw [show (⟨(1 : Fin 3).val,by omega⟩ : Fin 5)=1 from rfl] at h₁
  rw [show (⟨(2 : Fin 3).val,by omega⟩ : Fin 5)=2 from rfl] at h₂
  rw [C.arcs_two] at h₃
  rw [C.arcs_one] at h₄
  simp only [DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.capacity,C.arcs_zero,C.arcs_one,C.arcs_two,mul_add]
  linarith only [hd,h₀,h₁,h₂,h₃,h₄]

include C in
theorem impossible_selected (hz : ShellNeighbors D S) (hB : D.B=14)
    (hinj : Function.Injective (chargeOwner D S hz)) : False := by
  let d := DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.certificate
  have hc : DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check d=true :=
    DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.certificate_checked
  have hη := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check_facts hc).1
  have hd := C.capacity_demand hz hη
  have hb := DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.budget_strict hc
    DiskCovering.N23.Lower.Classification.CapacityBounds.maxArc_le_gapCap (C.arcs_mem hz) (C.arcs_sum_lower_selected hz hB hinj) (edgePhase_budget D S)
  exact (not_lt_of_ge hd) hb

include C in
theorem impossible (hz : ShellNeighbors D S) (hB : D.B=14)
    (hinj : Function.Injective D.supportOwner) : False :=
  C.impossible_selected hz hB (hinj.comp (chargeEdge_injective D S hz))

end AdjacentCycle

theorem b14_seven_shell_no_deep_neighbor_false (hB : D.B=14)
    (hs : D.centralShell.card=7) (hz : ShellNeighbors D S) : False := by
  obtain ⟨hn,hp,hadj⟩ := b14_seven_shell_no_deep_neighbor_residual D S hB hs hz
  obtain ⟨C⟩ := adjacentCycle_exists D S hn hp hadj
  exact C.impossible hz hB (b14_support_injective D hB hs)

/-- The selected positive origin carrier has a true deep neighbor. -/
theorem b14_seven_origin_deep_neighbor (hB : D.B=14) (hs : D.centralShell.card=7) :
    ∃ y∈D.centralDeep,VoronoiAdjacent D.center S.site y := by
  rcases b14_seven_origin_residual D S hB hs with h | ⟨hz,_⟩
  · exact h
  · exact (b14_seven_shell_no_deep_neighbor_false D S hB hs hz).elim

theorem b14_seven_deep_edge_exists (hB : D.B=14) (hs : D.centralShell.card=7) :
    ∃ x∈D.centralDeep,∃ y∈D.centralDeep,VoronoiAdjacent D.center x y := by
  let S₀ := D.chosenOriginStar
  obtain ⟨y,hy,hadj⟩ := b14_seven_origin_deep_neighbor D S₀ hB hs
  exact ⟨S₀.site,S₀.central_deep,y,hy,hadj⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
