module

public import DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
public import DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice
public import DiskCovering.N23.Lower.Classification.SharedEarPhase

@[expose] public section

/-! The seven-root N/P collision has five remaining normal faces and
one coupled packet on its shared and far owners. The shared owner is
outside the original cap. Erasing its duplicate normal charge leaves
seven distinct disks, so the cap's two endpoints are counted once. -/
namespace DiskCovering.N23.Lower.Residual.R1.SevenNPCapBudget
open Root (gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open DiskCovering.N23.Lower.Geometry DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
open CappedMixed.SevenNPCommonData
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D) (hz : ShellNeighbors D S)

def remaining (n : NormalFace D S) : Finset (NormalFace D S) := Finset.univ.erase n

theorem patch_sum (hp : Fintype.card (PatchFace D S) = 1)
    (f : PatchFace D S) (w : PatchFace D S → ℝ) : (∑ g,w g) = w f := by
  apply Finset.sum_eq_single f
  · intro g hg hgf
    have hc : (Finset.univ : Finset (PatchFace D S)).card ≤ 1 := by
      rw [Finset.card_univ,hp]
    exact (hgf (Finset.card_le_one.mp hc g hg f (Finset.mem_univ f))).elim
  · intro hf
    exact (hf (Finset.mem_univ f)).elim

theorem port_sum (hp : Fintype.card (PatchFace D S) = 1)
    (f : PatchFace D S) (j k : Fin 2) (hjk : j ≠ k)
    (w : PatchFace D S × Fin 2 → ℝ) : (∑ p,w p) = w (f,j)+w (f,k) := by
  rw [Fintype.sum_prod_type,patch_sum D S hp f]
  fin_cases j <;> fin_cases k
  · exact (hjk rfl).elim
  · rw [Fin.sum_univ_two]
    rfl
  · rw [Fin.sum_univ_two]
    change w (f,0) + w (f,1) = w (f,1) + w (f,0)
    exact add_comm _ _
  · exact (hjk rfl).elim

theorem retained_sum (hp : Fintype.card (PatchFace D S) = 1)
    (n : NormalFace D S) (f : PatchFace D S) (j k : Fin 2) (hjk : j ≠ k)
    (w : Charge D S → ℝ) :
    (∑ c ∈ retained D S (.inl n),w c) =
      (∑ g ∈ remaining D S n,w (.inl g))+w (.inr (f,j))+w (.inr (f,k)) := by
  have hc := Finset.sum_erase_add (Finset.univ : Finset (Charge D S)) w
    (Finset.mem_univ (.inl n))
  have hn := Finset.sum_erase_add (Finset.univ : Finset (NormalFace D S))
    (fun g => w (.inl g)) (Finset.mem_univ n)
  rw [Fintype.sum_sum_type,port_sum D S hp f j k hjk] at hc
  change (∑ c ∈ retained D S (.inl n),w c)+w (.inl n) = _ at hc
  change (∑ g ∈ remaining D S n,w (.inl g))+w (.inl n) = _ at hn
  linarith only [hc,hn]

theorem remaining_card (hn : Fintype.card (NormalFace D S) = 6)
    (n : NormalFace D S) : (remaining D S n).card = 5 := by
  rw [remaining,Finset.card_erase_of_mem (Finset.mem_univ n),Finset.card_univ,hn]

theorem binary_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] (b c : ℝ) :
    (∑ a ∈ s,if P a then c else b) =
      (s.card : ℝ)*b+((s.filter P).card : ℝ)*(c-b) := by
  have he (a : α) : (if P a then c else b) = b+(if P a then c-b else 0) := by
    by_cases h : P a <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]

theorem cap_indicator (hr : (selectedRepeatedOwners D S hz).card ≤ 1)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d) (E : D.B14Ear) :
    (∑ a ∈ retained D S d,if chargeOwner D S hz a ∈ E.capIndices then (1 : ℝ) else 0) =
      (((selectedUsedOwners D S hz) ∩ E.capIndices).card : ℝ) := by
  have hinj := retained_injective D S hz hr hne he
  have hsum : (∑ o ∈ owners D S hz d,if o ∈ E.capIndices then (1 : ℝ) else 0) =
      ∑ a ∈ retained D S d,if chargeOwner D S hz a ∈ E.capIndices then (1 : ℝ) else 0 := by
    rw [owners,Finset.sum_image]
    exact hinj
  rw [←hsum,←Finset.sum_filter]
  have hfilter : (owners D S hz d).filter (fun o => o ∈ E.capIndices) =
      (owners D S hz d) ∩ E.capIndices := by
    ext o
    simp only [Finset.mem_filter,Finset.mem_inter]
  rw [hfilter,owners_eq_selected D S hz hne he]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]

variable (E : D.B14Ear)

def endValue (o : Fin D.B) : ℝ := endpoint E (selectedUsedOwners D S hz) o

theorem endValue_eq (hj : ((selectedUsedOwners D S hz) ∩ E.capIndices).card = 2)
    (o : Fin D.B) : endValue D S hz E o =
      if o ∈ E.capIndices then DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (arcs E o) else arcs E o := by
  by_cases ho : o ∈ E.capIndices
  · simp only [endValue,DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_left ho,hj,
      show ¬(2 : ℕ) = 1 by decide,ite_false]
  · simp only [endValue,DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,arcs,ite_eq_right ho]

def normalNet (n : NormalFace D S) : ℝ :=
  edgeTurn D S n.val-(123/1000 : ℝ)*edgePhase D S n.val

theorem normal_price (hj : ((selectedUsedOwners D S hz) ∩ E.capIndices).card = 2)
    (n : NormalFace D S) :
    normalNet D S n+(177/100 : ℝ)*endValue D S hz E (chargeOwner D S hz (.inl n)) ≤
      if chargeOwner D S hz (.inl n) ∈ E.capIndices then (endpointBound : ℝ) else (normalBound : ℝ) := by
  have ha := arcs_physical E (chargeOwner D S hz (.inl n))
  have hr := arcs_radial E (chargeOwner D S hz (.inl n))
  have hv := normal_phase_shadow_at D S n ha hr
    (by norm_num : (123/1000 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
  have ht := edgeTurn_le_edgeView D S n.val
  rw [endValue_eq D S hz E hj]
  by_cases hc : chargeOwner D S hz (.inl n) ∈ E.capIndices
  · simp only [ite_eq_left hc]
    have hp := CappedMixed.SevenNPCommonPrice.endpoint_bound ha
    unfold normalNet
    linarith only [hp,hv,ht]
  · simp only [ite_eq_right hc]
    have hp := CappedMixed.SevenNPCommonPrice.normal_bound ha
    unfold normalNet
    linarith only [hp,hv,ht]

include hz in
theorem packet_demand (hp : Fintype.card (PatchFace D S) = 1)
    (n : NormalFace D S) (f : PatchFace D S) {packet : ℝ}
    (hpacket : edgeTurn D S n.val+edgeTurn D S f.val-
      (123/1000 : ℝ)*edgePhase D S n.val-(123/1000 : ℝ)*edgePhase D S f.val ≤
        packet+(phaseBound : ℝ)) :
    1 ≤ (∑ g ∈ remaining D S n,normalNet D S g)+packet+(phaseBound : ℝ)+2*(123/1000 : ℝ) := by
  have ht := edgeTurn_sum D S hz
  have hph := edgePhase_budget D S
  rw [sum_faces D S,patch_sum D S hp f] at ht hph
  have hn := Finset.sum_erase_add (Finset.univ : Finset (NormalFace D S))
    (normalNet D S) (Finset.mem_univ n)
  change (∑ g ∈ remaining D S n,normalNet D S g)+normalNet D S n = _ at hn
  simp only [normalNet,Finset.sum_sub_distrib,←Finset.mul_sum] at hn ⊢
  nlinarith only [ht,hph,hn,hpacket]

theorem excludes_of_packet
    (hs : D.centralShell.card = 8) (hq : D.outsideCentral.card = 0)
    (hfull : Fintype.card (Charge D S) = 8)
    (hn : Fintype.card (NormalFace D S) = 6)
    (hp : Fintype.card (PatchFace D S) = 1)
    (hj : ((selectedUsedOwners D S hz) ∩ E.capIndices).card = 2)
    (n : NormalFace D S) (f : PatchFace D S) (j k : Fin 2) (hjk : j ≠ k)
    (he : chargeOwner D S hz (.inl n) = chargeOwner D S hz (.inr (f,j)))
    (hout : chargeOwner D S hz (.inr (f,j)) ∉ E.capIndices)
    (hpacket : ∃ close : Bool,
      edgeTurn D S n.val+edgeTurn D S f.val-(123/1000 : ℝ)*edgePhase D S n.val-
        (123/1000 : ℝ)*edgePhase D S f.val ≤
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet close ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (f,j))))
        (arcs E (chargeOwner D S hz (.inr (f,k))))+(phaseBound : ℝ)) : False := by
  obtain ⟨close,hpacket⟩ := hpacket
  let z := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inr (f,j)))
  let b := arcs E (chargeOwner D S hz (.inr (f,k)))
  let farEnd : Bool := decide (chargeOwner D S hz (.inr (f,k)) ∈ E.capIndices)
  let C := DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.capCount farEnd
  have hne : (Sum.inr (f,j) : Charge D S) ≠ Sum.inl n := by intro h; cases h
  have hr := b14_selected_repeat_count_le_one D S E.boundary hs hq hz
  have hind := cap_indicator D S hz hr hne he.symm E
  rw [hj,retained_sum D S hp n f j k hjk] at hind
  simp only [ite_eq_right hout,add_zero,Nat.cast_ofNat] at hind
  have hcount : ((remaining D S n).filter
      (fun g => chargeOwner D S hz (.inl g) ∈ E.capIndices)).card = C := by
    have hsind : (∑ g ∈ remaining D S n,
        if chargeOwner D S hz (.inl g) ∈ E.capIndices then (1 : ℝ) else 0) =
        (((remaining D S n).filter
          (fun g => chargeOwner D S hz (.inl g) ∈ E.capIndices)).card : ℝ) := by
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [hsind] at hind
    by_cases hf : chargeOwner D S hz (.inr (f,k)) ∈ E.capIndices
    · have hcard : (((remaining D S n).filter
          (fun g => chargeOwner D S hz (.inl g) ∈ E.capIndices)).card : ℝ) = 1 := by
        rw [ite_eq_left hf] at hind
        linarith only [hind]
      have hc : C = 1 := by simp only [C,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.capCount,farEnd,decide_eq_true_eq,ite_eq_left hf]
      rw [hc]
      exact_mod_cast hcard
    · have hcard : (((remaining D S n).filter
          (fun g => chargeOwner D S hz (.inl g) ∈ E.capIndices)).card : ℝ) = 2 := by
        rw [ite_eq_right hf] at hind
        linarith only [hind]
      have hc : C = 2 := by simp only [C,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.capCount,farEnd,decide_eq_true_eq,ite_eq_right hf]
      rw [hc]
      exact_mod_cast hcard
  have hcost : (∑ g ∈ remaining D S n,
      if chargeOwner D S hz (.inl g) ∈ E.capIndices then (endpointBound : ℝ) else (normalBound : ℝ)) =
      ((5-C : ℕ) : ℝ)*(normalBound : ℝ)+(C : ℝ)*(endpointBound : ℝ) := by
    rw [binary_sum,remaining_card D S hn n,hcount]
    dsimp only [C]
    cases farEnd <;> norm_num [DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.capCount] <;> ring
  have hnormal := Finset.sum_le_sum (s:=remaining D S n)
    (fun g _ => normal_price D S hz E hj g)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hnormal
  rw [hcost] at hnormal
  have hresource := charge_resource D S hz E hs hq hfull hne he.symm
  rw [owners_eq_selected D S hz hne he.symm,hj] at hresource
  have hunused : unused E (selectedUsedOwners D S hz) = 0 := by
    simp only [unused,hj,show ¬(2 : ℕ) = 0 by decide,ite_false]
  rw [hunused,add_zero,retained_sum D S hp n f j k hjk] at hresource
  change 1-(4+(2 : ℝ))*(gapCap : ℝ) ≤
    (∑ g ∈ remaining D S n,endValue D S hz E (chargeOwner D S hz (.inl g)))+
      endValue D S hz E (chargeOwner D S hz (.inr (f,j)))+
      endValue D S hz E (chargeOwner D S hz (.inr (f,k))) at hresource
  have hzEnd : endValue D S hz E (chargeOwner D S hz (.inr (f,j))) = z := by
    simp only [endValue,DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint,ite_eq_right hout,z]
  have hbEnd : endValue D S hz E (chargeOwner D S hz (.inr (f,k))) =
      if farEnd then DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap b else b := by
    rw [endValue_eq D S hz E hj]
    simp only [farEnd,decide_eq_true_eq,b]
  rw [hzEnd,hbEnd] at hresource
  have hplane := DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.plane_bound close farEnd
    (D.physical_arc (chargeOwner D S hz (.inr (f,j))))
    (arcs_physical E (chargeOwner D S hz (.inr (f,k))))
  have hdemand := packet_demand D S hz hp n f hpacket
  have hbudget := DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.budget close farEnd
  have hres := mul_le_mul_of_nonneg_left hresource (by norm_num : (0 : ℝ) ≤ 177/100)
  change DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet close z b+(177/100 : ℝ)*
    (z+(if farEnd then DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap b else b)) ≤
      (DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.limit close farEnd : ℝ) at hplane
  change 1 ≤ (∑ g ∈ remaining D S n,normalNet D S g)+
    DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet close z b+(phaseBound : ℝ)+2*(123/1000 : ℝ) at hdemand
  change ((5-C : ℕ) : ℝ)*(normalBound : ℝ)+(C : ℝ)*(endpointBound : ℝ)+
    (DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice.limit close farEnd : ℝ)+(phaseBound : ℝ)+2*(123/1000 : ℝ)+
      (177/100 : ℝ)*(6*(gapCap : ℝ)-1) < 1 at hbudget
  nlinarith only [hnormal,hplane,hdemand,hbudget,hres]

end
end DiskCovering.N23.Lower.Residual.R1.SevenNPCapBudget
