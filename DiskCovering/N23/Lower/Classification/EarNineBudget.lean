module

public import DiskCovering.N23.Lower.Classification.EarPorts

@[expose] public section

/-! The nine distinct support owners case uses five fixed analytic
tangents and actual paired spoke incidences. Stars with at most eight
charged ports use the earlier single-line bound. Mixed nine-port stars
gain two genuine normal/patch transition discounts; all-normal stars
use one E-only tangent. No star graph is enumerated. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.EarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover)

def mixedValue (hz : D.centralDeep.card = 1) (f : Face D) : ℝ :=
  if normal D f then DiskCovering.N23.Lower.Geometry.EarMixedPrice.E (portArc D hz (f,0)) else
    ∑ j : Fin 2, DiskCovering.N23.Lower.Geometry.EarPortPrice.pairValue (mate D) (portArc D hz) (f,j)

theorem mixed_capacity (hz : D.centralDeep.card = 1) (f : Face D) :
    edgeView D f ≤ mixedValue D hz f+
      (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.eta : ℝ)*edgePhase D f := by
  have hη : (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.eta : ℝ) ∈ Set.Icc (0 : ℝ) (3/10) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.eta]
  by_cases hn : normal D f
  · have h := normal_capacity D ⟨f,hn⟩
    have he := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
      (D.physical_arc (D.supportOwner (normalIndex D f hn))) hη (edgePhase_mem D f)
    simp only [mixedValue,ite_eq_left hn,normal_portArc D hz f hn 0,DiskCovering.N23.Lower.Geometry.EarMixedPrice.E]
    linarith only [h,he]
  · have h := paired_patch_capacity D hz f
    have h₀ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J
      (pairedArc_mem D hz (f,0)) hη (edgePhase_mem D f)
    have h₁ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J
      (pairedArc_mem D hz (f,1)) hη (edgePhase_mem D f)
    simp only [mixedValue,ite_eq_right hn,Fin.sum_univ_two,DiskCovering.N23.Lower.Geometry.EarPortPrice.pairValue,
      DiskCovering.N23.Lower.Geometry.EarMixedPrice.J]
    change edgeView D f ≤
      pricedEnvelope .J U _ (pairedArc D hz (f,0))/2+
      pricedEnvelope .J U _ (pairedArc D hz (f,1))/2+_
    linarith only [h,h₀,h₁]

theorem mixed_demand (hz : D.centralDeep.card = 1) :
    1 ≤ (∑ f : Face D, mixedValue D hz f)+2*(DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.eta : ℝ) := by
  have h := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Face D))) =>
    mixed_capacity D hz f)
  have hd := edgeView_demand D hz
  have hη : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.eta : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.eta]
  have hb := mul_le_mul_of_nonneg_left (edgePhase_budget D) hη
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith only [hd,h,hb]

theorem port_cost_sum (hz : D.centralDeep.card = 1) (line : ℝ → ℝ) :
    (∑ f : Face D, if normal D f then line (portArc D hz (f,0)) else
      ∑ j : Fin 2, line (portArc D hz (f,j))) =
      ∑ c : Charge D, line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D hz c)) := by
  rw [sum_faces,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro f _
    simp only [ite_eq_left f.property,normal_portArc D hz f.val f.property 0,
      chargeOwner,chargeEdge]
  · apply Finset.sum_congr rfl
    intro f _
    simp only [ite_eq_right f.property,portArc,chargeOwner,chargeEdge]

theorem arbitrary_charge_price (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) (c q : ℝ) (hq : 0 ≤ q) :
    (∑ a : Charge D, (c+q*((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D hz a)))) ≤
      (Fintype.card (Charge D) : ℝ)*c+q*((D.B : ℝ)*(gapCap : ℝ)-1) := by
  have h := mul_le_mul_of_nonneg_left (charged_deficit D hz hinj) hq
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  linarith only [h]

theorem mixed_actual_budget (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) :
    1 ≤ (Fintype.card (Charge D) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.cost : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.price : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.eta : ℝ)-
      ((DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D) (normal D)).card : ℝ)*
        (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.discount : ℝ) := by
  have hd := mixed_demand D hz
  have hb := DiskCovering.N23.Lower.Geometry.EarPortPrice.budget (mate D) (mate_involutive D) (normal D)
    (portArc D hz) (portArc_mem D hz) (normal_portArc_shared D hz)
  change (∑ f : Face D, mixedValue D hz f) ≤ _ at hb
  rw [port_cost_sum D hz DiskCovering.N23.Lower.Geometry.EarMixedPrice.line] at hb
  have hc := arbitrary_charge_price D hz hinj (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.cost : ℝ)
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.price : ℝ)
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.price])
  change (∑ c : Charge D, DiskCovering.N23.Lower.Geometry.EarMixedPrice.line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D hz c))) ≤ _ at hc
  linarith only [hd,hb,hc]

theorem b13_mixed_nine_false (hB : D.B = 13) (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) (hc : Fintype.card (Charge D) ≤ 9)
    (hn : Nonempty (NormalFace D)) (hp : Nonempty (PatchFace D)) : False := by
  have h := mixed_actual_budget D hz hinj
  have hδ : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.discount : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.discount]
  have hcpos : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.cost : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.cost]
  have hc' : (Fintype.card (Charge D) : ℝ) ≤ 9 := by exact_mod_cast hc
  have hm' : (2 : ℝ) ≤ ((DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D) (normal D)).card : ℝ) := by
    exact_mod_cast mixed_count_two D hn hp
  have hlc := mul_le_mul_of_nonneg_right hc' hcpos
  have hlm := mul_le_mul_of_nonneg_right hm' hδ
  rw [hB] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hlc,hlm,DiskCovering.N23.Lower.Geometry.EarMixedPrice.budget_strict]

theorem full_normal_budget (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) (hn : ∀ f : Face D, normal D f) :
    1 ≤ (Fintype.card (Charge D) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelCost : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelPrice : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelEta : ℝ) := by
  let : IsEmpty (PatchFace D) := ⟨fun f => f.property (hn f.val)⟩
  let cost : Charge D → ℝ := fun c => (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelCost : ℝ)+
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelPrice : ℝ)*((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D hz c))
  have hface (f : NormalFace D) : edgeView D f.val ≤ cost (.inl f)+
      (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelEta : ℝ)*edgePhase D f.val := by
    exact (normal_capacity D f).trans
      (DiskCovering.N23.Lower.Geometry.EarMixedPrice.wheel_bound (D.physical_arc _) (edgePhase_mem D f.val))
  have h := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D))) => hface f)
  have hd := edgeView_demand D hz
  have hb := edgePhase_budget D
  rw [sum_faces] at hd hb
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hd hb
  have hη : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelEta : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelEta]
  have hm := mul_le_mul_of_nonneg_left hb hη
  have hcost : (∑ c : Charge D, cost c) = ∑ f : NormalFace D, cost (.inl f) := by
    rw [Fintype.sum_sum_type]
    simp
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [← hcost] at h
  have hc := arbitrary_charge_price D hz hinj (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelCost : ℝ)
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelPrice : ℝ)
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelPrice])
  change (∑ c : Charge D, cost c) ≤ _ at hc
  linarith only [h,hd,hm,hc]

theorem b13_full_normal_nine_false (hB : D.B = 13) (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) (hc : Fintype.card (Charge D) ≤ 9)
    (hn : ∀ f : Face D, normal D f) : False := by
  have h := full_normal_budget D hz hinj hn
  have hc' : (Fintype.card (Charge D) : ℝ) ≤ 9 := by exact_mod_cast hc
  have hcpos : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelCost : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarMixedPriceInput.wheelCost]
  have hl := mul_le_mul_of_nonneg_right hc' hcpos
  rw [hB] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hl,DiskCovering.N23.Lower.Geometry.EarMixedPrice.wheel_budget_strict]

theorem b13_charge_eight_false (hB : D.B = 13) (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) (hc : Fintype.card (Charge D) ≤ 8) : False := by
  have h := actual_ear_budget D hz hinj
  have hc' : (Fintype.card (Charge D) : ℝ) ≤ 8 := by exact_mod_cast hc
  have hcpos : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarPriceInput.cost : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.EarPriceInput.cost]
  have hl := mul_le_mul_of_nonneg_right hc' hcpos
  rw [hB] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hl,DiskCovering.N23.Lower.Geometry.EarPrice.eight_budget_strict]

/-- The whole distinct-owner nine-shell single-deep class, including all
ear patterns, is excluded by the same original star and its true ports. -/
theorem b13_single_deep_nine_distinct_false (hB : D.B = 13)
    (hs : D.centralShell.card = 9) (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) : False := by
  have hcount : Fintype.card (Charge D) ≤ 9 := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm,hs]
      using charge_count D hz
  by_cases h8 : Fintype.card (Charge D) ≤ 8
  · exact b13_charge_eight_false D hB hz hinj h8
  have h9 : Fintype.card (Charge D) = 9 := by omega
  by_cases hn : Nonempty (NormalFace D)
  · by_cases hp : Nonempty (PatchFace D)
    · exact b13_mixed_nine_false D hB hz hinj hcount hn hp
    · apply b13_full_normal_nine_false D hB hz hinj hcount
      intro f
      by_contra hf
      exact hp ⟨⟨f,hf⟩⟩
  · let : IsEmpty (NormalFace D) := ⟨fun f => hn ⟨f⟩⟩
    have he : Fintype.card (Charge D) = 2*Fintype.card (PatchFace D) := by
      simp [Charge,Nat.mul_comm]
    omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.EarStar
