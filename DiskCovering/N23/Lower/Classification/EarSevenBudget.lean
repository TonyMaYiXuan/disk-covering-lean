module

public import DiskCovering.N23.Lower.Classification.OriginEarPorts
public import DiskCovering.N23.Lower.Geometry.EarSevenPrice
public import DiskCovering.N23.Lower.Geometry.EarNoPatchPairPrice

@[expose] public section

/-! Honest B14 seven-shell reduction. The exact scalar gates exclude
zero, one and three patch faces and exclude two nonadjacent patch faces.
The remaining output names two adjacent actual patch faces at a degree
five origin star; it is not declared an impossible branch. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover) (S : OriginStar D)

def patchAdjacent : Prop := ∃ f g : PatchFace D S, (spokeSystem D S).graph.Adj f.val g.val
def noPatchPairs : Prop := ∀ p : Port D S, ¬normal D S p.1 → normal D S (mate D S p).1
def patchEnds (f : Face D S) : Finset (Fin 2) :=
  Finset.univ.filter (fun j => ¬normal D S (mate D S (f,j)).1)

theorem noPatchPairs_of_not_adjacent (h : ¬patchAdjacent D S) : noPatchPairs D S := by
  intro p hp
  by_contra hm
  exact h ⟨⟨p.1,hp⟩,⟨(mate D S p).1,hm⟩,
    (spokeSystem_adj D S _ _).mpr ⟨p.2,rfl⟩⟩

theorem mate_face_injective (f : Face D S) : Function.Injective (fun j : Fin 2 => (mate D S (f,j)).1) := by
  intro j k he
  have hh := (spokeSystem D S).other_injective f he
  exact endpoint_injective D S f (congrArg Subtype.val hh)

theorem patch_equal_of_card_le_one (hp : Fintype.card (PatchFace D S) ≤ 1)
    (f g : PatchFace D S) : f = g := by
  have hh : (Finset.univ : Finset (PatchFace D S)).card ≤ 1 := by simpa using hp
  exact Finset.card_le_one.mp hh f (Finset.mem_univ f) g (Finset.mem_univ g)

theorem noPatchPairs_of_card_le_one (hp : Fintype.card (PatchFace D S) ≤ 1) :
    noPatchPairs D S := by
  intro p hf
  by_contra hg
  have he := patch_equal_of_card_le_one D S hp ⟨(mate D S p).1,hg⟩ ⟨p.1,hf⟩
  exact mate_face_ne D S p (congrArg Subtype.val he)

theorem patchEnds_card_le_one (hp : Fintype.card (PatchFace D S) ≤ 1) (f : Face D S) :
    (patchEnds D S f).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have he := patch_equal_of_card_le_one D S hp
    ⟨(mate D S (f,j)).1,(Finset.mem_filter.mp hj).2⟩
    ⟨(mate D S (f,k)).1,(Finset.mem_filter.mp hk).2⟩
  exact mate_face_injective D S f (congrArg Subtype.val he)

theorem normal_patch_four : 4 ≤ Fintype.card (NormalFace D S)+Fintype.card (PatchFace D S) := by
  have hd := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four D.normalizedCover
    D.prepared.private_points S.site (mem_interiorSites.mp S.interior)
  have hc := incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp S.interior)
  have hs := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hs
  change Fintype.card (Face D S) = _ at hc
  omega

theorem charge_card : Fintype.card (Charge D S) =
    Fintype.card (NormalFace D S)+2*Fintype.card (PatchFace D S) := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]

def envelopeValue (hz : ShellNeighbors D S) (η : ℝ) (f : Face D S) : ℝ :=
  if normal D S f then pricedEnvelope .E U η (portArc D S hz (f,0)) else
    ∑ j : Fin 2, pricedEnvelope .J U η (pairedArc D S hz (f,j))/2

theorem envelope_capacity (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) (f : Face D S) :
    edgeView D S f ≤ envelopeValue D S hz η f+η*edgePhase D S f := by
  by_cases hn : normal D S f
  · have h := normal_capacity D S ⟨f,hn⟩
    have he := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
      (D.physical_arc (D.supportOwner (normalIndex D S f hn))) hη (edgePhase_mem D S f)
    simp only [envelopeValue,ite_eq_left hn,normal_portArc D S hz f hn 0]
    linarith only [h,he]
  · have h := paired_patch_capacity D S hz f
    have h₀ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J
      (pairedArc_mem D S hz (f,0)) hη (edgePhase_mem D S f)
    have h₁ := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .J
      (pairedArc_mem D S hz (f,1)) hη (edgePhase_mem D S f)
    simp only [envelopeValue,ite_eq_right hn,Fin.sum_univ_two]
    linarith only [h,h₀,h₁]

theorem envelope_demand (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    1 ≤ (∑ f : Face D S,envelopeValue D S hz η f)+2*η := by
  have h := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Face D S))) =>
    envelope_capacity D S hz hη f)
  have hd := edgeView_demand D S hz
  have hb := mul_le_mul_of_nonneg_left (edgePhase_budget D S) hη.1
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith only [hd,h,hb]

theorem port_cost_sum (hz : ShellNeighbors D S) (line : ℝ → ℝ) :
    (∑ f : Face D S, if normal D S f then line (portArc D S hz (f,0)) else
      ∑ j : Fin 2, line (portArc D S hz (f,j))) =
      ∑ c : Charge D S, line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)) := by
  rw [sum_faces,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro f _
    simp only [ite_eq_left f.property,normal_portArc D S hz f.val f.property 0,chargeOwner,chargeEdge]
  · apply Finset.sum_congr rfl
    intro f _
    simp only [ite_eq_right f.property,portArc,chargeOwner,chargeEdge]

theorem no_pair_actual_budget (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner) {η c q δ : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) (hq : 0 ≤ q) (hnop : noPatchPairs D S)
    (hpoint : ∀ f : Face D S, normal D S f →
      pricedEnvelope .E U η (portArc D S hz (f,0))+
        (∑ j ∈ patchEnds D S f, pricedEnvelope .J U η
          (max (portArc D S hz (f,0)) (portArc D S hz (mate D S (f,j))))/2) ≤
      c+q*((gapCap : ℝ)-portArc D S hz (f,0))+
        (∑ j ∈ patchEnds D S f, (c+q*((gapCap : ℝ)-portArc D S hz (mate D S (f,j)))))-
        ((patchEnds D S f).card : ℝ)*δ) :
    1 ≤ (Fintype.card (Charge D S) : ℝ)*c+q*((D.B : ℝ)*(gapCap : ℝ)-1)+2*η-
      2*(Fintype.card (PatchFace D S) : ℝ)*δ := by
  let value : Port D S → ℝ := fun p => pricedEnvelope .J U η (pairedArc D S hz p)/2
  let nv : Face D S → ℝ := fun f => pricedEnvelope .E U η (portArc D S hz (f,0))
  let line : ℝ → ℝ := fun a => c+q*((gapCap : ℝ)-a)
  have hsym (p : Port D S) : value (mate D S p) = value p := by
    dsimp only [value,pairedArc]
    rw [mate_involutive D S p,max_comm]
  have hgroup (f : Face D S) (hf : normal D S f) :
      nv f+(∑ j : Fin 2, if ¬normal D S (mate D S (f,j)).1 then value (f,j) else 0) ≤
      line (portArc D S hz (f,0))+(∑ j : Fin 2,
        if ¬normal D S (mate D S (f,j)).1 then line (portArc D S hz (mate D S (f,j))) else 0)-
        ((patchEnds D S f).card : ℝ)*δ := by
    simpa only [patchEnds,Finset.sum_filter,Finset.sum_div,nv,line,value,pairedArc,
      normal_portArc_shared D S hz f hf] using hpoint f hf
  have hb := DiskCovering.N23.Lower.Geometry.EarNoPatchPairPrice.budget (mate D S) (mate_involutive D S)
    (normal D S) value nv (fun f => line (portArc D S hz (f,0)))
    (fun p => line (portArc D S hz p)) δ hsym hnop hgroup
  change (∑ f : Face D S,envelopeValue D S hz η f) ≤ _ at hb
  rw [port_cost_sum D S hz line] at hb
  have hp := mul_le_mul_of_nonneg_left (charged_deficit D S hz hinj) hq
  have hc : (∑ a : Charge D S,line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz a))) ≤
      (Fintype.card (Charge D S) : ℝ)*c+q*((D.B : ℝ)*(gapCap : ℝ)-1) := by
    dsimp only [line]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
    linarith only [hp]
  have hd := envelope_demand D S hz hη
  linarith only [hb,hc,hd]

theorem b14_support_injective (hB : D.B=14) (hs : D.centralShell.card=7) :
    Function.Injective D.supportOwner := by
  let C := D.centralAngularCycle
  have hl : C.cycle.length=7 := D.centralAngularCycle_length.trans hs
  have hone := C.b14_seven_distinct hB hl
  have hK : C.cycle.length=C.K := by
    rw [← C.multiplicity_sum]
    simp [hone]
  have hinj := C.owners_injective_of_equal_count hK
  intro i j hij
  apply hinj
  simpa only [C,D.centralAngularCycle_support] using hij

theorem zero_or_one_patch_budget (hz : ShellNeighbors D S) (hinj : Function.Injective D.supportOwner)
    (hp : Fintype.card (PatchFace D S) ≤ 1) :
    1 ≤ (Fintype.card (Charge D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1 : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1 : ℝ)-
      2*(Fintype.card (PatchFace D S) : ℝ)*DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1 := by
  apply no_pair_actual_budget D S hz hinj
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1])
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1]) (noPatchPairs_of_card_le_one D S hp)
  intro f hf
  have h := DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal_ends1 (portArc_mem D S hz (f,0))
    (fun j => portArc D S hz (mate D S (f,j))) (fun j => portArc_mem D S hz _)
    (patchEnds D S f) (patchEnds_card_le_one D S hp f)
  simpa only [DiskCovering.N23.Lower.Geometry.EarSevenPrice.E1,DiskCovering.N23.Lower.Geometry.EarSevenPrice.J1,
    DiskCovering.N23.Lower.Geometry.EarSevenPrice.line1,Finset.sum_div] using h

theorem two_nonadjacent_patch_budget (hz : ShellNeighbors D S) (hinj : Function.Injective D.supportOwner)
    (hnop : noPatchPairs D S) :
    1 ≤ (Fintype.card (Charge D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost2 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price2 : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta2 : ℝ)-
      2*(Fintype.card (PatchFace D S) : ℝ)*DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta2 := by
  apply no_pair_actual_budget D S hz hinj
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta2])
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price2]) hnop
  intro f hf
  have h := DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal_ends2 (portArc_mem D S hz (f,0))
    (fun j => portArc D S hz (mate D S (f,j))) (fun j => portArc_mem D S hz _)
    (patchEnds D S f)
  simpa only [DiskCovering.N23.Lower.Geometry.EarSevenPrice.E2,DiskCovering.N23.Lower.Geometry.EarSevenPrice.J2,
    DiskCovering.N23.Lower.Geometry.EarSevenPrice.line2,Finset.sum_div] using h

def coarseCost (hz : ShellNeighbors D S) (c : Charge D S) : ℝ :=
  (match c with
    | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
    | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))

theorem coarse_priced_demand (hz : ShellNeighbors D S) :
    1 ≤ ∑ c : Charge D S,coarseCost D S hz c := by
  have hn (f : NormalFace D S) : edgeView D S f.val ≤ coarseCost D S hz (.inl f) :=
    (normal_capacity D S f).trans
      (DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal3_bound (D.physical_arc _) (edgePhase_mem D S f.val))
  have hp (f : PatchFace D S) : edgeView D S f.val ≤
      ∑ j : Fin 2,coarseCost D S hz (.inr (f,j)) := by
    have h := patch_capacity D S hz f
    have h₀ := DiskCovering.N23.Lower.Geometry.EarSevenPrice.patch3_bound
      (D.physical_arc (D.supportOwner (portEdge D S hz f.val 0))) (edgePhase_mem D S f.val)
    have h₁ := DiskCovering.N23.Lower.Geometry.EarSevenPrice.patch3_bound
      (D.physical_arc (D.supportOwner (portEdge D S hz f.val 1))) (edgePhase_mem D S f.val)
    simp only [Fin.sum_univ_two,coarseCost,chargeOwner,chargeEdge]
    linarith only [h,h₀,h₁]
  have hN := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D S))) => hn f)
  have hP := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D S))) => hp f)
  have hd := edgeView_demand D S hz
  rw [sum_faces] at hd
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  linarith only [hd,hN,hP]

theorem coarse_actual_budget (hz : ShellNeighbors D S) (hinj : Function.Injective D.supportOwner) :
    1 ≤ (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1) := by
  have h := coarse_priced_demand D S hz
  have hp := mul_le_mul_of_nonneg_left (charged_deficit D S hz hinj)
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3] : (0 : ℝ) ≤ (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ))
  simp only [coarseCost,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hconst : (∑ c : Charge D S,match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)) =
      (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hconst] at h
  linarith only [h,hp]

theorem six_charge_false (hB : D.B=14) (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner) (hc : Fintype.card (Charge D S) ≤ 6) : False := by
  have h := coarse_actual_budget D S hz hinj
  have he := charge_card D S
  have hc' : (Fintype.card (NormalFace D S) : ℝ)+2*(Fintype.card (PatchFace D S) : ℝ) ≤ 6 := by
    exact_mod_cast (show Fintype.card (NormalFace D S)+2*Fintype.card (PatchFace D S) ≤ 6 by omega)
  have hp : (0 : ℝ) ≤ (Fintype.card (PatchFace D S) : ℝ) := by positivity
  rw [hB] at h
  norm_num only [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap] at h
  linarith only [h,hc',hp]

/-- The only seven-shell origin star without a deep neighbor that this
analytic reduction leaves has degree five and two adjacent patch faces.
The adjacency is in the true original face/spoke graph. -/
theorem b14_seven_shell_no_deep_neighbor_residual (hB : D.B=14)
    (hs : D.centralShell.card=7) (hz : ShellNeighbors D S) :
    Fintype.card (NormalFace D S)=3 ∧ Fintype.card (PatchFace D S)=2 ∧
      patchAdjacent D S := by
  have hinj := b14_support_injective D hB hs
  have hc : Fintype.card (Charge D S) ≤ 7 := by
    simpa only [charge_card D S,hs] using charge_count D S hz
  have h7 : Fintype.card (Charge D S)=7 := by
    by_contra hn
    exact six_charge_false D S hB hz hinj (by omega)
  have he := charge_card D S
  have hd := normal_patch_four D S
  have hp : Fintype.card (PatchFace D S) ≤ 3 := by omega
  have hp2 : Fintype.card (PatchFace D S)=2 := by
    by_contra hnot
    have hcase : Fintype.card (PatchFace D S)=0 ∨ Fintype.card (PatchFace D S)=1 ∨
        Fintype.card (PatchFace D S)=3 := by omega
    rcases hcase with h0 | h1 | h3
    · have h := zero_or_one_patch_budget D S hz hinj (by omega)
      rw [h7,h0,hB] at h
      norm_num only [Nat.cast_ofNat,zero_mul,sub_zero] at h
      linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.no_patch_budget]
    · have h := zero_or_one_patch_budget D S hz hinj (by omega)
      rw [h7,h1,hB] at h
      norm_num only [Nat.cast_ofNat,mul_one] at h
      linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.one_patch_budget]
    · have hn : Fintype.card (NormalFace D S)=1 := by omega
      have h := coarse_actual_budget D S hz hinj
      rw [hn,h3,hB] at h
      norm_num only [Nat.cast_ofNat,one_mul] at h
      linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.three_patch_budget]
  refine ⟨by omega,hp2,?_⟩
  by_contra hnot
  have h := two_nonadjacent_patch_budget D S hz hinj (noPatchPairs_of_not_adjacent D S hnot)
  rw [h7,hp2,hB] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.two_patch_budget]

theorem b14_seven_origin_residual (hB : D.B=14) (hs : D.centralShell.card=7) :
    (∃ y ∈ D.centralDeep,VoronoiAdjacent D.center S.site y) ∨
      (∃ _hz : ShellNeighbors D S,
        Fintype.card (NormalFace D S)=3 ∧ Fintype.card (PatchFace D S)=2 ∧ patchAdjacent D S) := by
  by_cases hn : ∃ y ∈ D.centralDeep,VoronoiAdjacent D.center S.site y
  · exact Or.inl hn
  · right
    have hz : ShellNeighbors D S := by
      intro a ha
      have hQ := block_deep_neighbors D.centralRoot (deep_bypass D.normalizedCover)
        S.central_mem S.not_shell ha
      refine Finset.mem_inter.mpr ⟨hQ,?_⟩
      by_contra hshell
      exact hn ⟨a,Finset.mem_sdiff.mpr ⟨hQ,hshell⟩,ha⟩
    exact ⟨hz,b14_seven_shell_no_deep_neighbor_residual D S hB hs hz⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
