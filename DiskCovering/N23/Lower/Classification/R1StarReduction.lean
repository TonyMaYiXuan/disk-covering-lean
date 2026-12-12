module

public import DiskCovering.N23.Lower.Classification.EarAdjacentBudget

@[expose] public section

/-! A continuous reduction of the general B14 eight-shell single-deep
branch. It uses actual selected owners only, and leaves collisions and
the complete eight-charge family explicit. No regularity of the outer
ring, no fixed deep degree, and no fan-cap hypothesis are assumed. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem selected_no_pair_budget (hz : ShellNeighbors D S)
    (hinj : Function.Injective (chargeOwner D S hz)) {η c q δ : ℝ}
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
  have hp := mul_le_mul_of_nonneg_left (charged_deficit_selected D S hz hinj) hq
  have hc : (∑ a : Charge D S,line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz a))) ≤
      (Fintype.card (Charge D S) : ℝ)*c+q*((D.B : ℝ)*(gapCap : ℝ)-1) := by
    dsimp only [line]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
    linarith only [hp]
  have hd := envelope_demand D S hz hη
  linarith only [hb,hc,hd]

theorem selected_zero_or_one_budget (hz : ShellNeighbors D S) (hinj : Function.Injective (chargeOwner D S hz))
    (hp : Fintype.card (PatchFace D S) ≤ 1) :
    1 ≤ (Fintype.card (Charge D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost1 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1 : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1 : ℝ)-
      2*(Fintype.card (PatchFace D S) : ℝ)*DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta1 := by
  apply selected_no_pair_budget D S hz hinj
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta1])
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price1]) (noPatchPairs_of_card_le_one D S hp)
  intro f hf
  have h := DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal_ends1 (portArc_mem D S hz (f,0))
    (fun j => portArc D S hz (mate D S (f,j))) (fun j => portArc_mem D S hz _)
    (patchEnds D S f) (patchEnds_card_le_one D S hp f)
  simpa only [DiskCovering.N23.Lower.Geometry.EarSevenPrice.E1,DiskCovering.N23.Lower.Geometry.EarSevenPrice.J1,
    DiskCovering.N23.Lower.Geometry.EarSevenPrice.line1,Finset.sum_div] using h

theorem selected_two_nonadjacent_budget (hz : ShellNeighbors D S) (hinj : Function.Injective (chargeOwner D S hz))
    (hnop : noPatchPairs D S) :
    1 ≤ (Fintype.card (Charge D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.cost2 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price2 : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta2 : ℝ)-
      2*(Fintype.card (PatchFace D S) : ℝ)*DiskCovering.N23.Lower.Geometry.EarSevenPrice.delta2 := by
  apply selected_no_pair_budget D S hz hinj
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.eta2])
    (by norm_num [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price2]) hnop
  intro f hf
  have h := DiskCovering.N23.Lower.Geometry.EarSevenPrice.normal_ends2 (portArc_mem D S hz (f,0))
    (fun j => portArc D S hz (mate D S (f,j))) (fun j => portArc_mem D S hz _)
    (patchEnds D S f)
  simpa only [DiskCovering.N23.Lower.Geometry.EarSevenPrice.E2,DiskCovering.N23.Lower.Geometry.EarSevenPrice.J2,
    DiskCovering.N23.Lower.Geometry.EarSevenPrice.line2,Finset.sum_div] using h

theorem selected_coarse_budget (hz : ShellNeighbors D S) (hinj : Function.Injective (chargeOwner D S hz)) :
    1 ≤ (Fintype.card (NormalFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1) := by
  have h := coarse_priced_demand D S hz
  have hp := mul_le_mul_of_nonneg_left (charged_deficit_selected D S hz hinj)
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
  change 1 ≤ (∑ c : Charge D S,match c with
      | .inl _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3 : ℝ)
      | .inr _ => (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3 : ℝ))+
      (DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3 : ℝ)*
        ∑ c : Charge D S,((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)) at h
  rw [hconst] at h
  linarith only [h,hp]

theorem selected_six_charge_false (hB : D.B=14) (hz : ShellNeighbors D S)
    (hinj : Function.Injective (chargeOwner D S hz)) (hc : Fintype.card (Charge D S) ≤ 6) : False := by
  have h := selected_coarse_budget D S hz hinj
  have he := charge_card D S
  have hc' : (Fintype.card (NormalFace D S) : ℝ)+2*(Fintype.card (PatchFace D S) : ℝ) ≤ 6 := by
    exact_mod_cast (show Fintype.card (NormalFace D S)+2*Fintype.card (PatchFace D S) ≤ 6 by omega)
  have hp : (0 : ℝ) ≤ (Fintype.card (PatchFace D S) : ℝ) := by positivity
  rw [hB] at h
  norm_num only [DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,
    DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap] at h
  linarith only [h,hc',hp]

/-- The seven-charge exclusion only needs injectivity of the owners
that were actually selected by the origin star. -/
theorem selected_seven_charge_false (hB : D.B=14) (hz : ShellNeighbors D S)
    (hinj : Function.Injective (chargeOwner D S hz))
    (hc : Fintype.card (Charge D S)≤7) : False := by
  have h7 : Fintype.card (Charge D S)=7 := by
    by_contra hn
    exact selected_six_charge_false D S hB hz hinj (by omega)
  have he := charge_card D S
  have hd := normal_patch_four D S
  have hp : Fintype.card (PatchFace D S)≤3 := by omega
  have hp2 : Fintype.card (PatchFace D S)=2 := by
    by_contra hnot
    have hcase : Fintype.card (PatchFace D S)=0 ∨ Fintype.card (PatchFace D S)=1 ∨
        Fintype.card (PatchFace D S)=3 := by omega
    rcases hcase with h0 | h1 | h3
    · have h := selected_zero_or_one_budget D S hz hinj (by omega)
      rw [h7,h0,hB] at h
      norm_num only [Nat.cast_ofNat,zero_mul,sub_zero] at h
      linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.no_patch_budget]
    · have h := selected_zero_or_one_budget D S hz hinj (by omega)
      rw [h7,h1,hB] at h
      norm_num only [Nat.cast_ofNat,mul_one] at h
      linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.one_patch_budget]
    · have hn : Fintype.card (NormalFace D S)=1 := by omega
      have h := selected_coarse_budget D S hz hinj
      rw [hn,h3,hB] at h
      norm_num only [Nat.cast_ofNat,one_mul] at h
      linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.three_patch_budget]
  have hn : Fintype.card (NormalFace D S)=3 := by omega
  by_cases hadj : patchAdjacent D S
  · obtain ⟨C⟩ := adjacentCycle_exists D S hn hp2 hadj
    exact C.impossible_selected hz hB hinj
  · have h := selected_two_nonadjacent_budget D S hz hinj (noPatchPairs_of_not_adjacent D S hadj)
    rw [h7,hp2,hB] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,DiskCovering.N23.Lower.Geometry.EarSevenPrice.two_patch_budget]

theorem single_deep_shell_neighbors (hz : D.centralDeep.card=1) : ShellNeighbors D S := by
  intro a ha
  have hQ := block_deep_neighbors D.centralRoot (deep_bypass D.normalizedCover)
    S.central_mem S.not_shell ha
  refine Finset.mem_inter.mpr ⟨hQ,?_⟩
  by_contra hshell
  have had : a∈D.centralDeep := Finset.mem_sdiff.mpr ⟨hQ,hshell⟩
  have he : a=S.site := Finset.card_le_one.mp (by omega : D.centralDeep.card≤1)
    a had S.site S.central_deep
  exact ha.1 he.symm

theorem r1_degree_bounds (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1) :
    4≤Fintype.card (Face D S) ∧ Fintype.card (Face D S)≤8 := by
  have hc := charge_count D S (single_deep_shell_neighbors D S hz)
  have hd := normal_patch_four D S
  have he := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at he
  rw [hs] at hc
  omega

/-- A nontrivial exclusion, valid over the entire continuous configuration
domain: a distinct-owner star must spend all eight boundary-edge charges. -/
theorem r1_selected_full (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1)
    (hinj : Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hz))) :
    Fintype.card (Charge D S)=8 := by
  have hc := charge_count D S (single_deep_shell_neighbors D S hz)
  have he := charge_card D S
  rw [hs] at hc
  by_contra hn
  exact selected_seven_charge_false D S hB (single_deep_shell_neighbors D S hz) hinj (by omega)

/-- The only alternatives are eight actual charges or an actual collision
of selected physical owners. Equality of two owner labels is not replaced
by two independently movable outer points. -/
theorem r1_full_or_selected_collision (hB : D.B=14) (hs : D.centralShell.card=8)
    (hz : D.centralDeep.card=1) :
    Fintype.card (Charge D S)=8 ∨
      ∃ c d : Charge D S,c≠d ∧
        chargeOwner D S (single_deep_shell_neighbors D S hz) c=
        chargeOwner D S (single_deep_shell_neighbors D S hz) d := by
  by_cases hi : Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hz))
  · exact Or.inl (r1_selected_full D S hB hs hz hi)
  · right
    simp only [Function.Injective] at hi
    push Not at hi
    obtain ⟨c,d,he,hn⟩ := hi
    exact ⟨c,d,hn,he⟩

theorem r1_degree_patch_pairs (hfull : Fintype.card (Charge D S)=8) :
    (Fintype.card (Face D S)=8 ∧ Fintype.card (PatchFace D S)=0) ∨
    (Fintype.card (Face D S)=7 ∧ Fintype.card (PatchFace D S)=1) ∨
    (Fintype.card (Face D S)=6 ∧ Fintype.card (PatchFace D S)=2) ∨
    (Fintype.card (Face D S)=5 ∧ Fintype.card (PatchFace D S)=3) ∨
    (Fintype.card (Face D S)=4 ∧ Fintype.card (PatchFace D S)=4) := by
  have hd := normal_patch_four D S
  have he := charge_card D S
  have hc := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hc
  omega

/-- Equality in the charge count accounts for every original rim edge.
This is a bijection of actual edges, not merely an equality of numbers. -/
theorem r1_chargeEdge_bijective (hs : D.centralShell.card=8) (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=8) : Function.Bijective (chargeEdge D S hz) := by
  have hi := chargeEdge_injective D S hz
  refine ⟨hi,?_⟩
  have himage : (Finset.univ.image (chargeEdge D S hz) : Finset (Fin D.centralBoundary.size))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Finset.card_univ,
      Fintype.card_fin,D.centralBoundary_size,hs,hfull]
  intro i
  have hm : i∈Finset.univ.image (chargeEdge D S hz) := by rw [himage]; exact Finset.mem_univ i
  obtain ⟨c,_,he⟩ := Finset.mem_image.mp hm
  exact ⟨c,he⟩

theorem r1_full_support_of_selected (hs : D.centralShell.card=8) (hz : ShellNeighbors D S)
    (hfull : Fintype.card (Charge D S)=8)
    (hinj : Function.Injective (chargeOwner D S hz)) : Function.Injective D.supportOwner := by
  intro i j he
  obtain ⟨c,rfl⟩ := (r1_chargeEdge_bijective D S hs hz hfull).2 i
  obtain ⟨d,rfl⟩ := (r1_chargeEdge_bijective D S hs hz hfull).2 j
  exact congrArg (chargeEdge D S hz) (hinj he)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
