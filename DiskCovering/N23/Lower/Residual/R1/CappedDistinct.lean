module

public import DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct6Price
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct7Price
public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Distinct8Price
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseSmall
public import DiskCovering.N23.Lower.Classification.R1SevenChargeExclusion

@[expose] public section

/-! The original six-, seven-, and eight-root capped stars with distinct
selected support owners. All numerical inputs are the supplied fixed
mixed-phase supporting lines; each cap endpoint uses its own footprint. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedDistinct
open Root (gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource DiskCovering.N23.Lower.Geometry.SharedEarPhase
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D) (E : D.B14Ear)

theorem face_counts (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) :
    Fintype.card (Charge D S)=8 ∧
      D.rootDegree+Fintype.card (PatchFace D S)=8 ∧
      Fintype.card (NormalFace D S)+2*Fintype.card (PatchFace D S)=8 := by
  have h := r1_charge_count_eq_eight D S hB hs hd hq
  exact ⟨h,r1_full_charge_degree_patch_identity D S hd h,(charge_card D S).symm.trans h⟩

include E in
theorem six_excludes (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) (hm : D.rootDegree=6)
    (hinj : Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hd))) : False := by
  let hz := single_deep_shell_neighbors D S hd
  obtain ⟨hc,hdegree,hcounts⟩ := face_counts D S hB hs hd hq
  have hn : Fintype.card (NormalFace D S)=4 := by omega
  have hp : Fintype.card (PatchFace D S)=2 := by omega
  have hdemand := uniform_exact_phase_demand D S hz (r1_all_patches_short D S hB hs hd hq)
    (arcs E) (arcs_physical E) (arcs_radial E)
    (by norm_num : (2/25 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
    (by nlinarith only [Real.pi_gt_three] : (2/25 : ℝ) ≤ Real.pi*(8/125))
  have hle := cap_number_le_two S E hz hq
  have hsum : (normalNumber S E hz : ℝ)+(portNumber S E hz : ℝ)=(capNumber S E hz : ℝ) := by
    exact_mod_cast (cap_number_eq S E hz hinj).symm
  have hNnonneg : (0 : ℝ) ≤ normalNumber S E hz := Nat.cast_nonneg _
  have hPnonneg : (0 : ℝ) ≤ portNumber S E hz := Nat.cast_nonneg _
  have hcases : capNumber S E hz=0 ∨ capNumber S E hz=1 ∨ capNumber S E hz=2 := by omega
  rcases hcases with hj | hj | hj
  · have h := DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.budget S E hz hq hinj (by norm_num : (0 : ℝ) ≤ 8/5) hdemand
      (fun a ha => CappedMixed.Distinct6Price.N0_bound ha)
      (fun a ha => CappedMixed.Distinct6Price.P0_bound ha)
      (fun a ha => by simpa only [resourceTerm,hj,ite_true] using CappedMixed.Distinct6Price.N0_bound ha)
      (fun a ha => by simpa only [resourceTerm,hj,ite_true] using CappedMixed.Distinct6Price.P0_bound ha)
    rw [hn,hp,hc,hB,hj] at h
    rw [hj] at hsum
    norm_num [gapCap,CappedMixed.Distinct6Data.N0Bound,CappedMixed.Distinct6Data.P0Bound] at h
  · have h := DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.budget S E hz hq hinj (by norm_num : (0 : ℝ) ≤ 8/5) hdemand
      (fun a ha => CappedMixed.Distinct6Price.N0_bound ha)
      (fun a ha => CappedMixed.Distinct6Price.P0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct6Price.N1_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct6Price.P1_bound ha)
    rw [hn,hp,hc,hB,hj] at h
    rw [hj] at hsum
    norm_num [gapCap,CappedMixed.Distinct6Data.N0Bound,CappedMixed.Distinct6Data.P0Bound,
      CappedMixed.Distinct6Data.N1Bound,CappedMixed.Distinct6Data.P1Bound] at h
    norm_num only [Nat.cast_one] at hsum
    linarith only [h,hsum,hNnonneg,hPnonneg]
  · have h := DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.budget S E hz hq hinj (by norm_num : (0 : ℝ) ≤ 8/5) hdemand
      (fun a ha => CappedMixed.Distinct6Price.N0_bound ha)
      (fun a ha => CappedMixed.Distinct6Price.P0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct6Price.N2_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct6Price.P2_bound ha)
    rw [hn,hp,hc,hB,hj] at h
    rw [hj] at hsum
    norm_num [gapCap,CappedMixed.Distinct6Data.N0Bound,CappedMixed.Distinct6Data.P0Bound,
      CappedMixed.Distinct6Data.N2Bound,CappedMixed.Distinct6Data.P2Bound] at h
    norm_num only [Nat.cast_ofNat] at hsum
    linarith only [h,hsum,hNnonneg,hPnonneg]

include E in
theorem eight_excludes (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) (hm : D.rootDegree=8)
    (hinj : Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hd))) : False := by
  let hz := single_deep_shell_neighbors D S hd
  obtain ⟨hc,hdegree,hcounts⟩ := face_counts D S hB hs hd hq
  have hn : Fintype.card (NormalFace D S)=8 := by omega
  have hp : Fintype.card (PatchFace D S)=0 := by omega
  have hdemand := exact_phase_demand D S hz (r1_all_patches_short D S hB hs hd hq)
    (arcs E) (arcs_physical E) (arcs_radial E)
    (by norm_num : (41/200 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
    (by norm_num : (0 : ℝ) < 9/100)
    (by nlinarith only [Real.pi_gt_three] : (41/200 : ℝ) ≤ Real.pi*(9/100))
    (by
      intro f
      have hpos := Fintype.card_pos_iff.mpr (show Nonempty (PatchFace D S) from ⟨f⟩)
      omega)
  have hle := cap_number_le_two S E hz hq
  have hnumbers := number_bounds S E hz
  have hPzero : portNumber S E hz=0 := by rw [hp] at hnumbers; omega
  have hN : normalNumber S E hz=capNumber S E hz := by
    have h := cap_number_eq S E hz hinj
    omega
  have hcases : capNumber S E hz=0 ∨ capNumber S E hz=1 ∨ capNumber S E hz=2 := by omega
  rcases hcases with hj | hj | hj
  · have h := normal_only_budget S E hz hq hinj hp (by norm_num : (0 : ℝ) ≤ 83/50) hdemand
      (fun a ha => CappedMixed.Distinct8Price.N0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct8Price.N0_bound ha)
    rw [hn,hc,hB,hN,hj] at h
    norm_num [gapCap,CappedMixed.Distinct8Data.N0Bound] at h
  · have h := normal_only_budget S E hz hq hinj hp (by norm_num : (0 : ℝ) ≤ 83/50) hdemand
      (fun a ha => CappedMixed.Distinct8Price.N0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct8Price.N1_bound ha)
    rw [hn,hc,hB,hN,hj] at h
    norm_num [gapCap,CappedMixed.Distinct8Data.N0Bound,CappedMixed.Distinct8Data.N1Bound] at h
  · have h := normal_only_budget S E hz hq hinj hp (by norm_num : (0 : ℝ) ≤ 83/50) hdemand
      (fun a ha => CappedMixed.Distinct8Price.N0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct8Price.N2_bound ha)
    rw [hn,hc,hB,hN,hj] at h
    norm_num [gapCap,CappedMixed.Distinct8Data.N0Bound,CappedMixed.Distinct8Data.N2Bound] at h

include E in
theorem seven_excludes (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) (hm : D.rootDegree=7)
    (hinj : Function.Injective (chargeOwner D S (single_deep_shell_neighbors D S hd))) : False := by
  let hz := single_deep_shell_neighbors D S hd
  obtain ⟨hc,hdegree,hcounts⟩ := face_counts D S hB hs hd hq
  have hn : Fintype.card (NormalFace D S)=6 := by omega
  have hp : Fintype.card (PatchFace D S)=1 := by omega
  have hp2 : Fintype.card (PatchFace D S × Fin 2)=2 := by
    simp only [Fintype.card_prod,Fintype.card_fin,hp,one_mul]
  have hshort := r1_all_patches_short D S hB hs hd hq
  have hdemand := uniform_exact_phase_demand D S hz hshort
    (arcs E) (arcs_physical E) (arcs_radial E)
    (by norm_num : (13/100 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
    (by nlinarith only [Real.pi_gt_three] : (13/100 : ℝ) ≤ Real.pi*(8/125))
  have hle := cap_number_le_two S E hz hq
  have hsum : (normalNumber S E hz : ℝ)+(portNumber S E hz : ℝ)=(capNumber S E hz : ℝ) := by
    exact_mod_cast (cap_number_eq S E hz hinj).symm
  have hNnonneg : (0 : ℝ) ≤ normalNumber S E hz := Nat.cast_nonneg _
  have hPnonneg : (0 : ℝ) ≤ portNumber S E hz := Nat.cast_nonneg _
  have hcases : capNumber S E hz=0 ∨ capNumber S E hz=1 ∨ capNumber S E hz=2 := by omega
  rcases hcases with hj | hj | hj
  · have h := DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.budget S E hz hq hinj (by norm_num : (0 : ℝ) ≤ 33/20) hdemand
      (fun a ha => CappedMixed.Distinct7Price.N0_bound ha)
      (fun a ha => CappedMixed.Distinct7Price.P0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct7Price.N0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct7Price.P0_bound ha)
    rw [hn,hp,hc,hB,hj] at h
    rw [hj] at hsum
    norm_num [gapCap,CappedMixed.Distinct7Data.N0Bound,CappedMixed.Distinct7Data.P0Bound] at h
  · have h := DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.budget S E hz hq hinj (by norm_num : (0 : ℝ) ≤ 33/20) hdemand
      (fun a ha => CappedMixed.Distinct7Price.N0_bound ha)
      (fun a ha => CappedMixed.Distinct7Price.P0_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct7Price.N1_bound ha)
      (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct7Price.P1_bound ha)
    rw [hn,hp,hc,hB,hj] at h
    rw [hj] at hsum
    norm_num [gapCap,CappedMixed.Distinct7Data.N0Bound,CappedMixed.Distinct7Data.P0Bound,
      CappedMixed.Distinct7Data.N1Bound,CappedMixed.Distinct7Data.P1Bound] at h
    norm_num only [Nat.cast_one] at hsum
    linarith only [h,hsum,hNnonneg,hPnonneg]
  · by_cases hport : portNumber S E hz ≤ 1
    · have h := DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.budget S E hz hq hinj (by norm_num : (0 : ℝ) ≤ 33/20) hdemand
        (fun a ha => CappedMixed.Distinct7Price.N0_bound ha)
        (fun a ha => CappedMixed.Distinct7Price.P0_bound ha)
        (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct7Price.N2_bound ha)
        (fun a ha => by simpa [resourceTerm,hj] using CappedMixed.Distinct7Price.P2_bound ha)
      have hport' : (portNumber S E hz : ℝ) ≤ 1 := by exact_mod_cast hport
      rw [hn,hp,hc,hB,hj] at h
      rw [hj] at hsum
      norm_num [gapCap,CappedMixed.Distinct7Data.N0Bound,CappedMixed.Distinct7Data.P0Bound,
        CappedMixed.Distinct7Data.N2Bound,CappedMixed.Distinct7Data.P2Bound] at h
      norm_num only [Nat.cast_ofNat] at hsum
      linarith only [h,hsum,hNnonneg,hPnonneg,hport']
    · have hnat := cap_number_eq S E hz hinj
      have hNzero : normalNumber S E hz=0 := by omega
      have hPtwo : portNumber S E hz=2 := by omega
      have hports : ∀ p : PatchFace D S × Fin 2,chargeOwner D S hz (.inr p) ∈ E.capIndices :=
        port_selected_of_full S E hz (hPtwo.trans hp2.symm)
      by_cases hsmall : ∀ p : PatchFace D S × Fin 2,
          arcs E (chargeOwner D S hz (.inr p)) ≤ 3/50
      · have hdsmall := exact_phase_demand D S hz hshort
          (arcs E) (arcs_physical E) (arcs_radial E)
          (by norm_num : (13/100 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
          (by norm_num : (0 : ℝ) < 9/100)
          (by nlinarith only [Real.pi_gt_three] : (13/100 : ℝ) ≤ Real.pi*(9/100))
          (by
            intro f
            have h0 := loss_small (arcs_physical E _) (hsmall (f,0))
            have h1 := loss_small (arcs_physical E _) (hsmall (f,1))
            linarith only [h0,h1])
        have h := port_only_cap_budget S E hz hq hinj hNzero hports
          (fun _ => (CappedMixed.Distinct7Data.P2smallBound : ℝ))
          (by norm_num : (0 : ℝ) ≤ 33/20) hdsmall
          (fun a ha => CappedMixed.Distinct7Price.N0_bound ha)
          (by
            intro p
            simpa only [resourceTerm,hj,show (2 : ℕ) ≠ 0 by omega,
              show (2 : ℕ) ≠ 1 by omega,ite_false] using
                CappedMixed.Distinct7Price.P2small_bound (arcs_physical E (chargeOwner D S hz (.inr p))))
        rw [hn,hc,hB,hj] at h
        norm_num [Finset.sum_const,Finset.card_univ,hp2,nsmul_eq_mul,gapCap,
          CappedMixed.Distinct7Data.N0Bound,CappedMixed.Distinct7Data.P2smallBound] at h
      · push Not at hsmall
        obtain ⟨q,hqbig⟩ := hsmall
        let cost : PatchFace D S × Fin 2 → ℝ := fun p =>
          if p=q then CappedMixed.Distinct7Data.P2largeBound else CappedMixed.Distinct7Data.P2Bound
        have h := port_only_cap_budget S E hz hq hinj hNzero hports cost
          (by norm_num : (0 : ℝ) ≤ 33/20) hdemand
          (fun a ha => CappedMixed.Distinct7Price.N0_bound ha)
          (by
            intro p
            by_cases hpq : p=q
            · subst p
              simpa [cost,resourceTerm,hj] using
                CappedMixed.Distinct7Price.P2large_bound
                  (arcs_physical E (chargeOwner D S hz (.inr q))) hqbig.le
            · simpa [cost,resourceTerm,hj,hpq] using
                CappedMixed.Distinct7Price.P2_bound
                  (arcs_physical E (chargeOwner D S hz (.inr p))))
        have he : ((Finset.univ : Finset (PatchFace D S × Fin 2)).filter (fun p => p=q))={q} := by
          ext p
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        have hcost : (∑ p : PatchFace D S × Fin 2,cost p)=
            (CappedMixed.Distinct7Data.P2Bound : ℝ)+CappedMixed.Distinct7Data.P2largeBound := by
          dsimp only [cost]
          rw [binary_sum,he,Finset.card_singleton,hp2]
          push_cast
          ring
        rw [hcost,hn,hc,hB,hj] at h
        norm_num [gapCap,CappedMixed.Distinct7Data.N0Bound,CappedMixed.Distinct7Data.P2Bound,
          CappedMixed.Distinct7Data.P2largeBound] at h

end
end DiskCovering.N23.Lower.Residual.R1.CappedDistinct
