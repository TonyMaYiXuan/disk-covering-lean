module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsidePrice
public import DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget

@[expose] public section

/-! The original finite cap assignments for one fixed mixed-phase price.
Every analytic row is consumed on its full physical domain. -/

namespace DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideClosure
open Root (U gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideData DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsidePrice
open scoped BigOperators Classical
noncomputable section

theorem excludes (D : StrictVoronoiCover) (S : OriginStar D)
    (hz : ShellNeighbors D S) (E : D.B14Ear)
    (hs : D.centralShell.card=8) (hq : D.outsideCentral.card=0)
    (hfull : Fintype.card (Charge D S)=8)
    {c d : Charge D S} (hne : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d)
    (tag : Charge D S → Kind)
    (hn : count (retained D S d) tag .normal=3)
    (hp : count (retained D S d) tag .port=2)
    (hf : count (retained D S d) tag .far=1)
    (hv : count (retained D S d) tag .shared=1)
    (hshared : capCount (retained D S d) tag (isCap D S hz E) .shared=0)
    (hjbound : ((owners D S hz d) ∩ E.capIndices).card≤2)
    (hdemand : 1 ≤ (∑ a ∈ retained D S d,value 1 0 0 (tag a)
      (arcs E (chargeOwner D S hz a)))+2*(0*0)) : False := by
  have htotalR := cap_counts_sum D S hz E hs hq hne he tag
  rw [sum_kind] at htotalR
  have htotal : capCount (retained D S d) tag (isCap D S hz E) .normal+capCount (retained D S d) tag (isCap D S hz E) .port+capCount (retained D S d) tag (isCap D S hz E) .far+capCount (retained D S d) tag (isCap D S hz E) .shared=((owners D S hz d) ∩ E.capIndices).card := by exact_mod_cast htotalR
  have hNcap := cap_count_le (retained D S d) tag (isCap D S hz E) Kind.normal
  rw [hn] at hNcap
  have hNlo : (0 : ℝ) ≤ capCount (retained D S d) tag (isCap D S hz E) .normal := Nat.cast_nonneg _
  have hNhi : (capCount (retained D S d) tag (isCap D S hz E) .normal : ℝ) ≤ 3 := by exact_mod_cast hNcap
  have hPcap := cap_count_le (retained D S d) tag (isCap D S hz E) Kind.port
  rw [hp] at hPcap
  have hPlo : (0 : ℝ) ≤ capCount (retained D S d) tag (isCap D S hz E) .port := Nat.cast_nonneg _
  have hPhi : (capCount (retained D S d) tag (isCap D S hz E) .port : ℝ) ≤ 2 := by exact_mod_cast hPcap
  have hFcap := cap_count_le (retained D S d) tag (isCap D S hz E) Kind.far
  rw [hf] at hFcap
  have hFlo : (0 : ℝ) ≤ capCount (retained D S d) tag (isCap D S hz E) .far := Nat.cast_nonneg _
  have hFhi : (capCount (retained D S d) tag (isCap D S hz E) .far : ℝ) ≤ 1 := by exact_mod_cast hFcap
  have hScap := cap_count_le (retained D S d) tag (isCap D S hz E) Kind.shared
  rw [hv] at hScap
  have hSlo : (0 : ℝ) ≤ capCount (retained D S d) tag (isCap D S hz E) .shared := Nat.cast_nonneg _
  have hShi : (capCount (retained D S d) tag (isCap D S hz E) .shared : ℝ) ≤ 1 := by exact_mod_cast hScap
  have hsharedR : (capCount (retained D S d) tag (isCap D S hz E) .shared : ℝ)=0 := by exact_mod_cast hshared
  have hcases : ((owners D S hz d) ∩ E.capIndices).card=0 ∨ ((owners D S hz d) ∩ E.capIndices).card=1 ∨ ((owners D S hz d) ∩ E.capIndices).card=2 := by omega
  rcases hcases with hj | hj | hj
  · let lo : Kind → ℝ
      | .normal => N0Bound
      | .port => P0Bound
      | .far => far0Bound
      | .shared => shared0Bound
    let hi : Kind → ℝ
      | .normal => 0
      | .port => 0
      | .far => 0
      | .shared => 0
    have h0 : ∀ k,capCount (retained D S d) tag (isCap D S hz E) k < count (retained D S d) tag k →
        ∀ a∈physicalDomain U,value 1 0 0 k a+((8 / 5) : ℝ)*a ≤ lo k := by
      intro k hk a ha
      cases k with
      | normal =>
        have h := N0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | port =>
        have h := P0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | far =>
        have h := far0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | shared =>
        have h := shared0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
    have h1 : ∀ k,0 < capCount (retained D S d) tag (isCap D S hz E) k →
        ∀ a∈physicalDomain U,value 1 0 0 k a+((8 / 5) : ℝ)*
          DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm (((owners D S hz d) ∩ E.capIndices).card) a ≤ hi k := by
      intro k hk a ha
      cases k with
      | normal => omega
      | port => omega
      | far => omega
      | shared => omega
    have h := typed_budget_prices D S hz E hs hq hfull hne he tag lo hi
      (by norm_num : (0 : ℝ) ≤ (8 / 5)) hdemand h0 h1
    rw [sum_kind,hn,hp,hf,hv,hj] at h
    rw [hj] at htotalR
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at htotalR
    norm_num [lo,hi,unused,hj,gapCap,N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound] at h
    linarith only [h,htotalR,hsharedR,hNlo,hPlo,hFlo,hSlo,hNhi,hPhi,hFhi,hShi]
  · let lo : Kind → ℝ
      | .normal => N0Bound
      | .port => P0Bound
      | .far => far0Bound
      | .shared => shared0Bound
    let hi : Kind → ℝ
      | .normal => N1Bound
      | .port => P1Bound
      | .far => far1Bound
      | .shared => 0
    have h0 : ∀ k,capCount (retained D S d) tag (isCap D S hz E) k < count (retained D S d) tag k →
        ∀ a∈physicalDomain U,value 1 0 0 k a+((8 / 5) : ℝ)*a ≤ lo k := by
      intro k hk a ha
      cases k with
      | normal =>
        have h := N0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | port =>
        have h := P0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | far =>
        have h := far0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | shared =>
        have h := shared0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
    have h1 : ∀ k,0 < capCount (retained D S d) tag (isCap D S hz E) k →
        ∀ a∈physicalDomain U,value 1 0 0 k a+((8 / 5) : ℝ)*
          DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm (((owners D S hz d) ∩ E.capIndices).card) a ≤ hi k := by
      intro k hk a ha
      cases k with
      | normal =>
        have h := N1_bound ha
        norm_num only [value,farValue,sharedValue,hi,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,hj] at h ⊢
        exact h
      | port =>
        have h := P1_bound ha
        norm_num only [value,farValue,sharedValue,hi,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,hj] at h ⊢
        exact h
      | far =>
        have h := far1_bound ha
        norm_num only [value,farValue,sharedValue,hi,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,hj] at h ⊢
        exact h
      | shared => omega
    have h := typed_budget_prices D S hz E hs hq hfull hne he tag lo hi
      (by norm_num : (0 : ℝ) ≤ (8 / 5)) hdemand h0 h1
    rw [sum_kind,hn,hp,hf,hv,hj] at h
    rw [hj] at htotalR
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at htotalR
    norm_num [lo,hi,unused,hj,gapCap,N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound] at h
    linarith only [h,htotalR,hsharedR,hNlo,hPlo,hFlo,hSlo,hNhi,hPhi,hFhi,hShi]
  · let lo : Kind → ℝ
      | .normal => N0Bound
      | .port => P0Bound
      | .far => far0Bound
      | .shared => shared0Bound
    let hi : Kind → ℝ
      | .normal => N2Bound
      | .port => P2Bound
      | .far => far2Bound
      | .shared => 0
    have h0 : ∀ k,capCount (retained D S d) tag (isCap D S hz E) k < count (retained D S d) tag k →
        ∀ a∈physicalDomain U,value 1 0 0 k a+((8 / 5) : ℝ)*a ≤ lo k := by
      intro k hk a ha
      cases k with
      | normal =>
        have h := N0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | port =>
        have h := P0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | far =>
        have h := far0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
      | shared =>
        have h := shared0_bound ha
        norm_num only [value,farValue,sharedValue,lo] at h ⊢
        exact h
    have h1 : ∀ k,0 < capCount (retained D S d) tag (isCap D S hz E) k →
        ∀ a∈physicalDomain U,value 1 0 0 k a+((8 / 5) : ℝ)*
          DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm (((owners D S hz d) ∩ E.capIndices).card) a ≤ hi k := by
      intro k hk a ha
      cases k with
      | normal =>
        have h := N2_bound ha
        norm_num only [value,farValue,sharedValue,hi,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,hj] at h ⊢
        exact h
      | port =>
        have h := P2_bound ha
        norm_num only [value,farValue,sharedValue,hi,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,hj] at h ⊢
        exact h
      | far =>
        have h := far2_bound ha
        norm_num only [value,farValue,sharedValue,hi,DiskCovering.N23.Lower.Residual.R1.CappedDistinctBudget.resourceTerm,hj] at h ⊢
        exact h
      | shared => omega
    have h := typed_budget_prices D S hz E hs hq hfull hne he tag lo hi
      (by norm_num : (0 : ℝ) ≤ (8 / 5)) hdemand h0 h1
    rw [sum_kind,hn,hp,hf,hv,hj] at h
    rw [hj] at htotalR
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at htotalR
    norm_num [lo,hi,unused,hj,gapCap,N0Bound,P0Bound,far0Bound,shared0Bound,N1Bound,P1Bound,far1Bound,N2Bound,P2Bound,far2Bound] at h
    linarith only [h,htotalR,hsharedR,hNlo,hPlo,hFlo,hSlo,hNhi,hPhi,hFhi,hShi]

end
end DiskCovering.N23.Lower.Residual.R1.CappedMixed.Repeat61OutsideClosure
