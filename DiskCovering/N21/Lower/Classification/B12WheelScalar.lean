module

public import DiskCovering.N21.Lower.Classification.B13WheelEnvelope
public import DiskCovering.N21.Lower.Classification.B13EnvelopeData

@[expose] public section

/-! The B12 complete eight-spoke wheel is excluded at the same exact
fixed price 1/8 used for the B13 outer cap. This avoids introducing an
unchecked radius-dependent optimizer price.
-/

namespace DiskCovering.N21.Lower.Classification.B12WheelScalar

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.Capacity
open DiskCovering.N21.Lower.Classification.B13WheelEnvelope

theorem envelope_eq_closed {a : ℝ}
    (ha : a ∈ Set.Icc 0 (Real.arcsin U/Real.pi)) :
    envelope a = DiskCovering.N21.Lower.Classification.B13EnvelopePoint.closedValue a := by
  have hp : DiskCovering.N21.Lower.Classification.B13WheelEnvelope.phase (ownerDistance a) =
      DiskCovering.N21.Lower.Classification.B13EnvelopePoint.phase a := by
    norm_num [DiskCovering.N21.Lower.Classification.B13WheelEnvelope.phase,Energy.SupportCapacity.phaseCos,
      DiskCovering.N21.Lower.Classification.B13WheelEnvelope.eta,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.phase,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.R,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.eta]
  rw [envelope_closed ha,hp]
  norm_num [DiskCovering.N21.Lower.Classification.B13EnvelopePoint.closedValue,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.cosine,
    DiskCovering.N21.Lower.Classification.B13EnvelopePoint.discriminant,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.R,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.eta]

theorem envelope_sum_bound {n : ℕ} (a : Fin n → ℝ) (a₀ : ℝ)
    (h₀ : a₀ ∈ interior (Set.Icc 0 (Real.arcsin U/Real.pi)))
    (ha : ∀ i, a i ∈ Set.Icc 0 (Real.arcsin U/Real.pi))
    (hs : (n : ℝ)*a₀ ≤ ∑ i, a i) :
    (∑ i, envelope (a i)) ≤ (n : ℝ)*envelope a₀ := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => envelope_tangent h₀ (ha i))
  have hslope := envelope_first_nonpositive h₀
  have hm := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hs)
  have hpoly :
      (∑ i : Fin n, (envelope a₀+envelopeFirst a₀*(a i-a₀))) =
        (n : ℝ)*envelope a₀+envelopeFirst a₀*((∑ i, a i)-(n : ℝ)*a₀) := by
    simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hpoly] at hsum
  linarith

theorem exclude_resources (a u : Fin 8 → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 (Real.arcsin U/Real.pi))
    (hu : ∀ i, u i ∈ Set.Icc 0 (1/2))
    (harc : 1-4*(B13EnvelopePoint.Data.A : ℝ) ≤ ∑ i, a i)
    (hchord : (∑ i, u i) ≤ 2)
    (hcover : 1 ≤ ∑ i, Energy.SupportCapacity.E U (a i) (u i)) : False := by
  have hmean : (8 : ℝ)*(B13EnvelopePoint.Data.b12 : ℝ) ≤ ∑ i, a i := by
    have he : (8 : ℝ)*(B13EnvelopePoint.Data.b12 : ℝ) =
        1-4*(B13EnvelopePoint.Data.A : ℝ) := by
      norm_num [B13EnvelopePoint.Data.b12,B13EnvelopePoint.Data.A]
    rwa [he]
  have hsum := envelope_sum_bound a (B13EnvelopePoint.Data.b12 : ℝ)
    B13EnvelopePoint.Data.b12_interior ha hmean
  norm_num at hsum
  have hpoint := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => E_le_envelope (ha i) (hu i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hpoint
  have heta : (0 : ℝ) ≤ eta := by norm_num [eta]
  have hchord' := mul_le_mul_of_nonneg_left hchord heta
  have hanchor : envelope (B13EnvelopePoint.Data.b12 : ℝ) ≤
      (DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atB12 : ℝ) := by
    rw [envelope_eq_closed (interior_subset B13EnvelopePoint.Data.b12_interior)]
    exact B13EnvelopePoint.Data.b12_upper
  have hb : (8 : ℝ)*(DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atB12 : ℝ)+
      2*eta < 1 := by
    have h : (8 : ℝ)*(DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atB12 : ℝ)+
        2*(DiskCovering.N21.Lower.Classification.B13EnvelopePoint.eta : ℝ) < 1 := by
      exact_mod_cast B13EnvelopePoint.Data.b12_budget
    simpa [eta,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.eta] using h
  nlinarith

end DiskCovering.N21.Lower.Classification.B12WheelScalar

