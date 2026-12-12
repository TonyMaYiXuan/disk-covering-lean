module

public import DiskCovering.N21.Lower.Classification.B13WheelGeometry
public import DiskCovering.N21.Lower.Classification.B12WheelScalar

@[expose] public section

/-! The seven-wheel cap with exactly one supported endpoint.  Its six
other actual support arcs are charged together at their forced mean.
The remaining actual support edge is bounded at zero.  The one central
Voronoi star supplies the shared arcsine budget, rather than independent
per-edge assumptions. -/

namespace DiskCovering.N21.Lower.Classification.B13WheelScalar

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.Capacity DiskCovering.N21.Lower.Classification.B13WheelEnvelope

theorem reference_interior :
    (B13EnvelopePoint.Data.b : ℝ) ∈
      interior (Set.Icc 0 (Real.arcsin U/Real.pi)) := by
  have h := B13EnvelopePoint.Data.atB_checked
  simp only [DiskCovering.N21.Lower.Classification.B13EnvelopePoint.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  have hs := (Capacity.ScalarPointCertificate.sin_pi_contains
    B13EnvelopePoint.Data.atB.reference B13EnvelopePoint.Data.atB.sinRef h.1).2
  have href := Capacity.ScalarPointCertificate.reference_interior
    (show 0 < B13EnvelopePoint.Data.atB.reference by
      norm_num [B13EnvelopePoint.Data.atB])
    (show B13EnvelopePoint.Data.atB.reference < 1/2 by
      norm_num [B13EnvelopePoint.Data.atB])
    (show B13EnvelopePoint.Data.atB.sinRef.hi < Capacity.ScalarPointCertificate.rationalU by
      norm_num [B13EnvelopePoint.Data.atB,Capacity.ScalarPointCertificate.rationalU]) hs
  simpa only [B13EnvelopePoint.Data.reference_b] using href

/-- Tangents at the one common reference are summed over the six original
support edges outside the charged endpoint.  This form preserves labels. -/
theorem six_envelopes_le (a : Fin 7 → ℝ) (q : Fin 7)
    (ha : ∀ i, a i ∈ Set.Icc 0 (Real.arcsin U/Real.pi))
    (harc : 1-(B13EnvelopePoint.Data.C4 : ℝ)-
        4*(B13EnvelopePoint.Data.A : ℝ) ≤
      ∑ i ∈ Finset.univ.erase q, a i) :
    (∑ i ∈ Finset.univ.erase q, envelope (a i)) ≤
      6*envelope (B13EnvelopePoint.Data.b : ℝ) := by
  classical
  let S : Finset (Fin 7) := Finset.univ.erase q
  let b : ℝ := (B13EnvelopePoint.Data.b : ℝ)
  have hcard : S.card=6 := by simp [S]
  have hmean : 6*b ≤ ∑ i ∈ S, a i := by
    have he : 6*b=1-(B13EnvelopePoint.Data.C4 : ℝ)-
        4*(B13EnvelopePoint.Data.A : ℝ) := by
      norm_num [b,B13EnvelopePoint.Data.b,B13EnvelopePoint.Data.C4,
        B13EnvelopePoint.Data.A]
    simpa only [he,S] using harc
  have ht := Finset.sum_le_sum (s := S) (fun i _ =>
    envelope_tangent reference_interior (ha i))
  have hpoly :
      (∑ i ∈ S, (envelope b+envelopeFirst b*(a i-b))) =
        6*envelope b+envelopeFirst b*((∑ i ∈ S, a i)-6*b) := by
    simp only [mul_sub,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,hcard,nsmul_eq_mul]
    norm_num
  change (∑ i ∈ S, envelope (a i)) ≤
    ∑ i ∈ S, (envelope b+envelopeFirst b*(a i-b)) at ht
  rw [hpoly] at ht
  have hslope := envelope_first_nonpositive reference_interior
  have hm := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hmean)
  change (∑ i ∈ S, envelope (a i))≤6*envelope b
  linarith

/-- Exact two-point budget for the complete seven-wheel E envelope. -/
theorem exclude_endpoint_resources {n : ℕ} (hn : n=7)
    (a : Fin n → ℝ) (q : Fin n)
    (ha : ∀ i, a i ∈ Set.Icc 0 (Real.arcsin U/Real.pi))
    (harc : 1-(B13EnvelopePoint.Data.C4 : ℝ)-
        4*(B13EnvelopePoint.Data.A : ℝ) ≤
      ∑ i ∈ Finset.univ.erase q, a i)
    (hcover : 1≤(∑ i, envelope (a i))+2*eta) : False := by
  classical
  subst n
  have hsum := six_envelopes_le a q ha harc
  have hq := envelope_le_zero (ha q)
  have hsplit : (∑ i : Fin 7, envelope (a i))=
      (∑ i ∈ Finset.univ.erase q, envelope (a i))+envelope (a q) := by
    exact (Finset.sum_erase_add Finset.univ (fun i => envelope (a i))
      (Finset.mem_univ q)).symm
  have hzeroPhysical : (0 : ℝ) ∈ Set.Icc 0 (Real.arcsin U/Real.pi) := by
    refine ⟨le_rfl,?_⟩
    have ha0 := (B13EnvelopePoint.Data.b_physical).1
    have ha1 := (B13EnvelopePoint.Data.b_physical).2
    exact ha0.trans ha1
  have hz : envelope 0≤(DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atZero : ℝ) := by
    rw [DiskCovering.N21.Lower.Classification.B12WheelScalar.envelope_eq_closed hzeroPhysical]
    exact B13EnvelopePoint.Data.zero_upper
  have hb : envelope (B13EnvelopePoint.Data.b : ℝ)≤
      (DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atB : ℝ) := by
    rw [DiskCovering.N21.Lower.Classification.B12WheelScalar.envelope_eq_closed B13EnvelopePoint.Data.b_physical]
    exact B13EnvelopePoint.Data.b_upper
  have hbudget : (DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atZero : ℝ)+
      6*(DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atB : ℝ)+2*eta<1 := by
    have h : (DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atZero : ℝ)+
        6*(DiskCovering.N21.Lower.Classification.B13EnvelopePoint.upper B13EnvelopePoint.Data.atB : ℝ)+
        2*(DiskCovering.N21.Lower.Classification.B13EnvelopePoint.eta : ℝ)<1 := by
      exact_mod_cast B13EnvelopePoint.Data.entire_budget
    simpa [eta,DiskCovering.N21.Lower.Classification.B13EnvelopePoint.eta] using h
  rw [hsplit] at hcover
  linarith

end DiskCovering.N21.Lower.Classification.B13WheelScalar

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.CompleteWheel
open Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.Capacity

/-- The E budget is derived from the same physical wheel.  Only the actual
outside-of-cap responsibility resource is consumed here; outer-cap
extraction supplies that resource from the original owner labels. -/
theorem endpoint_cap_impossible {R : ℝ} {D : StrictVoronoiCover R}
    {C : D.ActualAngularCycle} (W : C.CompleteWheel)
    (hR : R≤(upperRadius : ℝ)) (hk : C.cycle.length=7)
    (q : Fin C.cycle.length)
    (harc : 1-(B13EnvelopePoint.Data.C4 : ℝ)-
        4*(B13EnvelopePoint.Data.A : ℝ) ≤
      ∑ i ∈ Finset.univ.erase q, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) : False :=
  DiskCovering.N21.Lower.Classification.B13WheelScalar.exclude_endpoint_resources hk
    (fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) q
    (fun i => D.actual_arc_capacity_domain hR (C.support i).owner)
    harc (W.envelope_resource hR)

end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.CompleteWheel
