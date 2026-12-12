module

public import DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping
meta import DiskCovering.N16.Lower.Candidate.QuinticQuarticGrouping

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticCanonicalBinding

open DiskCovering.N16.Root

open Exact.Matrix.FiniteMatrixCertificate
open Energy.Harmonic.HarmonicFourier
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast

abbrev AnchorIndex := Fin 12
abbrev QuarticIndex := (AnchorIndex × AnchorIndex) × (AnchorIndex × AnchorIndex)

def canonicalBindingCheck : Bool :=
  allFin (fun p : AnchorIndex × AnchorIndex =>
    decide (∀ h : AnchorIndex,
      Energy.Harmonic.HarmonicFourier.canonical
          (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2) h =
        DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 h)) &&
  allFin (fun p : QuarticIndex =>
    decide (∀ h : AnchorIndex,
      Energy.Harmonic.HarmonicFourier.canonical
          (Energy.Harmonic.HarmonicFourier.fourthFrequency
            p.1.1 p.1.2 p.2.1 p.2.2) h =
        DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
          p.1.1 p.1.2 p.2.1 p.2.2 h))

theorem canonicalBindingCheck_true : canonicalBindingCheck = true := by
  native_decide

theorem canonical_pair_check_true :
    allFin (fun p : AnchorIndex × AnchorIndex =>
      ∀ h : AnchorIndex,
        Energy.Harmonic.HarmonicFourier.canonical
            (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2) h =
          DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 h) = true := by
  have h :
      allFin (fun p : AnchorIndex × AnchorIndex =>
          ∀ h : AnchorIndex,
            Energy.Harmonic.HarmonicFourier.canonical
                (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2) h =
              DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 h) = true ∧
      allFin (fun p : QuarticIndex =>
          ∀ h : AnchorIndex,
            Energy.Harmonic.HarmonicFourier.canonical
                (Energy.Harmonic.HarmonicFourier.fourthFrequency
                  p.1.1 p.1.2 p.2.1 p.2.2) h =
              DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
                p.1.1 p.1.2 p.2.1 p.2.2 h) = true := by
    simpa [canonicalBindingCheck] using canonicalBindingCheck_true
  exact h.1

theorem canonical_quartic_check_true :
    allFin (fun p : QuarticIndex =>
      ∀ h : AnchorIndex,
        Energy.Harmonic.HarmonicFourier.canonical
            (Energy.Harmonic.HarmonicFourier.fourthFrequency
              p.1.1 p.1.2 p.2.1 p.2.2) h =
          DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
            p.1.1 p.1.2 p.2.1 p.2.2 h) = true := by
  have h :
      allFin (fun p : AnchorIndex × AnchorIndex =>
          ∀ h : AnchorIndex,
            Energy.Harmonic.HarmonicFourier.canonical
                (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2) h =
              DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 h) = true ∧
      allFin (fun p : QuarticIndex =>
          ∀ h : AnchorIndex,
            Energy.Harmonic.HarmonicFourier.canonical
                (Energy.Harmonic.HarmonicFourier.fourthFrequency
                  p.1.1 p.1.2 p.2.1 p.2.2) h =
              DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
                p.1.1 p.1.2 p.2.1 p.2.2 h) = true := by
    simpa [canonicalBindingCheck] using canonicalBindingCheck_true
  exact h.2

theorem pair_canonical_binding (i j : AnchorIndex) :
    Energy.Harmonic.HarmonicFourier.canonical
        (Energy.Harmonic.HarmonicFourier.pairFrequency i j) =
      DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency i j := by
  have h := (allFin_eq_true_iff (P := fun p : AnchorIndex × AnchorIndex =>
      ∀ h : AnchorIndex,
        Energy.Harmonic.HarmonicFourier.canonical
            (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2) h =
          DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.pairFrequency p.1 p.2 h)).mp (by
      exact canonical_pair_check_true) (i, j)
  funext x
  exact h x

theorem quartic_canonical_binding (i j k l : AnchorIndex) :
    Energy.Harmonic.HarmonicFourier.canonical
        (Energy.Harmonic.HarmonicFourier.fourthFrequency i j k l) =
      DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency i j k l := by
  have h := (allFin_eq_true_iff (P := fun p : QuarticIndex =>
      ∀ h : AnchorIndex,
        Energy.Harmonic.HarmonicFourier.canonical
            (Energy.Harmonic.HarmonicFourier.fourthFrequency
              p.1.1 p.1.2 p.2.1 p.2.2) h =
          DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast.quarticFrequency
            p.1.1 p.1.2 p.2.1 p.2.2 h)).mp (by
      exact canonical_quartic_check_true) ((i,j),(k,l))
  funext x
  exact h x

end DiskCovering.N16.Lower.Candidate.QuinticCanonicalBinding
