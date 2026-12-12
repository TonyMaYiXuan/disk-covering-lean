module

public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block000
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block001
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block002
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block003
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block004
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block005
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block006
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block007
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block008
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block009
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block010
public import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block011
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block000
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block001
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block002
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block003
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block004
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block005
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block006
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block007
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block008
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block009
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block010
meta import DiskCovering.N25.Lower.B15.DoubleFan.Blocks.Block011

@[expose] public section

namespace DiskCovering.N25.Lower.B15.DoubleFan
open Energy.Graph (weightedEnergy)

open scoped BigOperators

theorem canonical_checked (k : Fin 12) : canonicalCheck k = true := by
  fin_cases k
  · exact Blocks.Block000.actual_check
  · exact Blocks.Block001.actual_check
  · exact Blocks.Block002.actual_check
  · exact Blocks.Block003.actual_check
  · exact Blocks.Block004.actual_check
  · exact Blocks.Block005.actual_check
  · exact Blocks.Block006.actual_check
  · exact Blocks.Block007.actual_check
  · exact Blocks.Block008.actual_check
  · exact Blocks.Block009.actual_check
  · exact Blocks.Block010.actual_check
  · exact Blocks.Block011.actual_check

theorem checked (k : Fin 12) : Energy.Harmonic.RationalHarmonicCertificate.check (certificate k) = true := by
  have hcanonical := canonical_checked k
  simp only [canonicalCheck, Bool.and_eq_true_iff] at hcanonical
  exact hcanonical.1

theorem pair_checked (k : Fin 12) (e : Fin 105) :
    (phasePair k e).check ((certificate k).coefficients e) = true ∧
    (phasePair k e).lower ≤ lowerSpan e ∧ upperSpan e ≤ (phasePair k e).upper := by
  have hcanonical := canonical_checked k
  simp only [canonicalCheck, Bool.and_eq_true_iff] at hcanonical
  have h := List.all_eq_true.mp hcanonical.2.1 e (List.mem_finRange e)
  exact ⟨(Bool.and_eq_true_iff.mp h).1, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

/-- The same 15 unit anchors, 25 centers and 33 face witnesses supply this
energy inequality at every position. The phase lower bound is a separate step. -/
theorem energy_le (k : Fin 12) (θ : Fin 15 → ℝ) (z : Fin (15+58) → Point) (t : ℝ)
    (anchors : ∀ i, z (Fin.castAdd 58 i) = (Real.cos (θ i), Real.sin (θ i)))
    (rods : ∀ e, sqDist (z ((ends k e).1)) (z ((ends k e).2)) ≤ t) :
    weightedEnergy pair (fun j => ((certificate k).coefficients j : ℝ))
      (fun i => (Real.cos (θ i), Real.sin (θ i))) ≤ t :=
  Energy.Harmonic.RationalHarmonicCertificate.sound (certificate k) (checked k) θ z t anchors rods

/-- All 105 pair polynomials hold simultaneously on the original fifteen turn variables. -/
theorem phase_energy_le (k : Fin 12) (u : Fin 15 → ℝ) (z : Fin (15+58) → Point) (t : ℝ)
    (anchors : ∀ i, z (Fin.castAdd 58 i) = Energy.Graph.BoundaryResponse.circlePoint (u i))
    (rods : ∀ e, sqDist (z ((ends k e).1)) (z ((ends k e).2)) ≤ t)
    (domain : ∀ e, (lowerSpan e : ℝ) ≤ u (pair e).2 - u (pair e).1 ∧
        u (pair e).2 - u (pair e).1 ≤ (upperSpan e : ℝ)) :
    ∑ e, (phasePair k e).eval (u (pair e).2-u (pair e).1) ≤ t := by
  have h := energy_le k (fun i => 2*Real.pi*u i) z t anchors rods
  apply le_trans _ h
  change (∑ e, _) ≤ ∑ e, ((certificate k).coefficients e : ℝ) *
    sqDist (Energy.Graph.BoundaryResponse.circlePoint (u (pair e).1))
      (Energy.Graph.BoundaryResponse.circlePoint (u (pair e).2))
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨hc,hl,hu⟩ := pair_checked k e
  rw [Energy.Graph.BoundaryResponse.circle_chord]
  apply PhasePair.sound _ _ hc
  exact ⟨(show ((phasePair k e).lower : ℝ) ≤ lowerSpan e by exact_mod_cast hl).trans
    (domain e).1, (domain e).2.trans
    (show (upperSpan e : ℝ) ≤ (phasePair k e).upper by exact_mod_cast hu)⟩

private theorem all_spans : (List.finRange 105).all spanCheck = true := by native_decide

theorem spans_of_gaps (u : Fin 15 → ℝ)
    (hg : ∀ i, 0 ≤ PhaseGram.trueGap u i ∧ PhaseGram.trueGap u i ≤ (PhaseGram.cap : ℝ))
    (e : Fin 105) :
    (lowerSpan e : ℝ) ≤ u (pair e).2-u (pair e).1 ∧
      u (pair e).2-u (pair e).1 ≤ (upperSpan e : ℝ) := by
  have h := List.all_eq_true.mp all_spans e (List.mem_finRange e)
  let v := PhaseGram.minus (PhaseGram.angle (pair e).2) (PhaseGram.angle (pair e).1)
  let p := spanPrices[e.val]!
  have hh : ∀ i, PhaseGram.combination PhaseGram.initial p.1 i =
      PhaseGram.minus v (PhaseGram.times (lowerSpan e) PhaseGram.one) i ∧
      PhaseGram.combination PhaseGram.initial p.2 i =
      PhaseGram.minus (PhaseGram.times (upperSpan e) PhaseGram.one) v i :=
    of_decide_eq_true h
  have hl := PhaseGram.combination_nonneg _ _ (PhaseGram.initial_nonneg u hg) p.1
  have hu := PhaseGram.combination_nonneg _ _ (PhaseGram.initial_nonneg u hg) p.2
  rw [funext (fun i => (hh i).1),PhaseGram.dot_minus,PhaseGram.dot_times,PhaseGram.dot_one] at hl
  rw [funext (fun i => (hh i).2),PhaseGram.dot_minus,PhaseGram.dot_times,PhaseGram.dot_one] at hu
  dsimp only [v] at hl hu
  rw [PhaseGram.dot_minus,PhaseGram.dot_angle,PhaseGram.dot_angle] at hl hu
  constructor <;> linarith

/-- Every realization of any canonical balanced double fan on the complete ordered
gap simplex has squared rod budget at least the stated rational constant. -/
theorem double_fan_lower (k : Fin 12) (u : Fin 15 → ℝ) (z : Fin (15+58) → Point) (t : ℝ)
    (anchors : ∀ i, z (Fin.castAdd 58 i) = Energy.Graph.BoundaryResponse.circlePoint (u i))
    (rods : ∀ e, sqDist (z ((ends k e).1)) (z ((ends k e).2)) ≤ t)
    (hg : ∀ i, 0 ≤ PhaseGram.trueGap u i ∧ PhaseGram.trueGap u i ≤ (PhaseGram.cap : ℝ)) :
    (PhaseGram.floorSquared : ℝ) ≤ t := by
  have hcanonical := canonical_checked k
  simp only [canonicalCheck, Bool.and_eq_true_iff] at hcanonical
  have hc := hcanonical.2.2
  unfold sliceCheck at hc
  simp only [Exact.Certificate.FiniteTable.materialize_get] at hc
  exact (PhaseGram.matrix_lower pair (phasePair k) u (partition k) hc hg).trans
    (phase_energy_le k u z t anchors rods (spans_of_gaps u hg))

end DiskCovering.N25.Lower.B15.DoubleFan
