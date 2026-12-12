module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CubicPhase
public import DiskCovering.N25.Lower.B15.K9.Exterior.OriginalStars
public import DiskCovering.N25.Lower.B15.K9.Exterior.HarmonicPositive
public import DiskCovering.N25.Lower.B15.DoubleFan.Response

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
open scoped BigOperators Matrix

open DiskCovering.N25.Lower.B15.DoubleFan

/-- HarmonicResponse and CertificateCheck with the same pair indices and
the same complete fifteen-anchor gap simplex used by the double fan. -/
def phaseCheck {f e : Nat} (cert : Certificate 15 f e 105)
    (p : Fin 105 → PhasePair) (tree : DoubleFan.PhaseGram.Tree) : Bool :=
  check cert && ((List.finRange 105).all (fun j =>
    pairCheck (p j) (cert.coefficients j) &&
    decide ((p j).lower ≤ lowerSpan j ∧ upperSpan j ≤ (p j).upper)) &&
    DoubleFan.PhaseGram.Tree.check (Exact.Certificate.FiniteTable.materialize (DoubleFan.PhaseGram.matrix pair p)).get
      DoubleFan.PhaseGram.initial 31 tree)

theorem lower_of_positive_rods {f e : Nat} (cert : Certificate 15 f e 105)
    (p : Fin 105 → PhasePair) (tree : DoubleFan.PhaseGram.Tree)
    (hpairs : cert.pairs = DiskCovering.N25.Lower.B15.DoubleFan.pair)
    (hcheck : phaseCheck cert p tree = true)
    (u : Fin 15 → ℝ) (z : Fin (15+f) → Point) (t : ℝ)
    (anchors : ∀ i, z (Fin.castAdd f i) = DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (u i))
    (gaps : ∀ i, 0 ≤ DoubleFan.PhaseGram.trueGap u i ∧ DoubleFan.PhaseGram.trueGap u i ≤ (DoubleFan.PhaseGram.cap : ℝ))
    (rods : ∀ j, 0 < cert.weights j → sqDist (z (cert.edges j).1) (z (cert.edges j).2) ≤ t) :
    (DoubleFan.PhaseGram.floorSquared : ℝ) ≤ t := by
  have hc := Bool.and_eq_true_iff.mp hcheck
  have rest := Bool.and_eq_true_iff.mp hc.2
  have ht := rest.2
  simp only [Exact.Certificate.FiniteTable.materialize_get] at ht
  have htotal := harmonic_positive_rods cert hc.1 (fun i => 2*Real.pi*u i) z t anchors rods
  rw [hpairs] at htotal
  apply (DoubleFan.PhaseGram.matrix_lower DiskCovering.N25.Lower.B15.DoubleFan.pair p u tree ht gaps).trans
  apply le_trans _ htotal
  change (∑ j, _) ≤ ∑ j, (cert.coefficients j : ℝ) *
    sqDist (DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (u (DiskCovering.N25.Lower.B15.DoubleFan.pair j).1))
      (DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (u (DiskCovering.N25.Lower.B15.DoubleFan.pair j).2))
  apply Finset.sum_le_sum
  intro j _
  have hj := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rest.1 j (List.mem_finRange j))
  have hspan := DiskCovering.N25.Lower.B15.DoubleFan.spans_of_gaps u gaps j
  obtain ⟨hl,hr⟩ := of_decide_eq_true hj.2
  rw [DiskCovering.Energy.Graph.BoundaryResponse.circle_chord]
  exact pair_sound (p j) (cert.coefficients j) hj.1
    ⟨(show ((p j).lower : ℝ) ≤ lowerSpan j by exact_mod_cast hl).trans hspan.1,
     hspan.2.trans (show (upperSpan j : ℝ) ≤ (p j).upper by exact_mod_cast hr)⟩

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
