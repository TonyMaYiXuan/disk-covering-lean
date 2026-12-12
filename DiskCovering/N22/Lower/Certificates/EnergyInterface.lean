module

public import DiskCovering.N22.Lower.Exact.RationalSchurCertificate
public import DiskCovering.N22.Lower.Exact.CosineSimplexCertificate
public import DiskCovering.N22.Root.Radius

@[expose] public section

/-! The same finite data bind rods, Schur elimination, all-angle cosine
minorants, facet resources and Gram positivity.  This is a continuous
exclusion theorem for an actual listed partial interface.  Transport from
arbitrary covers to one of these interfaces is a separate mathematical duty.
-/

namespace DiskCovering.N22.Lower.Certificates.EnergyInterface
open DiskCovering.Energy.Graph (weightedEnergy weightedEnergy_le)

open scoped BigOperators
open DiskCovering.N22.Lower.Exact.RationalSchurCertificate

structure Certificate (vertices rods terms coordinates facets rank : ℕ) where
  rod : Fin rods → Rod vertices
  pivot : List (Fin vertices)
  boundaryPair : Fin terms → Rod vertices
  anglePair : Fin terms → DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.Pair coordinates
  matrix : Fin coordinates → Fin coordinates → ℚ
  facet : Fin facets → Fin coordinates → ℚ
  gram : DiskCovering.N22.Lower.Exact.PolyhedralGramCertificate.Certificate coordinates facets rank
  cap : ℚ
  target : ℚ

def check {v r t n f k : ℕ} (c : Certificate v r t n f k) : Bool :=
  decide (0 ≤ c.cap ∧ c.cap^2 ≤ c.target) &&
  decide (∀ e, 0 ≤ (c.rod e).weight) &&
  decide ((∑ e, (c.rod e).weight)=1) &&
  decide (∀ e, (c.boundaryPair e).weight=(c.anglePair e).weight) &&
  DiskCovering.N22.Lower.Exact.RationalSchurCertificate.check (ofRods c.rod) c.pivot (ofRods c.boundaryPair) &&
  DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.matrixCheck c.anglePair c.matrix c.target &&
  DiskCovering.N22.Lower.Exact.PolyhedralGramCertificate.check c.matrix c.facet c.gram

/-- All coordinates are arbitrary real coordinates.  Every rod uses the same
map `z`, every phase and resource the same vector `x`.  Real geometric data
are hypotheses of this theorem, never fields of the discrete certificate. -/
theorem check_sound {v r t n f k : ℕ} (c : Certificate v r t n f k)
    (hcheck : check c = true) (z : Fin v → Point) (x : Fin n → ℝ)
    (hrod : ∀ e, sqDist (z (c.rod e).source) (z (c.rod e).target) ≤ (c.cap : ℝ)^2)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i=1)
    (hfacet : ∀ p, 0 ≤ ∑ i, (c.facet p i : ℝ)*x i)
    (hphase : ∀ e, 0 ≤ DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x ∧
      DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x ≤ ((c.anglePair e).upper : ℝ))
    (hangle : ∀ e,
      sqDist (z (c.boundaryPair e).source) (z (c.boundaryPair e).target) =
        2*(1-Real.cos (2*Real.pi*DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x))) :
    False := by
  have hc := hcheck
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hcap, hw⟩, hsumw⟩, hweight⟩, hschur⟩, hangleCheck⟩, hgram⟩
  have hschurEnergy := DiskCovering.N22.Lower.Exact.RationalSchurCertificate.check_sound
    (ofRods c.rod) c.pivot (ofRods c.boundaryPair) hschur z
  rw [energy_ofRods, energy_ofRods] at hschurEnergy
  have hboundary : weightedEnergy
      (fun e => ((c.boundaryPair e).source, (c.boundaryPair e).target))
      (fun e => ((c.boundaryPair e).weight : ℝ)) z =
      ∑ e, DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.pairEnergy (c.anglePair e) x := by
    apply Finset.sum_congr rfl
    intro e he
    simp only [hangle e, hweight e, DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.pairEnergy]
    ring
  rw [hboundary] at hschurEnergy
  have hupper := weightedEnergy_le
    (fun e => ((c.rod e).source, (c.rod e).target))
    (fun e => ((c.rod e).weight : ℝ)) z ((c.cap : ℝ)^2)
    (fun e => by exact_mod_cast hw e)
    (by exact_mod_cast hsumw) hrod
  have hminorant := DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.matrixCheck_sound
    c.anglePair c.matrix c.target hangleCheck x hx hsum hphase
  have hpositive := DiskCovering.N22.Lower.Exact.PolyhedralGramCertificate.check_sound_pos
    c.matrix c.facet c.gram hgram x hx hsum hfacet
  have htarget : (c.cap : ℝ)^2 ≤ (c.target : ℝ) := by exact_mod_cast hcap.2
  linarith

end DiskCovering.N22.Lower.Certificates.EnergyInterface
