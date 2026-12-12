module

public import DiskCovering.N25.Lower.Candidate.SixthPolar

@[expose] public section

/-! The finite phase rows are identities at all sixteen simplex vertices.
They therefore give identities on the whole cap simplex, including its
boundary. The integer period is removed only by sine/cosine periodicity. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth
open Root (radius)

open scoped BigOperators
noncomputable section

theorem phase_metadata (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) :
    radiusClass c m < 3 ∧ trigIndex c m < c.trig.size ∧
      midpoint c m = (trigRow c (trigIndex c m)).1+(period c m : ℚ) := by
  have h := of_decide_eq_true ((Bool.and_eq_true_iff).mp hc).1
  exact ⟨(h.2.2.2 m).1,(h.2.2.2 m).2.1,(h.2.2.2 m).2.2.1⟩

theorem phase_vertex_turn (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) (j : Anchor) :
    phaseTurn f m j = midpoint c m + surplus*(radiusClass c m)/2*(sign c m j : ℚ) :=
  (of_decide_eq_true ((Bool.and_eq_true_iff).mp hc).2) m j

theorem radius_nonneg (c : Certificate) (m : Mode) : 0 ≤ radius c m := by
  unfold radius
  exact mul_nonneg (mul_nonneg Real.pi_pos.le surplus_pos.le) (Nat.cast_nonneg _)

theorem vertexOffset_abs (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) (j : Anchor) :
    |vertexOffset c m j| ≤ radius c m := by
  rcases phase_signs c f hc m j with h | h | h <;>
    simp [vertexOffset,h,abs_of_nonneg (radius_nonneg c m),radius_nonneg c m]

theorem phase_vertex (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) (j : Anchor) :
    Energy.Analytic.CosinePolynomial.phase (frequencyR f m) (simplexVertex j) =
      center c m+vertexOffset c m j := by
  have ht : Energy.Analytic.CosinePolynomial.phase (frequencyR f m) (simplexVertex j) =
      2*Real.pi*(phaseTurn f m j : ℝ) := by
    simp only [Energy.Analytic.CosinePolynomial.phase,frequencyR,simplexVertex,phaseTurn,
      Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_intCast,
      apply_ite,Rat.cast_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [ht,phase_vertex_turn c f hc m j]
  push_cast
  unfold center vertexOffset radius
  ring

theorem phase_identity (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (θ : Angle) (hθ : CapSimplex θ) (m : Mode) :
    Energy.Analytic.CosinePolynomial.phase (frequencyR f m) θ =
      center c m+∑ j : Anchor, simplexCoordinates θ j*vertexOffset c m j := by
  calc
    _ = ∑ i : Anchor, frequencyR f m i *
        ∑ j : Anchor, simplexCoordinates θ j*simplexVertex j i := by
      unfold Energy.Analytic.CosinePolynomial.phase
      apply Finset.sum_congr rfl
      intro i _
      rw [simplex_reconstruct hθ i]
    _ = ∑ j : Anchor, simplexCoordinates θ j*
        Energy.Analytic.CosinePolynomial.phase (frequencyR f m) (simplexVertex j) := by
      simp only [Energy.Analytic.CosinePolynomial.phase,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ j : Anchor, simplexCoordinates θ j*(center c m+vertexOffset c m j) := by
      simp_rw [phase_vertex c f hc]
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,simplexCoordinates_sum hθ,one_mul]

theorem center_period (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) :
    center c m = 2*Real.pi*((trigRow c (trigIndex c m)).1 : ℝ)+
      (period c m : ℝ)*(2*Real.pi) := by
  unfold center
  rw [(phase_metadata c f hc m).2.2]
  push_cast
  ring

theorem center_sin (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) :
    Real.sin (center c m) =
      Real.sin (2*Real.pi*((trigRow c (trigIndex c m)).1 : ℝ)) := by
  rw [center_period c f hc,Real.sin_add_int_mul_two_pi]

theorem center_cos (c : Certificate) (f : FourierCertificate)
    (hc : checkPhase c f = true) (m : Mode) :
    Real.cos (center c m) =
      Real.cos (2*Real.pi*((trigRow c (trigIndex c m)).1 : ℝ)) := by
  rw [center_period c f hc,Real.cos_add_int_mul_two_pi]

end
end DiskCovering.N25.Lower.Candidate.Sixth
