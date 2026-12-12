module

public import DiskCovering.N22.Lower.Certificates.EnergyInterface

@[expose] public section

/-!
Finite certificates for the *same* angular coordinates used in a geometric
rod realization.  The pin phases, optional reflection and every phase-domain
inequality are checked against the actual energy certificate.  Only physical
pin locations and the stated facet resources remain geometric input.

No Lean process was run while writing this source.
-/

namespace DiskCovering.N22.Lower.Certificates.AngleTransport

open scoped BigOperators

def coneCheck {n f : ℕ} (V : Fin f → Fin n → ℚ)
    (a : Fin n → ℚ) (multiplier : Fin f → ℚ) : Bool :=
  decide (∀ p, 0 ≤ multiplier p) &&
  decide (∀ i, (∑ p, multiplier p * V p i) ≤ a i)

theorem coneCheck_sound {n f : ℕ} (V : Fin f → Fin n → ℚ)
    (a : Fin n → ℚ) (multiplier : Fin f → ℚ)
    (hcheck : coneCheck V a multiplier = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hfacet : ∀ p, 0 ≤ ∑ i, (V p i : ℝ)*x i) :
    0 ≤ ∑ i, (a i : ℝ)*x i := by
  have hc : (∀ p, 0 ≤ multiplier p) ∧
      (∀ i, (∑ p, multiplier p*V p i) ≤ a i) := by
    simpa only [coneCheck, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  have hpositive : 0 ≤ ∑ p, (multiplier p : ℝ) *
      (∑ i, (V p i : ℝ)*x i) := by
    apply Finset.sum_nonneg
    intro p hp
    exact mul_nonneg (by exact_mod_cast hc.1 p) (hfacet p)
  have hsum : (∑ p, (multiplier p : ℝ)*(∑ i, (V p i : ℝ)*x i)) =
      ∑ i, ((∑ p, multiplier p*V p i : ℚ) : ℝ)*x i := by
    simp only [Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hsum] at hpositive
  apply hpositive.trans
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc.2 i) (hx i)

structure Certificate {v r t n f k : ℕ}
    (c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k) where
  pinCoefficient : Fin v → Fin n → ℚ
  reflected : Fin t → Bool
  lowerMultiplier : Fin t → Fin f → ℚ
  upperMultiplier : Fin t → Fin f → ℚ

def linearPhase {v r t n f k : ℕ}
    {c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k}
    (a : Certificate c) (e : Fin t) (i : Fin n) : ℚ :=
  let delta := a.pinCoefficient (c.boundaryPair e).target i -
    a.pinCoefficient (c.boundaryPair e).source i
  if a.reflected e then 1-delta else delta

def check {v r t n f k : ℕ}
    (c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k) (a : Certificate c) : Bool :=
  decide (∀ e i, (c.anglePair e).reference + (c.anglePair e).direction i =
    linearPhase a e i) &&
  decide (∀ e, coneCheck c.facet
    (fun i => (c.anglePair e).reference+(c.anglePair e).direction i)
    (a.lowerMultiplier e) = true) &&
  decide (∀ e, coneCheck c.facet
    (fun i => (c.anglePair e).upper-(c.anglePair e).reference-(c.anglePair e).direction i)
    (a.upperMultiplier e) = true)

theorem turn_eq_linear {n : ℕ} (p : DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.Pair n)
    (x : Fin n → ℝ) (hsum : ∑ i, x i=1) :
    DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn p x =
      ∑ i, ((p.reference+p.direction i : ℚ) : ℝ)*x i := by
  simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
    mul_one, DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem phase_bounds {v r t n f k : ℕ}
    (c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k) (a : Certificate c)
    (hcheck : check c a = true) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i=1)
    (hfacet : ∀ p, 0 ≤ ∑ i, (c.facet p i : ℝ)*x i) :
    ∀ e, 0 ≤ DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x ∧
      DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x ≤ ((c.anglePair e).upper : ℝ) := by
  have hc := hcheck
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  intro e
  have hlo := coneCheck_sound c.facet _ (a.lowerMultiplier e) (hc.1.2 e) x hx hfacet
  have hhi := coneCheck_sound c.facet _ (a.upperMultiplier e) (hc.2 e) x hx hfacet
  constructor
  · rwa [turn_eq_linear _ x hsum]
  · have heq : (∑ i, (((c.anglePair e).upper-(c.anglePair e).reference-
          (c.anglePair e).direction i : ℚ) : ℝ)*x i) =
        ((c.anglePair e).upper : ℝ)-DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x := by
      rw [turn_eq_linear _ x hsum]
      simp only [Rat.cast_sub, Rat.cast_add, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
      ring
    rw [heq] at hhi
    linarith

noncomputable def pinTurn {v r t n f k : ℕ}
    {c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k}
    (a : Certificate c) (x : Fin n → ℝ) (i : Fin v) : ℝ :=
  ∑ j, (a.pinCoefficient i j : ℝ)*x j

noncomputable def pinPoint {v r t n f k : ℕ}
    {c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k}
    (a : Certificate c) (rotation : ℝ) (x : Fin n → ℝ) (i : Fin v) : Point :=
  (Real.cos (rotation+2*Real.pi*pinTurn a x i),
   Real.sin (rotation+2*Real.pi*pinTurn a x i))

theorem pinPoint_sqDist {v r t n f k : ℕ}
    {c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k}
    (a : Certificate c) (rotation : ℝ) (x : Fin n → ℝ) (i j : Fin v) :
    sqDist (pinPoint a rotation x i) (pinPoint a rotation x j) =
      2*(1-Real.cos (2*Real.pi*(pinTurn a x j-pinTurn a x i))) := by
  have hd : 2*Real.pi*(pinTurn a x j-pinTurn a x i) =
      (rotation+2*Real.pi*pinTurn a x j)-(rotation+2*Real.pi*pinTurn a x i) := by ring
  rw [hd, Real.cos_sub]
  dsimp [pinPoint, sqDist]
  nlinarith [Real.sin_sq_add_cos_sq (rotation+2*Real.pi*pinTurn a x i),
    Real.sin_sq_add_cos_sq (rotation+2*Real.pi*pinTurn a x j)]

theorem angle_binding {v r t n f k : ℕ}
    (c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k) (a : Certificate c)
    (hcheck : check c a = true) (z : Fin v → Point) (rotation : ℝ)
    (x : Fin n → ℝ) (hsum : ∑ i, x i=1)
    (hpin : ∀ e,
      z (c.boundaryPair e).source = pinPoint a rotation x (c.boundaryPair e).source ∧
      z (c.boundaryPair e).target = pinPoint a rotation x (c.boundaryPair e).target) :
    ∀ e, sqDist (z (c.boundaryPair e).source) (z (c.boundaryPair e).target) =
      2*(1-Real.cos (2*Real.pi*DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x)) := by
  have hc := hcheck
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  intro e
  rw [(hpin e).1, (hpin e).2, pinPoint_sqDist]
  have ht : DiskCovering.N22.Lower.Exact.CosineSimplexCertificate.turn (c.anglePair e) x =
      if a.reflected e then
        1-(pinTurn a x (c.boundaryPair e).target-pinTurn a x (c.boundaryPair e).source)
      else pinTurn a x (c.boundaryPair e).target-pinTurn a x (c.boundaryPair e).source := by
    rw [turn_eq_linear _ x hsum]
    simp_rw [hc.1.1 e]
    cases hrefl : a.reflected e <;>
      simp [linearPhase, hrefl, pinTurn, Rat.cast_sub, sub_mul,
        Finset.sum_sub_distrib, hsum]
  rw [ht]
  cases hrefl : a.reflected e
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    have hid : 2*Real.pi*(1-(pinTurn a x (c.boundaryPair e).target-
        pinTurn a x (c.boundaryPair e).source)) = 2*Real.pi-
      2*Real.pi*(pinTurn a x (c.boundaryPair e).target-
        pinTurn a x (c.boundaryPair e).source) := by ring
    rw [hid, Real.cos_sub]
    simp

/-- Continuous exclusion with explicit physical rod and pin data.  The
phase bounds and all cosine identities have been discharged by finite
transport certificates, rather than supplied as independent assumptions. -/
theorem excludes {v r t n f k : ℕ}
    (c : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate v r t n f k) (hc : DiskCovering.N22.Lower.Certificates.EnergyInterface.check c = true)
    (a : Certificate c) (ha : check c a = true)
    (z : Fin v → Point) (rotation : ℝ) (x : Fin n → ℝ)
    (hrod : ∀ e, sqDist (z (c.rod e).source) (z (c.rod e).target) ≤ (c.cap : ℝ)^2)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i=1)
    (hfacet : ∀ p, 0 ≤ ∑ i, (c.facet p i : ℝ)*x i)
    (hpin : ∀ e,
      z (c.boundaryPair e).source = pinPoint a rotation x (c.boundaryPair e).source ∧
      z (c.boundaryPair e).target = pinPoint a rotation x (c.boundaryPair e).target) :
    False :=
  DiskCovering.N22.Lower.Certificates.EnergyInterface.check_sound c hc z x hrod hx hsum hfacet
    (phase_bounds c a ha x hx hsum hfacet) (angle_binding c a ha z rotation x hsum hpin)

end DiskCovering.N22.Lower.Certificates.AngleTransport
