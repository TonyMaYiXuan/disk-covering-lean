module

public import DiskCovering.N25.Lower.Candidate.ExactModel
public import DiskCovering.N25.Lower.Candidate.FourierData
public import DiskCovering.N25.Lower.Candidate.FiniteSums
public import DiskCovering.N25.Lower.Candidate.ContactAngles
public import DiskCovering.N25.Lower.Candidate.LowerBound
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial
public import DiskCovering.Energy.Analytic.CosineGroupingReal
meta import DiskCovering.N25.Lower.Candidate.FourierData
meta import DiskCovering.N25.Lower.Candidate.FiniteSums
meta import DiskCovering.N25.Lower.Candidate.ContactAngles
meta import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial
meta import DiskCovering.Energy.Analytic.CosineGroupingReal

@[expose] public section

/-! Exact 65,792-to-7,381 Fourier grouping for the N25 variance functional.
The source graph, algebraic weights and response are the same actual objects
as in ExactModel. Computable pair arithmetic is transported to real identities
only after the finite coefficient and signed-frequency checks. -/

namespace DiskCovering.N25.Lower.Candidate
open Root (radius radius_pos radius_sq)

open scoped BigOperators
open Upper.QuadraticPair Energy.Harmonic.HarmonicFourier

abbrev Mode := Fin 7381
abbrev Raw := Energy.Harmonic.HarmonicFourier.RawMode 16

structure FourierCertificate where
  frequencies : Array Int
  coefficients : Array QTwo
  pairs : Array Nat
  fourths : Array Nat
  deriving Repr,DecidableEq

def actualFourier : FourierCertificate :=
  ⟨Data.frequencyWords,Data.coefficientWords,Data.pairModeWords,Data.fourthModeWords⟩

def frequency (f : FourierCertificate) (m : Mode) (i : Anchor) : ℤ :=
  f.frequencies[m.val*16+i.val]?.getD 0

def coefficientQ (f : FourierCertificate) (m : Mode) : QTwo :=
  f.coefficients[m.val]?.getD 0

def rawModeNumber (f : FourierCertificate) : Raw → ℕ
  | .inl p => f.pairs[p.1.val*16+p.2.val]?.getD 7381
  | .inr p => f.fourths[p.1.1.val*4096+p.1.2.val*256+p.2.1.val*16+p.2.2.val]?.getD 7381

def rawMode (f : FourierCertificate) (r : Raw) : Mode :=
  if h : rawModeNumber f r < 7381 then ⟨rawModeNumber f r,h⟩ else 0

def rawCoefficientQ (c : ResponseCertificate) : Raw → QTwo
  | .inl p => Upper.QuadraticPair.scale (4/5) (∑ e : Edge,
      Upper.QuadraticPair.mul 2 (weightQ c e)
        (Upper.QuadraticPair.mul 2 (differenceQ c e p.1) (differenceQ c e p.2)))
  | .inr p => Upper.QuadraticPair.mul 2 (9/10,3/5) (∑ e : Edge,
      Upper.QuadraticPair.mul 2 (weightQ c e)
        (Upper.QuadraticPair.mul 2
          (Upper.QuadraticPair.mul 2 (differenceQ c e p.1.1) (differenceQ c e p.1.2))
          (Upper.QuadraticPair.mul 2 (differenceQ c e p.2.1) (differenceQ c e p.2.2))))

def pairRows : List (Anchor × Anchor) := List.finRange 16 ×ˢ List.finRange 16

def rawRows : List Raw :=
  pairRows.map Sum.inl ++ (pairRows ×ˢ pairRows).map Sum.inr

theorem pairRows_nodup : pairRows.Nodup :=
  (List.nodup_finRange 16).product (List.nodup_finRange 16)

theorem rawRows_nodup : rawRows.Nodup := by
  unfold rawRows
  apply List.Nodup.append
  · exact pairRows_nodup.map (by intro a b h; cases h; rfl)
  · exact (pairRows_nodup.product pairRows_nodup).map (by intro a b h; cases h; rfl)
  · refine List.disjoint_left.2 ?_
    intro r hr hs
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,_,heq⟩ := List.mem_map.mp hs
    cases heq

theorem rawRows_complete : rawRows.toFinset = Finset.univ := by
  ext r
  rcases r with ⟨i, j⟩ | ⟨⟨i, j⟩, ⟨k, l⟩⟩ <;>
    simp [rawRows, pairRows, List.mem_product]

def checkFourier (c : ResponseCertificate) (f : FourierCertificate) : Bool :=
  decide (f.frequencies.size = 7381*16 ∧ f.coefficients.size = 7381 ∧
    f.pairs.size = 256 ∧ f.fourths.size = 65536) &&
  decide (∀ r : Raw, rawModeNumber f r < 7381 ∧
    frequency f (rawMode f r) = Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.rawFrequency r)) &&
  (let totals := FiniteSums.accumulate rawRows (rawMode f) (rawCoefficientQ c)
   decide (∀ m : Mode, coefficientQ f m = totals[m.val]!))

/-- Single-pass finite grouping; actual equality is evaluated in Lean. -/
theorem actualFourier_check : checkFourier actualResponse actualFourier = true := by native_decide

theorem fourier_facts (c : ResponseCertificate) (f : FourierCertificate)
    (hc : checkFourier c f = true) :
    (∀ r : Raw, frequency f (rawMode f r) =
      Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.rawFrequency r)) ∧
    (∀ m : Mode, coefficientQ f m =
      ∑ r : Raw, if rawMode f r = m then rawCoefficientQ c r else 0) := by
  unfold checkFourier at hc
  have h := (Bool.and_eq_true_iff).mp hc
  have hf := of_decide_eq_true ((Bool.and_eq_true_iff).mp h.1).2
  have hs := of_decide_eq_true h.2
  exact ⟨fun r => (hf r).2,fun m => (hs m).trans
    (FiniteSums.accumulate_finite rawRows rawRows_nodup rawRows_complete
      (rawMode f) (rawCoefficientQ c) m)⟩

noncomputable section

def coefficient (f : FourierCertificate) (m : Mode) : ℝ := Upper.QuadraticPair.real (coefficientQ f m)
def frequencyR (f : FourierCertificate) (m : Mode) (i : Anchor) : ℝ := frequency f m i

def fourierValue (f : FourierCertificate) (θ : Angle) : ℝ :=
  Energy.Analytic.CosinePolynomial.evaluate (frequencyR f) (coefficient f) θ

def fourierSecond (f : FourierCertificate) (θ h : Angle) : ℝ :=
  Energy.Analytic.CosinePolynomial.second (frequencyR f) (coefficient f) θ h

theorem inverse_target_factor : Upper.QuadraticPair.real (9/10,3/5) = (1/10 : ℝ)/radius^2 := by
  apply (eq_div_iff (pow_ne_zero 2 radius_pos.ne')).2
  rw [radius_sq]
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  norm_num [Upper.QuadraticPair.real,Upper.QuadraticPair.value]
  nlinarith

theorem rawCoefficient_pair_real (c : ResponseCertificate) (p : Anchor × Anchor) :
    Upper.QuadraticPair.real (rawCoefficientQ c (.inl p)) =
      (4/5 : ℝ)*∑ e : Edge, weight c e *
        Energy.Harmonic.HarmonicFourier.difference edges (response c) e p.1 *
        Energy.Harmonic.HarmonicFourier.difference edges (response c) e p.2 := by
  simp [rawCoefficientQ,weight,response,Energy.Harmonic.HarmonicFourier.difference,differenceQ,mul_assoc]

theorem rawCoefficient_fourth_real (c : ResponseCertificate)
    (p : (Anchor × Anchor) × (Anchor × Anchor)) :
    Upper.QuadraticPair.real (rawCoefficientQ c (.inr p)) =
      ((1/10 : ℝ)/radius^2)*∑ e : Edge, weight c e *
        Energy.Harmonic.HarmonicFourier.difference edges (response c) e p.1.1 *
        Energy.Harmonic.HarmonicFourier.difference edges (response c) e p.1.2 *
        Energy.Harmonic.HarmonicFourier.difference edges (response c) e p.2.1 *
        Energy.Harmonic.HarmonicFourier.difference edges (response c) e p.2.2 := by
  simp [rawCoefficientQ,inverse_target_factor,weight,response,
    Energy.Harmonic.HarmonicFourier.difference,differenceQ,mul_assoc]

theorem fourier_grouping (c : ResponseCertificate) (f : FourierCertificate)
    (hc : checkFourier c f = true) (θ : Angle) :
    fourierValue f θ =
      ∑ r : Raw, Upper.QuadraticPair.real (rawCoefficientQ c r) *
        Real.cos (Energy.Analytic.CosinePolynomial.phase (fun i => (Energy.Harmonic.HarmonicFourier.rawFrequency r i : ℝ)) θ) := by
  obtain ⟨hf,hC⟩ := fourier_facts c f hc
  apply Energy.Analytic.CosinePolynomial.evaluate_grouped_real (frequency f)
    Energy.Harmonic.HarmonicFourier.rawFrequency (rawMode f) (coefficient f)
    (fun r => Upper.QuadraticPair.real (rawCoefficientQ c r))
  · intro m
    have h := congrArg Upper.QuadraticPair.real (hC m)
    simpa [coefficient,apply_ite] using h
  · intro r
    rcases Energy.Harmonic.HarmonicFourier.canonical_eq_or_neg (Energy.Harmonic.HarmonicFourier.rawFrequency r) with hp | hn
    · exact Or.inl ((hf r).trans hp).symm
    · right
      rw [hf r,hn]
      simp

theorem fourier_expansion (c : ResponseCertificate) (f : FourierCertificate)
    (hc : checkFourier c f = true) (θ : Angle) :
    fourierValue f θ =
      (4/5 : ℝ)*(∑ e : Edge, weight c e *
        Energy.Harmonic.HarmonicFourier.quadratic (Energy.Harmonic.HarmonicFourier.difference edges (response c) e) θ) +
      ((1/10 : ℝ)/radius^2)*(∑ e : Edge, weight c e *
        Energy.Harmonic.HarmonicFourier.quartic (Energy.Harmonic.HarmonicFourier.difference edges (response c) e) θ) := by
  have hpair (p : Anchor × Anchor) :
      Energy.Analytic.CosinePolynomial.phase
        (fun i => (Energy.Harmonic.HarmonicFourier.rawFrequency (Sum.inl p) i : ℝ)) θ = θ p.1-θ p.2 :=
    Energy.Harmonic.HarmonicFourier.raw_phase_pair p θ
  have hfourth (p : (Anchor × Anchor) × (Anchor × Anchor)) :
      Energy.Analytic.CosinePolynomial.phase
        (fun i => (Energy.Harmonic.HarmonicFourier.rawFrequency (Sum.inr p) i : ℝ)) θ =
          (θ p.1.1-θ p.1.2)+(θ p.2.1-θ p.2.2) :=
    Energy.Harmonic.HarmonicFourier.raw_phase_fourth p θ
  rw [fourier_grouping c f hc θ,Fintype.sum_sum_type]
  simp only [rawCoefficient_pair_real,rawCoefficient_fourth_real,hpair,hfourth]
  simp only [mul_assoc,← Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg ((4/5 : ℝ) * ·)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [Energy.Harmonic.HarmonicFourier.quadratic,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  · apply congrArg (((1/10 : ℝ)/radius^2) * ·)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [Energy.Harmonic.HarmonicFourier.quartic,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem varianceGap_fourier (θ : Angle) :
    varianceGap θ = fourierValue actualFourier θ - (9/10 : ℝ)*radius^2 := by
  rw [varianceGap,varianceGapFor,harmonic,Energy.Harmonic.HarmonicFourier.targetVariance_expansion
    edges (weight actualResponse) (response actualResponse) θ radius (1/10)
    radius_pos.ne' (response_weight_sum actualResponse actualResponse_check),
    fourier_expansion actualResponse actualFourier actualFourier_check]
  ring

theorem fourier_contact_first (h : Angle) :
    Energy.Analytic.CosinePolynomial.first (frequencyR actualFourier) (coefficient actualFourier)
      contactAngles h = 0 := by
  have hg := varianceGap_contact_stationary h
  have hf := (Energy.Analytic.CosinePolynomial.evaluate_line_deriv
    (frequencyR actualFourier) (coefficient actualFourier) contactAngles h 0).sub_const
    ((9/10 : ℝ)*radius^2)
  have heq : (fun s => varianceGap (fun i => contactAngles i+s*h i)) =
      (fun s => fourierValue actualFourier (Energy.Analytic.CosinePolynomial.line contactAngles h s)-
        (9/10 : ℝ)*radius^2) := by
    funext s
    exact varianceGap_fourier _
  rw [heq] at hg
  have hder : Energy.Analytic.CosinePolynomial.first (frequencyR actualFourier) (coefficient actualFourier)
      contactAngles h = 0 := by
    simpa only [Energy.Analytic.CosinePolynomial.line_zero] using hf.unique hg
  exact hder

/-- This consumes true whole-simplex curvature of the same Fourier function. -/
theorem varianceGapGoal_of_second_nonneg
    (hsecond : ∀ θ : Angle, CapSimplex θ → ∀ h : Angle, h 0 = 0 →
      0 ≤ fourierSecond actualFourier θ h) : VarianceGapGoal := by
  intro θ hθ
  let h : Angle := fun i => θ i-contactAngles i
  have h0 : h 0 = 0 := by simp [h,hθ.1,contactAngles]
  have hline (t : ℝ) : Energy.Analytic.CosinePolynomial.line contactAngles h t =
      (fun i => (1-t)*contactAngles i+t*θ i) := by
    funext i
    simp only [Energy.Analytic.CosinePolynomial.line,h]
    ring
  have hmin := Energy.Analytic.CosinePolynomial.line_minimum
    (frequencyR actualFourier) (coefficient actualFourier) contactAngles h
    (fun t ht => hsecond _ (by
      rw [hline]
      exact capSimplex_segment contactAngles_ordered.capSimplex hθ ht) h h0)
    (fourier_contact_first h)
  have he : Energy.Analytic.CosinePolynomial.line contactAngles h 1 = θ := by
    funext i; simp [Energy.Analytic.CosinePolynomial.line,h]
  change fourierValue actualFourier contactAngles ≤
    fourierValue actualFourier (Energy.Analytic.CosinePolynomial.line contactAngles h 1) at hmin
  rw [he] at hmin
  have hz := varianceGap_contact_zero
  rw [varianceGap_fourier] at hz ⊢
  linarith

end
end DiskCovering.N25.Lower.Candidate
