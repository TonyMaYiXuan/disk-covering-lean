module

public import DiskCovering.N27.Lower.Residual.SourceChecker
public import DiskCovering.N27.Lower.Residual.PhysicalPositions
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate

@[expose] public section

/-! One interface from an ACTUAL serialized source and one global physical
center map to the complete continuous source checker. Zero-weight arms may
be omitted by the harmonic certificate, but every retained arm must be a
required arm of the source and must carry its exact original weight. -/
namespace DiskCovering.N27.Lower.Residual.SourcePhysical
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.N27.Lower.Residual.PhaseLeaf

def turns {n : ℕ} (x : RVec n) : Fin (n+1) → ℝ := Fin.cases 0 x

def basis {n : ℕ} (a : Fin (n+1)) (i : Fin n) : ℚ := if a = i.succ then 1 else 0

def frequency {n : ℕ} (ab : Fin (n+1) × Fin (n+1)) (i : Fin n) : ℚ :=
  basis ab.2 i-basis ab.1 i

theorem basis_dot {n : ℕ} (a : Fin (n+1)) (x : RVec n) : dotR (basis a) x = turns x a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp only [basis, dotR, turns, Fin.cases_zero]
    apply Finset.sum_eq_zero
    intro i _
    simp [Ne.symm (Fin.succ_ne_zero i)]
  · simp only [basis, dotR, turns, Fin.cases_succ, Fin.succ_inj]
    calc
      _ = (↑(if i = i then (1 : ℚ) else 0) : ℝ) * x i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          simp [Ne.symm hji]
        · simp
      _ = x i := by simp

theorem frequency_dot {n : ℕ} (ab : Fin (n+1) × Fin (n+1)) (x : RVec n) :
    dotR (frequency ab) x = turns x ab.2-turns x ab.1 := by
  have hid : dotR (frequency ab) x = dotR (basis ab.2) x-dotR (basis ab.1) x := by
    simp only [dotR, frequency, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hid, basis_dot, basis_dot]

structure Certificate (n free rods pairs projections rank rows : ℕ) where
  data : Data
  harmonic : Energy.Harmonic.RationalHarmonicCertificate.Certificate (n+1) free rods pairs
  rawRod : Fin rods → data.Rod
  vertex : Fin ((n+1)+free) → Hub ⊕ ℕ
  phase : DiskCovering.N27.Lower.Residual.SourceChecker.Source n pairs projections rank rows

namespace Certificate

def check {n f e k q r m : ℕ} (c : Certificate n f e k q r m) (target : ℚ) : Bool :=
  c.data.check && Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic && c.phase.check target &&
  decide ((∀ e, (c.vertex (c.harmonic.edges e).1, c.vertex (c.harmonic.edges e).2) =
      c.data.geometry.endpoints (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
      c.harmonic.weights e = (c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
    (∀ i, c.vertex (Fin.castAdd f i) = .inl (.anchor i.val)) ∧
    (∀ e, c.phase.model.frequency e = frequency (c.harmonic.pairs e) ∧
      c.phase.model.weight e = c.harmonic.coefficients e))

noncomputable def radians {n f e k q r m : ℕ} (_c : Certificate n f e k q r m)
    (x : RVec n) (i : Fin (n+1)) : ℝ := 2*Real.pi*turns x i

private theorem circle_chord (a b : ℝ) :
    sqDist (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = 2*(1-Real.cos (b-a)) := by
  rw [Real.cos_sub]
  unfold sqDist
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

private theorem pair_binding {n f e k q r m : ℕ} (c : Certificate n f e k q r m)
    (h : ∀ e, c.phase.model.frequency e = frequency (c.harmonic.pairs e) ∧
      c.phase.model.weight e = c.harmonic.coefficients e) (x : RVec n) :
    weightedEnergy c.harmonic.pairs (fun e => (c.harmonic.coefficients e : ℝ))
      (fun i => (Real.cos (c.radians x i), Real.sin (c.radians x i))) = c.phase.model.energy x := by
  unfold weightedEnergy PhaseLeaf.CosineData.energy
  apply Finset.sum_congr rfl
  intro e _
  rw [circle_chord]
  have hphase : c.phase.model.phase e x =
      turns x (c.harmonic.pairs e).2-turns x (c.harmonic.pairs e).1 := by
    rw [PhaseLeaf.CosineData.phase, (h e).1, frequency_dot]
  have harg : c.radians x (c.harmonic.pairs e).2-c.radians x (c.harmonic.pairs e).1 =
      2*Real.pi*c.phase.model.phase e x := by
    rw [hphase]
    unfold radians
    ring
  rw [harg, (h e).2]
  ring

/-- It suffices to realize the physical arms actually selected in the harmonic certificate. -/
theorem check_sound_on_arms {n f e k q r m actualCount : ℕ}
    (c : Certificate n f e k q r m) (target : ℚ) (h : c.check target = true)
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ) (x : RVec n)
    (hp : ∀ e, c.data.Required (c.rawRod e) →
      sqDist (p.position C (c.data.geometry.endpoints (c.rawRod e)).1)
        (p.position C (c.data.geometry.endpoints (c.rawRod e)).2) ≤ s^2)
    (hangle : ∀ i : Fin (n+1), p.anchors i.val =
      (Real.cos (c.radians x i), Real.sin (c.radians x i)))
    (hdomain : c.phase.system.Holds x) (hs : s^2 ≤ (target : ℝ)) : False := by
  have hc : c.data.check = true ∧ Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic = true ∧
      c.phase.check target = true ∧
      ((∀ e, (c.vertex (c.harmonic.edges e).1, c.vertex (c.harmonic.edges e).2) =
        c.data.geometry.endpoints (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
        c.harmonic.weights e = (c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
      (∀ i, c.vertex (Fin.castAdd f i) = .inl (.anchor i.val)) ∧
      (∀ e, c.phase.model.frequency e = frequency (c.harmonic.pairs e) ∧
        c.phase.model.weight e = c.harmonic.coefficients e)) := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  let z : Fin ((n+1)+f) → Point := fun v => p.position C (c.vertex v)
  have hrods (e : Fin e) : sqDist (z (c.harmonic.edges e).1) (z (c.harmonic.edges e).2) ≤ s^2 := by
    have hrow := hc.2.2.2.1 e
    have hl := congrArg Prod.fst hrow.1
    have hr := congrArg Prod.snd hrow.1
    dsimp only at hl hr
    dsimp [z]
    rw [hl, hr]
    exact hp e hrow.2.1
  have hboundary (i : Fin (n+1)) : z (Fin.castAdd f i) =
      (Real.cos (c.radians x i), Real.sin (c.radians x i)) := by
    simpa only [z, hc.2.2.2.2.1 i, DiskCovering.N27.Lower.Residual.Placement.position_roles] using hangle i
  have hu := Energy.Harmonic.RationalHarmonicCertificate.sound c.harmonic hc.2.1 (c.radians x) z (s^2) hboundary hrods
  rw [pair_binding c hc.2.2.2.2.2 x] at hu
  have hl := SourceChecker.Source.check_sound c.phase target hc.2.2.1 x hdomain
  exact (not_lt_of_ge (hu.trans hs)) hl

/-- Full source incidence supplies every selected harmonic arm by its original index. -/
theorem check_sound {n f e k q r m actualCount : ℕ}
    (c : Certificate n f e k q r m) (target : ℚ) (h : c.check target = true)
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ) (x : RVec n)
    (hp : p.Premises c.data C s)
    (hangle : ∀ i : Fin (n+1), p.anchors i.val =
      (Real.cos (c.radians x i), Real.sin (c.radians x i)))
    (hdomain : c.phase.system.Holds x) (hs : s^2 ≤ (target : ℝ)) : False :=
  c.check_sound_on_arms target h C p s x (fun e he => hp (c.rawRod e) he)
    hangle hdomain hs

end Certificate

end DiskCovering.N27.Lower.Residual.SourcePhysical
