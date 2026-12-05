module

public import DiskCovering.N27.Lower.Residual.B14Angle
public import DiskCovering.N27.Lower.Residual.PhysicalPositions
public import DiskCovering.Certificate.Matrix.RationalHarmonicCertificate

@[expose] public section

/-! The harmonic and angle certificates consume the same ordered rods,
the same boundary pair table, and the same exact rational conductances.
Actual support-word classification is not part of this certificate. -/
namespace DiskCovering.N27.Residual.B14Family

open scoped BigOperators

abbrev Network := RationalHarmonicCertificate.Certificate 14 32 55 91

structure Certificate where
  geometry : Geometry
  network : Network
  angle : B14Angle.Certificate

def vertexLabel (v : Fin 46) : Hub ⊕ ℕ :=
  if v.val < 14 then .inl (.anchor v.val)
  else if v.val < 37 then .inr (v.val - 14)
  else .inl (.face (v.val - 37))

def rod (g : Geometry) (h : g.rods.length = 55) (e : Fin 55) : g.Rod :=
  ⟨e.val, by rw [h]; exact e.isLt⟩

def bindingCheck (d : Certificate) : Bool :=
  if h : d.geometry.rods.length = 55 then
    decide ((∀ e : Fin 55,
      (vertexLabel (d.network.edges e).1, vertexLabel (d.network.edges e).2) =
        d.geometry.endpoints (rod d.geometry h e)) ∧
      (∀ e : Fin 91, d.network.pairs e = ((d.angle.pairs e).left, (d.angle.pairs e).right) ∧
        d.network.coefficients e = (d.angle.pairs e).weight))
  else false

def check (d : Certificate) : Bool :=
  RationalHarmonicCertificate.check d.network && B14Angle.check d.angle && bindingCheck d

theorem bindings (d : Certificate) (h : bindingCheck d = true) :
    ∃ hl : d.geometry.rods.length = 55,
      (∀ e : Fin 55,
        (vertexLabel (d.network.edges e).1, vertexLabel (d.network.edges e).2) =
          d.geometry.endpoints (rod d.geometry hl e)) ∧
      (∀ e : Fin 91, d.network.pairs e = ((d.angle.pairs e).left, (d.angle.pairs e).right) ∧
        d.network.coefficients e = (d.angle.pairs e).weight) := by
  unfold bindingCheck at h
  split at h
  next hl => exact ⟨hl, of_decide_eq_true h⟩
  next hl => simp at h

theorem circle_chord (a b : ℝ) :
    sqDist (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) =
      2*(1-Real.cos (b-a)) := by
  rw [Real.cos_sub]
  dsimp [sqDist]
  nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

theorem energy_binding (d : Certificate) (h : bindingCheck d = true)
    (g : Fin 14 → ℝ) (_hg : B14Angle.Domain g) (φ : ℝ)
    (hvalid : ∀ e, (d.angle.pairs e).Valid) :
    weightedEnergy d.network.pairs (fun e => (d.network.coefficients e : ℝ))
      (fun i => (Real.cos (φ+B14Angle.angles g i), Real.sin (φ+B14Angle.angles g i))) =
      B14Angle.energy d.angle g := by
  obtain ⟨_, _, hpairs⟩ := bindings d h
  unfold weightedEnergy B14Angle.energy
  apply Finset.sum_congr rfl
  intro e _
  rw [(hpairs e).1]
  dsimp only
  rw [(hpairs e).2, circle_chord]
  have hφ : (φ+B14Angle.angles g (d.angle.pairs e).right) -
      (φ+B14Angle.angles g (d.angle.pairs e).left) =
      B14Angle.angles g (d.angle.pairs e).right - B14Angle.angles g (d.angle.pairs e).left := by ring
  rw [hφ, B14Angle.angles_sub (hvalid e).1]
  ring

/-- All free positions come from one placement.  No center or witness can
be chosen again when changing a coefficient, a pair, or an angle bound. -/
theorem excluded (d : Certificate) (hd : check d = true)
    {n : ℕ} (p : Placement n) (centers : Fin n → Point) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ upperRadius)
    (g : Fin 14 → ℝ) (hg : B14Angle.Domain g) (φ : ℝ)
    (ha : ∀ i : Fin 14, p.anchors i.val =
      (Real.cos (φ+B14Angle.angles g i), Real.sin (φ+B14Angle.angles g i)))
    (hrods : p.FullPremises d.geometry centers s) : False := by
  have hh : RationalHarmonicCertificate.check d.network = true ∧
      B14Angle.check d.angle = true ∧ bindingCheck d = true := by
    simpa only [check, Bool.and_eq_true, and_assoc] using hd
  obtain ⟨hlen, hedges, _⟩ := bindings d hh.2.2
  have hupper := RationalHarmonicCertificate.sound d.network hh.1
    (fun i => φ+B14Angle.angles g i)
    (fun v => p.position centers (vertexLabel v)) (s^2)
    (by
      intro i
      simpa [vertexLabel, Placement.position_roles, Fin.val_castAdd, i.isLt] using ha i)
    (by
      intro e
      have h := hrods (rod d.geometry hlen e)
      rw [← hedges e] at h
      exact h)
  have hvalid : ∀ e, (d.angle.pairs e).Valid := by
    have hcheck : (∀ e, (d.angle.pairs e).Valid) ∧
        (∀ i, d.angle.price ≤ (B14Angle.deficitCoefficientBounds d.angle i).lo) ∧
        upperRadiusQ^2 < B14Angle.lower d.angle := of_decide_eq_true hh.2.1
    exact hcheck.1
  rw [energy_binding d hh.2.2 g hg φ hvalid] at hupper
  have hlower := B14Angle.check_sound d.angle hh.2.1 g hg
  nlinarith [upperRadius_pos]

end DiskCovering.N27.Residual.B14Family
