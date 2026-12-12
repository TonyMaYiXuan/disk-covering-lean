module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

/-! The 24 original geometry_infeasible roles are excluded by endpoint
distance, with a checked cosine enclosure and full real interval semantics. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf

structure Certificate where
  leaf : Fin 217
  role : Fin 3
  rLower : ℚ
  rUpper : ℚ
  sLower : ℚ
  sUpper : ℚ
  dLower : ℚ
  dUpper : ℚ
  angleFloor : ℚ
  cosUpper : ℚ

def Facts (c : Certificate) : Prop :=
  0 ≤ c.rLower ∧ c.rLower ≤ c.rUpper ∧
  0 ≤ c.sLower ∧ c.sLower ≤ c.sUpper ∧
  0 ≤ c.angleFloor ∧ c.angleFloor ≤ 1 / 2 ∧
  c.angleFloor ≤ c.dLower ∧ c.dLower ≤ c.dUpper ∧
  c.dUpper ≤ 1 - c.angleFloor ∧ c.cosUpper < 0 ∧
  4 < c.rLower ^ 2 + c.sLower ^ 2 -
    2 * c.rLower * c.sLower * c.cosUpper

instance (c : Certificate) : Decidable (Facts c) := by
  unfold Facts
  infer_instance

def check (c : Certificate) : Bool :=
  decide (Facts c) && Exact.Interval.RationalTrig.checkCosTurn c.angleFloor (-2) c.cosUpper

noncomputable def endpoint (s d : ℝ) : Point :=
  (s * Real.cos (2 * Real.pi * d), s * Real.sin (2 * Real.pi * d))

/-- The cosine is largest at the outside endpoints of the symmetric
interval `[a,1-a]`, including its seam at the half turn. -/
theorem cosine_interval {a d : ℝ} (ha : 0 ≤ a) (_ha₂ : a ≤ 1 / 2)
    (hd : a ≤ d ∧ d ≤ 1 - a) :
    Real.cos (2 * Real.pi * d) ≤ Real.cos (2 * Real.pi * a) := by
  have hmono (t : ℝ) (hat : a ≤ t) (ht : t ≤ 1 / 2) :
      Real.cos (2 * Real.pi * t) ≤ Real.cos (2 * Real.pi * a) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left hat (by positivity)
  by_cases hhalf : d ≤ 1 / 2
  · exact hmono d hd.1 hhalf
  · have h := hmono (1 - d) (by linarith [hd.2]) (by linarith)
    have he : 2 * Real.pi * (1 - d) = 2 * Real.pi - 2 * Real.pi * d := by ring
    simpa only [he, Real.cos_two_pi_sub] using h

theorem endpoint_distance (r s d : ℝ) :
    sqDist (r, 0) (endpoint s d) =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (2 * Real.pi * d) := by
  unfold sqDist endpoint
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * d)
  have hmul := congrArg (fun t : ℝ => s ^ 2 * t) h
  nlinarith [hmul]

theorem distance_lower {r s rl sl co c : ℝ}
    (hrl : 0 ≤ rl) (hsl : 0 ≤ sl) (hr : rl ≤ r) (hs : sl ≤ s)
    (hc : c ≤ 0) (hco : co ≤ c) :
    rl ^ 2 + sl ^ 2 - 2 * rl * sl * c ≤ r ^ 2 + s ^ 2 - 2 * r * s * co := by
  have hr0 : 0 ≤ r := hrl.trans hr
  have hs0 : 0 ≤ s := hsl.trans hs
  have hr2 : rl ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hrl hr0).mpr hr
  have hs2 : sl ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hsl hs0).mpr hs
  have hrs : rl * sl ≤ r * s := mul_le_mul hr hs hsl hr0
  have hmul : -2 * rl * sl * c ≤ -2 * r * s * co := by
    calc
      -2 * rl * sl * c = (-2 * c) * (rl * sl) := by ring
      _ ≤ (-2 * c) * (r * s) := mul_le_mul_of_nonneg_left hrs (by linarith)
      _ = (-2 * r * s) * c := by ring
      _ ≤ (-2 * r * s) * co := mul_le_mul_of_nonpos_left hco
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) hr0) hs0)
      _ = -2 * r * s * co := by ring
  linarith

/-- Two points in one closed unit disk have squared distance at most four. -/
theorem common_unit_disk (u w z : Point)
    (hu : sqDist u z ≤ 1) (hw : sqDist w z ≤ 1) : sqDist u w ≤ 4 := by
  have hx := sq_nonneg (u.1 + w.1 - 2 * z.1)
  have hy := sq_nonneg (u.2 + w.2 - 2 * z.2)
  unfold sqDist at *
  nlinarith

def Goal (c : Certificate) : Prop :=
  ∀ r s d : ℝ,
    (c.rLower : ℝ) ≤ r → r ≤ (c.rUpper : ℝ) →
    (c.sLower : ℝ) ≤ s → s ≤ (c.sUpper : ℝ) →
    (c.dLower : ℝ) ≤ d → d ≤ (c.dUpper : ℝ) →
    ∀ z : Point, ¬ (sqDist (r, 0) z ≤ 1 ∧ sqDist (endpoint s d) z ≤ 1)

theorem sound (c : Certificate) (hc : check c = true) : Goal c := by
  have hp := Bool.and_eq_true_iff.mp hc
  have hf : Facts c := of_decide_eq_true hp.1
  rcases hf with ⟨hr0, hrr, hs0, hss, ha0, ha2, had, hdd, hda, hcos, hgap⟩
  have hanchor := (Exact.Interval.RationalTrig.cosTurnBounds_sound
    c.angleFloor (-2) c.cosUpper hp.2).2
  intro r s d hr hru hs hsu hdl hdu z hz
  have ha0R : 0 ≤ (c.angleFloor : ℝ) := by exact_mod_cast ha0
  have ha2R : (c.angleFloor : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (show (c.angleFloor : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) from Rat.cast_le.mpr ha2)
  have hadR : (c.angleFloor : ℝ) ≤ (c.dLower : ℝ) := by exact_mod_cast had
  have hdaR : (c.dUpper : ℝ) ≤ 1 - (c.angleFloor : ℝ) := by exact_mod_cast hda
  have hangle := cosine_interval ha0R ha2R ⟨hadR.trans hdl, hdu.trans hdaR⟩
  have hcosR : (c.cosUpper : ℝ) < 0 := by exact_mod_cast hcos
  have hlower := distance_lower
    (show (0 : ℝ) ≤ c.rLower by exact_mod_cast hr0)
    (show (0 : ℝ) ≤ c.sLower by exact_mod_cast hs0)
    hr hs hcosR.le (hangle.trans hanchor)
  have hgapR : (4 : ℝ) < (c.rLower : ℝ) ^ 2 + (c.sLower : ℝ) ^ 2 -
      2 * (c.rLower : ℝ) * (c.sLower : ℝ) * (c.cosUpper : ℝ) := by
    exact_mod_cast hgap
  have hdist := common_unit_disk (r, 0) (endpoint s d) z hz.1 hz.2
  rw [endpoint_distance] at hdist
  linarith

end DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf
