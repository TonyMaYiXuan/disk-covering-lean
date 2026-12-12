module

public import DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! The area of one actual ordered unit-circle anchor cycle, augmented by
its own cycle-edge squared lengths.  The lower bound is finite Jensen,
proved by summing a supporting tangent at the arithmetic mean.  The upper
bound reuses `CircleAnchorArea.area_le_of_quad` on a signed response after
subtracting the priced cycle conductances.  No cover, topology census, or
matrix-positivity assertion is encoded as a premise of a data structure. -/

namespace DiskCovering.N23.Lower.Geometry.ConvexWindingArea
open DiskCovering.Geometry.Basic (sqNorm)

open Energy.Analytic.CircleAnchorArea DiskCovering.Energy Energy.Graph Energy.Graph.GramDomination DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix
open scoped BigOperators

noncomputable section

variable {b : ℕ}

/-- The coefficient of the actual squared chord sum is `c/4`.  In the
fourteen-anchor certificates `c = 14/25`, hence that coefficient is `7/50`.
In particular, `7/50` is not the value of `c` in the convexity condition. -/
def windingArea (next : Fin b → Fin b) (c : ℝ) (q : Fin b → Point) : ℝ :=
  area next q + c / 4 * ∑ i, sqDist (q i) (q (next i))

def gapValue (c x : ℝ) : ℝ :=
  (Real.sin x + c * (1 - Real.cos x)) / 2

def gapFirst (c x : ℝ) : ℝ :=
  (Real.cos x + c * Real.sin x) / 2

def gapSecond (c x : ℝ) : ℝ :=
  (-Real.sin x + c * Real.cos x) / 2

theorem hasDerivAt_gapValue (c x : ℝ) :
    HasDerivAt (gapValue c) (gapFirst c x) x := by
  have hsub : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1;
      simp
  exact ((Real.hasDerivAt_sin x).add (hsub.const_mul c)).div_const 2

theorem hasDerivAt_gapFirst (c x : ℝ) :
    HasDerivAt (gapFirst c) (gapSecond c x) x := by
  exact ((Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul c)).div_const 2

/-- A single endpoint sine/cosine comparison proves curvature throughout
the complete gap interval, including zero. -/
theorem gapSecond_nonneg {c cap x : ℝ} (hc : 0 ≤ c)
    (hcap : cap ≤ Real.pi / 2)
    (hcurv : Real.sin cap ≤ c * Real.cos cap)
    (hx : x ∈ Set.Icc (0 : ℝ) cap) : 0 ≤ gapSecond c x := by
  have hx0 : 0 ≤ x := hx.1
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ x) hcap hx.2
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx.1
    (by linarith [Real.pi_pos] : cap ≤ Real.pi) hx.2
  have hm := mul_le_mul_of_nonneg_left hcos hc
  unfold gapSecond
  linarith

theorem gapValue_convexOn {c cap : ℝ} (hc : 0 ≤ c)
    (hcap : cap ≤ Real.pi / 2)
    (hcurv : Real.sin cap ≤ c * Real.cos cap) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) cap) (gapValue c) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := gapFirst c) (f'' := gapSecond c) (convex_Icc _ _)
  · intro x _
    exact (hasDerivAt_gapValue c x).continuousAt.continuousWithinAt
  · intro x _
    exact (hasDerivAt_gapValue c x).hasDerivWithinAt
  · intro x _
    exact (hasDerivAt_gapFirst c x).hasDerivWithinAt
  · intro x hx
    exact gapSecond_nonneg hc hcap hcurv (interior_subset hx)

theorem gapValue_tangent {c cap a x : ℝ} (hc : 0 ≤ c)
    (hcap : cap ≤ Real.pi / 2)
    (hcurv : Real.sin cap ≤ c * Real.cos cap)
    (ha : a ∈ Set.Icc (0 : ℝ) cap) (hx : x ∈ Set.Icc (0 : ℝ) cap) :
    gapValue c a + gapFirst c a * (x - a) ≤ gapValue c x := by
  have hconv := gapValue_convexOn hc hcap hcurv
  by_cases hax : a < x
  · have hs := hconv.le_slope_of_hasDerivAt ha hx hax (hasDerivAt_gapValue c a)
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr hax)).mp hs
    linarith
  · by_cases hxa : x < a
    · have hs := hconv.slope_le_of_hasDerivAt hx ha hxa (hasDerivAt_gapValue c a)
      rw [slope_def_field] at hs
      have hm := (div_le_iff₀ (sub_pos.mpr hxa)).mp hs
      nlinarith
    · have he : x = a := le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa)
      simp [he]

/-- Equal-weight finite Jensen on the entire closed gap box.  The mean
lies in the box by the original gap bounds; no sorting or deformation of
the actual vector is used. -/
theorem gapSum_lower (g : Fin b → ℝ) {c cap total : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) (hcap : cap ≤ Real.pi / 2)
    (hcurv : Real.sin cap ≤ c * Real.cos cap)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ cap) (hs : ∑ i, g i = total) :
    (b : ℝ) * gapValue c (total / b) ≤ ∑ i, gapValue c (g i) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have htotal0 : 0 ≤ total := by
    rw [← hs]
    exact Finset.sum_nonneg (fun i _ => (hg i).1)
  have htotalCap : total ≤ (b : ℝ) * cap := by
    rw [← hs]
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hg i).2)
    simpa using h
  have hmean : total / (b : ℝ) ∈ Set.Icc (0 : ℝ) cap :=
    ⟨div_nonneg htotal0 hbR.le,
      (div_le_iff₀ hbR).mpr (by simpa only [mul_comm] using htotalCap)⟩
  have hcancel : (b : ℝ) * (total / (b : ℝ)) = total := by
    field_simp [ne_of_gt hbR]
  calc
    (b : ℝ) * gapValue c (total / b) =
        (b : ℝ) * gapValue c (total / b) +
          gapFirst c (total / b) * ((∑ i, g i) - (b : ℝ) * (total / b)) := by
      rw [hs, hcancel]
      ring
    _ = ∑ i, (gapValue c (total / b) + gapFirst c (total / b) * (g i - total / b)) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]; ring
    _ ≤ ∑ i, gapValue c (g i) :=
      Finset.sum_le_sum (fun i _ => gapValue_tangent hc hcap hcurv hmean (hg i))

theorem circle_chord (a d : ℝ) :
    sqDist (Real.cos a, Real.sin a) (Real.cos d, Real.sin d) =
      2 * (1 - Real.cos (d - a)) := by
  have ha := Real.sin_sq_add_cos_sq a
  have hd := Real.sin_sq_add_cos_sq d
  rw [Real.cos_sub]
  unfold sqDist
  nlinarith

/-- Both trigonometric identities refer to the same original gap.  The
cosine identity is necessary for the squared-chord term. -/
theorem windingArea_eq_sum (next : Fin b → Fin b) (c : ℝ)
    (q : Fin b → Point) (θ g : Fin b → ℝ)
    (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hsin : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (g i))
    (hcos : ∀ i, Real.cos (θ (next i) - θ i) = Real.cos (g i)) :
    windingArea next c q = ∑ i, gapValue c (g i) := by
  have hdist (i : Fin b) : sqDist (q i) (q (next i)) = 2 * (1 - Real.cos (g i)) := by
    rw [hq i, hq (next i), circle_chord, hcos i]
  unfold windingArea
  rw [area_eq_sin next θ g q hq hsin]
  simp_rw [hdist]
  calc
    _ = (∑ i, Real.sin (g i)) / 2 +
          (c / 2) * ∑ i, (1 - Real.cos (g i)) := by
      rw [← Finset.mul_sum]
      ring
    _ = ∑ i, (Real.sin (g i) / 2 + c / 2 * (1 - Real.cos (g i))) := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    _ = ∑ i, gapValue c (g i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold gapValue
      ring

/-- Convex winding lower bound in radians.  The sharp constant is attained
by the equally spaced cycle; coincident neighboring anchors are allowed. -/
theorem windingArea_lower_two_pi (next : Fin b → Fin b) (c : ℝ)
    (q : Fin b → Point) (θ g : Fin b → ℝ) {cap : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) (hcap : cap ≤ Real.pi / 2)
    (hcurv : Real.sin cap ≤ c * Real.cos cap)
    (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hsin : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (g i))
    (hcos : ∀ i, Real.cos (θ (next i) - θ i) = Real.cos (g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ cap) (hs : ∑ i, g i = 2 * Real.pi) :
    (b : ℝ) / 2 * (Real.sin (2 * Real.pi / b) +
      c * (1 - Real.cos (2 * Real.pi / b))) ≤ windingArea next c q := by
  rw [windingArea_eq_sum next c q θ g hq hsin hcos]
  calc
    _ = (b : ℝ) * gapValue c (2 * Real.pi / b) := by unfold gapValue; ring
    _ ≤ _ := gapSum_lower g hb hc hcap hcurv hg hs

theorem curvature_of_tan {c cap : ℝ} (hcap0 : 0 ≤ cap)
    (hcap : cap < Real.pi / 2) (hc : Real.tan cap ≤ c) :
    0 ≤ c ∧ Real.sin cap ≤ c * Real.cos cap := by
  have hcos : 0 < Real.cos cap :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hcap⟩
  have hsin : 0 ≤ Real.sin cap :=
    Real.sin_nonneg_of_nonneg_of_le_pi hcap0 (by linarith [Real.pi_pos])
  have htan : 0 ≤ Real.tan cap := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin hcos.le
  refine ⟨htan.trans hc, ?_⟩
  rw [Real.tan_eq_sin_div_cos] at hc
  exact (div_le_iff₀ hcos).mp hc

/-- Turn-coordinate form used by the original responsibility ring. -/
theorem windingArea_lower_turns (next : Fin b → Fin b) (c : ℝ)
    (q : Fin b → Point) (θ g : Fin b → ℝ) {a : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) (ha : a ≤ 1 / 4)
    (hcurv : Real.sin (2 * Real.pi * a) ≤ c * Real.cos (2 * Real.pi * a))
    (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hsin : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (2 * Real.pi * g i))
    (hcos : ∀ i, Real.cos (θ (next i) - θ i) = Real.cos (2 * Real.pi * g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ a) (hs : ∑ i, g i = 1) :
    (b : ℝ) / 2 * (Real.sin (2 * Real.pi / b) +
      c * (1 - Real.cos (2 * Real.pi / b))) ≤ windingArea next c q := by
  have hcap : 2 * Real.pi * a ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hgr (i : Fin b) : 0 ≤ 2 * Real.pi * g i ∧
      2 * Real.pi * g i ≤ 2 * Real.pi * a :=
    ⟨mul_nonneg (by positivity) (hg i).1,
      mul_le_mul_of_nonneg_left (hg i).2 (by positivity)⟩
  have hsum : ∑ i, 2 * Real.pi * g i = 2 * Real.pi := by
    rw [← Finset.mul_sum, hs, mul_one]
  exact windingArea_lower_two_pi next c q θ (fun i => 2 * Real.pi * g i)
    hb hc hcap hcurv hq hsin hcos hgr hsum

/-- The hypothesis from the written theorem, `c ≥ tan(2πa)`, supplies
the full curvature premise.  The lower cap constraint is kept explicit. -/
theorem windingArea_lower_turns_of_tan (next : Fin b → Fin b) (c : ℝ)
    (q : Fin b → Point) (θ g : Fin b → ℝ) {a : ℝ} (hb : 0 < b)
    (ha0 : 1 / (b : ℝ) ≤ a) (ha : a < 1 / 4)
    (hc : Real.tan (2 * Real.pi * a) ≤ c)
    (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hsin : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (2 * Real.pi * g i))
    (hcos : ∀ i, Real.cos (θ (next i) - θ i) = Real.cos (2 * Real.pi * g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ a) (hs : ∑ i, g i = 1) :
    (b : ℝ) / 2 * (Real.sin (2 * Real.pi / b) +
      c * (1 - Real.cos (2 * Real.pi / b))) ≤ windingArea next c q := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have ha_nonneg : 0 ≤ a := (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hbR.le).trans ha0
  have hcap0 : 0 ≤ 2 * Real.pi * a := by positivity
  have hcap : 2 * Real.pi * a < Real.pi / 2 := by nlinarith [Real.pi_pos]
  obtain ⟨hc0, hcurv⟩ := curvature_of_tan hcap0 hcap hc
  exact windingArea_lower_turns next c q θ g hb hc0 ha.le hcurv hq hsin hcos hg hs

theorem cycleConductance_sym (next : Fin b → Fin b) (debit : ℚ) (i j : Fin b) :
    cycleConductance next debit i j = cycleConductance next debit j i := by
  unfold cycleConductance
  ring

theorem debitedResponse_sym (next : Fin b → Fin b) (debit : ℚ)
    (W : Fin b → Fin b → ℚ) (hW : ∀ i j, W i j = W j i) (i j : Fin b) :
    debitedResponse next debit W i j = debitedResponse next debit W j i := by
  unfold debitedResponse
  rw [hW i j, cycleConductance_sym next debit i j]

theorem networkEnergy_cycle (next : Fin b → Fin b) (debit : ℚ) (q : Fin b → Point) :
    networkEnergy (fun i j => (cycleConductance next debit i j : ℝ)) q =
      (debit : ℝ) * ∑ i, sqDist (q i) (q (next i)) := by
  have hforward : (∑ i, ∑ j,
      ((if next i = j then debit else 0 : ℚ) : ℝ) * sqDist (q i) (q j)) =
      (debit : ℝ) * ∑ i, sqDist (q i) (q (next i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (next i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hbackward : (∑ i, ∑ j,
      ((if next j = i then debit else 0 : ℚ) : ℝ) * sqDist (q i) (q j)) =
      (debit : ℝ) * ∑ i, sqDist (q i) (q (next i)) := by
    rw [Finset.sum_comm]
    have hdist (i j : Fin b) : sqDist (q j) (q i) = sqDist (q i) (q j) := by
      unfold sqDist
      ring
    calc
      _ = ∑ i, ∑ j,
          ((if next i = j then debit else 0 : ℚ) : ℝ) * sqDist (q i) (q j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hdist i j]
      _ = _ := hforward
  unfold networkEnergy cycleConductance
  simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [hforward, hbackward]
  ring

theorem networkEnergy_debitedResponse (next : Fin b → Fin b) (debit : ℚ)
    (W : Fin b → Fin b → ℚ) (q : Fin b → Point) :
    networkEnergy (fun i j => (debitedResponse next debit W i j : ℝ)) q =
      networkEnergy (fun i j => (W i j : ℝ)) q -
        (debit : ℝ) * ∑ i, sqDist (q i) (q (next i)) := by
  have hsub : networkEnergy (fun i j => (debitedResponse next debit W i j : ℝ)) q =
      networkEnergy (fun i j => (W i j : ℝ)) q -
        networkEnergy (fun i j => (cycleConductance next debit i j : ℝ)) q := by
    unfold networkEnergy debitedResponse
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsub, networkEnergy_cycle]

/-- An outward-rounded debit makes the matrix condition stronger.  Prices
are paid exactly as checked, including signed prices. -/
theorem windingArea_le_of_quad_debit (next : Fin b → Fin b) (scale c debit : ℚ)
    (W : Fin b → Fin b → ℚ) (price : Fin b → ℚ) (q : Fin b → Point)
    (hsym : ∀ i j, W i j = W j i) (hunit : ∀ i, sqNorm (q i) = 1)
    (hdebit : scale * c / 4 ≤ debit)
    (hquad : ∀ x, 0 ≤ quad (fun i j =>
      (DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.responseMatrix next scale debit W price i j : ℝ)) x) :
    (scale : ℝ) * windingArea next (c : ℝ) q ≤
      networkEnergy (fun i j => (W i j : ℝ)) q + ∑ i, (price i : ℝ) := by
  have harea := area_le_of_quad next scale (debitedResponse next debit W) price q
    (debitedResponse_sym next debit W hsym) hunit hquad
  rw [networkEnergy_debitedResponse] at harea
  have hsum0 : 0 ≤ ∑ i, sqDist (q i) (q (next i)) := by
    apply Finset.sum_nonneg
    intro i _
    unfold sqDist
    positivity
  have hdebitR : (scale : ℝ) * (c : ℝ) / 4 ≤ (debit : ℝ) := by
    exact_mod_cast hdebit
  have hpay := mul_le_mul_of_nonneg_right hdebitR hsum0
  unfold windingArea
  nlinarith only [harea, hpay]

/-- Exact rational cycle price, with no outward-rounding remainder. -/
theorem windingArea_le_of_quad (next : Fin b → Fin b) (scale c : ℚ)
    (W : Fin b → Fin b → ℚ) (price : Fin b → ℚ) (q : Fin b → Point)
    (hsym : ∀ i j, W i j = W j i) (hunit : ∀ i, sqNorm (q i) = 1)
    (hquad : ∀ x, 0 ≤ quad (fun i j =>
      (DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix.responseMatrix next scale (scale * c / 4) W price i j : ℝ)) x) :
    (scale : ℝ) * windingArea next (c : ℝ) q ≤
      networkEnergy (fun i j => (W i j : ℝ)) q + ∑ i, (price i : ℝ) :=
  windingArea_le_of_quad_debit next scale c (scale * c / 4) W price q hsym hunit le_rfl hquad

end
end DiskCovering.N23.Lower.Geometry.ConvexWindingArea
