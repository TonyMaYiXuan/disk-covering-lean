module

public import DiskCovering.N25.Lower.Candidate.SixthPhase

@[expose] public section

/-! Soundness of every rational enclosure used by the sixth-order gate.
The trigonometric inputs, algebraic Fourier coefficients, Taylor radius,
polynomial table, and discarded seventh-order remainder are all linked to
the actual continuous functions. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth
open Root (radius radius_nonneg)

open scoped BigOperators
open Exact.Interval Exact.Certificate.FiniteChecks
noncomputable section

theorem checkExprSubset_sound (e : Exact.Certificate.FiniteChecks.Expr 1) (a b : Bounds)
    (he : checkExprSubset e a b = true) (x : ℝ) (hx : Contains a x) :
    Contains b (e.eval (fun _ => x)) := by
  unfold checkExprSubset at he
  cases hb : e.enclosure (fun _ => a) with
  | none => simp [hb] at he
  | some q =>
    have hsub : CheckSubset q b := of_decide_eq_true (by simpa [hb] using he)
    exact Exact.Interval.subset hsub (e.enclosure_sound (fun _ => a) (fun _ => x)
      (fun _ => hx) hb)

theorem radiusBounds_contains (c : Certificate) (m : Mode) :
    Contains (radiusBounds (radiusClass c m)) (radius c m) := by
  have hp := Exact.Interval.ScalarTrigInterval.pi_contains
  have hs : 0 ≤ (surplus : ℝ) := surplus_pos.le
  have hr : 0 ≤ (radiusClass c m : ℝ) := Nat.cast_nonneg _
  constructor
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp.1 hs) hr
    simpa [radiusBounds,radius] using h
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp.2 hs) hr
    simpa [radiusBounds,radius] using h

private theorem centered_error (u : ℤ) (S : ℕ) (x : ℝ)
    (hx : Contains ⟨(((u-2 : ℤ) : ℚ)/(S : ℚ)),
      (((u+2 : ℤ) : ℚ)/(S : ℚ))⟩ x) :
    |x-(u : ℝ)/(S : ℝ)| ≤ 2/(S : ℝ) := by
  rcases hx with ⟨hl,hu⟩
  push_cast at hl hu
  simp only [sub_div,add_div] at hl hu
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

theorem table_errors (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htables : checkTables c = true)
    (m : Mode) (p n : ℕ) (hpn : p+n ≤ 6) :
    |evenPolynomial (radius c m) p n-
      ((table c (radiusClass c m) p n).1 : ℝ)/(tableScale : ℝ)| ≤ 2/(tableScale : ℝ) ∧
    |oddPolynomial (radius c m) p n-
      ((table c (radiusClass c m) p n).2 : ℝ)/(tableScale : ℝ)| ≤ 2/(tableScale : ℝ) := by
  have ht := (of_decide_eq_true htables)
    (⟨radiusClass c m,(phase_metadata c f hphase m).1⟩ : Fin 3)
    (⟨p,by omega⟩ : Fin 7) (⟨n,by omega⟩ : Fin 7) hpn
  have hc := checkExprSubset_sound (evenExpr p n) _ _ ht.1 _ (radiusBounds_contains c m)
  have hs := checkExprSubset_sound (oddExpr p n) _ _ ht.2 _ (radiusBounds_contains c m)
  rw [evenExpr_eval] at hc
  rw [oddExpr_eval] at hs
  exact ⟨centered_error _ _ _ hc,centered_error _ _ _ hs⟩

theorem trig_contains (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htrig : checkTrig c = true) (m : Mode) :
    Contains (sineInterval c (trigIndex c m)) (Real.sin (center c m)) ∧
    Contains (cosineInterval c (trigIndex c m)) (Real.cos (center c m)) := by
  have hrow : checkTrigRow (trigRow c (trigIndex c m)) = true :=
    (of_decide_eq_true htrig)
      ⟨trigIndex c m,(phase_metadata c f hphase m).2.1⟩
  obtain ⟨hs,hc⟩ := (Bool.and_eq_true_iff).mp hrow
  have hsR := Exact.Interval.RationalTrig.sinTurnBounds_sound
    (trigRow c (trigIndex c m)).1
    (((trigRow c (trigIndex c m)).2.1-2 : ℚ)/trigScale)
    (((trigRow c (trigIndex c m)).2.1+2 : ℚ)/trigScale) hs
  have hcR := Exact.Interval.RationalTrig.cosTurnBounds_sound
    (trigRow c (trigIndex c m)).1
    (((trigRow c (trigIndex c m)).2.2-2 : ℚ)/trigScale)
    (((trigRow c (trigIndex c m)).2.2+2 : ℚ)/trigScale) hc
  rw [center_sin c f hphase,center_cos c f hphase]
  exact ⟨hsR,hcR⟩

theorem coefficientBounds_contains (f : FourierCertificate) (m : Mode) :
    Contains (coefficientBounds f m) (coefficient f m) :=
  Upper.QuadraticPair.real_bounds (coefficientQ f m)

theorem rounded_errors (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htrig : checkTrig c = true)
    (hrounded : checkRounded c f = true) (m : Mode) :
    |-coefficient f m*Real.cos (center c m)-
      (roundedCos c m : ℝ)/(coefficientScale : ℝ)| ≤ 2/(coefficientScale : ℝ) ∧
    |coefficient f m*Real.sin (center c m)-
      (roundedSin c m : ℝ)/(coefficientScale : ℝ)| ≤ 2/(coefficientScale : ℝ) := by
  simp only [checkRounded, Finset.checkAll_eq_true, Finset.mem_univ, true_implies,
    decide_eq_true_eq] at hrounded
  have h := hrounded m
  obtain ⟨hs,hc⟩ := trig_contains c f hphase htrig m
  have hC := coefficientBounds_contains f m
  have hcos := Exact.Interval.subset h.1
    (Exact.Certificate.FiniteChecks.negHull_sound (Exact.Certificate.FiniteChecks.mulHull_sound hC hc))
  have hsin := Exact.Interval.subset h.2.1 (Exact.Certificate.FiniteChecks.mulHull_sound hC hs)
  constructor
  · have hbound := centered_error (roundedCos c m) coefficientScale _ hcos
    simpa only [neg_mul] using hbound
  · exact centered_error (roundedSin c m) coefficientScale _ hsin

theorem boundAbs_sound (b : Bounds) (x : ℝ) (hx : Contains b x) :
    |x| ≤ (boundAbs b : ℝ) := by
  have hleft : |(b.lo : ℝ)| ≤ (boundAbs b : ℝ) := by
    exact_mod_cast (le_max_left |b.lo| |b.hi|)
  have hright : |(b.hi : ℝ)| ≤ (boundAbs b : ℝ) := by
    exact_mod_cast (le_max_right |b.lo| |b.hi|)
  exact Exact.Interval.abs_le hx (by linarith [neg_abs_le (b.lo : ℝ)])
    (by linarith [le_abs_self (b.hi : ℝ)])

theorem remainder_bound (c : Certificate) (f : FourierCertificate)
    (hrounded : checkRounded c f = true) (m : Mode) :
    |coefficient f m| * (radius c m)^7/5040 ≤
      (remainder c m : ℝ)/(coefficientScale : ℝ) := by
  have hC := boundAbs_sound _ _ (coefficientBounds_contains f m)
  have hR := (radiusBounds_contains c m).2
  have hC0 : (0 : ℝ) ≤ (boundAbs (coefficientBounds f m) : ℝ) :=
    (abs_nonneg _).trans hC
  have hR0 : 0 ≤ radius c m := radius_nonneg c m
  have hupper :
      (boundAbs (coefficientBounds f m) : ℝ)*
        ((radiusBounds (radiusClass c m)).hi : ℝ)^7/5040 ≤
      (remainder c m : ℝ)/(coefficientScale : ℝ) := by
    simp only [checkRounded, Finset.checkAll_eq_true, Finset.mem_univ, true_implies,
      decide_eq_true_eq] at hrounded
    exact_mod_cast (hrounded m).2.2.2
  apply le_trans _ hupper
  gcongr

theorem roundingError_nonneg (c : Certificate) (m : Mode) :
    (0 : ℝ) ≤ (roundingError c m : ℝ) := by
  unfold roundingError
  positivity

theorem table_absolute_bounds (c : Certificate) (f : FourierCertificate)
    (hbudget : checkBudget c f = true) (m : Mode) (p n : ℕ) (hpn : p+n ≤ 6) :
    |((table c (radiusClass c m) p n).1 : ℝ)| ≤ (maxCos c (radiusClass c m) : ℝ) ∧
    |((table c (radiusClass c m) p n).2 : ℝ)| ≤ (maxSin c (radiusClass c m) : ℝ) := by
  have h := (of_decide_eq_true ((Bool.and_eq_true_iff).mp hbudget).2) m
    (⟨p,by omega⟩ : Fin 7) (⟨n,by omega⟩ : Fin 7)
  have habs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
  constructor
  · rw [habs]
    exact_mod_cast h.1
  · rw [habs]
    exact_mod_cast h.2

theorem rounding_budget (c : Certificate) (f : FourierCertificate)
    (hbudget : checkBudget c f = true) :
    (∑ m : Mode, (roundingError c m : ℝ) *
      ∑ i : Fin 15, (frequency f m i.succ : ℝ)^2) ≤ (eta : ℝ) := by
  exact_mod_cast (of_decide_eq_true ((Bool.and_eq_true_iff).mp hbudget).1)

end
end DiskCovering.N25.Lower.Candidate.Sixth
