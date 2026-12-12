module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
First-order closure by algebraic dual numbers.  These are virtual motions;
the proof does not require a differentiable curve or the implicit function
theorem.  N11 uses the two proportional seeds (dx,db)=(x,0),(0,b), matching
the three already generated identities N=x*N_x=b*N_b=0 directly.
-/

namespace DiskCovering.N11.Lower.Exact.DualNormClosure

noncomputable section

abbrev Jet := DualNumber ℝ

def seed (a da : ℝ) : Jet := (a, da)

/-- A dual number with nonzero constant part is cancellable.  Merely being
nonzero would not be sufficient in this ring. -/
theorem zero_of_mul_right {a b : Jet} (h : a * b = 0) (hb : b.fst ≠ 0) :
    a = 0 := by
  have hf := congrArg TrivSqZeroExt.fst h
  have ha : a.fst = 0 :=
    (mul_eq_zero.mp (show a.fst * b.fst = 0 by simpa using hf)).resolve_right hb
  have hs := congrArg TrivSqZeroExt.snd h
  have ht : a.snd * b.fst = 0 := by
    simpa only [DualNumber.snd_mul, TrivSqZeroExt.snd_zero, ha,
      zero_mul, zero_add] using hs
  exact TrivSqZeroExt.ext ha ((mul_eq_zero.mp ht).resolve_right hb)

/-- The scalar branch test forces the entire first-order closure to vanish.
The norm identity is assumed as an identity of dual numbers, and in N11 is
obtained by evaluating the exact polynomial trace in this commutative ring. -/
theorem closure_zero
    {A C D w W G : Jet}
    (hn : A ^ 2 - C ^ 2 * W = 0)
    (hw : w ^ 2 = W)
    (hwpos : 0 ≤ w.fst)
    (hbranch : A.fst * C.fst < 0)
    (hD : D.fst ≠ 0)
    (hG : G * D = A + C * w) : G = 0 := by
  have hfactor : (A + C * w) * (A - C * w) = 0 := by
    calc
      _ = A ^ 2 - C ^ 2 * W := by rw [← hw]; ring
      _ = 0 := hn
  have hother : (A - C * w).fst ≠ 0 := by
    intro hz
    have he : A.fst = C.fst * w.fst := by
      have ht : A.fst - C.fst * w.fst = 0 := by simpa using hz
      linarith only [ht]
    have hp : 0 ≤ A.fst * C.fst := by
      rw [he]
      have ht := mul_nonneg (sq_nonneg C.fst) hwpos
      nlinarith only [ht]
    exact (not_lt_of_ge hp) hbranch
  have hnum : A + C * w = 0 := zero_of_mul_right hfactor hother
  exact zero_of_mul_right (hG.trans hnum) hD

/-- A square root lifted to first order uses an explicit algebraic tangent.
Only its positive scalar value is needed; no differentiation theorem appears. -/
def sqrtJet (a : Jet) : Jet :=
  (Real.sqrt a.fst, a.snd / (2 * Real.sqrt a.fst))

theorem sqrtJet_sq (a : Jet) (ha : 0 < a.fst) : sqrtJet a ^ 2 = a := by
  apply TrivSqZeroExt.ext
  · change (Real.sqrt a.fst) ^ 2 = a.fst
    exact Real.sq_sqrt ha.le
  · have hs : Real.sqrt a.fst ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    rw [pow_two, DualNumber.snd_mul]
    simp only [sqrtJet, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
    field_simp [hs]
    ring

/-- Proportional seeds turn polynomial first-order coefficients into Euler
weights: x^n has coefficient n*x^n, including the constant case n=0. -/
theorem snd_pow_proportional (a : ℝ) (n : ℕ) :
    ((seed a a) ^ n).snd = (n : ℝ) * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, DualNumber.snd_mul, ih]
    change a ^ n * a + (↑n * a ^ n) * a = ↑(n + 1) * a ^ (n + 1)
    push_cast
    ring

/-- Extracting the first-order coefficient of a fixed squared rod gives
precisely the virtual-work equation needed by the stress argument. -/
theorem rod_virtual_work
    (p q : Jet × Jet) (t : ℝ)
    (h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = TrivSqZeroExt.inl t) :
    (p.1.fst - q.1.fst) * (p.1.snd - q.1.snd) +
      (p.2.fst - q.2.fst) * (p.2.snd - q.2.snd) = 0 := by
  have hs := congrArg TrivSqZeroExt.snd h
  simp only [pow_two, TrivSqZeroExt.snd_add, DualNumber.snd_mul,
    TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl] at hs
  nlinarith only [hs]

/-- Unit-circle constraints give tangent virtual velocities at the anchors. -/
theorem anchor_virtual_work
    (p : Jet × Jet) (h : p.1 ^ 2 + p.2 ^ 2 = 1) :
    p.1.fst * p.1.snd + p.2.fst * p.2.snd = 0 := by
  have hs := congrArg TrivSqZeroExt.snd h
  simp only [pow_two, TrivSqZeroExt.snd_add, DualNumber.snd_mul,
    TrivSqZeroExt.snd_one] at hs
  nlinarith only [hs]

/-- The two omitted force equations are recovered from the two proportional
virtual motions.  Their coefficients need no interval determinant check. -/
theorem recover_two_axis_forces
    {x b R F₀ F₁ : ℝ} (hx : x ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0)
    (hworkX : (-2 * x / R) * F₀ = 0)
    (hworkB : (b / R) * (F₀ + F₁) = 0) : F₀ = 0 ∧ F₁ = 0 := by
  have hcoefX : -2 * x / R ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hx) hR
  have hcoefB : b / R ≠ 0 := div_ne_zero hb hR
  have hzero : F₀ = 0 := (mul_eq_zero.mp hworkX).resolve_left hcoefX
  have hsum : F₀ + F₁ = 0 := (mul_eq_zero.mp hworkB).resolve_left hcoefB
  exact ⟨hzero, by simpa [hzero] using hsum⟩

end

end DiskCovering.N11.Lower.Exact.DualNormClosure
