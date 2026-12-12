module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
A global replacement for the derivative/extremum proof of the repeated-owner
charge in SUPPORTED_CORE.md.  All T > 2 are covered, including both unbounded
ends.  The finite object is four rational quartic positivity certificates;
neither a sample of T nor an approximate maximizer is used.

This file proves only the repeated-owner charge.  Existence of a genuine
supported cycle and the F/J capacity semantics are separate obligations.
-/

namespace DiskCovering.N20.Lower.Classification.RepeatGap

structure Quartic where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  deriving DecidableEq, Repr

def Quartic.scale (q : Quartic) (s : ℚ) : Quartic :=
  ⟨s*q.c0, s*q.c1, s*q.c2, s*q.c3, s*q.c4⟩

noncomputable def Quartic.eval (q : Quartic) (x : ℝ) : ℝ :=
  q.c0 + q.c1*x + q.c2*x^2 + q.c3*x^3 + q.c4*x^4

theorem Quartic.eval_scale (q : Quartic) (s : ℚ) (x : ℝ) :
    (q.scale s).eval x = (s : ℝ)*q.eval x := by
  simp only [Quartic.scale, Quartic.eval, Rat.cast_mul]
  ring

structure BernsteinCertificate where
  lo : ℚ
  hi : ℚ
  b : Quartic
  deriving DecidableEq, Repr

/-- Power coefficients of the unnormalized quartic Bernstein expression. -/
def BernsteinCertificate.expand (c : BernsteinCertificate) : Quartic :=
  let a := c.lo
  let b := c.hi
  let q := c.b
  ⟨q.c0*b^4 - 4*q.c1*a*b^3 + 6*q.c2*a^2*b^2 - 4*q.c3*a^3*b + q.c4*a^4,
   -4*q.c0*b^3 + 4*q.c1*(b^3+3*a*b^2) - 12*q.c2*(a*b^2+a^2*b) +
     4*q.c3*(3*a^2*b+a^3) - 4*q.c4*a^3,
   6*q.c0*b^2 - 12*q.c1*(b^2+a*b) + 6*q.c2*(b^2+4*a*b+a^2) -
     12*q.c3*(a*b+a^2) + 6*q.c4*a^2,
   -4*q.c0*b + 4*q.c1*(3*b+a) - 12*q.c2*(a+b) +
     4*q.c3*(b+3*a) - 4*q.c4*a,
   q.c0 - 4*q.c1 + 6*q.c2 - 4*q.c3 + q.c4⟩

noncomputable def BernsteinCertificate.eval (c : BernsteinCertificate) (x : ℝ) : ℝ :=
  c.b.c0*((c.hi : ℝ)-x)^4 +
  4*c.b.c1*(x-c.lo)*((c.hi : ℝ)-x)^3 +
  6*c.b.c2*(x-c.lo)^2*((c.hi : ℝ)-x)^2 +
  4*c.b.c3*(x-c.lo)^3*((c.hi : ℝ)-x) + c.b.c4*(x-c.lo)^4

theorem BernsteinCertificate.expand_eval (c : BernsteinCertificate) (x : ℝ) :
    c.expand.eval x = c.eval x := by
  simp only [BernsteinCertificate.expand, Quartic.eval, BernsteinCertificate.eval]
  push_cast
  ring

def BernsteinCertificate.check (q : Quartic) (c : BernsteinCertificate) : Bool :=
  decide (c.lo < c.hi ∧ 0 < c.b.c0 ∧ 0 < c.b.c1 ∧ 0 < c.b.c2 ∧
    0 < c.b.c3 ∧ 0 < c.b.c4 ∧ c.expand = q.scale ((c.hi-c.lo)^4))

theorem BernsteinCertificate.sound (q : Quartic) (c : BernsteinCertificate)
    (hc : c.check q = true) {x : ℝ}
    (hlo : (c.lo : ℝ) ≤ x) (hhi : x ≤ (c.hi : ℝ)) : 0 < q.eval x := by
  unfold BernsteinCertificate.check at hc
  obtain ⟨hab,h0,h1,h2,h3,h4,he⟩ := of_decide_eq_true hc
  have habR : (c.lo : ℝ) < c.hi := by exact_mod_cast hab
  have h0R : (0 : ℝ) < c.b.c0 := by exact_mod_cast h0
  have h1R : (0 : ℝ) < c.b.c1 := by exact_mod_cast h1
  have h2R : (0 : ℝ) < c.b.c2 := by exact_mod_cast h2
  have h3R : (0 : ℝ) < c.b.c3 := by exact_mod_cast h3
  have h4R : (0 : ℝ) < c.b.c4 := by exact_mod_cast h4
  have hxa : 0 ≤ x-(c.lo : ℝ) := sub_nonneg.mpr hlo
  have hbx : 0 ≤ (c.hi : ℝ)-x := sub_nonneg.mpr hhi
  have hpositive : 0 < c.eval x := by
    by_cases hx : x = (c.hi : ℝ)
    · subst x
      have hw : 0 < (c.hi : ℝ)-c.lo := sub_pos.mpr habR
      simp only [BernsteinCertificate.eval, sub_self, zero_pow (by decide : 4 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_add, add_zero]
      positivity
    · have hbx' : 0 < (c.hi : ℝ)-x := sub_pos.mpr (lt_of_le_of_ne hhi hx)
      dsimp [BernsteinCertificate.eval]
      positivity
  have hidentity := congrArg (fun p : Quartic => p.eval x) he
  rw [c.expand_eval, Quartic.eval_scale] at hidentity
  have hw : (0 : ℝ) < ((c.hi-c.lo : ℚ) : ℝ)^4 := by
    have h : (0 : ℝ) < ((c.hi-c.lo : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
    positivity
  rw [Rat.cast_pow] at hidentity
  have hm : 0 < ((c.hi-c.lo : ℚ) : ℝ)^4*q.eval x := by
    rwa [← hidentity]
  by_contra! hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hw.le hn
  linarith only [hm,hnonpos]

structure RayCertificate where
  start : ℚ
  coefficient : Quartic
  deriving DecidableEq, Repr

/-- Translation of the actual target polynomial, computed over rationals. -/
def Quartic.translate (q : Quartic) (a : ℚ) : Quartic :=
  ⟨q.c0+q.c1*a+q.c2*a^2+q.c3*a^3+q.c4*a^4,
   q.c1+2*q.c2*a+3*q.c3*a^2+4*q.c4*a^3,
   q.c2+3*q.c3*a+6*q.c4*a^2,
   q.c3+4*q.c4*a,q.c4⟩

theorem Quartic.translate_eval (q : Quartic) (a : ℚ) (x : ℝ) :
    (q.translate a).eval (x-a) = q.eval x := by
  simp only [Quartic.translate, Quartic.eval]
  push_cast
  ring

def RayCertificate.check (q : Quartic) (c : RayCertificate) : Bool :=
  decide (0 < c.coefficient.c0 ∧ 0 ≤ c.coefficient.c1 ∧
    0 ≤ c.coefficient.c2 ∧ 0 ≤ c.coefficient.c3 ∧ 0 ≤ c.coefficient.c4 ∧
    c.coefficient = q.translate c.start)

theorem RayCertificate.sound (q : Quartic) (c : RayCertificate)
    (hc : c.check q = true) {x : ℝ} (hx : (c.start : ℝ) ≤ x) :
    0 < q.eval x := by
  unfold RayCertificate.check at hc
  obtain ⟨h0,h1,h2,h3,h4,he⟩ := of_decide_eq_true hc
  have h0R : (0 : ℝ) < c.coefficient.c0 := by exact_mod_cast h0
  have h1R : (0 : ℝ) ≤ c.coefficient.c1 := by exact_mod_cast h1
  have h2R : (0 : ℝ) ≤ c.coefficient.c2 := by exact_mod_cast h2
  have h3R : (0 : ℝ) ≤ c.coefficient.c3 := by exact_mod_cast h3
  have h4R : (0 : ℝ) ≤ c.coefficient.c4 := by exact_mod_cast h4
  have ht : 0 ≤ x-(c.start : ℝ) := sub_nonneg.mpr hx
  have hp : 0 < c.coefficient.eval (x-c.start) := by
    dsimp [Quartic.eval]
    positivity
  rwa [he, Quartic.translate_eval] at hp

def separationPolynomial : Quartic :=
  ⟨-6250000,6385000,-1630729,-133542,66771⟩

structure Certificate where
  first : BernsteinCertificate
  second : BernsteinCertificate
  third : BernsteinCertificate
  tail : RayCertificate
  deriving DecidableEq, Repr

def check (c : Certificate) : Bool :=
  decide (c.first.lo = 51/25 ∧ c.first.hi = c.second.lo ∧
    c.second.hi = c.third.lo ∧ c.third.hi = c.tail.start ∧
    c.first.check separationPolynomial = true ∧
    c.second.check separationPolynomial = true ∧
    c.third.check separationPolynomial = true ∧
    c.tail.check separationPolynomial = true)

def actual : Certificate := {
  first := ⟨51/25,5/2,
    ⟨4544034296/390625,1556050959/31250,906295499/15000,
      4281579/80,673475/16⟩⟩
  second := ⟨5/2,3,
    ⟨673475/16,474735/16,285611/24,10947/2,31256⟩⟩
  third := ⟨3,4,
    ⟨31256,82821,1579343/6,739392,1745024⟩⟩
  tail := ⟨4,⟨1745024,4022528,3176783,934794,66771⟩⟩
}

theorem actual_check : check actual = true := by native_decide

theorem sound (c : Certificate) (hc : check c = true) {T : ℝ}
    (hT : (51/25 : ℝ) ≤ T) : 0 < separationPolynomial.eval T := by
  unfold check at hc
  obtain ⟨hstart,h12,h23,h34,h1,h2,h3,h4⟩ := of_decide_eq_true hc
  have hs : (c.first.lo : ℝ) ≤ T := by simpa [hstart] using hT
  by_cases hfirst : T ≤ (c.first.hi : ℝ)
  · exact c.first.sound separationPolynomial h1 hs hfirst
  have hsecond : (c.second.lo : ℝ) ≤ T := by
    rw [← h12]
    exact (lt_of_not_ge hfirst).le
  by_cases hsecond' : T ≤ (c.second.hi : ℝ)
  · exact c.second.sound separationPolynomial h2 hsecond hsecond'
  have hthird : (c.third.lo : ℝ) ≤ T := by
    rw [← h23]
    exact (lt_of_not_ge hsecond').le
  by_cases hthird' : T ≤ (c.third.hi : ℝ)
  · exact c.third.sound separationPolynomial h3 hthird hthird'
  apply c.tail.sound separationPolynomial h4
  rw [← h34]
  exact (lt_of_not_ge hthird').le

theorem separationPolynomial_pos {T : ℝ} (hT : (51/25 : ℝ) ≤ T) :
    0 < separationPolynomial.eval T := sound actual actual_check hT

theorem cosine_gate : Real.cos (Real.pi/15) < (1223/1250 : ℝ) := by
  have hc : Exact.Interval.RationalTrig.checkCosTurn (1/30) (9781/10000) (4891/5000) = true :=
    by native_decide
  have h := (Exact.Interval.RationalTrig.cosTurnBounds_sound (1/30) (9781/10000) (4891/5000) hc).2
  norm_num at h
  convert lt_of_le_of_lt h (by norm_num : (4891/5000 : ℝ) < 1223/1250) using 1
  congr 1
  ring

/-- The only radical elimination step.  No approximate square root occurs. -/
theorem radical_separation {T z : ℝ} (hT : 2 < T) (hz : 0 ≤ z)
    (hzsq : z^2 = (T-2)^2*T*(T+2)) :
    (1223/1250 : ℝ)*T*(T-1) < z+2 := by
  have hT0 : 0 < T := by linarith
  have hTm2 : 0 ≤ T-2 := by linarith
  by_cases hsmall : T ≤ 51/25
  · have hsquare : (T*(T-2))^2 ≤ z^2 := by
      rw [hzsq]
      have hp : 0 ≤ 2*T*(T-2)^2 := by positivity
      nlinarith only [hp]
    have hbase : 0 ≤ T*(T-2) := by positivity
    have hroot : T*(T-2) ≤ z := (sq_le_sq₀ hbase hz).mp hsquare
    have hprod : (2 : ℝ) ≤ T*(T-1) := by
      nlinarith [sq_nonneg (T-2)]
    nlinarith only [hroot,hprod,hsmall]
  · have hp := separationPolynomial_pos (le_of_lt (lt_of_not_ge hsmall))
    have hid : separationPolynomial.eval T =
        1562500*((T-2)^2*T*(T+2)-
          ((1223/1250 : ℝ)*T*(T-1)-2)^2) := by
      norm_num [separationPolynomial,Quartic.eval]
      ring
    have hs : ((1223/1250 : ℝ)*T*(T-1)-2)^2 < z^2 := by
      rw [hid] at hp
      rw [hzsq]
      nlinarith only [hp]
    have hlt : (1223/1250 : ℝ)*T*(T-1)-2 < z := by
      by_cases hl : 0 ≤ (1223/1250 : ℝ)*T*(T-1)-2
      · exact (sq_lt_sq₀ hl hz).mp hs
      · linarith only [hl,hz]
    linarith only [hlt]

noncomputable def angularGap (T : ℝ) : ℝ :=
  Real.arcsin (2/T)-Real.arcsin (1/(T-1))

theorem angularGap_nonneg {T : ℝ} (hT : 2 < T) : 0 ≤ angularGap T := by
  have ht : 0 < T := by linarith
  have ht' : 0 < T-1 := by linarith
  have hrat : 1/(T-1) ≤ 2/T := by
    apply (div_le_div_iff₀ ht' ht).2
    linarith
  exact sub_nonneg.mpr (Real.arcsin_le_arcsin hrat)

theorem cosine_angularGap_gt {T : ℝ} (hT : 2 < T) :
    (1223/1250 : ℝ) < Real.cos (angularGap T) := by
  have ht : 0 < T := by linarith
  have ht' : 0 < T-1 := by linarith
  have hx0 : (0 : ℝ) ≤ 2/T := by positivity
  have hy0 : (0 : ℝ) ≤ 1/(T-1) := by positivity
  have hx1 : (2 : ℝ)/T ≤ 1 := (div_le_iff₀ ht).2 (by linarith)
  have hy1 : (1 : ℝ)/(T-1) ≤ 1 := (div_le_iff₀ ht').2 (by linarith)
  let ca := Real.cos (Real.arcsin (2/T))
  let cb := Real.cos (Real.arcsin (1/(T-1)))
  have hca0 : 0 ≤ ca := Real.cos_arcsin_nonneg _
  have hcb0 : 0 ≤ cb := Real.cos_arcsin_nonneg _
  have hsa := Real.sin_arcsin (by linarith : (-1 : ℝ) ≤ 2/T) hx1
  have hsb := Real.sin_arcsin (by linarith : (-1 : ℝ) ≤ 1/(T-1)) hy1
  have hca : ca^2 = 1-(2/T)^2 := by
    have h := Real.sin_sq_add_cos_sq (Real.arcsin (2/T))
    rw [hsa] at h
    dsimp [ca]
    linarith only [h]
  have hcb : cb^2 = 1-(1/(T-1))^2 := by
    have h := Real.sin_sq_add_cos_sq (Real.arcsin (1/(T-1)))
    rw [hsb] at h
    dsimp [cb]
    linarith only [h]
  let z := T*(T-1)*ca*cb
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzsq : z^2 = (T-2)^2*T*(T+2) := by
    dsimp [z]
    simp only [mul_pow,hca,hcb]
    field_simp [ne_of_gt ht,ne_of_gt ht']
    ring
  have hcos : T*(T-1)*Real.cos (angularGap T) = z+2 := by
    rw [angularGap,Real.cos_sub,hsa,hsb]
    dsimp [z,ca,cb]
    field_simp [ne_of_gt ht,ne_of_gt ht']
  have hsep := radical_separation hT hz hzsq
  rw [← hcos] at hsep
  have hden : 0 < T*(T-1) := mul_pos ht ht'
  apply (mul_lt_mul_iff_right₀ hden).mp
  calc
    T*(T-1)*(1223/1250 : ℝ) = (1223/1250 : ℝ)*T*(T-1) := by ring
    _ < T*(T-1)*Real.cos (angularGap T) := hsep

theorem angularGap_lt_pi_div_fifteen {T : ℝ} (hT : 2 < T) :
    angularGap T < Real.pi/15 := by
  have hgap0 := angularGap_nonneg hT
  have ht' : 0 < T - 1 := by linarith
  have hy0 : 0 ≤ Real.arcsin (1/(T-1)) :=
    Real.arcsin_nonneg.mpr (div_nonneg zero_le_one ht'.le)
  have hgapPi : angularGap T ≤ Real.pi := by
    have h := Real.arcsin_le_pi_div_two (2/T)
    dsimp [angularGap]
    linarith [Real.pi_pos]
  have hcos := cosine_angularGap_gt hT
  have hgate := cosine_gate
  by_contra! hn
  by_cases he : angularGap T = Real.pi/15
  · rw [he] at hcos
    linarith
  · have hlt : Real.pi/15 < angularGap T := lt_of_le_of_ne hn (Ne.symm he)
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by positivity : (0 : ℝ) ≤ Real.pi/15) hgapPi hlt
    linarith

/-- The exact uniform charge in turns.  It is valid on the entire real ray. -/
theorem repeat_gap {T : ℝ} (hT : 2 < T) :
    0 ≤ Real.arcsin (2/T)/Real.pi - Real.arcsin (1/(T-1))/Real.pi ∧
    Real.arcsin (2/T)/Real.pi - Real.arcsin (1/(T-1))/Real.pi < 1/15 := by
  rw [← sub_div]
  change 0 ≤ angularGap T/Real.pi ∧ angularGap T/Real.pi < 1/15
  constructor
  · exact div_nonneg (angularGap_nonneg hT) Real.pi_pos.le
  · apply (div_lt_iff₀ Real.pi_pos).2
    convert angularGap_lt_pi_div_fifteen hT using 1
    ring

/-- The physical inner radial branch, using turns as in the actual inputs. -/
noncomputable def radialT (U a : ℝ) : ℝ :=
  (Real.cos (Real.pi*a)-Real.sqrt (U^2-Real.sin (Real.pi*a)^2))/U

theorem radialT_gt_two {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi) : 2 < radialT U a := by
  have hU1 : U ≤ 1 := by linarith
  have htheta0 : 0 ≤ Real.pi*a := mul_nonneg Real.pi_pos.le ha0
  have htheta : Real.pi*a ≤ Real.arcsin U := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha
    nlinarith only [h]
  have hthetaHalf : Real.pi*a ≤ Real.pi/2 :=
    htheta.trans (Real.arcsin_le_pi_div_two U)
  have hsin0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi htheta0 (by linarith [Real.pi_pos])
  have hsinU : Real.sin (Real.pi*a) ≤ U := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*a)
      (Real.arcsin_le_pi_div_two U) htheta
    rwa [Real.sin_arcsin (by linarith : (-1 : ℝ) ≤ U) hU1] at h
  have hrad : 0 ≤ U^2-Real.sin (Real.pi*a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsinU) (add_nonneg hU0.le hsin0)]
  let w := Real.sqrt (U^2-Real.sin (Real.pi*a)^2)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hwsq : w^2 = U^2-Real.sin (Real.pi*a)^2 := Real.sq_sqrt hrad
  have hwU : w ≤ U := by
    apply (sq_le_sq₀ hw0 hU0.le).mp
    rw [hwsq]
    nlinarith [sq_nonneg (Real.sin (Real.pi*a))]
  have hcos0 : 0 ≤ Real.cos (Real.pi*a) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hthetaHalf⟩
  have hright : 0 ≤ 1-U+w := by linarith
  have hsquare : (1-U+w)^2 ≤ Real.cos (Real.pi*a)^2 := by
    have hprod := mul_nonneg (by linarith : 0 ≤ 1-U) (sub_nonneg.mpr hwU)
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*a)]
  have hlower := (sq_le_sq₀ hright hcos0).mp hsquare
  apply (lt_div_iff₀ hU0).2
  change 2*U < Real.cos (Real.pi*a)-w
  linarith

/-- Uniform repeat charge bound on the full closed physical arc domain,
including a=0 and a=asin(U)/π. -/
theorem physical_repeat_gap {U a : ℝ} (hU0 : 0 < U) (hU : U < 1/3)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.arcsin U/Real.pi) :
    0 ≤ Real.arcsin (2/radialT U a)/Real.pi -
      Real.arcsin (1/(radialT U a-1))/Real.pi ∧
    Real.arcsin (2/radialT U a)/Real.pi -
      Real.arcsin (1/(radialT U a-1))/Real.pi < 1/15 :=
  repeat_gap (radialT_gt_two hU0 hU ha0 ha)

end DiskCovering.N20.Lower.Classification.RepeatGap
