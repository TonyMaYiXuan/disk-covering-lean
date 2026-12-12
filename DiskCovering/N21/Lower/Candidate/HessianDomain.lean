module

public import DiskCovering.N21.Lower.Candidate.Hessian
meta import DiskCovering.N21.Lower.Candidate.Hessian

@[expose] public section

/-! From all 156 actual vertex matrices to the entire 13-gap cap.  The argument
uses the proved cap decomposition and scalar concavity, so boundary points and
all nonsymmetric competitors are included. -/

namespace DiskCovering.N21.Lower.Candidate.Hessian

open scoped BigOperators
open Exact.Interval Energy.Graph.GramDomination

noncomputable abbrev Domain (x : Fin 13 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ DiskCovering.N21.Lower.Candidate.AngleDomain.cap) ∧ ∑ i, x i = 1

theorem domain_mix (x y : Fin 13 → ℝ) (hx : Domain x) (hy : Domain y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Domain (fun i => a*x i+b*y i) := by
  constructor
  · intro i
    refine ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1), ?_⟩
    have h := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
      (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
    calc
      a * x i + b * y i ≤ a * DiskCovering.N21.Lower.Candidate.AngleDomain.cap + b * DiskCovering.N21.Lower.Candidate.AngleDomain.cap := h
      _ = DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by rw [← add_mul, hab, one_mul]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    simpa using hab

theorem span_nonneg (x : Fin 13 → ℝ) (hx : Domain x) (e : Fin 78) : 0 ≤ span x e :=
  Finset.sum_nonneg (fun i _ => (hx.1 i).1)

theorem span_le (x : Fin 13 → ℝ) (hx : Domain x) (e : Fin 78) :
    span x e ≤ (separation e : ℝ) * DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by
  calc
    span x e ≤ ∑ _i ∈ gapSet e, DiskCovering.N21.Lower.Candidate.AngleDomain.cap :=
      Finset.sum_le_sum (fun i _ => (hx.1 i).2)
    _ = _ := by simp [separation]

theorem span_lower (x : Fin 13 → ℝ) (hx : Domain x) (e : Fin 78) :
    1 - (13 - (separation e : ℝ)) * DiskCovering.N21.Lower.Candidate.AngleDomain.cap ≤ span x e := by
  classical
  have hcompl : ((gapSet e)ᶜ.card : ℝ) = 13 - (separation e : ℝ) := by
    have hcard : (gapSet e)ᶜ.card + (gapSet e).card = 13 := by
      simpa only [Fintype.card_fin] using Finset.card_compl_add_card (gapSet e)
    have hc : ((gapSet e)ᶜ.card : ℝ) + ((gapSet e).card : ℝ) = 13 := by exact_mod_cast hcard
    dsimp [separation]
    linarith
  have hu : (∑ i ∈ (gapSet e)ᶜ, x i) ≤ (13 - (separation e : ℝ)) * DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by
    calc
      (∑ i ∈ (gapSet e)ᶜ, x i) ≤ ∑ _i ∈ (gapSet e)ᶜ, DiskCovering.N21.Lower.Candidate.AngleDomain.cap :=
        Finset.sum_le_sum (fun i _ => (hx.1 i).2)
      _ = _ := by simp [hcompl]
  have hs : span x e + (∑ i ∈ (gapSet e)ᶜ, x i) = 1 := by
    rw [span, Finset.sum_add_sum_compl]
    exact hx.2
  linarith

theorem span_mix (x y : Fin 13 → ℝ) (a b : ℝ) (e : Fin 78) :
    span (fun i => a*x i+b*y i) e = a*span x e+b*span y e := by
  simp [span, Finset.sum_add_distrib, Finset.mul_sum]

private theorem argument_short (x : Fin 13 → ℝ) (hx : Domain x) (e : Fin 78)
    (hk : separation e ≤ 2) :
    2 * Real.pi * span x e ∈ Set.Icc 0 (Real.pi / 2) := by
  have hu := span_le x hx e
  have hkR : (separation e : ℝ) ≤ 2 := by exact_mod_cast hk
  have hc : (0 : ℝ) ≤ DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by norm_num
  have hu' : span x e ≤ 2 * DiskCovering.N21.Lower.Candidate.AngleDomain.cap := hu.trans (mul_le_mul_of_nonneg_right hkR hc)
  have hmul := mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 2*Real.pi)
  constructor
  · exact mul_nonneg (by positivity) (span_nonneg x hx e)
  · norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ] at hmul ⊢
    nlinarith [Real.pi_pos]

/-- Each scalar coefficient is concave as a function of all thirteen gaps. -/
theorem lower_mix (x y : Fin 13 → ℝ) (hx : Domain x) (hy : Domain y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (e : Fin 78) :
    a*lower (separation e) (2*Real.pi*span x e) +
      b*lower (separation e) (2*Real.pi*span y e) ≤
      lower (separation e) (2*Real.pi*span (fun i => a*x i+b*y i) e) := by
  have harg : 2*Real.pi*span (fun i => a*x i+b*y i) e =
      a*(2*Real.pi*span x e)+b*(2*Real.pi*span y e) := by rw [span_mix]; ring
  rw [harg]
  by_cases hk2 : separation e ≤ 2
  · simpa only [lower, ite_eq_left hk2, smul_eq_mul] using
      DiskCovering.N21.Lower.Candidate.CosineEnvelope.cos_concave.2 (argument_short x hx e hk2)
        (argument_short y hy e hk2) ha hb hab
  · by_cases hk3 : separation e = 3
    · let U : ℝ := 2*Real.pi*(3*DiskCovering.N21.Lower.Candidate.AngleDomain.cap)
      have hU : Real.pi/2 ≤ U := by
        dsimp [U]
        norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ]
        nlinarith [Real.pi_pos]
      have hmem (v : Fin 13 → ℝ) (hv : Domain v) :
          2*Real.pi*span v e ∈ Set.Icc 0 U := by
        constructor
        · exact mul_nonneg (by positivity) (span_nonneg v hv e)
        · have hh := span_le v hv e
          rw [hk3] at hh
          exact mul_le_mul_of_nonneg_left hh (by positivity)
      simpa only [lower, ite_eq_right hk2, ite_eq_left hk3, smul_eq_mul] using
        (DiskCovering.N21.Lower.Candidate.CosineEnvelope.clippedCos_concave U hU).2 (hmem x hx) (hmem y hy) ha hb hab
    · simp only [lower, ite_eq_right hk2, ite_eq_right hk3, DiskCovering.N21.Lower.Candidate.CosineEnvelope.tangent]
      have haeq : a = 1-b := by linarith
      rw [haeq]
      apply le_of_eq
      ring

/-- Loewner concavity, stated through quadratic forms so there is no hidden
matrix-order convention. -/
theorem matrix_mix (x y : Fin 13 → ℝ) (hx : Domain x) (hy : Domain y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (u : Fin 12 → ℝ) :
    a*quad (matrix x) u+b*quad (matrix y) u ≤
      quad (matrix (fun i => a*x i+b*y i)) u := by
  have hquad (z : Fin 13 → ℝ) : quad (matrix z) u =
      ∑ e : Fin 78, (2*DiskCovering.N21.Lower.Candidate.Response.conductance (pairs e).1 (pairs e).2 *
        lower (separation e) (2*Real.pi*span z e)) *
        (∑ i : Fin 12, (vector e i : ℝ)*u i)^2 :=
    quad_gram_identity (matrix z) (fun e i => (vector e i : ℝ))
      (fun e => 2*DiskCovering.N21.Lower.Candidate.Response.conductance (pairs e).1 (pairs e).2 *
        lower (separation e) (2*Real.pi*span z e)) (fun _ _ => rfl) u
  rw [hquad, hquad, hquad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have hc : 0 ≤ 2*DiskCovering.N21.Lower.Candidate.Response.conductance (pairs e).1 (pairs e).2 *
      (∑ i : Fin 12, (vector e i : ℝ)*u i)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (DiskCovering.N21.Lower.Candidate.Response.conductance_positive (pair_distinct e)).le)
      (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left (lower_mix x y hx hy a b ha hb hab e) hc
  convert hh using 1 <;> ring

/-- The finite 156-vertex certificate gives strict positivity at every point
of the closed cap simplex, including coincident adjacent anchors. -/
theorem positive_on_domain (x : Fin 13 → ℝ) (hx : Domain x)
    (u : Fin 12 → ℝ) (hu : u ≠ 0) : 0 < quad (matrix x) u := by
  let P : (Fin 13 → ℝ) → Prop := fun z => Domain z ∧ 0 < quad (matrix z) u
  have h : P x := by
    apply DiskCovering.N21.Lower.Candidate.AngleDomain.induction P
    · intro y z hy hz a b ha hb hab
      refine ⟨domain_mix y z hy.1 hz.1 a b ha hb hab, ?_⟩
      have hm := matrix_mix y z hy.1 hz.1 a b ha hb hab u
      have hp : 0 < a*quad (matrix y) u+b*quad (matrix z) u := by
        by_cases he : a=0
        · have hb1 : b=1 := by linarith
          simpa [he, hb1] using hz.2
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (lt_of_le_of_ne ha (Ne.symm he)) hy.2)
            (mul_nonneg hb hz.2.le)
      exact hp.trans_le hm
    · intro v
      exact ⟨DiskCovering.N21.Lower.Candidate.AngleDomain.point_in_domain v, vertex_positive v u hu⟩
    · exact hx.1
    · exact hx.2
  exact h.2

/-- The only endpoint comparison needed by the k=4 envelope. -/
def tangentFourCheck : Bool := decide (
  (lowerBox 4 (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ)).hi ≤ (cosBox (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ)).lo)

theorem actual_tangentFourCheck : tangentFourCheck = true := by native_decide

theorem tangent_four_left :
    DiskCovering.N21.Lower.Candidate.CosineEnvelope.tangent (2*Real.pi*4/13)
      (2*Real.pi*(1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.cap)) ≤ Real.cos (2*Real.pi*(1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.cap)) := by
  have ht := lowerBox_contains 4 (by norm_num) (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ) (by norm_num)
  have hc := cosBox_contains (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ) (by norm_num)
  have hq : (lowerBox 4 (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ)).hi ≤ (cosBox (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ)).lo :=
    of_decide_eq_true actual_tangentFourCheck
  have hR : ((lowerBox 4 (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ)).hi : ℝ) ≤
      ((cosBox (1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ)).lo : ℝ) := by exact_mod_cast hq
  have h := ht.2.trans (hR.trans hc.1)
  have harg : ((1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.capQ : ℚ) : ℝ) =
      1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.cap := by norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ]
  simpa [lower, harg] using h

theorem lower_le_cos (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 6) (t : ℝ)
    (_ht0 : 0 ≤ t) (htu : t ≤ (k : ℝ)*DiskCovering.N21.Lower.Candidate.AngleDomain.cap)
    (htl : 1-(13-(k : ℝ))*DiskCovering.N21.Lower.Candidate.AngleDomain.cap ≤ t) :
    lower k (2*Real.pi*t) ≤ Real.cos (2*Real.pi*t) := by
  rcases hk with ⟨hk1, hk6⟩
  interval_cases k
  · simp [lower]
  · simp [lower]
  · simpa [lower] using DiskCovering.N21.Lower.Candidate.CosineEnvelope.clippedCos_le_cos (2*Real.pi*t)
  · simp only [lower, show ¬ 4 ≤ 2 by decide, show ¬ (4:ℕ)=3 by decide, ite_false]
    apply DiskCovering.N21.Lower.Candidate.CosineEnvelope.tangent_le_cos_extended (2*Real.pi*(1-9*DiskCovering.N21.Lower.Candidate.AngleDomain.cap))
      (2*Real.pi*4/13) (2*Real.pi*t)
    · norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ]
      positivity
    · norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ]
      nlinarith [Real.pi_pos]
    · constructor <;> nlinarith [Real.pi_pos]
    · exact tangent_four_left
    · constructor
      · have h := mul_le_mul_of_nonneg_left htl (by positivity : 0 ≤ 2*Real.pi)
        norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ] at h ⊢
        exact h
      · have h := mul_le_mul_of_nonneg_left htu (by positivity : 0 ≤ 2*Real.pi)
        norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ] at h
        nlinarith [Real.pi_pos]
  · simp only [lower, show ¬ 5 ≤ 2 by decide, show ¬ (5:ℕ)=3 by decide, ite_false]
    apply DiskCovering.N21.Lower.Candidate.CosineEnvelope.tangent_le_cos_long
    · constructor <;> nlinarith [Real.pi_pos]
    · constructor
      · have h := mul_le_mul_of_nonneg_left htl (by positivity : 0 ≤ 2*Real.pi)
        norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ] at h
        nlinarith [Real.pi_pos]
      · have h := mul_le_mul_of_nonneg_left htu (by positivity : 0 ≤ 2*Real.pi)
        norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ] at h
        nlinarith [Real.pi_pos]
  · simp only [lower, show ¬ 6 ≤ 2 by decide, show ¬ (6:ℕ)=3 by decide, ite_false]
    apply DiskCovering.N21.Lower.Candidate.CosineEnvelope.tangent_le_cos_long
    · constructor <;> nlinarith [Real.pi_pos]
    · constructor
      · have h := mul_le_mul_of_nonneg_left htl (by positivity : 0 ≤ 2*Real.pi)
        norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ] at h
        nlinarith [Real.pi_pos]
      · have h := mul_le_mul_of_nonneg_left htu (by positivity : 0 ≤ 2*Real.pi)
        norm_num [DiskCovering.N21.Lower.Candidate.AngleDomain.cap, DiskCovering.N21.Lower.Candidate.AngleDomain.capQ] at h
        nlinarith [Real.pi_pos]

noncomputable def exactMatrix (x : Fin 13 → ℝ) (i j : Fin 12) : ℝ :=
  ∑ e : Fin 78, (2*DiskCovering.N21.Lower.Candidate.Response.conductance (pairs e).1 (pairs e).2 *
    Real.cos (2*Real.pi*span x e))*(vector e i : ℝ)*(vector e j : ℝ)

theorem lower_matrix_le_exact (x : Fin 13 → ℝ) (hx : Domain x) (u : Fin 12 → ℝ) :
    quad (matrix x) u ≤ quad (exactMatrix x) u := by
  rw [quad_gram_identity (matrix x) (fun e i => (vector e i : ℝ))
      (fun e => 2*DiskCovering.N21.Lower.Candidate.Response.conductance (pairs e).1 (pairs e).2 *
        lower (separation e) (2*Real.pi*span x e)) (fun _ _ => rfl),
    quad_gram_identity (exactMatrix x) (fun e i => (vector e i : ℝ))
      (fun e => 2*DiskCovering.N21.Lower.Candidate.Response.conductance (pairs e).1 (pairs e).2 *
        Real.cos (2*Real.pi*span x e)) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (lower_le_cos (separation e) (separation_bounds e) (span x e)
        (span_nonneg x hx e) (span_le x hx e) (span_lower x hx e))
      (mul_nonneg (by norm_num) (DiskCovering.N21.Lower.Candidate.Response.conductance_positive (pair_distinct e)).le))
    (sq_nonneg _)

theorem exact_positive_on_domain (x : Fin 13 → ℝ) (hx : Domain x)
    (u : Fin 12 → ℝ) (hu : u ≠ 0) : 0 < quad (exactMatrix x) u :=
  (positive_on_domain x hx u hu).trans_le (lower_matrix_le_exact x hx u)

end DiskCovering.N21.Lower.Candidate.Hessian
