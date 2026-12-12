module

public import DiskCovering.N11.Lower.Candidate.SixthPhase
public import DiskCovering.Energy.Analytic.QuadraticCosine

@[expose] public section

/-!
The rational lower/upper relations imply the per-mode quadratic and
affine inequalities consumed by QuadraticCosine. Every real interval
membership below is proved from checkTrig/checkPhase; it is not data.
-/

namespace DiskCovering.N11.Lower.Candidate.CandidateSixthIntervals11

open scoped BigOperators
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11 DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11
open Exact.Interval Energy.Analytic.QuadraticSimplex
noncomputable section

theorem quadraticBounds_contains (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true)
    (m : Mode) (i j : Anchor) :
    Contains (quadraticBounds cert m i j)
      (cosinePolar (vertex cert m) 1 (center cert m)
        (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert m) i j) := by
  let R := DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert m
  let B := radiusBounds cert m
  have hR : Contains B R := radiusBounds_contains cert m
  have hB : 0 ≤ B.lo := (phase_facts cert hp m).2.2.1
  have hR2 := nonnegativePowBounds_contains hB hR 2
  have hR4 := nonnegativePowBounds_contains hB hR 4
  have hz1 := scaleBounds_contains hR ((code cert m i+code cert m j)/2)
  have hz2 := scaleBounds_contains hR2 (code cert m i*code cert m j)
  have heven := addBounds_contains
    (subBounds_contains (pointBounds_contains 1) (scaleBounds_contains hR4 (1/192)))
    (mulBounds_contains
      (addBounds_contains (pointBounds_contains (-1/2)) (scaleBounds_contains hR2 (1/24))) hz2)
  have hodd := mulBounds_contains
    (subBounds_contains (pointBounds_contains 1) (scaleBounds_contains hR2 (1/8))) hz1
  have hb := subBounds_contains
    (mulBounds_contains (cosineBounds_contains cert ht hp m) heven)
    (mulBounds_contains (sineBounds_contains cert ht hp m) hodd)
  change Contains (quadraticBounds cert m i j) _ at hb
  convert hb using 1
  unfold cosinePolar polar vertex R
  push_cast
  ring

theorem quadraticError_upper (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true) (m : Mode) :
    Energy.Analytic.TrigonometricQuadratic.error (center cert m) (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert m) ≤
      (quadraticError cert m : ℝ) := by
  have hR0 := radius_nonneg cert m
  have hR := radiusBounds_contains cert m
  have hs := absUpper_sound (sineBounds_contains cert ht hp m)
  have hc := absUpper_sound (cosineBounds_contains cert ht hp m)
  have hs0 : (0 : ℝ) ≤ absUpper (sineBounds cert m) := by
    exact_mod_cast absUpper_nonneg (sineBounds cert m)
  have hc0 : (0 : ℝ) ≤ absUpper (cosineBounds cert m) := by
    exact_mod_cast absUpper_nonneg (cosineBounds cert m)
  have h3 := mul_le_mul hs (pow_le_pow_left₀ hR0 hR.2 3)
    (pow_nonneg hR0 3) hs0
  have h4 := mul_le_mul hc (pow_le_pow_left₀ hR0 hR.2 4)
    (pow_nonneg hR0 4) hc0
  have h5 := pow_le_pow_left₀ hR0 hR.2 5
  unfold Energy.Analytic.TrigonometricQuadratic.error quadraticError
  push_cast
  linarith

theorem mode_lower (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true)
    (hl : checkModeLowers cert = true) (m : Mode) (i j : Anchor) :
    (modeLower cert ((cert.pairRef.get i).get j) m : ℝ) ≤
      cosinePolar (vertex cert m) (-(cert.coefficient.get m : ℝ))
        (center cert m) (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert m) i j -
        |-(cert.coefficient.get m : ℝ)| *
        Energy.Analytic.TrigonometricQuadratic.error (center cert m) (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert m) := by
  unfold checkModeLowers at hl
  have hlq := (of_decide_eq_true hl) i j m
  have hlR : (modeLower cert ((cert.pairRef.get i).get j) m : ℝ) ≤
      ((scaleBounds (quadraticBounds cert m i j) (-cert.coefficient.get m)).lo : ℝ) -
        |(cert.coefficient.get m : ℝ)| * (quadraticError cert m : ℝ) := by
    exact_mod_cast hlq
  have hb := (scaleBounds_contains (quadraticBounds_contains cert ht hp m i j)
    (-cert.coefficient.get m)).1
  have he := mul_le_mul_of_nonneg_left (quadraticError_upper cert ht hp m)
    (abs_nonneg (cert.coefficient.get m : ℝ))
  have hid : cosinePolar (vertex cert m) 1 (center cert m)
      (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert m) i j *
      ((-cert.coefficient.get m : ℚ) : ℝ) =
      cosinePolar (vertex cert m) (-(cert.coefficient.get m : ℝ))
        (center cert m) (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert m) i j := by
    unfold cosinePolar polar
    push_cast
    ring
  rw [hid] at hb
  rw [abs_neg]
  linarith

theorem affineBounds_contains (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true)
    (m : Mode) (i : Anchor) :
    Contains (affineBounds cert m i)
      (Real.cos (center cert m)-Real.sin (center cert m)*vertex cert m i) := by
  exact subBounds_contains (cosineBounds_contains cert ht hp m)
    (mulBounds_contains (sineBounds_contains cert ht hp m)
      (scaleBounds_contains (radiusBounds_contains cert m) (code cert m i)))

theorem rod_vertex_upper (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true)
    (e : Edge) (i : Anchor) :
    (∑ k : RodMode, (
      ((cert.rodCoefficient.get k).get e : ℝ)*Real.cos (center cert (cert.rodMode.get k)) -
      ((cert.rodCoefficient.get k).get e : ℝ)*Real.sin (center cert (cert.rodMode.get k))*
        vertex cert (cert.rodMode.get k) i +
      |((cert.rodCoefficient.get k).get e : ℝ)| *
        (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert (cert.rodMode.get k))^2/2)) ≤
      (rodVertexUpper cert e i : ℝ) := by
  let lowerTerm : RodMode → ℝ := fun k =>
    ((cert.rodCoefficient.get k).get e : ℝ)*Real.cos (center cert (cert.rodMode.get k)) -
      ((cert.rodCoefficient.get k).get e : ℝ)*Real.sin (center cert (cert.rodMode.get k))*
        vertex cert (cert.rodMode.get k) i +
      |((cert.rodCoefficient.get k).get e : ℝ)| *
        (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert (cert.rodMode.get k))^2/2
  let upperTerm : RodMode → ℝ := fun k =>
    let m := cert.rodMode.get k
    let a := (cert.rodCoefficient.get k).get e
    (((scaleBounds (affineBounds cert m i) a).hi +
      |a| * (radiusBounds cert m).hi^2/2 : ℚ) : ℝ)
  have hpointwise (k : RodMode) : lowerTerm k ≤ upperTerm k := by
    let m := cert.rodMode.get k
    let a := (cert.rodCoefficient.get k).get e
    have hb := (scaleBounds_contains (affineBounds_contains cert ht hp m i) a).2
    have hr := radiusBounds_contains cert m
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (radius_nonneg cert m) hr.2 2) (abs_nonneg (a : ℝ))
    have hehalf := div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [lowerTerm, upperTerm, m, a] at *
    push_cast
    rw [← show
      (Real.cos (center cert (cert.rodMode.get k)) -
        Real.sin (center cert (cert.rodMode.get k)) *
          vertex cert (cert.rodMode.get k) i) *
          ((cert.rodCoefficient.get k).get e : ℝ) =
        ((cert.rodCoefficient.get k).get e : ℝ) * Real.cos (center cert (cert.rodMode.get k)) -
          ((cert.rodCoefficient.get k).get e : ℝ) * Real.sin (center cert (cert.rodMode.get k)) *
            vertex cert (cert.rodMode.get k) i by ring]
    nlinarith [hb, hehalf]
  have hsum : (∑ k : RodMode, lowerTerm k) ≤ ∑ k : RodMode, upperTerm k := by
    apply Finset.sum_le_sum
    intro k _
    exact hpointwise k
  let actualLower : RodMode → ℝ := fun k =>
    ((cert.rodCoefficient.get k).get e : ℝ)*Real.cos (center cert (cert.rodMode.get k)) -
      ((cert.rodCoefficient.get k).get e : ℝ)*Real.sin (center cert (cert.rodMode.get k))*
        vertex cert (cert.rodMode.get k) i +
      |((cert.rodCoefficient.get k).get e : ℝ)| *
        (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert (cert.rodMode.get k))^2/2
  have hfun : actualLower = lowerTerm := by
    funext k
    rfl
  have hleft : (∑ k : RodMode, actualLower k) = ∑ k : RodMode, lowerTerm k :=
    congrArg (fun f : RodMode → ℝ => ∑ k : RodMode, f k) hfun
  have hright : (rodVertexUpper cert e i : ℝ) =
      ∑ k : RodMode, upperTerm k := by
    unfold rodVertexUpper
    rw [Rat.cast_sum]
  have hfinal : (∑ k : RodMode, actualLower k) ≤ (rodVertexUpper cert e i : ℝ) := by
    rw [hright]
    exact hleft.trans_le hsum
  simpa [actualLower] using hfinal

theorem rod_vertex_limit (cert : Certificate)
    (ht : checkTrig cert = true) (hp : checkPhase cert = true)
    (hr : checkRods cert = true) (e : Edge) (i : Anchor) :
    (∑ k : RodMode, (
      ((cert.rodCoefficient.get k).get e : ℝ)*Real.cos (center cert (cert.rodMode.get k)) -
      ((cert.rodCoefficient.get k).get e : ℝ)*Real.sin (center cert (cert.rodMode.get k))*
        vertex cert (cert.rodMode.get k) i +
      |((cert.rodCoefficient.get k).get e : ℝ)| *
        (DiskCovering.N11.Lower.Candidate.CandidateSixthPhase11.radius cert (cert.rodMode.get k))^2/2)) ≤
      2*(proposalSquaredRadius : ℝ)-1/1000 := by
  unfold checkRods at hr
  have hq := (of_decide_eq_true hr) i e
  have hlim : (rodVertexUpper cert e i : ℝ) ≤ 2*(proposalSquaredRadius : ℝ)-1/1000 := by
    have hh := hq.1.trans hq.2
    have hhR : (rodVertexUpper cert e i : ℝ) ≤
        (2*proposalSquaredRadius-rodMargin : ℚ) := by exact_mod_cast hh
    norm_num only [rodMargin] at hhR
    push_cast at hhR
    exact hhR
  exact (rod_vertex_upper cert ht hp e i).trans hlim


end
end DiskCovering.N11.Lower.Candidate.CandidateSixthIntervals11
