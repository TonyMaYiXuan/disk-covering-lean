module

public import DiskCovering.N11.Lower.Residual.Compressed.SignMoments
public import DiskCovering.N11.Lower.Residual.Compressed.QuadraticEnvelope
public import DiskCovering.Energy.Analytic.TrigonometricQuartic

@[expose] public section

/-! Existing rational trig bounds + deterministic interval arithmetic imply
bounds for each explicit degree-2/degree-4 polar coefficient. -/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open scoped BigOperators
open Exact.Interval
noncomputable section

def cosinePart (degree k : ℕ) (R : ℝ) : ℝ :=
  if degree = 2 then
    if k = 0 then 1-R^4/192 else if k = 2 then -1/2+R^2/24 else 0
  else
    if k = 0 then 1-R^6/23040 else if k = 2 then -1/2+R^4/1280
    else if k = 4 then 1/24-R^2/480 else 0

def sinePart (degree k : ℕ) (R : ℝ) : ℝ :=
  if degree = 2 then
    if k = 1 then 1-R^2/8 else 0
  else
    if k = 1 then 1-R^4/384 else if k = 3 then -1/6+R^2/96 else 0

def realCoefficient (degree : ℕ) (c R : ℝ) (k : Fin (degree+1)) : ℝ :=
  Real.cos c*cosinePart degree k.val R-Real.sin c*sinePart degree k.val R

def realError (degree : ℕ) (c R : ℝ) : ℝ :=
  if degree = 2 then quadraticError c R
  else DiskCovering.Energy.Analytic.TrigonometricQuartic.error c R

theorem cosineCoefficient_contains (B degree k : ℕ) (R : ℝ)
    (h0 : 0 ≤ (radiusBounds B).lo) (hR : Contains (radiusBounds B) R) :
    Contains (cosineCoefficient B degree k) (cosinePart degree k R) := by
  have h2 := nonnegativePowBounds_contains h0 hR 2
  have h4 := nonnegativePowBounds_contains h0 hR 4
  have h6 := nonnegativePowBounds_contains h0 hR 6
  by_cases hd : degree = 2
  · subst degree
    by_cases hk0 : k = 0
    · convert addBounds_contains (pointBounds_contains 1)
        (scaleBounds_contains h4 (-1/192)) using 1 <;>
          simp [cosineCoefficient, cosinePart, hk0]; norm_num; ring
    · by_cases hk2 : k = 2
      · convert addBounds_contains (pointBounds_contains (-1/2))
          (scaleBounds_contains h2 (1/24)) using 1 <;>
            simp [cosineCoefficient, cosinePart, hk2]; norm_num; ring
      · simpa [cosineCoefficient, cosinePart, hk0, hk2] using
          (pointBounds_contains 0)
  · by_cases hk0 : k = 0
    · convert addBounds_contains (pointBounds_contains 1)
        (scaleBounds_contains h6 (-1/23040)) using 1 <;>
          simp [cosineCoefficient, cosinePart, hd, hk0]; norm_num; ring
    · by_cases hk2 : k = 2
      · convert addBounds_contains (pointBounds_contains (-1/2))
          (scaleBounds_contains h4 (1/1280)) using 1 <;>
            simp [cosineCoefficient, cosinePart, hd, hk2]; norm_num; ring
      · by_cases hk4 : k = 4
        · convert addBounds_contains (pointBounds_contains (1/24))
            (scaleBounds_contains h2 (-1/480)) using 1 <;>
              simp [cosineCoefficient, cosinePart, hd, hk4]; norm_num; ring
        · simpa [cosineCoefficient, cosinePart, hd, hk0, hk2, hk4] using
            (pointBounds_contains 0)

theorem sineCoefficient_contains (B degree k : ℕ) (R : ℝ)
    (h0 : 0 ≤ (radiusBounds B).lo) (hR : Contains (radiusBounds B) R) :
    Contains (sineCoefficient B degree k) (sinePart degree k R) := by
  have h2 := nonnegativePowBounds_contains h0 hR 2
  have h4 := nonnegativePowBounds_contains h0 hR 4
  by_cases hd : degree = 2
  · subst degree
    by_cases hk1 : k = 1
    · convert addBounds_contains (pointBounds_contains 1)
        (scaleBounds_contains h2 (-1/8)) using 1 <;>
          simp [sineCoefficient, sinePart, hk1]; norm_num; ring
    · simpa [sineCoefficient, sinePart, hk1] using
        (pointBounds_contains 0)
  · by_cases hk1 : k = 1
    · convert addBounds_contains (pointBounds_contains 1)
        (scaleBounds_contains h4 (-1/384)) using 1 <;>
          simp [sineCoefficient, sinePart, hd, hk1]; norm_num; ring
    · by_cases hk3 : k = 3
      · convert addBounds_contains (pointBounds_contains (-1/6))
          (scaleBounds_contains h2 (1/96)) using 1 <;>
            simp [sineCoefficient, sinePart, hd, hk3]; norm_num; ring
      · simpa [sineCoefficient, sinePart, hd, hk1, hk3] using
          (pointBounds_contains 0)

private theorem fold_add_contains {I : Type*} (l : List I)
    (f : I → Bounds) (v : I → ℝ) (hf : ∀ i, Contains (f i) (v i))
    (start : Bounds) (a : ℝ) (ha : Contains start a) :
    Contains (l.foldl (fun acc i => addBounds acc (f i)) start)
      (a+(l.map v).sum) := by
  induction l generalizing start a with
  | nil => simpa using ha
  | cons i l ih =>
      have h := ih (addBounds start (f i)) (a+v i) (addBounds_contains ha (hf i))
      simpa only [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using h

theorem polarCoefficientBounds_contains (B degree negative : ℕ)
    (coefficient : ℕ → Bounds) (a : ℕ → ℝ) (R : ℝ)
    (h0 : 0 ≤ (radiusBounds B).lo) (hR : Contains (radiusBounds B) R)
    (ha : ∀ k, Contains (coefficient k) (a k)) :
    Contains (polarCoefficientBounds B degree negative coefficient)
      (∑ k : Fin (degree+1), a k.val*R^k.val*
        (signMoment degree negative k.val : ℝ)) := by
  have hterm (k : Fin (degree+1)) := mulBounds_contains (ha k.val)
    (scaleBounds_contains (nonnegativePowBounds_contains h0 hR k.val)
      (signMoment degree negative k.val))
  have h := fold_add_contains (List.finRange (degree+1)) _ _ hterm
    (pointBounds 0) 0
    (show Contains (pointBounds (0 : ℚ)) (0 : ℝ) from by
      simpa using (pointBounds_contains (0 : ℚ)))
  unfold polarCoefficientBounds
  convert h using 1
  simp only [zero_add, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange, mul_assoc]

theorem cosineBounds_contains (B distance : ℕ)
    (hx : |rationalCenter B distance| ≤ 7) :
    Contains (cosineBounds B distance)
      (Real.cos (Real.pi+(rationalCenter B distance : ℝ))) := by
  let p := Exact.Interval.RationalTrig.cosRadianBounds (rationalCenter B distance)
  have hc : Exact.Interval.RationalTrig.checkCosRadian (rationalCenter B distance) p.1 p.2 = true := by
    simp [Exact.Interval.RationalTrig.checkCosRadian, p, hx]
  have h := negBounds_contains
    (show Contains ⟨p.1,p.2⟩ (Real.cos (rationalCenter B distance : ℝ)) from
      Exact.Interval.RationalTrig.cosRadianBounds_sound (rationalCenter B distance) p.1 p.2 hc)
  simpa [cosineBounds, p, Real.cos_add] using h

theorem sineBounds_contains (B distance : ℕ)
    (hx : |rationalCenter B distance| ≤ 7) :
    Contains (sineBounds B distance)
      (Real.sin (Real.pi+(rationalCenter B distance : ℝ))) := by
  let p := Exact.Interval.RationalTrig.sinRadianBounds (rationalCenter B distance)
  have hc : Exact.Interval.RationalTrig.checkSinRadian (rationalCenter B distance) p.1 p.2 = true := by
    simp [Exact.Interval.RationalTrig.checkSinRadian, p, hx]
  have h := negBounds_contains
    (show Contains ⟨p.1,p.2⟩ (Real.sin (rationalCenter B distance : ℝ)) from
      Exact.Interval.RationalTrig.sinRadianBounds_sound (rationalCenter B distance) p.1 p.2 hc)
  simpa [sineBounds, p, Real.sin_add] using h

theorem errorUpper_sound (B degree distance : ℕ) (R : ℝ)
    (h0 : 0 ≤ (radiusBounds B).lo) (hR : Contains (radiusBounds B) R)
    (hx : |rationalCenter B distance| ≤ 7) :
    realError degree (Real.pi+(rationalCenter B distance : ℝ)) R ≤
      (errorUpper B degree distance : ℝ) := by
  have hR0 : 0 ≤ R := (by exact_mod_cast h0 : (0 : ℝ) ≤ (radiusBounds B).lo).trans hR.1
  have hs := absUpper_sound (sineBounds_contains B distance hx)
  have hc := absUpper_sound (cosineBounds_contains B distance hx)
  have hs0 : (0 : ℝ) ≤ absUpper (sineBounds B distance) := by
    exact_mod_cast absUpper_nonneg (sineBounds B distance)
  have hc0 : (0 : ℝ) ≤ absUpper (cosineBounds B distance) := by
    exact_mod_cast absUpper_nonneg (cosineBounds B distance)
  have hp (n : ℕ) := pow_le_pow_left₀ hR0 hR.2 n
  have hmuls (n : ℕ) := mul_le_mul hs (hp n) (pow_nonneg hR0 n) hs0
  have hmulc (n : ℕ) := mul_le_mul hc (hp n) (pow_nonneg hR0 n) hc0
  unfold realError errorUpper
  split_ifs <;> simp only [quadraticError, DiskCovering.Energy.Analytic.TrigonometricQuartic.error]
  all_goals push_cast
  · linarith [hmuls 3, hmulc 4, hp 5]
  · have h5 := hmuls 5
    have h7 := hmuls 7
    linarith [hmulc 6, hp 8]

/-- The only input from the finite scalar table is a rational inequality.
The polynomial value and its trigonometric error are explicit conclusions. -/
theorem scalarLower_sound {B degree : ℕ} (t : ScalarTable B degree)
    (ht : checkScalarTable t = true) (distance : Fin B)
    (negative : Fin (degree+1)) (R : ℝ)
    (hR : Contains (radiusBounds B) R) :
    (t distance negative : ℝ) ≤
      1-(∑ k : Fin (degree+1),
        realCoefficient degree (Real.pi+(rationalCenter B distance.val : ℝ)) R k *
          R^k.val*(signMoment degree negative.val k.val : ℝ))-
      realError degree (Real.pi+(rationalCenter B distance.val : ℝ)) R := by
  have hh : (∀ d k, t d k ≤ scalarLower B degree d.val k.val) ∧
      (0 ≤ (radiusBounds B).lo ∧ (radiusBounds B).hi ≤ 1 ∧
        ∀ d : Fin B, |rationalCenter B d.val| ≤ 7) := by
    simpa only [checkScalarTable, Bool.and_eq_true, decide_eq_true_eq] using ht
  have hcp := polarCoefficientBounds_contains B degree negative.val
    (cosineCoefficient B degree) (fun k => cosinePart degree k R) R hh.2.1 hR
    (fun k => cosineCoefficient_contains B degree k R hh.2.1 hR)
  have hsp := polarCoefficientBounds_contains B degree negative.val
    (sineCoefficient B degree) (fun k => sinePart degree k R) R hh.2.1 hR
    (fun k => sineCoefficient_contains B degree k R hh.2.1 hR)
  have hv := addBounds_contains (pointBounds_contains 1)
    (addBounds_contains
      (negBounds_contains (mulBounds_contains (cosineBounds_contains B distance.val
        (hh.2.2.2 distance)) hcp))
      (mulBounds_contains (sineBounds_contains B distance.val (hh.2.2.2 distance)) hsp))
  have he := errorUpper_sound B degree distance.val R hh.2.1 hR (hh.2.2.2 distance)
  have htR : (t distance negative : ℝ) ≤ (scalarLower B degree distance.val negative.val : ℝ) := by
    exact_mod_cast hh.1 distance negative
  unfold scalarLower at htR
  push_cast at htR
  have hid :
      (∑ k : Fin (degree+1),
        realCoefficient degree (Real.pi+(rationalCenter B distance.val : ℝ)) R k *
          R^k.val*(signMoment degree negative.val k.val : ℝ)) =
      Real.cos (Real.pi+(rationalCenter B distance.val : ℝ)) *
        (∑ k : Fin (degree+1), cosinePart degree k.val R*R^k.val*
          (signMoment degree negative.val k.val : ℝ)) -
      Real.sin (Real.pi+(rationalCenter B distance.val : ℝ)) *
        (∑ k : Fin (degree+1), sinePart degree k.val R*R^k.val*
          (signMoment degree negative.val k.val : ℝ)) := by
    simp only [realCoefficient, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
  rw [hid]
  have hvLower :
      (addBounds (pointBounds 1)
        (addBounds
          (negBounds
            (mulBounds (cosineBounds B distance.val)
              (polarCoefficientBounds B degree negative.val (cosineCoefficient B degree))))
          (mulBounds (sineBounds B distance.val)
            (polarCoefficientBounds B degree negative.val (sineCoefficient B degree))))).lo ≤
        1 - (Real.cos (Real.pi+(rationalCenter B distance.val : ℝ)) *
          (∑ k : Fin (degree+1), cosinePart degree k.val R*R^k.val*
            (signMoment degree negative.val k.val : ℝ)) -
          Real.sin (Real.pi+(rationalCenter B distance.val : ℝ)) *
          (∑ k : Fin (degree+1), sinePart degree k.val R*R^k.val*
            (signMoment degree negative.val k.val : ℝ))) := by
    convert hv.1 using 1; ring
  linarith [htR, hvLower, he]

end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
