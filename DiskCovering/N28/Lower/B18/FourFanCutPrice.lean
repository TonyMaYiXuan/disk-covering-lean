module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxScalar
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxScalar

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFaceFan

open Exact.Interval Minimality.OwnerEdgeTax
open Minimality.OwnerEdgeTax.Scalar (half)
open scoped BigOperators
noncomputable section

private def cutBudget : ℚ := 2*(314159/100000)*(389/50)-14/5-24*(1732051/1000000)

private def sinFloor (t : ℚ) : ℚ :=
  max 0 (Exact.Interval.RationalTrig.sinRadianBounds t).1

private theorem sinFloor_le {t : ℚ} {D : ℝ} (ht : 0 ≤ t) (hlo : (t:ℝ) ≤ D)
    (hhi : D ≤ 5/4) : (sinFloor t : ℝ) ≤ Real.sin D := by
  have ht7 : |t| ≤ 7 := by
    rw [abs_of_nonneg ht]
    exact_mod_cast (show (t:ℝ) ≤ 7 by linarith)
  have hs := (Exact.Interval.RationalTrig.sinRadian_enclosed t ht7).1
  have htR : (0:ℝ) ≤ t := by exact_mod_cast ht
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ (t:ℝ) by linarith [Real.pi_pos])
    (by linarith [Real.pi_gt_three] : D ≤ Real.pi/2) hlo
  have h0 : 0 ≤ Real.sin D := Real.sin_nonneg_of_nonneg_of_le_pi (htR.trans hlo)
    (by linarith [Real.pi_gt_three])
  unfold sinFloor
  rw [Rat.cast_max,Rat.cast_zero]
  exact max_le h0 (hs.trans hm)

private structure Box where
  product : Bounds
  angle : Bounds

private def Box.mem (b : Box) (P D : ℝ) := Contains b.product P ∧ Contains b.angle D

private def Box.chord (b : Box) : ℚ := 4*b.product.lo*sinFloor (b.angle.lo/2)^2

private def Box.value (b : Box) : ℚ :=
  cutBudget+b.product.lo*sinFloor b.angle.lo/2-(389/50)*b.angle.hi+
    8*max 0 ((62/5)/b.product.hi-1)

private def Box.valid (b : Box) : Bool :=
  let z := b.chord
  let v := b.value
  decide (0 ≤ b.product.lo ∧ 0 ≤ b.angle.lo ∧ (16 < z ∨
    (0 < v ∧ (if z ≤ 8 then 64 else z*(16-z)) < 16*v^2)))

private theorem Box.sound {b : Box} {P D Z : ℝ}
    (hb : b.mem P D) (hP : 0 < P) (hD : D ≤ 5/4)
    (hz : 4*P*Real.sin (D/2)^2 ≤ Z) (hz16 : Z ≤ 16) (ok : b.valid = true) :
    0 < (cutBudget : ℝ)+P*Real.sin D/2-(389/50)*D+
      8*max 0 ((62/5)/P-1)-Real.sqrt (Z*(16-Z))/4 := by
  have hd := of_decide_eq_true ok
  obtain ⟨_,ht0,best⟩ := hd
  have hs := sinFloor_le ht0 hb.2.1 hD
  have hsh := sinFloor_le (t := b.angle.lo/2) (D := D/2) (by positivity)
    (by push_cast; linarith [hb.2.1]) (by linarith)
  have hzlow : (b.chord:ℝ) ≤ Z := by
    have hs0 : 0 ≤ (sinFloor (b.angle.lo/2):ℝ) := by
      exact_mod_cast (le_max_left 0 _)
    have hsq := pow_le_pow_left₀ hs0 hsh 2
    have he := mul_le_mul hb.1.1 hsq (sq_nonneg _) hP.le
    push_cast [Box.chord]
    linarith only [he,hz]
  have hvalue : (b.value:ℝ) ≤
      (cutBudget:ℝ)+P*Real.sin D/2-(389/50)*D+8*max 0 ((62/5)/P-1) := by
    have hs0 : 0 ≤ (sinFloor b.angle.lo:ℝ) := by exact_mod_cast (le_max_left 0 _)
    have ht := mul_le_mul hb.1.1 hs hs0 hP.le
    have hcredit : (62/5:ℝ)/(b.product.hi:ℝ) ≤ (62/5)/P :=
      div_le_div_of_nonneg_left (by norm_num) hP hb.1.2
    have hmax := max_le_max (show (0:ℝ) ≤ 0 from le_rfl) (sub_le_sub_right hcredit 1)
    push_cast [Box.value,Rat.cast_max]
    linarith only [ht,hb.2.2,hmax]
  rcases best with hcontra | ⟨h0,hr⟩
  · have he : 16 < (b.chord:ℝ) := by exact_mod_cast hcontra
    linarith only [he,hzlow,hz16]
  · have hz0 : 0 ≤ Z := (by positivity : 0 ≤ 4*P*Real.sin (D/2)^2).trans hz
    have h0r : 0 < (b.value:ℝ) := by exact_mod_cast h0
    have hgap : Z*(16-Z) < 16*(b.value:ℝ)^2 := by
      by_cases small : b.chord ≤ 8
      · rw [ite_eq_left small] at hr
        have hh : (64:ℝ) < 16*(b.value:ℝ)^2 := by exact_mod_cast hr
        nlinarith only [hh,sq_nonneg (Z-8)]
      · rw [ite_eq_right small] at hr
        have hh : (b.chord:ℝ)*(16-(b.chord:ℝ)) < 16*(b.value:ℝ)^2 := by exact_mod_cast hr
        have h8 : (8:ℝ) < b.chord := by exact_mod_cast (lt_of_not_ge small)
        have hdiff := mul_nonneg (show 0 ≤ Z-(b.chord:ℝ) by linarith) (show 0 ≤ Z+(b.chord:ℝ)-16 by linarith)
        nlinarith only [hh,hdiff]
    have hsq := Real.sq_sqrt (mul_nonneg hz0 (sub_nonneg.mpr hz16))
    have hlt : (Real.sqrt (Z*(16-Z))/4)^2 < (b.value:ℝ)^2 := by
      nlinarith only [hgap,hsq]
    have hpos : Real.sqrt (Z*(16-Z))/4 < (b.value:ℝ) := by
      by_contra! hh
      exact (not_le_of_gt hlt) (pow_le_pow_left₀ h0r.le hh 2)
    linarith only [hpos,hvalue]

private def Box.child (b : Box) (splitAngle right : Bool) : Box :=
  if splitAngle then {b with angle := half b.angle right}
  else {b with product := half b.product right}

private theorem cover_halves {b : Bounds} {x : ℝ} (h : Contains b x) :
    Contains (half b false) x ∨ Contains (half b true) x := by
  by_cases hm : x ≤ (((b.lo+b.hi)/2 : ℚ) : ℝ)
  · exact Or.inl ⟨h.1,hm⟩
  · exact Or.inr ⟨(lt_of_not_ge hm).le,h.2⟩

private theorem Box.child_mem {b : Box} {P D : ℝ} (h : b.mem P D) (side : Bool) :
    (b.child side false).mem P D ∨ (b.child side true).mem P D := by
  cases side
  · rcases cover_halves h.1 with hf | ht
    · exact Or.inl ⟨hf,h.2⟩
    · exact Or.inr ⟨ht,h.2⟩
  · rcases cover_halves h.2 with hf | ht
    · exact Or.inl ⟨h.1,hf⟩
    · exact Or.inr ⟨h.1,ht⟩

private def audit (fuel : ℕ) (side : Bool) (b : Box) : Bool :=
  if b.valid then true else
    match fuel with
    | 0 => false
    | k+1 => audit k (!side) (b.child side false) && audit k (!side) (b.child side true)

private theorem audit_sound {P D Z : ℝ} (hP : 0 < P) (hD : D ≤ 5/4)
    (hz : 4*P*Real.sin (D/2)^2 ≤ Z) (hZ : Z ≤ 16) :
    ∀ k side b, b.mem P D → audit k side b = true →
      0 < (cutBudget : ℝ)+P*Real.sin D/2-(389/50)*D+
        8*max 0 ((62/5)/P-1)-Real.sqrt (Z*(16-Z))/4 := by
  intro k
  induction k with
  | zero =>
    intro side b hm ok
    exact b.sound hm hP hD hz hZ (by simpa [audit] using ok)
  | succ k ih =>
    intro side b hm ok
    by_cases e : b.valid = true
    · exact b.sound hm hP hD hz hZ e
    simp only [audit,e,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok
    rcases b.child_mem hm side with h | h
    · exact ih _ _ h ok.1
    · exact ih _ _ h ok.2

private def cutDomain : Box := ⟨⟨294/25,62/5⟩,⟨0,5/4⟩⟩

private theorem cut_pass : audit 21 true cutDomain = true := by
  native_decide

/-- Over the entire physical span of the cut, its lens term and the two
endpoints' credits strictly exceed the 32-face area allowance. -/
theorem cut_price {P D Z : ℝ} (hP : 294/25 ≤ P) (hD : D ∈ Set.Icc (0:ℝ) (5/4))
    (hz : 4*P*Real.sin (D/2)^2 ≤ Z) (hZ : Z ≤ 16) :
    32*Minimality.OwnerEdgeTax.A <
      2*Real.pi*(389/50)-14/5+P*Real.sin D/2-(389/50)*D+
        8*max 0 ((62/5)/P-1)-Real.sqrt (Z*(16-Z))/4 := by
  let Q := min P (62/5)
  have hQ0 : 0 < Q := lt_min (by linarith [hP]) (by norm_num)
  have hmem : cutDomain.mem Q D := by
    norm_num [cutDomain,Box.mem,Contains]
    exact ⟨⟨le_min hP (by norm_num),min_le_right _ _⟩,hD⟩
  have hzQ : 4*Q*Real.sin (D/2)^2 ≤ Z := by
    have h := mul_le_mul_of_nonneg_right (min_le_left P (62/5)) (sq_nonneg (Real.sin (D/2)))
    exact (show 4*Q*Real.sin (D/2)^2 ≤ 4*P*Real.sin (D/2)^2 from by linarith only [h]).trans hz
  have bound := audit_sound hQ0 hD.2 hzQ hZ 21 true cutDomain hmem cut_pass
  have hcredit : max 0 ((62/5)/P-1) = max 0 ((62/5)/Q-1) := by
    by_cases hl : P ≤ 62/5
    · rw [show Q=P from min_eq_left hl]
    · rw [show Q=(62/5:ℝ) from min_eq_right (le_of_not_ge hl)]
      have hp1 : (62/5:ℝ)/P ≤ 1 := (div_le_iff₀ (by linarith [hP])).mpr (by linarith)
      simp [max_eq_left (sub_nonpos.mpr hp1)]
  rw [←hcredit] at bound
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hD.1 (by linarith [hD.2,Real.pi_gt_three])
  have hg := mul_le_mul_of_nonneg_right (min_le_left P (62/5)) hsin
  have hsqrt : Real.sqrt 3 < 1732051/1000000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi := Real.pi_gt_d6
  norm_num [cutBudget,Minimality.OwnerEdgeTax.A] at bound ⊢
  linarith only [hg,bound,hsqrt,hpi]

end
end DiskCovering.N28.Lower.B18.FourFaceFan
