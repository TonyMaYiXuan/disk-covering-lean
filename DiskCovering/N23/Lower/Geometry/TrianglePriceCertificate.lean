module

public import DiskCovering.N23.Lower.Geometry.TrianglePrice

@[expose] public section

/-! A small pure checker for one acute tangent and the two analytic obtuse
bounds. References are exact rational turns; they need not be stationary.
The fixed original reference points are rounded only to choose these exact
inputs. Every sine, cosine, residual slope, and price is checked afterward. -/
namespace DiskCovering.N23.Lower.Geometry.TrianglePrice

open scoped BigOperators

def piUpper : ℚ := 314159265358979323847 / 10^20

structure Cert where
  p : ℚ
  q : ℚ
  a : ℚ
  b : ℚ
  ceiling : ℚ
  sinLo : Fin 3 → ℚ
  sinHi : Fin 3 → ℚ
  cosLo : Fin 3 → ℚ
  cosHi : Fin 3 → ℚ

def Cert.turn (D : Cert) : Fin 3 → ℚ := ![D.a,D.b,1/2-D.a-D.b]

def Cert.slope (D : Cert) (i : Fin 2) : ℚ :=
  let price := if i=0 then D.p else D.q
  max |D.cosLo i.castSucc-D.cosHi 2+price|
    |D.cosHi i.castSucc-D.cosLo 2+price|

def Cert.acuteUpper (D : Cert) : ℚ :=
  (D.sinHi 0+D.sinHi 1+D.sinHi 2)/2 +
    2*piUpper*(D.p*D.a+D.q*D.b) + piUpper/2*(D.slope 0+D.slope 1)

def Cert.check (D : Cert) : Bool :=
  decide (0≤D.p ∧ D.p≤D.q ∧ D.q-D.p/2≤3/5 ∧
    ∀ i, 0<D.turn i ∧ D.turn i<1/4) &&
  decide (∀ i, Exact.Interval.RationalTrig.checkSinTurn (2*D.turn i) (D.sinLo i) (D.sinHi i)=true ∧
    Exact.Interval.RationalTrig.checkCosTurn (2*D.turn i) (D.cosLo i) (D.cosHi i)=true) &&
  decide (D.acuteUpper≤D.ceiling ∧ D.q*piUpper+3/14≤D.ceiling ∧
    1+piUpper*(D.q/2+D.p/4)+25*D.p^2/112≤D.ceiling)

noncomputable section

private theorem pi_le_upper : Real.pi≤(piUpper : ℝ) := by
  norm_num [piUpper]
  linarith [Real.pi_lt_d20]

private theorem abs_le_max_endpoints {x l h : ℝ} (hl : l≤x) (hh : x≤h) :
    |x|≤max |l| |h| := by
  apply abs_le.mpr
  constructor
  · have hmax := le_max_left |l| |h|
    have ha := neg_le_abs l
    linarith
  · exact hh.trans ((le_abs_self h).trans (le_max_right _ _))

private theorem Cert.real_slope (D : Cert) (i : Fin 2) (x z : ℝ)
    (hx : (D.cosLo i.castSucc : ℝ)≤x ∧ x≤(D.cosHi i.castSucc : ℝ))
    (hz : (D.cosLo 2 : ℝ)≤z ∧ z≤(D.cosHi 2 : ℝ)) :
    |x-z+(if i=0 then (D.p : ℝ) else (D.q : ℝ))|≤(D.slope i : ℝ) := by
  let price : ℚ := if i=0 then D.p else D.q
  have hlo : -(D.slope i)≤D.cosLo i.castSucc-D.cosHi 2+price := by
    have hm := le_max_left |D.cosLo i.castSucc-D.cosHi 2+price|
      |D.cosHi i.castSucc-D.cosLo 2+price|
    have hn := neg_le_abs (D.cosLo i.castSucc-D.cosHi 2+price)
    change -max _ _≤_
    linarith
  have hhi : D.cosHi i.castSucc-D.cosLo 2+price≤D.slope i :=
    (le_abs_self _).trans (le_max_right _ _)
  have hloR : -(D.slope i : ℝ)≤((D.cosLo i.castSucc-D.cosHi 2+price : ℚ) : ℝ) := by
    exact_mod_cast hlo
  have hhiR : ((D.cosHi i.castSucc-D.cosLo 2+price : ℚ) : ℝ)≤(D.slope i : ℝ) := by
    exact_mod_cast hhi
  apply abs_le.mpr
  dsimp [price] at hloR hhiR
  push_cast at hloR hhiR
  split_ifs at * <;> constructor <;> linarith [hx.1,hx.2,hz.1,hz.2]

/-- A true pure check proves the full continuous angle-domain assertion. -/
theorem Cert.sound (D : Cert) (checked : D.check=true) :
    ∀ a b c : ℝ, angleDomain a b c →
      normalizedArea a b c+(D.p : ℝ)*a+(D.q : ℝ)*b≤(D.ceiling : ℝ) := by
  have h : (0≤D.p ∧ D.p≤D.q ∧ D.q-D.p/2≤3/5 ∧
      ∀ i, 0<D.turn i ∧ D.turn i<1/4) ∧
      (∀ i, Exact.Interval.RationalTrig.checkSinTurn (2*D.turn i) (D.sinLo i) (D.sinHi i)=true ∧
        Exact.Interval.RationalTrig.checkCosTurn (2*D.turn i) (D.cosLo i) (D.cosHi i)=true) ∧
      (D.acuteUpper≤D.ceiling ∧ D.q*piUpper+3/14≤D.ceiling ∧
        1+piUpper*(D.q/2+D.p/4)+25*D.p^2/112≤D.ceiling) := by
    simpa only [Cert.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  have hp : (0 : ℝ)≤D.p := by exact_mod_cast h.1.1
  have hpq : (D.p : ℝ)≤D.q := by exact_mod_cast h.1.2.1
  have hq : (0 : ℝ)≤D.q := hp.trans hpq
  have hspread : (D.q : ℝ)-(D.p : ℝ)/2≤3/5 := by
    have hh : ((D.q-D.p/2 : ℚ) : ℝ) ≤ ((3/5 : ℚ) : ℝ) := Rat.cast_le.mpr h.1.2.2.1
    push_cast at hh
    exact hh
  let angle : Fin 3 → ℝ := fun i => 2*Real.pi*(D.turn i : ℝ)
  have hangle (i : Fin 3) : angle i∈Set.Icc (0 : ℝ) (Real.pi/2) := by
    have hlo : (0 : ℝ)<D.turn i := by exact_mod_cast (h.1.2.2.2 i).1
    have hhi : (D.turn i : ℝ)<1/4 := by
      have hh : ((D.turn i : ℚ) : ℝ) < ((1/4 : ℚ) : ℝ) := Rat.cast_lt.mpr (h.1.2.2.2 i).2
      push_cast at hh
      exact hh
    constructor <;> dsimp [angle] <;> nlinarith [Real.pi_pos]
  have hsum : angle 0+angle 1+angle 2=Real.pi := by
    dsimp [angle,Cert.turn]
    push_cast
    ring
  have hsin (i : Fin 3) : (D.sinLo i : ℝ)≤Real.sin (2*angle i) ∧
      Real.sin (2*angle i)≤(D.sinHi i : ℝ) := by
    have hh := Exact.Interval.RationalTrig.sinTurnBounds_sound (2*D.turn i) (D.sinLo i) (D.sinHi i) (h.2.1 i).1
    have he : 2*Real.pi*((2*D.turn i : ℚ) : ℝ)=2*angle i := by
      dsimp [angle]; push_cast; ring
    rwa [he] at hh
  have hcos (i : Fin 3) : (D.cosLo i : ℝ)≤Real.cos (2*angle i) ∧
      Real.cos (2*angle i)≤(D.cosHi i : ℝ) := by
    have hh := Exact.Interval.RationalTrig.cosTurnBounds_sound (2*D.turn i) (D.cosLo i) (D.cosHi i) (h.2.1 i).2
    have he : 2*Real.pi*((2*D.turn i : ℚ) : ℝ)=2*angle i := by
      dsimp [angle]; push_cast; ring
    rwa [he] at hh
  have hA := D.real_slope 0 (Real.cos (2*angle 0)) (Real.cos (2*angle 2)) (hcos 0) (hcos 2)
  have hB := D.real_slope 1 (Real.cos (2*angle 1)) (Real.cos (2*angle 2)) (hcos 1) (hcos 2)
  norm_num at hA hB
  have hslope0 : (0 : ℝ)≤D.slope 0 := (abs_nonneg _).trans hA
  have hslope1 : (0 : ℝ)≤D.slope 1 := (abs_nonneg _).trans hB
  have hprice0 : 0≤(D.p : ℝ)*(D.a : ℝ)+(D.q : ℝ)*(D.b : ℝ) := by
    have ha : (0 : ℝ)<D.a := by simpa [Cert.turn] using
      (show (0 : ℝ)<D.turn 0 by exact_mod_cast (h.1.2.2.2 0).1)
    have hb : (0 : ℝ)<D.b := by simpa [Cert.turn] using
      (show (0 : ℝ)<D.turn 1 by exact_mod_cast (h.1.2.2.2 1).1)
    positivity
  have hpriced := mul_le_mul_of_nonneg_right pi_le_upper hprice0
  have hslopesum := mul_le_mul_of_nonneg_left (add_le_add hA hB)
    (show (0 : ℝ)≤Real.pi/2 by positivity)
  have hslopePi := mul_le_mul_of_nonneg_right pi_le_upper (add_nonneg hslope0 hslope1)
  have hacute : acutePrice (D.p : ℝ) D.q (angle 0) (angle 1) (angle 2)≤(D.acuteUpper : ℝ) := by
    unfold acutePrice
    rw [normalizedArea_sine_sum hsum]
    have hs0 := (hsin 0).2
    have hs1 := (hsin 1).2
    have hs2 := (hsin 2).2
    dsimp [angle,Cert.turn] at hs0 hs1 hs2 hslopesum ⊢
    simp only [Cert.acuteUpper]
    push_cast at hs0 hs1 hs2 hslopesum ⊢
    nlinarith [hs0,hs1,hs2,hpriced,hslopesum,hslopePi]
  have hbudget : (D.acuteUpper : ℝ)≤D.ceiling := by exact_mod_cast h.2.2.1
  have hsmall : obtuseSmall (D.q : ℝ)≤D.ceiling := by
    have hh := mul_le_mul_of_nonneg_left pi_le_upper hq
    have hqcert : (D.q : ℝ)*(piUpper : ℝ)+3/14≤D.ceiling := by
      have hq' : ((D.q*piUpper+3/14 : ℚ) : ℝ) ≤ (D.ceiling : ℝ) := Rat.cast_le.mpr h.2.2.2.1
      push_cast at hq'
      exact hq'
    unfold obtuseSmall
    nlinarith
  have hlarge : obtuseLarge (D.p : ℝ) D.q≤D.ceiling := by
    have hh := mul_le_mul_of_nonneg_right pi_le_upper
      (show 0≤(D.q : ℝ)/2+(D.p : ℝ)/4 by positivity)
    have hqcert : 1+(piUpper : ℝ)*((D.q : ℝ)/2+(D.p : ℝ)/4)+
        25*(D.p : ℝ)^2/112≤D.ceiling := by
      have hq' : ((1+piUpper*(D.q/2+D.p/4)+25*D.p^2/112 : ℚ) : ℝ) ≤ (D.ceiling : ℝ) :=
        Rat.cast_le.mpr h.2.2.2.2
      push_cast at hq'
      exact hq'
    unfold obtuseLarge
    linarith
  intro a b c hd
  exact all_angles hd hp hpq hspread (hangle 0) (hangle 1) (hangle 2) hsum
    (hacute.trans hbudget) hsmall hlarge

end
end DiskCovering.N23.Lower.Geometry.TrianglePrice
