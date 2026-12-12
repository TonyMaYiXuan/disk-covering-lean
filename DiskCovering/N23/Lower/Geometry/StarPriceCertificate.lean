module

public import DiskCovering.N23.Lower.Geometry.StarPrice
public import DiskCovering.N23.Lower.Geometry.TrianglePriceCertificate

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.StarPrice

open scoped BigOperators

def piLower : ℚ := 314159265358979323846/10^20

structure Cert where
  eta : ℚ
  turn : ℚ
  ceiling : ℚ
  sinLo : Fin 2→ℚ
  sinHi : Fin 2→ℚ
  cosLo : Fin 2→ℚ
  cosHi : Fin 2→ℚ

def Cert.phase (D : Cert) (i : Fin 2) : ℚ := if i=0 then D.turn else 2*D.turn

def Cert.slope (D : Cert) : ℚ :=
  max |D.cosLo 0+D.cosLo 1+D.eta| |D.cosHi 0+D.cosHi 1+D.eta|

def Cert.piBound (D : Cert) : ℚ := if D.eta<0 then piLower else DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper

def Cert.acuteUpper (D : Cert) : ℚ :=
  D.sinHi 0+D.sinHi 1/2+2*D.piBound*D.eta*D.turn+DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper/2*D.slope

def Cert.check (D : Cert) : Bool :=
  decide (D.eta≤3/5 ∧ 0<D.turn ∧ D.turn<1/4) &&
  decide (∀ i,Exact.Interval.RationalTrig.checkSinTurn (D.phase i) (D.sinLo i) (D.sinHi i)=true ∧
    Exact.Interval.RationalTrig.checkCosTurn (D.phase i) (D.cosLo i) (D.cosHi i)=true) &&
  decide (D.acuteUpper≤D.ceiling ∧ 1+D.eta*D.piBound/2≤D.ceiling)

noncomputable section

theorem Cert.sound (D : Cert) (checked : D.check=true) :
    ∀ theta∈Set.Icc (0 : ℝ) Real.pi,F theta+(D.eta : ℝ)*theta≤(D.ceiling : ℝ) := by
  have h : (D.eta≤3/5 ∧ 0<D.turn ∧ D.turn<1/4) ∧
      (∀ i,Exact.Interval.RationalTrig.checkSinTurn (D.phase i) (D.sinLo i) (D.sinHi i)=true ∧
        Exact.Interval.RationalTrig.checkCosTurn (D.phase i) (D.cosLo i) (D.cosHi i)=true) ∧
      (D.acuteUpper≤D.ceiling ∧ 1+D.eta*D.piBound/2≤D.ceiling) := by
    simpa only [Cert.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  have hpiLo : (piLower : ℝ)≤Real.pi := by norm_num [piLower];linarith [Real.pi_gt_d20]
  have hpiHi : Real.pi≤(DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper : ℝ) := by
    norm_num [DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper];linarith [Real.pi_lt_d20]
  have hpricedPi : (D.eta : ℝ)*Real.pi≤(D.eta : ℝ)*(D.piBound : ℝ) := by
    by_cases hneg : D.eta<0
    · have hr : (D.eta : ℝ)≤0 := by exact_mod_cast hneg.le
      simpa only [Cert.piBound,ite_eq_left hneg] using mul_le_mul_of_nonpos_left hpiLo hr
    · have hr : (0 : ℝ)≤D.eta := by exact_mod_cast le_of_not_gt hneg
      simpa only [Cert.piBound,ite_eq_right hneg] using mul_le_mul_of_nonneg_left hpiHi hr
  let a : ℝ := 2*Real.pi*(D.turn : ℝ)
  have ht0 : (0 : ℝ)<D.turn := by exact_mod_cast h.1.2.1
  have ht1 : (D.turn : ℝ)<1/4 := by simpa using (Rat.cast_lt (K := ℝ)).mpr h.1.2.2
  have ha : a∈Set.Icc (0 : ℝ) (Real.pi/2) := by
    constructor <;> dsimp [a] <;> nlinarith [Real.pi_pos]
  have hs0 := Exact.Interval.RationalTrig.sinTurnBounds_sound (D.phase 0) (D.sinLo 0) (D.sinHi 0) (h.2.1 0).1
  have hs1 := Exact.Interval.RationalTrig.sinTurnBounds_sound (D.phase 1) (D.sinLo 1) (D.sinHi 1) (h.2.1 1).1
  have hc0 := Exact.Interval.RationalTrig.cosTurnBounds_sound (D.phase 0) (D.cosLo 0) (D.cosHi 0) (h.2.1 0).2
  have hc1 := Exact.Interval.RationalTrig.cosTurnBounds_sound (D.phase 1) (D.cosLo 1) (D.cosHi 1) (h.2.1 1).2
  have he0 : 2*Real.pi*(D.phase 0 : ℝ)=a := by simp [Cert.phase,a]
  have he1 : 2*Real.pi*(D.phase 1 : ℝ)=2*a := by
    norm_num [Cert.phase,a]
    ring
  rw [he0] at hs0 hc0
  rw [he1] at hs1 hc1
  have hlo : -D.slope≤D.cosLo 0+D.cosLo 1+D.eta := by
    have hh := le_max_left |D.cosLo 0+D.cosLo 1+D.eta| |D.cosHi 0+D.cosHi 1+D.eta|
    have hn := neg_le_abs (D.cosLo 0+D.cosLo 1+D.eta)
    unfold Cert.slope
    linarith
  have hhi : D.cosHi 0+D.cosHi 1+D.eta≤D.slope :=
    (le_abs_self _).trans (le_max_right _ _)
  have hloR : -(D.slope : ℝ)≤(D.cosLo 0 : ℝ)+(D.cosLo 1 : ℝ)+D.eta := by exact_mod_cast hlo
  have hhiR : (D.cosHi 0 : ℝ)+(D.cosHi 1 : ℝ)+D.eta≤(D.slope : ℝ) := by exact_mod_cast hhi
  have hslope : |Real.cos a+Real.cos (2*a)+(D.eta : ℝ)|≤(D.slope : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [hc0.1,hc0.2,hc1.1,hc1.2]
  have hslope0 : (0 : ℝ)≤D.slope := (abs_nonneg _).trans hslope
  have hslopeMul := mul_le_mul_of_nonneg_left hslope (show (0 : ℝ)≤Real.pi/2 by positivity)
  have hslopePi := mul_le_mul_of_nonneg_right hpiHi hslope0
  have hpriced := mul_le_mul_of_nonneg_right hpricedPi ht0.le
  have hacute : acuteCeiling (D.eta : ℝ) a≤(D.acuteUpper : ℝ) := by
    unfold acuteCeiling
    rw [F_sine]
    dsimp [a] at *
    simp only [Cert.acuteUpper]
    push_cast
    nlinarith [hs0.2,hs1.2,hpriced,hslopeMul,hslopePi]
  have hbudget : (D.acuteUpper : ℝ)≤D.ceiling := by exact_mod_cast h.2.2.1
  have hobtuse : 1+(D.eta : ℝ)*Real.pi/2≤D.ceiling := by
    have hh : 1+(D.eta : ℝ)*(D.piBound : ℝ)/2≤D.ceiling := by exact_mod_cast h.2.2.2
    linarith
  have heta : (D.eta : ℝ)≤3/5 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.1.1
  intro theta htheta
  exact all_angles htheta ha heta (hacute.trans hbudget) hobtuse

end
end DiskCovering.N23.Lower.Geometry.StarPrice
